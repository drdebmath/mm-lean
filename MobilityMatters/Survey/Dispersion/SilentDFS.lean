module

public import MobilityMatters.Assemble.GraphAgents.Core

@[expose] public section

/-!
# A silent group DFS for rooted dispersion: the program and its abstract run (subtask of hub
task 506, for the row `obligation_Gorain2022Silent_silent_0` of hub task 422)

One index-free program (`silentProgram`) of the variant `dispersion` / `silent`: it reads its own
light (label and register), the degree of its node, the arrival ports and the **number of
agents at its node** (the view's `extra`, `graphAgentSystem`, `Assemble/GraphAgents/Core.lean`
l. 1251), and **not** the co-located lights, so it is `Silent` (`silentProgram_silent`).

Design (posted on hub task 422): a group DFS with count signalling.

* Round 0: all `k` agents are at the root and see the count `k`; the agent with label `0`
  settles at the root, the others form the **group** of size `g = k - 1`.  The labels are
  `0, …, k - 1` (unique labels, label space `.team`), so the group is the set of labels
  `k - g, …, k - 1`, and the agent with label `k - g` settles at the next new node.
* **explore** (phase 1) at a node, scan index `i`: if `i < deg`, probe port `i` (phase 2, keeping
  the port back `p`); otherwise the scan of the node is over: **wait** (phase 3).
* **probe** (phase 2), just arrived: count `g` means the node is empty: the agent with label
  `k - g` settles there (phase 4, parent port `p`, stored as `p + 1`), the others explore it from
  port `0` with `g - 1`; count `≠ g` (an occupied node, `g + 1`) means go back through `p` and
  explore from `i + 1`.
* **settled** (phase 4): a settled agent that sees a count `≥ 2` in two consecutive rounds (flag
  `f`) and has a parent port starts **signalling** (phase 5): in `B = log₂ D + 1` slots of two
  rounds it sends the bits of its parent port `P`: in slot `m` it leaves through `P` and comes
  back (through the stored arrival port `a`) iff bit `m` of `P` is `1`.  Probes and passing
  groups stay one round at a node, and a signalling agent one round at its parent, so only a
  group whose scan ended triggers a signal.
* **wait** (phase 3, counter `j`, accumulator `a`): the group stays; in its round `j` odd it reads
  bit `(j - 1) / 2` (count `g`: the settled agent is away, bit `1`); at `j = 2 B` it leaves
  through the port `a = P` it read and resumes the parent's scan after the arrival port.

The register is the record `St` (eight natural fields), encoded by `enc` (nested `Nat.pair`).
`SRun` is a synchronous run of `step` from a rooted start; `SRun.disperses` (time
`3 k² + (k - 1) (2 log₂ D + 12) + 4`) and `SRun.reg_size` (register of `8 · size (k + 2 D + 8)`
bits) are what the engine bridge (`SilentDFSSolver.lean`) uses.
-/

namespace MobilityMatters.Survey.Dispersion.SilentDFS

open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Assemble.GraphAgents

/-! ## The register -/

/-- The record an agent keeps in its register: phase `ph` (0 init, 1 explore, 2 probe, 3 wait,
4 settled, 5 signal), team size `kk`, group size `g`, scan index `i`, port register `p` (the
port back of a probe; parent port `+ 1` of a settled agent, `0` at the root), counter `j`,
accumulator / back port `a`, flag `f` (the count was `≥ 2` in the previous round). -/
structure St where
  ph : ℕ := 0
  kk : ℕ := 0
  g : ℕ := 0
  i : ℕ := 0
  p : ℕ := 0
  j : ℕ := 0
  a : ℕ := 0
  f : ℕ := 0
  deriving DecidableEq

/-- The encoding of a record as one natural number. -/
def enc (s : St) : ℕ :=
  Nat.pair (Nat.pair (Nat.pair s.ph s.kk) (Nat.pair s.g s.i))
    (Nat.pair (Nat.pair s.p s.j) (Nat.pair s.a s.f))

/-- The decoding (irreducible: `Nat.unpair` must not be unfolded by definitional unfolding
in the engine bridge). -/
@[irreducible] def dec (r : ℕ) : St where
  ph := r.unpair.1.unpair.1.unpair.1
  kk := r.unpair.1.unpair.1.unpair.2
  g := r.unpair.1.unpair.2.unpair.1
  i := r.unpair.1.unpair.2.unpair.2
  p := r.unpair.2.unpair.1.unpair.1
  j := r.unpair.2.unpair.1.unpair.2
  a := r.unpair.2.unpair.2.unpair.1
  f := r.unpair.2.unpair.2.unpair.2

@[simp] theorem dec_enc (s : St) : dec (enc s) = s := by
  cases s
  simp [enc, dec, Nat.unpair_pair]

/-- The number of bits a port is sent in. -/
def nbits (D : ℕ) : ℕ := Nat.log2 D + 1

/-! ## The rule -/

/-- One round of a signalling settled agent (phase 5), counter `s.j`: in an even round it leaves
through its parent port `s.p - 1` iff the bit `s.j / 2` is `1` (keeping the port back in `s.a`),
in an odd round it comes back iff it left; after `2 B` rounds it is settled again. -/
def sig (D : ℕ) (arr : Fin D → Fin D) (s : St) : St × AgentAct (Fin D) :=
  if s.j < 2 * nbits D then
    if s.j % 2 = 0 then
      if (s.p - 1).testBit (s.j / 2) then
        if h : s.p - 1 < D then
          ({ s with ph := 5, j := s.j + 1, a := (arr ⟨s.p - 1, h⟩).val }, .leave ⟨s.p - 1, h⟩)
        else ({ s with ph := 5, j := s.j + 1 }, .stay)
      else ({ s with ph := 5, j := s.j + 1 }, .stay)
    else
      if (s.p - 1).testBit (s.j / 2) then
        if h : s.a < D then ({ s with ph := 5, j := s.j + 1 }, .leave ⟨s.a, h⟩)
        else ({ s with ph := 5, j := s.j + 1 }, .stay)
      else ({ s with ph := 5, j := s.j + 1 }, .stay)
  else ({ s with ph := 4, j := 0, f := 0 }, .stay)

/-- **The rule**: the new record and the action, from the degree bound `D`, the degree `deg` of
the node, its arrival ports `arr`, the number `c` of agents at the node (the agent included), the
agent's label `l` and its record `s`. -/
def step (D deg : ℕ) (arr : Fin D → Fin D) (c l : ℕ) (s : St) : St × AgentAct (Fin D) :=
  match s.ph with
  | 0 =>
    if l = 0 then ({ s with ph := 4, kk := c, p := 0, f := 0 }, .stay)
    else ({ s with ph := 1, kk := c, g := c - 1, i := 0 }, .stay)
  | 1 =>
    if h : s.i < deg ∧ s.i < D then
      ({ s with ph := 2, p := (arr ⟨s.i, h.2⟩).val }, .leave ⟨s.i, h.2⟩)
    else ({ s with ph := 3, j := 0, a := 0 }, .stay)
  | 2 =>
    if c = s.g then
      if l + s.g = s.kk then ({ s with ph := 4, p := s.p + 1, f := 0 }, .stay)
      else ({ s with ph := 1, g := s.g - 1, i := 0 }, .stay)
    else if h : s.p < D then ({ s with ph := 1, i := s.i + 1 }, .leave ⟨s.p, h⟩)
    else (s, .stay)
  | 3 =>
    if s.j < 2 * nbits D then
      if s.j % 2 = 1 ∧ c = s.g then ({ s with j := s.j + 1, a := s.a + 2 ^ (s.j / 2) }, .stay)
      else ({ s with j := s.j + 1 }, .stay)
    else if h : s.a < D then
      ({ s with ph := 1, i := (arr ⟨s.a, h⟩).val + 1 }, .leave ⟨s.a, h⟩)
    else (s, .stay)
  | 4 =>
    if 2 ≤ c ∧ s.f = 1 ∧ 1 ≤ s.p then sig D arr { s with ph := 5, j := 0 }
    else ({ s with f := if 2 ≤ c then 1 else 0 }, .stay)
  | 5 => sig D arr s
  | _ => (s, .stay)

/-! ## The program -/

/-- The default output (dispersion reads no output). -/
def noOutput : AgentOutput := ⟨none, none, none, none⟩

/-- **The uniform program**: one internal state, one data value, an unused port field, and the
register holding the encoded record (`enc`).  It reads the count `v.extra`, never `v.others`. -/
def silentProgram : GraphUniformProgram where
  states := 1
  hstates := le_rfl
  dataStates := 1
  hdata := le_rfl
  usesReg := true
  init := 0
  initLight := fun _ => ⟨⟨none, 0⟩, none, enc {}⟩
  compute := fun D s v =>
    (s, ⟨⟨none, 0⟩, v.own.label,
      enc (step D v.degree v.arrival v.extra (v.own.label.getD 0) (dec v.own.reg)).1⟩,
      (step D v.degree v.arrival v.extra (v.own.label.getD 0) (dec v.own.reg)).2)
  output := fun _ => ⟨fun _ _ => noOutput⟩

/-- **The program is silent**: it never reads the co-located lights. -/
theorem silentProgram_silent : silentProgram.Silent := fun _ _ _ => rfl

/-! ## The abstract run -/

/-- The node an action leads to. -/
def moveTo {n D : ℕ} (G : PortGraph (Fin n) D) (v : Fin n) : AgentAct (Fin D) → Fin n
  | .stay => v
  | .leave q => G.nbr v q
  | .terminate => v

/-- Two nodes joined by a port of the first. -/
def PAdj {n D : ℕ} (G : PortGraph (Fin n) D) (a b : Fin n) : Prop :=
  ∃ q : Fin D, q.val < G.degree a ∧ G.nbr a q = b

/-- The number of agents at the node of agent `i` (the agent included). -/
def cnt {n k : ℕ} (pos : Fin k → Fin n) (i : Fin k) : ℕ :=
  (Finset.univ.filter fun a => pos a = pos i).card

/-- **A synchronous run of the rule from a rooted start**: every agent applies `step` in every
round, with its own label, the count of its node, the degree and the arrival ports; the labels
are `0, …, k - 1` (unique labels below the team size); every record starts as `{}`; the graph
has no self-loops (`hloop`: engine graphs are simple graphs). -/
structure SRun (n D k : ℕ) where
  G : PortGraph (Fin n) D
  pos : ℕ → Fin k → Fin n
  st : ℕ → Fin k → St
  lab : Fin k → ℕ
  hstep : ∀ t i,
    pos (t + 1) i = moveTo G (pos t i)
      (step D (G.degree (pos t i)) (G.rev (pos t i)) (cnt (pos t) i) (lab i) (st t i)).2 ∧
    st (t + 1) i =
      (step D (G.degree (pos t i)) (G.rev (pos t i)) (cnt (pos t) i) (lab i) (st t i)).1
  hlab : Function.Injective lab
  hlabk : ∀ i, lab i < k
  hinit : ∀ i, st 0 i = {}
  root : Fin n
  hroot : ∀ i, pos 0 i = root
  hk : 0 < k
  hconn : ∀ u v, Relation.ReflTransGen (PAdj G) u v
  hloop : ∀ v (p : Fin D), p.val < G.degree v → G.nbr v p ≠ v

/-! ## The register bound -/

/-- `size (pair a b) ≤ 2 · B` when both have at most `B` bits. -/
theorem size_pair_le' {a b B : ℕ} (ha : Nat.size a ≤ B) (hb : Nat.size b ≤ B) :
    Nat.size (Nat.pair a b) ≤ 2 * B := by
  rw [Nat.size_le]
  have h1 : a < 2 ^ B := Nat.size_le.mp ha
  have h2 : b < 2 ^ B := Nat.size_le.mp hb
  have h3 : max a b + 1 ≤ 2 ^ B := by omega
  calc Nat.pair a b < (max a b + 1) ^ 2 := Nat.pair_lt_max_add_one_sq a b
    _ ≤ (2 ^ B) ^ 2 := Nat.pow_le_pow_left h3 2
    _ = 2 ^ (2 * B) := by rw [← pow_mul, mul_comm]

/-- The field bounds of a record of the run. -/
def WF (D k : ℕ) (s : St) : Prop :=
  s.ph ≤ 5 ∧ s.kk ≤ k ∧ s.g ≤ k ∧ s.i ≤ D ∧ s.p ≤ D ∧ (s.ph = 2 → s.i < D ∧ s.p < D) ∧
    s.j ≤ 2 * nbits D ∧ (s.ph = 3 → s.a < 2 ^ (s.j / 2)) ∧ s.a < 2 ^ nbits D ∧ s.f ≤ 1

theorem lt_two_pow_nbits (D : ℕ) : D < 2 ^ nbits D := Nat.lt_log2_self

theorem two_pow_nbits_le (D : ℕ) : 2 ^ nbits D ≤ 2 * D + 2 := by
  unfold nbits
  rcases Nat.eq_zero_or_pos D with rfl | hD
  · decide
  · have := Nat.log2_self_le (Nat.pos_iff_ne_zero.mp hD)
    rw [pow_succ]; omega

theorem nbits_le (D : ℕ) : nbits D ≤ D + 1 := by
  have h1 := lt_two_pow_nbits D
  have h2 : nbits D < 2 ^ nbits D := Nat.lt_two_pow_self
  have h3 := two_pow_nbits_le D
  unfold nbits at *
  have : Nat.log2 D ≤ D := by
    rcases Nat.eq_zero_or_pos D with rfl | hD
    · decide
    · exact (Nat.lt_pow_self (by norm_num : 1 < 2)).le.trans (Nat.log2_self_le (by omega)) |>.trans' le_rfl
  omega

theorem wf_sig {D k : ℕ} (arr : Fin D → Fin D) (s : St) (_h1 : s.ph = 5) (h2 : s.kk ≤ k)
    (h3 : s.g ≤ k) (h4 : s.i ≤ D) (h5 : s.p ≤ D) (_h7 : s.j ≤ 2 * nbits D)
    (h9 : s.a < 2 ^ nbits D) (h10 : s.f ≤ 1) : WF D k (sig D arr s).1 := by
  have hD := lt_two_pow_nbits D
  unfold sig
  split_ifs <;> simp only [WF] <;> refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

theorem wf_step {D k : ℕ} (deg : ℕ) (_hdeg : deg ≤ D) (arr : Fin D → Fin D) {c : ℕ} (hc : c ≤ k)
    (l : ℕ) (s : St) (hs : WF D k s) : WF D k (step D deg arr c l s).1 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hs
  have hD := lt_two_pow_nbits D
  unfold step
  split
  · split_ifs <;> simp only [WF] <;> refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
  · split_ifs <;> simp only [WF] <;> refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (try simp) <;> omega
  · split_ifs <;> simp only [WF] <;> refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (try simp) <;> omega
  · rename_i heq
    have h8' := h8 heq
    have hp1 : 2 ^ (s.j / 2 + 1) = 2 * 2 ^ (s.j / 2) := by rw [pow_succ]; ring
    split_ifs with hj hodd hlt
    · have hjj : (s.j + 1) / 2 = s.j / 2 + 1 := by omega
      have hle : 2 ^ (s.j / 2 + 1) ≤ 2 ^ nbits D := Nat.pow_le_pow_right (by norm_num) (by omega)
      simp only [WF]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (try simp [hjj]) <;> omega
    · have hle : 2 ^ ((s.j + 1) / 2) ≥ 2 ^ (s.j / 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
      simp only [WF]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (try simp) <;> omega
    all_goals simp only [WF]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (try simp) <;> omega
  · split_ifs
    · exact wf_sig arr _ rfl h2 h3 h4 h5 (by simp) (by simpa using h9) h10
    all_goals simp only [WF]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (try simp) <;> omega
  · exact wf_sig arr _ (by assumption) h2 h3 h4 h5 h7 h9 h10
  · exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩

theorem cnt_le {n k : ℕ} (pos : Fin k → Fin n) (i : Fin k) : cnt pos i ≤ k :=
  (Finset.card_filter_le _ _).trans (by simp)

theorem size_enc_le (D k : ℕ) (s : St) (h : WF D k s) :
    Nat.size (enc s) ≤ 8 * Nat.size (k + 2 * D + 8) := by
  obtain ⟨h1, h2, h3, h4, h5, -, h7, -, h9, h10⟩ := h
  have hn := two_pow_nbits_le D
  have hb := nbits_le D
  set B := Nat.size (k + 2 * D + 8)
  have small : ∀ x, x ≤ k + 2 * D + 8 → Nat.size x ≤ B := fun x hx => Nat.size_le_size hx
  have p := @size_pair_le'
  unfold enc
  have a1 := p (small s.ph (by omega)) (small s.kk (by omega))
  have a2 := p (small s.g (by omega)) (small s.i (by omega))
  have a3 := p (small s.p (by omega)) (small s.j (by omega))
  have a4 := p (small s.a (by omega)) (small s.f (by omega))
  have b1 := p a1 a2
  have b2 := p a3 a4
  have := p b1 b2
  omega
/-! ## The rule, phase by phase -/

theorem step_set_one {D deg : ℕ} {arr : Fin D → Fin D} {c l : ℕ} {s : St} (h : s.ph = 4) (hc : c = 1) :
    step D deg arr c l s = ({ s with f := 0 }, .stay) := by
  subst hc; simp [step, h]

theorem step_set_two {D deg : ℕ} {arr : Fin D → Fin D} {c l : ℕ} {s : St} (h : s.ph = 4) (hc : 2 ≤ c) (hf : s.f = 0) :
    step D deg arr c l s = ({ s with f := 1 }, .stay) := by
  simp [step, h, hc, hf]

theorem step_set_trig {D deg : ℕ} {arr : Fin D → Fin D} {c l : ℕ} {s : St} (h : s.ph = 4) (hc : 2 ≤ c) (hf : s.f = 1) (hp : 1 ≤ s.p) :
    step D deg arr c l s = sig D arr { s with ph := 5, j := 0 } := by
  simp [step, h, hc, hf, hp]

theorem step_sig {D deg : ℕ} {arr : Fin D → Fin D} {c l : ℕ} {s : St} (h : s.ph = 5) : step D deg arr c l s = sig D arr s := by
  simp [step, h]

theorem step_explore {D deg : ℕ} {arr : Fin D → Fin D} {c l : ℕ} {s : St} (q : Fin D) (h : s.ph = 1) (hq : s.i = q.val) (hi : q.val < deg) :
    step D deg arr c l s = ({ s with ph := 2, p := (arr q).val }, .leave q) := by
  obtain ⟨q, hqD⟩ := q
  simp only at hq hi
  subst hq
  simp [step, h, hi, hqD]

theorem step_scan_end {D deg : ℕ} {arr : Fin D → Fin D} {c l : ℕ} {s : St} (h : s.ph = 1) (hi : deg ≤ s.i) :
    step D deg arr c l s = ({ s with ph := 3, j := 0, a := 0 }, .stay) := by
  have : ¬ (s.i < deg ∧ s.i < D) := fun h' => by omega
  simp [step, h, this]

theorem step_back {D deg : ℕ} {arr : Fin D → Fin D} {c l : ℕ} {s : St} (q : Fin D) (h : s.ph = 2) (hc : c ≠ s.g) (hq : s.p = q.val) :
    step D deg arr c l s = ({ s with ph := 1, i := s.i + 1 }, .leave q) := by
  obtain ⟨q, hqD⟩ := q
  simp only at hq
  subst hq
  simp [step, h, hc, hqD]

theorem step_settle {D deg : ℕ} {arr : Fin D → Fin D} {c l : ℕ} {s : St} (h : s.ph = 2) (hc : c = s.g) (hl : l + s.g = s.kk) :
    step D deg arr c l s = ({ s with ph := 4, p := s.p + 1, f := 0 }, .stay) := by
  simp [step, h, hc, hl]

theorem step_go {D deg : ℕ} {arr : Fin D → Fin D} {c l : ℕ} {s : St} (h : s.ph = 2) (hc : c = s.g) (hl : l + s.g ≠ s.kk) :
    step D deg arr c l s = ({ s with ph := 1, g := s.g - 1, i := 0 }, .stay) := by
  simp [step, h, hc, hl]

theorem step_wait_even {D deg : ℕ} {arr : Fin D → Fin D} {c l : ℕ} {s : St} (h : s.ph = 3) (hj : s.j < 2 * nbits D) (he : s.j % 2 = 0) :
    step D deg arr c l s = ({ s with j := s.j + 1 }, .stay) := by
  have : ¬ (s.j % 2 = 1 ∧ c = s.g) := fun h' => by omega
  simp [step, h, hj, this]

theorem step_wait_one {D deg : ℕ} {arr : Fin D → Fin D} {c l : ℕ} {s : St} (h : s.ph = 3) (hj : s.j < 2 * nbits D) (ho : s.j % 2 = 1) (hc : c = s.g) :
    step D deg arr c l s = ({ s with j := s.j + 1, a := s.a + 2 ^ (s.j / 2) }, .stay) := by
  simp [step, h, hj, ho, hc]

theorem step_wait_zero {D deg : ℕ} {arr : Fin D → Fin D} {c l : ℕ} {s : St} (h : s.ph = 3) (hj : s.j < 2 * nbits D) (hc : c ≠ s.g) :
    step D deg arr c l s = ({ s with j := s.j + 1 }, .stay) := by
  have : ¬ (s.j % 2 = 1 ∧ c = s.g) := fun h' => hc h'.2
  simp [step, h, hj, this]

theorem step_wait_end {D deg : ℕ} {arr : Fin D → Fin D} {c l : ℕ} {s : St} (q : Fin D) (h : s.ph = 3) (hj : ¬ s.j < 2 * nbits D) (hq : s.a = q.val) :
    step D deg arr c l s = ({ s with ph := 1, i := (arr q).val + 1 }, .leave q) := by
  obtain ⟨q, hqD⟩ := q
  simp only at hq
  subst hq
  simp [step, h, hj, hqD]

namespace SRun

variable {n D k : ℕ}

/-! ## Labels and counts -/

theorem image_lab (R : SRun n D k) : Finset.univ.image R.lab = Finset.range k := by
  apply Finset.eq_of_subset_of_card_le
  · intro m hm
    simp only [Finset.mem_image] at hm
    obtain ⟨a, -, rfl⟩ := hm
    simpa using R.hlabk a
  · rw [Finset.card_image_of_injective _ R.hlab]; simp

theorem lab_surj (R : SRun n D k) {m : ℕ} (hm : m < k) : ∃ a, R.lab a = m := by
  have : m ∈ Finset.univ.image R.lab := by rw [R.image_lab]; simpa using hm
  simpa using this

theorem card_grp (R : SRun n D k) (g : ℕ) (hg : g ≤ k) :
    (Finset.univ.filter fun a => k - g ≤ R.lab a).card = g := by
  rw [← Finset.card_image_of_injective _ R.hlab]
  have h1 : (Finset.univ.filter fun a => k - g ≤ R.lab a).image R.lab =
      (Finset.range k).filter (fun m => k - g ≤ m) := by
    rw [← R.image_lab, Finset.filter_image]
  have h2 : (Finset.range k).filter (fun m => k - g ≤ m) = Finset.Ico (k - g) k := by
    ext m; simp; omega
  rw [h1, h2, Nat.card_Ico]; omega

theorem cnt_eq {pos : Fin k → Fin n} {i : Fin k} (A : Finset (Fin k))
    (h : ∀ a, pos a = pos i ↔ a ∈ A) : cnt pos i = A.card := by
  unfold cnt; congr 1; ext a; simp [h a]

/-- Only the group at the node. -/
theorem cnt_grp (R : SRun n D k) {pos : Fin k → Fin n} {i : Fin k} {g : ℕ} (hg : g ≤ k)
    (h : ∀ a, pos a = pos i ↔ k - g ≤ R.lab a) : cnt pos i = g := by
  rw [cnt_eq (Finset.univ.filter fun a => k - g ≤ R.lab a) (fun a => (h a).trans (by simp)),
    R.card_grp g hg]

/-- The group and one settled agent at the node. -/
theorem cnt_grp_one (R : SRun n D k) {pos : Fin k → Fin n} {i b : Fin k} {g : ℕ} (hg : g ≤ k)
    (hb : R.lab b < k - g) (h : ∀ a, pos a = pos i ↔ (k - g ≤ R.lab a ∨ a = b)) :
    cnt pos i = g + 1 := by
  rw [cnt_eq (insert b (Finset.univ.filter fun a => k - g ≤ R.lab a))
    (fun a => (h a).trans (by simp [or_comm])), Finset.card_insert_of_notMem (by simp; omega),
    R.card_grp g hg]

theorem cnt_one {pos : Fin k → Fin n} {i : Fin k} (h : ∀ a, pos a = pos i → a = i) :
    cnt pos i = 1 := by
  rw [cnt_eq {i} (fun a => ⟨fun e => by simp [h a e], fun e => by simp at e; rw [e]⟩)]; simp

theorem cnt_two {pos : Fin k → Fin n} {i b : Fin k} (hib : i ≠ b)
    (h : ∀ a, pos a = pos i ↔ (a = i ∨ a = b)) : cnt pos i = 2 := by
  rw [cnt_eq {i, b} (fun a => (h a).trans (by simp))]
  rw [Finset.card_insert_of_notMem (by simpa using hib)]; simp

/-- One round of an agent, from the value of its step. -/
theorem adv (R : SRun n D k) {t : ℕ} {a : Fin k} {s : St} {act : AgentAct (Fin D)}
    (h : step D (R.G.degree (R.pos t a)) (R.G.rev (R.pos t a)) (cnt (R.pos t) a) (R.lab a)
      (R.st t a) = (s, act)) :
    R.pos (t + 1) a = moveTo R.G (R.pos t a) act ∧ R.st (t + 1) a = s := by
  rw [(R.hstep t a).1, (R.hstep t a).2, h]; exact ⟨rfl, rfl⟩

theorem wf (R : SRun n D k) : ∀ t i, WF D k (R.st t i) := by
  intro t
  induction t with
  | zero =>
    intro i
    rw [R.hinit i]
    have : 0 < 2 ^ nbits D := by positivity
    simp only [WF]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp
  | succ t ih =>
    intro i
    rw [(R.hstep t i).2]
    exact wf_step _ (R.G.degree_le _) _ (cnt_le _ _) _ _ (ih i)

/-! ## The invariant of the explore rounds -/

/-- The node holds a settled agent: an agent with a label below `k - g`. -/
def Occ (R : SRun n D k) (t g : ℕ) (v : Fin n) : Prop := ∃ a, R.lab a < k - g ∧ R.pos t a = v

/-- The node `y` is the child of `u` on the stack: the parent port of `y` (`pp y - 1`) leads to
`u`, and the scan of `u` stands just after the port of `u` that leads to `y`. -/
def Link (G : PortGraph (Fin n) D) (root : Fin n) (pp c : Fin n → ℕ) (y u : Fin n) : Prop :=
  y ≠ root ∧ 1 ≤ pp y ∧ ∃ h : pp y - 1 < D, pp y - 1 < G.degree y ∧
    G.nbr y ⟨pp y - 1, h⟩ = u ∧ c u = (G.rev y ⟨pp y - 1, h⟩).val + 1

/-- The stack of the traversal, from the current node down to the root. -/
def Stk (G : PortGraph (Fin n) D) (root : Fin n) (pp c : Fin n → ℕ) : List (Fin n) → Prop
  | [] => False
  | [v] => v = root
  | y :: u :: rest => Link G root pp c y u ∧ Stk G root pp c (u :: rest)

theorem stk_root_mem {G : PortGraph (Fin n) D} {root : Fin n} {pp c : Fin n → ℕ} :
    ∀ L : List (Fin n), Stk G root pp c L → root ∈ L
  | [], h => h.elim
  | [x], h => by simp [Stk] at h; simp [h]
  | _ :: x :: rest, h => List.mem_cons_of_mem _ (stk_root_mem (x :: rest) h.2)

theorem stk_congr {G : PortGraph (Fin n) D} {root : Fin n} {pp c pp' c' : Fin n → ℕ} :
    ∀ L : List (Fin n), Stk G root pp c L → (∀ v ∈ L, pp' v = pp v) →
      (∀ v ∈ L.tail, c' v = c v) → Stk G root pp' c' L
  | [], h, _, _ => h.elim
  | [_], h, _, _ => h
  | y :: x :: rest, h, hp, hc => by
    obtain ⟨⟨h1, h2, h3, h4, h5, h6⟩, h7⟩ := h
    have ey : pp' y = pp y := hp y (by simp)
    refine ⟨⟨h1, by omega, by rw [ey]; exact h3, by rw [ey]; exact h4, ?_, ?_⟩, ?_⟩
    · simp only [ey]; exact h5
    · rw [hc x (by simp), h6]; simp only [ey]
    · exact stk_congr (x :: rest) h7 (fun v hv => hp v (by simp_all)) (fun v hv => hc v (by
        simp only [List.tail_cons, List.mem_cons] at hv ⊢; simp_all))

/-- **The invariant of the explore rounds**: the group (labels `k - g, …, k - 1`) stands at the
traversal node `x` with the common record `r`; the settled agents (labels below `k - g`) are on
pairwise distinct nodes, in phase 4, with `p = pp` of their node, and the one at `x` has the
flag `0`; the stack `x :: L` (ghost), the scan counts `c` (ghost) and the number `Q` of
backtracks (ghost) account for the round `t` exactly. -/
structure Inv (R : SRun n D k) (t : ℕ) (x : Fin n) (L : List (Fin n)) (c pp : Fin n → ℕ)
    (g Q : ℕ) (r : St) : Prop where
  hg1 : 1 ≤ g
  hgk : g < k
  grp : ∀ a, k - g ≤ R.lab a → R.pos t a = x ∧ R.st t a = r
  hr : r.ph = 1 ∧ r.kk = k ∧ r.g = g ∧ r.i = c x
  set : ∀ a, R.lab a < k - g → (R.st t a).ph = 4 ∧ (R.st t a).p = pp (R.pos t a)
  dist : ∀ a b, R.lab a < k - g → R.lab b < k - g → R.pos t a = R.pos t b → a = b
  fx : ∀ a, R.lab a < k - g → R.pos t a = x → (R.st t a).f = 0
  stk : Stk R.G R.root pp c (x :: L)
  nodup : (x :: L).Nodup
  occL : ∀ v ∈ x :: L, R.Occ t g v
  cle : ∀ v, c v ≤ R.G.degree v
  scan : ∀ v, R.Occ t g v → ∀ q : Fin D, q.val < c v → R.Occ t g (R.G.nbr v q)
  fin : ∀ v, R.Occ t g v → v ∉ x :: L → R.G.degree v ≤ c v
  c0 : ∀ v, ¬ R.Occ t g v → c v = 0
  hQ : Q + (x :: L).length ≤ k - g
  ht : t = 1 + 2 * ∑ v, c v + (2 * nbits D + 2) * Q

/-- **All agents settled, on pairwise distinct nodes.** -/
def Final (R : SRun n D k) (t : ℕ) : Prop :=
  (∀ a, (R.st t a).ph = 4) ∧ ∀ a b, R.pos t a = R.pos t b → a = b

theorem sum_update_succ (c : Fin n → ℕ) (g : Fin n) :
    ∑ v, Function.update c g (c g + 1) v = ∑ v, c v + 1 := by
  rw [Finset.sum_update_of_mem (Finset.mem_univ g), Finset.sdiff_singleton_eq_erase,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ g)]
  ring

theorem rev_rev (G : PortGraph (Fin n) D) (v : Fin n) (p : Fin D)
    (hp : p.val < G.degree v) : G.rev (G.nbr v p) (G.rev v p) = p := by
  by_contra hne
  have h1 := G.rev_valid v p hp
  have h2 := G.rev_valid (G.nbr v p) (G.rev v p) h1
  have h3 := G.rev_spec (G.nbr v p) (G.rev v p) h1
  rw [G.rev_spec v p hp] at h2 h3
  exact G.nbr_inj v _ _ h2 hp hne h3

theorem card_set (R : SRun n D k) (g : ℕ) (hg : g ≤ k) :
    (Finset.univ.filter fun a => R.lab a < k - g).card = k - g := by
  have h := Finset.card_filter_add_card_filter_not (s := Finset.univ)
    (fun a => R.lab a < k - g)
  have h2 : (Finset.univ.filter fun a => ¬ R.lab a < k - g) =
      Finset.univ.filter fun a => k - g ≤ R.lab a := by
    ext a; simp
  rw [h2, R.card_grp g hg] at h
  simp at h; omega


/-! ## One round of the explore agents' node -/

theorem Inv.cnt_x {R : SRun n D k} {t : ℕ} {x : Fin n} {L : List (Fin n)} {c pp : Fin n → ℕ} {g Q : ℕ}
    {r : St} (hI : R.Inv t x L c pp g Q r) {a b : Fin k} (hb : R.lab b < k - g)
    (hbx : R.pos t b = x) (hax : R.pos t a = x) : cnt (R.pos t) a = g + 1 := by
  apply R.cnt_grp_one hI.hgk.le hb
  intro a'
  rw [hax]
  constructor
  · intro h
    by_cases h' : k - g ≤ R.lab a'
    · exact Or.inl h'
    · exact Or.inr (hI.dist a' b (by omega) hb (h.trans hbx.symm))
  · rintro (h | rfl)
    · exact (hI.grp a' h).1
    · exact hbx

theorem Inv.cnt_away {R : SRun n D k} {t : ℕ} {x : Fin n} {L : List (Fin n)} {c pp : Fin n → ℕ} {g Q : ℕ}
    {r : St} (hI : R.Inv t x L c pp g Q r) {a : Fin k} (ha : R.lab a < k - g)
    (hax : R.pos t a ≠ x) : cnt (R.pos t) a = 1 := by
  apply cnt_one
  intro b hb
  by_cases h' : k - g ≤ R.lab b
  · exact absurd (hb.symm.trans (hI.grp b h').1) hax
  · exact hI.dist b a (by omega) ha hb

theorem Inv.set_round {R : SRun n D k} {t : ℕ} {x : Fin n} {L : List (Fin n)} {c pp : Fin n → ℕ} {g Q : ℕ}
    {r : St} (hI : R.Inv t x L c pp g Q r) {a : Fin k} (ha : R.lab a < k - g) :
    R.pos (t + 1) a = R.pos t a ∧
      R.st (t + 1) a = { R.st t a with f := if R.pos t a = x then 1 else 0 } := by
  obtain ⟨hph, -⟩ := hI.set a ha
  by_cases hx : R.pos t a = x
  · have := R.adv (step_set_two hph (by rw [hI.cnt_x ha hx hx]; have := hI.hg1; omega)
      (hI.fx a ha hx))
    simpa [hx, moveTo] using this
  · have := R.adv (step_set_one hph (hI.cnt_away ha hx))
    simpa [hx, moveTo] using this

theorem Inv.occX {R : SRun n D k} {t : ℕ} {x : Fin n} {L : List (Fin n)} {c pp : Fin n → ℕ} {g Q : ℕ}
    {r : St} (hI : R.Inv t x L c pp g Q r) : R.Occ t g x := hI.occL x (by simp)

theorem Inv.occRoot {R : SRun n D k} {t : ℕ} {x : Fin n} {L : List (Fin n)} {c pp : Fin n → ℕ} {g Q : ℕ}
    {r : St} (hI : R.Inv t x L c pp g Q r) : R.Occ t g R.root :=
  hI.occL _ (stk_root_mem _ hI.stk)

theorem occ_congr {R : SRun n D k} {t t' g : ℕ} (h : ∀ a, R.lab a < k - g → R.pos t' a = R.pos t a)
    (v : Fin n) : R.Occ t' g v ↔ R.Occ t g v := by
  constructor
  · rintro ⟨a, ha, hp⟩; exact ⟨a, ha, (h a ha).symm.trans hp⟩
  · rintro ⟨a, ha, hp⟩; exact ⟨a, ha, (h a ha).trans hp⟩

/-- A settled agent alone at its node (the group elsewhere) keeps its node, its phase `4` and
its port register, and resets its flag. -/
theorem set_alone {R : SRun n D k} {t : ℕ} {a : Fin k} (hph : (R.st t a).ph = 4)
    (h : ∀ b, R.pos t b = R.pos t a → b = a) :
    R.pos (t + 1) a = R.pos t a ∧ (R.st (t + 1) a).ph = 4 ∧ (R.st (t + 1) a).p = (R.st t a).p ∧
      (R.st (t + 1) a).f = 0 := by
  have := R.adv (step_set_one hph (cnt_one h))
  simp only [moveTo] at this
  rw [this.1, this.2]; exact ⟨rfl, hph, rfl, rfl⟩

/-- A settled agent with the flag `0` and company keeps its node, phase and port register. -/
theorem set_company {R : SRun n D k} {t : ℕ} {a : Fin k} (hph : (R.st t a).ph = 4)
    (hc : 2 ≤ cnt (R.pos t) a) (hf : (R.st t a).f = 0) :
    R.pos (t + 1) a = R.pos t a ∧ (R.st (t + 1) a).ph = 4 ∧ (R.st (t + 1) a).p = (R.st t a).p := by
  have := R.adv (step_set_two hph hc hf)
  simp only [moveTo] at this
  rw [this.1, this.2]; exact ⟨rfl, hph, rfl⟩


/-! ## A probe: two rounds -/

/-- **A probe** from the traversal node `x` (its scan not over): after two rounds the group is
back at `x` (an occupied neighbour), or one more agent has settled at the new neighbour and the
rest of the group explores it, or the last agent of the group has settled. -/
theorem Inv.probe {R : SRun n D k} {t : ℕ} {x : Fin n} {L : List (Fin n)} {c pp : Fin n → ℕ} {g Q : ℕ}
    {r : St} (hI : R.Inv t x L c pp g Q r) (hlt : c x < R.G.degree x) :
    R.Final (t + 2) ∨ ∃ x' L' c' pp' g' Q' r', R.Inv (t + 2) x' L' c' pp' g' Q' r' := by
  obtain ⟨hph1, hkk, hgg, hii⟩ := hI.hr
  have hg1 := hI.hg1
  have hgk := hI.hgk
  have hD : c x < D := lt_of_lt_of_le hlt (R.G.degree_le x)
  set q : Fin D := ⟨c x, hD⟩ with hq
  have hyx : R.G.nbr x q ≠ x := R.hloop x q hlt
  have hrev : (R.G.rev x q).val < R.G.degree (R.G.nbr x q) := R.G.rev_valid x q hlt
  have hback : R.G.nbr (R.G.nbr x q) (R.G.rev x q) = x := R.G.rev_spec x q hlt
  have hrr : R.G.rev (R.G.nbr x q) (R.G.rev x q) = q := rev_rev R.G x q hlt
  set y := R.G.nbr x q with hy
  set r1 : St := { r with ph := 2, p := (R.G.rev x q).val } with hr1
  -- round `t`
  have G1 : ∀ a, k - g ≤ R.lab a → R.pos (t + 1) a = y ∧ R.st (t + 1) a = r1 := by
    intro a ha
    obtain ⟨hp, hs⟩ := hI.grp a ha
    have h : step D (R.G.degree (R.pos t a)) (R.G.rev (R.pos t a)) (cnt (R.pos t) a) (R.lab a)
        (R.st t a) = (r1, .leave q) := by
      rw [hs, hp]; exact step_explore q hph1 hii hlt
    have := R.adv h
    rw [hp] at this
    exact ⟨this.1, this.2⟩
  have S1 : ∀ a, R.lab a < k - g → R.pos (t + 1) a = R.pos t a ∧ (R.st (t + 1) a).ph = 4 ∧
      (R.st (t + 1) a).p = pp (R.pos t a) ∧ (R.pos t a ≠ x → (R.st (t + 1) a).f = 0) := by
    intro a ha
    obtain ⟨h1, h2⟩ := hI.set_round ha
    obtain ⟨h3, h4⟩ := hI.set a ha
    refine ⟨h1, by rw [h2]; exact h3, by rw [h2]; exact h4, fun hx => by rw [h2]; simp [hx]⟩
  have hstx : x ∉ L := (List.nodup_cons.mp hI.nodup).1
  by_cases hocc : R.Occ t g y
  · -- an occupied neighbour: back to `x`
    obtain ⟨sy, hsy, hsyp⟩ := hocc
    set r2 : St := { r1 with ph := 1, i := r1.i + 1 } with hr2
    have G2 : ∀ a, k - g ≤ R.lab a → R.pos (t + 2) a = x ∧ R.st (t + 2) a = r2 := by
      intro a ha
      obtain ⟨hp, hs⟩ := G1 a ha
      have hc : cnt (R.pos (t + 1)) a = g + 1 := by
        apply R.cnt_grp_one hgk.le hsy
        intro a'
        rw [hp]
        constructor
        · intro h
          by_cases h' : k - g ≤ R.lab a'
          · exact Or.inl h'
          · right
            refine hI.dist a' sy (by omega) hsy ?_
            rw [hsyp, ← (S1 a' (by omega)).1, h]
        · rintro (h | rfl)
          · exact (G1 a' h).1
          · rw [(S1 a' hsy).1, hsyp]
      have h : step D (R.G.degree (R.pos (t + 1) a)) (R.G.rev (R.pos (t + 1) a))
          (cnt (R.pos (t + 1)) a) (R.lab a) (R.st (t + 1) a) = (r2, .leave (R.G.rev x q)) := by
        rw [hc, hs]; exact step_back _ rfl (by simp [hr1, hgg]) rfl
      have := R.adv h
      rw [hp] at this
      exact ⟨this.1.trans hback, this.2⟩
    have S2 : ∀ a, R.lab a < k - g → R.pos (t + 2) a = R.pos t a ∧ (R.st (t + 2) a).ph = 4 ∧
        (R.st (t + 2) a).p = pp (R.pos t a) ∧ (R.pos t a ≠ y → (R.st (t + 2) a).f = 0) := by
      intro a ha
      obtain ⟨h1, h2, h3, h4⟩ := S1 a ha
      by_cases hay : R.pos t a = y
      · have hc : 2 ≤ cnt (R.pos (t + 1)) a := by
          obtain ⟨a', ha'⟩ := R.lab_surj (show k - g < k by omega)
          have hne : a' ≠ a := by intro e; subst e; omega
          have : ({a, a'} : Finset (Fin k)) ⊆ Finset.univ.filter
              (fun b => R.pos (t + 1) b = R.pos (t + 1) a) := by
            intro b hb
            simp only [Finset.mem_insert, Finset.mem_singleton] at hb
            rcases hb with rfl | rfl
            · simp
            · simp [(G1 b (by omega)).1, h1, hay]
          have := Finset.card_le_card this
          rw [Finset.card_pair hne.symm] at this
          exact this
        have := set_company (R := R) h2 hc (h4 (by rw [hay]; exact hyx))
        rw [h1] at this
        exact ⟨this.1, this.2.1, this.2.2.trans h3, fun e => absurd hay e⟩
      · have := set_alone (R := R) h2 (by
          intro b hb
          rw [h1] at hb
          by_cases h' : k - g ≤ R.lab b
          · rw [(G1 b h').1] at hb; exact absurd hb.symm hay
          · rw [(S1 b (by omega)).1] at hb; exact hI.dist b a (by omega) ha hb)
        rw [h1] at this
        exact ⟨this.1, this.2.1, this.2.2.1.trans h3, fun _ => this.2.2.2⟩
    have hOcc : ∀ v, R.Occ (t + 2) g v ↔ R.Occ t g v := occ_congr (fun a ha => (S2 a ha).1)
    right
    refine ⟨x, L, Function.update c x (c x + 1), pp, g, Q, r2, ?_⟩
    exact {
      hg1 := hg1
      hgk := hgk
      grp := G2
      hr := by simp [hr2, hr1, hkk, hgg, hii]
      set := fun a ha => by
        obtain ⟨h1, h2, h3, -⟩ := S2 a ha
        rw [h1]; exact ⟨h2, h3⟩
      dist := fun a b ha hb h => hI.dist a b ha hb (by rw [← (S2 a ha).1, ← (S2 b hb).1]; exact h)
      fx := fun a ha hx => (S2 a ha).2.2.2 (by rw [← (S2 a ha).1, hx]; exact hyx.symm)
      stk := stk_congr _ hI.stk (fun _ _ => rfl) (fun v hv => by
        simp only [List.tail_cons] at hv
        rw [Function.update_of_ne (by rintro rfl; exact hstx hv)])
      nodup := hI.nodup
      occL := fun v hv => (hOcc v).2 (hI.occL v hv)
      cle := fun v => by
        by_cases hv : v = x
        · subst hv; simp; omega
        · rw [Function.update_of_ne hv]; exact hI.cle v
      scan := fun v hv q' hq' => by
        rw [hOcc] at hv ⊢
        by_cases hvx : v = x
        · subst hvx
          simp only [Function.update_self] at hq'
          by_cases hqq : q'.val < c v
          · exact hI.scan v hv q' hqq
          · have : q' = q := Fin.ext (by simp [hq]; omega)
            rw [this]; exact ⟨sy, hsy, hsyp⟩
        · rw [Function.update_of_ne hvx] at hq'
          exact hI.scan v hv q' hq'
      fin := fun v hv hvL => by
        have hvx : v ≠ x := fun e => hvL (by simp [e])
        rw [Function.update_of_ne hvx]
        exact hI.fin v ((hOcc v).1 hv) hvL
      c0 := fun v hv => by
        have hvx : v ≠ x := fun e => hv ((hOcc v).2 (e ▸ hI.occX))
        rw [Function.update_of_ne hvx]
        exact hI.c0 v (fun h => hv ((hOcc v).2 h))
      hQ := hI.hQ
      ht := by rw [sum_update_succ, hI.ht]; ring }
  · -- a new node: the agent with label `k - g` settles there
    have hyR : ∀ a, R.lab a < k - g → R.pos t a ≠ y := fun a ha e => hocc ⟨a, ha, e⟩
    obtain ⟨nw, hnw⟩ := R.lab_surj (show k - g < k by omega)
    set rs : St := { r1 with ph := 4, p := r1.p + 1, f := 0 } with hrs
    set r2 : St := { r1 with ph := 1, g := r1.g - 1, i := 0 } with hr2
    have hc1 : ∀ a, k - g ≤ R.lab a → cnt (R.pos (t + 1)) a = g := by
      intro a ha
      apply R.cnt_grp hgk.le
      intro a'
      rw [(G1 a ha).1]
      constructor
      · intro h
        by_contra h'
        exact hyR a' (by omega) ((S1 a' (by omega)).1.symm.trans h)
      · intro h; exact (G1 a' h).1
    have G2 : ∀ a, k - g ≤ R.lab a → R.pos (t + 2) a = y ∧
        R.st (t + 2) a = if R.lab a = k - g then rs else r2 := by
      intro a ha
      obtain ⟨hp, hs⟩ := G1 a ha
      by_cases hl : R.lab a = k - g
      · have h : step D (R.G.degree (R.pos (t + 1) a)) (R.G.rev (R.pos (t + 1) a))
            (cnt (R.pos (t + 1)) a) (R.lab a) (R.st (t + 1) a) = (rs, .stay) := by
          rw [hc1 a ha, hs]; exact step_settle rfl (by simp [hr1, hgg]) (by simp [hr1, hgg, hkk, hl]; omega)
        have := R.adv h
        rw [hp] at this
        exact ⟨this.1, by rw [this.2, ite_eq_left hl]⟩
      · have h : step D (R.G.degree (R.pos (t + 1) a)) (R.G.rev (R.pos (t + 1) a))
            (cnt (R.pos (t + 1)) a) (R.lab a) (R.st (t + 1) a) = (r2, .stay) := by
          rw [hc1 a ha, hs]; exact step_go rfl (by simp [hr1, hgg]) (by simp [hr1, hgg, hkk]; omega)
        have := R.adv h
        rw [hp] at this
        exact ⟨this.1, by rw [this.2, ite_eq_right hl]⟩
    have S2 : ∀ a, R.lab a < k - g → R.pos (t + 2) a = R.pos t a ∧ (R.st (t + 2) a).ph = 4 ∧
        (R.st (t + 2) a).p = pp (R.pos t a) ∧ (R.st (t + 2) a).f = 0 := by
      intro a ha
      obtain ⟨h1, h2, h3, h4⟩ := S1 a ha
      have := set_alone (R := R) h2 (by
          intro b hb
          rw [h1] at hb
          by_cases h' : k - g ≤ R.lab b
          · rw [(G1 b h').1] at hb; exact absurd hb.symm (hyR a ha)
          · rw [(S1 b (by omega)).1] at hb; exact hI.dist b a (by omega) ha hb)
      rw [h1] at this
      exact ⟨this.1, this.2.1, this.2.2.1.trans h3, this.2.2.2⟩
    have hnwg : k - g ≤ R.lab nw := by omega
    by_cases hg2 : g = 1
    · -- the last agent settled
      left
      subst hg2
      have hgrp1 : ∀ a, k - 1 ≤ R.lab a → a = nw := fun a ha =>
        R.hlab (by have := R.hlabk a; omega)
      refine ⟨fun a => ?_, fun a b h => ?_⟩
      · by_cases ha : k - 1 ≤ R.lab a
        · rw [(G2 a ha).2, ite_eq_left (by rw [hgrp1 a ha, hnw])]
        · exact (S2 a (by omega)).2.1
      · by_cases ha : k - 1 ≤ R.lab a <;> by_cases hb : k - 1 ≤ R.lab b
        · rw [hgrp1 a ha, hgrp1 b hb]
        · rw [(G2 a ha).1, (S2 b (by omega)).1] at h; exact absurd h.symm (hyR b (by omega))
        · rw [(G2 b hb).1, (S2 a (by omega)).1] at h; exact absurd h (hyR a (by omega))
        · exact hI.dist a b (by omega) (by omega) (by rw [← (S2 a (by omega)).1, ← (S2 b (by omega)).1]; exact h)
    · right
      have hkg : k - (g - 1) = k - g + 1 := by omega
      have hOcc : ∀ v, R.Occ (t + 2) (g - 1) v ↔ (R.Occ t g v ∨ v = y) := by
        intro v
        constructor
        · rintro ⟨a, ha, hp⟩
          by_cases h' : R.lab a < k - g
          · exact Or.inl ⟨a, h', (S2 a h').1.symm.trans hp⟩
          · exact Or.inr (hp.symm.trans (G2 a (by omega)).1)
        · rintro (⟨a, ha, hp⟩ | rfl)
          · exact ⟨a, by omega, (S2 a ha).1.trans hp⟩
          · exact ⟨nw, by omega, (G2 nw hnwg).1⟩
      have hyx' : y ∉ x :: L := fun h => hocc (hI.occL y h)
      have hcy : c y = 0 := hI.c0 y hocc
      refine ⟨y, x :: L, Function.update c x (c x + 1),
        Function.update pp y ((R.G.rev x q).val + 1), g - 1, Q, r2, ?_⟩
      exact {
        hg1 := by omega
        hgk := by omega
        grp := fun a ha => by
          have h1 : k - g ≤ R.lab a := by omega
          have h2 : R.lab a ≠ k - g := by omega
          rw [(G2 a h1).1, (G2 a h1).2, ite_eq_right h2]; exact ⟨rfl, rfl⟩
        hr := by
          simp [hr2, hr1, hkk, hgg, Function.update_of_ne hyx, hcy]
        set := fun a ha => by
          by_cases h' : R.lab a < k - g
          · obtain ⟨h1, h2, h3, -⟩ := S2 a h'
            rw [h1, Function.update_of_ne (hyR a h')]; exact ⟨h2, h3⟩
          · have hl : R.lab a = k - g := by omega
            rw [(G2 a (by omega)).1, (G2 a (by omega)).2, ite_eq_left hl]
            simp [hrs, hr1]
        dist := fun a b ha hb h => by
          by_cases ha' : R.lab a < k - g <;> by_cases hb' : R.lab b < k - g
          · exact hI.dist a b ha' hb' (by rw [← (S2 a ha').1, ← (S2 b hb').1]; exact h)
          · rw [(G2 b (by omega)).1, (S2 a ha').1] at h; exact absurd h (hyR a ha')
          · rw [(G2 a (by omega)).1, (S2 b hb').1] at h; exact absurd h.symm (hyR b hb')
          · exact R.hlab (by omega)
        fx := fun a ha hx => by
          by_cases h' : R.lab a < k - g
          · exact absurd ((S2 a h').1.symm.trans hx) (hyR a h')
          · rw [(G2 a (by omega)).2, ite_eq_left (by omega)]
        stk := by
          refine ⟨⟨fun e => hocc (e ▸ hI.occRoot), by simp, ?_⟩, ?_⟩
          · simp only [Function.update_self, Nat.add_sub_cancel]
            refine ⟨(R.G.rev x q).isLt, hrev, ?_, ?_⟩
            · exact hback
            · simp only [Fin.eta]; rw [hrr]
          · refine stk_congr _ hI.stk (fun v hv => ?_) (fun v hv => ?_)
            · rw [Function.update_of_ne (by rintro rfl; exact hyx' hv)]
            · simp only [List.tail_cons] at hv
              rw [Function.update_of_ne (by rintro rfl; exact hstx hv)]
        nodup := List.nodup_cons.mpr ⟨hyx', hI.nodup⟩
        occL := fun v hv => by
          rw [hOcc]
          rcases List.mem_cons.mp hv with rfl | hv
          · exact Or.inr rfl
          · exact Or.inl (hI.occL v hv)
        cle := fun v => by
          by_cases hv : v = x
          · subst hv; simp; omega
          · rw [Function.update_of_ne hv]; exact hI.cle v
        scan := fun v hv q' hq' => by
          rw [hOcc] at hv ⊢
          rcases hv with hv | rfl
          · by_cases hvx : v = x
            · subst hvx
              simp only [Function.update_self] at hq'
              by_cases hqq : q'.val < c v
              · exact Or.inl (hI.scan v hv q' hqq)
              · have : q' = q := Fin.ext (by simp [hq]; omega)
                rw [this]; exact Or.inr rfl
            · rw [Function.update_of_ne hvx] at hq'
              exact Or.inl (hI.scan v hv q' hq')
          · rw [Function.update_of_ne hyx, hcy] at hq'; omega
        fin := fun v hv hvL => by
          rw [hOcc] at hv
          have hvy : v ≠ y := fun e => hvL (by simp [e])
          have hvx : v ≠ x := fun e => hvL (by simp [e])
          rw [Function.update_of_ne hvx]
          exact hI.fin v (hv.resolve_right hvy) (fun h => hvL (List.mem_cons_of_mem _ h))
        c0 := fun v hv => by
          rw [hOcc] at hv
          have hvx : v ≠ x := fun e => hv (Or.inl (e ▸ hI.occX))
          rw [Function.update_of_ne hvx]
          exact hI.c0 v (fun h => hv (Or.inl h))
        hQ := by have := hI.hQ; simp only [List.length_cons] at this ⊢; omega
        ht := by rw [sum_update_succ, hI.ht]; ring }

/-! ## A backtrack: the signalling of the parent port -/

theorem mod_two_pow_succ' (x m : ℕ) :
    x % 2 ^ (m + 1) = x % 2 ^ m + if x.testBit m then 2 ^ m else 0 := by
  rw [Nat.mod_pow_succ, Nat.testBit_eq_decide_div_mod_eq]
  have := Nat.mod_two_eq_zero_or_one (x / 2 ^ m)
  split_ifs with h <;> simp at h <;> rcases this with h' | h' <;> simp_all

theorem sig_even {D : ℕ} {arr : Fin D → Fin D} {s : St} (q : Fin D) (hp : s.p - 1 = q.val)
    (hj : s.j < 2 * nbits D) (he : s.j % 2 = 0) :
    sig D arr s = if q.val.testBit (s.j / 2) then
      ({ s with ph := 5, j := s.j + 1, a := (arr q).val }, .leave q)
      else ({ s with ph := 5, j := s.j + 1 }, .stay) := by
  obtain ⟨q, hq⟩ := q
  simp only at hp ⊢
  unfold sig
  simp only [hj, he, hp, hq, ite_true, dite_true]

theorem sig_odd {D : ℕ} {arr : Fin D → Fin D} {s : St} (q : Fin D) (ha : s.a = q.val)
    (hj : s.j < 2 * nbits D) (ho : s.j % 2 = 1) :
    sig D arr s = if (s.p - 1).testBit (s.j / 2) then
      ({ s with ph := 5, j := s.j + 1 }, .leave q)
      else ({ s with ph := 5, j := s.j + 1 }, .stay) := by
  obtain ⟨q, hq⟩ := q
  simp only at ha ⊢
  have : ¬ s.j % 2 = 0 := by omega
  unfold sig
  simp only [hj, this, ha, hq, ite_true, ite_false, dite_true]

theorem sig_end {D : ℕ} {arr : Fin D → Fin D} {s : St} (hj : ¬ s.j < 2 * nbits D) :
    sig D arr s = ({ s with ph := 4, j := 0, f := 0 }, .stay) := by
  unfold sig; simp [hj]

/-- The context of a backtrack from `x` (round `t0` an explore round): the settled agent `sx` of
`x`, its parent port `P`, the parent `u` and its settled agent `su`. -/
structure BCtx (R : SRun n D k) (t0 : ℕ) (x u : Fin n) (sx su : Fin k) (g : ℕ) (P : Fin D) :
    Prop where
  hg1 : 1 ≤ g
  hgk : g < k
  dist : ∀ a b, R.lab a < k - g → R.lab b < k - g → R.pos t0 a = R.pos t0 b → a = b
  hsx : R.lab sx < k - g
  hsxp : R.pos t0 sx = x
  hsu : R.lab su < k - g
  hsup : R.pos t0 su = u
  hP : P.val < R.G.degree x
  hu : R.G.nbr x P = u
  hux : u ≠ x

/-- A configuration of the backtrack: the group at `x`, the settled agents at their nodes, `sx`
at `z`. -/
def Cfg (R : SRun n D k) (t0 : ℕ) (x : Fin n) (sx : Fin k) (g : ℕ) (pos' : Fin k → Fin n)
    (z : Fin n) : Prop :=
  (∀ a, k - g ≤ R.lab a → pos' a = x) ∧ (∀ a, R.lab a < k - g → a ≠ sx → pos' a = R.pos t0 a) ∧
    pos' sx = z

theorem BCtx.sxsu {R : SRun n D k} {t0 : ℕ} {x u : Fin n} {sx su : Fin k} {g : ℕ} {P : Fin D}
    (hB : R.BCtx t0 x u sx su g P) : su ≠ sx := by
  intro e; have := hB.hsup; rw [e, hB.hsxp] at this; exact hB.hux this.symm

theorem cfg_grp_home {R : SRun n D k} {t0 : ℕ} {x u : Fin n} {sx su : Fin k} {g : ℕ} {P : Fin D}
    (hB : R.BCtx t0 x u sx su g P) {pos' : Fin k → Fin n} (hc : R.Cfg t0 x sx g pos' x) {a : Fin k}
    (ha : k - g ≤ R.lab a) : cnt pos' a = g + 1 := by
  apply R.cnt_grp_one hB.hgk.le hB.hsx
  intro a'
  rw [hc.1 a ha]
  constructor
  · intro h
    by_cases h' : k - g ≤ R.lab a'
    · exact Or.inl h'
    · right
      by_contra hne
      have := (hc.2.1 a' (by omega) hne).symm.trans h
      exact hne (hB.dist a' sx (by omega) hB.hsx (this.trans hB.hsxp.symm))
  · rintro (h | rfl)
    · exact hc.1 a' h
    · exact hc.2.2

theorem cfg_sx_home {R : SRun n D k} {t0 : ℕ} {x u : Fin n} {sx su : Fin k} {g : ℕ} {P : Fin D}
    (hB : R.BCtx t0 x u sx su g P) {pos' : Fin k → Fin n} (hc : R.Cfg t0 x sx g pos' x) :
    cnt pos' sx = g + 1 := by
  obtain ⟨a, ha⟩ := R.lab_surj (show k - g < k by have := hB.hg1; have := hB.hgk; omega)
  rw [← cfg_grp_home hB hc (a := a) (by omega)]
  unfold cnt; rw [hc.2.2, hc.1 a (by omega)]

theorem cfg_grp_away {R : SRun n D k} {t0 : ℕ} {x u : Fin n} {sx su : Fin k} {g : ℕ} {P : Fin D}
    (hB : R.BCtx t0 x u sx su g P) {pos' : Fin k → Fin n} (hc : R.Cfg t0 x sx g pos' u)
    {a : Fin k} (ha : k - g ≤ R.lab a) : cnt pos' a = g := by
  apply R.cnt_grp hB.hgk.le
  intro a'
  rw [hc.1 a ha]
  constructor
  · intro h
    by_contra h'
    by_cases hs : a' = sx
    · subst hs; rw [hc.2.2] at h; exact hB.hux h
    · have := (hc.2.1 a' (by omega) hs).symm.trans h
      exact hs (hB.dist a' sx (by omega) hB.hsx (this.trans hB.hsxp.symm))
  · exact hc.1 a'

theorem cfg_other {R : SRun n D k} {t0 : ℕ} {x u : Fin n} {sx su : Fin k} {g : ℕ} {P : Fin D}
    (hB : R.BCtx t0 x u sx su g P) {pos' : Fin k → Fin n} {z : Fin n}
    (hc : R.Cfg t0 x sx g pos' z) {a : Fin k} (ha : R.lab a < k - g) (hne : a ≠ sx)
    (hz : R.pos t0 a ≠ z) : cnt pos' a = 1 := by
  have hax : R.pos t0 a ≠ x := fun e => hne (hB.dist a sx ha hB.hsx (e.trans hB.hsxp.symm))
  apply cnt_one
  intro b hb
  rw [hc.2.1 a ha hne] at hb
  by_cases h' : k - g ≤ R.lab b
  · rw [hc.1 b h'] at hb; exact absurd hb.symm hax
  · by_cases hs : b = sx
    · subst hs; rw [hc.2.2] at hb; exact absurd hb.symm hz
    · rw [hc.2.1 b (by omega) hs] at hb; exact hB.dist b a (by omega) ha hb

theorem cfg_su {R : SRun n D k} {t0 : ℕ} {x u : Fin n} {sx su : Fin k} {g : ℕ} {P : Fin D}
    (hB : R.BCtx t0 x u sx su g P) {pos' : Fin k → Fin n} (hc : R.Cfg t0 x sx g pos' u) :
    cnt pos' su = 2 := by
  have hne := hB.sxsu
  apply cnt_two hne
  intro a
  rw [hc.2.1 su hB.hsu hne, hB.hsup]
  constructor
  · intro h
    by_cases h' : k - g ≤ R.lab a
    · rw [hc.1 a h'] at h; exact absurd h.symm hB.hux
    · by_cases hs : a = sx
      · exact Or.inr hs
      · left
        rw [hc.2.1 a (by omega) hs] at h
        exact hB.dist a su (by omega) hB.hsu (h.trans hB.hsup.symm)
  · rintro (rfl | rfl)
    · rw [hc.2.1 _ hB.hsu hne, hB.hsup]
    · exact hc.2.2


theorem sig_odd_zero {D : ℕ} {arr : Fin D → Fin D} {s : St} (hj : s.j < 2 * nbits D)
    (ho : s.j % 2 = 1) (hb : (s.p - 1).testBit (s.j / 2) = false) :
    sig D arr s = ({ s with ph := 5, j := s.j + 1 }, .stay) := by
  have : ¬ s.j % 2 = 0 := by omega
  unfold sig
  simp [hj, this, hb]

theorem adv' (R : SRun n D k) {t : ℕ} {a : Fin k} {v : Fin n} {s s' : St} {c0 : ℕ}
    {act : AgentAct (Fin D)} (hp : R.pos t a = v) (hs : R.st t a = s) (hc : cnt (R.pos t) a = c0)
    (h : step D (R.G.degree v) (R.G.rev v) c0 (R.lab a) s = (s', act)) :
    R.pos (t + 1) a = moveTo R.G v act ∧ R.st (t + 1) a = s' := by
  have := R.adv (t := t) (a := a) (s := s') (act := act) (by rw [hc, hp, hs]; exact h)
  rw [hp] at this; exact this

/-- The state of the backtrack in round `t0 + 1 + 2 m`: the group waits at `x` with the bits
`0, …, m - 1` of `P` read, `sx` at `x` about to send bit `m`. -/
def BW (R : SRun n D k) (t0 : ℕ) (x : Fin n) (sx : Fin k) (g : ℕ) (P : Fin D) (m : ℕ) : Prop :=
  (∃ ρ : St, ρ.ph = 3 ∧ ρ.kk = k ∧ ρ.g = g ∧ ρ.j = 2 * m ∧ ρ.a = P.val % 2 ^ m ∧
      ∀ a, k - g ≤ R.lab a → R.st (t0 + 1 + 2 * m) a = ρ) ∧
    R.Cfg t0 x sx g (R.pos (t0 + 1 + 2 * m)) x ∧
    (R.st (t0 + 1 + 2 * m) sx).p = P.val + 1 ∧
    ((m = 0 ∧ (R.st (t0 + 1 + 2 * m) sx).ph = 4 ∧ (R.st (t0 + 1 + 2 * m) sx).f = 1) ∨
      ((R.st (t0 + 1 + 2 * m) sx).ph = 5 ∧ (R.st (t0 + 1 + 2 * m) sx).j = 2 * m)) ∧
    ∀ a, R.lab a < k - g → a ≠ sx →
      (R.st (t0 + 1 + 2 * m) a).ph = 4 ∧ (R.st (t0 + 1 + 2 * m) a).p = (R.st t0 a).p

/-- The step of `sx` in a round of the backtrack in which it is at `x` with the group. -/
theorem bw_sig {R : SRun n D k} {t0 : ℕ} {x u : Fin n} {sx su : Fin k} {g : ℕ} {P : Fin D}
    (hB : R.BCtx t0 x u sx su g P) {m : ℕ} (hW : R.BW t0 x sx g P m) :
    ∃ σ : St, σ.ph = 5 ∧ σ.p = P.val + 1 ∧ σ.j = 2 * m ∧
      step D (R.G.degree x) (R.G.rev x) (cnt (R.pos (t0 + 1 + 2 * m)) sx) (R.lab sx)
        (R.st (t0 + 1 + 2 * m) sx) = sig D (R.G.rev x) σ := by
  obtain ⟨-, hcfg, hp, hph, -⟩ := hW
  have hc := cfg_sx_home hB hcfg
  rcases hph with ⟨rfl, h4, hf⟩ | ⟨h5, hj⟩
  · refine ⟨{ R.st (t0 + 1 + 2 * 0) sx with ph := 5, j := 0 }, rfl, hp, rfl, ?_⟩
    exact step_set_trig h4 (by rw [hc]; have := hB.hg1; omega) hf (by rw [hp]; omega)
  · exact ⟨_, h5, hp, hj, step_sig h5⟩

/-- **Two rounds of the backtrack**: bit `m` of the parent port is sent and read. -/
theorem bw_step {R : SRun n D k} {t0 : ℕ} {x u : Fin n} {sx su : Fin k} {g : ℕ} {P : Fin D}
    (hB : R.BCtx t0 x u sx su g P) {m : ℕ} (hm : m < nbits D) (hW : R.BW t0 x sx g P m) :
    R.BW t0 x sx g P (m + 1) := by
  obtain ⟨σ, hσ5, hσp, hσj, hσ⟩ := bw_sig hB hW
  obtain ⟨⟨ρ, hρ3, hρk, hρg, hρj, hρa, hρ⟩, hcfg, -, -, hoth⟩ := hW
  set t1 := t0 + 1 + 2 * m with ht1
  have e : t0 + 1 + 2 * (m + 1) = t1 + 1 + 1 := by omega
  rw [BW, e]
  have hσP : σ.p - 1 = P.val := by omega
  -- round `t1`
  have hG1 : ∀ a, k - g ≤ R.lab a →
      R.pos (t1 + 1) a = x ∧ R.st (t1 + 1) a = { ρ with j := ρ.j + 1 } := by
    intro a ha
    have := R.adv' (hcfg.1 a ha) (hρ a ha) rfl
      (step_wait_even hρ3 (by omega) (by omega))
    exact ⟨this.1, this.2⟩
  have hO1 : ∀ a, R.lab a < k - g → a ≠ sx →
      R.pos (t1 + 1) a = R.pos t0 a ∧ (R.st (t1 + 1) a).ph = 4 ∧
        (R.st (t1 + 1) a).p = (R.st t0 a).p ∧ (R.st (t1 + 1) a).f = 0 := by
    intro a ha hne
    have hax : R.pos t0 a ≠ x := fun e => hne (hB.dist a sx ha hB.hsx (e.trans hB.hsxp.symm))
    have hc := cfg_other hB hcfg ha hne hax
    obtain ⟨h4, hp⟩ := hoth a ha hne
    have := R.adv' (hcfg.2.1 a ha hne) rfl hc (step_set_one h4 rfl)
    rw [this.1, this.2]
    exact ⟨rfl, h4, hp, rfl⟩
  have hσ' := hσ.trans (sig_even P hσP (by omega) (by omega))
  have hjm : σ.j / 2 = m := by omega
  rw [hjm] at hσ'
  cases hbit : P.val.testBit m
  · -- bit `0`: `sx` stays
    rw [hbit, ite_eq_right (by simp)] at hσ'
    obtain ⟨hsx1, hsxs1⟩ := R.adv' hcfg.2.2 rfl rfl hσ'
    simp only [moveTo] at hsx1
    have hcfg1 : R.Cfg t0 x sx g (R.pos (t1 + 1)) x :=
      ⟨fun a ha => (hG1 a ha).1, fun a ha hne => (hO1 a ha hne).1, hsx1⟩
    -- round `t1 + 1`
    have hG2 : ∀ a, k - g ≤ R.lab a →
        R.pos (t1 + 1 + 1) a = x ∧ R.st (t1 + 1 + 1) a = { ρ with j := ρ.j + 1 + 1 } := by
      intro a ha
      have := R.adv' (hG1 a ha).1 (hG1 a ha).2 (cfg_grp_home hB hcfg1 ha)
        (step_wait_zero (by simp [hρ3]) (by simp; omega) (by simp [hρg]))
      exact ⟨this.1, this.2⟩
    have hst2 : step D (R.G.degree x) (R.G.rev x) (cnt (R.pos (t1 + 1)) sx) (R.lab sx)
        { σ with ph := 5, j := σ.j + 1 } = ({ σ with ph := 5, j := σ.j + 1 + 1 }, .stay) :=
      (step_sig rfl).trans (sig_odd_zero (by simp; omega) (by simp; omega)
        (by simp only; rw [hσP, show (σ.j + 1) / 2 = m by omega]; exact hbit))
    have hsx2 := R.adv' hsx1 hsxs1 rfl hst2
    simp only [moveTo] at hsx2
    refine ⟨⟨{ ρ with j := ρ.j + 1 + 1 }, hρ3, hρk, hρg, by simp; omega, ?_, fun a ha => (hG2 a ha).2⟩,
      ⟨fun a ha => (hG2 a ha).1, fun a ha hne => ?_, hsx2.1⟩, by rw [hsx2.2]; simp [hσp],
      Or.inr ⟨by rw [hsx2.2], by rw [hsx2.2]; simp; omega⟩, fun a ha hne => ?_⟩
    · simp [hρa, mod_two_pow_succ', hbit]
    · obtain ⟨h1, h2, h3, h4⟩ := hO1 a ha hne
      have hax : R.pos t0 a ≠ x := fun e => hne (hB.dist a sx ha hB.hsx (e.trans hB.hsxp.symm))
      have := set_alone (R := R) (t := t1 + 1) h2 (fun b hb => by
        rw [h1] at hb
        have := cfg_other hB hcfg1 ha hne hax
        unfold cnt at this
        have hm : b ∈ Finset.univ.filter (fun b' => R.pos (t1 + 1) b' = R.pos (t1 + 1) a) := by
          simp [hb, h1]
        rw [Finset.card_eq_one] at this
        obtain ⟨w, hw⟩ := this
        have ha' : a ∈ Finset.univ.filter (fun b' => R.pos (t1 + 1) b' = R.pos (t1 + 1) a) := by simp
        rw [hw] at hm ha'; simp at hm ha'; rw [hm, ha'])
      exact this.1.trans h1
    · obtain ⟨h1, h2, h3, h4⟩ := hO1 a ha hne
      have hc := cfg_other hB hcfg1 ha hne (fun e => hne (hB.dist a sx ha hB.hsx (e.trans hB.hsxp.symm)))
      have := R.adv' rfl rfl hc (step_set_one h2 rfl)
      rw [this.2]; exact ⟨h2, h3⟩
  · -- bit `1`: `sx` visits `u` and comes back
    rw [hbit, ite_eq_left rfl] at hσ'
    obtain ⟨hsx1, hsxs1⟩ := R.adv' hcfg.2.2 rfl rfl hσ'
    simp only [moveTo, hB.hu] at hsx1
    have hcfg1 : R.Cfg t0 x sx g (R.pos (t1 + 1)) u :=
      ⟨fun a ha => (hG1 a ha).1, fun a ha hne => (hO1 a ha hne).1, hsx1⟩
    -- round `t1 + 1`
    have hG2 : ∀ a, k - g ≤ R.lab a →
        R.pos (t1 + 1 + 1) a = x ∧ R.st (t1 + 1 + 1) a =
          { ρ with j := ρ.j + 1 + 1, a := ρ.a + 2 ^ ((ρ.j + 1) / 2) } := by
      intro a ha
      have := R.adv' (hG1 a ha).1 (hG1 a ha).2 (cfg_grp_away hB hcfg1 ha)
        (step_wait_one (by simp [hρ3]) (by simp; omega) (by simp; omega) (by simp [hρg]))
      exact ⟨this.1, this.2⟩
    have hrv : (R.G.rev x P).val < R.G.degree u := by rw [← hB.hu]; exact R.G.rev_valid x P hB.hP
    have hst2 : step D (R.G.degree u) (R.G.rev u) (cnt (R.pos (t1 + 1)) sx) (R.lab sx)
        { σ with ph := 5, j := σ.j + 1, a := (R.G.rev x P).val } =
          ({ σ with ph := 5, j := σ.j + 1 + 1, a := (R.G.rev x P).val }, .leave (R.G.rev x P)) := by
      rw [step_sig rfl, sig_odd (R.G.rev x P) rfl (by simp; omega) (by simp; omega)]
      simp only
      rw [hσP, show (σ.j + 1) / 2 = m by omega, hbit, ite_eq_left rfl]
    have hsx2 := R.adv' hsx1 hsxs1 rfl hst2
    have hback : R.G.nbr u (R.G.rev x P) = x := by rw [← hB.hu]; exact R.G.rev_spec x P hB.hP
    simp only [moveTo, hback] at hsx2
    have hO2 : ∀ a, R.lab a < k - g → a ≠ sx →
        R.pos (t1 + 1 + 1) a = R.pos t0 a ∧ (R.st (t1 + 1 + 1) a).ph = 4 ∧
          (R.st (t1 + 1 + 1) a).p = (R.st t0 a).p := by
      intro a ha hne
      obtain ⟨h1, h2, h3, h4⟩ := hO1 a ha hne
      by_cases hsu : a = su
      · subst hsu
        have := set_company (R := R) (t := t1 + 1) h2 (by rw [cfg_su hB hcfg1]) h4
        exact ⟨this.1.trans h1, this.2.1, this.2.2.trans h3⟩
      · have hz : R.pos t0 a ≠ u := fun e => hsu (hB.dist a su ha hB.hsu (e.trans hB.hsup.symm))
        have hc := cfg_other hB hcfg1 ha hne hz
        have := R.adv' h1 rfl hc (step_set_one h2 rfl)
        simp only [moveTo] at this
        rw [this.2]; exact ⟨this.1, h2, h3⟩
    refine ⟨⟨{ ρ with j := ρ.j + 1 + 1, a := ρ.a + 2 ^ ((ρ.j + 1) / 2) }, hρ3, hρk, hρg,
      by simp; omega, ?_, fun a ha => (hG2 a ha).2⟩,
      ⟨fun a ha => (hG2 a ha).1, fun a ha hne => (hO2 a ha hne).1, hsx2.1⟩,
      by rw [hsx2.2]; simp [hσp],
      Or.inr ⟨by rw [hsx2.2], by rw [hsx2.2]; simp; omega⟩,
      fun a ha hne => ⟨(hO2 a ha hne).2.1, (hO2 a ha hne).2.2⟩⟩
    simp only
    rw [hρa, mod_two_pow_succ', hbit, ite_eq_left rfl, show (ρ.j + 1) / 2 = m by omega]
theorem bw_all {R : SRun n D k} {t0 : ℕ} {x u : Fin n} {sx su : Fin k} {g : ℕ} {P : Fin D}
    (hB : R.BCtx t0 x u sx su g P) (h0 : R.BW t0 x sx g P 0) :
    ∀ m, m ≤ nbits D → R.BW t0 x sx g P m := by
  intro m
  induction m with
  | zero => intro _; exact h0
  | succ m ih => intro hm; exact bw_step hB (by omega) (ih (by omega))

theorem nbits_pos (D : ℕ) : 1 ≤ nbits D := by unfold nbits; omega

/-- **A backtrack**: the scan of `x` is over and `x` is not the root: after `2 B + 2` rounds the
group explores the parent `u` of `x`, after the port that leads to `x`. -/
theorem Inv.back {R : SRun n D k} {t : ℕ} {x : Fin n} {L : List (Fin n)} {c pp : Fin n → ℕ} {g Q : ℕ}
    {r : St} (hI : R.Inv t x L c pp g Q r) (hend : R.G.degree x ≤ c x) {u : Fin n}
    {L' : List (Fin n)} (hL : L = u :: L') :
    ∃ r', R.Inv (t + (2 * nbits D + 2)) u L' c pp g (Q + 1) r' := by
  subst hL
  obtain ⟨hph1, hkk, hgg, hii⟩ := hI.hr
  have hg1 := hI.hg1
  have hgk := hI.hgk
  obtain ⟨⟨hxr, hpp1, hPD, hPdeg, hPu, hcu⟩, hstk'⟩ := hI.stk
  set P : Fin D := ⟨pp x - 1, hPD⟩ with hP
  have hux : u ≠ x := by
    intro e; have := hI.nodup; rw [e] at this; simp at this
  obtain ⟨sx, hsx, hsxp⟩ := hI.occX
  obtain ⟨su, hsu, hsup⟩ := hI.occL u (by simp)
  have hB : R.BCtx t x u sx su g P :=
    ⟨hg1, hgk, hI.dist, hsx, hsxp, hsu, hsup, hPdeg, hPu, hux⟩
  -- round `t`: the scan of `x` is over
  set ρ : St := { r with ph := 3, j := 0, a := 0 } with hρ
  have G1 : ∀ a, k - g ≤ R.lab a → R.pos (t + 1) a = x ∧ R.st (t + 1) a = ρ := by
    intro a ha
    obtain ⟨hp, hs⟩ := hI.grp a ha
    have := R.adv' hp hs rfl (step_scan_end hph1 (by rw [hii]; exact hend))
    exact ⟨this.1, this.2⟩
  have hW0 : R.BW t x sx g P 0 := by
    simp only [BW, Nat.mul_zero, Nat.add_zero]
    refine ⟨⟨ρ, rfl, by simp [hρ, hkk], by simp [hρ, hgg], rfl, (Nat.mod_one _).symm, fun a ha => (G1 a ha).2⟩,
      ⟨fun a ha => (G1 a ha).1, fun a ha _ => (hI.set_round ha).1, ?_⟩, ?_, ?_, ?_⟩
    · rw [(hI.set_round hsx).1, hsxp]
    · rw [(hI.set_round hsx).2]; simp only
      rw [(hI.set sx hsx).2, hsxp]; simp [hP]; omega
    · left; refine ⟨by trivial, ?_, ?_⟩
      · rw [(hI.set_round hsx).2]; exact (hI.set sx hsx).1
      · rw [(hI.set_round hsx).2]; simp [hsxp]
    · intro a ha _
      rw [(hI.set_round ha).2]; exact ⟨(hI.set a ha).1, rfl⟩
  have hWB := bw_all hB hW0 (nbits D) le_rfl
  obtain ⟨⟨ρ', hρ3, hρk, hρg, hρj, hρa, hρ'⟩, hcfg, hsxp', hsxph, hoth⟩ := hWB
  set t1 := t + 1 + 2 * nbits D with ht1
  have hBpos := nbits_pos D
  have hPa : ρ'.a = P.val := by
    rw [hρa]; exact Nat.mod_eq_of_lt (P.isLt.trans (lt_two_pow_nbits D))
  -- the last round: the group leaves to `u`, `sx` is settled again
  have G2 : ∀ a, k - g ≤ R.lab a → R.pos (t1 + 1) a = u ∧
      R.st (t1 + 1) a = { ρ' with ph := 1, i := (R.G.rev x P).val + 1 } := by
    intro a ha
    have := R.adv' (hcfg.1 a ha) (hρ' a ha) rfl (step_wait_end P hρ3 (by omega) hPa)
    simp only [moveTo] at this
    exact ⟨this.1.trans hPu, this.2⟩
  have hsx5 : (R.st t1 sx).ph = 5 ∧ (R.st t1 sx).j = 2 * nbits D := by
    rcases hsxph with ⟨h, -⟩ | h
    · omega
    · exact h
  have SX : R.pos (t1 + 1) sx = x ∧ (R.st (t1 + 1) sx).ph = 4 ∧
      (R.st (t1 + 1) sx).p = pp x ∧ (R.st (t1 + 1) sx).f = 0 := by
    have := R.adv' hcfg.2.2 rfl rfl ((step_sig hsx5.1).trans (sig_end (by omega)))
    simp only [moveTo] at this
    rw [this.2]; refine ⟨this.1, rfl, ?_, rfl⟩
    simp only; rw [hsxp']; simp [hP]; omega
  have OT : ∀ a, R.lab a < k - g → a ≠ sx → R.pos (t1 + 1) a = R.pos t a ∧
      (R.st (t1 + 1) a).ph = 4 ∧ (R.st (t1 + 1) a).p = pp (R.pos t a) ∧ (R.st (t1 + 1) a).f = 0 := by
    intro a ha hne
    have hax : R.pos t a ≠ x := fun e => hne (hI.dist a sx ha hsx (e.trans hsxp.symm))
    have hc := cfg_other hB hcfg ha hne hax
    obtain ⟨h4, hp⟩ := hoth a ha hne
    have := R.adv' (hcfg.2.1 a ha hne) rfl hc (step_set_one h4 rfl)
    simp only [moveTo] at this
    rw [this.2]
    exact ⟨this.1, h4, by rw [hp]; exact (hI.set a ha).2, rfl⟩
  have SA : ∀ a, R.lab a < k - g → R.pos (t1 + 1) a = R.pos t a ∧
      (R.st (t1 + 1) a).ph = 4 ∧ (R.st (t1 + 1) a).p = pp (R.pos t a) ∧
        (R.st (t1 + 1) a).f = 0 := by
    intro a ha
    by_cases hs : a = sx
    · subst hs; rw [hsxp]; exact SX
    · exact OT a ha hs
  have e : t + (2 * nbits D + 2) = t1 + 1 := by omega
  rw [e]
  have hOcc : ∀ v, R.Occ (t1 + 1) g v ↔ R.Occ t g v := occ_congr (fun a ha => (SA a ha).1)
  have hxL : x ∉ u :: L' := (List.nodup_cons.mp hI.nodup).1
  refine ⟨_, {
    hg1 := hg1
    hgk := hgk
    grp := G2
    hr := ⟨rfl, by simp [hρk], by simp [hρg], by simp [hcu]⟩
    set := fun a ha => by
      obtain ⟨h1, h2, h3, -⟩ := SA a ha
      rw [h1]; exact ⟨h2, h3⟩
    dist := fun a b ha hb h => hI.dist a b ha hb (by rw [← (SA a ha).1, ← (SA b hb).1]; exact h)
    fx := fun a ha _ => (SA a ha).2.2.2
    stk := hstk'
    nodup := (List.nodup_cons.mp hI.nodup).2
    occL := fun v hv => (hOcc v).2 (hI.occL v (List.mem_cons_of_mem _ hv))
    cle := hI.cle
    scan := fun v hv q hq => (hOcc _).2 (hI.scan v ((hOcc v).1 hv) q hq)
    fin := fun v hv hvL => by
      by_cases hvx : v = x
      · subst hvx; exact hend
      · refine hI.fin v ((hOcc v).1 hv) ?_
        intro hm
        rcases List.mem_cons.mp hm with h | h
        · exact hvx h
        · exact hvL h
    c0 := fun v hv => hI.c0 v (fun h => hv ((hOcc v).2 h))
    hQ := by have := hI.hQ; simp only [List.length_cons] at this ⊢; omega
    ht := by rw [ht1, hI.ht]; ring }⟩

theorem card_ports_lt (D c : ℕ) (h : c ≤ D) :
    (Finset.univ.filter fun q : Fin D => q.val < c).card = c := by
  rw [← Finset.card_image_of_injective _ Fin.val_injective]
  have : (Finset.univ.filter fun q : Fin D => q.val < c).image Fin.val = Finset.range c := by
    ext m
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
    constructor
    · rintro ⟨q, hq, rfl⟩; exact hq
    · intro hm; exact ⟨⟨m, by omega⟩, hm, rfl⟩
  rw [this, Finset.card_range]

/-- The nodes of the settled agents. -/
def occSet (R : SRun n D k) (t g : ℕ) : Finset (Fin n) :=
  (Finset.univ.filter fun a => R.lab a < k - g).image (R.pos t)

theorem mem_occSet {R : SRun n D k} {t g : ℕ} {v : Fin n} : v ∈ R.occSet t g ↔ R.Occ t g v := by
  simp [occSet, Occ]

theorem card_occSet_le (R : SRun n D k) (t g : ℕ) (hg : g ≤ k) : (R.occSet t g).card ≤ k - g :=
  Finset.card_image_le.trans (R.card_set g hg).le

/-- **The scan of the root never ends** while the group is not empty (`k ≤ n`, connectivity). -/
theorem Inv.root_scan {R : SRun n D k} {t : ℕ} {x : Fin n} {c pp : Fin n → ℕ} {g Q : ℕ}
    {r : St} (hI : R.Inv t x [] c pp g Q r) (hkn : k ≤ n) : c x < R.G.degree x := by
  by_contra hend
  push Not at hend
  have hfull : ∀ v, R.Occ t g v → R.G.degree v ≤ c v := by
    intro v hv
    by_cases hvx : v = x
    · subst hvx; exact hend
    · exact hI.fin v hv (by simpa using hvx)
  have hclos : ∀ v w, R.Occ t g v → PAdj R.G v w → R.Occ t g w := by
    rintro v w hv ⟨q, hq, rfl⟩
    exact hI.scan v hv q (lt_of_lt_of_le hq (hfull v hv))
  have hall : ∀ w, R.Occ t g w := by
    intro w
    have := R.hconn R.root w
    induction this with
    | refl => exact hI.occRoot
    | tail _ hab ih => exact hclos _ _ ih hab
  have hsub : (Finset.univ : Finset (Fin n)) ⊆ R.occSet t g := fun w _ => mem_occSet.2 (hall w)
  have h1 := Finset.card_le_card hsub
  have h2 := R.card_occSet_le t g hI.hgk.le
  rw [Finset.card_univ, Fintype.card_fin] at h1
  have := hI.hg1
  have := hI.hgk
  omega

/-- The scan counts are bounded by the number of other settled nodes. -/
theorem Inv.c_le {R : SRun n D k} {t : ℕ} {x : Fin n} {L : List (Fin n)} {c pp : Fin n → ℕ}
    {g Q : ℕ} {r : St} (hI : R.Inv t x L c pp g Q r) {v : Fin n} (hv : R.Occ t g v) :
    c v ≤ (R.occSet t g).card - 1 := by
  have hcD : c v ≤ D := (hI.cle v).trans (R.G.degree_le v)
  rw [← card_ports_lt D (c v) hcD]
  have hsub : (Finset.univ.filter fun q : Fin D => q.val < c v).image (R.G.nbr v) ⊆
      (R.occSet t g).erase v := by
    intro w hw
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hw
    obtain ⟨q, hq, rfl⟩ := hw
    exact Finset.mem_erase.2 ⟨R.hloop v q (lt_of_lt_of_le hq (hI.cle v)),
      mem_occSet.2 (hI.scan v hv q hq)⟩
  have hinj : Set.InjOn (R.G.nbr v)
      ↑(Finset.univ.filter fun q : Fin D => q.val < c v) := by
    intro p hp q hq e
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hp hq
    by_contra hne
    exact R.G.nbr_inj v p q (lt_of_lt_of_le hp (hI.cle v)) (lt_of_lt_of_le hq (hI.cle v)) hne e
  rw [← Finset.card_image_of_injOn hinj]
  have := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem (mem_occSet.2 hv)] at this
  exact this

/-- The bound on the round of an explore configuration. -/
def Tm (D k : ℕ) : ℕ := 1 + 2 * ((k - 1) * (k - 2)) + (2 * nbits D + 2) * (k - 2)

theorem Inv.t_le {R : SRun n D k} {t : ℕ} {x : Fin n} {L : List (Fin n)} {c pp : Fin n → ℕ}
    {g Q : ℕ} {r : St} (hI : R.Inv t x L c pp g Q r) : t ≤ Tm D k := by
  have hg1 := hI.hg1
  have hgk := hI.hgk
  set S := R.occSet t g
  have hS : S.card ≤ k - g := R.card_occSet_le t g hgk.le
  have hsum : ∑ v, c v ≤ (k - 1) * (k - 2) := by
    have e : ∑ v, c v = ∑ v ∈ S, c v := by
      rw [← Finset.sum_subset (Finset.subset_univ S)]
      intro v _ hv
      exact hI.c0 v (fun h => hv (mem_occSet.2 h))
    rw [e]
    calc ∑ v ∈ S, c v ≤ ∑ _v ∈ S, (S.card - 1) :=
          Finset.sum_le_sum (fun v hv => hI.c_le (mem_occSet.1 hv))
      _ = S.card * (S.card - 1) := by simp
      _ ≤ (k - 1) * (k - 2) := Nat.mul_le_mul (by omega) (by omega)
  have hQ : Q ≤ k - 2 := by have := hI.hQ; simp only [List.length_cons] at this; omega
  have hQ' := Nat.mul_le_mul_left (2 * nbits D + 2) hQ
  rw [hI.ht, Tm]
  omega

/-- From an explore configuration: two rounds later all agents are settled, or a later explore
configuration. -/
theorem Inv.next {R : SRun n D k} {t : ℕ} {x : Fin n} {L : List (Fin n)} {c pp : Fin n → ℕ}
    {g Q : ℕ} {r : St} (hI : R.Inv t x L c pp g Q r) (hkn : k ≤ n) :
    R.Final (t + 2) ∨ ∃ t' x' L' c' pp' g' Q' r', t < t' ∧ R.Inv t' x' L' c' pp' g' Q' r' := by
  by_cases hlt : c x < R.G.degree x
  · rcases hI.probe hlt with h | ⟨x', L', c', pp', g', Q', r', h⟩
    · exact Or.inl h
    · exact Or.inr ⟨_, x', L', c', pp', g', Q', r', by omega, h⟩
  · push Not at hlt
    cases L with
    | nil => exact absurd (hI.root_scan hkn) (by omega)
    | cons u L' =>
      obtain ⟨r', h⟩ := hI.back hlt rfl
      exact Or.inr ⟨_, u, L', c, pp, g, Q + 1, r', by omega, h⟩

theorem final_of_inv (R : SRun n D k) (hkn : k ≤ n) :
    ∀ N t x L c pp g Q r, R.Inv t x L c pp g Q r → Tm D k - t ≤ N →
      ∃ T, T ≤ Tm D k + 2 ∧ R.Final T := by
  intro N
  induction N with
  | zero =>
    intro t x L c pp g Q r hI hN
    have ht := hI.t_le
    rcases hI.next hkn with h | ⟨t', x', L', c', pp', g', Q', r', hlt, h⟩
    · exact ⟨t + 2, by omega, h⟩
    · have := h.t_le; omega
  | succ N ih =>
    intro t x L c pp g Q r hI hN
    have ht := hI.t_le
    rcases hI.next hkn with h | ⟨t', x', L', c', pp', g', Q', r', hlt, h⟩
    · exact ⟨t + 2, by omega, h⟩
    · exact ih t' x' L' c' pp' g' Q' r' h (by have := h.t_le; omega)

/-- Round `0`: everybody at the root sees the count `k`. -/
theorem round0 (R : SRun n D k) (a : Fin k) :
    R.pos 1 a = R.root ∧ R.st 1 a = if R.lab a = 0 then
      ({ ph := 4, kk := k, p := 0, f := 0 } : St) else { ph := 1, kk := k, g := k - 1, i := 0 } := by
  have hc : cnt (R.pos 0) a = k := by
    rw [cnt_eq Finset.univ (fun b => by simp [R.hroot])]; simp
  have := R.hstep 0 a
  rw [hc, R.hinit a, R.hroot a] at this
  by_cases hl : R.lab a = 0
  · simp [step, hl] at this; simp [this, hl, moveTo]
  · simp [step, hl] at this; simp [this, hl, moveTo]

theorem init_inv (R : SRun n D k) (hk : 2 ≤ k) :
    R.Inv 1 R.root [] (fun _ => 0) (fun _ => 0) (k - 1) 0
      { ph := 1, kk := k, g := k - 1, i := 0 } := by
  have hk1 : k - (k - 1) = 1 := by omega
  obtain ⟨a0, ha0⟩ := R.lab_surj (show 0 < k by omega)
  exact {
    hg1 := by omega
    hgk := by omega
    grp := fun a ha => by
      have := R.round0 a
      rw [ite_eq_right (by omega)] at this
      exact this
    hr := ⟨rfl, rfl, rfl, rfl⟩
    set := fun a ha => by
      have := R.round0 a
      rw [ite_eq_left (by omega)] at this
      rw [this.2]; exact ⟨rfl, rfl⟩
    dist := fun a b ha hb _ => R.hlab (by omega)
    fx := fun a ha _ => by
      have := R.round0 a
      rw [ite_eq_left (by omega)] at this
      rw [this.2]
    stk := rfl
    nodup := by simp
    occL := fun v hv => by
      simp only [List.mem_singleton] at hv
      exact ⟨a0, by omega, by rw [hv]; exact (R.round0 a0).1⟩
    cle := fun _ => Nat.zero_le _
    scan := fun v _ q hq => absurd hq (Nat.not_lt_zero _)
    fin := fun v ⟨a, ha, hp⟩ hv => by
      rw [← hp, (R.round0 a).1] at hv; simp at hv
    c0 := fun _ _ => rfl
    hQ := by simp; omega
    ht := by simp }

/-- Settled agents on distinct nodes stay settled and do not move. -/
theorem Final.succ {R : SRun n D k} {t : ℕ} (h : R.Final t) :
    R.Final (t + 1) ∧ R.pos (t + 1) = R.pos t := by
  have hm : ∀ a, R.pos (t + 1) a = R.pos t a ∧ (R.st (t + 1) a).ph = 4 := by
    intro a
    have := set_alone (R := R) (h.1 a) (fun b hb => h.2 b a hb)
    exact ⟨this.1, this.2.1⟩
  have hp : R.pos (t + 1) = R.pos t := funext fun a => (hm a).1
  refine ⟨⟨fun a => (hm a).2, fun a b e => h.2 a b (by rw [← hp]; exact e)⟩, hp⟩

theorem Final.stable {R : SRun n D k} {T : ℕ} (h : R.Final T) :
    ∀ s, R.Final (T + s) ∧ R.pos (T + s) = R.pos T := by
  intro s
  induction s with
  | zero => exact ⟨h, rfl⟩
  | succ s ih =>
    obtain ⟨h1, h2⟩ := ih.1.succ
    exact ⟨h1, h2.trans ih.2⟩

theorem exists_final (R : SRun n D k) (hkn : k ≤ n) : ∃ T, T ≤ Tm D k + 2 ∧ R.Final T := by
  by_cases hk : 2 ≤ k
  · exact R.final_of_inv hkn _ _ _ _ _ _ _ _ _ (R.init_inv hk) le_rfl
  · have hk1 : k = 1 := by have := R.hk; omega
    refine ⟨1, by unfold Tm; omega, fun a => ?_, fun a b _ => ?_⟩
    · have := R.round0 a
      rw [ite_eq_left (by have := R.hlabk a; omega)] at this
      rw [this.2]
    · subst hk1; exact Subsingleton.elim a b

theorem tm_bound (D k : ℕ) : Tm D k + 2 ≤ 3 * k * k + (k - 1) * (2 * Nat.log2 D + 12) + 4 := by
  unfold Tm nbits
  set L := Nat.log2 D
  have h1 : (k - 1) * (k - 2) ≤ k * k := Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _)
  have h2 : (2 * (L + 1) + 2) * (k - 2) ≤ (2 * L + 12) * (k - 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  have h3 : 3 * k * k = 3 * (k * k) := by ring
  rw [h3, mul_comm (k - 1) (2 * L + 12)]
  generalize (k - 1) * (k - 2) = A at *
  generalize k * k = K at *
  generalize (2 * (L + 1) + 2) * (k - 2) = X at *
  generalize (2 * L + 12) * (k - 1) = Y at *
  omega


/-! ## Status (hub task 513)

| result | Lean name | status |
|---|---|---|
| the run disperses by round `3 + 2 (k-1)(k-2) + (2 log₂ D + 4)(k-2)` (`Tm D k + 2`), within the stated bound | `SRun.disperses` (via `exists_final`, `tm_bound`) | PROVED |
| the register has at most `8 · size (k + 2 D + 8)` bits | `SRun.reg_size` (via `wf`, `size_enc_le`) | PROVED |

Proof: the explore-round invariant `Inv` (ghost stack, scan counts `c`, backtrack count `Q`,
round `t = 1 + 2 ∑ c + (2 B + 2) Q`); a probe takes two rounds (`Inv.probe`), a backtrack
`2 B + 2` rounds (`Inv.back`, bit by bit `bw_step`); the root's scan never ends (`Inv.root_scan`,
`k ≤ n` and connectivity); `∑ c ≤ (k-1)(k-2)` (`Inv.c_le`: distinct neighbours, `nbr_inj`,
no self-loops `hloop`) and `Q ≤ k - 2`; once all agents are settled on distinct nodes nobody moves
(`Final.stable`). -/

/-- **The silent group DFS disperses** a rooted team of `k ≤ n` agents: from some round
`T ≤ 3 k² + (k - 1) (2 log₂ D + 12) + 4` on, the agents are on pairwise distinct nodes and no
agent moves. -/
theorem disperses (R : SRun n D k) (hkn : k ≤ n) :
    ∃ T, T ≤ 3 * k * k + (k - 1) * (2 * Nat.log2 D + 12) + 4 ∧
      (∀ a b, a ≠ b → R.pos T a ≠ R.pos T b) ∧
      ∀ t, T ≤ t → ∀ a, R.pos t a = R.pos T a := by
  obtain ⟨T, hT, hF⟩ := R.exists_final hkn
  refine ⟨T, hT.trans (tm_bound D k), fun a b hab e => hab (hF.2 a b e), fun t ht a => ?_⟩
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le ht
  rw [(hF.stable s).2]

/-- **The register is small**: every encoded record of the run has at most
`8 · size (k + 2 D + 8)` bits. -/
theorem reg_size (R : SRun n D k) (hkn : k ≤ n) :
    ∀ t i, Nat.size (enc (R.st t i)) ≤ 8 * Nat.size (k + 2 * D + 8) := by
  exact fun t i => size_enc_le D k _ (R.wf t i)

end SRun

end MobilityMatters.Survey.Dispersion.SilentDFS

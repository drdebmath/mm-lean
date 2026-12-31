module

public import MobilityMatters.Survey.SubgraphCountingAgents.TriangleSetupPhases

@[expose] public section

/-!
# timed tree broadcast from the convergecast handoff

| source | Lean name | status |
|---|---|---|
| [Chand2026Triangle] §IV | `exists_widthBroadcast` | PROVED |
-/

namespace MobilityMatters.Survey.SubgraphCountingAgents.TriangleWidthBroadcast

open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.SubgraphCountingAgents.TriangleSpec
open MobilityMatters.Survey.SubgraphCountingAgents.TrianglePhases
open MobilityMatters.Survey.SubgraphCountingAgents.TriangleSetupPhases

/-- The ordered list of child ports, computed in the local rule. -/
def ports (D mask : ℕ) : List (Fin D) :=
  (List.finRange D).filter fun p => mask.testBit p.val

/-- Active payloads use discriminator 1, between the dormant and root formats.
Tag 0 opens a visit, tag 1 waits at home, and tag q+2 returns on port q. -/
def active (mask B clock cursor tag : ℕ) : ℕ :=
  2 * Nat.pair mask (Nat.pair (Nat.pair B (Nat.pair clock (Nat.pair cursor tag))) 1) + 1

/-- The value an agent reports to co-located agents from its register `l.reg`.
Unpairing `l.reg / 2` and taking the second component gives the format pair;
its second component is the discriminator. If that discriminator is `1` (the
`active` format) and the stored `tag` is at least `2`, i.e. the agent is on a
return leg, `sender` returns `Nat.pair B c + 1`, where `B` and `c` are the
`B` and `clock` components stored in the `active` payload. In every other
case, including the dormant and root formats, it returns `0`. -/
def sender {D : ℕ} (l : TMem 1 D) : ℕ :=
  let fmt := (l.reg / 2).unpair.2.unpair
  let body := fmt.1.unpair
  if fmt.2 = 1 ∧ 2 ≤ body.2.unpair.2.unpair.2 then
    Nat.pair body.1 body.2.unpair.1 + 1
  else 0

/-- The timed tree-broadcast local rule, a `TRule 1` acting on degree `D`,
the reverse-port function `rev`, the agent's memory `l` and the multiset `co`
of co-located agents. Let `packet` be `l.reg / 2` unpaired, `fmt` the second
component of `packet` unpaired, and `body` the first component of `fmt`
unpaired; `packet.1` is the child-port mask and `fmt.2` the format
discriminator. In the `active` format (`fmt.2 = 1`), `fmt.1` is the packed
(`B`, `clock`, `cursor`, `tag`) tuple: `B` is `body.1`, and `clock`, `cursor`
and `tag` are packed in `body.2`. Only in the root format, `fmt = (B, n)`, is
`fmt.1` the value `B` itself. The rule stays put when the agent has no entry
port or `l.reg` is even. For a dormant agent (`packet.2 = 0`) it adds the
`sender` values of `co`: on a nonzero sum `msg` it becomes `active` with `B`
equal to `(msg - 1).unpair.1`, clock `(msg - 1).unpair.2 - 1`, and cursor and
tag `0`, staying. For an `active` agent it stays when the clock is `0`;
with tag `0` it visits the next port in `ports D packet.1` at the cursor,
decrementing the clock and advancing the cursor, and leaves on that port with
tag `(rev p).val + 2` (tag `1` and staying when no such port remains); with
any other tag it decrements the clock, resets the tag to `0`, and leaves on
port `tag - 2` when `tag - 2 < D` and `2 ≤ tag`, otherwise staying. For any
other format it becomes `active` with clock `4 * fmt.2 + 4`, cursor `0` and
tag `0`, staying. -/
def protocol : TRule 1 := fun D _ rev l co =>
  let packet := (l.reg / 2).unpair
  let fmt := packet.2.unpair
  let body := fmt.1.unpair
  let write := fun B clock cursor tag => {l with reg := active packet.1 B clock cursor tag}
  if l.mem.entry.isSome = false ∨ l.reg % 2 ≠ 1 then (l, .stay)
  else if packet.2 = 0 then
    let msg := (co.map sender).sum
    if msg = 0 then (l, .stay)
    else ((write (msg - 1).unpair.1 ((msg - 1).unpair.2 - 1) 0 0), .stay)
  else if fmt.2 = 1 then
    let clock := body.2.unpair.1
    let cursor := body.2.unpair.2.unpair.1
    let tag := body.2.unpair.2.unpair.2
    if clock = 0 then (l, .stay)
    else if tag = 0 then
      match (ports D packet.1)[cursor]? with
      | none => (write body.1 (clock - 1) (cursor + 1) 1, .stay)
      | some p => (write body.1 (clock - 1) (cursor + 1) ((rev p).val + 2), .leave p)
    else
      (write body.1 (clock - 1) cursor 0,
        if h : tag - 2 < D ∧ 2 ≤ tag then .leave ⟨tag - 2, h.1⟩ else .stay)
  else (write fmt.1 (4 * fmt.2 + 4) 0 0, .stay)

/-- The width reported by an agent whose broadcast has finished.
Unpairing `l.reg / 2` gives a packet whose second component, unpaired, has
first component `body` and discriminator `fmt.2`; `body` holds the value `B`
and the `clock` among its components. `widthReady` returns `some body.1`
exactly when the agent has an entry port, `l.reg` is odd, the discriminator
is `1` (the `active` format) and the clock is `0`; otherwise it returns
`none`. -/
def widthReady (D : ℕ) (l : TMem 1 D) : Option ℕ :=
  let fmt := (l.reg / 2).unpair.2.unpair
  let body := fmt.1.unpair
  if l.mem.entry.isSome = true ∧ l.reg % 2 = 1 ∧ fmt.2 = 1 ∧ body.2.unpair.1 = 0 then
    some body.1 else none

/-- Halving the odd number `2 * a + 1` recovers `a`; this is how the payload
stored in an odd register is read back by `sender`, `protocol` and
`widthReady`. -/
theorem odd_div (a : ℕ) : (2 * a + 1) / 2 = a := by omega

/-- The odd number `2 * a + 1` has remainder `1` modulo `2`; this is the test
`protocol` and `widthReady` use to recognise an odd, payload-carrying
register. -/
theorem odd_mod (a : ℕ) : (2 * a + 1) % 2 = 1 := by omega

/-- The `active` discriminator pair `Nat.pair a 1` is never `0`: equality
with `0 = Nat.pair 0 0` would force the second components `1` and `0` to be
equal. This distinguishes the `active` format from the dormant format, whose
second component is `0`. -/
theorem active_ne_dormant (a : ℕ) : Nat.pair a 1 ≠ 0 := by
  intro h
  have h' : Nat.pair a 1 = Nat.pair 0 0 := h
  exact (by decide : (1 : ℕ) ≠ 0) (Nat.pair_eq_pair.mp h').2

/-- Under `hn : 2 ≤ n`, the root format's pair `Nat.pair B n` is never `0`:
equality with `0 = Nat.pair 0 0` would force `n = 0`, contradicting `hn`.
This distinguishes the root format from the dormant format, whose second
component is `0`. -/
theorem root_ne_dormant (B n : ℕ) (hn : 2 ≤ n) : Nat.pair B n ≠ 0 := by
  intro h
  have h' : Nat.pair B n = Nat.pair 0 0 := h
  have := (Nat.pair_eq_pair.mp h').2
  omega

/-- The `TMem 1 D` value of an agent at home: it entered through port `q`,
its second memory component is `0`, its label is `lab` and its register is
`reg`. The step lemmas below apply `protocol` and `sender` to agents of this
form. -/
def homeLight {D : ℕ} (q : Fin D) (lab : Option ℕ) (reg : ℕ) : TMem 1 D :=
  ⟨⟨some q, 0⟩, lab, reg⟩

/-- One `protocol` step from the dormant register `2 * Nat.pair m 0 + 1`,
with child-port mask `m`, at home through port `q` with label `lab`, seeing
co-located agents `co`. Under `h`, the sum of their `sender` values is either
`0`, in which case the agent stays dormant, or `Nat.pair B c + 1`, in which
case it adopts the `active` register `active m B (c - 1) 0 0`; in both cases
it stays put. -/
theorem step_dormant {D : ℕ} (deg : ℕ) (rev : Fin D → Fin D) (q : Fin D)
    (lab : Option ℕ) (m B c : ℕ) (co : Multiset (TMem 1 D))
    (h : (co.map sender).sum = 0 ∨ (co.map sender).sum = Nat.pair B c + 1) :
    protocol D deg rev (homeLight q lab (2 * Nat.pair m 0 + 1)) co =
      (homeLight q lab (if (co.map sender).sum = 0 then 2 * Nat.pair m 0 + 1
        else active m B (c - 1) 0 0), .stay) := by
  rcases h with h | h <;> simp [protocol, homeLight, odd_div, odd_mod, Nat.unpair_pair, h]

/-- One `protocol` step from the root register
`2 * Nat.pair m (Nat.pair B n) + 1`, with child-port mask `m`, at home
through port `q` with label `lab`. Under `hn : 2 ≤ n`, the second component
`n` distinguishes this root format from the dormant and `active` formats,
and the agent becomes `active m B (4 * n + 4) 0 0`, staying put, regardless
of the co-located agents `co`. -/
theorem step_root {D : ℕ} (deg : ℕ) (rev : Fin D → Fin D) (q : Fin D)
    (lab : Option ℕ) (m B n : ℕ) (co : Multiset (TMem 1 D)) (hn : 2 ≤ n) :
    protocol D deg rev (homeLight q lab (2 * Nat.pair m (Nat.pair B n) + 1)) co =
      (homeLight q lab (active m B (4 * n + 4) 0 0), .stay) := by
  simp [protocol, homeLight, odd_div, odd_mod, Nat.unpair_pair, root_ne_dormant B n hn,
    show n ≠ 1 by omega]

/-- One `protocol` step from the `active` register `active m B c idx tag`,
with child-port mask `m`, at home through port `q` with label `lab`.
If the clock `c` is `0` the agent stays unchanged. Otherwise, with tag `0`,
it visits the next port in `ports D m` at index `idx`: if there is none it
stays with clock `c - 1`, index `idx + 1` and tag `1`; if the port is `p` it
leaves on `p` with clock `c - 1`, index `idx + 1` and tag `(rev p).val + 2`.
With any other tag it stays on its index, decrements the clock, resets the
tag to `0`, and leaves on port `tag - 2` when `tag - 2 < D` and `2 ≤ tag`,
otherwise staying. The co-located agents `co` do not affect this step. -/
theorem step_active {D : ℕ} (deg : ℕ) (rev : Fin D → Fin D) (q : Fin D)
    (lab : Option ℕ) (m B c idx tag : ℕ) (co : Multiset (TMem 1 D)) :
    protocol D deg rev (homeLight q lab (active m B c idx tag)) co =
      if c = 0 then (homeLight q lab (active m B c idx tag), .stay)
      else if tag = 0 then
        match (ports D m)[idx]? with
        | none => (homeLight q lab (active m B (c - 1) (idx + 1) 1), .stay)
        | some p => (homeLight q lab (active m B (c - 1) (idx + 1) ((rev p).val + 2)), .leave p)
      else (homeLight q lab (active m B (c - 1) idx 0),
        if h : tag - 2 < D ∧ 2 ≤ tag then .leave ⟨tag - 2, h.1⟩ else .stay) := by
  simp [protocol, homeLight, active, odd_div, odd_mod, Nat.unpair_pair, active_ne_dormant]

/-- The `sender` value of an agent at home through port `q` with label `lab`
in the `active` register `active m B c idx tag`: it reports `Nat.pair B c + 1`
when the tag is at least `2` (a return leg), and `0` otherwise. -/
theorem sender_active {D : ℕ} (q : Fin D) (lab : Option ℕ) (m B c idx tag : ℕ) :
    sender (homeLight q lab (active m B c idx tag)) =
      if 2 ≤ tag then Nat.pair B c + 1 else 0 := by
  simp [sender, homeLight, active, odd_div, Nat.unpair_pair]

theorem sender_dormant {D : ℕ} (q : Fin D) (lab : Option ℕ) (m : ℕ) :
    sender (homeLight q lab (2 * Nat.pair m 0 + 1)) = 0 := by
  simp [sender, homeLight, odd_div, Nat.unpair_pair, show Nat.unpair 0 = (0, 0) from rfl]

theorem ready_active {D : ℕ} (q : Fin D) (lab : Option ℕ) (m B c idx tag : ℕ) :
    widthReady D (homeLight q lab (active m B c idx tag)) =
      if c = 0 then some B else none := by
  simp [widthReady, homeLight, active, odd_div, odd_mod, Nat.unpair_pair]

theorem ready_root {D : ℕ} (q : Fin D) (lab : Option ℕ) (m B n : ℕ) (hn : 2 ≤ n) :
    widthReady D (homeLight q lab (2 * Nat.pair m (Nat.pair B n) + 1)) = none := by
  simp [widthReady, homeLight, odd_div, odd_mod, Nat.unpair_pair, show n ≠ 1 by omega]

theorem ready_unmarked (D : ℕ) (l : TMem 1 D)
    (h : l.mem.entry.isSome = false ∨ l.reg % 2 ≠ 1 ∨
      ∃ m, l.reg = 2 * Nat.pair m 0 + 1) : widthReady D l = none := by
  rcases h with h | h | ⟨m, h⟩
  · simp [widthReady, h]
  · simp [widthReady, h]
  · simp [widthReady, h, odd_div, odd_mod, Nat.unpair_pair,
      show Nat.unpair 0 = (0, 0) from rfl]

theorem port_mem {D m : ℕ} {p : Fin D} :
    p ∈ ports D m ↔ m.testBit p.val = true := by
  simp [ports]

theorem port_nodup (D m : ℕ) : (ports D m).Nodup :=
  (List.nodup_finRange D).filter _

theorem idx_of_get {D m s : ℕ} {p : Fin D} (h : (ports D m)[s]? = some p) :
    (ports D m).idxOf p = s := by
  obtain ⟨hs, he⟩ := List.getElem?_eq_some_iff.mp h
  simpa only [he] using (port_nodup D m).idxOf_getElem s hs

theorem start_exists {k : ℕ} (depth : Fin k → ℕ) (parent : Fin k → Fin k)
    (count rank : Fin k → ℕ) (root : Fin k) (hroot : depth root = 0)
    (hd : ∀ i, depth i ≠ 0 → depth (parent i) + 1 = depth i)
    (hr : ∀ i, depth i ≠ 0 → rank i < count (parent i))
    (hc : ∀ i, count i ≤ (Finset.univ.filter fun j => depth j = depth i + 1).card) :
    ∃ start : Fin k → ℕ,
      (∀ i, start i = if depth i = 0 then 0 else start (parent i) + rank i + 1) ∧
      ∀ i, start i + count i ≤ k - 1 := by
  let sched : ℕ → Fin k → ℕ := fun fuel =>
    Nat.rec (fun _ => 0)
      (fun _ prev i => if depth i = 0 then 0 else prev (parent i) + rank i + 1) fuel
  let start := fun i => sched (depth i) i
  have eqn (i : Fin k) :
      start i = if depth i = 0 then 0 else start (parent i) + rank i + 1 := by
    by_cases h : depth i = 0
    · simp [start, h, sched]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h)]
      change sched (depth i) i = sched (depth (parent i)) (parent i) + rank i + 1
      rw [← hd i h]
      change (if depth i = 0 then 0 else sched (depth (parent i)) (parent i) + rank i + 1) = _
      rw [ite_eq_right_of_eq_false _ _ (eq_false h)]
  let lower := fun d => (Finset.univ.filter fun j : Fin k => 0 < depth j ∧ depth j ≤ d)
  have layer (d : ℕ) :
      (lower d).card + (Finset.univ.filter fun j : Fin k => depth j = d + 1).card =
        (lower (d + 1)).card := by
    have hu : lower d ∪ (Finset.univ.filter fun j : Fin k => depth j = d + 1) =
        lower (d + 1) := by
      ext j
      simp only [lower, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    have hj : Disjoint (lower d) (Finset.univ.filter fun j : Fin k => depth j = d + 1) := by
      apply Finset.disjoint_left.mpr
      intro j
      simp only [lower, Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    rw [← hu, Finset.card_union_of_disjoint hj]
  have hs (d : ℕ) (i : Fin k) (hi : depth i = d) : start i ≤ (lower d).card := by
    induction d generalizing i with
    | zero => simp [eqn i, hi]
    | succ d ih =>
      have h : depth i ≠ 0 := by omega
      have hp := hd i h
      have hp' : depth (parent i) = d := by omega
      have hb := ih (parent i) hp'
      have hcount := hc (parent i)
      rw [hp'] at hcount
      have hri := hr i h
      rw [eqn, ite_eq_right_of_eq_false _ _ (eq_false h)]
      have := layer d
      omega
  refine ⟨start, eqn, fun i => ?_⟩
  have hli := layer (depth i)
  have hci := hc i
  have hsi := hs _ i rfl
  have hk : (lower (depth i + 1)).card ≤ k - 1 := by
    have hsub : lower (depth i + 1) ⊆ Finset.univ.erase root := by
      intro j hj
      have hj' := (Finset.mem_filter.mp hj).2.1
      have hne : j ≠ root := by
        intro he
        rw [he, hroot] at hj'
        omega
      simp [hne]
    simpa [Finset.card_erase_of_mem (Finset.mem_univ root)] using Finset.card_le_card hsub
  omega

theorem pair_size {a b L : ℕ} (ha : Nat.size a ≤ L) (hb : Nat.size b ≤ L) :
    Nat.size (Nat.pair a b) ≤ 2 * L := by
  rw [Nat.size_le] at *
  have hm := max_lt ha hb
  calc
    Nat.pair a b < (max a b + 1) ^ 2 := Nat.pair_lt_max_add_one_sq a b
    _ ≤ (2 ^ L) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    _ = 2 ^ (2 * L) := by rw [← pow_mul, mul_comm]

theorem odd_size {a L : ℕ} (ha : Nat.size a ≤ L) : Nat.size (2 * a + 1) ≤ L + 1 := by
  rw [Nat.size_le] at *
  rw [pow_succ]
  omega

theorem broadcast_size (D n B m c idx tag : ℕ) (hn : 2 ≤ n) (hB : B ≤ 6 * Nat.log2 n)
    (hm : m < 2 ^ D) (hc : c ≤ 4 * n + 4) (hi : idx ≤ 2 * n + 2)
    (ht : tag ≤ D + 1) (hD : 0 < D) :
    Nat.size (active m B c idx tag) ≤ 512 * (D * Nat.log2 n) + 512 ∧
    Nat.size (2 * Nat.pair m (Nat.pair B n) + 1) ≤ 512 * (D * Nat.log2 n) + 512 ∧
    Nat.size (2 * Nat.pair m 0 + 1) ≤ 512 * (D * Nat.log2 n) + 512 := by
  have hlog : 1 ≤ Nat.log2 n := Nat.le_log2 (by omega) |>.2 (by omega)
  have hnlt : n < 2 ^ (Nat.log2 n + 1) := Nat.lt_log2_self
  have hnsize : Nat.size n ≤ Nat.log2 n + 1 := Nat.size_le.mpr hnlt
  have hlp : Nat.log2 n < 2 ^ (Nat.log2 n + 1) := by
    have := Nat.log2_le_self n
    omega
  let L := D + Nat.log2 n + 6
  have a : Nat.size m ≤ L := Nat.le_trans (Nat.size_le.mpr hm) (by dsimp [L]; omega)
  have b : Nat.size B ≤ L := by
    apply Nat.le_trans ((Nat.size_le (n := Nat.log2 n + 4)).mpr ?_) (by dsimp [L]; omega)
    rw [show Nat.log2 n + 4 = (Nat.log2 n + 1) + 3 by omega, pow_add]
    norm_num
    omega
  have c' : Nat.size c ≤ L := by
    apply Nat.le_trans ((Nat.size_le (n := Nat.log2 n + 5)).mpr ?_) (by dsimp [L]; omega)
    rw [show Nat.log2 n + 5 = (Nat.log2 n + 1) + 4 by omega, pow_add]
    norm_num
    omega
  have d : Nat.size idx ≤ L := Nat.le_trans (Nat.size_le_size (by omega : idx ≤ c + (4*n+4)))
    (by
      apply Nat.le_trans ((Nat.size_le (n := Nat.log2 n + 5)).mpr ?_) (by dsimp [L]; omega)
      rw [show Nat.log2 n + 5 = (Nat.log2 n + 1) + 4 by omega, pow_add]
      norm_num
      omega)
  have e : Nat.size tag ≤ L := by
    apply Nat.le_trans ((Nat.size_le (n := D + 2)).mpr ?_) (by dsimp [L]; omega)
    have hh : D < 2 ^ D := Nat.lt_two_pow_self
    rw [pow_add]
    norm_num
    omega
  have n' : Nat.size n ≤ L := by dsimp [L]; omega
  have z : Nat.size 0 ≤ L := by simp
  have o : Nat.size 1 ≤ L := by dsimp [L]; simp
  have hDl : D ≤ D * Nat.log2 n := by
    simpa using Nat.mul_le_mul_left D hlog
  have hld : Nat.log2 n ≤ D * Nat.log2 n := by
    simpa using Nat.mul_le_mul_right (Nat.log2 n) (show 1 ≤ D by omega)
  have hp₁ := pair_size (L := L) d e
  have hp₂ := pair_size (L := 2*L) (show Nat.size c ≤ 2*L by omega) hp₁
  have hp₃ := pair_size (L := 4*L) (show Nat.size B ≤ 4*L by omega)
    (show Nat.size (Nat.pair c (Nat.pair idx tag)) ≤ 4*L by omega)
  have hp₄ := pair_size (L := 8*L)
    (show Nat.size (Nat.pair B (Nat.pair c (Nat.pair idx tag))) ≤ 8*L by omega)
    (show Nat.size 1 ≤ 8*L by omega)
  have hp₅ := pair_size (L := 16*L) (show Nat.size m ≤ 16*L by omega)
    (show Nat.size (Nat.pair (Nat.pair B (Nat.pair c (Nat.pair idx tag))) 1) ≤ 16*L by omega)
  have hroot := pair_size (L := 2*L) (show Nat.size m ≤ 2*L by omega) (pair_size b n')
  have hdorm := pair_size a z
  have h₁ := odd_size hp₅
  have h₂ := odd_size hroot
  have h₃ := odd_size hdorm
  unfold active
  dsimp [L] at *
  omega

theorem child_port {w : GraphAgentInstance} {k : ℕ} {home : Fin k → Fin w.n}
    {par : Fin k → Option (Fin w.D)} {mask : Fin k → ℕ}
    (hmask : ∀ i (p : Fin w.D), (mask i).testBit p.val = true ↔
      ∃ j q, par j = some q ∧ w.G.nbr (home j) q = home i ∧ w.G.rev (home j) q = p)
    (hv : ∀ j q, par j = some q → q.val < w.G.degree (home j))
    {i : Fin k} {p : Fin w.D} (hp : p ∈ ports w.D (mask i)) :
    ∃ j q, par j = some q ∧ w.G.nbr (home j) q = home i ∧
      w.G.rev (home j) q = p ∧ p.val < w.G.degree (home i) ∧ w.G.nbr (home i) p = home j := by
  obtain ⟨j, q, hj, he, hr⟩ := (hmask i p).mp (port_mem.mp hp)
  have hqa := hv j q hj
  refine ⟨j, q, hj, he, hr, ?_, ?_⟩
  · simpa [he, hr] using w.G.rev_valid (home j) q hqa
  · simpa [he, hr] using w.G.rev_spec (home j) q hqa

theorem light_marked {D : ℕ} (q : Fin D) (lab : Option ℕ) (a : ℕ) :
    (homeLight q lab (2*a+1)).mem.entry.isSome = true ∧
      (homeLight q lab (2*a+1)).reg % 2 = 1 := by
  exact ⟨rfl, odd_mod a⟩

theorem use_step {rule : TRule 1} {w : GraphAgentInstance} {k : ℕ}
    (R : PhaseRun rule w k)
    (hrule : ∀ D deg (rev : Fin D → Fin D) (l : TMem 1 D) co,
      l.mem.entry.isSome = true → l.reg % 2 = 1 →
      rule D deg rev l co = protocol D deg rev l co)
    (t : ℕ) (i : Fin k) (q : Fin w.D) (a : ℕ)
    (h : R.lt t i = homeLight q (some (R.lab i)) (2*a+1))
    (reg : ℕ) (action : MobilityMatters.Graphs.AgentsRound.AgentAct (Fin w.D))
    (hs : protocol w.D (w.G.degree (R.pos t i)) (w.G.rev (R.pos t i))
      (R.lt t i) (tCoLights (R.pos t) (R.lt t) i) =
        (homeLight q (some (R.lab i)) reg, action)) :
    R.pos (t+1) i = tStepTo w.G (R.pos t i) action ∧
      R.lt (t+1) i = homeLight q (some (R.lab i)) reg := by
  have hm := light_marked q (some (R.lab i)) a
  rw [← h] at hm
  have he := R.hstep t i
  rw [hrule _ _ _ _ _ hm.1 hm.2, hs] at he
  simpa [h, homeLight] using he

theorem sum_sender {n k D : ℕ} (pos : Fin k → Fin n) (lt : Fin k → TMem 1 D) (i : Fin k) :
    ((tCoLights pos lt i).map sender).sum =
      ∑ j ∈ (Finset.univ.filter fun j => j ≠ i ∧ pos j = pos i), sender (lt j) := by
  simp [tCoLights, Finset.sum, Multiset.map_map]

theorem exists_widthBroadcast :
    ∃ (broadcast : TRule 1) (ready : ∀ D, TMem 1 D → Option ℕ) (C : ℕ),
      (∀ D deg (rev : Fin D → Fin D) (q : Fin D) (lab : Option ℕ) (m : ℕ),
      broadcast D deg rev ⟨⟨some q, 0⟩, lab, 2 * Nat.pair m 0 + 1⟩ 0 =
        (⟨⟨some q, 0⟩, lab, 2 * Nat.pair m 0 + 1⟩, .stay)) ∧
      (∀ D (l : TMem 1 D),
        (l.mem.entry.isSome = false ∨ l.reg % 2 ≠ 1 ∨
          ∃ m, l.reg = 2 * Nat.pair m 0 + 1) → ready D l = none) ∧
      ∀ (rule : TRule 1), (∀ D deg (rev : Fin D → Fin D) (l : TMem 1 D) co,
      l.mem.entry.isSome = true → l.reg % 2 = 1 →
      rule D deg rev l co = broadcast D deg rev l co) →
      ∀ (w : GraphAgentInstance) (k : ℕ) (R : PhaseRun rule w k)
      (par : Fin k → Option (Fin w.D)) (nch : Fin k → ℕ) (B : ℕ) (mask : Fin k → ℕ),
        2 ≤ w.n → Function.Bijective (R.pos 0) → SpanTree w (R.pos 0) par nch →
        WidthOk w.n B R.lab → (∀ i, mask i < 2 ^ w.D) → (∀ i (p : Fin w.D), (mask i).testBit p.val = true ↔
      ∃ j q, par j = some q ∧ w.G.nbr (R.pos 0 j) q = R.pos 0 i ∧
        w.G.rev (R.pos 0 j) q = p) →
        (∀ i, ∃ p : Fin w.D, R.lt 0 i =
      ⟨⟨some p, 0⟩, some (R.lab i),
        2 * Nat.pair (mask i) (if par i = none then Nat.pair B w.n else 0) + 1⟩) →
        Bounded R C ∧
        ∃ r ≤ C * w.n + C,
          (∀ i, R.pos r i = R.pos 0 i) ∧
          (∀ t < r, ∀ i, ready w.D (R.lt t i) = none) ∧
          (∀ i, ready w.D (R.lt r i) = some B) := by
  classical
  refine ⟨protocol, widthReady, 512, ?_, ready_unmarked, ?_⟩
  · intro D deg rev q lab m
    simpa [homeLight] using step_dormant deg rev q lab m 0 0 0 (by simp)
  intro rule hrule w k R par nch B mask hn hb tree hB hm hmask hinit
  let home := R.pos 0
  let P := fun i => ports w.D (mask i)
  obtain ⟨⟨depth, hdepth⟩, ⟨root, hroot, _⟩, _⟩ := tree
  choose entry he using hinit
  let light := fun i => homeLight (entry i) (some (R.lab i))
  let dorm := fun i => 2 * Nat.pair (mask i) 0 + 1
  let live := fun i => active (mask i) B
  have hD : 0 < w.D := Nat.zero_lt_of_lt (entry root).isLt
  have hv (i : Fin k) (q : Fin w.D) (hq : par i = some q) :=
    ((hdepth i).2 q hq).1
  have geom {i : Fin k} {p : Fin w.D} (hp : p ∈ P i) :=
    child_port hmask hv hp
  have notroot (i : Fin k) (hi : depth i ≠ 0) : ∃ q, par i = some q := by
    cases h : par i with
    | none => exact (hi ((hdepth i).1.mp h)).elim
    | some q => exact ⟨q, rfl⟩
  have parent_data (i : Fin k) :
      ∃ j q, depth i ≠ 0 →
        par i = some q ∧ w.G.nbr (home i) q = home j ∧ depth j + 1 = depth i := by
    by_cases hi : depth i = 0
    · exact ⟨root, entry root, fun h => (h hi).elim⟩
    · obtain ⟨q, hq⟩ := notroot i hi
      obtain ⟨j, hj, hd⟩ := ((hdepth i).2 q hq).2
      exact ⟨j, q, fun _ => ⟨hq, hj.symm, by omega⟩⟩
  choose parent back hp using parent_data
  let out := fun i => w.G.rev (home i) (back i)
  let rank := fun i => (P (parent i)).idxOf (out i)
  have outmem (i : Fin k) (hi : depth i ≠ 0) : out i ∈ P (parent i) := by
    exact port_mem.mpr ((hmask _ _).mpr ⟨i, back i, (hp i hi).1, (hp i hi).2.1, rfl⟩)
  have depth_child {i : Fin k} {p : Fin w.D} (h : p ∈ P i) :
      ∃ j, depth j = depth i + 1 ∧ parent j = i ∧ out j = p ∧
        w.G.nbr (home i) p = home j ∧ p.val < w.G.degree (home i) := by
    obtain ⟨j, q, hq, hnbr, hrev, hport, hdest⟩ := geom h
    have hj : depth j ≠ 0 := by
      intro hz
      have := (hdepth j).1.mpr hz
      simp [hq] at this
    obtain ⟨hbq, hbj, hbd⟩ := hp j hj
    have hback : back j = q := Option.some.inj (hbq.symm.trans hq)
    have hparent : parent j = i := hb.injective (hbj.symm.trans (by rw [hback]; exact hnbr))
    rw [hparent] at hbd
    exact ⟨j, by omega, hparent, by simpa [out, hback] using hrev, hdest, hport⟩
  have layer_count (i : Fin k) :
      (P i).length ≤ (Finset.univ.filter fun j => depth j = depth i + 1).card := by
    let S := (Finset.univ.filter fun p : Fin w.D => (mask i).testBit p.val = true)
    have hS : (P i).length = S.card := by
      rw [← List.toFinset_card_of_nodup (port_nodup w.D (mask i))]
      change (P i).toFinset.card = S.card
      congr 1
      ext p
      simp [S, P, port_mem]
    rw [hS]
    have hfun (p : Fin w.D) : ∃ j, p ∈ S → depth j = depth i + 1 ∧ out j = p := by
      by_cases h : p ∈ S
      · obtain ⟨j, hjd, _, hjo, _, _⟩ := depth_child (port_mem.mpr (by simpa [S] using h))
        exact ⟨j, fun _ => ⟨hjd, hjo⟩⟩
      · exact ⟨root, fun hh => (h hh).elim⟩
    choose f hf using hfun
    apply Finset.card_le_card_of_injOn f
    · intro p h
      simpa using (hf p h).1
    · intro p h q hq eq
      exact (hf p h).2.symm.trans (eq ▸ (hf q hq).2)
  obtain ⟨start, hstart, finish⟩ := start_exists depth parent (fun i => (P i).length) rank root ((hdepth root).1.mp hroot)
    (fun i h => (hp i h).2.2) (fun i h => List.idxOf_lt_length_of_mem (outmem i h)) layer_count
  have startpos (i : Fin k) : start i = 0 ↔ par i = none := by
    rw [hstart, (hdepth i).1]
    split <;> rename_i hh <;> omega
  let T := 2 * w.n + 2
  let clock := fun s => 2 * (T - s)
  let sent := fun s i =>
    if start i ≤ s then (P i)[s - start i]? else none
  let atMid := fun s i => match sent s i with
    | none => home i
    | some p => w.G.nbr (home i) p
  let tag := fun s i => match sent s i with
    | none => 1
    | some p => (w.G.rev (home i) p).val + 2
  let midCode := fun s i =>
    if start i ≤ s then live i (clock s - 1) (s - start i + 1) (tag s i) else dorm i
  let openCode := fun s i =>
    if start i ≤ s then live i (clock s) (s - start i) 0 else dorm i
  have hsends {s i p} (h : sent s i = some p) :
      ∃ j, parent j = i ∧ start j = s + 1 ∧ depth j = depth i + 1 ∧
        w.G.nbr (home i) p = home j ∧ p.val < w.G.degree (home i) := by
    have hsi : start i ≤ s := by by_contra hn; simp [sent, hn] at h
    have hget : (P i)[s - start i]? = some p := by simpa [sent, hsi] using h
    obtain ⟨j, hjd, hjp, hjo, hjn, hjv⟩ := depth_child (List.mem_of_getElem? hget)
    have hidx : rank j = s - start i := by
      simpa [rank, hjp, hjo, P] using idx_of_get hget
    have hrec := hstart j
    rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)), hjp, hidx] at hrec
    exact ⟨j, hjp, by omega, hjd, hjn, hjv⟩
  have hsend_parent (s : ℕ) (i : Fin k) (hi : start i = s + 1) :
      sent s (parent i) = some (out i) ∧ atMid s (parent i) = home i ∧ parent i ≠ i := by
    have hd : depth i ≠ 0 := by
      intro h
      have := hstart i
      simp [h] at this
      omega
    have hh := hstart i
    rw [ite_eq_right_of_eq_false _ _ (eq_false hd)] at hh
    have hpi : start (parent i) ≤ s := by omega
    have hget : (P (parent i))[s - start (parent i)]? = some (out i) := by
      rw [show s - start (parent i) = rank i by omega]
      exact List.getElem?_idxOf (outmem i hd)
    have hsent : sent s (parent i) = some (out i) := by simp [sent, hpi, hget]
    obtain ⟨j, q, hq, _, _, _, hdest⟩ := geom (outmem i hd)
    have hqj : j = i := hb.injective (by
      rw [← hdest]
      have hrev := w.G.rev_spec (home i) (back i) (hv i (back i) (hp i hd).1)
      simpa [out, (hp i hd).2.1] using hrev)
    have hdi := (hp i hd).2.2
    refine ⟨hsent, by simpa [atMid, hsent, hqj] using hdest, ?_⟩
    intro eq
    rw [eq] at hdi
    omega
  have hmsg (s : ℕ) (i : Fin k) (hi : s < start i) :
      ((tCoLights (atMid s) (fun j => light j (midCode s j)) i).map sender).sum =
        if start i = s + 1 then Nat.pair B (clock s - 1) + 1 else 0 := by
    rw [sum_sender]
    have hsti : sent s i = none := by simp [sent, show ¬ start i ≤ s by omega]
    have hhome : atMid s i = home i := by simp [atMid, hsti]
    have hzero (j : Fin k) (hj : j ∈ Finset.univ.filter
        (fun j => j ≠ i ∧ atMid s j = atMid s i))
        (hex : ¬ (start i = s + 1 ∧ j = parent i)) :
        sender (light j (midCode s j)) = 0 := by
      have heq := ((Finset.mem_filter.mp hj).2).2
      rw [hhome] at heq
      by_cases hsj : start j ≤ s
      · cases h : sent s j with
        | none => simp [midCode, hsj, tag, h, light, live, sender_active]
        | some p =>
          obtain ⟨z, zp, zs, _, zn, _⟩ := hsends h
          have he : z = i := hb.injective (by simpa [atMid, h, zn] using heq)
          exact (hex ⟨he ▸ zs, he ▸ zp.symm⟩).elim
      · simp [midCode, hsj, light, dorm, sender_dormant]
    split
    · rename_i h
      obtain ⟨hsp, hmp, hne⟩ := hsend_parent s i h
      rw [Finset.sum_eq_single (parent i)]
      · have hact : start (parent i) ≤ s := by
          by_contra hn
          simp [sent, hn] at hsp
        simp [midCode, hact, light, live, tag, hsp, sender_active]
      · intro j hj hne
        exact hzero j hj (fun hh => hne hh.2)
      · intro hn
        exact (hn (by simp [hne, hmp, hhome])).elim
    · rename_i h
      exact Finset.sum_eq_zero (fun j hj => hzero j hj (fun hh => h hh.1))
  have init_step (i : Fin k) :
      R.pos 1 i = home i ∧ R.lt 1 i = light i (openCode 0 i) := by
    have hi : tCoLights home (R.lt 0) i = 0 := by
      unfold tCoLights
      have hf : (Finset.univ.filter fun j => j ≠ i ∧ home j = home i) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro j hj
        obtain ⟨hne, heq⟩ := (Finset.mem_filter.mp hj).2
        exact hne (hb.injective heq)
      rw [hf]
      rfl
    apply use_step R hrule 0 i (entry i) _ (he i) _ .stay
    rw [he i]
    change protocol _ _ _ _ (tCoLights home (R.lt 0) i) = _
    rw [hi]
    by_cases hp : par i = none
    · have hs := (startpos i).2 hp
      have ht : clock 0 = 4 * w.n + 4 := by dsimp [clock, T]; omega
      simpa [openCode, hs, hp, light, live, ht, homeLight] using
        step_root (w.G.degree (home i)) (w.G.rev (home i)) (entry i) (some (R.lab i))
          (mask i) B w.n 0 hn
    · have hs : ¬ start i ≤ 0 := by
        intro h
        exact hp ((startpos i).1 (by omega))
      simpa [openCode, hs, hp, light, dorm, homeLight] using
        step_dormant (w.G.degree (home i)) (w.G.rev (home i)) (entry i)
          (some (R.lab i)) (mask i) 0 0 0 (by simp)
  have middle (s : ℕ) (hs : s < T)
      (ih : ∀ i, R.pos (2*s+1) i = home i ∧ R.lt (2*s+1) i = light i (openCode s i)) :
      ∀ i, R.pos (2*s+2) i = atMid s i ∧ R.lt (2*s+2) i = light i (midCode s i) := by
    intro i
    obtain ⟨hip, hil⟩ := ih i
    have hco : tCoLights (R.pos (2*s+1)) (R.lt (2*s+1)) i = 0 := by
      unfold tCoLights
      have hf : (Finset.univ.filter fun j => j ≠ i ∧ R.pos (2*s+1) j = R.pos (2*s+1) i) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro j hj
        obtain ⟨hne, heq⟩ := (Finset.mem_filter.mp hj).2
        rw [(ih j).1, hip] at heq
        exact hne (hb.injective heq)
      rw [hf]
      rfl
    by_cases ha : start i ≤ s
    · have hil' : R.lt (2*s+1) i = light i (live i (clock s) (s-start i) 0) := by
        simpa [openCode, ha] using hil
      have hc : clock s ≠ 0 := by dsimp [clock]; omega
      cases hget : (P i)[s-start i]? with
      | none =>
        have hsent : sent s i = none := by simp [sent, ha, hget]
        have hstep := use_step R hrule (2*s+1) i (entry i) _ hil'
          (midCode s i) .stay (by
            rw [hil', hip, hco, step_active]
            have hget' := hget
            change (ports w.D (mask i))[s-start i]? = _ at hget'
            simp [hc, hget', midCode, ha, tag, hsent, live])
        simpa [atMid, hsent, tStepTo, hip] using hstep
      | some p =>
        have hsent : sent s i = some p := by simp [sent, ha, hget]
        have hstep := use_step R hrule (2*s+1) i (entry i) _ hil'
          (midCode s i) (.leave p) (by
            rw [hil', hip, hco, step_active]
            have hget' := hget
            change (ports w.D (mask i))[s-start i]? = _ at hget'
            simp [hc, hget', midCode, ha, tag, hsent, live])
        simpa [atMid, hsent, tStepTo, hip] using hstep
    · have hil' : R.lt (2*s+1) i = light i (dorm i) := by simpa [openCode, ha] using hil
      have hsent : sent s i = none := by simp [sent, ha]
      have hstep := use_step R hrule (2*s+1) i (entry i) _ hil' (midCode s i) .stay (by
        rw [hil', hco]
        simpa [midCode, ha, light, dorm] using
          step_dormant (w.G.degree (R.pos (2*s+1) i)) (w.G.rev (R.pos (2*s+1) i))
            (entry i) (some (R.lab i)) (mask i) 0 0 0 (by simp))
      simpa [atMid, hsent, tStepTo, hip] using hstep
  have at_open (s : ℕ) (h : s ≤ T) :
      ∀ i, R.pos (2*s+1) i = home i ∧ R.lt (2*s+1) i = light i (openCode s i) := by
    induction s with
    | zero => simpa using init_step
    | succ s ih =>
      have hs : s < T := by omega
      have hmid := middle s hs (ih (by omega))
      have hpos : R.pos (2*s+2) = atMid s := funext fun j => (hmid j).1
      have hlt : R.lt (2*s+2) = fun j => light j (midCode s j) := funext fun j => (hmid j).2
      have hc : clock s - 1 ≠ 0 := by dsimp [clock]; omega
      have hcs : clock s - 1 - 1 = clock (s+1) := by dsimp [clock]; omega
      intro i
      have htime : 2*(s+1)+1 = 2*s+2+1 := by omega
      rw [htime]
      by_cases ha : start i ≤ s
      · have ha' : start i ≤ s + 1 := by omega
        have hidx : s + 1 - start i = s - start i + 1 := by omega
        have hil : R.lt (2*s+2) i = light i (live i (clock s-1) (s-start i+1) (tag s i)) := by
          simp [hlt, midCode, ha]
        cases hsent : sent s i with
        | none =>
          have hh : tag s i = 1 := by simp [tag, hsent]
          have hstep := use_step R hrule (2*s+2) i (entry i) _ hil (openCode (s+1) i)
            .stay (by
              rw [hil, step_active]
              simp [hh, hc, hcs, ha', hidx, openCode, live])
          simpa [hpos, atMid, hsent, tStepTo] using hstep
        | some p =>
          obtain ⟨j, _, _, _, _, hpv⟩ := hsends hsent
          let pr := w.G.rev (home i) p
          have hh : tag s i = pr.val + 2 := by simp [tag, hsent, pr]
          have hstep := use_step R hrule (2*s+2) i (entry i) _ hil (openCode (s+1) i)
            (.leave pr) (by
              rw [hil, step_active]
              simp [hh, hc, hcs, ha', hidx, openCode, live, pr.isLt, Fin.eta])
          simpa [hpos, atMid, hsent, tStepTo, pr, w.G.rev_spec _ _ hpv] using hstep
      · have hil : R.lt (2*s+2) i = light i (dorm i) := by simp [hlt, midCode, ha]
        have hsent : sent s i = none := by simp [sent, ha]
        have hm' := hmsg s i (by omega)
        have hh : (tCoLights (R.pos (2*s+2)) (R.lt (2*s+2)) i |>.map sender).sum =
            if start i = s + 1 then Nat.pair B (clock s - 1) + 1 else 0 := by
          simpa only [hpos, hlt] using hm'
        have hstep := use_step R hrule (2*s+2) i (entry i) _ hil (openCode (s+1) i) .stay (by
          rw [hil, step_dormant _ _ _ _ _ B (clock s - 1)]
          · by_cases hh' : start i = s + 1
            · simp [hh, hh', openCode, live, hcs]
            · simp [hh, hh', openCode, dorm, show ¬ start i ≤ s + 1 by omega]
          · rw [hh]
            split <;> simp)
        simpa [hpos, atMid, hsent, tStepTo] using hstep
  have at_mid (s : ℕ) (hs : s < T) (i : Fin k) :
      R.lt (2*s+2) i = light i (midCode s i) := by
    exact (middle s hs (at_open s (by omega)) i).2
  have hfinish (i : Fin k) : start i ≤ T := by
    have := finish i
    rw [R.hkn] at this
    dsimp [T]
    omega
  let deadline := 2*T+1
  have final (i : Fin k) : R.pos deadline i = home i ∧
      R.lt deadline i = light i (live i 0 (T-start i) 0) := by
    simpa [deadline, openCode, hfinish i, clock] using at_open T le_rfl i
  have stable (u : ℕ) (i : Fin k) : R.pos (deadline+u) i = home i ∧
      R.lt (deadline+u) i = light i (live i 0 (T-start i) 0) := by
    induction u with
    | zero => simpa using final i
    | succ u ih =>
      have hstep := use_step R hrule (deadline+u) i (entry i) _ ih.2 (live i 0 (T-start i) 0) .stay (by
        rw [ih.2]
        simp only [light, live]
        rw [step_active]
        simp)
      simpa [tStepTo, ih.1, Nat.add_assoc] using hstep
  have all_codes (t : ℕ) (i : Fin k) :
      (∃ c idx tag', c ≤ 4*w.n+4 ∧ idx ≤ T ∧ tag' ≤ w.D+1 ∧
        R.lt t i = light i (live i c idx tag')) ∨
      R.lt t i = light i (dorm i) ∨
      R.lt t i = light i (2 * Nat.pair (mask i) (Nat.pair B w.n) + 1) := by
    rcases Nat.eq_zero_or_pos t with rfl | ht
    · rw [he i]
      by_cases h : par i = none <;> simp [h, light, dorm, homeLight]
    by_cases ht' : deadline ≤ t
    · left
      obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le ht'
      exact ⟨0, T-start i, 0, by omega, by omega, by omega, (stable u i).2⟩
    have htdiv := Nat.mod_add_div (t-1) 2
    have htmod := Nat.mod_lt (t-1) (by decide : 0 < 2)
    let s := (t-1)/2
    have hs : s < T := by dsimp [deadline] at ht'; dsimp [s]; omega
    have hclock : clock s ≤ 4*w.n+4 := by dsimp [clock, T]; omega
    by_cases h : t = 2*s+1
    · rw [h, (at_open s (by omega) i).2]
      by_cases ha : start i ≤ s
      · exact Or.inl ⟨clock s, s-start i, 0, hclock, by omega, by omega, by simp [openCode, ha]⟩
      · exact Or.inr (Or.inl (by simp [openCode, ha]))
    · rw [show t = 2*s+2 by dsimp [s] at *; omega, at_mid s hs i]
      by_cases ha : start i ≤ s
      · have htag : tag s i ≤ w.D + 1 := by
          cases hh : sent s i with
          | none => simp [tag, hh]
          | some p =>
            have hp := (w.G.rev (home i) p).isLt
            simp [tag, hh]
        exact Or.inl ⟨clock s-1, s-start i+1, tag s i, by omega, by omega, htag,
          by simp [midCode, ha]⟩
      · exact Or.inr (Or.inl (by simp [midCode, ha]))
  refine ⟨?_, deadline, ?_, fun i => (final i).1, ?_, ?_⟩
  · intro t i
    rcases all_codes t i with ⟨c, idx, tg, hc, hx, hg, hl⟩ | hl | hl
    · rw [hl]
      exact (broadcast_size w.D w.n B (mask i) c idx tg hn hB.2.1 (hm i) hc hx hg hD).1
    · rw [hl]
      exact (broadcast_size w.D w.n B (mask i) 0 0 0 hn hB.2.1 (hm i)
        (by omega) (by omega) (by omega) hD).2.2
    · rw [hl]
      exact (broadcast_size w.D w.n B (mask i) 0 0 0 hn hB.2.1 (hm i)
        (by omega) (by omega) (by omega) hD).2.1
  · dsimp [deadline, T]
    omega
  · intro t ht i
    rcases Nat.eq_zero_or_pos t with rfl | ht0
    · rw [he i]
      by_cases h : par i = none
      · simpa [h, homeLight] using ready_root (entry i) (some (R.lab i)) (mask i) B w.n hn
      · apply ready_unmarked
        exact Or.inr (Or.inr ⟨mask i, by simp [h]⟩)
    let s := (t-1)/2
    have hs : s < T := by dsimp [s, deadline] at *; omega
    have hclock : 2 ≤ clock s := by dsimp [clock]; omega
    by_cases h : t = 2*s+1
    · rw [h, (at_open s (by omega) i).2]
      unfold openCode
      split
      · simp [light, live, ready_active, show clock s ≠ 0 by omega]
      · exact ready_unmarked _ _ (Or.inr (Or.inr ⟨mask i, rfl⟩))
    · rw [show t = 2*s+2 by dsimp [s] at *; omega, at_mid s hs i]
      unfold midCode
      split
      · simp [light, live, ready_active, show clock s - 1 ≠ 0 by omega]
      · exact ready_unmarked _ _ (Or.inr (Or.inr ⟨mask i, rfl⟩))
  · intro i
    rw [(final i).2]
    simp [light, live, ready_active]


end MobilityMatters.Survey.SubgraphCountingAgents.TriangleWidthBroadcast

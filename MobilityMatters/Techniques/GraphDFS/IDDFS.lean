module

public import MobilityMatters.Techniques.GraphDFS.CoverDFS

@[expose] public section

/-!
# The ID-DFS walker: dispersion from any start with `O(k log Δ)` bits (11 Nov 2026)

One index-free program (`idProgram`) with a register.  Every unsettled agent runs **its own**
depth-first search of the settled region, and uses the **labels of the settled agents** as the
identifiers of the nodes: it keeps the set of labels it has visited (a bitmask, `vis`) and the
stack of the parent ports of its DFS (`stk`).

The record (`St`): `set` (settled), `par` (a parity bit flipped in every round, so that a
crashed agent shows the wrong parity in every other round), `md` (explore or probe), `rp` (the
port back to the head after a probe), `nx` (the next port of the head to probe), `vis`, `stk`.

The rule (`rule`), for an unsettled agent:
* **no settled agent at the node**: settle when its label is smaller than the label of every
  co-located agent that shows the same parity bit; otherwise stay;
* **a settled agent with label `x` at the node**, explore mode: probe the port `nx` (and remember
  the port back), or, when the head is scanned, leave by the parent port on top of the stack
  (and resume the scan of the parent after the port it arrives by);
* the same, probe mode: if `x` is visited, go back; otherwise mark it visited, push the port
  back (the parent port of the new head), and start scanning the new head.

The register holds `enc D` of the record: the stack in base `D + 2`, the bitmask, and small
fields, with `O(k log D)` bits (`size_enc_le`).

Moved verbatim (same namespace, same names) on 18 Dec 2026 from `MobilityMatters/Survey/Dispersion/IDDFS.lean` (hub task 4674,
technique layer): more than one family uses it.
-/

namespace MobilityMatters.Survey.Dispersion.IDDFS

open Classical
open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.Dispersion.CoverDFS (oe od be bd od_oe bd_be toAct arrN key noOutput
  size_pair_le)

/-! ## The record -/

structure St where
  set : Bool := false
  par : Bool := false
  md : Bool := false
  rp : Option ℕ := none
  nx : ℕ := 0
  vis : ℕ := 0
  stk : List ℕ := []
  deriving DecidableEq

/-! ## The stack in base `D + 2` -/

/-- The code of a stack of ports (each at most `D`): the digits `p + 1` in base `D + 2`, the
top first. -/
def stkEnc (D : ℕ) : List ℕ → ℕ
  | [] => 0
  | p :: l => (p + 1) + (D + 2) * stkEnc D l

/-- The stack a number stands for. -/
def stkDec (D : ℕ) (x : ℕ) : List ℕ :=
  if h : x = 0 then [] else (x % (D + 2) - 1) :: stkDec D (x / (D + 2))
termination_by x
decreasing_by exact Nat.div_lt_self (Nat.pos_of_ne_zero h) (by omega)

/-- Decoding inverts encoding: for a stack whose ports are all at most `D`, `stkDec D (stkEnc D l) = l`. -/
theorem stkDec_stkEnc (D : ℕ) : ∀ l : List ℕ, (∀ p ∈ l, p ≤ D) → stkDec D (stkEnc D l) = l
  | [], _ => by rw [stkEnc, stkDec]; simp
  | p :: l, h => by
    have hp : p ≤ D := h p (by simp)
    have hl : ∀ q ∈ l, q ≤ D := fun q hq => h q (by simp [hq])
    rw [stkEnc, stkDec, dif_neg (by omega)]
    have h1 : ((p + 1) + (D + 2) * stkEnc D l) % (D + 2) = p + 1 := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    have h2 : ((p + 1) + (D + 2) * stkEnc D l) / (D + 2) = stkEnc D l := by
      rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega), Nat.zero_add]
    rw [h1, h2, stkDec_stkEnc D l hl]
    simp

/-- The code of a stack of ports (each at most `D`) is below `(D + 2) ^ length`, the number of digit strings of that length in base `D + 2`. -/
theorem stkEnc_lt (D : ℕ) : ∀ l : List ℕ, (∀ p ∈ l, p ≤ D) →
    stkEnc D l < (D + 2) ^ l.length
  | [], _ => by simp [stkEnc]
  | p :: l, h => by
    have hp : p ≤ D := h p (by simp)
    have ih := stkEnc_lt D l (fun q hq => h q (by simp [hq]))
    rw [stkEnc, List.length_cons, pow_succ]
    have : (D + 2) * stkEnc D l + (D + 2) ≤ (D + 2) * (D + 2) ^ l.length := by
      have := Nat.mul_le_mul_left (D + 2) (show stkEnc D l + 1 ≤ (D + 2) ^ l.length by omega)
      linarith
    nlinarith

/-! ## The encoding of the record -/

def enc (D : ℕ) (s : St) : ℕ :=
  Nat.pair (Nat.pair (Nat.pair (be s.set) (be s.par)) (Nat.pair (be s.md) (oe s.rp)))
    (Nat.pair (Nat.pair s.nx s.vis) (stkEnc D s.stk))

/-- The record a register value stands for: unpairs the fields of `enc` and decodes the stack in base `D + 2`. -/
def dec (D : ℕ) (x : ℕ) : St :=
  let a := (Nat.unpair x).1
  let b := (Nat.unpair x).2
  { set := bd (Nat.unpair (Nat.unpair a).1).1
    par := bd (Nat.unpair (Nat.unpair a).1).2
    md := bd (Nat.unpair (Nat.unpair a).2).1
    rp := od (Nat.unpair (Nat.unpair a).2).2
    nx := (Nat.unpair (Nat.unpair b).1).1
    vis := (Nat.unpair (Nat.unpair b).1).2
    stk := stkDec D (Nat.unpair b).2 }

/-- Decoding inverts encoding for a record whose stack ports are all at most `D`: `dec D (enc D s) = s`. -/
theorem dec_enc (D : ℕ) (s : St) (h : ∀ p ∈ s.stk, p ≤ D) : dec D (enc D s) = s := by
  cases s
  simp only [dec, enc, Nat.unpair_pair, bd_be, od_oe]
  rw [stkDec_stkEnc D _ h]

/-! ## The rule -/

/-- The label of a settled agent among `O`, if there is one. -/
noncomputable def sLab (O : Multiset (ℕ × St)) : Option ℕ :=
  if h : ∃ a ∈ O, a.2.set = true then some (Classical.choose h).1 else none

/-- If no agent of `O` is settled, there is no settled label: `sLab O = none`. -/
theorem sLab_none {O : Multiset (ℕ × St)} (h : ¬ ∃ a ∈ O, a.2.set = true) : sLab O = none := by
  unfold sLab; rw [dif_neg h]

/-- If some agent of `O` is settled and every settled agent of `O` has label `x`, then `sLab O = some x`. -/
theorem sLab_some {O : Multiset (ℕ × St)} {x : ℕ} (hex : ∃ a ∈ O, a.2.set = true)
    (hall : ∀ a ∈ O, a.2.set = true → a.1 = x) : sLab O = some x := by
  unfold sLab
  rw [dif_pos hex]
  obtain ⟨h1, h2⟩ := Classical.choose_spec hex
  rw [hall _ h1 h2]

/-- The parity bit flips. -/
def flip (s : St) : St := { s with par := !s.par }

/-- Push the port back, when there is one. -/
def push : Option ℕ → List ℕ → List ℕ
  | none, l => l
  | some p, l => p :: l

/-- The record after a new node: visited, the port back pushed, the scan of the new head
started. -/
def newRec (s : St) (x : ℕ) : St :=
  { flip s with md := true, vis := s.vis ||| 2 ^ x, stk := push s.rp s.stk, nx := 0 }

/-- **The rule**: from the degree of the node, its arrival ports (as numbers), the agent's
label and record, and the labels and records of the co-located agents. -/
noncomputable def rule (deg : ℕ) (arr : ℕ → ℕ) (me : ℕ × St) (O : Multiset (ℕ × St)) :
    St × AgentAct ℕ :=
  if me.2.set then (flip me.2, .stay)
  else match sLab O with
  | some x =>
    if me.2.md then
      if me.2.nx < deg then
        ({ flip me.2 with md := false, rp := some (arr me.2.nx), nx := me.2.nx + 1 },
          .leave me.2.nx)
      else match me.2.stk with
        | [] => (flip me.2, .stay)
        | p :: rest => ({ flip me.2 with stk := rest, nx := arr p + 1 }, .leave p)
    else if me.2.vis.testBit x then
      match me.2.rp with
      | some p => ({ flip me.2 with md := true }, .leave p)
      | none => (flip me.2, .stay)
    else (newRec me.2 x, .stay)
  | none =>
    if ∀ a ∈ O, a.2.par = me.2.par → me.1 < a.1 then ({ flip me.2 with set := true }, .stay)
    else (flip me.2, .stay)

/-! ### The cases of the rule -/

section cases
variable {deg : ℕ} {arr : ℕ → ℕ} {me : ℕ × St} {O : Multiset (ℕ × St)}

/-- Whatever the case, the rule flips the parity bit of the record. -/
theorem rule_par : (rule deg arr me O).1.par = !me.2.par := by
  unfold rule
  split_ifs <;> (try split) <;> (try split_ifs) <;> (try split) <;> rfl

/-- A settled agent only flips its parity bit and stays. -/
theorem rule_settled (h : me.2.set = true) : rule deg arr me O = (flip me.2, .stay) := by
  unfold rule; simp [h]

/-- Unsettled, no settled agent present, and the label is smaller than that of every co-located agent showing the same parity bit: the agent settles (and flips its parity) and stays. -/
theorem rule_settle (h : me.2.set = false) (hs : sLab O = none)
    (hc : ∀ a ∈ O, a.2.par = me.2.par → me.1 < a.1) :
    rule deg arr me O = ({ flip me.2 with set := true }, .stay) := by
  unfold rule; simp only [h, hs]; rw [if_pos hc]; rfl

/-- Unsettled, no settled agent present, but some co-located agent with the same parity bit has a label that is not larger: the agent flips its parity and stays. -/
theorem rule_wait (h : me.2.set = false) (hs : sLab O = none)
    (hc : ¬ ∀ a ∈ O, a.2.par = me.2.par → me.1 < a.1) :
    rule deg arr me O = (flip me.2, .stay) := by
  unfold rule; simp only [h, hs]; rw [if_neg hc]; rfl

/-- Explore mode at a settled agent with the next port `nx` below the degree: switch to probe mode, remember the arrival port of `nx` as the port back, advance `nx`, and leave by port `nx`. -/
theorem rule_probe {x : ℕ} (h : me.2.set = false) (hs : sLab O = some x) (hm : me.2.md = true)
    (hn : me.2.nx < deg) :
    rule deg arr me O =
      ({ flip me.2 with md := false, rp := some (arr me.2.nx), nx := me.2.nx + 1 },
        .leave me.2.nx) := by
  unfold rule; simp only [h, hs, hm, hn]; rfl

/-- Explore mode, head fully scanned (`nx` not below the degree), stack `p :: rest`: pop the stack, resume the parent's scan after the arrival port of `p`, and leave by `p`. -/
theorem rule_pop {x p : ℕ} {rest : List ℕ} (h : me.2.set = false) (hs : sLab O = some x)
    (hm : me.2.md = true) (hn : ¬ me.2.nx < deg) (hst : me.2.stk = p :: rest) :
    rule deg arr me O = ({ flip me.2 with stk := rest, nx := arr p + 1 }, .leave p) := by
  unfold rule; simp only [h, hs, hm, hn, hst]; rfl

/-- Explore mode, head fully scanned and empty stack (the root): the agent only flips its parity and stays. -/
theorem rule_root {x : ℕ} (h : me.2.set = false) (hs : sLab O = some x)
    (hm : me.2.md = true) (hn : ¬ me.2.nx < deg) (hst : me.2.stk = []) :
    rule deg arr me O = (flip me.2, .stay) := by
  unfold rule; simp only [h, hs, hm, hn, hst]; rfl

/-- Probe mode at an already visited label with port back `p`: return to explore mode and leave by `p`. -/
theorem rule_back {x p : ℕ} (h : me.2.set = false) (hs : sLab O = some x)
    (hm : me.2.md = false) (hv : me.2.vis.testBit x = true) (hr : me.2.rp = some p) :
    rule deg arr me O = ({ flip me.2 with md := true }, .leave p) := by
  unfold rule; simp only [h, hs, hm, hv, hr]; rfl

/-- Probe mode at an already visited label but with no port back recorded: the agent only flips its parity and stays. -/
theorem rule_back_none {x : ℕ} (h : me.2.set = false) (hs : sLab O = some x)
    (hm : me.2.md = false) (hv : me.2.vis.testBit x = true) (hr : me.2.rp = none) :
    rule deg arr me O = (flip me.2, .stay) := by
  unfold rule; simp only [h, hs, hm, hv, hr]; rfl

/-- Probe mode at a label not yet visited: the agent records it via `newRec` (visited, port back pushed, scan restarted) and stays. -/
theorem rule_new {x : ℕ} (h : me.2.set = false) (hs : sLab O = some x)
    (hm : me.2.md = false) (hv : me.2.vis.testBit x = false) :
    rule deg arr me O = (newRec me.2 x, .stay) := by
  unfold rule; simp only [h, hs, hm, hv]; rfl

end cases

/-! ## The program -/

/-- **The ID-DFS program**: one internal state, one value of carried data, the record in the
register. -/
noncomputable def idProgram : GraphUniformProgram where
  states := 1
  hstates := le_rfl
  dataStates := 1
  hdata := le_rfl
  usesReg := true
  init := 0
  initLight := fun D => ⟨⟨none, 0⟩, none, enc D {}⟩
  compute := fun D s v =>
    let out := rule v.degree (arrN D v.arrival) (key v.own, dec D v.own.reg)
      (v.others.map (fun m => (key m, dec D m.reg)))
    (s, ⟨⟨none, 0⟩, v.own.label, enc D out.1⟩, toAct D out.2)
  output := fun _ => ⟨fun _ _ => noOutput⟩

/-- The conditional silence obligation for `idProgram`. When communication is not `none` (hypothesis `h`), the silence obligation `communication = none → idProgram.Silent` has a contradictory premise, so it holds vacuously. This theorem does not assert that `idProgram` is silent. -/
theorem idProgram_admissible (axes : GraphAgentAxes) (h : axes.communication ≠ .none) :
    axes.communication = .none → idProgram.Silent := fun hc => absurd hc h

/-! ## Well-formed records and the size of the register -/

/-- The bits of `vis` below `k`. -/
def nBits (k v : ℕ) : ℕ := ((Finset.range k).filter (fun x => v.testBit x = true)).card

/-- A record is **well formed** for the degree bound `D` and the team `k`. -/
structure WF (D k : ℕ) (s : St) : Prop where
  stk_le : ∀ p ∈ s.stk, p ≤ D
  rp_le : ∀ p, s.rp = some p → p ≤ D
  nx_le : s.nx ≤ D + 1
  vis_lt : s.vis < 2 ^ k
  len_le : s.stk.length ≤ nBits k s.vis

/-- The initial record `{}` is well formed for every `D` and `k`. -/
theorem wf_init (D k : ℕ) : WF D k {} :=
  ⟨by simp, by simp, by simp, by simp, by simp [nBits]⟩

/-- The arrival port read from the view, as a number, is at most `D`. -/
theorem arrN_le (D : ℕ) (arr : Fin D → Fin D) (p : ℕ) : arrN D arr p ≤ D := by
  unfold arrN; split
  · exact (arr _).isLt.le
  · exact Nat.zero_le _

/-- Bit `y` of `v ||| 2 ^ x` is set exactly when bit `y` of `v` is set or `y = x`. -/
theorem testBit_or_pow (v x y : ℕ) : (v ||| 2 ^ x).testBit y = (v.testBit y || decide (x = y)) := by
  rw [Nat.testBit_or, Nat.testBit_two_pow]

/-- Marking a new bit `x < k` (not set in `v`) raises the count of set bits below `k` by one. -/
theorem nBits_or {k v x : ℕ} (hx : x < k) (hv : v.testBit x = false) :
    nBits k (v ||| 2 ^ x) = nBits k v + 1 := by
  unfold nBits
  have : (Finset.range k).filter (fun y => (v ||| 2 ^ x).testBit y = true) =
      insert x ((Finset.range k).filter (fun y => v.testBit y = true)) := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, testBit_or_pow,
      Bool.or_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨h1, h2 | rfl⟩
      · exact Or.inr ⟨h1, h2⟩
      · exact Or.inl rfl
    · rintro (rfl | ⟨h1, h2⟩)
      · exact ⟨hx, Or.inr rfl⟩
      · exact ⟨h1, Or.inl h2⟩
  rw [this, Finset.card_insert_of_notMem]
  simp [hv]

/-- At most `k` bits below `k` are set. -/
theorem nBits_le (k v : ℕ) : nBits k v ≤ k :=
  (Finset.card_filter_le _ _).trans (by simp)

/-- **The rule keeps the records well formed**, when the labels it reads are below `k` and the
arrival ports are at most `D`. -/
theorem rule_wf {D k deg : ℕ} {arr : ℕ → ℕ} {me : ℕ × St} {O : Multiset (ℕ × St)}
    (hdeg : deg ≤ D) (harr : ∀ p, arr p ≤ D) (hlab : ∀ a ∈ O, a.1 < k)
    (h : WF D k me.2) : WF D k (rule deg arr me O).1 := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have hf : WF D k (flip me.2) := ⟨h1, h2, h3, h4, h5⟩
  cases hset : me.2.set
  case true => rw [rule_settled hset]; exact hf
  case false =>
  rcases hs : sLab O with _ | x
  · by_cases hc : ∀ a ∈ O, a.2.par = me.2.par → me.1 < a.1
    · rw [rule_settle hset hs hc]; exact ⟨h1, h2, h3, h4, h5⟩
    · rw [rule_wait hset hs hc]; exact hf
  · have hxk : x < k := by
      unfold sLab at hs
      split at hs
      · rename_i hex
        cases hs
        exact hlab _ (Classical.choose_spec hex).1
      · cases hs
    cases hm : me.2.md
    case true =>
      by_cases hn : me.2.nx < deg
      · rw [rule_probe hset hs hm hn]
        exact ⟨h1, fun p hp => by cases hp; exact harr _, by simp; omega, h4, h5⟩
      · rcases hst : me.2.stk with _ | ⟨p, rest⟩
        · rw [rule_root hset hs hm hn hst]; exact hf
        · rw [rule_pop hset hs hm hn hst]
          refine ⟨fun q hq => h1 q (by rw [hst]; simp [hq]), h2, by simp; exact harr p, h4, ?_⟩
          have := h5; rw [hst] at this; simp [flip] at this ⊢; omega
    case false =>
      cases hv : me.2.vis.testBit x
      case true =>
        rcases hr : me.2.rp with _ | p
        · rw [rule_back_none hset hs hm hv hr]; exact hf
        · rw [rule_back hset hs hm hv hr]; exact ⟨h1, h2, h3, h4, h5⟩
      case false =>
        rw [rule_new hset hs hm hv]
        refine ⟨?_, h2, by simp [newRec], ?_, ?_⟩
        · intro q hq
          simp only [newRec] at hq
          cases hrp : me.2.rp with
          | none => simp only [hrp, push] at hq; exact h1 q hq
          | some p =>
            simp only [hrp, push, List.mem_cons] at hq
            rcases hq with rfl | hq
            · exact h2 _ hrp
            · exact h1 q hq
        · exact Nat.or_lt_two_pow h4 (Nat.pow_lt_pow_right (by norm_num) hxk)
        · simp only [newRec]
          rw [nBits_or hxk hv]
          cases hrp : me.2.rp with
          | none => simp only [push]; omega
          | some p => simp only [push, List.length_cons]; omega

/-- A number below `2 ^ B` has bit size at most `B`. -/
theorem size_le_of_lt {x B : ℕ} (h : x < 2 ^ B) : Nat.size x ≤ B := Nat.size_le.mpr h

/-- **The register of a well-formed record has at most `8 (k + 1) (size (D + 2) + 1)` bits.** -/
theorem size_enc_le (D k : ℕ) (s : St) (h : WF D k s) :
    Nat.size (enc D s) ≤ 8 * ((k + 1) * (Nat.size (D + 2) + 1)) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  set B := (k + 1) * (Nat.size (D + 2) + 1) with hB
  have hD2 : D + 2 < 2 ^ Nat.size (D + 2) := Nat.lt_size_self _
  have hs1 : 1 ≤ Nat.size (D + 2) := Nat.size_pos.mpr (by omega)
  have hBge : Nat.size (D + 2) ≤ B := by rw [hB]; nlinarith
  have hkB : k ≤ B := by rw [hB]; nlinarith
  have small : ∀ x, x ≤ D + 2 → Nat.size x ≤ B := fun x hx =>
    ((Nat.size_le_size hx).trans le_rfl).trans hBge
  have hbe : ∀ b : Bool, Nat.size (be b) ≤ B := fun b => small _ (by cases b <;> simp [be])
  have hrp : Nat.size (oe s.rp) ≤ B := small _ (by
    cases hr : s.rp with
    | none => simp [oe]
    | some p => have := h2 p hr; simp [oe]; omega)
  have hnx : Nat.size s.nx ≤ B := small _ (by omega)
  have hvis : Nat.size s.vis ≤ B := (size_le_of_lt h4).trans hkB
  have hstk : Nat.size (stkEnc D s.stk) ≤ B := by
    have hlt := stkEnc_lt D s.stk h1
    have hlen : s.stk.length ≤ k := h5.trans (nBits_le k _)
    apply size_le_of_lt
    calc stkEnc D s.stk < (D + 2) ^ s.stk.length := hlt
      _ ≤ (2 ^ Nat.size (D + 2)) ^ s.stk.length := Nat.pow_le_pow_left hD2.le _
      _ = 2 ^ (Nat.size (D + 2) * s.stk.length) := by rw [← pow_mul]
      _ ≤ 2 ^ B := Nat.pow_le_pow_right (by norm_num) (by rw [hB]; nlinarith)
  unfold enc
  have p := @size_pair_le
  have a1 := p (hbe s.set) (hbe s.par)
  have a2 := p (hbe s.md) hrp
  have a3 := p a1 a2
  have b1 := p hnx hvis
  have b2 := p (b1.trans (show 2 * B ≤ 2 * B from le_rfl)) (hstk.trans (by omega : B ≤ 2 * B))
  have := p (a3.trans (by omega : 2 * (2 * B) ≤ 4 * B)) (b2.trans (by omega : 2 * (2 * B) ≤ 4 * B))
  omega

end MobilityMatters.Survey.Dispersion.IDDFS

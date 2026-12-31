module

public import MobilityMatters.Survey.SubgraphCountingAgents.TriangleEpochParts

@[expose] public section

/-!
# The synchronous local flood from an arbitrary seed set

[Chand2026Triangle] §IV pp. 4–5 (dispersed setup, rooted growth).  The rule `floodRule T` runs
one stationary initialization round, `T` two-round probes and one stationary cleanup round.

* **Initialization.**  A seed (register `1`) becomes a root with its own label, depth `0` and no
  parent; every other agent holds no data.  The running register is
  `Nat.pair c (Nat.pair e (Nat.pair a b)) + 2` (`fMk`): the local clock `c`, the data code `e`
  (`epCode`), the outgoing port code `a` (nonzero exactly for a visitor) and the saved reverse
  port code `b`.  Running registers are `≥ 2`, the start registers `≤ 1`.
* **Probe `s`** (clock `2s`, then `2s + 1`).  An agent at home with no data and degree `deg > 0`
  leaves through port `s % deg`, saving the port and the reverse port.  Every other agent stays.
  In the second round a visitor reads the co-located lights that are not visitors (`fFound`: the
  sum of their data codes; the only non-visitor at a node is its home agent, so this is the
  home agent's data), adopts its leader, its depth `+ 1` and the outgoing port as parent, and
  returns through the saved reverse port.
* **Cleanup** (clock `2T`): the register becomes `epCode` of the data, as `phaseLight`.

The abstract data at the start of probe `s` is `fDat s` (closed form); `fSim` shows the run
follows it.  Data, once set, never changes, and a node whose neighbour holds data from probe
`a` on holds data after probe `a + deg v` (its port schedule `s % deg v` hits every port).

| source | Lean name | status |
|---|---|---|
| [Chand2026Triangle] §IV (seeded tree growth) | `LocalFloodCert` | DEFINED |
| [Chand2026Triangle] §IV (local growth) | `exists_localFloodCert` | PROVED |
-/

namespace MobilityMatters.Survey.SubgraphCountingAgents.TriangleEpochFlood

open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.SubgraphCountingAgents.TriangleSpec
open MobilityMatters.Survey.SubgraphCountingAgents.TrianglePhases
open MobilityMatters.Survey.SubgraphCountingAgents.TriangleEpochParts

/-- A fixed-duration forest flood, exposing bounded local progress at two-round probe boundaries. -/
def LocalFloodCert (rule : ℕ → TRule 1) (C : ℕ) : Prop :=
  ∀ (j : ℕ) (w : GraphAgentInstance) (k : ℕ) (R : PhaseRun (rule j) w k)
    (seed : Fin k → Bool), 2 ≤ w.n → Function.Bijective (R.pos 0) →
    (∀ i, R.lt 0 i = phaseLight w.D (if seed i then 1 else 0) (some (R.lab i))) →
    (∀ t ≤ 6 * 2 ^ j + 2, ∀ i,
      Nat.size (R.lt t i).reg ≤ C * (w.D * (j + Nat.log2 w.n)) + C) ∧
    (∀ i, R.pos (6 * 2 ^ j + 2) i = R.pos 0 i) ∧
    ∃ dat : Fin k → EpData w.D, EpInv w (R.pos 0) R.lab dat ∧
      (∀ i, R.lt (6 * 2 ^ j + 2) i =
        phaseLight w.D (epCode (dat i)) (some (R.lab i))) ∧
      (∀ i, seed i = true → dat i = some (R.lab i, 0, none)) ∧
      (∀ i L d p, dat i = some (L, d, p) → ∃ a, seed a = true ∧ L = R.lab a) ∧
      ∃ reach : ℕ → Fin w.n → Prop,
        (∀ i, seed i = true → reach 0 (R.pos 0 i)) ∧
        (∀ {a b : ℕ} {v : Fin w.n}, a ≤ b → b ≤ 3 * 2 ^ j → reach a v → reach b v) ∧
        (∀ (a : ℕ) {u v : Fin w.n}, w.H.Adj u v → a + w.G.degree v ≤ 3 * 2 ^ j →
          reach a u → reach (a + w.G.degree v) v) ∧
        (∀ i, reach (3 * 2 ^ j) (R.pos 0 i) → dat i ≠ none)

/-! ## Branch selection -/

/-- If `h : c` holds, the `if c then a else b` branch selects `a`. -/
theorem fIfPos {c : Prop} [Decidable c] (h : c) {α : Sort*} {a b : α} :
    (if c then a else b) = a := by simp [h]
/-- If `h : ¬ c` holds, the `if c then a else b` branch selects `b`. -/
theorem fIfNeg {c : Prop} [Decidable c] (h : ¬ c) {α : Sort*} {a b : α} :
    (if c then a else b) = b := by simp [h]
/-- If `h : c` holds, the dependent branch `dite c a b` takes the positive branch and evaluates to `a h`. -/
theorem fDifPos {c : Prop} [Decidable c] (h : c) {α : Sort*} {a : c → α} {b : ¬ c → α} :
    dite c a b = a h := by simp [h]
/-- If `h : ¬ c` holds, the dependent branch `dite c a b` takes the negative branch and evaluates to `b h`. -/
theorem fDifNeg {c : Prop} [Decidable c] (h : ¬ c) {α : Sort*} {a : c → α} {b : ¬ c → α} :
    dite c a b = b h := by simp [h]

/-! ## The register format -/

/-- A running light: clock `c`, data code `e`, outgoing port code `a` (nonzero exactly for a
visitor), saved reverse port code `b`. -/
def fMk {D : ℕ} (L : Option ℕ) (c e a b : ℕ) : TMem 1 D :=
  phaseLight D (Nat.pair c (Nat.pair e (Nat.pair a b)) + 2) L

/-- The clock of a running light. -/
def fC {D : ℕ} (l : TMem 1 D) : ℕ := (Nat.unpair (l.reg - 2)).1
/-- The data code of a running light. -/
def fE {D : ℕ} (l : TMem 1 D) : ℕ := (Nat.unpair (Nat.unpair (l.reg - 2)).2).1
/-- The outgoing port code of a running light (the visitor mark). -/
def fA {D : ℕ} (l : TMem 1 D) : ℕ := (Nat.unpair (Nat.unpair (Nat.unpair (l.reg - 2)).2).2).1
/-- The saved reverse port code of a running light. -/
def fB {D : ℕ} (l : TMem 1 D) : ℕ := (Nat.unpair (Nat.unpair (Nat.unpair (l.reg - 2)).2).2).2

/-- The register of the running light `fMk L c e a b` is the nested pairing `Nat.pair c (Nat.pair e (Nat.pair a b))` shifted by `2`. -/
@[simp] theorem fMk_reg {D : ℕ} (L : Option ℕ) (c e a b : ℕ) :
    (fMk (D := D) L c e a b).reg = Nat.pair c (Nat.pair e (Nat.pair a b)) + 2 := rfl
/-- The label of the running light `fMk L c e a b` is `L`. -/
@[simp] theorem fMk_label {D : ℕ} (L : Option ℕ) (c e a b : ℕ) :
    (fMk (D := D) L c e a b).label = L := rfl
/-- Reading the clock `fC` of the running light `fMk L c e a b` recovers `c`. -/
@[simp] theorem fC_mk {D : ℕ} (L : Option ℕ) (c e a b : ℕ) : fC (fMk (D := D) L c e a b) = c := by
  simp [fC]
/-- Reading the data code `fE` of the running light `fMk L c e a b` recovers `e`. -/
@[simp] theorem fE_mk {D : ℕ} (L : Option ℕ) (c e a b : ℕ) : fE (fMk (D := D) L c e a b) = e := by
  simp [fE]
/-- Reading the outgoing port code `fA` of the running light `fMk L c e a b` recovers `a`. -/
@[simp] theorem fA_mk {D : ℕ} (L : Option ℕ) (c e a b : ℕ) : fA (fMk (D := D) L c e a b) = a := by
  simp [fA]
/-- Reading the saved reverse port code `fB` of the running light `fMk L c e a b` recovers `b`. -/
@[simp] theorem fB_mk {D : ℕ} (L : Option ℕ) (c e a b : ℕ) : fB (fMk (D := D) L c e a b) = b := by
  simp [fB]

/-- Adoption: from the parent's data code `f` and the outgoing port code `a`, the code of the
parent's leader, its depth `+ 1` and the parent port. -/
def fAdopt (f a : ℕ) : ℕ :=
  if f = 0 then 0 else
    Nat.pair (Nat.unpair (f - 1)).1 (Nat.pair ((Nat.unpair (Nat.unpair (f - 1)).2).1 + 1) a) + 1

/-- The data codes of the co-located non-visitors, summed (at most one is nonzero). -/
def fFound {D : ℕ} (co : Multiset (TMem 1 D)) : ℕ :=
  (co.map fun l => if 2 ≤ l.reg ∧ fA l = 0 then fE l else 0).sum

/-- **The flood rule** with `T` probes. -/
def floodRule (T : ℕ) : TRule 1 := fun D deg rev l co =>
  if l.reg < 2 then
    (fMk l.label 0 (if l.reg = 1 then epCode (D := D) (some (l.label.getD 0, 0, none)) else 0) 0 0,
      .stay)
  else if fC l < 2 * T then
    if fC l % 2 = 0 then
      if h : fE l = 0 ∧ 0 < deg ∧ fC l / 2 % deg < D then
        (fMk l.label (fC l + 1) 0 (fC l / 2 % deg + 1) ((rev ⟨fC l / 2 % deg, h.2.2⟩).val + 1),
          .leave ⟨fC l / 2 % deg, h.2.2⟩)
      else (fMk l.label (fC l + 1) (fE l) 0 0, .stay)
    else if h : fA l ≠ 0 ∧ fB l - 1 < D then
      (fMk l.label (fC l + 1) (fAdopt (fFound co) (fA l)) 0 0, .leave ⟨fB l - 1, h.2⟩)
    else (fMk l.label (fC l + 1) (fE l) 0 0, .stay)
  else (phaseLight D (fE l) l.label, .stay)

/-! ## One step of the rule, case by case -/

/-- Initialization of `floodRule T`: from a start light `phaseLight D r L` with `hr : r ≤ 1`, the rule stays in place and installs the running light of clock `0`, both port codes `0`, and data code `epCode (some (L.getD 0, 0, none))` when `r = 1` and `0` otherwise. The co-located multiset `co` is unused. -/
theorem rule_init {T D deg r : ℕ} {rev : Fin D → Fin D} {L : Option ℕ}
    {co : Multiset (TMem 1 D)} (hr : r ≤ 1) :
    floodRule T D deg rev (phaseLight D r L) co =
      (fMk L 0 (if r = 1 then epCode (D := D) (some (L.getD 0, 0, none)) else 0) 0 0, .stay) := by
  have h : (phaseLight D r L).reg < 2 := by simp only [phaseLight]; omega
  unfold floodRule
  rw [fIfPos h]
  rfl

/-- Departure in probe `s` of `floodRule T`: with `hs : s < T`, `hdeg : 0 < deg` and `hq : s % deg < D`, an agent with no data (data code `0`) and both port codes `0` at the even clock `2 * s` leaves through port `⟨s % deg, hq⟩`, advancing the clock to `2 * s + 1`, storing the outgoing port code `s % deg + 1` and the saved reverse port code `(rev ⟨s % deg, hq⟩).val + 1`. The co-located multiset `co` is unused. -/
theorem rule_go {T D deg s : ℕ} {rev : Fin D → Fin D} {L : Option ℕ}
    {co : Multiset (TMem 1 D)} (hs : s < T) (hdeg : 0 < deg) (hq : s % deg < D) :
    floodRule T D deg rev (fMk L (2 * s) 0 0 0) co =
      (fMk L (2 * s + 1) 0 (s % deg + 1) ((rev ⟨s % deg, hq⟩).val + 1), .leave ⟨s % deg, hq⟩) := by
  have h2 : 2 * s / 2 = s := by omega
  have hc : ¬ (fMk (D := D) L (2 * s) 0 0 0).reg < 2 := by simp
  have e1 : 2 * s < 2 * T := by omega
  have e2 : 2 * s % 2 = 0 := by omega
  unfold floodRule
  simp only [hc, fC_mk, fE_mk, fMk_label, h2, e1, e2, ite_true, ite_false, hdeg, hq,
    and_self, dite_true]

/-- Staying on the first round of probe `s`: with `hs : s < T` and `h : ¬ (E = 0 ∧ 0 < deg)`, an agent at the even clock `2 * s` with data code `E` and both port codes `0` stays in place, advances the clock to `2 * s + 1`, and keeps `E` and both port codes `0`. The co-located multiset `co` is unused. -/
theorem rule_stay {T D deg s E : ℕ} {rev : Fin D → Fin D} {L : Option ℕ}
    {co : Multiset (TMem 1 D)} (hs : s < T) (h : ¬ (E = 0 ∧ 0 < deg)) :
    floodRule T D deg rev (fMk L (2 * s) E 0 0) co = (fMk L (2 * s + 1) E 0 0, .stay) := by
  have hc : ¬ (fMk (D := D) L (2 * s) E 0 0).reg < 2 := by simp
  have e1 : 2 * s < 2 * T := by omega
  have e2 : 2 * s % 2 = 0 := by omega
  have e3 : ¬ (E = 0 ∧ 0 < deg ∧ 2 * s / 2 % deg < D) := fun h' => h ⟨h'.1, h'.2.1⟩
  unfold floodRule
  simp only [hc, fC_mk, fE_mk, fMk_label, e1, e2, ite_true, ite_false, e3, dite_false]

/-- Returning on the second round of probe `s`: with `hs : s < T` and `hb : b < D`, a visitor at the odd clock `2 * s + 1` with data code `0`, outgoing port code `a + 1` and saved reverse port code `b + 1` adopts the data found in the co-located multiset `co` through `fAdopt (fFound co) (a + 1)`, clears both port codes, advances the clock to `2 * s + 1 + 1`, and leaves through port `⟨b, hb⟩`. -/
theorem rule_visit {T D deg s a b : ℕ} {rev : Fin D → Fin D} {L : Option ℕ}
    {co : Multiset (TMem 1 D)} (hs : s < T) (hb : b < D) :
    floodRule T D deg rev (fMk L (2 * s + 1) 0 (a + 1) (b + 1)) co =
      (fMk L (2 * s + 1 + 1) (fAdopt (fFound co) (a + 1)) 0 0, .leave ⟨b, hb⟩) := by
  have hc : ¬ (fMk (D := D) L (2 * s + 1) 0 (a + 1) (b + 1)).reg < 2 := by simp
  have e1 : 2 * s + 1 < 2 * T := by omega
  have e2 : ¬ (2 * s + 1) % 2 = 0 := by omega
  unfold floodRule
  simp only [hc, fC_mk, fA_mk, fB_mk, fMk_label, e1, e2, ite_true, ite_false, Nat.add_sub_cancel]
  exact fDifPos ⟨by omega, hb⟩

/-- Staying home on the second round of probe `s`: with `hs : s < T`, an agent at the odd clock `2 * s + 1` with data code `E` and both port codes `0` stays in place, advances the clock to `2 * s + 1 + 1`, and keeps `E` and both port codes `0`. The co-located multiset `co` is unused. -/
theorem rule_home {T D deg s E : ℕ} {rev : Fin D → Fin D} {L : Option ℕ}
    {co : Multiset (TMem 1 D)} (hs : s < T) :
    floodRule T D deg rev (fMk L (2 * s + 1) E 0 0) co = (fMk L (2 * s + 1 + 1) E 0 0, .stay) := by
  have hc : ¬ (fMk (D := D) L (2 * s + 1) E 0 0).reg < 2 := by simp
  have e1 : 2 * s + 1 < 2 * T := by omega
  have e2 : ¬ (2 * s + 1) % 2 = 0 := by omega
  have e3 : ¬ ((0 : ℕ) ≠ 0 ∧ 0 - 1 < D) := fun h => h.1 rfl
  unfold floodRule
  simp only [hc, fC_mk, fA_mk, fB_mk, fE_mk, fMk_label, e1, e2, ite_true, ite_false, e3,
    dite_false]

/-- Cleanup after the last probe: an agent at clock `2 * T` with data code `E` and both port codes `0` stays in place and its light becomes `phaseLight D E L`. The co-located multiset `co` is unused. -/
theorem rule_clean {T D deg E : ℕ} {rev : Fin D → Fin D} {L : Option ℕ}
    {co : Multiset (TMem 1 D)} :
    floodRule T D deg rev (fMk L (2 * T) E 0 0) co = (phaseLight D E L, .stay) := by
  have hc : ¬ (fMk (D := D) L (2 * T) E 0 0).reg < 2 := by simp
  unfold floodRule
  simp only [hc, fC_mk, fE_mk, fMk_label, lt_irrefl, ite_false]

/-! ## Codes -/

/-- The data code `epCode x` is `0` exactly when `x = none`; a stored datum `some (L, d, p)` has code at least `1`. -/
theorem epCode_eq_zero {D : ℕ} {x : EpData D} : epCode x = 0 ↔ x = none := by
  rcases x with _ | ⟨L, d, p⟩ <;> simp [epCode]

/-- Adopting from a stored data code: `fAdopt (epCode x) (q.val + 1)` is the code of the datum obtained from `x` by keeping its leader, increasing its depth by `1` and setting its parent port to `some q`; for `x = none` both sides are `0`. -/
theorem fAdopt_epCode {D : ℕ} (x : EpData D) (q : Fin D) :
    fAdopt (epCode x) (q.val + 1) = epCode (x.map fun y => (y.1, y.2.1 + 1, some q)) := by
  rcases x with _ | ⟨L, d, p⟩
  · simp [fAdopt, epCode]
  · simp [fAdopt, epCode]

/-! ## The abstract probes -/

/-- The port probed at `u` in probe `s`. -/
def fPort (w : GraphAgentInstance) (u : Fin w.n) (s : ℕ) (h : 0 < w.G.degree u) : Fin w.D :=
  ⟨s % w.G.degree u, (Nat.mod_lt _ h).trans_le (w.G.degree_le u)⟩

/-- One probe on the data. -/
def fNext (w : GraphAgentInstance) {k : ℕ} (e : Fin k ≃ Fin w.n) (dat : Fin k → EpData w.D)
    (s : ℕ) (i : Fin k) : EpData w.D :=
  match dat i with
  | some x => some x
  | none =>
    if h : 0 < w.G.degree (e i) then
      (dat (e.symm (w.G.nbr (e i) (fPort w (e i) s h)))).map
        fun y => (y.1, y.2.1 + 1, some (fPort w (e i) s h))
    else none

/-- The data at the start of probe `s`. -/
def fDat (w : GraphAgentInstance) {k : ℕ} (e : Fin k ≃ Fin w.n) (lab : Fin k → ℕ)
    (seed : Fin k → Bool) : ℕ → Fin k → EpData w.D
  | 0 => fun i => if seed i then some (lab i, 0, none) else none
  | s + 1 => fNext w e (fDat w e lab seed s) s

/-- Data is never changed by a probe: if agent `i` already has data `some x` in `dat`, then one probe `fNext w e dat s i` still returns `some x`. -/
theorem fNext_some {w : GraphAgentInstance} {k : ℕ} {e : Fin k ≃ Fin w.n} {dat : Fin k → EpData w.D} {s : ℕ} {i : Fin k} {x}
    (h : dat i = some x) : fNext w e dat s i = some x := by
  simp [fNext, h]

/-- Adoption in probe `s`: if agent `i` has no data (`dat i = none`) and its home `e i` has positive degree (`hd`), then `fNext w e dat s i` adopts the data of the agent at the neighbour `w.G.nbr (e i) (fPort w (e i) s hd)` through `Option.map`, keeping the leader, increasing the depth by `1` and setting the parent port to `some (fPort w (e i) s hd)`; if that neighbour has no data, the result is `none`. -/
theorem fNext_go {w : GraphAgentInstance} {k : ℕ} {e : Fin k ≃ Fin w.n} {dat : Fin k → EpData w.D} {s : ℕ} {i : Fin k} (h : dat i = none)
    (hd : 0 < w.G.degree (e i)) :
    fNext w e dat s i = (dat (e.symm (w.G.nbr (e i) (fPort w (e i) s hd)))).map
        fun y => (y.1, y.2.1 + 1, some (fPort w (e i) s hd)) := by
  simp [fNext, h, hd]

/-- A probe leaves `dat i` unchanged when `h : ¬ (dat i = none ∧ 0 < w.G.degree (e i))`, that is, when agent `i` already has data or its home `e i` has degree `0`. -/
theorem fNext_stay {w : GraphAgentInstance} {k : ℕ} {e : Fin k ≃ Fin w.n} {dat : Fin k → EpData w.D} {s : ℕ} {i : Fin k}
    (h : ¬ (dat i = none ∧ 0 < w.G.degree (e i))) : fNext w e dat s i = dat i := by
  cases hdi : dat i with
  | some x => exact fNext_some hdi
  | none =>
    have hd : ¬ 0 < w.G.degree (e i) := fun hd => h ⟨hdi, hd⟩
    simp [fNext, hdi, hd]

/-- Case analysis on a probe that produced data: if `fNext w e dat s i = some y`, then either agent `i` already had data `some y` in `dat`, or `dat i = none`, the home `e i` has positive degree, and `y` was adopted from some datum `some x` of the agent at the neighbour reached through `fPort w (e i) s hd`, with the same leader, depth increased by `1` and parent port `some (fPort w (e i) s hd)`. -/
theorem fNext_cases {w : GraphAgentInstance} {k : ℕ} {e : Fin k ≃ Fin w.n} {dat : Fin k → EpData w.D} {s : ℕ} {i : Fin k} {y}
    (h : fNext w e dat s i = some y) :
    dat i = some y ∨ ∃ hd : 0 < w.G.degree (e i), ∃ x,
      dat (e.symm (w.G.nbr (e i) (fPort w (e i) s hd))) = some x ∧
        y = (x.1, x.2.1 + 1, some (fPort w (e i) s hd)) := by
  cases hdi : dat i with
  | some x =>
    rw [fNext_some hdi] at h
    exact Or.inl (by rw [h])
  | none =>
    by_cases hd : 0 < w.G.degree (e i)
    · rw [fNext_go hdi hd, Option.map_eq_some_iff] at h
      obtain ⟨x, hx, rfl⟩ := h
      exact Or.inr ⟨hd, x, hx, rfl⟩
    · rw [fNext_stay (fun h' => hd h'.2), hdi] at h
      cases h

/-- Once set, the abstract data of agent `i` persists through the next probe: if `fDat w e lab seed s i = some x`, then `fDat w e lab seed (s + 1) i = some x`. -/
theorem fDat_succ_of_some {w : GraphAgentInstance} {k : ℕ} {e : Fin k ≃ Fin w.n} {lab : Fin k → ℕ} {seed : Fin k → Bool} {s : ℕ} {i : Fin k} {x} (h : fDat w e lab seed s i = some x) :
    fDat w e lab seed (s + 1) i = some x := fNext_some h

/-- Persistence of abstract data: if `fDat w e lab seed s i = some x` and `hs : s ≤ s'`, then `fDat w e lab seed s' i = some x` for every later probe `s'`. -/
theorem fDat_mono {w : GraphAgentInstance} {k : ℕ} {e : Fin k ≃ Fin w.n} {lab : Fin k → ℕ} {seed : Fin k → Bool} {s s' : ℕ} {i : Fin k} {x} (h : fDat w e lab seed s i = some x)
    (hs : s ≤ s') : fDat w e lab seed s' i = some x := by
  induction s', hs using Nat.le_induction with
  | base => exact h
  | succ n _ ih => exact fDat_succ_of_some ih

theorem fDat_mono_ne {w : GraphAgentInstance} {k : ℕ} {e : Fin k ≃ Fin w.n} {lab : Fin k → ℕ} {seed : Fin k → Bool} {s s' : ℕ} {i : Fin k} (h : fDat w e lab seed s i ≠ none)
    (hs : s ≤ s') : fDat w e lab seed s' i ≠ none := by
  obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.mp h
  rw [fDat_mono hx hs]
  simp

theorem fDat_seed {w : GraphAgentInstance} {k : ℕ} {e : Fin k ≃ Fin w.n} {lab : Fin k → ℕ} {seed : Fin k → Bool} {s : ℕ} {i : Fin k} (h : seed i = true) :
    fDat w e lab seed s i = some (lab i, 0, none) :=
  fDat_mono (s := 0) (by simp [fDat, h]) (Nat.zero_le s)

/-- Depths are bounded by the probe count, and leaders are seed labels. -/
theorem fDat_trace {w : GraphAgentInstance} {k : ℕ} {e : Fin k ≃ Fin w.n} {lab : Fin k → ℕ} {seed : Fin k → Bool} (s : ℕ) : ∀ i L d p, fDat w e lab seed s i = some (L, d, p) →
    d ≤ s ∧ ∃ a, seed a = true ∧ L = lab a := by
  induction s with
  | zero =>
    intro i L d p h
    by_cases hs : seed i = true
    · simp only [fDat, hs, ite_true, Option.some.injEq, Prod.mk.injEq] at h
      exact ⟨by omega, i, hs, h.1.symm⟩
    · simp [fDat, hs] at h
  | succ s ih =>
    intro i L d p h
    rcases fNext_cases h with h1 | ⟨hd, ⟨L0, d0, p0⟩, hx, hy⟩
    · obtain ⟨h2, h3⟩ := ih i L d p h1
      exact ⟨by omega, h3⟩
    · simp only [Prod.mk.injEq] at hy
      obtain ⟨rfl, rfl, -⟩ := hy
      obtain ⟨h2, h3⟩ := ih _ _ _ _ hx
      exact ⟨by omega, h3⟩

/-- The structural invariant holds after every probe. -/
theorem fDat_epInv {w : GraphAgentInstance} {k : ℕ} {e : Fin k ≃ Fin w.n} {lab : Fin k → ℕ} {seed : Fin k → Bool} (s : ℕ) : EpInv w e lab (fDat w e lab seed s) := by
  induction s with
  | zero =>
    intro i L d p h
    by_cases hs : seed i = true
    · simp only [fDat, hs, ite_true, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨by simp, fun _ => rfl, fun q hq => by cases hq⟩
    · simp [fDat, hs] at h
  | succ s ih =>
    intro i L d p h
    rcases fNext_cases h with h1 | ⟨hd, ⟨L0, d0, p0⟩, hx, hy⟩
    · obtain ⟨hA, hB, hC⟩ := ih i L d p h1
      refine ⟨hA, hB, fun q hq => ?_⟩
      obtain ⟨hlt, i', hi', p', hp'⟩ := hC q hq
      exact ⟨hlt, i', hi', p', fDat_succ_of_some hp'⟩
    · simp only [Prod.mk.injEq] at hy
      obtain ⟨rfl, rfl, rfl⟩ := hy
      refine ⟨by simp, fun h0 => by omega, fun q hq => ?_⟩
      cases hq
      refine ⟨Nat.mod_lt _ hd, _, e.apply_symm_apply _, p0, ?_⟩
      simpa using fDat_succ_of_some hx

/-! ## The run follows the abstract probes -/

/-- Agent `i` leaves in probe `s`. -/
abbrev fGoes (w : GraphAgentInstance) {k : ℕ} (e : Fin k ≃ Fin w.n) (lab : Fin k → ℕ)
    (seed : Fin k → Bool) (s : ℕ) (i : Fin k) : Prop :=
  fDat w e lab seed s i = none ∧ 0 < w.G.degree (e i)

/-- Positions in the middle of probe `s`. -/
def fMidPos (w : GraphAgentInstance) {k : ℕ} (e : Fin k ≃ Fin w.n) (lab : Fin k → ℕ)
    (seed : Fin k → Bool) (s : ℕ) (i : Fin k) : Fin w.n :=
  if h : fGoes w e lab seed s i then w.G.nbr (e i) (fPort w (e i) s h.2) else e i

/-- Lights in the middle of probe `s`. -/
def fMidLt (w : GraphAgentInstance) {k : ℕ} (e : Fin k ≃ Fin w.n) (lab : Fin k → ℕ)
    (seed : Fin k → Bool) (s : ℕ) (i : Fin k) : TMem 1 w.D :=
  if h : fGoes w e lab seed s i then
    fMk (some (lab i)) (2 * s + 1) 0 (s % w.G.degree (e i) + 1)
      ((w.G.rev (e i) (fPort w (e i) s h.2)).val + 1)
  else fMk (some (lab i)) (2 * s + 1) (epCode (fDat w e lab seed s i)) 0 0

theorem nbr_ne (w : GraphAgentInstance) (u : Fin w.n) (q : Fin w.D)
    (hq : q.val < w.G.degree u) : w.G.nbr u q ≠ u := by
  have h : w.H.Adj u (w.G.nbr u q) := (w.compat _ _).2 ⟨q, hq, rfl⟩
  exact h.ne.symm

/-- What a visitor finds: the data of the home agent of the visited node. -/
theorem fFound_mid {w : GraphAgentInstance} {k : ℕ} {e : Fin k ≃ Fin w.n} {lab : Fin k → ℕ}
    {seed : Fin k → Bool} {s : ℕ} {i : Fin k} (h : fGoes w e lab seed s i) :
    fFound (tCoLights (fMidPos w e lab seed s) (fMidLt w e lab seed s) i) =
      epCode (fDat w e lab seed s (e.symm (w.G.nbr (e i) (fPort w (e i) s h.2)))) := by
  set v := w.G.nbr (e i) (fPort w (e i) s h.2) with hv
  set i' := e.symm v with hi'
  have hpi : fMidPos w e lab seed s i = v := by rw [fMidPos, fDifPos h]
  have hterm : ∀ a, (fun l : TMem 1 w.D => if 2 ≤ l.reg ∧ fA l = 0 then fE l else 0)
      (fMidLt w e lab seed s a) =
        if fGoes w e lab seed s a then 0 else epCode (fDat w e lab seed s a) := by
    intro a
    by_cases ha : fGoes w e lab seed s a
    · simp only [fMidLt, fDifPos ha, fIfPos ha, fMk_reg, fA_mk]
      simp
    · simp only [fMidLt, fDifNeg ha, fIfNeg ha, fMk_reg, fA_mk, fE_mk]
      simp
  have hne : i' ≠ i := by
    intro hii
    have : e i' = v := e.apply_symm_apply v
    rw [hii] at this
    exact nbr_ne w (e i) _ (Nat.mod_lt _ h.2) (by rw [← hv, this])
  have hhome : ∀ a, ¬ fGoes w e lab seed s a → fMidPos w e lab seed s a = v → a = i' := by
    intro a ha hpa
    simp only [fMidPos, fDifNeg ha] at hpa
    rw [hi', ← hpa, Equiv.symm_apply_apply]
  unfold fFound tCoLights
  rw [Multiset.map_map, ← Finset.sum_eq_multiset_sum]
  simp only [Function.comp_apply, hterm, hpi]
  by_cases hg' : fGoes w e lab seed s i'
  · rw [hg'.1]
    refine (Finset.sum_eq_zero fun a ha => ?_).trans rfl
    split_ifs with hga
    · rfl
    · simp only [Finset.mem_filter] at ha
      exact absurd (hhome a hga ha.2.2 ▸ hg') hga
  · have hmem : i' ∈ Finset.univ.filter fun a => a ≠ i ∧ fMidPos w e lab seed s a = v := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨hne, ?_⟩
      simp only [fMidPos, fDifNeg hg']
      exact e.apply_symm_apply v
    rw [Finset.sum_eq_single_of_mem i' hmem (fun b hb hbne => ?_), fIfNeg hg']
    split_ifs with hgb
    · rfl
    · simp only [Finset.mem_filter] at hb
      exact absurd (hhome b hgb hb.2.2) hbne

/-- At the start of probe `s` every agent is home with its data. -/
def fP {j : ℕ} {w : GraphAgentInstance} {k : ℕ} (R : PhaseRun (floodRule (3 * 2 ^ j)) w k)
    (e : Fin k ≃ Fin w.n) (seed : Fin k → Bool) (s : ℕ) : Prop :=
  (∀ i, R.pos (2 * s + 1) i = e i) ∧
    ∀ i, R.lt (2 * s + 1) i = fMk (some (R.lab i)) (2 * s) (epCode (fDat w e R.lab seed s i)) 0 0

theorem fStart {j : ℕ} {w : GraphAgentInstance} {k : ℕ} (R : PhaseRun (floodRule (3 * 2 ^ j)) w k)
    (e : Fin k ≃ Fin w.n) (seed : Fin k → Bool) (he : ∀ i, R.pos 0 i = e i)
    (hinit : ∀ i, R.lt 0 i = phaseLight w.D (if seed i then 1 else 0) (some (R.lab i))) :
    fP R e seed 0 := by
  have key : ∀ i, floodRule (3 * 2 ^ j) w.D (w.G.degree (R.pos 0 i)) (w.G.rev (R.pos 0 i))
      (R.lt 0 i) (tCoLights (R.pos 0) (R.lt 0) i) =
        (fMk (some (R.lab i)) 0 (epCode (fDat w e R.lab seed 0 i)) 0 0, .stay) := by
    intro i
    rw [hinit i, rule_init (by split <;> omega)]
    cases h : seed i <;> simp [fDat, h, epCode]
  refine ⟨fun i => ?_, fun i => ?_⟩
  · show R.pos (0 + 1) i = e i
    rw [(R.hstep 0 i).1, key i, he i]
    rfl
  · show R.lt (0 + 1) i = _
    rw [(R.hstep 0 i).2, key i, hinit i]
    rfl

theorem fMid {j : ℕ} {w : GraphAgentInstance} {k : ℕ} (R : PhaseRun (floodRule (3 * 2 ^ j)) w k)
    (e : Fin k ≃ Fin w.n) (seed : Fin k → Bool) {s : ℕ} (hs : s < 3 * 2 ^ j) (hP : fP R e seed s) :
    (∀ i, R.pos (2 * s + 1 + 1) i = fMidPos w e R.lab seed s i) ∧
      ∀ i, R.lt (2 * s + 1 + 1) i = fMidLt w e R.lab seed s i := by
  obtain ⟨hp, hl⟩ := hP
  have key : ∀ i, floodRule (3 * 2 ^ j) w.D (w.G.degree (R.pos (2 * s + 1) i))
      (w.G.rev (R.pos (2 * s + 1) i)) (R.lt (2 * s + 1) i)
      (tCoLights (R.pos (2 * s + 1)) (R.lt (2 * s + 1)) i) =
        (fMidLt w e R.lab seed s i,
          if h : fGoes w e R.lab seed s i then MobilityMatters.Graphs.AgentsRound.AgentAct.leave (fPort w (e i) s h.2)
          else .stay) := by
    intro i
    rw [hp i, hl i]
    by_cases h : fGoes w e R.lab seed s i
    · have h0 : epCode (fDat w e R.lab seed s i) = 0 := by rw [h.1]; rfl
      rw [h0, rule_go hs h.2 (fPort w (e i) s h.2).isLt]
      simp only [fMidLt, fDifPos h]
      rfl
    · rw [rule_stay hs (fun h' => h ⟨epCode_eq_zero.mp h'.1, h'.2⟩)]
      simp only [fMidLt, fDifNeg h]
  refine ⟨fun i => ?_, fun i => ?_⟩
  · rw [(R.hstep _ i).1, key i, hp i]
    by_cases h : fGoes w e R.lab seed s i
    · simp only [fMidPos, fDifPos h, tStepTo]
    · simp only [fMidPos, fDifNeg h, tStepTo]
  · rw [(R.hstep _ i).2, key i, hl i]
    by_cases h : fGoes w e R.lab seed s i
    · simp only [fMidLt, fDifPos h]
      rfl
    · simp only [fMidLt, fDifNeg h]
      rfl

theorem fRet {j : ℕ} {w : GraphAgentInstance} {k : ℕ} (R : PhaseRun (floodRule (3 * 2 ^ j)) w k)
    (e : Fin k ≃ Fin w.n) (seed : Fin k → Bool) {s : ℕ} (hs : s < 3 * 2 ^ j)
    (hM : (∀ i, R.pos (2 * s + 1 + 1) i = fMidPos w e R.lab seed s i) ∧
      ∀ i, R.lt (2 * s + 1 + 1) i = fMidLt w e R.lab seed s i) :
    fP R e seed (s + 1) := by
  obtain ⟨hp, hl⟩ := hM
  have hp' : R.pos (2 * s + 1 + 1) = fMidPos w e R.lab seed s := funext hp
  have hl' : R.lt (2 * s + 1 + 1) = fMidLt w e R.lab seed s := funext hl
  have key : ∀ i, floodRule (3 * 2 ^ j) w.D (w.G.degree (R.pos (2 * s + 1 + 1) i))
      (w.G.rev (R.pos (2 * s + 1 + 1) i)) (R.lt (2 * s + 1 + 1) i)
      (tCoLights (R.pos (2 * s + 1 + 1)) (R.lt (2 * s + 1 + 1)) i) =
        (fMk (some (R.lab i)) (2 * s + 1 + 1) (epCode (fDat w e R.lab seed (s + 1) i)) 0 0,
          if h : fGoes w e R.lab seed s i then
            MobilityMatters.Graphs.AgentsRound.AgentAct.leave (w.G.rev (e i) (fPort w (e i) s h.2))
          else .stay) := by
    intro i
    rw [hp', hl']
    by_cases h : fGoes w e R.lab seed s i
    · have hlt : fMidLt w e R.lab seed s i =
          fMk (some (R.lab i)) (2 * s + 1) 0 (s % w.G.degree (e i) + 1)
            ((w.G.rev (e i) (fPort w (e i) s h.2)).val + 1) := fDifPos h
      rw [hlt, rule_visit hs (w.G.rev (e i) (fPort w (e i) s h.2)).isLt, fFound_mid h, fDifPos h]
      have hd : fDat w e R.lab seed (s + 1) i = _ := fNext_go h.1 h.2
      rw [hd, ← fAdopt_epCode]
      rfl
    · have hlt : fMidLt w e R.lab seed s i =
          fMk (some (R.lab i)) (2 * s + 1) (epCode (fDat w e R.lab seed s i)) 0 0 := fDifNeg h
      rw [hlt, rule_home hs, fDifNeg h]
      have hd : fDat w e R.lab seed (s + 1) i = fDat w e R.lab seed s i := fNext_stay h
      rw [hd]
  have ht : 2 * (s + 1) + 1 = 2 * s + 1 + 1 + 1 := by ring
  have hc : 2 * (s + 1) = 2 * s + 1 + 1 := by ring
  refine ⟨fun i => ?_, fun i => ?_⟩
  · rw [ht, (R.hstep _ i).1, key i, hp i]
    by_cases h : fGoes w e R.lab seed s i
    · simp only [fMidPos, fDifPos h, tStepTo]
      exact w.G.rev_spec (e i) (fPort w (e i) s h.2) (Nat.mod_lt _ h.2)
    · simp only [fMidPos, fDifNeg h, tStepTo]
  · rw [ht, hc, (R.hstep _ i).2, key i, hl i]
    by_cases h : fGoes w e R.lab seed s i
    · simp only [fMidLt, fDifPos h]
      rfl
    · simp only [fMidLt, fDifNeg h]
      rfl

theorem fSim {j : ℕ} {w : GraphAgentInstance} {k : ℕ} (R : PhaseRun (floodRule (3 * 2 ^ j)) w k)
    (e : Fin k ≃ Fin w.n) (seed : Fin k → Bool) (he : ∀ i, R.pos 0 i = e i)
    (hinit : ∀ i, R.lt 0 i = phaseLight w.D (if seed i then 1 else 0) (some (R.lab i))) :
    ∀ s ≤ 3 * 2 ^ j, fP R e seed s := by
  intro s
  induction s with
  | zero => exact fun _ => fStart R e seed he hinit
  | succ s ih =>
    intro hs
    exact fRet R e seed (by omega) (fMid R e seed (by omega) (ih (by omega)))

theorem fEnd {j : ℕ} {w : GraphAgentInstance} {k : ℕ} (R : PhaseRun (floodRule (3 * 2 ^ j)) w k)
    (e : Fin k ≃ Fin w.n) (seed : Fin k → Bool) (hP : fP R e seed (3 * 2 ^ j)) :
    (∀ i, R.pos (2 * (3 * 2 ^ j) + 1 + 1) i = e i) ∧
      ∀ i, R.lt (2 * (3 * 2 ^ j) + 1 + 1) i =
        phaseLight w.D (epCode (fDat w e R.lab seed (3 * 2 ^ j) i)) (some (R.lab i)) := by
  obtain ⟨hp, hl⟩ := hP
  have key : ∀ i, floodRule (3 * 2 ^ j) w.D (w.G.degree (R.pos (2 * (3 * 2 ^ j) + 1) i))
      (w.G.rev (R.pos (2 * (3 * 2 ^ j) + 1) i)) (R.lt (2 * (3 * 2 ^ j) + 1) i)
      (tCoLights (R.pos (2 * (3 * 2 ^ j) + 1)) (R.lt (2 * (3 * 2 ^ j) + 1)) i) =
        (phaseLight w.D (epCode (fDat w e R.lab seed (3 * 2 ^ j) i)) (some (R.lab i)), .stay) := by
    intro i
    rw [hl i, rule_clean]
  refine ⟨fun i => ?_, fun i => ?_⟩
  · rw [(R.hstep _ i).1, key i, hp i]
    rfl
  · rw [(R.hstep _ i).2, key i, hl i]
    rfl

/-! ## Register sizes -/

theorem fPow_mono {x a b : ℕ} (hx : x < 2 ^ a) (hab : a ≤ b) : x < 2 ^ b :=
  hx.trans_le (Nat.pow_le_pow_right (by decide) hab)

theorem epCode_lt {D Q : ℕ} {x : EpData D} (hD : D < 2 ^ Q)
    (hx : ∀ L d p, x = some (L, d, p) → L < 2 ^ Q ∧ d < 2 ^ Q) :
    epCode x < 2 ^ (4 * Q + 1) := by
  rcases x with _ | ⟨L, d, p⟩
  · simp [epCode]
  · obtain ⟨hL, hd⟩ := hx L d p rfl
    have key : ∀ c, c < 2 ^ Q → Nat.pair L (Nat.pair d c) + 1 < 2 ^ (4 * Q + 1) := by
      intro c hc
      have h1 := pair_lt_two_pow hd hc
      have h2 := pair_lt_two_pow (fPow_mono hL (show Q ≤ 2 * Q by omega)) h1
      have h3 : 2 * (2 * Q) = 4 * Q := by ring
      rw [h3] at h2
      have h4 : 2 ^ (4 * Q + 1) = 2 * 2 ^ (4 * Q) := by ring
      have h5 : 1 ≤ 2 ^ (4 * Q) := Nat.one_le_two_pow
      omega
    cases p with
    | none => exact key 0 (by positivity)
    | some q => exact key _ (lt_of_le_of_lt q.isLt hD)

theorem fMk_size {D Q c E a b : ℕ} {L : Option ℕ} (hc : c < 2 ^ Q) (hE : E < 2 ^ Q)
    (ha : a < 2 ^ Q) (hb : b < 2 ^ Q) : Nat.size (fMk (D := D) L c E a b).reg ≤ 8 * Q + 2 := by
  apply Nat.size_le.mpr
  have h1 := pair_lt_two_pow ha hb
  have h2 := pair_lt_two_pow (fPow_mono hE (show Q ≤ 2 * Q by omega)) h1
  have h3 := pair_lt_two_pow (fPow_mono hc (show Q ≤ 2 * (2 * Q) by omega)) h2
  have h4 : 2 * (2 * (2 * Q)) = 8 * Q := by ring
  rw [h4] at h3
  have h5 : 2 ^ (8 * Q + 2) = 4 * 2 ^ (8 * Q) := by ring
  have h6 : 1 ≤ 2 ^ (8 * Q) := Nat.one_le_two_pow
  rw [fMk_reg]
  omega

/-- A probe index `s ∈ [a, a + m)` with `s % m = q`. -/
theorem exists_mod_hit (a m q : ℕ) (hq : q < m) : ∃ s, a ≤ s ∧ s < a + m ∧ s % m = q := by
  have ha := Nat.div_add_mod a m
  have hr := Nat.mod_lt a (show 0 < m by omega)
  by_cases hqr : a % m ≤ q
  · refine ⟨q + m * (a / m), by omega, by omega, ?_⟩
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hq]
  · refine ⟨q + m * (a / m + 1), ?_, ?_, ?_⟩
    · rw [Nat.mul_succ]; omega
    · rw [Nat.mul_succ]; omega
    · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hq]

/-! ## The certificate -/

theorem exists_localFloodCert :
    ∃ (rule : ℕ → TRule 1) (C : ℕ), LocalFloodCert rule C := by
  refine ⟨fun j => floodRule (3 * 2 ^ j), 200, ?_⟩
  intro j w k R seed hn hbij hinit
  let e : Fin k ≃ Fin w.n := Equiv.ofBijective (R.pos 0) hbij
  have he : ∀ i, R.pos 0 i = e i := fun _ => rfl
  set T := 3 * 2 ^ j with hT
  have hsim := fSim R e seed he hinit
  obtain ⟨hpEnd, hlEnd⟩ := fEnd R e seed (hsim T le_rfl)
  replace hpEnd : ∀ i, R.pos (2 * T + 1 + 1) i = e i := hpEnd
  replace hlEnd : ∀ i, R.lt (2 * T + 1 + 1) i =
      phaseLight w.D (epCode (fDat w e R.lab seed T i)) (some (R.lab i)) := hlEnd
  replace hsim : ∀ s ≤ T, fP R e seed s := hsim
  have htime : 6 * 2 ^ j + 2 = 2 * T + 1 + 1 := by rw [hT]; ring
  let dat := fDat w e R.lab seed T
  -- sizes
  have hD := degreeBound_pos_of_connected w R.hconn hn
  have hL : 1 ≤ Nat.log2 w.n := by
    have hlt : w.n < 2 ^ (Nat.log2 w.n + 1) := Nat.lt_log2_self
    by_contra h
    have hz : Nat.log2 w.n = 0 := by omega
    simp [hz] at hlt
    omega
  set Lg := Nat.log2 w.n with hLg
  set p0 := w.D + 2 * Lg + j + 4 with hp0
  have hDp : w.D < 2 ^ p0 := fPow_mono Nat.lt_two_pow_self (by omega)
  have hTp : 2 * T < 2 ^ p0 := by
    have : 2 * T < 2 ^ (j + 3) := by
      rw [hT, pow_add]
      have : 0 < 2 ^ j := by positivity
      omega
    exact fPow_mono this (by omega)
  have hlabp : ∀ a, R.lab a < 2 ^ p0 := by
    intro a
    have h1 := R.hlabk a
    have hn' : k < 2 ^ (Lg + 1) := by rw [R.hkn]; exact Nat.lt_log2_self
    have hsq : k * k < 2 ^ (Lg + 1) * 2 ^ (Lg + 1) := Nat.mul_self_lt_mul_self hn'
    have h2 : 2 ^ (Lg + 1) * 2 ^ (Lg + 1) = 2 ^ (2 * Lg + 2) := by ring
    have h3 : 2 ^ (2 * Lg + 3) = 2 * 2 ^ (2 * Lg + 2) := by ring
    have h4 : 2 ^ (Lg + 1) ≤ 2 ^ (2 * Lg + 2) := Nat.pow_le_pow_right (by decide) (by omega)
    have h5 : R.lab a < 2 ^ (2 * Lg + 3) := by
      rw [sq] at h1
      omega
    exact fPow_mono h5 (by omega)
  have hdatE : ∀ s ≤ T, ∀ i, epCode (fDat w e R.lab seed s i) < 2 ^ (4 * p0 + 1) := by
    intro s hs i
    apply epCode_lt hDp
    intro L d p h
    obtain ⟨hd, a, -, rfl⟩ := fDat_trace s i L d p h
    exact ⟨hlabp a, by omega⟩
  set Q := 4 * p0 + 1 with hQ
  have hQp : ∀ {x}, x < 2 ^ p0 → x < 2 ^ Q := fun hx => fPow_mono hx (by omega)
  have hfinal : 8 * Q + 2 ≤ 200 * (w.D * (j + Lg)) + 200 := by
    have hX1 : w.D ≤ w.D * (j + Lg) := Nat.le_mul_of_pos_right _ (by omega)
    have hX2 : j + Lg ≤ w.D * (j + Lg) := Nat.le_mul_of_pos_left _ hD
    rw [hQ, hp0]
    omega
  have hport : ∀ {x}, x ≤ w.D → x < 2 ^ Q := fun hx => hQp (lt_of_le_of_lt hx hDp)
  refine ⟨?_, ?_, dat, fDat_epInv T, ?_, ?_, ?_, ?_⟩
  · intro t ht i
    rcases Nat.even_or_odd' t with ⟨s, rfl | rfl⟩
    · rcases s with _ | s
      · rw [hinit i]
        simp only [phaseLight]
        apply le_trans (Nat.size_le.mpr (show (if seed i = true then 1 else 0) < 2 ^ 1 by
          split <;> norm_num))
        omega
      · have hs : s ≤ T := by omega
        rw [show 2 * (s + 1) = 2 * s + 1 + 1 by ring]
        rcases Nat.lt_or_ge s T with hsT | hsT
        · rw [((fMid R e seed hsT (hsim s hs)).2 i)]
          refine le_trans ?_ hfinal
          by_cases h : fGoes w e R.lab seed s i
          · simp only [fMidLt, fDifPos h]
            refine fMk_size (hQp (by omega)) (by positivity) (hport ?_) (hport ?_)
            · have := Nat.mod_lt s h.2
              have := w.G.degree_le (e i)
              omega
            · exact (w.G.rev (e i) _).isLt
          · simp only [fMidLt, fDifNeg h]
            exact fMk_size (hQp (by omega)) (hdatE s hs i) (by positivity) (by positivity)
        · have hsT' : s = T := le_antisymm hs hsT
          subst hsT'
          rw [hlEnd i]
          simp only [phaseLight]
          refine le_trans (Nat.size_le.mpr (hdatE _ le_rfl i)) ?_
          refine le_trans ?_ hfinal
          omega
    · have hs : s ≤ T := by omega
      rw [(hsim s hs).2 i]
      refine le_trans (fMk_size (hQp (by omega)) (hdatE s hs i) (by positivity) (by positivity))
        hfinal
  · intro i
    rw [htime, hpEnd i]
    rfl
  · intro i
    rw [htime, hlEnd i]
  · intro i hs
    exact fDat_seed hs
  · intro i L d p h
    exact (fDat_trace T i L d p h).2
  · refine ⟨fun t v => ∃ i, e i = v ∧ fDat w e R.lab seed (min t T) i ≠ none, ?_, ?_, ?_, ?_⟩
    · intro i hs
      refine ⟨i, rfl, ?_⟩
      rw [fDat_seed hs]
      simp
    · intro a b v hab hb ⟨i, hi, hd⟩
      refine ⟨i, hi, fDat_mono_ne hd ?_⟩
      omega
    · intro a u v hadj hle ⟨i0, hi0, hd0⟩
      obtain ⟨q, hq, hqu⟩ := (w.compat v u).1 hadj.symm
      have ha : a ≤ T := by omega
      rw [min_eq_left ha] at hd0
      refine ⟨e.symm v, e.apply_symm_apply v, ?_⟩
      rw [min_eq_left hle]
      set i := e.symm v with hi
      have hei : e i = v := e.apply_symm_apply v
      by_contra hnone
      obtain ⟨s, has, hsa, hsq⟩ := exists_mod_hit a (w.G.degree v) q.val hq
      have hsn : fDat w e R.lab seed s i = none := by
        by_contra hc
        exact fDat_mono_ne hc hsa.le hnone
      have hdeg : 0 < w.G.degree (e i) := by rw [hei]; omega
      have hport' : fPort w (e i) s hdeg = q := by
        apply Fin.ext
        simp only [fPort]
        rw [hei]
        exact hsq
      have hu : fDat w e R.lab seed s (e.symm u) ≠ none := by
        have : e.symm u = i0 := by rw [← hi0, Equiv.symm_apply_apply]
        rw [this]
        exact fDat_mono_ne hd0 has
      have hstep : fDat w e R.lab seed (s + 1) i ≠ none := by
        show fNext w e (fDat w e R.lab seed s) s i ≠ none
        rw [fNext_go hsn hdeg, hport', hei, hqu]
        simpa using hu
      exact fDat_mono_ne hstep hsa hnone
    · intro i ⟨i', hi', hd⟩
      have : i' = i := e.injective hi'
      subst this
      simpa [dat] using hd

end MobilityMatters.Survey.SubgraphCountingAgents.TriangleEpochFlood

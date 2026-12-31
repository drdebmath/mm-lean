module

public import MobilityMatters.Papers.BlackHoleNoLinkCertificate

@[expose] public section

/-!
# Theorem U in the paper's range `Δ ≤ n − 4`: the 8-cycle plus the black hole

`BlackHoleNoLinkCertificate.no_protocol_knows_a_link` (Theorem U) shows that no protocol meets
the per-edge goal `BlackHoleModel.Solved` of [Dobrev2006Searching], §2.1, on the 5-node wheel
and its two chord variants.  There `Δ = n − 1 = 4`, inside the range `n − 4 < Δ < n` in which
the paper itself relaxes the goal (footnote 1, p. 5; Appendix A).  This file proves the same
impossibility **inside the paper's range**: `n = 9`, `Δ = 4 ≤ n − 4 = 5`
(`no_protocol_knows_a_link_in_range`, `no_link_certificate_in_range`).  The argument is the one
of Lean `proof/bhs-ignorance-repair.md`, §1.4 ("In the paper's range `Δ ≤ n − 4`").

## The graphs

Nodes `0, …, 8`; the **rim** is the cycle `0 – 1 – ⋯ – 7 – 0`; the home base is `0`, the black
hole is `8`; ports `Fin 4`.

* `cyc`: the black hole `8` is adjacent to `0, 2, 4, 6` (degree `4`);
* `cyc02`: the chord `0 – 2` is added, and `8` is adjacent to `4` and `6` only;
* `cyc46`: the chord `4 – 6` is added, and `8` is adjacent to `0` and `2` only.

Labels: at the odd nodes the port `0` leads to the next rim node and the port `1` to the
previous one.  At `0` and `2` the rim links have the ports `0` (next), `1` (previous) and the
third link (to `8`, or the chord `0 – 2`) has the port `2`.  At `4` and `6` the third link (to
`8`, or the chord `4 – 6`) has the port `0`, and the rim links have the ports `1` (next), `2`
(previous).  The rim links carry the same labels in the three graphs, and every rim node has
the same degree in each of them.  Each graph is simple, 2-connected and of maximum degree at
most `4` (`cyc_props`, `cyc02_props`, `cyc46_props`).

## The proof

As for the wheel.  At a solved instant of the round-robin execution on `cyc`, a survivor reports
a port path whose last step is a port `r` of a rim node leading to `8`: `r = 2` (from `0`, `2`)
or `r = 0` (from `4`, `6`).  In `cyc02` (if `r = 2`) or `cyc46` (if `r = 0`) no node has a port
`r` leading to `8` (`last_port_cyc`), and the execution, with every delivery into `8` delayed,
is also an execution there (`BlackHoleModel.transfer`): the report is wrong there, and that
execution is never solved.

| statement | Lean |
|---|---|
| the three graphs; simple, 2-connected, maximum degree at most `4`, `9` nodes | `cyc`, `cyc02`, `cyc46`, `cyc_props`, … |
| 2-connectivity from a finite check | `reachL`, `reachL_sound`, `twoConnected_of_reachL` |
| an execution on `cyc` moved to a chord variant | `not_solves_of_wrong_cyc` |
| **Theorem U in range** | `no_protocol_knows_a_link_in_range` |
| the class form, `n = 9`, `Δ ≤ 4 ≤ n − 4` | `no_link_certificate_in_range` |

[Dobrev2006Searching]: https://doi.org/10.1007/s00446-006-0154-y
-/

namespace MobilityMatters.Papers.BlackHoleNoLinkCertificateInRange

open MobilityMatters.Graphs.AgentsRound MobilityMatters.Papers.BlackHoleModel
open MobilityMatters.Papers.BlackHoleNoLinkCertificate

/-! ## The three graphs -/

/-- The **8-cycle plus the black hole**: the rim `0 – 1 – ⋯ – 7 – 0` and the node `8` adjacent
to `0, 2, 4, 6`. -/
def cyc : PortGraph (Fin 9) 4 where
  degree := ![3, 2, 3, 2, 3, 2, 3, 2, 4]
  degree_le := by decide
  nbr := ![![1, 7, 8, 0], ![2, 0, 1, 1], ![3, 1, 8, 2], ![4, 2, 3, 3], ![8, 5, 3, 4],
    ![6, 4, 5, 5], ![8, 7, 5, 6], ![0, 6, 7, 7], ![0, 2, 4, 6]]
  nbr_inj := by decide
  rev := ![![1, 0, 0, 3], ![1, 0, 2, 3], ![1, 0, 1, 3], ![2, 0, 2, 3], ![2, 1, 0, 3],
    ![2, 1, 2, 3], ![3, 1, 0, 3], ![1, 1, 2, 3], ![2, 2, 0, 0]]
  rev_valid := by decide
  rev_spec := by decide

/-- `cyc` with the links `0 – 8`, `2 – 8` replaced by the **chord `0 – 2`** (port `2` at both
ends). -/
def cyc02 : PortGraph (Fin 9) 4 where
  degree := ![3, 2, 3, 2, 3, 2, 3, 2, 2]
  degree_le := by decide
  nbr := ![![1, 7, 2, 0], ![2, 0, 1, 1], ![3, 1, 0, 2], ![4, 2, 3, 3], ![8, 5, 3, 4],
    ![6, 4, 5, 5], ![8, 7, 5, 6], ![0, 6, 7, 7], ![4, 6, 8, 8]]
  nbr_inj := by decide
  rev := ![![1, 0, 2, 3], ![1, 0, 2, 3], ![1, 0, 2, 3], ![2, 0, 2, 3], ![0, 1, 0, 3],
    ![2, 1, 2, 3], ![1, 1, 0, 3], ![1, 1, 2, 3], ![0, 0, 2, 3]]
  rev_valid := by decide
  rev_spec := by decide

/-- `cyc` with the links `4 – 8`, `6 – 8` replaced by the **chord `4 – 6`** (port `0` at both
ends). -/
def cyc46 : PortGraph (Fin 9) 4 where
  degree := ![3, 2, 3, 2, 3, 2, 3, 2, 2]
  degree_le := by decide
  nbr := ![![1, 7, 8, 0], ![2, 0, 1, 1], ![3, 1, 8, 2], ![4, 2, 3, 3], ![6, 5, 3, 4],
    ![6, 4, 5, 5], ![4, 7, 5, 6], ![0, 6, 7, 7], ![0, 2, 8, 8]]
  nbr_inj := by decide
  rev := ![![1, 0, 0, 3], ![1, 0, 2, 3], ![1, 0, 1, 3], ![2, 0, 2, 3], ![0, 1, 0, 3],
    ![2, 1, 2, 3], ![0, 1, 0, 3], ![1, 1, 2, 3], ![2, 2, 2, 3]]
  rev_valid := by decide
  rev_spec := by decide

/-! ## 2-connectivity from a finite check -/

/-- The nodes of the list `l` that reach the list `S` in at most `n` steps of `R` (one
breadth-first layer per step, so the check stays linear in `n`). -/
def reachL {V : Type*} [DecidableEq V] (R : V → V → Bool) (l : List V) : ℕ → List V → List V
  | 0, S => S
  | n + 1, S => reachL R l n (l.filter (fun x => S.contains x || S.any (fun a => R x a)))

lemma reachL_sound {V : Type*} [DecidableEq V] (R : V → V → Bool) (Q : V → V → Prop)
    (hRQ : ∀ a c, R a c = true → Q a c) (l : List V) (y : V) (n : ℕ) :
    ∀ S : List V, (∀ s ∈ S, Relation.ReflTransGen Q s y) →
      ∀ x ∈ reachL R l n S, Relation.ReflTransGen Q x y := by
  induction n with
  | zero => intro S hS x hx; exact hS x hx
  | succ n ih =>
    intro S hS
    refine ih _ ?_
    intro x hx
    simp only [List.mem_filter, Bool.or_eq_true, List.contains_iff_mem, List.any_eq_true] at hx
    rcases hx.2 with h | ⟨a, ha, hxa⟩
    · exact hS x h
    · exact Relation.ReflTransGen.head (hRQ _ _ hxa) (hS a ha)

/-- **2-connectivity from a finite check** on `9` nodes: for every removed node `z`, every
other node reaches a fixed node `root z ≠ z` avoiding `z` (the links are symmetric,
`rev_spec`). -/
lemma twoConnected_of_reachL {D : ℕ} (G : PortGraph (Fin 9) D) (root : Fin 9 → Fin 9)
    (h : ∀ z x : Fin 9, x ≠ z → root z ≠ z ∧
      x ∈ reachL (fun a c => decide (a ≠ z ∧ c ≠ z ∧ Adj G a c))
        [0, 1, 2, 3, 4, 5, 6, 7, 8] 8 [root z]) :
    TwoConnected G := by
  refine ⟨by simp, ?_⟩
  intro z x y hx hy
  have toRoot : ∀ x, x ≠ z →
      Relation.ReflTransGen (fun a c => a ≠ z ∧ c ≠ z ∧ Adj G a c) x (root z) := fun x hx =>
    reachL_sound _ _ (fun a c hac => of_decide_eq_true hac) _ _ _ [root z]
      (fun s hs => by
        rw [List.mem_singleton] at hs; subst hs; exact Relation.ReflTransGen.refl) x (h z x hx).2
  have back : ∀ a c, Relation.ReflTransGen (fun a c => a ≠ z ∧ c ≠ z ∧ Adj G a c) a c →
      Relation.ReflTransGen (fun a c => a ≠ z ∧ c ≠ z ∧ Adj G a c) c a := by
    intro a c hac
    induction hac with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hbc ih =>
      obtain ⟨hb, hc, p, hp, rfl⟩ := hbc
      exact Relation.ReflTransGen.head
        ⟨hc, hb, G.rev _ p, G.rev_valid _ p hp, G.rev_spec _ p hp⟩ ih
  exact (toRoot x hx).trans (back _ _ (toRoot y hy))

/-- `cyc` is simple, 2-connected, of maximum degree at most `4`. -/
theorem cyc_props : NoLoops cyc ∧ TwoConnected cyc ∧ MaxDegreeLE cyc 4 :=
  ⟨by unfold NoLoops; decide,
    twoConnected_of_reachL cyc (fun z => if z = 0 then 1 else 0) (by decide),
    by unfold MaxDegreeLE; decide⟩

/-- The chord variant `0 – 2` is simple, 2-connected, of maximum degree at most `4`. -/
theorem cyc02_props : NoLoops cyc02 ∧ TwoConnected cyc02 ∧ MaxDegreeLE cyc02 4 :=
  ⟨by unfold NoLoops; decide,
    twoConnected_of_reachL cyc02 (fun z => if z = 0 then 1 else 0) (by decide),
    by unfold MaxDegreeLE; decide⟩

/-- The chord variant `4 – 6` is simple, 2-connected, of maximum degree at most `4`. -/
theorem cyc46_props : NoLoops cyc46 ∧ TwoConnected cyc46 ∧ MaxDegreeLE cyc46 4 :=
  ⟨by unfold NoLoops; decide,
    twoConnected_of_reachL cyc46 (fun z => if z = 0 then 1 else 0) (by decide),
    by unfold MaxDegreeLE; decide⟩

/-! ## What the agents see is the same in the three graphs -/

lemma degree_rim02 : ∀ x : Fin 9, x ≠ 8 → cyc02.degree x = cyc.degree x := by decide

lemma degree_rim46 : ∀ x : Fin 9, x ≠ 8 → cyc46.degree x = cyc.degree x := by decide

/-- The links of `cyc` that do not lead to the black hole are the rim links: the same, with the
same labels, in the chord variant `0 – 2`, and they do not lead to `8` there either. -/
lemma link_rim02 : ∀ (x : Fin 9) (p : Fin 4), x ≠ 8 → p.val < cyc.degree x →
    cyc.nbr x p ≠ 8 →
    cyc02.nbr x p = cyc.nbr x p ∧ cyc02.rev x p = cyc.rev x p ∧ cyc02.nbr x p ≠ 8 := by
  decide

lemma link_rim46 : ∀ (x : Fin 9) (p : Fin 4), x ≠ 8 → p.val < cyc.degree x →
    cyc.nbr x p ≠ 8 →
    cyc46.nbr x p = cyc.nbr x p ∧ cyc46.rev x p = cyc.rev x p ∧ cyc46.nbr x p ≠ 8 := by
  decide

/-- **The last port decides which chord defeats it**: a port `r` that leads to `8` in `cyc`
leads to `8` from no node of one of the two chord variants (`r = 2`: `cyc02`; `r = 0`:
`cyc46`). -/
lemma last_port_cyc : ∀ (y : Fin 9) (r : Fin 4), r.val < cyc.degree y → cyc.nbr y r = 8 →
    (∀ y' : Fin 9, ¬ (r.val < cyc02.degree y' ∧ cyc02.nbr y' r = 8)) ∨
    (∀ y' : Fin 9, ¬ (r.val < cyc46.degree y' ∧ cyc46.nbr y' r = 8)) := by
  decide

/-! ## Theorem U in range -/

/-- **An execution on `cyc` moved to a chord variant**: if, at a solved instant of an execution
on `cyc` (black hole `8`, home base `0`), a terminated agent's report does not lead to `8` in a
graph `G₂` with the same rim, then the protocol does not solve `G₂`. -/
lemma not_solves_of_wrong_cyc (G₂ : PortGraph (Fin 9) 4)
    (hdeg : ∀ x : Fin 9, x ≠ 8 → G₂.degree x = cyc.degree x)
    (hlink : ∀ (x : Fin 9) (p : Fin 4), x ≠ 8 → p.val < cyc.degree x → cyc.nbr x p ≠ 8 →
      G₂.nbr x p = cyc.nbr x p ∧ G₂.rev x p = cyc.rev x p ∧ G₂.nbr x p ≠ 8)
    {S W : Type*} (P : Protocol S W 4) {k : ℕ} (σ : ℕ → Fin k × Bool) (T : ℕ)
    (hsol : Solved (net cyc) 8 (run (net cyc) 8 0 P σ T))
    (hwrong : ∃ i out, (run (net cyc) 8 0 P σ T).status i = .done out ∧
      follow (net G₂) ((run (net cyc) 8 0 P σ T).pos i) out ≠ some 8) :
    ¬ Solves G₂ 0 8 P k := by
  obtain ⟨σ', hσ', hn⟩ := transfer (net cyc) (net G₂) 8 0 8 0 P id id rfl σ T
    (fun t _ _ _ => ⟨fun _ hy => hy, rfl,
      hdeg _ (pos_ne_black (net cyc) 8 0 P σ (by decide) t (σ t).1)⟩)
    (fun t _ p _ hst hne => hlink _ p (pos_ne_black (net cyc) 8 0 P σ (by decide) t (σ t).1)
      (transit_valid (net cyc) 8 0 P σ t (σ t).1 p hst) hne)
    hsol hwrong
  rintro ⟨-, hs⟩
  obtain ⟨T', hT'⟩ := hs σ' hσ'
  exact hn T' hT'

/-- **Theorem U in the paper's range `Δ ≤ n − 4`.**  No protocol (with any state and whiteboard
types) and no team size solves, for the per-edge goal `Solved` of [Dobrev2006Searching], §2.1
(every survivor reports a port path to the black hole), all three of `cyc` (the 8-cycle plus
the black hole adjacent to `0, 2, 4, 6`), its chord variant `0 – 2` and its chord variant
`4 – 6`, with the home base `0` and the black hole at `8`.  The three graphs have `n = 9`
nodes and ports `Fin 4`, so one protocol of agents that know `n` and `Δ = 4` runs on all
three. -/
theorem no_protocol_knows_a_link_in_range {S W : Type*} (P : Protocol S W 4) (k : ℕ) :
    ¬ (Solves cyc 0 8 P k ∧ Solves cyc02 0 8 P k ∧ Solves cyc46 0 8 P k) := by
  rintro ⟨⟨hk, hW⟩, h02, h46⟩
  set σ := roundRobin k hk
  obtain ⟨T, hT⟩ := hW σ (roundRobin_fair k hk)
  obtain ⟨⟨z, hz⟩, hall⟩ := id hT
  obtain ⟨out, hd, hf⟩ := hall z hz
  have hx := pos_ne_black (net cyc) 8 0 P σ (by decide) T z
  obtain ⟨pre, r, y, rfl, -, hr, hy⟩ := follow_eq_some_last (net cyc) _ 8 out hx hf
  have hwrong : ∀ G₂ : PortGraph (Fin 9) 4,
      (∀ y' : Fin 9, ¬ (r.val < G₂.degree y' ∧ G₂.nbr y' r = 8)) →
      follow (net G₂) ((run (net cyc) 8 0 P σ T).pos z) (pre ++ [r]) ≠ some 8 := by
    intro G₂ hG₂ hc
    obtain ⟨y', -, h1, h2⟩ := follow_append_singleton (net G₂) _ pre r 8 hc
    exact hG₂ y' ⟨h1, h2⟩
  rcases last_port_cyc y r hr hy with h | h
  · exact not_solves_of_wrong_cyc cyc02 degree_rim02 link_rim02 P σ T hT
      ⟨z, _, hd, hwrong _ h⟩ h02
  · exact not_solves_of_wrong_cyc cyc46 degree_rim46 link_rim46 P σ T hT
      ⟨z, _, hd, hwrong _ h⟩ h46

/-- **Theorem U in the form of the class, in the paper's range**: three simple 2-connected
graphs on `n = 9` nodes, of maximum degree at most `Δ = 4 ≤ n − 4`, with the same home base
and the same black hole, such that no protocol and no team solves all three for the per-edge
goal `Solved`.  These are instances of the class of `model_async_whiteboards`
(`Assemble.BlackHole.GraphInst`: simple, 2-connected port graphs on `Fin n` with ports
`Fin D`), here with `D = 4`. -/
theorem no_link_certificate_in_range :
    4 ≤ 9 - 4 ∧
    ∃ G₁ G₂ G₃ : PortGraph (Fin 9) 4,
      (NoLoops G₁ ∧ TwoConnected G₁ ∧ MaxDegreeLE G₁ 4) ∧
      (NoLoops G₂ ∧ TwoConnected G₂ ∧ MaxDegreeLE G₂ 4) ∧
      (NoLoops G₃ ∧ TwoConnected G₃ ∧ MaxDegreeLE G₃ 4) ∧
      ∀ {S W : Type} (P : Protocol S W 4) (k : ℕ),
        ¬ (Solves G₁ 0 8 P k ∧ Solves G₂ 0 8 P k ∧ Solves G₃ 0 8 P k) :=
  ⟨by decide, cyc, cyc02, cyc46, cyc_props, cyc02_props, cyc46_props,
    fun P k => no_protocol_knows_a_link_in_range P k⟩

#print axioms no_protocol_knows_a_link_in_range
#print axioms no_link_certificate_in_range

end MobilityMatters.Papers.BlackHoleNoLinkCertificateInRange

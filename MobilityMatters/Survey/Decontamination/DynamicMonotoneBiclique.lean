module

public import MobilityMatters.Survey.Decontamination.DynamicMonotoneModel
public import Mathlib.Combinatorics.SimpleGraph.CompleteMultipartite
public import Mathlib.Logic.Encodable.Basic
public import Mathlib.Logic.Equiv.Fin.Basic

@[expose] public section

/-!
# Decontamination of `K_{p,p}` with `p + 2` agents

Hub task #6907.  Model: `DynamicMonotoneModel.lean`.

Theorem 1 of [Bar2026Monotone] (p. 6): "There exists a graph G with n nodes, and maximum degree n/2,
on which no deterministic algorithm can solve network decontamination monotonically with n-2 initially
co-located agents, in the finite edge reappearance model of dynamicity, where n > 4."  The graph of its
proof is `K_{n/2,n/2}`.

**The witness graph of its proof fails for even `n ≥ 8`; for the existential statement see `DynamicMonotoneMany.lean`.**
On `K_{p,p}` with `n = 2p`, `p + 2` agents suffice, and `p + 2 ≤ n - 2` for `p ≥ 4`.  Another graph of
maximum degree `n/2` could still need `n - 1` agents, so this does not refute the printed theorem.

| source | Lean name | status |
|---|---|---|
| Theorem 1, p. 6, for some graph | none | not here: `DynamicMonotoneMany.lean` proves it without the degree condition and refutes it with it for `n ≥ 10`, ports and home fixed first |
| the claim of its proof for `K_{n/2,n/2}`, p. 6-7 | `bicliqueLower` | DEFINED |
| that claim fails for every even `n ≥ 8` | `not_bicliqueLower` | PROVED |
| `p + 2` agents clean `K_{p,p}` under FTEA, for every `p ≥ 1` (our strategy) | `bicliqueUpper` | PROVED |
| such worlds exist, and one is solved with `n - 2` agents | `bicliqueWorld_ok`, `biclique_solved` | PROVED |
| the class of the uniform form of row 0 (replaced on 27 Dec 2026) contains a solved instance | `lb_row0_met` | PROVED |
| `n = 6`: 4 agents on `K_{3,3}` | none | NOT FORMALISED |

**The step that fails in the source** (p. 7, Strategy-1): with one side guarded, the remaining
`n/2 - 2` agents are said to be unable to clean a node of the other side.  Two agents can: one stays
on the node and the other crosses its edges one after the other.

**The strategy** (`bicAlgo`, ours).  One agent stays on the home.  The others cross to one neighbour
`b 0`.  From there `p - 1` settlers go to the other nodes on the side of the home, one behind each
port.  Now that side is guarded and every edge of `b 0` has been crossed.  The anchor and the walker
return to the home and visit the other neighbours `b j` together: the anchor stays on `b j` while the
walker crosses every edge of `b j` back and forth.  Every missing edge is simply waited for.  The proof
has one predicate for each phase (`Bic.PHome`, `Bic.PNew`, `Bic.PAt`, `Bic.POut`, and `Bic.ZHome`,
`Bic.ZNew`, `Bic.ZAt` for `b 0`) and uses `dmSolves_of_careful`.
-/

namespace MobilityMatters.Survey.Decontamination.DynamicMonotoneModel

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.Decontamination

/-- The footprint is the complete bipartite graph `K_{p,p}`. -/
def IsBiclique (p : ℕ) (w : DMWorld) : Prop :=
  Nonempty (w.inst.H ≃g completeBipartiteGraph (Fin p) (Fin p))

/-! ### The strategy -/

/-- The states of the agents.  `j` counts the ports of the home, `q` the ports of the node being
cleaned, `h` is the port that leads back to the home. -/
inductive BicState where
  | init
  | idle
  | settlerHome (i : ℕ)
  | settlerAt (i : ℕ)
  | anchorHome (j : ℕ)
  | anchorAt (j : ℕ)
  | walkerHome (j : ℕ)
  | walkerNew (j : ℕ)
  | walkerAt (j q h : ℕ)
  | walkerOut (j q h : ℕ)

/-- The state as four numbers. -/
def BicState.toQuad : BicState → ℕ × ℕ × ℕ × ℕ
  | .init => (0, 0, 0, 0)
  | .idle => (1, 0, 0, 0)
  | .settlerHome i => (2, i, 0, 0)
  | .settlerAt i => (3, i, 0, 0)
  | .anchorHome j => (4, j, 0, 0)
  | .anchorAt j => (5, j, 0, 0)
  | .walkerHome j => (6, j, 0, 0)
  | .walkerNew j => (7, j, 0, 0)
  | .walkerAt j q h => (8, j, q, h)
  | .walkerOut j q h => (9, j, q, h)

/-- The state behind four numbers. -/
def BicState.ofQuad : ℕ × ℕ × ℕ × ℕ → BicState
  | (0, _, _, _) => .init
  | (1, _, _, _) => .idle
  | (2, i, _, _) => .settlerHome i
  | (3, i, _, _) => .settlerAt i
  | (4, j, _, _) => .anchorHome j
  | (5, j, _, _) => .anchorAt j
  | (6, j, _, _) => .walkerHome j
  | (7, j, _, _) => .walkerNew j
  | (8, j, q, h) => .walkerAt j q h
  | (_, j, q, h) => .walkerOut j q h

/-- The state as a natural number. -/
def BicState.enc (s : BicState) : ℕ := Encodable.encode s.toQuad

/-- The state behind a natural number. -/
def BicState.dec (n : ℕ) : BicState :=
  .ofQuad ((Encodable.decode n).getD (0, 0, 0, 0))

theorem BicState.dec_enc (s : BicState) : BicState.dec s.enc = s := by
  unfold BicState.dec BicState.enc
  rw [Encodable.encodek]
  cases s <;> rfl

open BicState (dec enc)

/-- The role of the agent with `r` smaller identifiers: `1` is the anchor, `2` the walker, the
next `p - 1` are the settlers, and the others stay on the home. -/
def bicRole (p r : ℕ) : BicState :=
  if r = 1 then .anchorHome 0 else if r = 2 then .walkerHome 0 else
    if 3 ≤ r ∧ r < p + 2 then .settlerHome (r - 3) else .idle

/-- The port of settler `i` on the first node, which skips the port `e` to the home. -/
def bicSkip (e i : ℕ) : ℕ := if i < e then i else i + 1

/-- Go through port `r` as soon as it is present. -/
def bicWait (v : DMView) (r : ℕ) (s' s : BicState) : ℕ × Option ℕ :=
  if v.present r = true then (s'.enc, some r) else (s.enc, none)

open Classical in
/-- What an agent does, by its state. -/
noncomputable def bicAct (p l : ℕ) (s : BicState) (v : DMView) : ℕ × Option ℕ :=
  match s with
  | .init => ((bicRole p (v.here.filter fun x => x.1 < l).card).enc, none)
  | .idle => (BicState.idle.enc, none)
  | .settlerHome i => bicWait v 0 (.settlerAt i) (.settlerHome i)
  | .settlerAt i => bicWait v (bicSkip (v.entry.getD 0) i) .idle (.settlerAt i)
  | .anchorHome j => bicWait v j (.anchorAt j) (.anchorHome j)
  | .anchorAt j =>
    if v.here.card = 2 ∧ ∃ x ∈ v.here, ∃ h, dec x.2 = .walkerAt j p h then
      bicWait v (v.entry.getD 0) (.anchorHome (j + 1)) (.anchorAt j)
    else ((BicState.anchorAt j).enc, none)
  | .walkerHome j => bicWait v j (.walkerNew j) (.walkerHome j)
  | .walkerNew j => ((BicState.walkerAt j (if j = 0 then p else 0) (v.entry.getD 0)).enc, none)
  | .walkerAt j q h =>
    if q < p then bicWait v q (.walkerOut j q h) (.walkerAt j q h)
    else if v.here.card = 2 then bicWait v h (.walkerHome (j + 1)) (.walkerAt j q h)
    else ((BicState.walkerAt j q h).enc, none)
  | .walkerOut j q h => bicWait v (v.entry.getD 0) (.walkerAt j (q + 1) h) (.walkerOut j q h)

/-- **The strategy with `p + 2` agents on `K_{p,p}`** (ours, not the source's). -/
noncomputable def bicAlgo (p : ℕ) : DMAlgo where
  init _ := BicState.init.enc
  step l n v := bicAct p l (dec n) v

/-! ### The data of a biclique world -/

/-- What the proof uses of a world on `K_{p,p}` with at least `p + 2` agents. -/
structure Bic (p : ℕ) (w : DMWorld) where
  /-- the home -/
  home : Fin w.inst.n
  /-- the side of a node -/
  side : Fin w.inst.n → Bool
  /-- the node behind a port -/
  nb : Fin w.inst.n → ℕ → Fin w.inst.n
  /-- the port back -/
  rv : Fin w.inst.n → ℕ → ℕ
  /-- the rank of an agent's identifier -/
  rk : Fin w.inst.team → ℕ
  /-- an agent that stays -/
  Z : Fin w.inst.team
  /-- the anchor -/
  A : Fin w.inst.team
  /-- the walker -/
  W : Fin w.inst.team
  start : ∀ x, w.inst.start x = home
  adj : ∀ u v, w.inst.H.Adj u v ↔ side u ≠ side v
  nbr : ∀ v r, r < p → dmNbr w v r = some (nb v r, rv v r)
  rv_lt : ∀ v r, r < p → rv v r < p
  back : ∀ v r, r < p → nb (nb v r) (rv v r) = v
  onto : ∀ v u, w.inst.H.Adj v u → ∃ r < p, nb v r = u
  nb_adj : ∀ v r, r < p → w.inst.H.Adj v (nb v r)
  noport : ∀ v r, p ≤ r → dmNbr w v r = none
  rk_def : ∀ x, rk x = (Finset.univ.filter fun y => w.inst.labels y < w.inst.labels x).card
  rk_inj : Function.Injective rk
  rk_Z : rk Z = 0
  rk_A : rk A = 1
  rk_W : rk W = 2
  settler : ∀ i, i + 1 < p → ∃ x, rk x = i + 3
  pos : 1 ≤ p
  recur : ∀ u v, w.inst.H.Adj u v → ∀ N, ∃ t ≥ N, (w.round t).Adj u v

theorem biclique_degree {p : ℕ} {w : DMWorld} (h : IsBiclique p w) (v : Fin w.inst.n) :
    w.inst.G.degree v = p := by
  classical
  obtain ⟨φ⟩ := h
  have h1 : (Finset.univ.filter fun u => w.inst.H.Adj v u).card = w.inst.G.degree v := by
    let f : Fin (w.inst.G.degree v) → Fin w.inst.n := fun r =>
      w.inst.G.nbr v ⟨r.val, lt_of_lt_of_le r.isLt (w.inst.G.degree_le v)⟩
    have hf : Function.Injective f := by
      intro r r' hr
      by_contra hne
      exact w.inst.G.nbr_inj v _ _ r.isLt r'.isLt
        (fun h => hne (Fin.ext (Fin.mk.inj h))) hr
    have : (Finset.univ.filter fun u => w.inst.H.Adj v u) = Finset.univ.image f := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      rw [w.inst.compat]
      constructor
      · rintro ⟨r, hr, h⟩; exact ⟨⟨r.val, hr⟩, h⟩
      · rintro ⟨r, h⟩; exact ⟨_, r.isLt, h⟩
    rw [this, Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_fin]
  have h2 : (Finset.univ.filter fun u => w.inst.H.Adj v u).card =
      (Finset.univ.filter fun u => (completeBipartiteGraph (Fin p) (Fin p)).Adj (φ v) u).card := by
    refine Finset.card_equiv φ.toEquiv fun u => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (φ.map_rel_iff (a := v) (b := u)).symm
  rw [← h1, h2]
  rcases φ v with i | i
  · have : (Finset.univ.filter fun u => (completeBipartiteGraph (Fin p) (Fin p)).Adj
        (Sum.inl i) u) = Finset.univ.map Function.Embedding.inr := by
      ext u; rcases u with u | u <;> simp
    rw [this]; simp
  · have : (Finset.univ.filter fun u => (completeBipartiteGraph (Fin p) (Fin p)).Adj
        (Sum.inr i) u) = Finset.univ.map Function.Embedding.inl := by
      ext u; rcases u with u | u <;> simp
    rw [this]; simp

theorem exists_bic {p : ℕ} (hp : 1 ≤ p) {w : DMWorld} (h : IsBiclique p w)
    (hk : p + 2 ≤ w.inst.team)
    (hrec : ∀ u v, w.inst.H.Adj u v → ∀ N, ∃ t ≥ N, (w.round t).Adj u v) :
    Nonempty (Bic p w) := by
  classical
  have hdeg := biclique_degree h
  have hD : ∀ (v : Fin w.inst.n) {r}, r < p → r < w.inst.D := fun v r hr =>
    lt_of_lt_of_le (by rw [hdeg]; exact hr) (w.inst.G.degree_le v)
  let rk : Fin w.inst.team → ℕ := fun x =>
    (Finset.univ.filter fun y => w.inst.labels y < w.inst.labels x).card
  have hlt : ∀ x y, w.inst.labels x < w.inst.labels y → rk x < rk y := by
    intro x y hxy
    refine Finset.card_lt_card (Finset.ssubset_iff_of_subset ?_ |>.mpr ⟨x, by simpa using hxy, by simp⟩)
    intro z hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
    omega
  have hinj : Function.Injective rk := by
    intro x y hxy
    rcases Nat.lt_trichotomy (w.inst.labels x) (w.inst.labels y) with h1 | h1 | h1
    · exact absurd hxy (hlt x y h1).ne
    · exact w.labels_inj h1
    · exact absurd hxy (hlt y x h1).ne'
  have hrk : ∀ x, rk x < w.inst.team := by
    intro x
    have hx : x ∉ Finset.univ.filter fun y => w.inst.labels y < w.inst.labels x := by simp
    have := Finset.card_lt_univ_of_notMem hx
    simpa [rk] using this
  have hsurj : ∀ r < w.inst.team, ∃ x, rk x = r := by
    intro r hr
    have hb : Function.Bijective (fun x => (⟨rk x, hrk x⟩ : Fin w.inst.team)) :=
      Finite.injective_iff_bijective.mp fun x y h => hinj (congrArg Fin.val h)
    obtain ⟨x, hx⟩ := hb.2 ⟨r, hr⟩
    exact ⟨x, congrArg Fin.val hx⟩
  obtain ⟨φ⟩ := h
  obtain ⟨Z, hZ⟩ := hsurj 0 (by omega)
  obtain ⟨A, hA⟩ := hsurj 1 (by omega)
  obtain ⟨W, hW⟩ := hsurj 2 (by omega)
  refine ⟨{
    home := w.inst.start Z
    side := fun v => (φ v).isLeft
    nb := fun v r => if h : r < p then w.inst.G.nbr v ⟨r, hD v h⟩ else v
    rv := fun v r => if h : r < p then (w.inst.G.rev v ⟨r, hD v h⟩).val else 0
    rk := rk
    Z := Z, A := A, W := W
    start := fun x => w.rooted x Z
    adj := ?_, nbr := ?_, rv_lt := ?_, back := ?_, onto := ?_, nb_adj := ?_, noport := ?_
    rk_def := fun _ => rfl
    rk_inj := hinj, rk_Z := hZ, rk_A := hA, rk_W := hW
    settler := fun i hi => hsurj _ (by omega)
    pos := hp, recur := hrec }⟩
  · intro u v
    rw [← φ.map_rel_iff, completeBipartiteGraph_adj]
    cases φ u <;> cases φ v <;> simp
  · intro v r hr
    simp only [hr, dite_true]
    exact dite_eq_left (by rw [hdeg]; exact hr)
  · intro v r hr
    simp only [hr, dite_true]
    have := w.inst.G.rev_valid v ⟨r, hD v hr⟩ (by rw [hdeg]; exact hr)
    rwa [hdeg] at this
  · intro v r hr
    have h1 := w.inst.G.rev_valid v ⟨r, hD v hr⟩ (by rw [hdeg]; exact hr)
    rw [hdeg] at h1
    simp only [hr, h1, dite_true]
    exact w.inst.G.rev_spec v ⟨r, hD v hr⟩ (by rw [hdeg]; exact hr)
  · intro v u huv
    obtain ⟨r, hr, h1⟩ := (w.inst.compat v u).mp huv
    rw [hdeg] at hr
    exact ⟨r.val, hr, by simp only [hr, dite_true]; exact h1⟩
  · intro v r hr
    simp only [hr, dite_true]
    exact (w.inst.compat _ _).mpr ⟨⟨r, hD v hr⟩, by rw [hdeg]; exact hr, rfl⟩
  · intro v r hr
    exact dite_eq_right (by rw [hdeg]; omega)

namespace Bic

variable {p : ℕ} {w : DMWorld} (B : Bic p w) {t : ℕ}

/-- The run of the strategy. -/
noncomputable abbrev run (_ : Bic p w) (t : ℕ) : DMConf w.inst.team w.inst.n :=
  dmRun (bicAlgo p) w t

/-- The state of an agent. -/
noncomputable def st (B : Bic p w) (t : ℕ) (x : Fin w.inst.team) : BicState := dec ((B.run t).mem x)

/-- The edge `s(u, v)` has been crossed before round `t`. -/
abbrev hist (_ : Bic p w) (t : ℕ) (u v : Fin w.inst.n) : Prop := DMHist (bicAlgo p) w t s(u, v)

/-- No node is left in round `t` before all its edges are crossed. -/
def Care (B : Bic p w) (t : ℕ) : Prop := ∀ y, (∃ z, (B.run (t + 1)).pos z = (B.run t).pos y) ∨
  ∀ u, w.inst.H.Adj ((B.run t).pos y) u → B.hist (t + 1) ((B.run t).pos y) u

theorem decide_eq (x : Fin w.inst.team) : dmDecide (bicAlgo p) w t (B.run t) x =
    bicAct p (w.inst.labels x) (B.st t x) (dmView w t (B.run t) x) := rfl

theorem present_iff {x : Fin w.inst.team} {r : ℕ} (hr : r < p) :
    (dmView w t (B.run t) x).present r = true ↔
      (w.round t).Adj ((B.run t).pos x) (B.nb ((B.run t).pos x) r) := by
  classical
  change decide _ = true ↔ _
  rw [decide_eq_true_iff, B.nbr _ _ hr]
  constructor
  · rintro ⟨u, q, h, h'⟩; cases h; exact h'
  · intro h; exact ⟨_, _, rfl, h⟩

/-- Nothing but the state changes. -/
theorem stay {x : Fin w.inst.team} {s' : BicState}
    (h : dmDecide (bicAlgo p) w t (B.run t) x = (s'.enc, none)) :
    (B.run (t + 1)).pos x = (B.run t).pos x ∧ (B.run (t + 1)).entry x = (B.run t).entry x ∧
      B.st (t + 1) x = s' := by
  refine ⟨?_, ?_, ?_⟩
  · rw [dmRun_pos_succ, h]; rfl
  · rw [dmRun_entry_succ, h]; rfl
  · unfold st; rw [dmRun_mem_succ, h]; exact s'.dec_enc

/-- An agent that waits for port `r`. -/
theorem wait {x : Fin w.inst.team} {v : Fin w.inst.n} {r : ℕ} {s s' : BicState} (hr : r < p)
    (hx : (B.run t).pos x = v)
    (h : dmDecide (bicAlgo p) w t (B.run t) x = bicWait (dmView w t (B.run t) x) r s' s) :
    ((w.round t).Adj v (B.nb v r) → (B.run (t + 1)).pos x = B.nb v r ∧
      (B.run (t + 1)).entry x = some (B.rv v r) ∧ B.st (t + 1) x = s' ∧
      B.hist (t + 1) v (B.nb v r)) ∧
    (¬ (w.round t).Adj v (B.nb v r) → (B.run (t + 1)).pos x = v ∧
      (B.run (t + 1)).entry x = (B.run t).entry x ∧ B.st (t + 1) x = s) := by
  subst hx
  have hp := B.present_iff (t := t) (x := x) hr
  constructor
  · intro hadj
    have h1 : dmDecide (bicAlgo p) w t (B.run t) x = (s'.enc, some r) :=
      h.trans (ite_eq_left (hp.mpr hadj))
    have h2 := dmMove_go (t := t) (e := (B.run t).entry x) (B.nbr _ _ hr) hadj
    have h3 : (B.run (t + 1)).pos x = B.nb ((B.run t).pos x) r := by
      rw [dmRun_pos_succ, h1]; exact congrArg Prod.fst h2
    refine ⟨h3, ?_, ?_, t, by omega, x, ?_, ?_⟩
    · rw [dmRun_entry_succ, h1]; exact congrArg Prod.snd h2
    · unfold st; rw [dmRun_mem_succ, h1]; exact s'.dec_enc
    · rw [h3]; exact hadj.ne
    · rw [h3]
  · intro hadj
    exact B.stay (h.trans (ite_eq_right fun h' => hadj (hp.mp h')))

/-! ### Roles and places -/

/-- The nodes behind the ports of the home. -/
def b (j : ℕ) : Fin w.inst.n := B.nb B.home j

/-- The port of `b j` to the home. -/
def e (j : ℕ) : ℕ := B.rv B.home j

/-- The node of settler `i`. -/
def sn (i : ℕ) : Fin w.inst.n := B.nb (B.b 0) (bicSkip (B.e 0) i)

theorem skip_lt {i : ℕ} (hi : i + 1 < p) : bicSkip (B.e 0) i < p := by
  unfold bicSkip; split <;> omega

theorem b_back {j : ℕ} (hj : j < p) : B.nb (B.b j) (B.e j) = B.home := B.back _ _ hj

theorem e_lt {j : ℕ} (hj : j < p) : B.e j < p := B.rv_lt _ _ hj

theorem side_b {j : ℕ} (hj : j < p) : B.side (B.b j) ≠ B.side B.home :=
  ((B.adj _ _).mp (B.nb_adj B.home j hj)).symm

theorem side_nb {j r : ℕ} (hj : j < p) (hr : r < p) : B.side (B.nb (B.b j) r) = B.side B.home := by
  have h1 := (B.adj _ _).mp (B.nb_adj (B.b j) r hr)
  have h2 := B.side_b hj
  revert h1 h2
  cases B.side (B.b j) <;> cases B.side B.home <;> cases B.side (B.nb (B.b j) r) <;> simp

theorem side_sn {i : ℕ} (hi : i + 1 < p) : B.side (B.sn i) = B.side B.home :=
  B.side_nb (by omega) (B.skip_lt hi)

theorem roles (y : Fin w.inst.team) : (B.rk y = 0 ∨ p + 2 ≤ B.rk y) ∨ y = B.A ∨ y = B.W ∨
    ∃ i, B.rk y = i + 3 ∧ i + 1 < p := by
  by_cases h1 : B.rk y = 1
  · exact Or.inr (Or.inl (B.rk_inj (h1.trans B.rk_A.symm)))
  by_cases h2 : B.rk y = 2
  · exact Or.inr (Or.inr (Or.inl (B.rk_inj (h2.trans B.rk_W.symm))))
  by_cases h3 : B.rk y = 0 ∨ p + 2 ≤ B.rk y
  · exact Or.inl h3
  · exact Or.inr (Or.inr (Or.inr ⟨B.rk y - 3, by omega, by omega⟩))

theorem A_ne_W : B.A ≠ B.W := fun h => by
  have := congrArg B.rk h; rw [B.rk_A, B.rk_W] at this; omega

/-- The number of agents an agent sees. -/
theorem here_card (x : Fin w.inst.team) : (dmView w t (B.run t) x).here.card =
    (Finset.univ.filter fun y => (B.run t).pos y = (B.run t).pos x).card := by
  classical
  unfold dmView
  rw [Finset.card_image_of_injective _ fun y z h => w.labels_inj (congrArg Prod.fst h)]

theorem mem_here {x : Fin w.inst.team} {q : ℕ × ℕ} :
    q ∈ (dmView w t (B.run t) x).here ↔
      ∃ y, (B.run t).pos y = (B.run t).pos x ∧ (w.inst.labels y, (B.run t).mem y) = q := by
  classical
  unfold dmView
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]

/-! ### The phases -/

/-- The spare agents stay on the home. -/
def Others (t : ℕ) : Prop := ∀ y, (B.rk y = 0 ∨ p + 2 ≤ B.rk y) →
  (B.run t).pos y = B.home ∧ B.st t y = .idle

/-- Settler `y` has reached its node. -/
def Settled (t : ℕ) (y : Fin w.inst.team) (i : ℕ) : Prop :=
  (B.run t).pos y = B.sn i ∧ B.st t y = .idle ∧ B.hist t (B.b 0) (B.sn i)

/-- Settler `y` waits on the first node. -/
def Pend (t : ℕ) (y : Fin w.inst.team) (i : ℕ) : Prop :=
  (B.run t).pos y = B.b 0 ∧ (B.run t).entry y = some (B.e 0) ∧ B.st t y = .settlerAt i

/-- All settlers have reached their nodes. -/
def Sett (t : ℕ) : Prop := ∀ y i, B.rk y = i + 3 → i + 1 < p → B.Settled t y i

/-- The nodes behind the first `j` ports of the home are finished. -/
def Past (t j : ℕ) : Prop := ∀ j' < j, ∀ u, w.inst.H.Adj (B.b j') u → B.hist t (B.b j') u

/-- The anchor holds `b j`. -/
def Anch (t j : ℕ) : Prop := (B.run t).pos B.A = B.b j ∧ (B.run t).entry B.A = some (B.e j) ∧
  B.st t B.A = .anchorAt j ∧ B.hist t (B.b j) B.home

/-- Anchor and walker are on the home, `j ≥ 1` nodes are finished. -/
def PHome (j t : ℕ) : Prop := B.Others t ∧ B.Sett t ∧ B.Past t j ∧
  ((B.run t).pos B.A = B.home ∧ B.st t B.A = .anchorHome j) ∧
  (B.run t).pos B.W = B.home ∧ B.st t B.W = .walkerHome j

/-- Anchor and walker have just entered `b j`. -/
def PNew (j t : ℕ) : Prop := B.Others t ∧ B.Sett t ∧ B.Past t j ∧ B.Anch t j ∧
  (B.run t).pos B.W = B.b j ∧ (B.run t).entry B.W = some (B.e j) ∧ B.st t B.W = .walkerNew j

/-- The walker is on `b j` and has crossed its first `q` edges. -/
def PAt (j q t : ℕ) : Prop := B.Others t ∧ B.Sett t ∧ B.Past t j ∧ B.Anch t j ∧
  ((B.run t).pos B.W = B.b j ∧ B.st t B.W = .walkerAt j q (B.e j)) ∧
  ∀ r < q, B.hist t (B.b j) (B.nb (B.b j) r)

/-- The walker is behind port `q` of `b j`. -/
def POut (j q t : ℕ) : Prop := B.Others t ∧ B.Sett t ∧ B.Past t j ∧ B.Anch t j ∧
  ((B.run t).pos B.W = B.nb (B.b j) q ∧ (B.run t).entry B.W = some (B.rv (B.b j) q) ∧
    B.st t B.W = .walkerOut j q (B.e j)) ∧
  ∀ r < q + 1, B.hist t (B.b j) (B.nb (B.b j) r)

/-- Everybody waits on the home. -/
def ZHome (t : ℕ) : Prop := B.Others t ∧
  (∀ y i, B.rk y = i + 3 → i + 1 < p →
    (B.run t).pos y = B.home ∧ B.st t y = .settlerHome i) ∧
  ((B.run t).pos B.A = B.home ∧ B.st t B.A = .anchorHome 0) ∧
  (B.run t).pos B.W = B.home ∧ B.st t B.W = .walkerHome 0

/-- Everybody but the spare agents has just entered `b 0`. -/
def ZNew (t : ℕ) : Prop := B.Others t ∧ B.Anch t 0 ∧
  (∀ y i, B.rk y = i + 3 → i + 1 < p → B.Pend t y i) ∧
  (B.run t).pos B.W = B.b 0 ∧ (B.run t).entry B.W = some (B.e 0) ∧ B.st t B.W = .walkerNew 0

/-- The settlers leave `b 0`; the first `n` of them have left. -/
def ZAt (n t : ℕ) : Prop := B.Others t ∧ B.Anch t 0 ∧
  (∀ y i, B.rk y = i + 3 → i + 1 < p → B.Settled t y i ∨ (n ≤ i ∧ B.Pend t y i)) ∧
  (B.run t).pos B.W = B.b 0 ∧ B.st t B.W = .walkerAt 0 p (B.e 0)

/-! ### What each kind of agent does in one round -/

variable {B}

theorem hist_mono {u v : Fin w.inst.n} (h : B.hist t u v) : B.hist (t + 1) u v :=
  DMHist.mono (Nat.le_succ t) h

theorem idle_step {y : Fin w.inst.team} (h : B.st t y = .idle) :
    (B.run (t + 1)).pos y = (B.run t).pos y ∧ B.st (t + 1) y = .idle := by
  have := B.stay (t := t) (x := y) (s' := .idle) (by rw [decide_eq, h]; rfl)
  exact ⟨this.1, this.2.2⟩

theorem Others.step (h : B.Others t) : B.Others (t + 1) := fun y hy => by
  have h1 := h y hy
  have h2 := idle_step h1.2
  exact ⟨h2.1.trans h1.1, h2.2⟩

theorem Settled.step {y : Fin w.inst.team} {i : ℕ} (h : B.Settled t y i) :
    B.Settled (t + 1) y i := by
  have h2 := idle_step h.2.1
  exact ⟨h2.1.trans h.1, h2.2, hist_mono h.2.2⟩

theorem Sett.step (h : B.Sett t) : B.Sett (t + 1) := fun y i h1 h2 => (h y i h1 h2).step

theorem Past.step {j : ℕ} (h : B.Past t j) : B.Past (t + 1) j := fun j' hj u hu =>
  hist_mono (h j' hj u hu)

theorem Pend.step {y : Fin w.inst.team} {i : ℕ} (hi : i + 1 < p) (h : B.Pend t y i) :
    ((w.round t).Adj (B.b 0) (B.sn i) → B.Settled (t + 1) y i) ∧
    (¬ (w.round t).Adj (B.b 0) (B.sn i) → B.Pend (t + 1) y i) := by
  have hw := B.wait (t := t) (x := y) (v := B.b 0) (s := .settlerAt i) (s' := .idle)
    (B.skip_lt hi) h.1 (by
      rw [decide_eq, h.2.2]
      change bicWait _ (bicSkip (((B.run t).entry y).getD 0) i) _ _ = _
      rw [h.2.1]; rfl)
  exact ⟨fun ha => ⟨(hw.1 ha).1, (hw.1 ha).2.2.1, (hw.1 ha).2.2.2⟩,
    fun ha => ⟨(hw.2 ha).1, (hw.2 ha).2.1.trans h.2.1, (hw.2 ha).2.2⟩⟩

/-- The anchor stays unless it sees one other agent, a walker that has finished. -/
theorem Anch.stay {j : ℕ} (h : B.Anch t j)
    (hn : ¬ ((dmView w t (B.run t) B.A).here.card = 2 ∧
      ∃ x ∈ (dmView w t (B.run t) B.A).here, ∃ h, dec x.2 = .walkerAt j p h)) :
    B.Anch (t + 1) j := by
  have h1 := B.stay (t := t) (x := B.A) (s' := .anchorAt j) (by
    rw [decide_eq, h.2.2.1]; exact ite_eq_right hn)
  exact ⟨h1.1.trans h.1, h1.2.1.trans h.2.1, h1.2.2, hist_mono h.2.2.2⟩

theorem Anch.stay' {j : ℕ} (h : B.Anch t j)
    (hn : ∀ y, (B.run t).pos y = B.b j → ∀ h, B.st t y ≠ .walkerAt j p h) :
    B.Anch (t + 1) j := by
  refine h.stay ?_
  rintro ⟨-, x, hx, h', hx'⟩
  obtain ⟨y, hy, rfl⟩ := B.mem_here.mp hx
  exact hn y (hy.trans h.1) h' hx'

/-- With the settlers in place, only anchor and walker can be on `b j`. -/
theorem on_b {j : ℕ} (hj : j < p) (ho : B.Others t) (hs : B.Sett t) {y : Fin w.inst.team}
    (hy : (B.run t).pos y = B.b j) : y = B.A ∨ y = B.W := by
  rcases B.roles y with h | h | h | ⟨i, h1, h2⟩
  · exact absurd (congrArg B.side (hy.symm.trans (ho y h).1)) (B.side_b hj)
  · exact Or.inl h
  · exact Or.inr h
  · exact absurd ((congrArg B.side (hy.symm.trans (hs y i h1 h2).1)).trans (B.side_sn h2))
      (B.side_b hj)

/-- With the settlers in place, every node on the side of the home is guarded for ever. -/
theorem guarded (ho : B.Others t) (hs : B.Sett t) {v : Fin w.inst.n}
    (hv : B.side v = B.side B.home) : ∃ z, (B.run (t + 1)).pos z = v := by
  by_cases h : v = B.home
  · exact ⟨B.Z, ((ho.step B.Z (Or.inl B.rk_Z)).1).trans h.symm⟩
  · have h0 : 0 < p := B.pos
    have hadj : w.inst.H.Adj (B.b 0) v := (B.adj _ _).mpr (by rw [hv]; exact B.side_b h0)
    obtain ⟨r, hr, hrv⟩ := B.onto _ _ hadj
    have hre : r ≠ B.e 0 := by
      rintro rfl; exact h (hrv.symm.trans (B.b_back h0))
    obtain ⟨i, hi, hir⟩ : ∃ i, i + 1 < p ∧ bicSkip (B.e 0) i = r := by
      have he := B.e_lt h0
      by_cases h1 : r < B.e 0
      · exact ⟨r, by omega, by unfold bicSkip; exact ite_eq_left h1⟩
      · refine ⟨r - 1, by omega, ?_⟩
        unfold bicSkip; rw [ite_eq_right (by omega)]; omega
    obtain ⟨y, hy⟩ := B.settler i hi
    refine ⟨y, (hs.step y i hy hi).1.trans ?_⟩
    unfold sn; rw [hir, hrv]

/-- In every phase after the first node a step is careful as soon as `b j` is. -/
theorem care_of {j : ℕ} (ho : B.Others t) (hs : B.Sett t)
    (hA : (B.run t).pos B.A = B.b j ∨ B.side ((B.run t).pos B.A) = B.side B.home)
    (hW : (B.run t).pos B.W = B.b j ∨ B.side ((B.run t).pos B.W) = B.side B.home)
    (hb : (∃ z, (B.run (t + 1)).pos z = B.b j) ∨
      ∀ u, w.inst.H.Adj (B.b j) u → B.hist (t + 1) (B.b j) u) : B.Care t := by
  intro y
  have key : (B.run t).pos y = B.b j ∨ B.side ((B.run t).pos y) = B.side B.home := by
    rcases B.roles y with h | rfl | rfl | ⟨i, h1, h2⟩
    · exact Or.inr (congrArg B.side (ho y h).1)
    · exact hA
    · exact hW
    · exact Or.inr ((congrArg B.side (hs y i h1 h2).1).trans (B.side_sn h2))
  rcases key with h | h
  · rw [h]; exact hb
  · exact Or.inl (guarded ho hs h)

/-! ### The transitions -/

/-- Wait for an edge that comes back again and again. -/
theorem reach_wait {P Q : ℕ → Prop} {u v : Fin w.inst.n} (huv : w.inst.H.Adj u v)
    (h : ∀ t, P t → B.Care t ∧ ((w.round t).Adj u v → Q (t + 1)) ∧
      (¬ (w.round t).Adj u v → P (t + 1))) {s : ℕ} (hs : P s) :
    ∃ t ≥ s, Q t ∧ ∀ r, s ≤ r → r < t → B.Care r := by
  obtain ⟨t, ht, hadj⟩ := B.recur u v huv s
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le ht
  clear ht
  induction n generalizing s with
  | zero =>
    have := h s hs
    exact ⟨s + 1, by omega, this.2.1 hadj, fun r h1 h2 => by
      obtain rfl : r = s := by omega
      exact this.1⟩
  | succ n ih =>
    have h1 := h s hs
    by_cases ha : (w.round s).Adj u v
    · exact ⟨s + 1, by omega, h1.2.1 ha, fun r h2 h3 => by
        obtain rfl : r = s := by omega
        exact h1.1⟩
    · obtain ⟨t, ht, hq, hc⟩ := ih (h1.2.2 ha)
        (by rw [show s + 1 + n = s + (n + 1) by omega]; exact hadj)
      refine ⟨t, by omega, hq, fun r h2 h3 => ?_⟩
      rcases Nat.eq_or_lt_of_le h2 with rfl | h4
      · exact h1.1
      · exact hc r h4 h3

theorem home_step {j : ℕ} (hj : j < p) (h : B.PHome j t) : B.Care t ∧
    ((w.round t).Adj B.home (B.b j) → B.PNew j (t + 1)) ∧
    (¬ (w.round t).Adj B.home (B.b j) → B.PHome j (t + 1)) := by
  obtain ⟨ho, hs, hp, hA, hW⟩ := h
  have wA := B.wait (t := t) (x := B.A) (s := .anchorHome j) (s' := .anchorAt j) hj hA.1
    (by rw [decide_eq, hA.2]; rfl)
  have wW := B.wait (t := t) (x := B.W) (s := .walkerHome j) (s' := .walkerNew j) hj hW.1
    (by rw [decide_eq, hW.2]; rfl)
  refine ⟨?_, fun ha => ?_, fun ha => ?_⟩
  · intro y
    refine Or.inl (guarded ho hs ?_)
    rcases B.roles y with h | rfl | rfl | ⟨i, h1, h2⟩
    · exact congrArg B.side (ho y h).1
    · exact congrArg B.side hA.1
    · exact congrArg B.side hW.1
    · exact (congrArg B.side (hs y i h1 h2).1).trans (B.side_sn h2)
  · obtain ⟨a1, a2, a3, a4⟩ := wA.1 ha
    obtain ⟨b1, b2, b3, -⟩ := wW.1 ha
    refine ⟨ho.step, hs.step, hp.step, ⟨a1, a2, a3, ?_⟩, b1, b2, b3⟩
    change DMHist _ _ _ _
    rw [Sym2.eq_swap]; exact a4
  · obtain ⟨a1, -, a3⟩ := wA.2 ha
    obtain ⟨b1, -, b3⟩ := wW.2 ha
    exact ⟨ho.step, hs.step, hp.step, ⟨a1, a3⟩, b1, b3⟩

theorem new_step {j : ℕ} (h0 : j ≠ 0) (hj : j < p) (h : B.PNew j t) :
    B.Care t ∧ B.PAt j 0 (t + 1) := by
  obtain ⟨ho, hs, hp, hA, hW⟩ := h
  have hA' : B.Anch (t + 1) j := hA.stay' fun y hy h' he => by
    rcases on_b hj ho hs hy with rfl | rfl
    · rw [hA.2.2.1] at he; cases he
    · rw [hW.2.2] at he; cases he
  have hW' := B.stay (t := t) (x := B.W) (s' := .walkerAt j 0 (B.e j)) (by
    rw [decide_eq, hW.2.2]
    change ((BicState.walkerAt j (if j = 0 then p else 0) (((B.run t).entry B.W).getD 0)).enc,
      none) = _
    rw [hW.2.1, ite_eq_right h0]; rfl)
  exact ⟨care_of ho hs (Or.inl hA.1) (Or.inl hW.1) (Or.inl ⟨B.A, hA'.1⟩),
    ho.step, hs.step, hp.step, hA', ⟨hW'.1.trans hW.1, hW'.2.2⟩, fun r hr => absurd hr (by omega)⟩

theorem at_step {j q : ℕ} (hj : j < p) (hq : q < p) (h : B.PAt j q t) : B.Care t ∧
    ((w.round t).Adj (B.b j) (B.nb (B.b j) q) → B.POut j q (t + 1)) ∧
    (¬ (w.round t).Adj (B.b j) (B.nb (B.b j) q) → B.PAt j q (t + 1)) := by
  obtain ⟨ho, hs, hp, hA, hW, hr⟩ := h
  have hA' : B.Anch (t + 1) j := hA.stay' fun y hy h' he => by
    rcases on_b hj ho hs hy with rfl | rfl
    · rw [hA.2.2.1] at he; cases he
    · rw [hW.2] at he; cases he; omega
  have wW := B.wait (t := t) (x := B.W) (s := .walkerAt j q (B.e j))
    (s' := .walkerOut j q (B.e j)) hq hW.1 (by rw [decide_eq, hW.2]; exact ite_eq_left hq)
  refine ⟨care_of ho hs (Or.inl hA.1) (Or.inl hW.1) (Or.inl ⟨B.A, hA'.1⟩),
    fun ha => ?_, fun ha => ?_⟩
  · obtain ⟨b1, b2, b3, b4⟩ := wW.1 ha
    refine ⟨ho.step, hs.step, hp.step, hA', ⟨b1, b2, b3⟩, fun r h1 => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp h1 with h2 | rfl
    · exact hist_mono (hr r h2)
    · exact b4
  · obtain ⟨b1, -, b3⟩ := wW.2 ha
    exact ⟨ho.step, hs.step, hp.step, hA', ⟨b1, b3⟩, fun r h1 => hist_mono (hr r h1)⟩

theorem out_step {j q : ℕ} (hj : j < p) (hq : q < p) (h : B.POut j q t) : B.Care t ∧
    ((w.round t).Adj (B.nb (B.b j) q) (B.b j) → B.PAt j (q + 1) (t + 1)) ∧
    (¬ (w.round t).Adj (B.nb (B.b j) q) (B.b j) → B.POut j q (t + 1)) := by
  obtain ⟨ho, hs, hp, hA, hW, hr⟩ := h
  have hA' : B.Anch (t + 1) j := hA.stay' fun y hy h' he => by
    rcases on_b hj ho hs hy with rfl | rfl
    · rw [hA.2.2.1] at he; cases he
    · rw [hW.2.2] at he; cases he
  have wW := B.wait (t := t) (x := B.W) (s := .walkerOut j q (B.e j))
    (s' := .walkerAt j (q + 1) (B.e j)) (B.rv_lt (B.b j) q hq) hW.1 (by
      rw [decide_eq, hW.2.2]
      change bicWait _ (((B.run t).entry B.W).getD 0) _ _ = _
      rw [hW.2.1]; rfl)
  rw [B.back _ _ hq] at wW
  refine ⟨care_of ho hs (Or.inl hA.1) (Or.inr (by rw [hW.1]; exact B.side_nb hj hq))
    (Or.inl ⟨B.A, hA'.1⟩), fun ha => ?_, fun ha => ?_⟩
  · obtain ⟨b1, -, b3, -⟩ := wW.1 ha
    exact ⟨ho.step, hs.step, hp.step, hA', ⟨b1, b3⟩, fun r h1 => hist_mono (hr r h1)⟩
  · obtain ⟨b1, b2, b3⟩ := wW.2 ha
    exact ⟨ho.step, hs.step, hp.step, hA', ⟨b1, b2.trans hW.2.1, b3⟩,
      fun r h1 => hist_mono (hr r h1)⟩

/-- Anchor and walker, alone on a finished node, go home together. -/
theorem leave_step {j : ℕ} (hj : j < p) (ho : B.Others t) (hs : B.Sett t) (hA : B.Anch t j)
    (hW : (B.run t).pos B.W = B.b j ∧ B.st t B.W = .walkerAt j p (B.e j)) :
    ((w.round t).Adj (B.b j) B.home →
      ((B.run (t + 1)).pos B.A = B.home ∧ B.st (t + 1) B.A = .anchorHome (j + 1)) ∧
      (B.run (t + 1)).pos B.W = B.home ∧ B.st (t + 1) B.W = .walkerHome (j + 1)) ∧
    (¬ (w.round t).Adj (B.b j) B.home → B.Anch (t + 1) j ∧
      (B.run (t + 1)).pos B.W = B.b j ∧ B.st (t + 1) B.W = .walkerAt j p (B.e j)) := by
  classical
  have hcard : ∀ x, (B.run t).pos x = B.b j → (dmView w t (B.run t) x).here.card = 2 := by
    intro x hx
    rw [B.here_card, hx]
    have : (Finset.univ.filter fun y => (B.run t).pos y = B.b j) = {B.A, B.W} := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      exact ⟨on_b hj ho hs, by rintro (rfl | rfl); exacts [hA.1, hW.1]⟩
    rw [this, Finset.card_pair B.A_ne_W]
  have wA := B.wait (t := t) (x := B.A) (s := .anchorAt j) (s' := .anchorHome (j + 1))
    (B.e_lt hj) hA.1 (by
      rw [decide_eq, hA.2.2.1]
      refine (ite_eq_left ⟨hcard _ hA.1, _,
        B.mem_here.mpr ⟨B.W, hW.1.trans hA.1.symm, rfl⟩, B.e j, hW.2⟩).trans ?_
      change bicWait _ (((B.run t).entry B.A).getD 0) _ _ = _
      rw [hA.2.1]; rfl)
  have wW := B.wait (t := t) (x := B.W) (s := .walkerAt j p (B.e j))
    (s' := .walkerHome (j + 1)) (B.e_lt hj) hW.1 (by
      rw [decide_eq, hW.2]
      exact (ite_eq_right (lt_irrefl p)).trans (ite_eq_left (hcard _ hW.1)))
  rw [B.b_back hj] at wA wW
  refine ⟨fun ha => ?_, fun ha => ?_⟩
  · exact ⟨⟨(wA.1 ha).1, (wA.1 ha).2.2.1⟩, (wW.1 ha).1, (wW.1 ha).2.2.1⟩
  · exact ⟨⟨(wA.2 ha).1, (wA.2 ha).2.1.trans hA.2.1, (wA.2 ha).2.2, hist_mono hA.2.2.2⟩,
      (wW.2 ha).1, (wW.2 ha).2.2⟩

theorem past_succ {j : ℕ} (hp : B.Past t j)
    (h : ∀ u, w.inst.H.Adj (B.b j) u → B.hist t (B.b j) u) : B.Past t (j + 1) := by
  intro j' hj' u hu
  rcases Nat.lt_succ_iff_lt_or_eq.mp hj' with h1 | rfl
  · exact hp j' h1 u hu
  · exact h u hu

theorem done_step {j : ℕ} (hj : j < p) (h : B.PAt j p t) : B.Care t ∧
    ((w.round t).Adj (B.b j) B.home → B.PHome (j + 1) (t + 1)) ∧
    (¬ (w.round t).Adj (B.b j) B.home → B.PAt j p (t + 1)) := by
  obtain ⟨ho, hs, hp, hA, hW, hr⟩ := h
  have hall : ∀ u, w.inst.H.Adj (B.b j) u → B.hist t (B.b j) u := by
    intro u hu
    obtain ⟨r, hr', rfl⟩ := B.onto _ _ hu
    exact hr r hr'
  have hl := leave_step hj ho hs hA hW
  refine ⟨care_of ho hs (Or.inl hA.1) (Or.inl hW.1)
    (Or.inr fun u hu => hist_mono (hall u hu)), fun ha => ?_, fun ha => ?_⟩
  · exact ⟨ho.step, hs.step, (past_succ hp hall).step, hl.1 ha⟩
  · exact ⟨ho.step, hs.step, hp.step, (hl.2 ha).1, (hl.2 ha).2, fun r h1 => hist_mono (hr r h1)⟩

/-! ### The first node -/

theorem start_step : B.Care 0 ∧ B.ZHome 1 := by
  classical
  have h0 : ∀ x, (B.run 0).pos x = B.home := B.start
  have hd : ∀ x, dmDecide (bicAlgo p) w 0 (B.run 0) x = ((bicRole p (B.rk x)).enc, none) := by
    intro x
    have hst : B.st 0 x = .init := BicState.dec_enc _
    rw [decide_eq, hst]
    change ((bicRole p ((dmView w 0 (B.run 0) x).here.filter
      fun q => q.1 < w.inst.labels x).card).enc, none) = _
    rw [B.rk_def]
    congr 3
    refine (Finset.card_bij (fun y _ => (w.inst.labels y, (B.run 0).mem y)) ?_ ?_ ?_).symm
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
      exact Finset.mem_filter.mpr ⟨B.mem_here.mpr ⟨y, (h0 y).trans (h0 x).symm, rfl⟩, hy⟩
    · intro y _ z _ h; exact w.labels_inj (congrArg Prod.fst h)
    · intro q hq
      obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hq
      obtain ⟨y, -, rfl⟩ := B.mem_here.mp h1
      exact ⟨y, by simpa using h2, rfl⟩
  have hs : ∀ x, (B.run 1).pos x = B.home ∧ B.st 1 x = bicRole p (B.rk x) := fun x =>
    ⟨(B.stay (hd x)).1.trans (h0 x), (B.stay (hd x)).2.2⟩
  refine ⟨fun y => Or.inl ⟨y, (hs y).1.trans (h0 y).symm⟩, fun y hy => ⟨(hs y).1, ?_⟩,
    fun y i h1 h2 => ⟨(hs y).1, ?_⟩, ⟨(hs _).1, ?_⟩, (hs _).1, ?_⟩
  · have h0 := B.pos
    have h1 : B.rk y ≠ 1 := by omega
    have h2 : B.rk y ≠ 2 := by omega
    have h3 : ¬ (3 ≤ B.rk y ∧ B.rk y < p + 2) := by omega
    rw [(hs y).2]; simp only [bicRole, h1, h2, h3, ite_false]
  · rw [(hs y).2, h1]; simp [bicRole, show i + 3 < p + 2 by omega]
  · rw [(hs _).2, B.rk_A]; rfl
  · rw [(hs _).2, B.rk_W]; rfl

theorem zhome_step (h : B.ZHome t) : B.Care t ∧
    ((w.round t).Adj B.home (B.b 0) → B.ZNew (t + 1)) ∧
    (¬ (w.round t).Adj B.home (B.b 0) → B.ZHome (t + 1)) := by
  obtain ⟨ho, hs, hA, hW⟩ := h
  have h0 : 0 < p := B.pos
  have wA := B.wait (t := t) (x := B.A) (s := .anchorHome 0) (s' := .anchorAt 0) h0 hA.1
    (by rw [decide_eq, hA.2]; rfl)
  have wW := B.wait (t := t) (x := B.W) (s := .walkerHome 0) (s' := .walkerNew 0) h0 hW.1
    (by rw [decide_eq, hW.2]; rfl)
  have wS := fun y i h1 h2 => B.wait (t := t) (x := y) (s := .settlerHome i)
    (s' := .settlerAt i) h0 (hs y i h1 h2).1 (by rw [decide_eq, (hs y i h1 h2).2]; rfl)
  refine ⟨?_, fun ha => ?_, fun ha => ?_⟩
  · intro y
    refine Or.inl ⟨B.Z, (ho.step B.Z (Or.inl B.rk_Z)).1.trans ?_⟩
    rcases B.roles y with h | rfl | rfl | ⟨i, h1, h2⟩
    · exact (ho y h).1.symm
    · exact hA.1.symm
    · exact hW.1.symm
    · exact (hs y i h1 h2).1.symm
  · obtain ⟨a1, a2, a3, a4⟩ := wA.1 ha
    obtain ⟨b1, b2, b3, -⟩ := wW.1 ha
    refine ⟨ho.step, ⟨a1, a2, a3, ?_⟩, fun y i h1 h2 => ?_, b1, b2, b3⟩
    · change DMHist _ _ _ _
      rw [Sym2.eq_swap]; exact a4
    · obtain ⟨c1, c2, c3, -⟩ := (wS y i h1 h2).1 ha
      exact ⟨c1, c2, c3⟩
  · exact ⟨ho.step, fun y i h1 h2 => ⟨((wS y i h1 h2).2 ha).1, ((wS y i h1 h2).2 ha).2.2⟩,
      ⟨(wA.2 ha).1, (wA.2 ha).2.2⟩, (wW.2 ha).1, (wW.2 ha).2.2⟩

theorem pend_step {n i : ℕ} {y : Fin w.inst.team} (hi : i + 1 < p) (hn : n ≤ i)
    (h : B.Pend t y i) : B.Settled (t + 1) y i ∨ (n ≤ i ∧ B.Pend (t + 1) y i) := by
  by_cases ha : (w.round t).Adj (B.b 0) (B.sn i)
  · exact Or.inl ((h.step hi).1 ha)
  · exact Or.inr ⟨hn, (h.step hi).2 ha⟩

/-- While the anchor holds `b 0`, nothing else is left unguarded. -/
theorem care_zero (ho : B.Others t) (hA : (B.run (t + 1)).pos B.A = B.b 0)
    (hA0 : (B.run t).pos B.A = B.b 0) (hW : (B.run t).pos B.W = B.b 0)
    (hs : ∀ y i, B.rk y = i + 3 → i + 1 < p → B.Settled t y i ∨ B.Pend t y i) : B.Care t := by
  intro y
  left
  rcases B.roles y with h | rfl | rfl | ⟨i, h1, h2⟩
  · exact ⟨y, (idle_step (ho y h).2).1⟩
  · exact ⟨B.A, hA.trans hA0.symm⟩
  · exact ⟨B.A, hA.trans hW.symm⟩
  · rcases hs y i h1 h2 with h | h
    · exact ⟨y, (idle_step h.2.1).1⟩
    · exact ⟨B.A, hA.trans h.1.symm⟩

theorem znew_step (h : B.ZNew t) : B.Care t ∧ B.ZAt 0 (t + 1) := by
  obtain ⟨ho, hA, hs, hW⟩ := h
  have hA' : B.Anch (t + 1) 0 := hA.stay' fun y hy h' he => by
    rcases B.roles y with h | rfl | rfl | ⟨i, h1, h2⟩
    · rw [(ho y h).2] at he; cases he
    · rw [hA.2.2.1] at he; cases he
    · rw [hW.2.2] at he; cases he
    · rw [(hs y i h1 h2).2.2] at he; cases he
  have hW' := B.stay (t := t) (x := B.W) (s' := .walkerAt 0 p (B.e 0)) (by
    rw [decide_eq, hW.2.2]
    change ((BicState.walkerAt 0 (if 0 = 0 then p else 0) (((B.run t).entry B.W).getD 0)).enc,
      none) = _
    rw [hW.2.1]; rfl)
  exact ⟨care_zero ho hA'.1 hA.1 hW.1 fun y i h1 h2 => Or.inr (hs y i h1 h2),
    ho.step, hA', fun y i h1 h2 => pend_step h2 (Nat.zero_le i) (hs y i h1 h2),
    hW'.1.trans hW.1, hW'.2.2⟩

/-- As long as a settler waits on `b 0`, anchor and walker stay. -/
theorem zat_step {n : ℕ} {y0 : Fin w.inst.team} (hn : n + 1 < p) (hy0 : B.rk y0 = n + 3)
    (h : B.ZAt n t ∧ B.Pend t y0 n) : B.Care t ∧
    ((w.round t).Adj (B.b 0) (B.sn n) → B.ZAt (n + 1) (t + 1)) ∧
    (¬ (w.round t).Adj (B.b 0) (B.sn n) → B.ZAt n (t + 1) ∧ B.Pend (t + 1) y0 n) := by
  classical
  obtain ⟨⟨ho, hA, hs, hW⟩, hP⟩ := h
  have hcard : ∀ x, (B.run t).pos x = B.b 0 → (dmView w t (B.run t) x).here.card ≠ 2 := by
    intro x hx
    rw [B.here_card, hx]
    have hsub : ({B.A, B.W, y0} : Finset (Fin w.inst.team)) ⊆
        Finset.univ.filter fun y => (B.run t).pos y = B.b 0 := by
      intro y hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rw [Finset.mem_filter]
      rcases hy with rfl | rfl | rfl
      · exact ⟨Finset.mem_univ _, hA.1⟩
      · exact ⟨Finset.mem_univ _, hW.1⟩
      · exact ⟨Finset.mem_univ _, hP.1⟩
    have h3 : ({B.A, B.W, y0} : Finset (Fin w.inst.team)).card = 3 := by
      refine Finset.card_eq_three.mpr ⟨_, _, _, B.A_ne_W, ?_, ?_, rfl⟩
      · intro h; rw [← h, B.rk_A] at hy0; omega
      · intro h; rw [← h, B.rk_W] at hy0; omega
    have := Finset.card_le_card hsub
    omega
  have hA' : B.Anch (t + 1) 0 := hA.stay fun h => hcard _ hA.1 h.1
  have hW' := B.stay (t := t) (x := B.W) (s' := .walkerAt 0 p (B.e 0)) (by
    rw [decide_eq, hW.2]
    exact (ite_eq_right (lt_irrefl p)).trans (ite_eq_right (hcard _ hW.1)))
  have hs' : ∀ y i, B.rk y = i + 3 → i + 1 < p →
      B.Settled (t + 1) y i ∨ (n ≤ i ∧ B.Pend (t + 1) y i) := by
    intro y i h1 h2
    rcases hs y i h1 h2 with h | ⟨h3, h4⟩
    · exact Or.inl h.step
    · exact pend_step h2 h3 h4
  refine ⟨care_zero ho hA'.1 hA.1 hW.1 fun y i h1 h2 => (hs y i h1 h2).imp_right And.right,
    fun ha => ?_, fun ha => ?_⟩
  · refine ⟨ho.step, hA', fun y i h1 h2 => ?_, hW'.1.trans hW.1, hW'.2.2⟩
    rcases hs' y i h1 h2 with h | ⟨h3, h4⟩
    · exact Or.inl h
    · rcases Nat.eq_or_lt_of_le h3 with rfl | h5
      · obtain rfl : y = y0 := B.rk_inj (h1.trans hy0.symm)
        exact Or.inl ((hP.step hn).1 ha)
      · exact Or.inr ⟨h5, h4⟩
  · exact ⟨⟨ho.step, hA', hs', hW'.1.trans hW.1, hW'.2.2⟩, (hP.step hn).2 ha⟩

theorem zlast_step (h : B.ZAt (p - 1) t) : B.Care t ∧
    ((w.round t).Adj (B.b 0) B.home → B.PHome 1 (t + 1)) ∧
    (¬ (w.round t).Adj (B.b 0) B.home → B.ZAt (p - 1) (t + 1)) := by
  obtain ⟨ho, hA, hs, hW⟩ := h
  have h0 : 0 < p := B.pos
  have hs' : B.Sett t := fun y i h1 h2 => (hs y i h1 h2).resolve_right fun h => by omega
  have hall : ∀ u, w.inst.H.Adj (B.b 0) u → B.hist t (B.b 0) u := by
    intro u hu
    obtain ⟨r, hr, rfl⟩ := B.onto _ _ hu
    by_cases hre : r = B.e 0
    · rw [hre, B.b_back h0]; exact hA.2.2.2
    · have he := B.e_lt h0
      obtain ⟨i, hi, hir⟩ : ∃ i, i + 1 < p ∧ bicSkip (B.e 0) i = r := by
        by_cases h1 : r < B.e 0
        · exact ⟨r, by omega, by unfold bicSkip; exact ite_eq_left h1⟩
        · refine ⟨r - 1, by omega, ?_⟩
          unfold bicSkip; rw [ite_eq_right (by omega)]; omega
      obtain ⟨y, hy⟩ := B.settler i hi
      have := (hs' y i hy hi).2.2
      unfold sn at this
      rwa [hir] at this
  have hl := leave_step h0 ho hs' hA hW
  refine ⟨care_of ho hs' (Or.inl hA.1) (Or.inl hW.1)
    (Or.inr fun u hu => hist_mono (hall u hu)), fun ha => ?_, fun ha => ?_⟩
  · exact ⟨ho.step, hs'.step, (past_succ (fun _ h => absurd h (by omega)) hall).step, hl.1 ha⟩
  · exact ⟨ho.step, (hl.2 ha).1, fun y i h1 h2 => Or.inl (hs' y i h1 h2).step, (hl.2 ha).2⟩

/-! ### The whole run -/

variable (B) in
/-- Round `t` is reached in the phase `P`, and every step so far was careful. -/
def Reach (P : ℕ → Prop) : Prop := ∃ t, P t ∧ ∀ r < t, B.Care r

theorem Reach.step {P Q : ℕ → Prop} (h : B.Reach P) (hs : ∀ t, P t → B.Care t ∧ Q (t + 1)) :
    B.Reach Q := by
  obtain ⟨t, ht, hc⟩ := h
  refine ⟨t + 1, (hs t ht).2, fun r hr => ?_⟩
  rcases Nat.lt_succ_iff_lt_or_eq.mp hr with h | rfl
  · exact hc r h
  · exact (hs r ht).1

theorem Reach.wait {P Q : ℕ → Prop} {u v : Fin w.inst.n} (h : B.Reach P)
    (huv : w.inst.H.Adj u v) (hs : ∀ t, P t → B.Care t ∧ ((w.round t).Adj u v → Q (t + 1)) ∧
      (¬ (w.round t).Adj u v → P (t + 1))) : B.Reach Q := by
  obtain ⟨t, ht, hc⟩ := h
  obtain ⟨t', _, hq, hc'⟩ := reach_wait huv hs ht
  exact ⟨t', hq, fun r hr => (Nat.lt_or_ge r t).elim (hc r) fun h => hc' r h hr⟩

theorem reach_zat {n : ℕ} (hn : n + 1 ≤ p) : B.Reach (B.ZAt n) := by
  have h0 : 0 < p := B.pos
  induction n with
  | zero =>
    have h1 : B.Reach B.ZHome := ⟨1, start_step.2, fun r hr => by
      obtain rfl : r = 0 := by omega
      exact start_step.1⟩
    exact (h1.wait (B.nb_adj B.home 0 h0) fun t => zhome_step).step fun t => znew_step
  | succ n ih =>
    obtain ⟨t, ht, hc⟩ := ih (by omega)
    obtain ⟨y0, hy0⟩ := B.settler n (by omega)
    rcases ht.2.2.1 y0 n hy0 (by omega) with h | ⟨-, h⟩
    · refine ⟨t, ⟨ht.1, ht.2.1, fun y i h1 h2 => ?_, ht.2.2.2⟩, hc⟩
      rcases ht.2.2.1 y i h1 h2 with h3 | ⟨h3, h4⟩
      · exact Or.inl h3
      · rcases Nat.eq_or_lt_of_le h3 with rfl | h5
        · obtain rfl : y = y0 := B.rk_inj (h1.trans hy0.symm)
          exact Or.inl h
        · exact Or.inr ⟨h5, h4⟩
    · have h1 : B.Reach fun t => B.ZAt n t ∧ B.Pend t y0 n := ⟨t, ⟨ht, h⟩, hc⟩
      exact h1.wait (B.nb_adj (B.b 0) _ (B.skip_lt (by omega)))
        fun t => zat_step (by omega) hy0

theorem reach_home {j : ℕ} (hj : j + 1 ≤ p) : B.Reach (B.PHome (j + 1)) := by
  have hb : ∀ {j}, j < p → w.inst.H.Adj (B.b j) B.home := fun h => (B.nb_adj B.home _ h).symm
  induction j with
  | zero => exact (reach_zat (n := p - 1) (by omega)).wait (hb B.pos) fun t => zlast_step
  | succ j ih =>
    have hj' : j + 1 < p := by omega
    have h1 := ((ih (by omega)).wait (B.nb_adj B.home _ hj') fun t => home_step hj').step
      fun t => new_step (Nat.succ_ne_zero j) hj'
    have h2 : ∀ q, q ≤ p → B.Reach (B.PAt (j + 1) q) := by
      intro q
      induction q with
      | zero => exact fun _ => h1
      | succ q ihq =>
        intro hq
        have hq' : q < p := by omega
        exact ((ihq (by omega)).wait (B.nb_adj (B.b (j + 1)) q hq') fun t => at_step hj' hq').wait
          (B.nb_adj (B.b (j + 1)) q hq').symm fun t => out_step hj' hq'
    exact (h2 p le_rfl).wait (hb hj') fun t => done_step hj'

/-- After the last node nobody moves. -/
theorem final_step (h : B.PHome p t) : B.Care t ∧ B.PHome p (t + 1) := by
  obtain ⟨ho, hs, hp, hA, hW⟩ := h
  have hno : ∀ (x : Fin w.inst.team) s' s,
      bicWait (dmView w t (B.run t) x) p s' s = (s.enc, none) := by
    intro x s' s
    classical
    refine ite_eq_right ?_
    change ¬ decide _ = true
    rw [decide_eq_true_iff, B.noport _ _ le_rfl]
    rintro ⟨u, q, h, -⟩; cases h
  have sA := B.stay (t := t) (x := B.A) (s' := .anchorHome p)
    (by rw [decide_eq, hA.2]; exact hno _ _ _)
  have sW := B.stay (t := t) (x := B.W) (s' := .walkerHome p)
    (by rw [decide_eq, hW.2]; exact hno _ _ _)
  refine ⟨fun y => Or.inl ⟨y, ?_⟩, ho.step, hs.step, hp.step, ⟨sA.1.trans hA.1, sA.2.2⟩,
    sW.1.trans hW.1, sW.2.2⟩
  rcases B.roles y with h | rfl | rfl | ⟨i, h1, h2⟩
  · exact (idle_step (ho y h).2).1
  · exact sA.1
  · exact sW.1
  · exact (idle_step (hs y i h1 h2).2.1).1

theorem solves (B : Bic p w) : DMSolves (bicAlgo p) w := by
  have h0 := B.pos
  obtain ⟨T, hT, hc⟩ := reach_home (B := B) (j := p - 1) (by omega)
  rw [show p - 1 + 1 = p by omega] at hT
  have hlate : ∀ n, B.PHome p (T + n) := by
    intro n
    induction n with
    | zero => exact hT
    | succ n ih => exact (final_step ih).2
  have hcare : ∀ t, B.Care t := by
    intro t
    rcases Nat.lt_or_ge t T with h | h
    · exact hc t h
    · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le h
      exact (final_step (hlate n)).1
  have hb : ∀ v, B.side v ≠ B.side B.home → ∃ j < p, B.b j = v := fun v hv =>
    B.onto _ _ ((B.adj _ _).mpr hv.symm)
  have hedge : ∀ u v, w.inst.H.Adj u v → DMHist (bicAlgo p) w T s(u, v) := by
    intro u v huv
    by_cases hu : B.side u = B.side B.home
    · obtain ⟨j, hj, rfl⟩ := hb v (fun h => (B.adj _ _).mp huv (hu.trans h.symm))
      rw [Sym2.eq_swap]; exact hT.2.2.1 j hj u huv.symm
    · obtain ⟨j, hj, rfl⟩ := hb u hu
      exact hT.2.2.1 j hj v huv
  refine dmSolves_of_careful (T := T) ?_ (fun v => ?_) hedge
  · rintro t v ⟨y, rfl⟩ hv u hu
    rcases hcare t y with ⟨z, hz⟩ | h
    · exact absurd hz (hv z)
    · exact h u hu
  · exact (hedge _ _ (B.nb_adj v 0 h0)).visited

end Bic

/-! ### The biclique does not witness Theorem 1 -/

theorem fTEA_recur {w : DMWorld} (h : FTEA w) (u v : Fin w.inst.n) (huv : w.inst.H.Adj u v)
    (N : ℕ) : ∃ t ≥ N, (w.round t).Adj u v := by
  obtain ⟨T, hT⟩ := h
  obtain ⟨s, h1, -, h2⟩ := hT s(u, v) huv N
  exact ⟨s, h1, h2⟩

/-- **`p + 2` agents clean `K_{p,p}`** monotonically, nodes and edges, for every choice of the
port numbers, the identifiers and the home, whenever every missing edge comes back within a
bounded time.  One algorithm serves every team of at least `p + 2` agents. -/
theorem bicliqueUpper (p : ℕ) (hp : 1 ≤ p) (w : DMWorld) (hb : IsBiclique p w) (hf : FTEA w)
    (hk : p + 2 ≤ w.inst.team) : DMSolves (bicAlgo p) w := by
  obtain ⟨B⟩ := exists_bic hp hb hk (fTEA_recur hf)
  exact B.solves

/-- What the source's proof of Theorem 1 claims of its graph `K_{n/2,n/2}`, `n = 2p`: every
algorithm fails there with `n - 2` agents, although missing edges come back. -/
def bicliqueLower (p : ℕ) : Prop :=
  ∀ a : DMAlgo, ∃ w : DMWorld, IsBiclique p w ∧ FTEA w ∧ w.inst.team = 2 * p - 2 ∧ ¬ DMSource a w

/-- **The witness graph of the proof of Theorem 1 fails for every even `n ≥ 8`.**  This does not
refute the printed theorem, which only asks for some graph; see
`DynamicMonotoneMany.lean` for that statement. -/
theorem not_bicliqueLower {p : ℕ} (hp : 4 ≤ p) : ¬ bicliqueLower p := by
  intro h
  obtain ⟨w, hb, hf, hk, hn⟩ := h (bicAlgo p)
  exact hn (dmSolves_source (bicliqueUpper p (by omega) w hb hf (by omega)))

/-! ### Such worlds exist, and the classes of the generated rows contain solved instances -/

/-- The static `K_{p,p}` with `k` agents on one node; the footprint is always present. -/
noncomputable abbrev bicliqueWorld (p k : ℕ) (hp : 1 ≤ p) (hk : 1 ≤ k) : DMWorld where
  inst :=
    { n := p + p, D := p
      G :=
        { degree := fun _ => p
          degree_le := fun _ => le_rfl
          nbr := fun v r => finSumFinEquiv
            ((finSumFinEquiv.symm v).elim (fun _ => Sum.inr r) fun _ => Sum.inl r)
          nbr_inj := by
            intro v r r' _ _ hne h
            have h := finSumFinEquiv.injective h
            rcases hv : (finSumFinEquiv.symm v : Fin p ⊕ Fin p) with i | i <;>
              simp only [hv, Sum.elim_inl, Sum.elim_inr] at h
            · exact hne (Sum.inr_injective h)
            · exact hne (Sum.inl_injective h)
          rev := fun v _ => (finSumFinEquiv.symm v).elim id id
          rev_valid := fun v r _ => Fin.isLt _
          rev_spec := by
            intro v r _
            obtain ⟨v, rfl⟩ := finSumFinEquiv.surjective v
            rcases v with i | i <;>
              simp only [Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr, id] }
      H := (completeBipartiteGraph (Fin p) (Fin p)).comap finSumFinEquiv.symm
      hAdj := Classical.decRel _
      compat := by
        intro v u
        obtain ⟨v, rfl⟩ := finSumFinEquiv.surjective v
        obtain ⟨u, rfl⟩ := finSumFinEquiv.surjective u
        rcases v with i | i <;> rcases u with j | j <;>
          simp only [SimpleGraph.comap_adj, Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr,
            completeBipartiteGraph_adj, Sum.isLeft_inl, Sum.isLeft_inr, Sum.isRight_inl,
            Sum.isRight_inr, EmbeddingLike.apply_eq_iff_eq, Sum.inr.injEq, Sum.inl.injEq,
            reduceCtorEq, and_false, false_and, exists_false, Bool.false_eq_true, and_self, or_self, true_or,
            or_true, true_iff]
        · exact ⟨j, j.isLt, rfl⟩
        · exact ⟨j, j.isLt, rfl⟩
      team := k, hteam := hk
      start := fun _ => ⟨0, by omega⟩
      labels := Fin.val
      blackHole := ⟨0, by omega⟩
      goodCount := k
      hgoodCount := le_rfl
      weights := fun _ => 1
      treasure := ⟨0, by omega⟩ }
  labels_inj := Fin.val_injective
  rooted _ _ := rfl
  round _ := (completeBipartiteGraph (Fin p) (Fin p)).comap finSumFinEquiv.symm
  round_le _ := le_rfl
  connected _ := by
    let K := completeBipartiteGraph (Fin p) (Fin p)
    let i0 : Fin p := ⟨0, by omega⟩
    have h1 : ∀ i, K.Reachable (Sum.inl i0) (Sum.inr i) := fun i =>
      SimpleGraph.Adj.reachable (by simp [K])
    have h2 : ∀ v, K.Reachable (Sum.inl i0) v := by
      rintro (i | i)
      · exact (h1 i0).trans (SimpleGraph.Adj.reachable (by simp [K]))
      · exact h1 i
    have hK : K.Connected :=
      { preconnected := fun u v => (h2 u).symm.trans (h2 v), nonempty := ⟨Sum.inl i0⟩ }
    exact (SimpleGraph.Iso.comap finSumFinEquiv.symm K).connected_iff.mpr hK

theorem bicliqueWorld_ok (p k : ℕ) (hp : 1 ≤ p) (hk : 1 ≤ k) :
    IsBiclique p (bicliqueWorld p k hp hk) ∧ FTEA (bicliqueWorld p k hp hk) :=
  ⟨⟨SimpleGraph.Iso.comap finSumFinEquiv.symm _⟩, 0, fun _ he t => ⟨t, le_rfl, le_rfl, he⟩⟩

/-- On `K_{p,p}` with `n = 2p ≥ 8` nodes, `n - 2` agents do solve an admitted instance. -/
theorem biclique_solved {p : ℕ} (hp : 4 ≤ p) : ∃ (a : DMAlgo) (w : DMWorld), IsBiclique p w ∧
    FTEA w ∧ w.inst.n = 2 * p ∧ w.inst.team = 2 * p - 2 ∧ DMSolves a w := by
  have h := bicliqueWorld_ok p (2 * p - 2) (by omega) (by omega)
  exact ⟨bicAlgo p, bicliqueWorld p (2 * p - 2) (by omega) (by omega), h.1, h.2,
    (two_mul p).symm, rfl, bicliqueUpper p (by omega) _ h.1 h.2
      (show p + 2 ≤ 2 * p - 2 by omega)⟩

/-- The class of the uniform form of row 0, replaced on 27 Dec 2026 (teams of at most `n - 2`) contains a solved instance, so the
row speaks about the uniform solver only. -/
theorem lb_row0_met : QuestionOnT.Met model_dynamic_monotone (fun _ => True)
    (Bound.atMost fun w => (model_dynamic_monotone.size w - 1) - 1) := by
  obtain ⟨a, w, -, -, hn, hk, hs⟩ := biclique_solved (p := 4) le_rfl
  refine ⟨a, 0, w, ⟨trivial, ?_⟩, trivial, hs⟩
  change w.inst.team ≤ (w.inst.n - 1) - 1
  omega

end MobilityMatters.Survey.Decontamination.DynamicMonotoneModel

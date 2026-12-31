module

public import MobilityMatters.Papers.GatheringModel

@[expose] public section

/-!
# Gathering despite mischief (Dieudonné, Pelc and Peleg, 2014)

Yoann Dieudonné, Andrzej Pelc and David Peleg, *Gathering despite mischief*, ACM
Transactions on Algorithms 11(1), Article 1, 2014.  The PDF is
`MobilityMatters/papers/Dieudonne2014Mischief.pdf`.

**Rewritten on 22 Oct 2026 on the faithful model `GatheringModel.lean`.**  The earlier version
used the unfaithful model of `GatheringSupport` (agents seeing global identities, a free
`stopped` parameter, no wake-up, no exchange, no Byzantine bound) and its theorem statements
were mis-stated (audit, `verify/papers-audit.md`).  Those statements are removed (NOT STATED
below), and Theorem 4.7 is now proved in the faithful model.

## The model (§1.2), in `GatheringModel`

* a connected network with a local port numbering, anonymous nodes (`Connected`, `PortGraph`);
* agents start at different nodes (`StartsDistinct`), each with a different positive integer
  label (`LabelsDistinct`) that it knows (`Algo.init` reads it); they do not know the labels of
  the others nor the size of the team;
* synchronous rounds; an agent entering a node learns its degree and the port of entry;
  co-located agents see the labels shown by the others and exchange all their information;
  crossing on an edge goes unnoticed; unlimited memory (any memory type);
* the adversary wakes some agents; a dormant agent is woken by the first visitor;
* up to `f` agents are Byzantine (`ByzBound`); a strongly Byzantine agent takes arbitrary
  ports, says anything and shows any label; a weakly Byzantine one cannot change its label
  (`WeaklyByzantine`);
* `f`-Byzantine gathering with termination: all good agents in one node in one round, all
  declaring termination (entering a halting state of the program) in that round
  (`GathersWithTermination`); `Admits f k` collects the constraints for teams of `k` good
  agents.

## Correspondence

| paper statement (number, page) | Lean name | status |
|---|---|---|
| §1.2, p. 1:3-1:4: the model | `GatheringModel.Algo`, `Instance`, `run`, `Admits` | DEFINED (faithful; see `GatheringModel`) |
| §1.2, p. 1:4: weakly / strongly Byzantine agents | `GatheringModel.WeaklyByzantine` (strong: no constraint) | DEFINED |
| §1.2, p. 1:4: `f`-Byzantine gathering with termination | `GatheringModel.GathersWithTermination` | DEFINED (termination is a halting state of the program; non-vacuity: `GatheringModel.haltAtOnce_gathers`) |
| §1.2, p. 1:4: the time of a gathering algorithm | — | NOT FORMALISED |
| §3, p. 1:17: the speed of an agent (distance at most `t` after `t` rounds) | `GatheringModel.walk_length_le` | PROVED (the walk after `t` rounds has at most `t` ports) |
| §3, p. 1:13, **Theorem 3.6** (size known, weakly Byzantine: any number of good agents) | — | NOT STATED (algorithm *Weak-Byz-Known-Size* not formalised) |
| §3, p. 1:15, **Theorem 3.10** (size unknown, weakly Byzantine: `f + 2` good agents) | — | NOT STATED |
| §3, p. 1:16-1:17, **Theorem 3.11** (size unknown: `f + 1` good agents are not enough, networks `G_{k,m}`) | — | NOT STATED (the cluster networks and the indistinguishability over `t` rounds are not formalised) |
| §4, **Theorems 4.4, 4.5, 4.6** (algorithms for `2f + 1` and `4f + 2` good agents) | — | NOT STATED |
| §4.3, p. 1:26: the oriented ring of `2f` nodes and its half-turn | `ring`, `ring_connected`, `rotation` | DEFINED / PROVED (`ring_connected`) |
| §4.3, p. 1:26: "the agents `k` and `k̂` … remain at diametrically opposing nodes throughout the execution" | `ref_opposite` (via `GatheringModel.homologs_same`) | PROVED |
| §4.3, p. 1:26: `EX₁` (the faulty `k̂` act as good agents with label `k`) and `EX₂` (agents `0` and `0̂` swapped) reproduce the same run | `mimic`, `mimic_run` (via `GatheringModel.simulate`), `ex1`, `ex2`, `ex1_admits`, `ex2_admits` | PROVED |
| §4.3, p. 1:25, **Theorem 4.7**: with strongly Byzantine agents, no deterministic algorithm gathers `f` good agents, even with the size known | `not_both`, `ring_counterexample`, `theorem4_7`, `theorem4_7_atLeast` | PROVED for `f ≥ 2` (see the note below) |
| Table I, p. 1:4 | — | the strongly Byzantine known-size lower bound `f + 1` is `theorem4_7` (for `f ≥ 2`); the other entries are NOT STATED |

## Notes

* **`f ≥ 2`.**  The paper's proof uses a ring of `2f` nodes and, in `EX₂`, a good agent other
  than `0`; both need `f ≥ 2` (a simple ring needs at least 3 nodes).  For `f = 1` and a team of
  exactly one good agent the task is solvable (the agent declares termination as soon as it is
  woken: `GatheringModel.haltAtOnce_gathers`), so the statement read with "exactly `f` good
  agents" does not hold for `f = 1`; read with "at least `f` good agents" the case `f = 1` is
  not covered by the paper's proof.  The Lean theorems are stated for `f ≥ 2`
  (`theorem4_7`, exactly `f` good agents; `theorem4_7_atLeast`, at least `k` good agents for
  any `2 ≤ k ≤ f`).  This is a remark on the range of the statement, not an error in the proof.
* The algorithm is quantified over all memory types and programs; it may be dedicated to the
  ring of `2f` nodes (so it knows the size `n = 2f` and `f`).
* Non-vacuity: `GathersWithTermination` is satisfiable in the model
  (`GatheringModel.haltAtOnce_gathers`).  The matching upper bound (`f + 1` good agents suffice
  with the size known, [Bouchard2016Byzantine] Theorem 3.3) is not formalised.

## Gaps and errors found in the paper

None (see the note on `f ≥ 2`).
-/

set_option linter.unusedSectionVars false

namespace MobilityMatters.Papers.Dieudonne2014Mischief

open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Papers.GatheringModel
open MobilityMatters.Papers.GatheringSupport (PortAut)

/-! ## The oriented ring -/

section Ring

variable (n : ℕ) [NeZero n]

theorem add_one_ne_sub_one (hn : 3 ≤ n) (v : Fin n) : v + 1 ≠ v - 1 := by
  intro h
  have h2 : (1 : Fin n) + 1 = 0 := by
    have := congrArg (· + 1) h
    simp only [sub_add_cancel] at this
    have h3 : v + 1 + 1 = v + (1 + 1) := by abel
    rw [h3] at this
    simpa using this
  have := congrArg Fin.val h2
  simp [Fin.val_add] at this
  rw [Nat.mod_eq_of_lt (by omega : 2 < n)] at this
  omega

/-- The **oriented ring** of `n ≥ 3` nodes (§4.3, p. 1:26): port `0` leads clockwise
(`v ↦ v + 1`) and port `1` counterclockwise (`v ↦ v - 1`). -/
def ring (hn : 3 ≤ n) : PortGraph (Fin n) 2 where
  degree := fun _ => 2
  degree_le := fun _ => le_refl 2
  nbr v p := if p = 0 then v + 1 else v - 1
  nbr_inj v p q _ _ hpq := by
    fin_cases p <;> fin_cases q
    · exact absurd rfl hpq
    · simpa using add_one_ne_sub_one n hn v
    · simpa using (add_one_ne_sub_one n hn v).symm
    · exact absurd rfl hpq
  rev v p := if p = 0 then 1 else 0
  rev_valid v p _ := by split_ifs <;> decide
  rev_spec v p hp := by fin_cases p <;> simp

variable {n}

theorem ring_rep (hn : 3 ≤ n) (m : ℕ) (v : Fin n) :
    ValidWalk (ring n hn) v (List.replicate m 0) ∧
      reach (ring n hn) v (List.replicate m 0) = v + Fin.ofNat n m := by
  induction m generalizing v with
  | zero => simp [ValidWalk]
  | succ m ih =>
    obtain ⟨h1, h2⟩ := ih (v + 1)
    refine ⟨⟨by simp [ring], by simpa [ring] using h1⟩, ?_⟩
    have : Fin.ofNat n (m+1) = Fin.ofNat n m + 1 := by
      ext; simp [Fin.val_add, Fin.ofNat, Nat.add_mod]
    simp only [List.replicate_succ, reach_cons]
    simp only [ring, ite_true] at h2 ⊢
    rw [h2, this]; abel

theorem ring_connected (hn : 3 ≤ n) : Connected (ring n hn) := by
  intro v w
  refine ⟨List.replicate (w - v).val 0, (ring_rep hn _ v).1, ?_⟩
  rw [(ring_rep hn _ v).2, Fin.ofNat_val_eq_self]; abel

/-- The **rotation** by `c`: a port-preserving automorphism of the oriented ring. -/
def rotation (hn : 3 ≤ n) (c : Fin n) : PortAut (ring n hn) where
  toFun v := v + c
  invFun v := v - c
  left_inv v := by simp
  right_inv v := by simp
  degree _ := rfl
  nbr v p := by
    simp only [ring]; split_ifs <;> abel
  rev _ _ := rfl

end Ring

/-! ## The two executions of Theorem 4.7 -/

section Executions

variable (k : ℕ) [NeZero (2 * k)]

/-- The start nodes: agent `(false, j)` (the paper's good agent `j`) at `v_j`, agent
`(true, j)` (the paper's `ĵ`) at the opposite node `v_{j+k}`. -/
def start (i : Bool × Fin k) : Fin (2 * k) :=
  ⟨i.2.val + (if i.1 then k else 0), by have := i.2.isLt; split <;> omega⟩

/-- The half-turn shift `k` of the ring of `2k` nodes. -/
def shift (hk : 0 < k) : Fin (2 * k) := ⟨k, by omega⟩

variable {k}

theorem start_injective : Function.Injective (start k) := by
  rintro ⟨b₁, j₁⟩ ⟨b₂, j₂⟩ h
  have h' := congrArg Fin.val h
  have := j₁.isLt; have := j₂.isLt
  cases b₁ <;> cases b₂ <;> simp [start] at h' <;>
    (simp [Fin.ext_iff]; omega)

theorem start_swap (hk : 0 < k) (b : Bool) (j : Fin k) :
    start k (!b, j) = start k (b, j) + shift k hk := by
  have := j.isLt
  ext
  cases b
  · simp [start, shift, Fin.val_add]; rw [Nat.mod_eq_of_lt (by omega)]
  · simp [start, shift, Fin.val_add]
    rw [show j.val + k + k = j.val + 2 * k by ring, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

theorem shift_shift (hk : 0 < k) (u : Fin (2 * k)) : u + shift k hk + shift k hk = u := by
  rw [add_assoc]
  have : shift k hk + shift k hk = 0 := by
    ext; simp only [shift, Fin.val_add, Fin.val_zero]
    rw [show k + k = 2 * k by ring, Nat.mod_self]
  rw [this, add_zero]

theorem shift_ne_zero (hk : 0 < k) : shift k hk ≠ 0 := by
  intro h
  have := congrArg Fin.val h
  simp [shift] at this
  omega

variable {Mem : Type} (A : Algo ℕ 2 Mem)

/-- The **reference run** `R`: the `2k` agents all follow the algorithm; agents `(false, j)`
and `(true, j)` both carry the label `j`; all are woken in round 0.  (Not an admitted instance:
labels repeat.  It is the run that both executions of the proof reproduce.) -/
def refInst (hk : 3 ≤ 2 * k) : Instance (Fin (2 * k)) ℕ 2 Mem (Bool × Fin k) :=
  ⟨ring (2 * k) hk, start k, fun i => i.2.val, fun _ => some 0, fun _ => false,
    fun _ _ => none, fun _ _ => 0, fun _ _ => (none, A.init 0)⟩

/-- An execution in which the agents of `B` are (strongly) Byzantine and mimic their namesakes
of the reference run: they take the same ports, show the label of their namesake, and say what
it says ("agent `k̂` (whose label is `k`) acts according to the instructions of Algorithm `A`
for label `k`").  The true labels are `lab`. -/
noncomputable def mimic (hk : 3 ≤ 2 * k) (B : Bool × Fin k → Bool) (lab : Bool × Fin k → ℕ) :
    Instance (Fin (2 * k)) ℕ 2 Mem (Bool × Fin k) :=
  ⟨ring (2 * k) hk, start k, lab, fun _ => some 0, B,
    fun t i => port A (refInst A hk) t (run A (refInst A hk) t) i,
    fun _ i => (refInst A hk).label i,
    fun t i => (newEntry A (refInst A hk) t (run A (refInst A hk) t) i,
      ((run A (refInst A hk) t).mem i).getD (A.init ((refInst A hk).label i)))⟩

theorem mimic_run (hk : 3 ≤ 2 * k) (B : Bool × Fin k → Bool) (lab : Bool × Fin k → ℕ)
    (hlab : ∀ i, B i = false → lab i = i.2.val) (t : ℕ) :
    (run A (mimic A hk B lab) t).pos = (run A (refInst A hk) t).pos ∧
      ∀ i, B i = false → (run A (mimic A hk B lab) t).mem i = (run A (refInst A hk) t).mem i := by
  have h := simulate (A := A) (refInst A hk) (mimic A hk B lab) rfl rfl (fun _ => rfl)
    (fun _ => rfl) (fun _ => rfl) hlab (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    (fun _ _ _ => rfl) t
  exact ⟨h.1, h.2.2⟩

/-- **The symmetry of the reference run** ("due to symmetry, the agents `k` and `k̂` will act
symmetrically for every `k`, and subsequently will remain at diametrically opposing nodes
throughout the execution"): `(true, j)` always stands at the node opposite to `(false, j)`. -/
theorem ref_opposite (hk : 3 ≤ 2 * k) (hk0 : 0 < k) (t : ℕ) (j : Fin k) :
    (run A (refInst A hk) t).pos (true, j) =
      (run A (refInst A hk) t).pos (false, j) + shift k hk0 := by
  set R := refInst A hk
  let σ := rotation hk (shift k hk0)
  have hσ : ∀ u, σ.toFun u = u + shift k hk0 := fun _ => rfl
  have hocc : ∀ u x, Occ R.start R.label u x ↔ Occ R.start R.label (σ.toFun u) x := by
    intro u x
    constructor
    · rintro ⟨⟨b, j⟩, ha, hl⟩
      refine ⟨(!b, j), ?_, hl⟩
      show start k (!b, j) = σ.toFun u
      rw [start_swap hk0, hσ]; exact congrArg (· + shift k hk0) ha
    · rintro ⟨⟨b, j⟩, ha, hl⟩
      refine ⟨(!b, j), ?_, hl⟩
      show start k (!b, j) = u
      rw [start_swap hk0]
      change start k (b, j) = u + shift k hk0 at ha
      rw [ha, shift_shift]
  have hsev : SameEnhancedView R.G R.start R.label (R.start (false, j)) (R.start (true, j)) := by
    have := portAut_sameEnhancedView σ hocc (R.start (false, j))
    have h2 : σ.toFun (R.start (false, j)) = R.start (true, j) := by
      rw [hσ]; exact (start_swap hk0 false j).symm
    rwa [h2] at this
  have hw := (homologs_same (A := A) (I := R) (fun _ => rfl) (fun _ => rfl) start_injective t
    _ _ hsev).2
  have hinv := run_inv (A := A) (I := R) t
  rw [(hinv (true, j)).2, (hinv (false, j)).2, ← hw]
  have h2 : R.start (true, j) = σ.toFun (R.start (false, j)) := by
    rw [hσ]; exact start_swap hk0 false j
  rw [h2]
  exact (portAut_reach σ _ _).trans (hσ _)

/-- The first execution `EX₁`: the agents `(true, j)` are Byzantine (true labels `k + j`). -/
noncomputable def ex1 (hk : 3 ≤ 2 * k) := mimic A hk (fun i => i.1)
  (fun i => if i.1 then k + i.2.val else i.2.val)

/-- The second execution `EX₂`: the agents `0` and `0̂` exchange their places, that is, the
agent at `v_k` showing the label `0` is the good one and the agent at `v_0` is Byzantine.  The
true labels: `(true, 0) ↦ 0`, `(false, 0) ↦ k`, `(false, j) ↦ j`, `(true, j) ↦ k + j`. -/
noncomputable def ex2 (hk : 3 ≤ 2 * k) := mimic A hk
  (fun i => if i.2.val = 0 then !i.1 else i.1)
  (fun i => if i.2.val = 0 then (if i.1 then 0 else k) else (if i.1 then k + i.2.val else i.2.val))

/-- The halting of a good agent in a mimicking execution is its halting in the reference
run. -/
theorem halted_iff (hk : 3 ≤ 2 * k) (B : Bool × Fin k → Bool) (lab : Bool × Fin k → ℕ)
    (hlab : ∀ i, B i = false → lab i = i.2.val) (t : ℕ) (i : Bool × Fin k) (hi : B i = false) :
    Halted A (run A (mimic A hk B lab) t) i ↔ Halted A (run A (refInst A hk) t) i := by
  unfold Halted; rw [(mimic_run A hk B lab hlab t).2 i hi]

/-- **The core of Theorem 4.7**: `EX₁` and `EX₂` cannot both gather the good agents with
termination. -/
theorem not_both (hk2 : 2 ≤ k) (hk : 3 ≤ 2 * k) :
    ¬ (GathersWithTermination A (ex1 A hk) ∧ GathersWithTermination A (ex2 A hk)) := by
  rintro ⟨⟨t₁, v₁, h₁⟩, ⟨t₂, v₂, h₂⟩⟩
  have hk0 : 0 < k := by omega
  let j0 : Fin k := ⟨0, hk0⟩
  let j1 : Fin k := ⟨1, by omega⟩
  have hl1 : ∀ i : Bool × Fin k, (fun i : Bool × Fin k => i.1) i = false →
      (fun i : Bool × Fin k => if i.1 then k + i.2.val else i.2.val) i = i.2.val := by
    rintro ⟨b, j⟩ h; simp at h; simp [h]
  have hl2 : ∀ i : Bool × Fin k, (fun i : Bool × Fin k => if i.2.val = 0 then !i.1 else i.1) i =
      false → (fun i : Bool × Fin k => if i.2.val = 0 then (if i.1 then 0 else k)
        else (if i.1 then k + i.2.val else i.2.val)) i = i.2.val := by
    rintro ⟨b, j⟩ h
    by_cases hj : j.val = 0 <;> simp [hj] at h ⊢ <;> simp [h]
  -- EX₁: agents (false, 0) and (false, 1) are good
  obtain ⟨p10, -, -⟩ := h₁ (false, j0) rfl
  obtain ⟨p11, a11, n11⟩ := h₁ (false, j1) rfl
  -- EX₂: agents (true, 0) and (false, 1) are good
  obtain ⟨p20, -, -⟩ := h₂ (true, j0) (by simp [ex2, mimic, j0])
  obtain ⟨p21, a21, n21⟩ := h₂ (false, j1) (by simp [ex2, mimic, j1])
  have g1 : (fun i : Bool × Fin k => i.1) (false, j1) = false := rfl
  have g2 : (fun i : Bool × Fin k => if i.2.val = 0 then !i.1 else i.1) (false, j1) = false := by
    simp [j1]
  -- the halting round of (false, 1) in the reference run is `t₁` and `t₂`
  rw [ex1, halted_iff A hk _ _ hl1 _ _ g1] at a11
  rw [ex2, halted_iff A hk _ _ hl2 _ _ g2] at a21
  have ht : t₁ = t₂ := by
    rcases lt_trichotomy t₁ t₂ with h | h | h
    · exact absurd ((halted_iff A hk _ _ hl2 _ _ g2).2 a11) (n21 t₁ h)
    · exact h
    · exact absurd ((halted_iff A hk _ _ hl1 _ _ g1).2 a21) (n11 t₂ h)
  subst ht
  have e1 := (mimic_run A hk _ _ hl1 t₁).1
  have e2 := (mimic_run A hk _ _ hl2 t₁).1
  simp only [ex1, ex2] at p10 p11 p20 p21
  rw [e1] at p10 p11
  rw [e2] at p20 p21
  have hop := ref_opposite A hk hk0 t₁ j0
  rw [p20, p10, ← p21, p11] at hop
  have := congrArg (· - v₁) hop
  simp at this
  exact shift_ne_zero hk0 this.symm

end Executions

/-! ## Theorem 4.7 -/

section Theorem

/-- The instances admitted by the variant of Theorem 4.7 ("`f`-Byzantine gathering of `k` good
agents", strongly Byzantine agents, §1.2): a connected network, distinct starts, distinct
labels, at most `f` Byzantine agents, exactly `k` good agents, at least one good agent woken by
the adversary.  Strongly Byzantine agents may show any label, so there is no constraint on
`bshow`. -/
structure Admits {V L Mem ι : Type} {D : ℕ} [Fintype ι] (f k : ℕ)
    (I : Instance V L D Mem ι) : Prop where
  connected : Connected I.G
  starts : StartsDistinct I
  labels : LabelsDistinct I
  byzantine : ByzBound I f
  good : goodCount I = k
  woken : SomeGoodWoken I

/-- A set of agents with exactly one agent of each index `j` has `k` elements. -/
theorem card_one_per {k : ℕ} (P : Bool × Fin k → Bool) (h : ∀ j, ∃! b, P (b, j) = true) :
    (Finset.univ.filter fun i => P i = true).card = k := by
  have : (Finset.univ.filter fun i => P i = true).card = (Finset.univ : Finset (Fin k)).card := by
    apply Finset.card_bij (fun a _ => a.2)
    · intro a _; exact Finset.mem_univ _
    · rintro ⟨b₁, j₁⟩ h₁ ⟨b₂, j₂⟩ h₂ (rfl : j₁ = j₂)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
      rw [(h j₁).unique h₁ h₂]
    · intro j _
      obtain ⟨b, hb, -⟩ := h j
      exact ⟨(b, j), by simp [hb], rfl⟩
  simpa using this

variable {k : ℕ} [NeZero (2 * k)] {Mem : Type} (A : Algo ℕ 2 Mem)

theorem ex1_admits (hk2 : 2 ≤ k) (hk : 3 ≤ 2 * k) : Admits k k (ex1 A hk) where
  connected := ring_connected hk
  starts := start_injective
  labels := by
    rintro ⟨b₁, j₁⟩ ⟨b₂, j₂⟩ h
    have := j₁.isLt; have := j₂.isLt
    cases b₁ <;> cases b₂ <;> simp [ex1, mimic] at h <;> first | omega | (simp [Fin.ext_iff]; omega)
  byzantine := by
    unfold ByzBound
    rw [card_one_per (fun i => (ex1 A hk).byz i)]
    intro j; exact ⟨true, rfl, fun b hb => hb⟩
  good := by
    unfold goodCount
    have := card_one_per (fun i => !(ex1 A hk).byz i) (fun j => ⟨false, rfl, fun b hb => by
      simpa [ex1, mimic] using hb⟩)
    simpa using this
  woken := ⟨(false, ⟨0, by omega⟩), rfl, rfl⟩

theorem ex2_admits (hk2 : 2 ≤ k) (hk : 3 ≤ 2 * k) : Admits k k (ex2 A hk) where
  connected := ring_connected hk
  starts := start_injective
  labels := by
    rintro ⟨b₁, j₁⟩ ⟨b₂, j₂⟩ h
    have := j₁.isLt; have := j₂.isLt
    simp only [ex2, mimic] at h
    by_cases h1 : j₁.val = 0 <;> by_cases h2 : j₂.val = 0 <;>
      cases b₁ <;> cases b₂ <;> simp [h1, h2] at h <;>
      first | omega | (simp [Fin.ext_iff]; omega)
  byzantine := by
    unfold ByzBound
    rw [card_one_per (fun i => (ex2 A hk).byz i)]
    intro j
    by_cases hj : j.val = 0
    · exact ⟨false, by simp [ex2, mimic, hj], fun b hb => by
        cases b <;> simp_all [ex2, mimic]⟩
    · exact ⟨true, by simp [ex2, mimic, hj], fun b hb => by
        cases b <;> simp_all [ex2, mimic]⟩
  good := by
    unfold goodCount
    have := card_one_per (fun i => !(ex2 A hk).byz i) (fun j => by
      by_cases hj : j.val = 0
      · exact ⟨true, by simp [ex2, mimic, hj], fun b hb => by
          cases b <;> simp_all [ex2, mimic]⟩
      · exact ⟨false, by simp [ex2, mimic, hj], fun b hb => by
          cases b <;> simp_all [ex2, mimic]⟩)
    simpa using this
  woken := ⟨(true, ⟨0, by omega⟩), by simp [ex2, mimic], rfl⟩

/-- **The ring construction** (§4.3, proof of Theorem 4.7), for any `k ≥ 2`: on the oriented
ring of `2k` nodes, for every deterministic algorithm, one of the two executions `EX₁`, `EX₂`
-- each with `k` good agents and `k` strongly Byzantine agents, distinct labels, distinct
starts, the simultaneous wake-up -- does not gather the good agents with termination. -/
theorem ring_counterexample (hk2 : 2 ≤ k) (hk : 3 ≤ 2 * k) :
    ∃ I : Instance (Fin (2 * k)) ℕ 2 Mem (Bool × Fin k),
      I.G = ring (2 * k) hk ∧ Admits k k I ∧ ¬ GathersWithTermination A I := by
  by_cases h1 : GathersWithTermination A (ex1 A hk)
  · exact ⟨ex2 A hk, rfl, ex2_admits A hk2 hk, fun h2 => not_both A hk2 hk ⟨h1, h2⟩⟩
  · exact ⟨ex1 A hk, rfl, ex1_admits A hk2 hk, h1⟩

/-- **Theorem 4.7** (§4.3, p. 1:25): when the faulty agents are strongly Byzantine, there is no
deterministic algorithm for `f`-Byzantine gathering of `f` good agents, even with a known size
of the network: for `f ≥ 2`, no algorithm (which may be dedicated to the oriented ring of `2f`
nodes, so knows its size) gathers with termination every admitted team of `f` good agents and
at most `f` strongly Byzantine agents on that ring. -/
theorem theorem4_7 (f : ℕ) [NeZero (2 * f)] (hf : 2 ≤ f) (hn : 3 ≤ 2 * f) :
    ¬ ∃ (Mem : Type) (A : Algo ℕ 2 Mem), ∀ I : Instance (Fin (2 * f)) ℕ 2 Mem (Bool × Fin f),
      I.G = ring (2 * f) hn → Admits f f I → GathersWithTermination A I := by
  rintro ⟨Mem, A, hA⟩
  obtain ⟨I, hG, hadm, hfail⟩ := ring_counterexample A hf hn
  exact hfail (hA I hG hadm)

/-- **Theorem 4.7, the "at least" reading**: for `2 ≤ k ≤ f`, no algorithm on the oriented ring
of `2k` nodes gathers with termination every admitted team with at least `k` good agents and at
most `f` strongly Byzantine agents. -/
theorem theorem4_7_atLeast (f k : ℕ) [NeZero (2 * k)] (hk2 : 2 ≤ k) (hkf : k ≤ f)
    (hn : 3 ≤ 2 * k) :
    ¬ ∃ (Mem : Type) (A : Algo ℕ 2 Mem), ∀ I : Instance (Fin (2 * k)) ℕ 2 Mem (Bool × Fin k),
      I.G = ring (2 * k) hn → Connected I.G → StartsDistinct I → LabelsDistinct I →
        ByzBound I f → k ≤ goodCount I → SomeGoodWoken I → GathersWithTermination A I := by
  rintro ⟨Mem, A, hA⟩
  obtain ⟨I, hG, hadm, hfail⟩ := ring_counterexample A hk2 hn
  exact hfail (hA I hG hadm.connected hadm.starts hadm.labels
    (le_trans hadm.byzantine hkf) hadm.good.ge hadm.woken)

end Theorem

end MobilityMatters.Papers.Dieudonne2014Mischief

module

public import MobilityMatters.Survey.MapConstruction.Model
public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Logic.Function.Iterate

@[expose] public section

/-!
# Map construction, variant `team`: no map when `gcd(n, k) > 1` ([Das2007Map] Lemma 2.2)

The lower-bound row `obligation_lb_Das2007Map_team_0` at `model_team` of
`Survey/MapConstruction/Model.lean` (hub task 94, unchanged): for all `1 ≤ k ≤ n` with
`gcd(n, k) > 1` there is an instance with `n` nodes and `k` agents that no protocol solves, not
even one built for this instance.  Contract and ruling: hub task 6806.

**The source.**  [Das2007Map] Lemma 2.2, p. 38: "For k agents dispersed in a graph of size n, the
LMC problem is not solvable in arbitrary graphs, unless gcd(n, k) = 1."  Solvable (p. 38): some
deterministic algorithm succeeds in every execution on the instance.

**Gap in the source.**  The paper argues this only informally (pp. 38-39): the agents can be placed
symmetrically on a symmetric graph, "e.g. a ring", so that no leader is elected, and Theorem 2.1
carries this over to LMC.  It names no execution.  The lockstep schedule and the direct proof below
are ours; Theorem 2.1 is not used.

**The proof.**  Let `d = gcd(n, k)`.  The ring is cut into `d` arcs of `n / d` nodes, with
`k / d` agents at the start of each arc (`symInst`).  In `lockstep` the `d` agents that correspond
to each other under the rotation by `n / d` act one after the other.  They are at `d` distinct
nodes, so none changes what another one reads, and after each block of `d` events the configuration
is again invariant under the rotation (`Sym`, `sym_run`).  If all agents had terminated with a
common labelling, two corresponding agents would hold the same map with the same marked homebase,
although their homebases are distinct nodes.

## Source → Lean

| source | Lean | status |
|---|---|---|
| [Das2007Map] Lemma 2.2, p. 38; row `lb_Das2007Map_team_0` | `Das2007Map_lb_team_0_at_model` | PROVED |
| the same, on the instance | `symInst_unsolvable` | PROVED |
| row `Das2007Map_team_0` (MERGE-TREE) read at `model_team` | `team_0_false_at_model_team` | PROVED (the negation; witness `n = k = 2`) |
| row `Das2007Map_team_1` (Explore-&-Capture) read at `model_team` | `team_1_false_at_model_team` | PROVED (the negation; witness `n = k = 2`) |
| rows `Das2007Map_team_0`, `_1` at `model_team_coprime` | none here | STATED ONLY (`Model.lean`) |
| sanity: a solved instance on the ring, `gcd(2, 1) = 1` | `pairOne_solved` | PROVED |
| sanity: an algorithm that fails | `stopAlgo_fails` | PROVED |

**Binding.**  Only the lower-bound row belongs at `model_team`.  The upper-bound rows `_0` and `_1`
are false there, since that model admits the instances with `gcd(n, k) > 1`; they belong at
`model_team_coprime`.

**Measures and limits.**  The row asks only `finite` of every measure, and the proof uses none: the
impossibility holds whatever the moves, the memory and the boards cost.  `agents`, `colours` and
`bits` are not measured by the model (`0`), so no cost statement may be read from them.  As in
`Model.lean`, agents at one node talk only through its board.  Mixed initial knowledge (p. 37) is
not modelled.
-/

namespace MobilityMatters.Survey.MapConstruction

open MobilityMatters.Formalization

/-! ## The oriented ring -/

/-- The ports of the oriented ring: `0` to the successor, `1` to the predecessor; for `n = 2` the
two nodes are joined by one edge, with port `0` at both ends. -/
def ringPort (n : ℕ) (v : Fin n) (p : ℕ) : Option (Fin n × ℕ) :=
  if p = 0 then some (⟨(v.val + 1) % n, Nat.mod_lt _ v.pos⟩, if n = 2 then 0 else 1)
  else if p = 1 ∧ n ≠ 2 then some (⟨(v.val + (n - 1)) % n, Nat.mod_lt _ v.pos⟩, 0)
  else none

theorem ringPort_some {n : ℕ} {v : Fin n} {p : ℕ} {u : Fin n} {q : ℕ}
    (h : ringPort n v p = some (u, q)) :
    (p = 0 ∧ u.val = (v.val + 1) % n ∧ q = if n = 2 then 0 else 1) ∨
      (p = 1 ∧ n ≠ 2 ∧ u.val = (v.val + (n - 1)) % n ∧ q = 0) := by
  unfold ringPort at h
  split_ifs at h with h1 h2 h3
  · cases h; exact Or.inl ⟨h1, rfl, by simp [h2]⟩
  · cases h; exact Or.inl ⟨h1, rfl, by simp [h2]⟩
  · cases h; exact Or.inr ⟨h3.1, h3.2, rfl, rfl⟩

theorem succ_mod_cases {n v : ℕ} (hv : v < n) :
    (v + 1 < n ∧ (v + 1) % n = v + 1) ∨ (v + 1 = n ∧ (v + 1) % n = 0) := by
  rcases Nat.lt_or_ge (v + 1) n with h | h
  · exact Or.inl ⟨h, Nat.mod_eq_of_lt h⟩
  · have : v + 1 = n := by omega
    exact Or.inr ⟨this, by rw [this, Nat.mod_self]⟩

theorem pred_mod_cases {n v : ℕ} (hv : v < n) :
    (v = 0 ∧ (v + (n - 1)) % n = n - 1) ∨ (0 < v ∧ (v + (n - 1)) % n = v - 1) := by
  rcases Nat.eq_zero_or_pos v with h | h
  · exact Or.inl ⟨h, by rw [h, Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)⟩
  · refine Or.inr ⟨h, ?_⟩
    have : v + (n - 1) = v - 1 + n := by omega
    rw [this, Nat.add_mod_right]
    exact Nat.mod_eq_of_lt (by omega)

/-- **The oriented ring** on `n ≥ 2` nodes (one edge for `n = 2`). -/
def ring (n : ℕ) (hn : 2 ≤ n) : MapGraph n where
  deg _ := if n = 2 then 1 else 2
  port := ringPort n
  exists_port v p := by
    unfold ringPort
    split_ifs <;> simp <;> omega
  inv v p u q h := by
    have hv := v.isLt
    have hu := u.isLt
    rcases ringPort_some h with ⟨hp, hu', hq⟩ | ⟨hp, h2, hu', hq⟩
    · by_cases h2 : n = 2
      · rw [ite_eq_left h2] at hq
        subst hp hq
        unfold ringPort
        rw [ite_eq_left rfl, ite_eq_left h2]
        congr 2
        apply Fin.ext
        show (u.val + 1) % n = v.val
        rcases succ_mod_cases hv with h | h <;> rcases succ_mod_cases hu with h' | h' <;> omega
      · rw [ite_eq_right h2] at hq
        subst hp hq
        unfold ringPort
        rw [ite_eq_right one_ne_zero, ite_eq_left ⟨rfl, h2⟩]
        congr 2
        apply Fin.ext
        show (u.val + (n - 1)) % n = v.val
        rcases succ_mod_cases hv with h | h <;> rcases pred_mod_cases hu with h' | h' <;> omega
    · subst hp hq
      unfold ringPort
      rw [ite_eq_left rfl, ite_eq_right h2]
      congr 2
      apply Fin.ext
      show (u.val + 1) % n = v.val
      rcases pred_mod_cases hv with h | h <;> rcases succ_mod_cases hu with h' | h' <;> omega
  noLoop v p u q h := by
    have hv := v.isLt
    intro e
    have e' := congrArg Fin.val e
    rcases ringPort_some h with ⟨-, hu, -⟩ | ⟨-, -, hu, -⟩
    · rcases succ_mod_cases hv with h | h <;> omega
    · rcases pred_mod_cases hv with h | h <;> omega
  simple v p p' u q q' h h' := by
    have hv := v.isLt
    rcases ringPort_some h with ⟨hp, hu, -⟩ | ⟨hp, h2, hu, -⟩ <;>
      rcases ringPort_some h' with ⟨hp', hu', -⟩ | ⟨hp', h2', hu', -⟩ <;>
      rcases succ_mod_cases hv with h | h <;> rcases pred_mod_cases hv with h' | h' <;> omega
  connected u v := by
    have key : ∀ m : ℕ, Relation.ReflTransGen
        (fun a b => ∃ p q, ringPort n a p = some (b, q)) u
          ⟨(u.val + m) % n, Nat.mod_lt _ u.pos⟩ := by
      intro m
      induction m with
      | zero =>
        have : (⟨(u.val + 0) % n, Nat.mod_lt _ u.pos⟩ : Fin n) = u :=
          Fin.ext (Nat.mod_eq_of_lt u.isLt)
        rw [this]
      | succ m ih =>
        refine ih.tail ⟨0, if n = 2 then 0 else 1, ?_⟩
        unfold ringPort
        rw [ite_eq_left rfl]
        congr 2
        apply Fin.ext
        show ((u.val + m) % n + 1) % n = (u.val + (m + 1)) % n
        rw [Nat.mod_add_mod, Nat.add_assoc]
    have h := key (v.val + n - u.val)
    have e : (⟨(u.val + (v.val + n - u.val)) % n, Nat.mod_lt _ u.pos⟩ : Fin n) = v := by
      apply Fin.ext
      have hu := u.isLt
      have : u.val + (v.val + n - u.val) = v.val + n := by omega
      show (u.val + (v.val + n - u.val)) % n = v.val
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt v.isLt]
    rwa [e] at h

/-! ## Symmetric configurations, for any symmetry of the instance -/

section Symmetry

variable {n k : ℕ}

/-- `g` is a rotation of the graph `G` and `s` the matching rotation of the agents, both of
order `d`: `g` keeps degrees and ports, `s` sends the agent at `x` to an agent at `g x`, and
`g, …, g^(d-1)` fix no node. -/
structure Rotation (G : MapGraph n) (home : Fin k → Fin n) (g : Fin n → Fin n)
    (s : Fin k → Fin k) (d : ℕ) : Prop where
  deg : ∀ v, G.deg (g v) = G.deg v
  port : ∀ v p, G.port (g v) p = (G.port v p).map fun e => (g e.1, e.2)
  home : ∀ i, home (s i) = g (home i)
  inj : Function.Injective g
  bij : Function.Bijective s
  period : ∀ i, s^[d] i = i
  free : ∀ v r, 0 < r → r < d → g^[r] v ≠ v

/-- The configuration is **symmetric**: the boards are invariant under `g`, and the agent `s i` is
the image of the agent `i`. -/
structure Sym (g : Fin n → Fin n) (s : Fin k → Fin k) (c : Config n k) : Prop where
  pos : ∀ i, c.pos (s i) = g (c.pos i)
  status : ∀ i, c.status (s i) = c.status i
  entry : ∀ i, c.entry (s i) = c.entry i
  state : ∀ i, c.state (s i) = c.state i
  board : ∀ v, c.board (g v) = c.board v

/-- **What an agent does depends only on what it reads**: an agent `i'` of `c'` that sees at the
node `g x` what `i` sees at `x` in `c` does the same. -/
theorem step_rel {G : MapGraph n} (P : Protocol) {g : Fin n → Fin n}
    (hdeg : ∀ v, G.deg (g v) = G.deg v)
    (hport : ∀ v p, G.port (g v) p = (G.port v p).map fun e => (g e.1, e.2))
    {c c' : Config n k} {i i' : Fin k} (hpos : c'.pos i' = g (c.pos i))
    (hstatus : c'.status i' = c.status i) (hentry : c'.entry i' = c.entry i)
    (hstate : c'.state i' = c.state i)
    (hboard : c'.board (g (c.pos i)) = c.board (c.pos i))
    (hpres : c.status i = .here → present c' (g (c.pos i)) = present c (c.pos i)) :
    (step G P c' i').pos i' = g ((step G P c i).pos i) ∧
    (step G P c' i').status i' = (step G P c i).status i ∧
    (step G P c' i').entry i' = (step G P c i).entry i ∧
    (step G P c' i').state i' = (step G P c i).state i ∧
    (step G P c' i').board (g (c.pos i)) = (step G P c i).board (c.pos i) := by
  cases hs : c.status i with
  | here =>
    have hv : viewOf G c' i' = viewOf G c i := by
      simp only [viewOf, hpos, hdeg, hboard, hentry, hpres hs]
    have ha : ∀ a, afterAct G (g (c.pos i)) a = afterAct G (c.pos i) a := by
      intro a; cases a <;> simp [afterAct, hdeg]
    simp [step, hstatus, hs, actStep, hv, hstate, hpos, hentry, ha]
  | transit p =>
    have hp := hport (c.pos i) p
    cases hq : G.port (c.pos i) p with
    | none =>
      rw [hq] at hp
      simp [step, hstatus, hs, arriveStep, hpos, hp, hq, hentry, hstate, hboard]
    | some e =>
      rw [hq] at hp
      simp [step, hstatus, hs, arriveStep, hpos, hp, hq, hstate, hboard]
  | done m => simp [step, hstatus, hs, hpos, hentry, hstate, hboard]

/-- An event of `i` leaves the other agents as they are. -/
theorem step_other (G : MapGraph n) (P : Protocol) (c : Config n k) {i j : Fin k} (h : j ≠ i) :
    (step G P c i).pos j = c.pos j ∧ (step G P c i).status j = c.status j ∧
    (step G P c i).entry j = c.entry j ∧ (step G P c i).state j = c.state j := by
  unfold step
  split
  · simp [actStep, h]
  · unfold arriveStep
    split <;> simp [h]
  · simp

/-- An event of `i` changes no board but that of the node of `i`. -/
theorem step_board (G : MapGraph n) (P : Protocol) (c : Config n k) {i : Fin k} {v : Fin n}
    (h : v ≠ c.pos i) : (step G P c i).board v = c.board v := by
  unfold step
  split
  · simp [actStep, h]
  · unfold arriveStep
    split <;> rfl
  · rfl

/-- An agent that acts at its node is still at (or leaving) this node. -/
theorem step_pos_here (G : MapGraph n) (P : Protocol) (c : Config n k) {i : Fin k}
    (h : c.status i = .here) : (step G P c i).pos i = c.pos i := by
  simp [step, h, actStep]

/-- **Inside a block**: `c` is the configuration `c₀` after one event of every agent of `S`, each
as if it had acted alone in `c₀`. -/
structure Mid (G : MapGraph n) (P : Protocol) (c₀ c : Config n k) (S : Fin k → Prop) : Prop where
  acted : ∀ j, S j → c.pos j = (step G P c₀ j).pos j ∧ c.status j = (step G P c₀ j).status j ∧
    c.entry j = (step G P c₀ j).entry j ∧ c.state j = (step G P c₀ j).state j ∧
    c.board (c₀.pos j) = (step G P c₀ j).board (c₀.pos j)
  idle : ∀ j, ¬ S j → c.pos j = c₀.pos j ∧ c.status j = c₀.status j ∧
    c.entry j = c₀.entry j ∧ c.state j = c₀.state j
  board : ∀ v, (∀ j, S j → c₀.pos j ≠ v) → c.board v = c₀.board v

/-- One more agent of the block acts: it is at another node than those before it, with the same
status, so it reads what it would have read in `c₀`. -/
theorem Mid.step {G : MapGraph n} {P : Protocol} {c₀ c : Config n k} {S : Fin k → Prop}
    (h : Mid G P c₀ c S) {i : Fin k} (hi : ¬ S i) (hne : ∀ j, S j → c₀.pos j ≠ c₀.pos i)
    (hst : ∀ j, S j → c₀.status j = c₀.status i) :
    Mid G P c₀ (step G P c i) (fun j => S j ∨ j = i) := by
  obtain ⟨h1, h2, h3, h4⟩ := h.idle i hi
  have hb := h.board _ hne
  have hpres : c₀.status i = .here → present c (c₀.pos i) = present c₀ (c₀.pos i) := by
    intro hh
    unfold present
    congr 1
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hj : S j
    · have e : c.pos j = c₀.pos j := by
        rw [(h.acted j hj).1, step_pos_here G P c₀ ((hst j hj).trans hh)]
      rw [e]
      exact ⟨fun x => absurd x.1 (hne j hj), fun x => absurd x.1 (hne j hj)⟩
    · rw [(h.idle j hj).1, (h.idle j hj).2.1]
  have key := step_rel (G := G) P (g := id) (c := c₀) (c' := c) (i := i) (i' := i)
    (fun _ => rfl) (fun v p => by simp) h1 h2 h3 h4 hb hpres
  refine ⟨?_, ?_, ?_⟩
  · intro j hj
    by_cases hji : j = i
    · subst hji; exact key
    · have hj' : S j := hj.resolve_right hji
      obtain ⟨o1, o2, o3, o4⟩ := step_other G P c hji
      obtain ⟨a1, a2, a3, a4, a5⟩ := h.acted j hj'
      refine ⟨o1.trans a1, o2.trans a2, o3.trans a3, o4.trans a4, ?_⟩
      rw [step_board G P c (by rw [h1]; exact hne j hj'), a5]
  · intro j hj
    obtain ⟨hj1, hj2⟩ := not_or.mp hj
    obtain ⟨o1, o2, o3, o4⟩ := step_other G P c hj2
    obtain ⟨a1, a2, a3, a4⟩ := h.idle j hj1
    exact ⟨o1.trans a1, o2.trans a2, o3.trans a3, o4.trans a4⟩
  · intro v hv
    rw [step_board G P c (by rw [h1]; exact (hv i (Or.inr rfl)).symm)]
    exact h.board v fun j hj => hv j (Or.inl hj)

variable {G : MapGraph n} {home : Fin k → Fin n} {g : Fin n → Fin n} {s : Fin k → Fin k} {d : ℕ}

/-- In a symmetric configuration the node `g x` holds as many agents as `x`. -/
theorem Sym.present_eq (R : Rotation G home g s d) {c : Config n k} (h : Sym g s c) (x : Fin n) :
    present c (g x) = present c x := by
  unfold present
  symm
  refine Finset.card_bij (fun j _ => s j) ?_ (fun a _ b _ e => R.bij.1 e) ?_
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    rw [h.pos, h.status, hj.1]
    exact ⟨rfl, hj.2⟩
  · intro j hj
    obtain ⟨j', rfl⟩ := R.bij.2 j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    rw [h.pos, h.status] at hj
    exact ⟨j', by simpa using ⟨R.inj hj.1, hj.2⟩, rfl⟩

/-- **A whole block keeps the symmetry**: if every agent of a set closed under `s` has acted once,
the configuration is symmetric again. -/
theorem Sym.of_mid (R : Rotation G home g s d) {P : Protocol} {c₀ c : Config n k}
    {S : Fin k → Prop} (h : Sym g s c₀) (hm : Mid G P c₀ c S) (hS : ∀ j, S (s j) ↔ S j) :
    Sym g s c := by
  have key := fun j => step_rel (G := G) P (g := g) (c := c₀) (c' := c₀) (i := j) (i' := s j)
    R.deg R.port (h.pos j) (h.status j) (h.entry j) (h.state j) (h.board _)
    (fun _ => h.present_eq R _)
  have all : ∀ j, c.pos (s j) = g (c.pos j) ∧ c.status (s j) = c.status j ∧
      c.entry (s j) = c.entry j ∧ c.state (s j) = c.state j := by
    intro j
    by_cases hj : S j
    · obtain ⟨a1, a2, a3, a4, -⟩ := hm.acted j hj
      obtain ⟨b1, b2, b3, b4, -⟩ := hm.acted (s j) ((hS j).2 hj)
      obtain ⟨k1, k2, k3, k4, -⟩ := key j
      rw [a1, a2, a3, a4, b1, b2, b3, b4]
      exact ⟨k1, k2, k3, k4⟩
    · obtain ⟨a1, a2, a3, a4⟩ := hm.idle j hj
      obtain ⟨b1, b2, b3, b4⟩ := hm.idle (s j) (fun x => hj ((hS j).1 x))
      rw [a1, a2, a3, a4, b1, b2, b3, b4]
      exact ⟨h.pos j, h.status j, h.entry j, h.state j⟩
  refine ⟨fun i => (all i).1, fun i => (all i).2.1, fun i => (all i).2.2.1,
    fun i => (all i).2.2.2, fun v => ?_⟩
  by_cases hv : ∃ j, S j ∧ c₀.pos j = v
  · obtain ⟨j, hj, rfl⟩ := hv
    have b := (hm.acted (s j) ((hS j).2 hj)).2.2.2.2
    rw [h.pos] at b
    rw [b, (hm.acted j hj).2.2.2.2]
    exact (key j).2.2.2.2
  · have hv' : ∀ j, S j → c₀.pos j ≠ v := fun j hj e => hv ⟨j, hj, e⟩
    rw [hm.board v hv', hm.board (g v), h.board]
    intro j hj e
    obtain ⟨j', rfl⟩ := R.bij.2 j
    rw [h.pos] at e
    exact hv' j' ((hS j').1 hj) (R.inj e)

theorem Sym.iterate {c : Config n k} (h : Sym g s c) (r : ℕ) (i : Fin k) :
    c.pos (s^[r] i) = g^[r] (c.pos i) ∧ c.status (s^[r] i) = c.status i := by
  induction r with
  | zero => exact ⟨rfl, rfl⟩
  | succ r ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', h.pos, h.status, ih.1, ih.2]
    exact ⟨rfl, rfl⟩

/-- The agents `i, s i, …, s^(d-1) i` are at `d` distinct nodes. -/
theorem Sym.pos_ne (R : Rotation G home g s d) {c : Config n k} (h : Sym g s c) (i : Fin k)
    {r m : ℕ} (hr : r < m) (hm : m < d) : c.pos (s^[r] i) ≠ c.pos (s^[m] i) := by
  intro e
  have e2 : s^[m] i = s^[m - r] (s^[r] i) := by
    rw [← Function.iterate_add_apply]; congr 1; omega
  rw [e2, (h.iterate (m - r) _).1] at e
  exact R.free _ (m - r) (by omega) (by omega) e.symm

/-- The initial configuration is symmetric. -/
theorem sym_init (R : Rotation G home g s d) (P : Protocol) : Sym g s (init P home) := by
  refine ⟨R.home, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun v => ?_⟩
  have : g v ∈ Finset.univ.image home ↔ v ∈ Finset.univ.image home := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨j, hj⟩
      obtain ⟨j', rfl⟩ := R.bij.2 j
      rw [R.home] at hj
      exact ⟨j', R.inj hj⟩
    · rintro ⟨j, rfl⟩
      exact ⟨s j, R.home j⟩
  simp only [init, initBoard, this]

/-- **The invariant**: along a schedule made of blocks `i, s i, …, s^(d-1) i`, the configuration is
symmetric after every block. -/
theorem sym_run (R : Rotation G home g s d) (hd : 0 < d) (P : Protocol) (σ : ℕ → Fin k)
    (hσ : ∀ b r, r < d → σ (d * b + r) = s^[r] (σ (d * b))) (b : ℕ) :
    Sym g s (run G home P σ (d * b)) := by
  induction b with
  | zero => exact sym_init R P
  | succ b ih =>
    set i := σ (d * b) with hi
    have mid : ∀ m, m ≤ d → Mid G P (run G home P σ (d * b)) (run G home P σ (d * b + m))
        (fun j => ∃ r, r < m ∧ j = s^[r] i) := by
      intro m
      induction m with
      | zero =>
        intro _
        exact ⟨fun j ⟨r, hr, _⟩ => absurd hr (Nat.not_lt_zero r),
          fun j _ => ⟨rfl, rfl, rfl, rfl⟩, fun v _ => rfl⟩
      | succ m ihm =>
        intro hm
        have h0 := ihm (by omega)
        have h1 := h0.step (i := s^[m] i)
          (by
            rintro ⟨r, hr, e⟩
            exact ih.pos_ne R i hr (by omega) (by rw [e]))
          (by
            rintro j ⟨r, hr, rfl⟩
            exact ih.pos_ne R i hr (by omega))
          (by
            rintro j ⟨r, hr, rfl⟩
            rw [(ih.iterate r i).2, (ih.iterate m i).2])
        have e : run G home P σ (d * b + (m + 1)) =
            step G P (run G home P σ (d * b + m)) (s^[m] i) := by
          rw [← hσ b m (by omega)]; rfl
        rw [e]
        have eS : (fun j => ∃ r, r < m + 1 ∧ j = s^[r] i) =
            (fun j => (∃ r, r < m ∧ j = s^[r] i) ∨ j = s^[m] i) := by
          funext j
          apply propext
          constructor
          · rintro ⟨r, hr, e⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hr with h | h
            · exact Or.inl ⟨r, h, e⟩
            · exact Or.inr (h ▸ e)
          · rintro (⟨r, hr, e⟩ | e)
            · exact ⟨r, by omega, e⟩
            · exact ⟨m, by omega, e⟩
        rw [eS]
        exact h1
    rw [Nat.mul_succ]
    refine ih.of_mid R (mid d le_rfl) fun j => ?_
    constructor
    · rintro ⟨r, hr, e⟩
      rcases Nat.eq_zero_or_pos r with h | h
      · subst h
        refine ⟨d - 1, by omega, R.bij.1 ?_⟩
        rw [e, ← Function.iterate_succ_apply' s, show (d - 1).succ = d by omega, R.period]
        rfl
      · refine ⟨r - 1, by omega, R.bij.1 ?_⟩
        rw [e, ← Function.iterate_succ_apply' s, show (r - 1).succ = r by omega]
    · rintro ⟨r, hr, rfl⟩
      rw [← Function.iterate_succ_apply' s]
      rcases Nat.lt_or_ge (r + 1) d with h | h
      · exact ⟨r + 1, h, rfl⟩
      · refine ⟨0, hd, ?_⟩
        rw [show r.succ = d by omega, R.period]
        rfl

/-- A terminated agent stays terminated, with its map. -/
theorem done_mono (P : Protocol) (σ : ℕ → Fin k) {T : ℕ} {i : Fin k} {m : LabelledMap}
    (h : (run G home P σ T).status i = .done m) (r : ℕ) :
    (run G home P σ (T + r)).status i = .done m := by
  induction r with
  | zero => exact h
  | succ r ih =>
    show (step G P (run G home P σ (T + r)) (σ (T + r))).status i = _
    by_cases hi : i = σ (T + r)
    · rw [← hi]
      simp only [step, ih]
    · rw [(step_other G P _ hi).2.1, ih]

/-- **No finished configuration** along such a schedule, when the rotation is not trivial. -/
theorem Rotation.never_finished (R : Rotation G home g s d) (hd : 1 < d) (hk : 0 < k)
    (P : Protocol) (σ : ℕ → Fin k)
    (hσ : ∀ b r, r < d → σ (d * b + r) = s^[r] (σ (d * b))) (T : ℕ) :
    ¬ Finished G home (run G home P σ T) := by
  rintro ⟨maps, hdone, f, hf, hrep⟩
  have hS := sym_run R (by omega) P σ hσ T
  have hT : d * T = T + (d * T - T) := by
    have : 1 * T ≤ d * T := Nat.mul_le_mul_right T hd.le
    omega
  rw [hT] at hS
  let i : Fin k := ⟨0, hk⟩
  have e := hS.status i
  rw [done_mono P σ (hdone (s i)), done_mono P σ (hdone i)] at e
  have e' : maps (s i) = maps i := by injection e
  have h1 := (hrep (s i)).2.2.2
  rw [e', (hrep i).2.2.2, R.home] at h1
  exact R.free (home i) 1 Nat.one_pos hd (hf h1).symm

end Symmetry

/-! ## The symmetric instance on the ring -/

/-- `x ↦ x + a` modulo `m`. -/
def shift (m a : ℕ) (x : Fin m) : Fin m := ⟨(x.val + a) % m, Nat.mod_lt _ x.pos⟩

theorem shift_iterate (m a r : ℕ) (x : Fin m) :
    ((shift m a)^[r] x).val = (x.val + r * a) % m := by
  induction r with
  | zero => simp [Nat.mod_eq_of_lt x.isLt]
  | succ r ih =>
    rw [Function.iterate_succ_apply']
    show (((shift m a)^[r] x).val + a) % m = _
    rw [ih, Nat.mod_add_mod, Nat.succ_mul, Nat.add_assoc]

theorem shift_period {m a d : ℕ} (h : m = d * a) (x : Fin m) : (shift m a)^[d] x = x := by
  apply Fin.ext
  rw [shift_iterate, ← h, Nat.add_mod_right, Nat.mod_eq_of_lt x.isLt]

theorem shift_injective (m a : ℕ) : Function.Injective (shift m a) := by
  intro x y h
  have h' : (x.val + a) % m = (y.val + a) % m := congrArg Fin.val h
  have h2 : x.val ≡ y.val [MOD m] := Nat.ModEq.add_right_cancel' a h'
  apply Fin.ext
  have h3 : x.val % m = y.val % m := h2
  rwa [Nat.mod_eq_of_lt x.isLt, Nat.mod_eq_of_lt y.isLt] at h3

theorem shift_free {m a d : ℕ} (h : m = d * a) (ha : 0 < a) (x : Fin m) (r : ℕ) (hr : 0 < r)
    (hrd : r < d) : (shift m a)^[r] x ≠ x := by
  intro e
  have e' := congrArg Fin.val e
  rw [shift_iterate] at e'
  have h1 : r * a < m := by rw [h]; exact Nat.mul_lt_mul_of_pos_right hrd ha
  have h2 : 0 < r * a := Nat.mul_pos hr ha
  have hx := x.isLt
  rcases Nat.lt_or_ge (x.val + r * a) m with h3 | h3
  · rw [Nat.mod_eq_of_lt h3] at e'; omega
  · rw [Nat.mod_eq_sub_mod h3, Nat.mod_eq_of_lt (by omega)] at e'; omega

/-- The homebase of the agent `i`: `k / d` agents at the start of each of the `d = gcd(n, k)`
arcs of `n / d` nodes. -/
def symHome (n k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) (i : Fin k) : Fin n :=
  ⟨(i.val % (k / n.gcd k) + i.val / (k / n.gcd k) * (n / n.gcd k)) % n,
    Nat.mod_lt _ (hk.trans hkn)⟩

/-- The arithmetic of the arcs: `n = d L`, `k = d a`, `0 < a ≤ L`. -/
theorem arcs (n k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) :
    0 < n.gcd k ∧ n = n.gcd k * (n / n.gcd k) ∧ k = n.gcd k * (k / n.gcd k) ∧
      0 < k / n.gcd k ∧ k / n.gcd k ≤ n / n.gcd k := by
  have hd : 0 < n.gcd k := Nat.gcd_pos_of_pos_right n hk
  exact ⟨hd, (Nat.mul_div_cancel' (Nat.gcd_dvd_left n k)).symm,
    (Nat.mul_div_cancel' (Nat.gcd_dvd_right n k)).symm,
    Nat.div_pos (Nat.gcd_le_right n hk) hd, Nat.div_le_div_right hkn⟩

theorem arc_lt {d a L i : ℕ} (ha : 0 < a) (haL : a ≤ L) (hi : i < d * a) :
    i % a + i / a * L < d * L := by
  have h1 : i % a < L := (Nat.mod_lt i ha).trans_le haL
  have h2 : i / a + 1 ≤ d := (Nat.div_lt_iff_lt_mul ha).2 hi
  have h3 : (i / a + 1) * L ≤ d * L := Nat.mul_le_mul_right L h2
  rw [Nat.succ_mul] at h3
  omega

theorem symHome_val (n k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) (i : Fin k) :
    (symHome n k hk hkn i).val =
      i.val % (k / n.gcd k) + i.val / (k / n.gcd k) * (n / n.gcd k) := by
  obtain ⟨-, hn, hk', ha, haL⟩ := arcs n k hk hkn
  refine Nat.mod_eq_of_lt ?_
  have h := arc_lt (d := n.gcd k) ha haL (i := i.val) (hk' ▸ i.isLt)
  rwa [← hn] at h

theorem symHome_injective (n k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) :
    Function.Injective (symHome n k hk hkn) := by
  intro i j h
  obtain ⟨-, -, -, ha, haL⟩ := arcs n k hk hkn
  have h' := congrArg Fin.val h
  rw [symHome_val, symHome_val] at h'
  generalize k / n.gcd k = a at *
  generalize n / n.gcd k = L at *
  have hi : i.val % a < L := (Nat.mod_lt _ ha).trans_le haL
  have hj : j.val % a < L := (Nat.mod_lt _ ha).trans_le haL
  have hL : 0 < L := ha.trans_le haL
  have q := congrArg (· / L) h'
  have r := congrArg (· % L) h'
  simp only [Nat.add_mul_div_right _ _ hL, Nat.div_eq_of_lt hi, Nat.div_eq_of_lt hj,
    Nat.zero_add] at q
  simp only [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at r
  apply Fin.ext
  rw [← Nat.div_add_mod i.val a, ← Nat.div_add_mod j.val a, q, r]

/-- **The symmetric instance** with `n` nodes and `k` agents, for `gcd(n, k) > 1`. -/
def symInst (n k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) (hg : 1 < n.gcd k) : Inst where
  n := n
  G := ring n (hg.trans_le ((Nat.gcd_le_right n hk).trans hkn))
  k := k
  hk := hk
  home := symHome n k hk hkn
  home_inj := symHome_injective n k hk hkn

/-- Going to the next agent of the class goes to the same place of the next arc. -/
theorem arc_shift {d a L i : ℕ} (ha : 0 < a) (haL : a ≤ L) (hi : i < d * a) :
    (i + a) % (d * a) % a + (i + a) % (d * a) / a * L = (i % a + i / a * L + L) % (d * L) := by
  rcases Nat.lt_or_ge (i + a) (d * a) with h | h
  · have h0 := arc_lt ha haL h
    rw [Nat.add_mod_right, Nat.add_div_right _ ha, Nat.succ_mul, ← Nat.add_assoc] at h0
    rw [Nat.mod_eq_of_lt h, Nat.add_mod_right, Nat.add_div_right _ ha, Nat.succ_mul,
      ← Nat.add_assoc, Nat.mod_eq_of_lt h0]
  · have q : i / a + 1 = d := by
      have h1 : i / a < d := (Nat.div_lt_iff_lt_mul ha).2 hi
      have h2 : d ≤ (i + a) / a := (Nat.le_div_iff_mul_le ha).2 h
      rw [Nat.add_div_right _ ha] at h2
      omega
    have hr : i % a < a := Nat.mod_lt i ha
    have e : (i + a) % (d * a) = i % a := by
      have h3 := Nat.div_add_mod i a
      have h4 : d * a = a * (i / a) + a := by
        rw [← q, Nat.mul_comm (i / a + 1) a, Nat.mul_succ]
      have h5 : i + a = i % a + d * a := by omega
      rw [h5, Nat.add_mod_right, Nat.mod_eq_of_lt (a := i % a) (b := d * a) (by omega)]
    have hLn : L ≤ d * L := Nat.le_mul_of_pos_left L (q ▸ Nat.succ_pos _)
    have h6 : i % a + i / a * L + L = i % a + d * L := by
      rw [Nat.add_assoc, ← Nat.succ_mul, Nat.succ_eq_add_one, q]
    rw [e, Nat.mod_mod, Nat.div_eq_of_lt hr, Nat.zero_mul, Nat.add_zero, h6, Nat.add_mod_right,
      Nat.mod_eq_of_lt (a := i % a) (b := d * L) (by omega)]

theorem symHome_shift (n k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) (i : Fin k) :
    symHome n k hk hkn (shift k (k / n.gcd k) i) =
      shift n (n / n.gcd k) (symHome n k hk hkn i) := by
  obtain ⟨-, hn, hk', ha, haL⟩ := arcs n k hk hkn
  have h := arc_shift (d := n.gcd k) ha haL (i := i.val) (i.isLt.trans_eq hk')
  rw [← hn, ← hk'] at h
  apply Fin.ext
  rw [symHome_val]
  show _ = ((symHome n k hk hkn i).val + n / n.gcd k) % n
  rw [symHome_val]
  exact h

/-- The rotation of the symmetric instance by one arc. -/
theorem symInst_rotation (n k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) (hg : 1 < n.gcd k) :
    Rotation (symInst n k hk hkn hg).G (symInst n k hk hkn hg).home (shift n (n / n.gcd k))
      (shift k (k / n.gcd k)) (n.gcd k) := by
  obtain ⟨hd, hn, hk', ha, haL⟩ := arcs n k hk hkn
  refine ⟨fun _ => rfl, ?_, symHome_shift n k hk hkn, shift_injective _ _,
    Finite.injective_iff_bijective.mp (shift_injective _ _), shift_period hk',
    shift_free hn (ha.trans_le haL)⟩
  intro v p
  show ringPort n (shift n (n / n.gcd k) v) p =
    (ringPort n v p).map fun e => (shift n (n / n.gcd k) e.1, e.2)
  have comm : ∀ x : ℕ, ((v.val + n / n.gcd k) % n + x) % n =
      ((v.val + x) % n + n / n.gcd k) % n := by
    intro x
    rw [Nat.mod_add_mod, Nat.mod_add_mod, Nat.add_right_comm]
  unfold ringPort
  split_ifs <;> simp [shift, comm]

/-- **The lockstep schedule** (ours; the paper names no execution): the `d = gcd(n, k)` agents of
one class act one after the other, class after class. -/
def lockstep (n k : ℕ) (hk : 1 ≤ k) (t : ℕ) : Fin k :=
  ⟨(t / n.gcd k % (k / n.gcd k) + t % n.gcd k * (k / n.gcd k)) % k, Nat.mod_lt _ hk⟩

/-- The event `d (a t + i % a) + i / a` of the lockstep schedule belongs to the agent `i`. -/
theorem lockstep_hit {d a i : ℕ} (hd : 0 < d) (ha : 0 < a) (hi : i < d * a) (t : ℕ) :
    (d * (a * t + i % a) + i / a) / d % a + (d * (a * t + i % a) + i / a) % d * a = i := by
  have h1 : i / a < d := (Nat.div_lt_iff_lt_mul ha).2 hi
  rw [Nat.mul_add_div hd, Nat.div_eq_of_lt h1, Nat.add_zero, Nat.mul_add_mod, Nat.mul_add_mod,
    Nat.mod_mod, Nat.mod_eq_of_lt h1, Nat.mul_comm, Nat.mod_add_div]

/-- The lockstep schedule is fair. -/
theorem lockstep_fair (n k : ℕ) (hk : 1 ≤ k) : Fair (lockstep n k hk) := by
  intro i t
  obtain ⟨hd, hk', ha⟩ : 0 < n.gcd k ∧ k = n.gcd k * (k / n.gcd k) ∧ 0 < k / n.gcd k :=
    ⟨Nat.gcd_pos_of_pos_right n hk, (Nat.mul_div_cancel' (Nat.gcd_dvd_right n k)).symm,
      Nat.div_pos (Nat.gcd_le_right n hk) (Nat.gcd_pos_of_pos_right n hk)⟩
  refine ⟨n.gcd k * (k / n.gcd k * t + i.val % (k / n.gcd k)) + i.val / (k / n.gcd k), ?_, ?_⟩
  · exact (Nat.le_mul_of_pos_left t ha).trans <| (Nat.le_add_right _ _).trans <|
      (Nat.le_mul_of_pos_left _ hd).trans (Nat.le_add_right _ _)
  · apply Fin.ext
    have h := lockstep_hit hd ha (i.isLt.trans_eq hk') t
    exact (congrArg (· % k) h).trans (Nat.mod_eq_of_lt i.isLt)

/-- The blocks of the lockstep schedule. -/
theorem lockstep_block (n k : ℕ) (hk : 1 ≤ k) (b r : ℕ) (hr : r < n.gcd k) :
    lockstep n k hk (n.gcd k * b + r) =
      (shift k (k / n.gcd k))^[r] (lockstep n k hk (n.gcd k * b)) := by
  have hd : 0 < n.gcd k := by omega
  apply Fin.ext
  rw [shift_iterate]
  show ((n.gcd k * b + r) / n.gcd k % (k / n.gcd k) + (n.gcd k * b + r) % n.gcd k *
      (k / n.gcd k)) % k = ((n.gcd k * b / n.gcd k % (k / n.gcd k) + n.gcd k * b % n.gcd k *
      (k / n.gcd k)) % k + r * (k / n.gcd k)) % k
  rw [Nat.mul_add_div hd, Nat.div_eq_of_lt hr, Nat.add_zero, Nat.mul_add_mod,
    Nat.mod_eq_of_lt hr, Nat.mul_div_cancel_left b hd, Nat.mul_mod_right, Nat.zero_mul,
    Nat.add_zero, Nat.mod_add_mod]

/-- **No protocol solves the symmetric instance** ([Das2007Map] Lemma 2.2, p. 38): under the
lockstep schedule no finished configuration is reached. -/
theorem symInst_unsolvable (n k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) (hg : 1 < n.gcd k)
    (P : Protocol) : ¬ SolvesP (symInst n k hk hkn hg).G (symInst n k hk hkn hg).home P := by
  intro h
  obtain ⟨T, hT⟩ := h (lockstep n k hk) (lockstep_fair n k hk)
  exact (symInst_rotation n k hk hkn hg).never_finished hg hk P (lockstep n k hk)
    (lockstep_block n k hk) T hT

/-! ## The rows -/

/-- **[Das2007Map] Lemma 2.2 (p. 38) at the model**: for all `1 ≤ k ≤ n` with `gcd(n, k) > 1` there
is an instance with `n` nodes and `k` agents that no algorithm solves. -/
theorem Das2007Map_lb_team_0_at_model :
    Claims.map_construction.obligation_lb_Das2007Map_team_0 model_team model_team_assumptions := by
  intro n k hk hkn hg
  refine ⟨symInst n k hk hkn hg, rfl, rfl, ⟨stopAlgo .both, _, trivial, rfl⟩, ?_⟩
  refine QuestionOn.of_forall fun alg _ => ⟨symInst n k hk hkn hg, trivial, rfl, ?_⟩
  exact symInst_unsolvable n k hk hkn hg _

/-- The upper-bound row `_0` (MERGE-TREE) is **false at `model_team`**, which admits instances with
`gcd(n, k) > 1`; it belongs at `model_team_coprime`. -/
theorem team_0_false_at_model_team :
    ¬ Claims.map_construction.obligation_Das2007Map_team_0 model_team model_team_assumptions := by
  rintro ⟨alg, C, -, -, -, -, hall⟩
  exact symInst_unsolvable 2 2 (by decide) (by decide) (by decide) _
    (hall (symInst 2 2 (by decide) (by decide) (by decide)) ⟨trivial, trivial⟩)

/-- The upper-bound row `_1` (Explore-&-Capture) is **false at `model_team`**, for the same
reason. -/
theorem team_1_false_at_model_team :
    ¬ Claims.map_construction.obligation_Das2007Map_team_1 model_team model_team_assumptions := by
  rintro ⟨alg, C, -, -, -, -, hall⟩
  exact symInst_unsolvable 2 2 (by decide) (by decide) (by decide) _
    (hall (symInst 2 2 (by decide) (by decide) (by decide)) ⟨trivial, trivial⟩)

/-! ## Sanity: a solver and a failing algorithm -/

/-- One agent on the two-node ring (`gcd(2, 1) = 1`). -/
def pairOne : Inst where
  n := 2
  G := ring 2 le_rfl
  k := 1
  hk := Nat.one_pos
  home := fun _ => 0
  home_inj := fun a b _ => Subsingleton.elim a b

/-- The map of the two-node ring, with the homebase `0`. -/
def pairMap : LabelledMap :=
  ⟨{0, 1}, fun _ => 1, fun a p => if p = 0 then some ((a + 1) % 2, 0) else none, 0⟩

/-- The algorithm that terminates at once with `pairMap`. -/
def pairAlgo : Algo .both := ⟨fun _ _ => ⟨0, fun s v => (s, v.board, .stop pairMap)⟩, trivial⟩

/-- **A solved instance on the ring**: one agent on two nodes. -/
theorem pairOne_solved : SolvesAt pairAlgo pairOne := by
  intro σ _
  refine ⟨1, fun _ => pairMap, ?_, ?_⟩
  · intro i
    have hi : σ 0 = i := by
      apply Fin.ext
      have h1 := (σ 0).isLt
      have h2 := i.isLt
      change _ < 1 at h1 h2
      omega
    simp [run, step, init, actStep, afterAct, hi, protoOf, pairAlgo]
  · refine ⟨fun v => v.val, Fin.val_injective, fun i => ⟨?_, ?_, ?_, ?_⟩⟩
    · show pairMap.nodes = Finset.univ.image (fun v : Fin 2 => (v : ℕ))
      decide
    · intro v
      rfl
    · intro v p
      show (if p = 0 then some ((v.val + 1) % 2, 0) else none) =
        (ringPort 2 v p).map fun e => (e.1.val, e.2)
      unfold ringPort
      by_cases hp : p = 0 <;> simp [hp]
    · rfl

/-- **A failing algorithm**: stopping at once does not solve two agents on two nodes. -/
theorem stopAlgo_fails (kn : Knowledge) :
    ¬ SolvesAt (stopAlgo kn) (symInst 2 2 (by decide) (by decide) (by decide)) :=
  symInst_unsolvable 2 2 _ _ _ _

end MobilityMatters.Survey.MapConstruction

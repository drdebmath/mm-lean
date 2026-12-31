module

public import MobilityMatters.Techniques.GraphDFS.GroupDFS
public import MobilityMatters.Techniques.GraphWalks.UniformRotorRun

@[expose] public section

/-!
# The group DFS disperses a rooted team: the abstract run

`GroupDFS.Run` is a **synchronous** run of the rule `GroupDFS.rule` on a port-labelled graph:
positions, memories, every agent active in every round, the memories of the co-located agents,
unique labels, all agents on one node (the root) at the start, and a connected graph (the
bound `k ≤ n` is a hypothesis of `reach`, not a field: with `k > n` the run ends with every
node holding a settled agent, `reach_or_full`).

The proof follows the depth-first traversal at the rounds at which the group stands, as
explore agents, on the node the traversal is at (`EInv`, the invariant of those rounds).  Its
ghost data:

* the **stack** `g :: rest` of the traversal, from the current node `g` down to the root, each
  node linked to the next by its parent port (`Stk`, `Link`);
* the **parent port** `par v` of every settled node (`none` at the root);
* the **scan count** `c v` of every node: the number of ports of `v` the group has probed (the
  ports of index `1, …, c v` after the parent port, `idx`).

One step of the traversal (`einv_step`) takes one round (backtrack) or two (probe and come back,
or probe and settle), and increases the total scan count `∑ c` by exactly one; the total scan
count is at most `∑ deg` (`EInv.cle`).  A scan of the root cannot end while the group is not
empty while some node has no settled agent (`root_lt`): the settled nodes would then be closed
under adjacency, so (connected graph) every node would hold a settled agent.  So after at most
`2 B + 3` rounds, whenever `B` bounds the total scan count of every invariant round, the group
is empty or every node holds a settled agent (`reach_or_full`, 6 Nov 2026: no bound on the
team).  With `k ≤ n` the second case is impossible (`EInv.free_of_le`: a group agent besides
`n` settled agents makes `k > n`), so the group is empty (`reach`); from then on every agent is
settled, on its own node, for ever.
-/

namespace MobilityMatters.Survey.Dispersion.GroupDFS

open Classical
open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Survey.Dispersion.UniformRotor (moveTo PAdj)

/-! ## Ports -/

/-- Going back through the arrival port leads back through the port one came by. -/
theorem rev_rev {n D : ℕ} (G : PortGraph (Fin n) D) (v : Fin n) (p : Fin D)
    (hp : p.val < G.degree v) : G.rev (G.nbr v p) (G.rev v p) = p := by
  by_contra hne
  have h1 := G.rev_valid v p hp
  have h2 := G.rev_valid (G.nbr v p) (G.rev v p) h1
  have h3 := G.rev_spec (G.nbr v p) (G.rev v p) h1
  rw [G.rev_spec v p hp] at h2 h3
  exact G.nbr_inj v _ _ h2 hp hne h3

/-- The index of the `i`-th port a scan probes at a node of degree `deg` with parent port
`par`: the ports after the parent port, cyclically (at the root, the ports `0, 1, …`). -/
def idx {D : ℕ} (par : Option (Fin D)) (deg i : ℕ) : ℕ :=
  match par with
  | none => (i + deg - 1) % deg
  | some b => (b.val + i) % deg

@[simp] theorem idx_none {D : ℕ} (deg i : ℕ) :
    idx (none : Option (Fin D)) deg i = (i + deg - 1) % deg := rfl

@[simp] theorem idx_some {D : ℕ} (b : Fin D) (deg i : ℕ) :
    idx (some b) deg i = (b.val + i) % deg := rfl

/-- A scan index is a valid port number: for a node of positive degree `deg`, `idx par deg i < deg`, for every parent port `par` (or none) and every `i`. -/
theorem idx_lt {D : ℕ} (par : Option (Fin D)) {deg : ℕ} (i : ℕ) (h : 0 < deg) :
    idx par deg i < deg := by
  cases par <;> exact Nat.mod_lt _ h

/-- The `deg`-th port after the parent port is the parent port. -/
theorem idx_some_deg {D : ℕ} (b : Fin D) {deg : ℕ} (hb : b.val < deg) :
    idx (some b) deg deg = b.val := by
  simp [idx, Nat.mod_eq_of_lt hb]

/-- The scan reaches the parent port exactly after `deg - 1` ports. -/
theorem idx_some_eq_iff {D : ℕ} (b : Fin D) {deg c : ℕ} (hb : b.val < deg) (hc : c < deg) :
    idx (some b) deg (c + 1) = b.val ↔ c + 1 = deg := by
  rw [idx_some]
  constructor
  · intro h
    by_contra hne
    have hlt : c + 1 < deg := by omega
    by_cases h2 : b.val + (c + 1) < deg
    · rw [Nat.mod_eq_of_lt h2] at h; omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h; omega
  · intro h; rw [h]; simp [Nat.mod_eq_of_lt hb]

/-- Every port of a node with a parent port is the parent port or one of the ports
`1, …, deg - 1` after it. -/
theorem idx_some_cover {D : ℕ} (b : Fin D) {deg : ℕ} (hb : b.val < deg) (x : ℕ) (hx : x < deg) :
    x = b.val ∨ ∃ i, 1 ≤ i ∧ i < deg ∧ idx (some b) deg i = x := by
  by_cases h : x = b.val
  · exact Or.inl h
  · right
    refine ⟨(x + deg - b.val) % deg, ?_, Nat.mod_lt _ (by omega), ?_⟩
    · by_contra h0
      have h0' : (x + deg - b.val) % deg = 0 := by omega
      by_cases h3 : x + deg - b.val < deg
      · rw [Nat.mod_eq_of_lt h3] at h0'; omega
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h0'; omega
    · rw [idx_some, Nat.add_mod_mod]
      have : b.val + (x + deg - b.val) = x + deg := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hx]

/-- Every port of the root is one of the ports `1, …, deg` of the scan. -/
theorem idx_none_cover {D : ℕ} {deg : ℕ} (x : ℕ) (hx : x < deg) :
    idx (none : Option (Fin D)) deg (x + 1) = x := by
  rw [idx_none]
  have : x + 1 + deg - 1 = x + deg := by omega
  rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hx]

/-- The ports `1, …, deg` of a scan are distinct. -/
theorem idx_inj {D : ℕ} (par : Option (Fin D)) {deg i j : ℕ} (hpar : ∀ b, par = some b → b.val < deg)
    (hi1 : 1 ≤ i) (hi : i ≤ deg) (hj1 : 1 ≤ j) (hj : j ≤ deg)
    (h : idx par deg i = idx par deg j) : i = j := by
  cases par with
  | none =>
    simp only [idx_none] at h
    rw [Nat.mod_eq_sub_mod (show deg ≤ i + deg - 1 by omega),
      Nat.mod_eq_of_lt (show i + deg - 1 - deg < deg by omega),
      Nat.mod_eq_sub_mod (show deg ≤ j + deg - 1 by omega),
      Nat.mod_eq_of_lt (show j + deg - 1 - deg < deg by omega)] at h
    omega
  | some b =>
    have hb := hpar b rfl
    simp only [idx_some] at h
    by_cases hi' : b.val + i < deg <;> by_cases hj' : b.val + j < deg
    · rw [Nat.mod_eq_of_lt hi', Nat.mod_eq_of_lt hj'] at h; omega
    · rw [Nat.mod_eq_of_lt hi', Nat.mod_eq_sub_mod (by omega),
        Nat.mod_eq_of_lt (show b.val + j - deg < deg by omega)] at h; omega
    · rw [Nat.mod_eq_of_lt hj', Nat.mod_eq_sub_mod (by omega),
        Nat.mod_eq_of_lt (show b.val + i - deg < deg by omega)] at h; omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (show b.val + i - deg < deg by omega),
        Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (show b.val + j - deg < deg by omega)] at h
      omega

/-! ## The run -/

/-- **A synchronous run of the rule** from a rooted start. -/
structure Run (n D k : ℕ) where
  G : PortGraph (Fin n) D
  pos : ℕ → Fin k → Fin n
  lt : ℕ → Fin k → Mem D
  O : ℕ → Fin k → Multiset (Mem D)
  hO : ∀ t i m, m ∈ O t i ↔ ∃ a, a ≠ i ∧ pos t a = pos t i ∧ lt t a = m
  hstep : ∀ t i,
    pos (t + 1) i = moveTo G (pos t i)
      (rule D (G.degree (pos t i)) (G.rev (pos t i)) (lt t i) (O t i)).2 ∧
    lt (t + 1) i = (rule D (G.degree (pos t i)) (G.rev (pos t i)) (lt t i) (O t i)).1
  lab : Fin k → ℕ
  hlab : Function.Injective lab
  hlab0 : ∀ i, (lt 0 i).label = some (lab i)
  hinit : ∀ i, role (lt 0 i) = .probe ∧ ent (lt 0 i) = none
  root : Fin n
  hroot : ∀ i, pos 0 i = root
  hk : 0 < k
  hconn : ∀ u v, Relation.ReflTransGen (PAdj G) u v

namespace Run

variable {n D k : ℕ} (R : Run n D k)

/-! ## Labels, the co-located agents, the settled agents -/

/-- The label of an agent never changes: at every round `t`, the memory of agent `i` carries the label `some (R.lab i)`. Proved by induction on `t`, since the rule preserves the label (`rule_label`). -/
theorem label_eq (t : ℕ) (i : Fin k) : (R.lt t i).label = some (R.lab i) := by
  induction t with
  | zero => exact R.hlab0 i
  | succ t ih => rw [(R.hstep t i).2, rule_label, ih]

/-- The comparison key of the memory of agent `i` at round `t` is its label `R.lab i`, by `label_eq`. -/
theorem key_eq (t : ℕ) (i : Fin k) : key (R.lt t i) = R.lab i := by
  simp [key, R.label_eq]

/-- A property `P` holds for every memory observed by agent `i` at round `t` (the multiset `R.O t i`) exactly when it holds for the memory of every other agent `a ≠ i` standing on the same node as `i` at round `t`. -/
theorem forall_O {t : ℕ} {i : Fin k} {P : Mem D → Prop} :
    (∀ m ∈ R.O t i, P m) ↔ ∀ a, a ≠ i → R.pos t a = R.pos t i → P (R.lt t a) := by
  constructor
  · intro h a ha hp
    exact h _ ((R.hO t i _).2 ⟨a, ha, hp, rfl⟩)
  · intro h m hm
    obtain ⟨a, ha, hp, rfl⟩ := (R.hO t i m).1 hm
    exact h a ha hp

/-- The agent is settled. -/
def IsSet (t : ℕ) (a : Fin k) : Prop := role (R.lt t a) = .settled

/-- The node holds a settled agent. -/
def Occ (t : ℕ) (v : Fin n) : Prop := ∃ a, R.pos t a = v ∧ R.IsSet t a

/-- A settled agent does not act: if agent `a` is settled at round `t`, then at round `t + 1` it has the same position and the same memory. -/
theorem settled_step {t : ℕ} {a : Fin k} (h : R.IsSet t a) :
    R.pos (t + 1) a = R.pos t a ∧ R.lt (t + 1) a = R.lt t a := by
  obtain ⟨hp, hl⟩ := R.hstep t a
  rw [rule_settled h] at hp hl
  exact ⟨hp, hl⟩

/-- A settled agent stays settled for ever: if agent `a` is settled at round `t`, then for every round `s ≥ t` it is settled, at the same position and with the same memory as at round `t`. -/
theorem settled_le {t : ℕ} {a : Fin k} (h : R.IsSet t a) :
    ∀ s, t ≤ s → R.IsSet s a ∧ R.pos s a = R.pos t a ∧ R.lt s a = R.lt t a := by
  intro s hs
  induction s, hs using Nat.le_induction with
  | base => exact ⟨h, rfl, rfl⟩
  | succ s _ ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    obtain ⟨h4, h5⟩ := R.settled_step h1
    refine ⟨?_, h4.trans h2, h5.trans h3⟩
    unfold IsSet; rw [h5]; exact h1

/-- Occupied nodes stay occupied: if node `v` holds a settled agent at round `t`, it holds one at every later round `s ≥ t`. -/
theorem occ_le {t s : ℕ} (hts : t ≤ s) {v : Fin n} (h : R.Occ t v) : R.Occ s v := by
  obtain ⟨a, hp, ha⟩ := h
  obtain ⟨h1, h2, -⟩ := R.settled_le ha s hts
  exact ⟨a, h2.trans hp, h1⟩

/-! ## The register always holds a port of the node -/

/-- **The register of an agent is a port of its node.** -/
theorem ent_valid : ∀ t i q, ent (R.lt t i) = some q → q.val < R.G.degree (R.pos t i) := by
  intro t
  induction t with
  | zero => intro i q h; rw [(R.hinit i).2] at h; cases h
  | succ t ih =>
    intro i q hq
    obtain ⟨hp, hl⟩ := R.hstep t i
    rcases rule_cases D (R.G.degree (R.pos t i)) (R.G.rev (R.pos t i)) (R.lt t i) (R.O t i) with
      h | ⟨-, -, -, h⟩ | ⟨-, -, -, h⟩ | ⟨x, q', -, -, hq', h⟩ | ⟨par, p, -, -, -, hpd, h⟩
    · rw [h] at hp hl; rw [hl] at hq; rw [hp]; exact ih i q hq
    · rw [h] at hp hl; rw [hl] at hq; rw [hp]; exact ih i q hq
    · rw [h] at hp hl; rw [hl] at hq; rw [hp]; exact ih i q hq
    · rw [h] at hp hl; rw [hl] at hq
      simp only [ent_mk, Option.some.injEq] at hq
      rw [hp, ← hq]
      exact R.G.rev_valid _ _ (ih i q' hq')
    · rw [h] at hp hl; rw [hl] at hq
      simp only [ent_mk, Option.some.injEq] at hq
      rw [hp, ← hq]
      exact R.G.rev_valid _ _ hpd

/-! ## The stack of the traversal -/

/-- The node `y` is the child of `x` on the stack: the parent port of `y` leads to `x`, and the
port of `x` it is reached by is the port the scan of `x` is at. -/
def Link (par : Fin n → Option (Fin D)) (c : Fin n → ℕ) (y x : Fin n) : Prop :=
  ∃ b : Fin D, par y = some b ∧ b.val < R.G.degree y ∧ R.G.nbr y b = x ∧
    (R.G.rev y b).val = idx (par x) (R.G.degree x) (c x) ∧ 1 ≤ c x

/-- The stack: each node is linked to the next, and the last node is the root. -/
def Stk (par : Fin n → Option (Fin D)) (c : Fin n → ℕ) : List (Fin n) → Prop
  | [] => False
  | [x] => x = R.root
  | y :: x :: rest => R.Link par c y x ∧ Stk par c (x :: rest)

/-- Every stack contains the root: if `L` satisfies `Stk par c L`, then `R.root ∈ L` (the last node of a stack is the root). -/
theorem stk_root_mem {par : Fin n → Option (Fin D)} {c : Fin n → ℕ} :
    ∀ L : List (Fin n), R.Stk par c L → R.root ∈ L
  | [], h => h.elim
  | [x], h => by simp [Stk] at h; simp [h]
  | y :: x :: rest, h => List.mem_cons_of_mem _ (stk_root_mem (x :: rest) h.2)

/-- The stack predicate depends only on the data it reads: if `L` is a stack for `par` and `c`, and `par'` agrees with `par` on every node of `L` and `c'` agrees with `c` on every node of `L` except the first (`L.tail`), then `L` is a stack for `par'` and `c'`. -/
theorem stk_congr {par par' : Fin n → Option (Fin D)} {c c' : Fin n → ℕ} :
    ∀ L : List (Fin n), R.Stk par c L → (∀ v ∈ L, par' v = par v) →
      (∀ v ∈ L.tail, c' v = c v) → R.Stk par' c' L
  | [], h, _, _ => h.elim
  | [x], h, _, _ => h
  | y :: x :: rest, h, hp, hc => by
    obtain ⟨⟨b, hb, hbd, hn, hr, h1⟩, h2⟩ := h
    refine ⟨⟨b, ?_, hbd, hn, ?_, ?_⟩, stk_congr (x :: rest) h2 ?_ ?_⟩
    · rw [hp y (by simp)]; exact hb
    · rw [hp x (by simp), hc x (by simp)]; exact hr
    · rw [hc x (by simp)]; exact h1
    · intro v hv; exact hp v (List.mem_cons_of_mem _ hv)
    · intro v hv; exact hc v (List.mem_cons_of_mem _ hv)

/-! ## The invariant of the rounds at which the group explores -/

/-- **The invariant**: the group (every agent that is not settled) stands on `g`, as explore
agents with register `e`; the settled agents are on pairwise distinct nodes, with the parent
ports `par`; the stack `g :: rest` is a chain of parent links down to the root; the scan
counts `c` are within the degrees, below the degree on the stack (but at the root), equal to
the degree off the stack, zero on the nodes without a settled agent; the ports probed so far,
and the parent ports, lead to settled nodes; the settled nodes are connected to the root
through settled nodes. -/
structure EInv (t : ℕ) (g : Fin n) (e : Option (Fin D)) (rest : List (Fin n))
    (c : Fin n → ℕ) (par : Fin n → Option (Fin D)) : Prop where
  grp : ∀ a, ¬ R.IsSet t a →
    R.pos t a = g ∧ role (R.lt t a) = .explore ∧ ent (R.lt t a) = e
  grpNe : ∃ a, ¬ R.IsSet t a
  uniq : ∀ a b, R.IsSet t a → R.IsSet t b → R.pos t a = R.pos t b → a = b
  parEq : ∀ a, R.IsSet t a → ent (R.lt t a) = par (R.pos t a)
  parRoot : par R.root = none
  parSome : ∀ v, R.Occ t v → v ≠ R.root → ∃ b : Fin D, par v = some b ∧ b.val < R.G.degree v
  stk : R.Stk par c (g :: rest)
  nodup : (g :: rest).Nodup
  occL : ∀ v ∈ g :: rest, R.Occ t v
  eVal : (e = none ∧ g = R.root ∧ c g = 0) ∨
    (∃ x : Fin D, e = some x ∧ x.val = idx (par g) (R.G.degree g) (c g) ∧
      (par g = none → 1 ≤ c g))
  cle : ∀ v, c v ≤ R.G.degree v
  cStack : ∀ v ∈ g :: rest, v ≠ R.root → c v < R.G.degree v
  cFin : ∀ v, R.Occ t v → v ∉ g :: rest → c v = R.G.degree v
  cZero : ∀ v, ¬ R.Occ t v → c v = 0
  clos : ∀ v, R.Occ t v → ∀ i, 1 ≤ i → i ≤ c v → ∀ p : Fin D,
    p.val = idx (par v) (R.G.degree v) i → R.Occ t (R.G.nbr v p)
  closPar : ∀ v (b : Fin D), R.Occ t v → par v = some b → R.Occ t (R.G.nbr v b)
  conn : ∀ v, R.Occ t v →
    Relation.ReflTransGen (fun x y => R.Occ t x ∧ R.Occ t y ∧ PAdj R.G x y) R.root v

variable {R}

/-- **The scan of the root does not end while the group is not empty**: otherwise the settled
nodes are closed under adjacency, so every node holds a settled agent, and with a group agent
besides there are more agents than nodes. -/
theorem EInv.root_lt {t : ℕ} {g : Fin n} {e : Option (Fin D)} {rest : List (Fin n)}
    {c : Fin n → ℕ} {par : Fin n → Option (Fin D)} (hI : R.EInv t g e rest c par)
    (hroom : ∃ v, ¬ R.Occ t v) (hg : g = R.root) : c g < R.G.degree g := by
  by_contra hlt
  have hcg : c g = R.G.degree g := le_antisymm (hI.cle g) (by omega)
  -- the stack is the root alone
  have hrest : rest = [] := by
    cases rest with
    | nil => rfl
    | cons x rest' =>
      exfalso
      have hm := R.stk_root_mem (x :: rest') hI.stk.2
      rw [← hg] at hm
      exact (List.nodup_cons.1 hI.nodup).1 hm
  -- the settled nodes are closed under adjacency
  have hclosed : ∀ v, R.Occ t v → ∀ p : Fin D, p.val < R.G.degree v → R.Occ t (R.G.nbr v p) := by
    intro v hv p hp
    by_cases hvr : v = R.root
    · subst hvr
      have hpar : par R.root = none := hI.parRoot
      refine hI.clos R.root hv (p.val + 1) (by omega) ?_ p ?_
      · rw [← hg, hcg, hg]; omega
      · rw [hpar, idx_none_cover _ hp]
    · have hvL : v ∉ g :: rest := by
        rw [hrest, hg]; simpa using hvr
      have hcv := hI.cFin v hv hvL
      obtain ⟨b, hb, hbd⟩ := hI.parSome v hv hvr
      rcases idx_some_cover b hbd p.val hp with h | ⟨i, hi1, hi, hix⟩
      · have : p = b := Fin.ext h
        rw [this]; exact hI.closPar v b hv hb
      · exact hI.clos v hv i hi1 (by omega) p (by rw [hb, hix])
  have hall : ∀ v, R.Occ t v := by
    intro v
    have hr : R.Occ t R.root := hI.occL R.root (by rw [hg]; simp)
    induction R.hconn R.root v with
    | refl => exact hr
    | tail _ hst ih =>
      obtain ⟨p, hp, rfl⟩ := hst
      exact hclosed _ ih p hp
  obtain ⟨v, hv⟩ := hroom
  exact hv (hall v)

/-- **With `k ≤ n`, an invariant round leaves a node without a settled agent**: the settled
agents are on pairwise distinct nodes and a group agent is not settled. -/
theorem EInv.free_of_le {t : ℕ} {g : Fin n} {e : Option (Fin D)} {rest : List (Fin n)}
    {c : Fin n → ℕ} {par : Fin n → Option (Fin D)} (hI : R.EInv t g e rest c par)
    (hkn : k ≤ n) : ∃ v, ¬ R.Occ t v := by
  by_contra hcon
  have hall : ∀ v, R.Occ t v := fun v => by
    by_contra hv; exact hcon ⟨v, hv⟩
  -- counting
  obtain ⟨a0, ha0⟩ := hI.grpNe
  have hex : ∀ v, ∃ a, R.pos t a = v ∧ R.IsSet t a := hall
  let f : Fin n → Fin k := fun v => Classical.choose (hex v)
  have hf : ∀ v, R.pos t (f v) = v ∧ R.IsSet t (f v) := fun v => Classical.choose_spec (hex v)
  have hinj : Function.Injective f := by
    intro u v huv
    rw [← (hf u).1, ← (hf v).1, huv]
  have hsub : Finset.univ.image f ⊆ Finset.univ.erase a0 := by
    intro a ha
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 ha
    refine Finset.mem_erase.2 ⟨?_, Finset.mem_univ _⟩
    intro h
    exact ha0 (h ▸ (hf v).2)
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hinj, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, Finset.card_univ, Fintype.card_fin, Fintype.card_fin] at hcard
  have := R.hk
  omega

/-! ## One step of the traversal -/

/-- The sum of the scan counts grows by one when one count does. -/
theorem sum_update_succ (c : Fin n → ℕ) (g : Fin n) :
    ∑ v, Function.update c g (c g + 1) v = ∑ v, c v + 1 := by
  rw [Finset.sum_update_of_mem (Finset.mem_univ g), Finset.sdiff_singleton_eq_erase,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ g)]
  ring

/-- **All agents settled, on pairwise distinct nodes.** -/
def Final (R : Run n D k) (t : ℕ) : Prop :=
  (∀ a, R.IsSet t a) ∧ ∀ a b, R.pos t a = R.pos t b → a = b

/-- The agent of smallest label among those of `P`. -/
theorem exists_min (R : Run n D k) (P : Fin k → Prop) (h : ∃ a, P a) :
    ∃ i0, P i0 ∧ ∀ a, P a → a ≠ i0 → R.lab i0 < R.lab a := by
  obtain ⟨i0, hi0, hmin⟩ := (Finset.univ.filter P).exists_min_image R.lab
    (by obtain ⟨a, ha⟩ := h; exact ⟨a, by simp [ha]⟩)
  refine ⟨i0, (Finset.mem_filter.1 hi0).2, fun a ha hne => lt_of_le_of_ne
    (hmin a (by simp [ha])) (fun heq => hne (R.hlab heq).symm)⟩

/-- **The settle round**: the group, as probe agents with register `x`, stands on a node `u`
without a settled agent; the agent of smallest label settles, the others become explore agents,
nobody moves. -/
theorem settle_round (R : Run n D k) {s : ℕ} {u : Fin n} {x : Option (Fin D)}
    (hgrp : ∀ a, ¬ R.IsSet s a → R.pos s a = u ∧ role (R.lt s a) = .probe ∧ ent (R.lt s a) = x)
    (hfree : ∀ a, R.IsSet s a → R.pos s a ≠ u)
    (hne : ∃ a, ¬ R.IsSet s a) :
    ∃ i0, ¬ R.IsSet s i0 ∧ R.pos (s + 1) i0 = u ∧
      R.lt (s + 1) i0 = GroupDFS.mk D .settled x (some (R.lab i0)) ∧
      ∀ a, ¬ R.IsSet s a → a ≠ i0 →
        R.pos (s + 1) a = u ∧ R.lt (s + 1) a = GroupDFS.mk D .explore x (some (R.lab a)) := by
  obtain ⟨i0, hi0, hmin⟩ := R.exists_min (fun a => ¬ R.IsSet s a) hne
  have hsp : ∀ a, ¬ R.IsSet s a → settledPar (R.O s a) = none := by
    intro a ha
    apply settledPar_none
    rintro ⟨m, hm, hms⟩
    obtain ⟨b, -, hpb, rfl⟩ := (R.hO s a m).1 hm
    exact hfree b hms (hpb.trans (hgrp a ha).1)
  have hkey : ∀ a, ¬ R.IsSet s a →
      ((∀ m ∈ R.O s a, key (R.lt s a) < key m) ↔ a = i0) := by
    intro a ha
    rw [R.forall_O]
    constructor
    · intro h
      by_contra hne
      have h1 := h i0 (Ne.symm hne) (by rw [(hgrp i0 hi0).1, (hgrp a ha).1])
      rw [R.key_eq, R.key_eq] at h1
      have h2 := hmin a ha hne
      omega
    · rintro rfl b hb hpb
      rw [R.key_eq, R.key_eq]
      have hbs : ¬ R.IsSet s b := fun hbs => hfree b hbs (hpb.trans (hgrp _ ha).1)
      exact hmin b hbs hb
  have hlab : ∀ a, (R.lt s a).label = some (R.lab a) := R.label_eq s
  refine ⟨i0, hi0, ?_, ?_, ?_⟩
  · obtain ⟨hp, -⟩ := R.hstep s i0
    rw [rule_probe_settle (hgrp i0 hi0).2.1 (hsp i0 hi0) ((hkey i0 hi0).2 rfl)] at hp
    exact hp.trans (hgrp i0 hi0).1
  · obtain ⟨-, hl⟩ := R.hstep s i0
    rw [rule_probe_settle (hgrp i0 hi0).2.1 (hsp i0 hi0) ((hkey i0 hi0).2 rfl)] at hl
    rw [hl, (hgrp i0 hi0).2.2, hlab]
  · intro a ha hai
    have hn : ¬ ∀ m ∈ R.O s a, key (R.lt s a) < key m := fun h => hai ((hkey a ha).1 h)
    obtain ⟨hp, hl⟩ := R.hstep s a
    rw [rule_probe_wait (hgrp a ha).2.1 (hsp a ha) hn] at hp hl
    exact ⟨hp.trans (hgrp a ha).1, by rw [hl, (hgrp a ha).2.2, hlab]⟩

section step
variable {t : ℕ} {g : Fin n} {e : Option (Fin D)} {rest : List (Fin n)}
  {c : Fin n → ℕ} {par : Fin n → Option (Fin D)}

/-- At an invariant round the node `g` the group stands on holds a settled agent (`g` is on the stack). -/
theorem EInv.occG (hI : R.EInv t g e rest c par) : R.Occ t g := hI.occL g (by simp)

/-- At an invariant round the root holds a settled agent (the root is on the stack, `stk_root_mem`). -/
theorem EInv.occRoot (hI : R.EInv t g e rest c par) : R.Occ t R.root :=
  hI.occL _ (R.stk_root_mem _ hI.stk)

/-- The parent port a group agent reads off the co-located agents. -/
theorem EInv.sp (hI : R.EInv t g e rest c par) {a : Fin k} (ha : ¬ R.IsSet t a) :
    settledPar (R.O t a) = some (par g) := by
  obtain ⟨hpa, -, -⟩ := hI.grp a ha
  obtain ⟨s, hs, hsS⟩ := hI.occG
  apply settledPar_some
  · refine ⟨R.lt t s, (R.hO t a _).2 ⟨s, ?_, by rw [hs, hpa], rfl⟩, hsS⟩
    rintro rfl; exact ha hsS
  · intro m hm hms
    obtain ⟨b, -, hpb, rfl⟩ := (R.hO t a m).1 hm
    rw [hI.parEq b hms, hpb, hpa]

/-- At an invariant round with a node without a settled agent, the scan of the current node `g` is not over: `c g < degree g`. At the root this is `EInv.root_lt`; elsewhere it is the invariant `cStack`. -/
theorem EInv.c_lt (hI : R.EInv t g e rest c par)
    (hroom : ∃ v, ¬ R.Occ t v) : c g < R.G.degree g := by
  by_cases hg : g = R.root
  · exact hI.root_lt hroom hg
  · exact hI.cStack g (by simp) hg

/-- The port a group agent takes next, `nextIdx (degree g) e` computed from its register `e`, is the next port of the scan of `g`: `idx (par g) (degree g) (c g + 1)`. Both cases of the register (`eVal`), the initial `none` at the root and a port `x` of the scan, are handled. -/
theorem EInv.next (hI : R.EInv t g e rest c par) :
    nextIdx (R.G.degree g) e = idx (par g) (R.G.degree g) (c g + 1) := by
  rcases hI.eVal with ⟨rfl, hg, hc⟩ | ⟨x, rfl, hx, h1⟩
  · have hp : par g = none := by rw [hg]; exact hI.parRoot
    rw [hp, hc, idx_none]
    show 0 = _
    rw [show 0 + 1 + R.G.degree g - 1 = R.G.degree g by omega, Nat.mod_self]
  · show (x.val + 1) % R.G.degree g = _
    rw [hx]
    cases hp : par g with
    | none =>
      have := h1 hp
      rw [idx_none, idx_none, Nat.mod_add_mod]
      congr 1; omega
    | some b =>
      rw [idx_some, idx_some, Nat.mod_add_mod, add_assoc]

/-- **The move of a group agent** at an invariant round: it leaves through the next port `p` of
the scan, as an explore agent when `p` is the parent port and as a probe otherwise. -/
theorem EInv.move (hI : R.EInv t g e rest c par) (hroom : ∃ v, ¬ R.Occ t v) {p : Fin D}
    (hp : p.val = idx (par g) (R.G.degree g) (c g + 1)) {a : Fin k} (ha : ¬ R.IsSet t a) :
    R.pos (t + 1) a = R.G.nbr g p ∧
    R.lt (t + 1) a = GroupDFS.mk D (if par g = some p then .explore else .probe)
      (some (R.G.rev g p)) (some (R.lab a)) := by
  obtain ⟨hpa, hr, he⟩ := hI.grp a ha
  have hpd : p.val < R.G.degree (R.pos t a) := by
    rw [hpa, hp]; exact idx_lt _ _ (by have := (hI.c_lt hroom); omega)
  have hrule := rule_explore (D := D) (deg := R.G.degree (R.pos t a))
    (arr := R.G.rev (R.pos t a)) (O := R.O t a) hr (hI.sp ha)
    (by rw [hpa, he, hI.next, hp]) hpd
  obtain ⟨h1, h2⟩ := R.hstep t a
  rw [hrule] at h1 h2
  rw [hpa] at h1 h2
  exact ⟨h1, by rw [h2, R.label_eq]⟩

/-- If some node has no settled agent, the next port `p` of the scan of `g` (`p.val = idx (par g) (degree g) (c g + 1)`) is a port of `g`: `p.val < degree g`. -/
theorem EInv.port_lt (hI : R.EInv t g e rest c par) (hroom : ∃ v, ¬ R.Occ t v) {p : Fin D}
    (hp : p.val = idx (par g) (R.G.degree g) (c g + 1)) : p.val < R.G.degree g := by
  rw [hp]; exact idx_lt _ _ (by have := (hI.c_lt hroom); omega)

/-- After an invariant round, the settled agents are those of the round before, unmoved. -/
theorem EInv.set_succ (hI : R.EInv t g e rest c par) (hroom : ∃ v, ¬ R.Occ t v) {p : Fin D}
    (hp : p.val = idx (par g) (R.G.degree g) (c g + 1)) (a : Fin k) :
    R.IsSet (t + 1) a ↔ R.IsSet t a := by
  by_cases ha : R.IsSet t a
  · simp only [ha, iff_true]
    unfold IsSet; rw [(R.settled_step ha).2]; exact ha
  · simp only [ha, iff_false]
    unfold IsSet; rw [(hI.move hroom hp ha).2, role_mk]
    split_ifs <;> simp

/-- If between rounds `t` and `t'` the same agents are settled (`hset`) and every settled agent has not moved (`hpos`), then the same nodes hold a settled agent: `R.Occ t' v ↔ R.Occ t v`. -/
theorem occ_iff_of {t t' : ℕ} (hset : ∀ a, R.IsSet t' a ↔ R.IsSet t a)
    (hpos : ∀ a, R.IsSet t a → R.pos t' a = R.pos t a) (v : Fin n) :
    R.Occ t' v ↔ R.Occ t v := by
  constructor
  · rintro ⟨a, hp, ha⟩
    have ha' := (hset a).1 ha
    exact ⟨a, (hpos a ha').symm.trans hp, ha'⟩
  · rintro ⟨a, hp, ha⟩
    exact ⟨a, (hpos a ha).trans hp, (hset a).2 ha⟩

/-- **The backtrack**: the next port is the parent port; one round later the group explores the
parent, whose scan is where it was. -/
theorem EInv.step_back (hI : R.EInv t g e rest c par) (hroom : ∃ v, ¬ R.Occ t v) {p : Fin D}
    (hp : p.val = idx (par g) (R.G.degree g) (c g + 1)) (hb : par g = some p) :
    ∃ g' e' rest' c', R.EInv (t + 1) g' e' rest' c' par ∧ ∑ v, c' v = ∑ v, c v + 1 := by
  have hgr : g ≠ R.root := fun h => by rw [h, hI.parRoot] at hb; cases hb
  obtain ⟨b, hb', hbd⟩ := hI.parSome g hI.occG hgr
  have hbp : b = p := Option.some.inj (hb'.symm.trans hb)
  subst hbp
  have hcg : c g + 1 = R.G.degree g := by
    have := hp.symm; rw [hb] at this
    exact (idx_some_eq_iff b hbd (hI.c_lt hroom)).1 this
  obtain ⟨x, rest', rfl⟩ : ∃ x rest', rest = x :: rest' := by
    cases rest with
    | nil => exact absurd hI.stk hgr
    | cons x rest' => exact ⟨x, rest', rfl⟩
  obtain ⟨⟨b', hb'', -, hn, hr, h1⟩, hstk⟩ := hI.stk
  have hbb : b' = b := Option.some.inj (hb''.symm.trans hb)
  subst hbb
  have hnd := hI.nodup
  have hgx : g ≠ x := fun h => (List.nodup_cons.1 hnd).1 (by simp [h])
  have hgrest : g ∉ rest' := fun h => (List.nodup_cons.1 hnd).1 (by simp [h])
  have hset := hI.set_succ hroom hp
  have hpos : ∀ a, R.IsSet t a → R.pos (t + 1) a = R.pos t a := fun a ha => (R.settled_step ha).1
  have hlt : ∀ a, R.IsSet t a → R.lt (t + 1) a = R.lt t a := fun a ha => (R.settled_step ha).2
  have hocc := occ_iff_of hset hpos
  let c' := Function.update c g (c g + 1)
  have hc'g : c' g = c g + 1 := Function.update_self _ _ _
  have hc'ne : ∀ v, v ≠ g → c' v = c v := fun v hv => Function.update_of_ne hv _ _
  refine ⟨x, some (R.G.rev g b'), rest', c', ⟨?_, ?_, ?_, ?_, hI.parRoot, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_⟩, sum_update_succ c g⟩
  · intro a ha
    have ha' : ¬ R.IsSet t a := fun h => ha ((hset a).2 h)
    obtain ⟨h1, h2⟩ := hI.move hroom hp ha'
    simp only [hb, ↓reduceIte] at h2
    exact ⟨h1.trans hn, by rw [h2, role_mk], by rw [h2, ent_mk]⟩
  · obtain ⟨a, ha⟩ := hI.grpNe; exact ⟨a, fun h => ha ((hset a).1 h)⟩
  · intro a b ha hb hab
    have ha' := (hset a).1 ha; have hb' := (hset b).1 hb
    exact hI.uniq a b ha' hb' (by rw [← hpos a ha', ← hpos b hb']; exact hab)
  · intro a ha
    have ha' := (hset a).1 ha
    rw [hlt a ha', hpos a ha']; exact hI.parEq a ha'
  · intro v hv hvr; exact hI.parSome v ((hocc v).1 hv) hvr
  · exact R.stk_congr _ hstk (fun _ _ => rfl)
      (fun v hv => hc'ne v (fun h => hgrest (h ▸ hv)))
  · exact (List.nodup_cons.1 hnd).2
  · intro v hv; exact (hocc v).2 (hI.occL v (List.mem_cons_of_mem _ hv))
  · right
    refine ⟨R.G.rev g b', rfl, ?_, ?_⟩
    · rw [hc'ne x (Ne.symm hgx)]; exact hr
    · intro _; rw [hc'ne x (Ne.symm hgx)]; exact h1
  · intro v
    by_cases hv : v = g
    · subst hv; rw [hc'g]; omega
    · rw [hc'ne v hv]; exact hI.cle v
  · intro v hv hvr
    have hvg : v ≠ g := fun h => hgrest (by
      subst h
      exact absurd hv (fun hm => (List.nodup_cons.1 hnd).1 hm))
    rw [hc'ne v hvg]; exact hI.cStack v (List.mem_cons_of_mem _ hv) hvr
  · intro v hv hvL
    by_cases hvg : v = g
    · subst hvg; rw [hc'g, hcg]
    · rw [hc'ne v hvg]
      exact hI.cFin v ((hocc v).1 hv) (by simp only [List.mem_cons, not_or] at hvL ⊢; exact ⟨hvg, hvL⟩)
  · intro v hv
    have hvg : v ≠ g := fun h => hv ((hocc v).2 (h ▸ hI.occG))
    rw [hc'ne v hvg]; exact hI.cZero v (fun h => hv ((hocc v).2 h))
  · intro v hv i hi1 hi q hq
    rw [hocc]
    by_cases hvg : v = g
    · subst hvg
      rw [hc'g] at hi
      rcases Nat.lt_or_ge i (c v + 1) with hlt' | hge
      · exact hI.clos v ((hocc v).1 hv) i hi1 (by omega) q hq
      · have hi' : i = c v + 1 := by omega
        have hqp : q = b' := Fin.ext (by rw [hq, hi', ← hp])
        rw [hqp, hn]
        exact hI.occL x (by simp)
    · rw [hc'ne v hvg] at hi
      exact hI.clos v ((hocc v).1 hv) i hi1 hi q hq
  · intro v b hv hpb; rw [hocc]; exact hI.closPar v b ((hocc v).1 hv) hpb
  · intro v hv
    refine Relation.ReflTransGen.mono ?_ _ _ (hI.conn v ((hocc v).1 hv))
    intro a b ⟨h1, h2, h3⟩; exact ⟨(hocc a).2 h1, (hocc b).2 h2, h3⟩


/-- The scan of a node that is not the root is not over when the next port is not the parent
port. -/
theorem EInv.not_last (hI : R.EInv t g e rest c par) (hroom : ∃ v, ¬ R.Occ t v) {p : Fin D}
    (hp : p.val = idx (par g) (R.G.degree g) (c g + 1)) (hb : par g ≠ some p)
    (hgr : g ≠ R.root) : c g + 1 < R.G.degree g := by
  obtain ⟨b, hb', hbd⟩ := hI.parSome g hI.occG hgr
  have hc := (hI.c_lt hroom)
  by_contra h
  have h' : c g + 1 = R.G.degree g := by omega
  have := (idx_some_eq_iff b hbd hc).2 h'
  rw [hb'] at hp
  exact hb (by rw [hb']; congr 1; exact Fin.ext (hp.trans this).symm)

/-- After the probe round, the group stands on the probed node, as probe agents whose register
is the port back. -/
theorem EInv.probe_pos (hI : R.EInv t g e rest c par) (hroom : ∃ v, ¬ R.Occ t v) {p : Fin D}
    (hp : p.val = idx (par g) (R.G.degree g) (c g + 1)) (hb : par g ≠ some p) {a : Fin k}
    (ha : ¬ R.IsSet t a) :
    R.pos (t + 1) a = R.G.nbr g p ∧
      R.lt (t + 1) a = GroupDFS.mk D .probe (some (R.G.rev g p)) (some (R.lab a)) := by
  obtain ⟨h1, h2⟩ := hI.move hroom hp ha
  simp only [hb, ↓reduceIte] at h2
  exact ⟨h1, h2⟩

/-- **The probe of a visited node**: two rounds later the group explores `g` again, its scan one
port further. -/
theorem EInv.step_visited (hI : R.EInv t g e rest c par) (hroom : ∃ v, ¬ R.Occ t v) {p : Fin D}
    (hp : p.val = idx (par g) (R.G.degree g) (c g + 1)) (hb : par g ≠ some p)
    (hu : R.Occ t (R.G.nbr g p)) :
    ∃ g' e' rest' c', R.EInv (t + 1 + 1) g' e' rest' c' par ∧ ∑ v, c' v = ∑ v, c v + 1 := by
  have hpd := hI.port_lt hroom hp
  have hset1 := hI.set_succ hroom hp
  have hgrp1 := fun a (ha : ¬ R.IsSet t a) => hI.probe_pos hroom hp hb ha
  have hsp1 : ∀ a, ¬ R.IsSet t a →
      settledPar (R.O (t + 1) a) = some (par (R.G.nbr g p)) := by
    intro a ha
    obtain ⟨s, hs, hsS⟩ := hu
    apply settledPar_some
    · refine ⟨R.lt (t + 1) s, (R.hO (t + 1) a _).2 ⟨s, ?_, ?_, rfl⟩, ?_⟩
      · rintro rfl; exact ha hsS
      · rw [(R.settled_step hsS).1, hs, (hgrp1 a ha).1]
      · show role _ = _; rw [(R.settled_step hsS).2]; exact hsS
    · intro m hm hms
      obtain ⟨b, -, hpb, rfl⟩ := (R.hO (t + 1) a m).1 hm
      have hb0 := (hset1 b).1 hms
      rw [(R.settled_step hb0).2, hI.parEq b hb0, ← (R.settled_step hb0).1, hpb,
        (hgrp1 a ha).1]
  have hstep2 : ∀ a, ¬ R.IsSet t a → R.pos (t + 1 + 1) a = g ∧
      R.lt (t + 1 + 1) a = GroupDFS.mk D .explore (some p) (some (R.lab a)) := by
    intro a ha
    obtain ⟨h1, h2⟩ := R.hstep (t + 1) a
    have hr : role (R.lt (t + 1) a) = .probe := by rw [(hgrp1 a ha).2, role_mk]
    have he : ent (R.lt (t + 1) a) = some (R.G.rev g p) := by rw [(hgrp1 a ha).2, ent_mk]
    rw [rule_probe_back hr (hsp1 a ha) he, (hgrp1 a ha).1] at h1 h2
    refine ⟨h1.trans (R.G.rev_spec g p hpd), ?_⟩
    rw [h2, R.label_eq, rev_rev R.G g p hpd]
  have hold : ∀ a, R.IsSet t a →
      R.IsSet (t + 1 + 1) a ∧ R.pos (t + 1 + 1) a = R.pos t a ∧ R.lt (t + 1 + 1) a = R.lt t a :=
    fun a ha => R.settled_le ha _ (by omega)
  have hset2 : ∀ a, R.IsSet (t + 1 + 1) a ↔ R.IsSet t a := by
    intro a
    by_cases ha : R.IsSet t a
    · exact ⟨fun _ => ha, fun _ => (hold a ha).1⟩
    · refine ⟨fun h => ?_, fun h => absurd h ha⟩
      unfold IsSet at h; rw [(hstep2 a ha).2, role_mk] at h; cases h
  have hocc := occ_iff_of hset2 (fun a ha => (hold a ha).2.1)
  have hnd := hI.nodup
  have hgrest : g ∉ rest := (List.nodup_cons.1 hnd).1
  let c' := Function.update c g (c g + 1)
  have hc'g : c' g = c g + 1 := Function.update_self _ _ _
  have hc'ne : ∀ v, v ≠ g → c' v = c v := fun v hv => Function.update_of_ne hv _ _
  refine ⟨g, some p, rest, c', ⟨?_, ?_, ?_, ?_, hI.parRoot, ?_, ?_, hnd, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_⟩, sum_update_succ c g⟩
  · intro a ha
    have ha' : ¬ R.IsSet t a := fun h => ha ((hset2 a).2 h)
    obtain ⟨h1, h2⟩ := hstep2 a ha'
    exact ⟨h1, by rw [h2, role_mk], by rw [h2, ent_mk]⟩
  · obtain ⟨a, ha⟩ := hI.grpNe; exact ⟨a, fun h => ha ((hset2 a).1 h)⟩
  · intro a b ha hb hab
    have ha' := (hset2 a).1 ha; have hb' := (hset2 b).1 hb
    exact hI.uniq a b ha' hb' (by rw [← (hold a ha').2.1, ← (hold b hb').2.1]; exact hab)
  · intro a ha
    have ha' := (hset2 a).1 ha
    rw [(hold a ha').2.2, (hold a ha').2.1]; exact hI.parEq a ha'
  · intro v hv hvr; exact hI.parSome v ((hocc v).1 hv) hvr
  · exact R.stk_congr _ hI.stk (fun _ _ => rfl)
      (fun v hv => hc'ne v (fun h => hgrest (h ▸ hv)))
  · intro v hv; exact (hocc v).2 (hI.occL v hv)
  · right
    exact ⟨p, rfl, by rw [hc'g]; exact hp, fun _ => by omega⟩
  · intro v
    by_cases hv : v = g
    · subst hv; rw [hc'g]; exact (hI.c_lt hroom)
    · rw [hc'ne v hv]; exact hI.cle v
  · intro v hv hvr
    by_cases hvg : v = g
    · subst hvg; rw [hc'g]; exact hI.not_last hroom hp hb hvr
    · rw [hc'ne v hvg]; exact hI.cStack v hv hvr
  · intro v hv hvL
    have hvg : v ≠ g := fun h => hvL (by simp [h])
    rw [hc'ne v hvg]; exact hI.cFin v ((hocc v).1 hv) hvL
  · intro v hv
    have hvg : v ≠ g := fun h => hv ((hocc v).2 (h ▸ hI.occG))
    rw [hc'ne v hvg]; exact hI.cZero v (fun h => hv ((hocc v).2 h))
  · intro v hv i hi1 hi q hq
    rw [hocc]
    by_cases hvg : v = g
    · subst hvg
      rw [hc'g] at hi
      rcases Nat.lt_or_ge i (c v + 1) with hlt' | hge
      · exact hI.clos v ((hocc v).1 hv) i hi1 (by omega) q hq
      · have hi' : i = c v + 1 := by omega
        have hqp : q = p := Fin.ext (by rw [hq, hi', ← hp])
        rw [hqp]; exact hu
    · rw [hc'ne v hvg] at hi
      exact hI.clos v ((hocc v).1 hv) i hi1 hi q hq
  · intro v b hv hpb; rw [hocc]; exact hI.closPar v b ((hocc v).1 hv) hpb
  · intro v hv
    refine Relation.ReflTransGen.mono ?_ _ _ (hI.conn v ((hocc v).1 hv))
    intro a b ⟨h1, h2, h3⟩; exact ⟨(hocc a).2 h1, (hocc b).2 h2, h3⟩

/-- **The probe of a new node**: the agent of smallest label settles there; two rounds later
every agent is settled, or the group explores the new node, pushed on the stack. -/
theorem EInv.step_new (hI : R.EInv t g e rest c par) (hroom : ∃ v, ¬ R.Occ t v) {p : Fin D}
    (hp : p.val = idx (par g) (R.G.degree g) (c g + 1)) (hb : par g ≠ some p)
    (hu : ¬ R.Occ t (R.G.nbr g p)) :
    R.Final (t + 1 + 1) ∨ ∃ g' e' rest' c' par',
      R.EInv (t + 1 + 1) g' e' rest' c' par' ∧ ∑ v, c' v = ∑ v, c v + 1 := by
  have hpd := hI.port_lt hroom hp
  have hqd : (R.G.rev g p).val < R.G.degree (R.G.nbr g p) := R.G.rev_valid g p hpd
  have hset1 := hI.set_succ hroom hp
  have hgrp1 := fun a (ha : ¬ R.IsSet t a) => hI.probe_pos hroom hp hb ha
  have hpos1 : ∀ a, R.IsSet t a → R.pos (t + 1) a = R.pos t a :=
    fun a ha => (R.settled_step ha).1
  obtain ⟨i0, hi0, hpi0, hli0, hoth⟩ := R.settle_round (s := t + 1) (u := R.G.nbr g p)
    (x := some (R.G.rev g p))
    (fun a ha => by
      have ha' : ¬ R.IsSet t a := fun h => ha ((hset1 a).2 h)
      obtain ⟨h1, h2⟩ := hgrp1 a ha'
      exact ⟨h1, by rw [h2, role_mk], by rw [h2, ent_mk]⟩)
    (fun a ha h => by
      have ha' := (hset1 a).1 ha
      exact hu ⟨a, (hpos1 a ha').symm.trans h, ha'⟩)
    (by obtain ⟨a, ha⟩ := hI.grpNe; exact ⟨a, fun h => ha ((hset1 a).1 h)⟩)
  have hi0' : ¬ R.IsSet t i0 := fun h => hi0 ((hset1 i0).2 h)
  have hold : ∀ a, R.IsSet t a →
      R.IsSet (t + 1 + 1) a ∧ R.pos (t + 1 + 1) a = R.pos t a ∧ R.lt (t + 1 + 1) a = R.lt t a :=
    fun a ha => R.settled_le ha _ (by omega)
  have hoth' : ∀ a, ¬ R.IsSet t a → a ≠ i0 → R.pos (t + 1 + 1) a = R.G.nbr g p ∧
      R.lt (t + 1 + 1) a = GroupDFS.mk D .explore (some (R.G.rev g p)) (some (R.lab a)) :=
    fun a ha hai => hoth a (fun h => ha ((hset1 a).1 h)) hai
  have hset2 : ∀ a, R.IsSet (t + 1 + 1) a ↔ R.IsSet t a ∨ a = i0 := by
    intro a
    by_cases ha : R.IsSet t a
    · exact ⟨fun _ => Or.inl ha, fun _ => (hold a ha).1⟩
    · by_cases hai : a = i0
      · subst hai
        refine ⟨fun _ => Or.inr rfl, fun _ => ?_⟩
        show role _ = _; rw [hli0, role_mk]
      · refine ⟨fun h => ?_, fun h => by rcases h with h | h <;> contradiction⟩
        unfold IsSet at h; rw [(hoth' a ha hai).2, role_mk] at h; cases h
  have hfree : ∀ a, R.IsSet t a → R.pos t a ≠ R.G.nbr g p := fun a ha h => hu ⟨a, h, ha⟩
  have huniq2 : ∀ a b, R.IsSet (t + 1 + 1) a → R.IsSet (t + 1 + 1) b →
      R.pos (t + 1 + 1) a = R.pos (t + 1 + 1) b → a = b := by
    intro a b ha hb hab
    rcases (hset2 a).1 ha with ha' | rfl <;> rcases (hset2 b).1 hb with hb' | rfl
    · exact hI.uniq a b ha' hb' (by rw [← (hold a ha').2.1, ← (hold b hb').2.1]; exact hab)
    · exact absurd ((hold a ha').2.1.symm.trans (hab.trans hpi0)) (hfree a ha')
    · exact absurd ((hold b hb').2.1.symm.trans (hab.symm.trans hpi0)) (hfree b hb')
    · rfl
  by_cases hlast : ∀ a, ¬ R.IsSet t a → a = i0
  · left
    have hs : ∀ a, R.IsSet (t + 1 + 1) a := by
      intro a
      by_cases ha : R.IsSet t a
      · exact (hold a ha).1
      · exact (hset2 a).2 (Or.inr (hlast a ha))
    exact ⟨hs, fun a b h => huniq2 a b (hs a) (hs b) h⟩
  right
  simp only [not_forall] at hlast
  obtain ⟨a1, ha1, ha1i⟩ := hlast
  have hocc2 : ∀ v, R.Occ (t + 1 + 1) v ↔ R.Occ t v ∨ v = R.G.nbr g p := by
    intro v
    constructor
    · rintro ⟨a, hpa, ha⟩
      rcases (hset2 a).1 ha with ha' | rfl
      · exact Or.inl ⟨a, (hold a ha').2.1.symm.trans hpa, ha'⟩
      · exact Or.inr (hpa.symm.trans hpi0)
    · rintro (⟨a, hpa, ha⟩ | rfl)
      · exact ⟨a, (hold a ha).2.1.trans hpa, (hold a ha).1⟩
      · exact ⟨i0, hpi0, (hset2 i0).2 (Or.inr rfl)⟩
  have hug : R.G.nbr g p ≠ g := fun h => hu (by rw [h]; exact hI.occG)
  have huL : R.G.nbr g p ∉ g :: rest := fun h => hu (hI.occL _ h)
  have hur : R.G.nbr g p ≠ R.root := fun h => hu (by rw [h]; exact hI.occRoot)
  have hnd := hI.nodup
  have hgrest : g ∉ rest := (List.nodup_cons.1 hnd).1
  let c' := Function.update c g (c g + 1)
  have hc'g : c' g = c g + 1 := Function.update_self _ _ _
  have hc'ne : ∀ v, v ≠ g → c' v = c v := fun v hv => Function.update_of_ne hv _ _
  let par' := Function.update par (R.G.nbr g p) (some (R.G.rev g p))
  have hp'u : par' (R.G.nbr g p) = some (R.G.rev g p) := Function.update_self _ _ _
  have hp'ne : ∀ v, v ≠ R.G.nbr g p → par' v = par v := fun v hv => Function.update_of_ne hv _ _
  have hcu : c (R.G.nbr g p) = 0 := hI.cZero _ hu
  refine ⟨R.G.nbr g p, some (R.G.rev g p), g :: rest, c', par',
    ⟨?_, ⟨a1, ?_⟩, huniq2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    sum_update_succ c g⟩
  · intro a ha
    have ha' : ¬ R.IsSet t a := fun h => ha ((hset2 a).2 (Or.inl h))
    have hai : a ≠ i0 := fun h => ha ((hset2 a).2 (Or.inr h))
    obtain ⟨h1, h2⟩ := hoth' a ha' hai
    exact ⟨h1, by rw [h2, role_mk], by rw [h2, ent_mk]⟩
  · intro h; rcases (hset2 a1).1 h with h | h
    · exact ha1 h
    · exact ha1i h
  · intro a ha
    rcases (hset2 a).1 ha with ha' | rfl
    · rw [(hold a ha').2.2, (hold a ha').2.1, hp'ne _ (hfree a ha')]; exact hI.parEq a ha'
    · rw [hli0, hpi0, hp'u, ent_mk]
  · rw [hp'ne _ (Ne.symm hur)]; exact hI.parRoot
  · intro v hv hvr
    by_cases hvu : v = R.G.nbr g p
    · subst hvu; exact ⟨_, hp'u, hqd⟩
    · rw [hp'ne v hvu]
      exact hI.parSome v (((hocc2 v).1 hv).resolve_right hvu) hvr
  · refine ⟨⟨R.G.rev g p, hp'u, hqd, R.G.rev_spec g p hpd, ?_, ?_⟩, ?_⟩
    · rw [rev_rev R.G g p hpd, hp'ne g (Ne.symm hug), hc'g]; exact hp
    · rw [hc'g]; omega
    · exact R.stk_congr _ hI.stk (fun v hv => hp'ne v (fun h => huL (h ▸ hv)))
        (fun v hv => hc'ne v (fun h => hgrest (h ▸ hv)))
  · exact List.nodup_cons.2 ⟨huL, hnd⟩
  · intro v hv
    rcases List.mem_cons.1 hv with rfl | hv
    · exact (hocc2 _).2 (Or.inr rfl)
    · exact (hocc2 v).2 (Or.inl (hI.occL v hv))
  · right
    refine ⟨R.G.rev g p, rfl, ?_, fun h => by rw [hp'u] at h; cases h⟩
    rw [hp'u, hc'ne _ hug, hcu, idx_some, Nat.add_zero, Nat.mod_eq_of_lt hqd]
  · intro v
    by_cases hv : v = g
    · subst hv; rw [hc'g]; exact (hI.c_lt hroom)
    · rw [hc'ne v hv]; exact hI.cle v
  · intro v hv hvr
    rcases List.mem_cons.1 hv with rfl | hv
    · rw [hc'ne _ hug, hcu]; omega
    · by_cases hvg : v = g
      · subst hvg; rw [hc'g]; exact hI.not_last hroom hp hb hvr
      · rw [hc'ne v hvg]; exact hI.cStack v hv hvr
  · intro v hv hvL
    have hvu : v ≠ R.G.nbr g p := fun h => hvL (by simp [h])
    have hvL' : v ∉ g :: rest := fun h => hvL (List.mem_cons_of_mem _ h)
    have hvg : v ≠ g := fun h => hvL' (by simp [h])
    rw [hc'ne v hvg]; exact hI.cFin v (((hocc2 v).1 hv).resolve_right hvu) hvL'
  · intro v hv
    have hvg : v ≠ g := fun h => hv ((hocc2 v).2 (Or.inl (h ▸ hI.occG)))
    rw [hc'ne v hvg]; exact hI.cZero v (fun h => hv ((hocc2 v).2 (Or.inl h)))
  · intro v hv i hi1 hi q hq
    by_cases hvu : v = R.G.nbr g p
    · subst hvu; rw [hc'ne _ hug, hcu] at hi; omega
    · rw [hp'ne v hvu] at hq
      have hv' := ((hocc2 v).1 hv).resolve_right hvu
      by_cases hvg : v = g
      · subst hvg
        rw [hc'g] at hi
        rcases Nat.lt_or_ge i (c v + 1) with hlt' | hge
        · exact (hocc2 _).2 (Or.inl (hI.clos v hv' i hi1 (by omega) q hq))
        · have hi' : i = c v + 1 := by omega
          have hqp : q = p := Fin.ext (by rw [hq, hi', ← hp])
          rw [hqp]; exact (hocc2 _).2 (Or.inr rfl)
      · rw [hc'ne v hvg] at hi
        exact (hocc2 _).2 (Or.inl (hI.clos v hv' i hi1 hi q hq))
  · intro v b hv hpb
    by_cases hvu : v = R.G.nbr g p
    · subst hvu
      rw [hp'u] at hpb
      cases hpb
      rw [R.G.rev_spec g p hpd]
      exact (hocc2 g).2 (Or.inl hI.occG)
    · rw [hp'ne v hvu] at hpb
      exact (hocc2 _).2 (Or.inl (hI.closPar v b (((hocc2 v).1 hv).resolve_right hvu) hpb))
  · have hmono : ∀ v, R.Occ t v → Relation.ReflTransGen
        (fun x y => R.Occ (t + 1 + 1) x ∧ R.Occ (t + 1 + 1) y ∧ PAdj R.G x y) R.root v := by
      intro v hv
      refine Relation.ReflTransGen.mono ?_ _ _ (hI.conn v hv)
      intro a b ⟨h1, h2, h3⟩
      exact ⟨(hocc2 a).2 (Or.inl h1), (hocc2 b).2 (Or.inl h2), h3⟩
    intro v hv
    rcases (hocc2 v).1 hv with hv' | rfl
    · exact hmono v hv'
    · exact (hmono g hI.occG).tail
        ⟨(hocc2 g).2 (Or.inl hI.occG), (hocc2 _).2 (Or.inr rfl), p, hpd, rfl⟩

/-- **One step of the traversal**: from an invariant round, all agents are settled two rounds
later, or the invariant holds again one or two rounds later with the total scan count one
larger. -/
theorem EInv.step (hI : R.EInv t g e rest c par) (hroom : ∃ v, ¬ R.Occ t v) :
    R.Final (t + 1 + 1) ∨
    (∃ g' e' rest' c' par', R.EInv (t + 1) g' e' rest' c' par' ∧ ∑ v, c' v = ∑ v, c v + 1) ∨
    (∃ g' e' rest' c' par', R.EInv (t + 1 + 1) g' e' rest' c' par' ∧
      ∑ v, c' v = ∑ v, c v + 1) := by
  have hdeg : 0 < R.G.degree g := by have := (hI.c_lt hroom); omega
  let p : Fin D := ⟨idx (par g) (R.G.degree g) (c g + 1),
    lt_of_lt_of_le (idx_lt _ _ hdeg) (R.G.degree_le g)⟩
  have hp : p.val = idx (par g) (R.G.degree g) (c g + 1) := rfl
  by_cases hb : par g = some p
  · obtain ⟨g', e', rest', c', h1, h2⟩ := hI.step_back hroom hp hb
    exact Or.inr (Or.inl ⟨g', e', rest', c', par, h1, h2⟩)
  · by_cases hu : R.Occ t (R.G.nbr g p)
    · obtain ⟨g', e', rest', c', h1, h2⟩ := hI.step_visited hroom hp hb hu
      exact Or.inr (Or.inr ⟨g', e', rest', c', par, h1, h2⟩)
    · rcases hI.step_new hroom hp hb hu with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr h)

end step

/-- **The first round**: the agent of smallest label settles on the root; the others explore it. -/
theorem init (R : Run n D k) :
    R.Final 1 ∨ ∃ g e rest c par, R.EInv 1 g e rest c par ∧ ∑ v, c v = 0 := by
  have hnot : ∀ a, ¬ R.IsSet 0 a := fun a h => by
    unfold IsSet at h; rw [(R.hinit a).1] at h; cases h
  obtain ⟨i0, -, hpi0, hli0, hoth⟩ := R.settle_round (s := 0) (u := R.root) (x := none)
    (fun a _ => ⟨R.hroot a, (R.hinit a).1, (R.hinit a).2⟩)
    (fun a ha => absurd ha (hnot a)) ⟨⟨0, R.hk⟩, hnot _⟩
  have hset1 : ∀ a, R.IsSet (0 + 1) a ↔ a = i0 := by
    intro a
    by_cases hai : a = i0
    · subst hai; refine ⟨fun _ => rfl, fun _ => ?_⟩
      show role _ = _; rw [hli0, role_mk]
    · refine ⟨fun h => ?_, fun h => absurd h hai⟩
      unfold IsSet at h; rw [(hoth a (hnot a) hai).2, role_mk] at h; cases h
  have huniq : ∀ a b, R.IsSet 1 a → R.IsSet 1 b → R.pos 1 a = R.pos 1 b → a = b :=
    fun a b ha hb _ => ((hset1 a).1 ha).trans ((hset1 b).1 hb).symm
  by_cases hall : ∀ a, a = i0
  · left
    exact ⟨fun a => (hset1 a).2 (hall a), fun a b _ => (hall a).trans (hall b).symm⟩
  right
  simp only [not_forall] at hall
  obtain ⟨a1, ha1⟩ := hall
  have hocc : ∀ v, R.Occ 1 v ↔ v = R.root := by
    intro v
    constructor
    · rintro ⟨a, hpa, ha⟩
      rw [(hset1 a).1 ha] at hpa; exact hpa.symm.trans hpi0
    · rintro rfl; exact ⟨i0, hpi0, (hset1 i0).2 rfl⟩
  refine ⟨R.root, none, [], fun _ => 0, fun _ => none,
    ⟨?_, ⟨a1, fun h => ha1 ((hset1 a1).1 h)⟩, huniq, ?_, rfl, ?_, rfl, List.nodup_singleton _,
      ?_, Or.inl ⟨rfl, rfl, rfl⟩, fun _ => Nat.zero_le _, ?_, ?_, fun _ _ => rfl, ?_, ?_, ?_⟩,
    by simp⟩
  · intro a ha
    have hai : a ≠ i0 := fun h => ha ((hset1 a).2 h)
    obtain ⟨h1, h2⟩ := hoth a (hnot a) hai
    exact ⟨h1, by rw [h2, role_mk], by rw [h2, ent_mk]⟩
  · intro a ha
    rw [(hset1 a).1 ha, hli0, ent_mk]
  · intro v hv hvr; exact absurd ((hocc v).1 hv) hvr
  · intro v hv; rw [List.mem_singleton] at hv; rw [hv, hocc]
  · intro v hv hvr; rw [List.mem_singleton] at hv; exact absurd hv hvr
  · intro v hv hvL; exact absurd (by rw [(hocc v).1 hv]; simp) hvL
  · intro v _ i hi1 hi; omega
  · intro v b _ h; cases h
  · intro v hv; rw [(hocc v).1 hv]

/-- **Every node holds a settled agent, or the group is empty, after at most `2 B + 3`
rounds**, when `B` bounds the total scan count of every invariant round; no bound on the team
is needed.  (With `k > n` the scan of the root may end while the group is not empty, and then
every node holds a settled agent.) -/
theorem reach_or_full (R : Run n D k) (B : ℕ)
    (hB : ∀ t g e rest c par, R.EInv t g e rest c par → ∑ v, c v ≤ B) :
    ∃ T, T ≤ 2 * B + 3 ∧ (R.Final T ∨
      (∃ g e rest c par, R.EInv T g e rest c par) ∧ ∀ v, R.Occ T v) := by
  have key : ∀ s, (∃ T, T ≤ 2 * s + 1 ∧ (R.Final T ∨
      (∃ g e rest c par, R.EInv T g e rest c par) ∧ ∀ v, R.Occ T v)) ∨
      ∃ t, t ≤ 2 * s + 1 ∧ ∃ g e rest c par, R.EInv t g e rest c par ∧ ∑ v, c v = s := by
    intro s
    induction s with
    | zero =>
      rcases R.init with h | ⟨g, e, rest, c, par, hI, hs⟩
      · exact Or.inl ⟨1, by omega, Or.inl h⟩
      · exact Or.inr ⟨1, by omega, g, e, rest, c, par, hI, hs⟩
    | succ s ih =>
      rcases ih with ⟨T, hT, hF⟩ | ⟨t, ht, g, e, rest, c, par, hI, hs⟩
      · exact Or.inl ⟨T, by omega, hF⟩
      · by_cases hfull : ∀ v, R.Occ t v
        · exact Or.inl ⟨t, by omega, Or.inr ⟨⟨g, e, rest, c, par, hI⟩, hfull⟩⟩
        have hroom : ∃ v, ¬ R.Occ t v := by
          by_contra hcon
          exact hfull (fun v => by by_contra hv; exact hcon ⟨v, hv⟩)
        rcases hI.step hroom with hF | ⟨g', e', rest', c', par', hI', hs'⟩ |
          ⟨g', e', rest', c', par', hI', hs'⟩
        · exact Or.inl ⟨t + 1 + 1, by omega, Or.inl hF⟩
        · exact Or.inr ⟨t + 1, by omega, g', e', rest', c', par', hI', by omega⟩
        · exact Or.inr ⟨t + 1 + 1, by omega, g', e', rest', c', par', hI', by omega⟩
  rcases key (B + 1) with ⟨T, hT, hF⟩ | ⟨t, -, g, e, rest, c, par, hI, hs⟩
  · exact ⟨T, by omega, hF⟩
  · have := hB t g e rest c par hI; omega

/-- **The group is empty after at most `2 B + 3` rounds** when `k ≤ n`, and `B` bounds the
total scan count of every invariant round. -/
theorem reach (R : Run n D k) (hkn : k ≤ n) (B : ℕ)
    (hB : ∀ t g e rest c par, R.EInv t g e rest c par → ∑ v, c v ≤ B) :
    ∃ T, T ≤ 2 * B + 3 ∧ R.Final T := by
  obtain ⟨T, hT, hF | ⟨⟨g, e, rest, c, par, hI⟩, hfull⟩⟩ := R.reach_or_full B hB
  · exact ⟨T, hT, hF⟩
  · obtain ⟨v, hv⟩ := hI.free_of_le hkn
    exact absurd (hfull v) hv

/-- **Once all agents are settled, they are on pairwise distinct nodes and stay there.** -/
theorem Final.disperses {R : Run n D k} {T : ℕ} (hF : R.Final T) :
    (∀ a b, a ≠ b → R.pos T a ≠ R.pos T b) ∧ ∀ t, T ≤ t → ∀ a, R.pos t a = R.pos T a :=
  ⟨fun a b hab h => hab (hF.2 a b h), fun t ht a => (R.settled_le (hF.1 a) t ht).2.1⟩

/-- **The total scan count is at most the sum of the degrees.** -/
theorem EInv.sum_le_deg {t : ℕ} {g : Fin n} {e : Option (Fin D)} {rest : List (Fin n)}
    {c : Fin n → ℕ} {par : Fin n → Option (Fin D)} (hI : R.EInv t g e rest c par) :
    ∑ v, c v ≤ ∑ v, R.G.degree v :=
  Finset.sum_le_sum (fun v _ => hI.cle v)

/-- **The group DFS disperses**, within `2 ∑ deg + 3` rounds. -/
theorem disperses_deg (R : Run n D k) (hkn : k ≤ n) :
    ∃ T, T ≤ 2 * (∑ v, R.G.degree v) + 3 ∧ R.Final T :=
  R.reach hkn _ (fun _ _ _ _ _ _ hI => hI.sum_le_deg)


/-- **The scan count of a node is at most the number of its ports that lead to settled nodes**:
the ports `1, …, c v` of the scan are distinct and lead to settled nodes. -/
theorem EInv.c_le_ports {t : ℕ} {g : Fin n} {e : Option (Fin D)} {rest : List (Fin n)}
    {c : Fin n → ℕ} {par : Fin n → Option (Fin D)} (hI : R.EInv t g e rest c par) (v : Fin n) :
    c v ≤ (Finset.univ.filter
      (fun p : Fin D => p.val < R.G.degree v ∧ R.Occ t (R.G.nbr v p))).card := by
  by_cases hc : c v = 0
  · rw [hc]; exact Nat.zero_le _
  have hv : R.Occ t v := by
    by_contra h; exact hc (hI.cZero v h)
  have hdeg : 0 < R.G.degree v := by have := hI.cle v; omega
  have hpar : ∀ b, par v = some b → b.val < R.G.degree v := by
    intro b hb
    by_cases hvr : v = R.root
    · rw [hvr, hI.parRoot] at hb; cases hb
    · obtain ⟨b', hb', hbd⟩ := hI.parSome v hv hvr
      rw [hb] at hb'; cases hb'; exact hbd
  let f : ℕ → Fin D := fun i => ⟨idx (par v) (R.G.degree v) i,
    lt_of_lt_of_le (idx_lt _ _ hdeg) (R.G.degree_le v)⟩
  calc c v = (Finset.Icc 1 (c v)).card := by simp
    _ ≤ _ := by
      apply Finset.card_le_card_of_injOn f
      · intro i hi
        rw [Finset.coe_Icc, Set.mem_Icc] at hi
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
        exact ⟨idx_lt _ _ hdeg, hI.clos v hv i hi.1 hi.2 (f i) rfl⟩
      · intro i hi j hj hij
        rw [Finset.coe_Icc, Set.mem_Icc] at hi hj
        exact idx_inj (par v) hpar hi.1 (hi.2.trans (hI.cle v)) hj.1 (hj.2.trans (hI.cle v))
          (congrArg Fin.val hij)

/-- **The total scan count is at most the number of ordered pairs of adjacent settled nodes.** -/
theorem EInv.sum_le_pairs {t : ℕ} {g : Fin n} {e : Option (Fin D)} {rest : List (Fin n)}
    {c : Fin n → ℕ} {par : Fin n → Option (Fin D)} (hI : R.EInv t g e rest c par) :
    ∑ v, c v ≤ (Finset.univ.filter
      (fun x : Fin n × Fin n => R.Occ t x.1 ∧ R.Occ t x.2 ∧ PAdj R.G x.1 x.2)).card := by
  let Q : Fin n → Finset (Fin D) := fun v =>
    if R.Occ t v then Finset.univ.filter
      (fun p : Fin D => p.val < R.G.degree v ∧ R.Occ t (R.G.nbr v p)) else ∅
  have hcQ : ∀ v, c v ≤ (Q v).card := by
    intro v
    by_cases hv : R.Occ t v
    · simp only [Q, hv, ↓reduceIte]; exact hI.c_le_ports v
    · rw [hI.cZero v hv]; exact Nat.zero_le _
  calc ∑ v, c v ≤ ∑ v, (Q v).card := Finset.sum_le_sum (fun v _ => hcQ v)
    _ = (Finset.univ.sigma Q).card := (Finset.card_sigma _ _).symm
    _ ≤ _ := by
      apply Finset.card_le_card_of_injOn (fun x => (x.1, R.G.nbr x.1 x.2))
      · rintro ⟨v, p⟩ hx
        simp only [Finset.coe_sigma, Set.mem_sigma_iff, Finset.mem_coe, Finset.mem_univ,
          true_and] at hx
        by_cases hv : R.Occ t v
        · simp only [Q, hv, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and] at hx
          simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
          exact ⟨hv, hx.2, p, hx.1, rfl⟩
        · simp [Q, hv] at hx
      · rintro ⟨v, p⟩ hx ⟨v', p'⟩ hx' h
        simp only [Prod.mk.injEq] at h
        obtain ⟨rfl, h2⟩ := h
        simp only [Finset.coe_sigma, Set.mem_sigma_iff, Finset.mem_coe, Finset.mem_univ,
          true_and] at hx hx'
        have hv : R.Occ t v := by
          by_contra hv; simp [Q, hv] at hx
        simp only [Q, hv, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and] at hx hx'
        by_contra hne
        have hpp : p ≠ p' := fun h => hne (by rw [h])
        exact R.G.nbr_inj v p p' hx.1 hx'.1 hpp h2

/-- **The settled nodes are at most the agents.** -/
theorem card_occ_le (R : Run n D k) (t : ℕ) :
    (Finset.univ.filter (fun v => R.Occ t v)).card ≤ k := by
  have hex : ∀ v ∈ Finset.univ.filter (fun v => R.Occ t v), ∃ a, R.pos t a = v :=
    fun v hv => by
      obtain ⟨a, ha, -⟩ := (Finset.mem_filter.1 hv).2
      exact ⟨a, ha⟩
  calc (Finset.univ.filter (fun v => R.Occ t v)).card
      ≤ (Finset.univ.image (R.pos t)).card := by
        apply Finset.card_le_card
        intro v hv
        obtain ⟨a, ha⟩ := hex v hv
        exact Finset.mem_image.2 ⟨a, Finset.mem_univ _, ha⟩
    _ ≤ Finset.univ.card := Finset.card_image_le
    _ = k := by simp

end Run

end MobilityMatters.Survey.Dispersion.GroupDFS

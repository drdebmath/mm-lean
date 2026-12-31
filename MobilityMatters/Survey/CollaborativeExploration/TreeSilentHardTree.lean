module

public import MobilityMatters.Survey.CollaborativeExploration.TreeSilentAdversary

@[expose] public section

/-!
# The hard tree of the count-blind lower bound: local structure and the frontier dummy

Item 3 of the dependency table of `proof/silent-tree-lower-design.md` (§4.3), the part not in
`TreeSilentAdversary`:

* isolated recurrences on bare local port data (`LocalPorts`, `localRun`), which need no
  graph axiom, and the transport of a run between two port structures that agree on a region
  the first run cannot leave, outside one boundary node (`localRun_eq_of_match`);
* the **frontier dummy** `frontierPorts s p`: the hard tree of the prefix `p` in which every
  child of the last fixed main node is a leaf (the design's `U(p)`, kept on the carrier
  `Node s`, so the boundary embedding is the identity), and its agreement with every
  completed tree of that prefix away from the continued child (`frontierPorts_match`);
* the local shape of the completed tree: the side children of a main node are leaves
  (`leaf_nbr`, `leaf_entry`), and the subtree of a main node is entered only from its parent
  (`subtree_entry`); with `enter_through`, a walk along ports enters a set only from the
  nodes that border it.

`hardWorld_ok` and `hardWorld_parameters` are proved in `TreeSilentAdversary`.
-/

namespace MobilityMatters.Survey.CollaborativeExploration.TreeSilentHardTree

open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Survey.CollaborativeExploration.TreeSilentAdversary

/-! ## Isolated recurrences on local port data -/

/-- The local port data an isolated agent reads and uses: degrees, arrival ports and
neighbours.  No graph axiom is required: the dummy tree of a prefix is only such data. -/
structure LocalPorts (V : Type) (D : ℕ) where
  degree : V → ℕ
  nbr : V → Fin D → V
  rev : V → Fin D → Fin D
  /-- the label of a node, as the agent reads it (12 Nov 2026: labelled nodes) -/
  lab : V → Option ℕ

/-- One isolated round on local port data; the same recurrence as `soloStep` (a port at or
above the degree is shown as its own arrival port, and leaving through it is a stay). -/
def localStep {u : GraphUniformProgram} {D : ℕ} {V : Type}
    (G : LocalPorts V D) (x : Local u D V) : Local u D V :=
  let v : GraphUniformView (u.Mem D) (Fin D) ℕ ℕ :=
    ⟨x.1.2.mem.entry, G.degree x.1.1,
      fun p => if p.val < G.degree x.1.1 then G.rev x.1.1 p else p, x.1.2, 0, 0, 0, G.lab x.1.1⟩
  let out := u.compute D x.2 v
  let light := {out.2.1 with label := x.1.2.label}
  let pos := match out.2.2 with
    | .stay => x.1.1
    | .terminate => x.1.1
    | .leave p => if p.val < G.degree x.1.1 then G.nbr x.1.1 p else x.1.1
  ((pos, light), out.1)

/-- The isolated run of one agent with its own label, on local port data. -/
def localRun {u : GraphUniformProgram} {D : ℕ} {V : Type}
    (G : LocalPorts V D) (r : V) (label : ℕ) : ℕ → Local u D V
  | 0 => ((r, {u.initLight D with label := some label}), u.init)
  | t+1 => localStep G (localRun G r label t)

/-- The local port data of a port graph. -/
def asLocalPorts {V : Type} {D : ℕ} (G : PortGraph V D) (lab : V → Option ℕ) : LocalPorts V D :=
  ⟨G.degree, G.nbr, G.rev, lab⟩

/-- On a port graph the local run is the isolated run `soloRun`. -/
theorem localRun_asLocalPorts {u : GraphUniformProgram} {V : Type} {D : ℕ}
    (G : PortGraph V D) (lab : V → Option ℕ) (r : V) (label t : ℕ) :
    localRun (u := u) (asLocalPorts G lab) r label t = soloRun G lab r label t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change localStep (asLocalPorts G lab) (localRun (asLocalPorts G lab) r label t) =
      soloStep G lab (soloRun G lab r label t)
    rw [ih]
    rfl

/-- In one round the agent stays or moves through one of its ports. -/
theorem localStep_pos {u : GraphUniformProgram} {D : ℕ} {V : Type}
    (G : LocalPorts V D) (x : Local u D V) :
    (localStep G x).1.1 = x.1.1 ∨ ∃ p, (localStep G x).1.1 = G.nbr x.1.1 p := by
  unfold localStep
  dsimp only
  split
  · exact Or.inl rfl
  · exact Or.inl rfl
  · split
    · exact Or.inr ⟨_, rfl⟩
    · exact Or.inl rfl

/-- In one round, from `t` to `t + 1`, the isolated run `localRun G r label` either stays at the node it occupies at `t` or moves through one port `p` of that node, to `G.nbr (localRun G r label t).1.1 p`.  No hypothesis on `G`, `r`, `label` or `t` is needed beyond their types. -/
theorem localRun_succ_pos {u : GraphUniformProgram} {D : ℕ} {V : Type}
    (G : LocalPorts V D) (r : V) (label t : ℕ) :
    (localRun (u := u) G r label (t+1)).1.1 = (localRun (u := u) G r label t).1.1 ∨
      ∃ p, (localRun (u := u) G r label (t+1)).1.1 =
        G.nbr (localRun (u := u) G r label t).1.1 p :=
  localStep_pos G _

/-- A run never leaves a set closed under every port. -/
theorem localRun_stays {u : GraphUniformProgram} {V : Type} {D : ℕ}
    (G : LocalPorts V D) (P : V → Prop) (r : V) (label : ℕ)
    (hr : P r) (hstep : ∀ v port, P v → P (G.nbr v port)) (t : ℕ) :
    P (localRun (u := u) G r label t).1.1 := by
  induction t with
  | zero => exact hr
  | succ t ih =>
    rcases localRun_succ_pos (u := u) G r label t with h | ⟨p, h⟩
    · rw [h]; exact ih
    · rw [h]; exact hstep _ _ ih

/-- One round depends only on the degree, arrival ports and neighbours at the agent's node. -/
theorem localStep_congr {u : GraphUniformProgram} {D : ℕ} {V : Type}
    (G G' : LocalPorts V D) (x : Local u D V)
    (hd : G.degree x.1.1 = G'.degree x.1.1) (hr : G.rev x.1.1 = G'.rev x.1.1)
    (hn : G.nbr x.1.1 = G'.nbr x.1.1) (hl : G.lab x.1.1 = G'.lab x.1.1) :
    localStep G x = localStep G' x := by
  simp only [localStep, hd, hr, hn, hl]

/-- **Transport up to a boundary node.**  If the first run cannot leave the region `R`, and
the two port structures agree on `R` outside the node `z`, the two runs are equal up to (and
including) the round `t`, provided the second run avoids `z` before `t`. -/
theorem localRun_eq_of_match {u : GraphUniformProgram} {V : Type} {D : ℕ}
    (G G' : LocalPorts V D) (r z : V) (label : ℕ) (R : V → Prop)
    (hr : R r) (hR : ∀ v p, R v → R (G.nbr v p))
    (hm : ∀ v, R v → v ≠ z →
      G.degree v = G'.degree v ∧ G.rev v = G'.rev v ∧ G.nbr v = G'.nbr v ∧ G.lab v = G'.lab v)
    (t : ℕ) (havoid : ∀ t' < t, (localRun (u := u) G' r label t').1.1 ≠ z) :
    localRun (u := u) G r label t = localRun G' r label t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have he := ih (fun t' h => havoid t' (Nat.lt_succ_of_lt h))
    have hR' : R (localRun (u := u) G r label t).1.1 := localRun_stays G R r label hr hR t
    have hz : (localRun (u := u) G r label t).1.1 ≠ z := by
      rw [he]; exact havoid t (Nat.lt_succ_self t)
    obtain ⟨hd, hrv, hn, hl⟩ := hm _ hR' hz
    change localStep G (localRun G r label t) = localStep G' (localRun G' r label t)
    rw [localStep_congr G G' _ hd hrv hn hl, he]

/-- **A walk enters a set only from a node bordering it.**  If no port of a node outside `S`
leads into `S` unless the node satisfies `E`, a walk that starts outside `S` and is in `S` at
the round `t` was at a node satisfying `E` at some earlier round. -/
theorem enter_through {V : Type} {D : ℕ} (nbr : V → Fin D → V) (pos : ℕ → V)
    (hstep : ∀ t, pos (t+1) = pos t ∨ ∃ p, pos (t+1) = nbr (pos t) p)
    (S E : V → Prop) (h0 : ¬ S (pos 0))
    (hcut : ∀ w p, ¬ S w → S (nbr w p) → E w) :
    ∀ t, S (pos t) → ∃ t' < t, E (pos t') := by
  intro t
  induction t with
  | zero => intro h; exact absurd h h0
  | succ t ih =>
    intro h
    by_cases hS : S (pos t)
    · obtain ⟨t', ht', hE⟩ := ih hS
      exact ⟨t', Nat.lt_succ_of_lt ht', hE⟩
    · rcases hstep t with he | ⟨p, he⟩
      · rw [he] at h; exact absurd h hS
      · rw [he] at h; exact ⟨t, Nat.lt_succ_self t, hcut _ _ hS h⟩

/-! ## The hard tree near a slot child: what depends on which continuation -/

/-- The degree of the slot child `(j, c)` when the continued slot of its stage is `a`. -/
def slotDegree (s : ℕ) (j : Fin (m s)) (c a : Choice s) : ℕ :=
  if c = a then if j.val + 1 < m s then b s + 1 else k s + 1 else 1

/-- The neighbours of the slot child `(j, c)`, when the continued slot of its stage is `a`
and its parent is `par`. -/
def slotNbr (s : ℕ) (j : Fin (m s)) (c a : Choice s) (par : Node s)
    (p : Fin (k s + 2)) : Node s :=
  if hp : p.val < slotDegree s j c a then
    if hzero : p.val = 0 then par
    else if hc : c = a then
      if hj : j.val + 1 < m s then
        Sum.inr (Sum.inl (⟨j.val + 1, hj⟩,
          ⟨p.val - 1, by simp [slotDegree, hc, hj] at hp; omega⟩))
      else Sum.inr (Sum.inr ⟨p.val - 1, by simp [slotDegree, hc, hj] at hp; omega⟩)
    else Sum.inr (Sum.inl (j, c))
  else Sum.inr (Sum.inl (j, c))

/-- The degree of the slot child `(j, c)` in the hard tree of the word `σ` is `slotDegree s j c (σ j)`: it depends on `σ` only through the continued slot `σ j` at stage `j`. -/
theorem hardDegree_slot (s : ℕ) (σ : Word s) (j : Fin (m s)) (c : Choice s) :
    hardDegree s σ (Sum.inr (Sum.inl (j, c))) = slotDegree s j c (σ j) := rfl

/-- The neighbours of the slot child `(j, c)` in the hard tree of the word `σ` are given by `slotNbr s j c (σ j) (mainBefore s σ j)`, where `hs : 1 ≤ s` is the hypothesis `hardNbr` requires and `mainBefore s σ j` is the parent of `(j, c)`; `σ` enters only through the continued slot `σ j`. -/
theorem hardNbr_slot (s : ℕ) (σ : Word s) (hs : 1 ≤ s) (j : Fin (m s)) (c : Choice s) :
    hardNbr s σ hs (Sum.inr (Sum.inl (j, c))) = slotNbr s j c (σ j) (mainBefore s σ j) := rfl

/-- The neighbours of `root s` are the same in the hard trees of any two words `σ` and `σ'` (with `hs : 1 ≤ s` as `hardNbr` requires): the root's children are determined by the port alone, not by the word. -/
theorem hardNbr_root_indep (s : ℕ) (σ σ' : Word s) (hs : 1 ≤ s) :
    hardNbr s σ hs (root s) = hardNbr s σ' hs (root s) := rfl

/-- **The arrival ports do not depend on the continuations.** -/
theorem hardRev_indep (s : ℕ) (σ σ' : Word s) (hs : 1 ≤ s) (v : Node s) :
    hardRev s σ hs v = hardRev s σ' hs v := by
  funext p
  rcases v with a | (⟨j, c⟩ | l)
  · rfl
  · have h0 : 0 < hardDegree s σ (Sum.inr (Sum.inl (j, c))) := hardDegree_pos s σ _
    have h0' : 0 < hardDegree s σ' (Sum.inr (Sum.inl (j, c))) := hardDegree_pos s σ' _
    unfold hardRev
    by_cases hz : p.val = 0
    · rw [dite_eq_left (by omega), dite_eq_left (by omega)]
    · split_ifs <;> simp_all
  · rfl

/-- The parent of a stage's main node depends only on the earlier continuations. -/
theorem mainBefore_congr (s : ℕ) (σ σ' : Word s) (j : Fin (m s))
    (h : ∀ i : Fin (m s), i.val < j.val → σ i = σ' i) :
    mainBefore s σ j = mainBefore s σ' j := by
  unfold mainBefore
  split
  · rfl
  · next hj =>
    rw [h ⟨j.val - 1, by omega⟩ (by simp only; omega)]

/-- The main-path node `mainAfter s σ j`, the word node `(j, σ j)`, lies at level `j.val + 1`. -/
theorem level_mainAfter (s : ℕ) (σ : Word s) (j : Fin (m s)) :
    level s (mainAfter s σ j) = j.val + 1 := rfl

/-- The root of the hard instance lies at level `0`. -/
theorem level_root (s : ℕ) : level s (root s) = 0 := rfl

/-- The main-path node `mainAfter s σ j` is never `root s`: it is a word node in the `Sum.inr` summand of `Node s`, while `root s` is the `Sum.inl` summand. -/
theorem mainAfter_ne_root (s : ℕ) (σ : Word s) (j : Fin (m s)) :
    mainAfter s σ j ≠ root s := by
  simp [mainAfter, root]

/-- The parent of the main-path node `mainAfter s σ j` is its predecessor `mainBefore s σ j` on the main path determined by `σ` (with `hs : 1 ≤ s` as `parent` requires). -/
theorem parent_mainAfter (s : ℕ) (σ : Word s) (hs : 1 ≤ s) (j : Fin (m s)) :
    parent s σ hs (mainAfter s σ j) = mainBefore s σ j := rfl

/-- For a non-root node `v` (`hv : v ≠ root s`), the parent of `v` lies exactly one level below `v`: `level s (parent s σ hs v) + 1 = level s v`, with `hs : 1 ≤ s` as `parent` requires. -/
theorem level_parent_succ (s : ℕ) (σ : Word s) (hs : 1 ≤ s)
    (v : Node s) (hv : v ≠ root s) :
    level s (parent s σ hs v) + 1 = level s v := by
  rcases v with a | (⟨j,c⟩ | l)
  · cases a; exact (hv rfl).elim
  · change level s (mainBefore s σ j) + 1 = j.val + 1
    rw [level_mainBefore]
  · simp only [parent, lastMain, mainAfter, level]
    have hm : 0 < m s := by simp [m]; omega
    omega

/-- Every parent is the root or a main node. -/
theorem parent_main (s : ℕ) (σ : Word s) (hs : 1 ≤ s) (y : Node s) (hy : y ≠ root s) :
    parent s σ hs y = root s ∨ ∃ j, parent s σ hs y = mainAfter s σ j := by
  rcases y with a | (⟨j, c⟩ | l)
  · cases a; exact (hy rfl).elim
  · change mainBefore s σ j = root s ∨ ∃ j', mainBefore s σ j = mainAfter s σ j'
    unfold mainBefore
    split
    · exact Or.inl rfl
    · next hj => exact Or.inr ⟨⟨j.val - 1, by omega⟩, rfl⟩
  · exact Or.inr ⟨_, rfl⟩

/-- Taking port `p` from `v` either does nothing, when `p` is invalid and `hardNbr s σ hs v p = v`, or moves to a node adjacent to `v` in the parent graph `parentGraph s σ hs` (`hs : 1 ≤ s` as `hardNbr` requires). -/
theorem hardNbr_cases (s : ℕ) (σ : Word s) (hs : 1 ≤ s) (v : Node s) (p : Fin (k s + 2)) :
    hardNbr s σ hs v p = v ∨ (parentGraph s σ hs).Adj v (hardNbr s σ hs v p) := by
  by_cases hp : p.val < hardDegree s σ v
  · exact Or.inr (hardNbr_adj s σ hs v p hp)
  · exact Or.inl (hardNbr_invalid s σ hs v p hp)

/-- A neighbour reached by one port from `v` lies at level at most `level s v + 1`: by `hardNbr_cases` it is either `v` itself or a parent or child of `v` in `parentGraph s σ hs`, and by `level_parent_succ` a parent is one level below and a child one level above.  `hs : 1 ≤ s` is the hypothesis `hardNbr` and `parent` require. -/
theorem hardNbr_level_le (s : ℕ) (σ : Word s) (hs : 1 ≤ s)
    (v : Node s) (port : Fin (k s + 2)) :
    level s (hardNbr s σ hs v port) ≤ level s v + 1 := by
  rcases hardNbr_cases s σ hs v port with h | h
  · rw [h]; omega
  · rcases h with ⟨hv, hp⟩ | ⟨hw, hp⟩
    · rw [← hp]
      have hl := level_parent_succ s σ hs v hv
      omega
    · have hl := level_parent_succ s σ hs (hardNbr s σ hs v port) hw
      rw [hp] at hl
      omega

/-! ## Side children are leaves; a main node's subtree is entered from its parent -/

/-- A side child (not the continued one) has one valid port, to its parent. -/
theorem leaf_nbr (s : ℕ) (σ : Word s) (hs : 1 ≤ s) (j : Fin (m s)) (c : Choice s)
    (hc : c ≠ σ j) (p : Fin (k s + 2)) :
    hardNbr s σ hs (Sum.inr (Sum.inl (j, c))) p = Sum.inr (Sum.inl (j, c)) ∨
      hardNbr s σ hs (Sum.inr (Sum.inl (j, c))) p = mainBefore s σ j := by
  by_cases hz : p.val = 0
  · exact Or.inr (hardNbr_slot_zero s σ hs j c p hz)
  · left
    apply hardNbr_invalid
    rw [hardDegree_slot]
    simp only [slotDegree, hc, ↓reduceIte]
    omega

/-- A side child is entered only from its parent. -/
theorem leaf_entry (s : ℕ) (σ : Word s) (hs : 1 ≤ s) (j : Fin (m s)) (c : Choice s)
    (hc : c ≠ σ j) (w : Node s) (p : Fin (k s + 2))
    (hw : w ≠ Sum.inr (Sum.inl (j, c)))
    (hx : hardNbr s σ hs w p = Sum.inr (Sum.inl (j, c))) :
    w = mainBefore s σ j := by
  rcases hardNbr_cases s σ hs w p with h | h
  · rw [h] at hx; exact absurd hx hw
  · rw [hx] at h
    rcases h with ⟨hwr, hpar⟩ | ⟨_, hpar⟩
    · exfalso
      rcases parent_main s σ hs w hwr with h0 | ⟨j', h'⟩
      · rw [h0] at hpar; simp [root] at hpar
      · rw [h'] at hpar
        simp only [mainAfter, Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq] at hpar
        obtain ⟨hj, hcj⟩ := hpar
        subst hj
        exact hc hcj.symm
    · exact hpar.symm

/-- The **subtree of a main node**: the node itself and every node two levels further down. -/
def Below (s : ℕ) (σ : Word s) (j : Fin (m s)) (x : Node s) : Prop :=
  x = mainAfter s σ j ∨ j.val + 2 ≤ level s x

/-- The root is not `Below s σ j`: it is not `mainAfter s σ j` (see `mainAfter_ne_root`), and its level `0` is below `j.val + 2`, so the second clause of `Below` fails as well. -/
theorem root_not_below (s : ℕ) (σ : Word s) (j : Fin (m s)) : ¬ Below s σ j (root s) := by
  rintro (h | h)
  · exact mainAfter_ne_root s σ j h.symm
  · rw [level_root] at h; omega

/-- **The subtree of a main node is entered only from its parent.** -/
theorem subtree_entry (s : ℕ) (σ : Word s) (hs : 1 ≤ s) (j : Fin (m s))
    (w : Node s) (p : Fin (k s + 2)) (hw : ¬ Below s σ j w)
    (hx : Below s σ j (hardNbr s σ hs w p)) :
    w = mainBefore s σ j := by
  have hw1 : w ≠ mainAfter s σ j := fun h => hw (Or.inl h)
  have hw2 : level s w < j.val + 2 := by
    by_contra h; exact hw (Or.inr (by omega))
  rcases hardNbr_cases s σ hs w p with h | h
  · rw [h] at hx; exact absurd hx hw
  · rcases h with ⟨hwr, hpar⟩ | ⟨hxr, hpar⟩
    · exfalso
      have hl := level_parent_succ s σ hs w hwr
      rw [hpar] at hl
      rcases hx with hx | hx
      · rw [hx, level_mainAfter] at hl; omega
      · omega
    · rcases hx with hx | hx
      · rw [hx, parent_mainAfter] at hpar; exact hpar.symm
      · exfalso
        have hl := level_parent_succ s σ hs _ hxr
        rw [hpar] at hl
        rcases parent_main s σ hs _ hxr with h0 | ⟨j', h'⟩
        · rw [hpar] at h0
          have hw0 : level s w = 0 := by rw [h0]; rfl
          omega
        · rw [hpar] at h'
          have hlw : level s w = j'.val + 1 := by rw [h']; rfl
          have hj : j' = j := Fin.ext (by omega)
          subst hj
          exact hw1 h'

/-! ## The frontier dummy of a prefix -/

/-- Extend a prefix with arbitrary (zero) continuations. -/
def extendWord (s : ℕ) (p : List (Choice s)) : Word s :=
  fun j => (p[j.val]?).getD ⟨0, by simp [b, k]⟩

/-- **The dummy tree `U(p)` of a prefix**: the hard tree of the prefix in which every child
of the stage `p.length` is a leaf.  Ports beyond the region the isolated run can reach are
immaterial; only local port data are needed, not a port graph. -/
noncomputable def frontierPorts (s : ℕ) (p : List (Choice s)) (hs : 1 ≤ s) :
    LocalPorts (Node s) (k s + 2) where
  degree v := match v with
    | .inr (.inl (j, _)) => if j.val = p.length then 1 else hardDegree s (extendWord s p) v
    | _ => hardDegree s (extendWord s p) v
  nbr v port := match v with
    | .inr (.inl (j, _)) =>
        if j.val = p.length ∧ port.val ≠ 0 then v
        else hardNbr s (extendWord s p) hs v port
    | _ => hardNbr s (extendWord s p) hs v port
  rev := hardRev s (extendWord s p) hs
  lab := hardLab s

/-- The dummy run stays at the levels up to the frontier. -/
theorem frontierPorts_closed (s : ℕ) (p : List (Choice s)) (hs : 1 ≤ s)
    (hlen : p.length < m s) (v : Node s) (port : Fin (k s + 2))
    (hv : level s v ≤ p.length + 1) :
    level s ((frontierPorts s p hs).nbr v port) ≤ p.length + 1 := by
  rcases v with a | (⟨j,c⟩ | l)
  · cases a
    change level s (hardNbr s (extendWord s p) hs (root s) port) ≤ _
    have h := hardNbr_level_le s (extendWord s p) hs (root s) port
    rw [level_root] at h
    omega
  · by_cases hj : j.val = p.length
    · by_cases hz : port.val = 0
      · have he : (frontierPorts s p hs).nbr (Sum.inr (Sum.inl (j, c))) port =
            hardNbr s (extendWord s p) hs (Sum.inr (Sum.inl (j, c))) port := by
          change (if j.val = p.length ∧ port.val ≠ 0 then _ else _) = _
          rw [ite_eq_right (by omega)]
        rw [he, hardNbr_slot_zero s (extendWord s p) hs j c port hz, level_mainBefore]
        omega
      · have he : (frontierPorts s p hs).nbr (Sum.inr (Sum.inl (j, c))) port =
            Sum.inr (Sum.inl (j, c)) := by
          change (if j.val = p.length ∧ port.val ≠ 0 then _ else _) = _
          rw [ite_eq_left ⟨hj, hz⟩]
        rw [he]; exact hv
    · have he : (frontierPorts s p hs).nbr (Sum.inr (Sum.inl (j, c))) port =
          hardNbr s (extendWord s p) hs (Sum.inr (Sum.inl (j, c))) port := by
        change (if j.val = p.length ∧ port.val ≠ 0 then _ else _) = _
        rw [ite_eq_right (by omega)]
      rw [he]
      have h := hardNbr_level_le s (extendWord s p) hs (Sum.inr (Sum.inl (j,c))) port
      change j.val + 1 ≤ p.length + 1 at hv
      change level s _ ≤ j.val + 1 + 1 at h
      omega
  · change m s + 1 ≤ p.length + 1 at hv
    omega

theorem length_take_ofFn (s : ℕ) (σ : Word s) (j : Fin (m s)) :
    ((List.ofFn σ).take j.val).length = j.val := by
  simp only [List.length_take, List.length_ofFn]
  have := j.isLt
  omega

theorem extendWord_take (s : ℕ) (σ : Word s) (j i : Fin (m s)) (hi : i.val < j.val) :
    extendWord s ((List.ofFn σ).take j.val) i = σ i := by
  simp [extendWord, hi]

/-- **The boundary embedding.**  On the levels up to the frontier, the dummy of the prefix
of `σ` and the completed tree of `σ` have the same degrees, arrival ports and neighbours,
except at the continued child. -/
theorem frontierPorts_match (s : ℕ) (hs : 1 ≤ s) (σ : Word s) (j : Fin (m s))
    (v : Node s) (hv : level s v ≤ j.val + 1) (hz : v ≠ mainAfter s σ j) :
    (frontierPorts s ((List.ofFn σ).take j.val) hs).degree v =
        (asLocalPorts (hardGraph s σ hs) (hardLab s)).degree v ∧
      (frontierPorts s ((List.ofFn σ).take j.val) hs).rev v =
        (asLocalPorts (hardGraph s σ hs) (hardLab s)).rev v ∧
      (frontierPorts s ((List.ofFn σ).take j.val) hs).nbr v =
        (asLocalPorts (hardGraph s σ hs) (hardLab s)).nbr v ∧
      (frontierPorts s ((List.ofFn σ).take j.val) hs).lab v =
        (asLocalPorts (hardGraph s σ hs) (hardLab s)).lab v := by
  set p := (List.ofFn σ).take j.val with hpdef
  have hlen : p.length = j.val := length_take_ofFn s σ j
  have hagree : ∀ i : Fin (m s), i.val < j.val → extendWord s p i = σ i :=
    fun i hi => extendWord_take s σ j i hi
  refine ⟨?_, hardRev_indep s _ σ hs v, ?_, rfl⟩
  · rcases v with a | (⟨j', c⟩ | l)
    · cases a; rfl
    · change (if j'.val = p.length then 1
        else hardDegree s (extendWord s p) (Sum.inr (Sum.inl (j', c)))) =
        hardDegree s σ (Sum.inr (Sum.inl (j', c)))
      by_cases hj : j'.val = j.val
      · have hj' : j' = j := Fin.ext hj
        subst hj'
        have hc : c ≠ σ j' := fun h => hz (by rw [h]; rfl)
        rw [ite_eq_left (by omega), hardDegree_slot]
        simp [slotDegree, hc]
      · have hlt : j'.val < j.val := by change j'.val + 1 ≤ j.val + 1 at hv; omega
        rw [ite_eq_right (by omega), hardDegree_slot, hardDegree_slot, hagree j' hlt]
    · exfalso
      change m s + 1 ≤ j.val + 1 at hv
      have := j.isLt
      omega
  · funext port
    rcases v with a | (⟨j', c⟩ | l)
    · cases a; rfl
    · change (if j'.val = p.length ∧ port.val ≠ 0 then Sum.inr (Sum.inl (j', c))
        else hardNbr s (extendWord s p) hs (Sum.inr (Sum.inl (j', c))) port) =
        hardNbr s σ hs (Sum.inr (Sum.inl (j', c))) port
      have hmb : mainBefore s (extendWord s p) j' = mainBefore s σ j' := by
        change j'.val + 1 ≤ j.val + 1 at hv
        exact mainBefore_congr s _ σ j' (fun i hi => hagree i (by omega))
      by_cases hj : j'.val = j.val
      · have hj' : j' = j := Fin.ext hj
        subst hj'
        have hc : c ≠ σ j' := fun h => hz (by rw [h]; rfl)
        by_cases hz0 : port.val = 0
        · rw [ite_eq_right (by omega), hardNbr_slot_zero s _ hs j' c port hz0,
            hardNbr_slot_zero s _ hs j' c port hz0, hmb]
        · rw [ite_eq_left ⟨by omega, hz0⟩]
          symm
          apply hardNbr_invalid
          rw [hardDegree_slot]
          simp only [slotDegree, hc, ↓reduceIte]
          omega
      · have hlt : j'.val < j.val := by change j'.val + 1 ≤ j.val + 1 at hv; omega
        rw [ite_eq_right (by omega), hardNbr_slot, hardNbr_slot, hagree j' hlt, hmb]
    · exfalso
      change m s + 1 ≤ j.val + 1 at hv
      have := j.isLt
      omega

end MobilityMatters.Survey.CollaborativeExploration.TreeSilentHardTree

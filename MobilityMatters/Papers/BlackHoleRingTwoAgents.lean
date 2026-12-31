module

public import MobilityMatters.Papers.BlackHoleModel

@[expose] public section

/-!
# Two agents locate the black hole on every ring of known size, whatever its port labelling

In the papers' asynchronous model (`Papers/BlackHoleModel.lean`: whiteboards accessed in
mutual exclusion, fair adversarial schedules, explicit termination with a path to the black
hole), two agents solve black hole search on every ring of `n ≥ 3` nodes (`n` known), for
**every port labelling**, every home base `h`, every black hole `b ≠ h` and every fair
schedule: `two_agents_solve_ringL`, with its coded form `two_agents_solve_ringL_coded`
(states and whiteboards coded by natural numbers, `ringProtocolCoded`).  The oriented ring
`ring n` of the model is the special case `lab = fun _ => 0` (`net_ring_eq`):
`two_agents_solve_ring`, `two_agents_solve_ring_coded`.

## The labelled rings (`ringL`)

`ringL n hn lab`: nodes `ZMod n`, degree 2; at `x` the port `lab x` leads to `x + 1`, the
other port `oth (lab x)` to `x - 1`; the return port is `oth (lab (x+1))` resp.
`lab (x-1)`.  Every port labelling of the `n`-cycle is of this form.  Simple
(`ringL_noLoops`) and 2-connected (`ringL_twoConnected`).

## The protocol (`ringProtocol`, `actF`)

State `St = (id, out, c, d, nxt)`: `c` = number of new nodes found safe, `d` = distance from
home of the node it stands at or is heading to, `nxt` = the port sequence from home to the
node at distance `c + 1` on its side (initially `[id]`).  Whiteboards hold `(a₀, a₁) : ℕ × ℕ`,
initially `(0,0)`; only the home base's whiteboard is ever changed.  Agent `i` leaves home
through home's port `i`, so it walks in the direction `dir (lab h) i` (`+1` if `i = lab h`,
else `-1`): the two agents go opposite ways.  Away from home the ports are read off the entry
port `e` of the view.

* **home** (`out = false`, `d = 0`): write `aᵢ := c`, read `a_{1-i}`; if
  `n - 2 ≤ c + a_{1-i}` stop with output `nxt`, else go out through port `i`
  (`out := true`, `d := 1`).
* **out** at distance `d`, entered through `e`: if `d = c + 1` (a new node, now known safe)
  then `c := c + 1`, `nxt := nxt ++ [oth e]`, `out := false`, `d := c` (the old `c`), leave
  through `e`; else `d := d + 1`, leave through `oth e`.
* **back** at distance `d ≥ 1`, entered through `e`: `d := d - 1`, leave through `oth e`.

Out and back actions write back the whiteboard they read.  There is no separate `home`
phase: the initial state and the state of an agent back at home is `out = false, d = 0`.

## The proof, step by step

Let `bh i` be the distance of the black hole from home in direction `i`, `mm i = bh i - 1`
(`mm_sum`: `mm 0 + mm 1 + 2 = n`; `node_eq_b_iff`: the node at distance `d < n` in direction
`i` is `b` iff `d = bh i`).

1. **Positions and ports** (`AgOK`: fields `hhere`, `htr`, `hc`): an agent at a node stands
   at `node lab h i d`, and its entry port leads one step back towards home (out) or one step
   away from home (back, `d ≥ 1`); in transit it left `node (d ∓ 1)` by a port leading to
   `node d`; `c ≤ mm i`; it moves out only to distance `≤ c + 1`.  The port facts use
   `rn_nbr_oth` (the two ports of a node lead to its two neighbours), `rn_rev`,
   `rn_nbr_home`.
2. **Reports and path** (`AgOK.ha`, `AgOK.haeq`, `AgOK.hpath`): the home whiteboard's entry
   `aᵢ ≤ c`, with equality in phase out; `follow h nxt = node (c + 1)` (`follow_append`).
3. **Stopping is correct** (`good_here`, the stop case; `AgOK.hdone`): a stopping agent has
   `c + a_{1-i} ≥ n - 2`, hence `c = mm i`, and its output `nxt` leads from `h` to
   `node (mm i + 1) = b`.
4. **At most one agent dies** (`Doom`, `Inv`, `inv_glue`): an agent is *doomed* when it is out
   with `c = mm i` (a dead agent is doomed, `AgOK.hdead`); not both are doomed, because an
   agent becomes doomed only by a home action that reads `a_{1-i} < mm (1-i)`, while a doomed
   agent has `a = c = mm`.
5. **Liveness** (`mu`, `tau`, `live`, `mu_le`): every action of an agent that is neither dead
   nor stopped increases the bounded measure `c * (4n + 4) + tau`; by fairness
   (`count_unbounded`) both agents are eventually dead or stopped, by 4 one is alive, and by 3
   its output is correct (`two_agents_solve_ringL`).

The invariant `Inv` is established by `inv_init`, preserved by `inv_step` (cases
`good_here`, `good_transit`), and holds along every run (`inv_run`).

## Assumptions

Rings `ringL n hn lab` with every port labelling `lab`; `n ≥ 3` known to the protocol
(`ringProtocol n`), the labelling unknown to it; two agents with distinct identifiers `0` and
`1` (`init k` takes `k % 2`) starting at the home base; whiteboards of unbounded size (two
natural numbers); the black hole anywhere but the home base.
-/

namespace MobilityMatters.Papers.BlackHoleRingTwoAgents

open MobilityMatters.Graphs.AgentsRound MobilityMatters.Papers.BlackHoleModel

/-! ## The protocol -/

/-- The state of an agent: its identifier, its phase (`out = true`: walking away from home),
the number `c` of new nodes it has found safe, the distance `d` from home of the node where it
stands (or, in transit, of the node it is heading to), and the port sequence `nxt` from home
to the node at distance `c + 1` on its side. -/
structure St where
  /-- the identifier (agent `i` leaves home through the port `i` of home) -/
  id : Fin 2
  /-- the phase: `true` = out, `false` = back (home when `d = 0`) -/
  out : Bool
  /-- the number of new nodes found safe -/
  c : ℕ
  /-- the distance from home -/
  d : ℕ
  /-- the path from home to the first node not known to be safe -/
  nxt : List (Fin 2)
  deriving DecidableEq

/-- The other agent, and the other port of a ring node. -/
def oth (i : Fin 2) : Fin 2 := ⟨1 - i.val, by omega⟩

/-- The entry of agent `i` on a whiteboard `(a₀, a₁)`. -/
def get (w : ℕ × ℕ) (i : Fin 2) : ℕ := if i.val = 0 then w.1 else w.2

/-- Writing the entry of agent `i`. -/
def put (w : ℕ × ℕ) (i : Fin 2) (x : ℕ) : ℕ × ℕ := if i.val = 0 then (x, w.2) else (w.1, x)

/-- One atomic action, from the state, the entry port and the whiteboard of the current
node.  Away from home the ports used are read off the entry port `e`: going on (out, or back)
leaves through `oth e`, turning back at a new node leaves through `e`. -/
def actF (n : ℕ) (s : St) (en : Option (Fin 2)) (w : ℕ × ℕ) : St × (ℕ × ℕ) × Action 2 :=
  let e := en.getD 0
  if s.out then
    if s.d = s.c + 1 then
      ({ s with out := false, c := s.c + 1, d := s.c, nxt := s.nxt ++ [oth e] }, w, .go e)
    else ({ s with d := s.d + 1 }, w, .go (oth e))
  else if s.d = 0 then
    if n - 2 ≤ s.c + get w (oth s.id) then (s, put w s.id s.c, .stop s.nxt)
    else ({ s with out := true, d := 1 }, put w s.id s.c, .go s.id)
  else ({ s with d := s.d - 1 }, w, .go (oth e))

/-- The initial state of the agent with identifier `i`. -/
def st0 (i : Fin 2) : St := ⟨i, false, 0, 0, [i]⟩

/-- **The two-agent protocol for the rings of `n` nodes.** -/
def ringProtocol (n : ℕ) : Protocol St (ℕ × ℕ) 2 where
  init k := st0 ⟨k % 2, Nat.mod_lt _ (by norm_num)⟩
  board0 := (0, 0)
  act s v := actF n s v.entry v.board

/-! ## Basic facts -/

lemma oth_ne (i : Fin 2) : oth i ≠ i := by fin_cases i <;> decide

lemma oth_oth (i : Fin 2) : oth (oth i) = i := by fin_cases i <;> decide

lemma fin2_cases (i j : Fin 2) : i = j ∨ i = oth j := by
  fin_cases i <;> fin_cases j <;> decide

@[simp] lemma get_put_self (w : ℕ × ℕ) (i : Fin 2) (x : ℕ) : get (put w i x) i = x := by
  fin_cases i <;> simp [get, put]

@[simp] lemma get_put_oth (w : ℕ × ℕ) (i : Fin 2) (x : ℕ) :
    get (put w i x) (oth i) = get w (oth i) := by
  fin_cases i <;> simp [get, put, oth]

lemma follow_append {V : Type*} {D : ℕ} (N : Net V D) (x : V) (l₁ l₂ : List (Fin D)) :
    follow N x (l₁ ++ l₂) = (follow N x l₁).bind (fun y => follow N y l₂) := by
  induction l₁ generalizing x with
  | nil => simp [follow]
  | cons p ps ih =>
    simp only [List.cons_append, follow]
    split_ifs <;> simp [ih]

variable {n : ℕ}

/-! ## The rings with every port labelling -/

/-- The ring of `n ≥ 3` nodes with the port labelling `lab`: at the node `x`, the port
`lab x` leads to `x + 1` and the other port to `x - 1`.  Every port labelling of the
`n`-cycle is of this form. -/
def ringL (n : ℕ) (hn : 3 ≤ n) (lab : ZMod n → Fin 2) : PortGraph (ZMod n) 2 where
  degree := fun _ => 2
  degree_le := fun _ => le_rfl
  nbr := fun x p => if p = lab x then x + 1 else x - 1
  nbr_inj := by
    intro x p q _ _ hpq
    have h2 : ((2 : ℕ) : ZMod n) ≠ 0 := zmod_natCast_ne_zero (by norm_num) (by omega)
    have hA : x + 1 ≠ x - 1 := by intro h; apply h2; push_cast; linear_combination h
    rcases fin2_cases p (lab x) with hp | hp <;> rcases fin2_cases q (lab x) with hq | hq
    · exact absurd (hp.trans hq.symm) hpq
    · rw [hp, hq]; simpa [oth_ne] using hA
    · rw [hp, hq]; simpa [oth_ne] using hA.symm
    · exact absurd (hp.trans hq.symm) hpq
  rev := fun x p => if p = lab x then oth (lab (x + 1)) else lab (x - 1)
  rev_valid := fun _ _ _ => Fin.isLt _
  rev_spec := by
    intro x p _
    by_cases hp : p = lab x
    · simp [hp, oth_ne]
    · simp [hp]

variable (hn : 3 ≤ n) (lab : ZMod n → Fin 2)

lemma ringL_noLoops : NoLoops (ringL n hn lab) := by
  intro x p _
  have h1 : ((1 : ℕ) : ZMod n) ≠ 0 := zmod_natCast_ne_zero (by norm_num) (by omega)
  show (if p = lab x then x + 1 else x - 1) ≠ x
  split_ifs
  · intro h; apply h1; push_cast; linear_combination h
  · intro h; apply h1; push_cast; linear_combination -h

/-- **The labelled ring is 2-connected**: removing a node `z`, every other node reaches `z + 1`
by walking backwards. -/
lemma ringL_twoConnected [NeZero n] : TwoConnected (ringL n hn lab) := by
  have : Fact (1 < n) := ⟨by omega⟩
  refine ⟨by rw [ZMod.card]; exact hn, ?_⟩
  intro z x y hx hy
  set R : ZMod n → ZMod n → Prop := fun a c => a ≠ z ∧ c ≠ z ∧ Adj (ringL n hn lab) a c
  have adj_back : ∀ a, Adj (ringL n hn lab) a (a - 1) := fun a =>
    ⟨oth (lab a), Fin.isLt _,
      show (if oth (lab a) = lab a then a + 1 else a - 1) = a - 1 by simp [oth_ne]⟩
  have walk : ∀ d : ℕ, ∀ a, a ≠ z → (a - (z + 1)).val = d →
      Relation.ReflTransGen R a (z + 1) := by
    intro d
    induction d with
    | zero =>
      intro a _ hd
      rw [ZMod.val_eq_zero, sub_eq_zero] at hd
      rw [hd]
    | succ d ih =>
      intro a ha hd
      have ha1 : a - 1 ≠ z := by
        intro h
        have : a - (z + 1) = 0 := by rw [← h]; ring
        rw [this, ZMod.val_zero] at hd; omega
      have hv : (a - 1 - (z + 1)).val = d := by
        have : a - 1 - (z + 1) = (a - (z + 1)) - 1 := by ring
        rw [this, ZMod.val_sub (by rw [ZMod.val_one, hd]; omega), ZMod.val_one, hd]; rfl
      exact Relation.ReflTransGen.head ⟨ha, ha1, adj_back a⟩ (ih (a - 1) ha1 hv)
  have back : ∀ a c, Relation.ReflTransGen R a c → Relation.ReflTransGen R c a := by
    intro a c h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hbc ih =>
      obtain ⟨hb, hc, p, hp, rfl⟩ := hbc
      exact Relation.ReflTransGen.head ⟨hc, hb, (ringL n hn lab).rev _ p,
        (ringL n hn lab).rev_valid _ p hp, (ringL n hn lab).rev_spec _ p hp⟩ ih
  exact (walk _ x hx rfl).trans (back _ _ (walk _ y hy rfl))

/-- The oriented ring of the model is the labelled ring with `lab = fun _ => 0`: they have
the same network. -/
lemma net_ring_eq : net (ring n hn 2 le_rfl) = net (ringL n hn (fun _ => 0)) := by
  simp only [net]
  congr 1
  · funext x p; fin_cases p <;> rfl
  · funext x p; fin_cases p <;> rfl

/-- The network of the labelled ring. -/
abbrev RN : Net (ZMod n) 2 := net (ringL n hn lab)

/-- The direction (`±1`) of agent `i` when the port `ℓ` of home leads to `home + 1`. -/
def dir (ℓ i : Fin 2) : ZMod n := if i = ℓ then 1 else -1

lemma dir_mul_self (ℓ i : Fin 2) : (dir ℓ i : ZMod n) * dir ℓ i = 1 := by
  unfold dir; split_ifs <;> simp

lemma dir_oth (ℓ i : Fin 2) : (dir ℓ (oth i) : ZMod n) = - dir ℓ i := by
  unfold dir
  rcases fin2_cases i ℓ with rfl | rfl
  · simp [oth_ne]
  · simp [oth_oth, oth_ne]

/-- The node at distance `d` from home `h` in the direction of agent `i`. -/
def node (h : ZMod n) (i : Fin 2) (d : ℕ) : ZMod n := h + dir (lab h) i * (d : ZMod n)

@[simp] lemma node_zero (h : ZMod n) (i : Fin 2) : node lab h i 0 = h := by simp [node]

lemma node_fwd (h : ZMod n) (i : Fin 2) (k : ℕ) :
    node lab h i (k + 1) + node lab h i (k + 1) - node lab h i k = node lab h i (k + 2) := by
  simp only [node]; push_cast; ring

lemma node_bwd (h : ZMod n) (i : Fin 2) (k : ℕ) :
    node lab h i (k + 1) + node lab h i (k + 1) - node lab h i (k + 2) = node lab h i k := by
  simp only [node]; push_cast; ring

@[simp] lemma rn_degree (x : ZMod n) : (RN hn lab).degree x = 2 := rfl

/-- The two ports of a node lead to its two neighbours. -/
lemma rn_nbr_oth (x : ZMod n) (e : Fin 2) :
    (RN hn lab).nbr x (oth e) = x + x - (RN hn lab).nbr x e := by
  show (if oth e = lab x then x + 1 else x - 1) = x + x - (if e = lab x then x + 1 else x - 1)
  rcases fin2_cases e (lab x) with rfl | rfl
  · simp only [oth_ne, ↓reduceIte]; ring
  · simp only [oth_oth, oth_ne, ↓reduceIte]; ring

/-- From home, the port `i` leads one step in the direction of agent `i`. -/
lemma rn_nbr_home (h : ZMod n) (i : Fin 2) : (RN hn lab).nbr h i = node lab h i 1 := by
  show (if i = lab h then h + 1 else h - 1) = node lab h i 1
  unfold node dir; split_ifs <;> simp; ring

lemma rn_rev (x : ZMod n) (p : Fin 2) :
    (RN hn lab).nbr ((RN hn lab).nbr x p) ((RN hn lab).rev x p) = x :=
  (ringL n hn lab).rev_spec x p p.isLt

lemma follow_one (x : ZMod n) (p : Fin 2) :
    follow (RN hn lab) x [p] = some ((RN hn lab).nbr x p) := by
  simp [follow, p.isLt]

lemma afterAct_go (x : ZMod n) (p : Fin 2) : afterAct (RN hn lab) x (.go p) = .transit p := by
  simp [afterAct, p.isLt]

lemma afterAct_stop (x : ZMod n) (o : List (Fin 2)) :
    afterAct (RN hn lab) x (.stop o) = .done o := rfl

/-- The distance of the black hole from home in the direction of agent `i`. -/
def bh (h b : ZMod n) (i : Fin 2) : ℕ := (dir (lab h) i * (b - h)).val

/-- The number of safe nodes agent `i` can find before the black hole. -/
def mm (h b : ZMod n) (i : Fin 2) : ℕ := bh lab h b i - 1

section Dist

variable [NeZero n] (h b : ZMod n)

omit hn in
lemma bh_lt (i : Fin 2) : bh lab h b i < n := ZMod.val_lt _

omit hn [NeZero n] in
lemma bh_pos (hb : b ≠ h) (i : Fin 2) : 1 ≤ bh lab h b i := by
  unfold bh
  rw [Nat.one_le_iff_ne_zero, Ne, ZMod.val_eq_zero]
  intro h0
  apply hb
  have : dir (lab h) i * (dir (lab h) i * (b - h)) = 0 := by rw [h0, mul_zero]
  rw [← mul_assoc, dir_mul_self, one_mul, sub_eq_zero] at this
  exact this

omit hn in
lemma bh_sum (hb : b ≠ h) (i : Fin 2) : bh lab h b i + bh lab h b (oth i) = n := by
  have hX : dir (lab h) i * (b - h) ≠ 0 := by
    intro h0
    have := bh_pos lab h b hb i
    unfold bh at this; rw [h0, ZMod.val_zero] at this; omega
  have hlt := ZMod.val_lt (dir (lab h) i * (b - h))
  unfold bh
  rw [dir_oth, neg_mul, ZMod.neg_val]
  simp only [hX, ↓reduceIte]
  omega

omit hn in
lemma mm_sum (hb : b ≠ h) (i : Fin 2) : mm lab h b i + mm lab h b (oth i) + 2 = n := by
  have := bh_sum lab h b hb i
  have := bh_pos lab h b hb i
  have := bh_pos lab h b hb (oth i)
  unfold mm; omega

omit hn [NeZero n] in
lemma mm_lt (hb : b ≠ h) (i : Fin 2) : mm lab h b i + 1 = bh lab h b i := by
  have := bh_pos lab h b hb i; unfold mm; omega

omit hn in
lemma node_eq_b_iff (i : Fin 2) {d : ℕ} (hd : d < n) : node lab h i d = b ↔ d = bh lab h b i := by
  unfold node bh
  constructor
  · intro hx
    have : (d : ZMod n) = dir (lab h) i * (b - h) := by
      rw [← hx]; rw [add_sub_cancel_left, ← mul_assoc, dir_mul_self, one_mul]
    rw [← this, ZMod.val_natCast_of_lt hd]
  · intro hx
    rw [hx, ZMod.natCast_zmod_val, ← mul_assoc, dir_mul_self, one_mul]
    ring

end Dist

/-- The configurations of the protocol on the ring. -/
abbrev Cfg (n : ℕ) := Config (ZMod n) St (ℕ × ℕ) 2 2

lemma actStep_eq (c : Cfg n) (j : Fin 2) (s' : St) (w' : ℕ × ℕ) (a : Action 2)
    (hr : actF n (c.state j) (c.entry j) (c.board (c.pos j)) = (s', w', a)) :
    actStep (RN hn lab) (ringProtocol n) c j =
      { c with state := Function.update c.state j s'
               board := Function.update c.board (c.pos j) w'
               status := Function.update c.status j (afterAct (RN hn lab) (c.pos j) a) } := by
  have : (ringProtocol n).act (c.state j) (viewOf (RN hn lab) c j) = (s', w', a) := hr
  simp only [actStep, this]
  congr
  exact Subsingleton.elim _ _

/-! ## The invariant -/

section Inv

variable (h b : ZMod n)

/-- The facts about one agent `i`, in state `s` with status `st` at node `x`, entered through
the port `en`, whose entry on the home whiteboard is `a`. -/
structure AgOK (i : Fin 2) (s : St) (st : Status 2) (x : ZMod n) (en : Option (Fin 2))
    (a : ℕ) : Prop where
  hid : s.id = i
  hc : s.c ≤ mm lab h b i
  ha : a ≤ s.c
  haeq : s.out = true → a = s.c
  hpath : follow (RN hn lab) h s.nxt = some (node lab h i (s.c + 1))
  hhere : st = .here → x = node lab h i s.d ∧
    (s.out = true → 1 ≤ s.d ∧ s.d ≤ s.c + 1 ∧ s.d ≤ mm lab h b i ∧
      ∃ e, en = some e ∧ (RN hn lab).nbr x e = node lab h i (s.d - 1)) ∧
    (s.out = false → s.d ≤ s.c ∧
      (1 ≤ s.d → ∃ e, en = some e ∧ (RN hn lab).nbr x e = node lab h i (s.d + 1)))
  htr : ∀ p, st = .transit p →
    (s.out = true → 1 ≤ s.d ∧ s.d ≤ s.c + 1 ∧ x = node lab h i (s.d - 1) ∧
      (RN hn lab).nbr x p = node lab h i s.d) ∧
    (s.out = false → s.d + 1 ≤ s.c ∧ x = node lab h i (s.d + 1) ∧
      (RN hn lab).nbr x p = node lab h i s.d)
  hdead : st = .dead → s.out = true ∧ s.c = mm lab h b i
  hdone : ∀ o, st = .done o → x = h ∧ o = s.nxt ∧ s.out = false ∧ s.c = mm lab h b i

/-- Agent `i` is **doomed**: it is out with all its safe nodes found, so its trip leads into
the black hole (a dead agent is doomed too). -/
def Doom (i : Fin 2) (s : St) : Prop := s.out = true ∧ s.c = mm lab h b i

/-- The facts about agent `i` in the configuration `c`. -/
def AgOf (c : Cfg n) (i : Fin 2) : Prop :=
  AgOK hn lab h b i (c.state i) (c.status i) (c.pos i) (c.entry i) (get (c.board h) i)

/-- **The invariant**: the facts about each agent, and not both agents doomed. -/
def Inv (c : Cfg n) : Prop :=
  (∀ i, AgOf hn lab h b c i) ∧
    ∀ i, ¬ (Doom lab h b i (c.state i) ∧ Doom lab h b (oth i) (c.state (oth i)))

/-- A step of agent `j` preserves the invariant if it leaves the other agent alone, keeps the
facts about `j`, and dooms `j` only when the other agent has not reported all its nodes. -/
lemma inv_glue (c c' : Cfg n) (j : Fin 2) (hI : Inv hn lab h b c)
    (hst : c'.state (oth j) = c.state (oth j)) (hsta : c'.status (oth j) = c.status (oth j))
    (hpos : c'.pos (oth j) = c.pos (oth j)) (hent : c'.entry (oth j) = c.entry (oth j))
    (hbd : get (c'.board h) (oth j) = get (c.board h) (oth j))
    (hok : AgOf hn lab h b c' j)
    (hdoom : Doom lab h b j (c'.state j) →
      Doom lab h b j (c.state j) ∨ get (c.board h) (oth j) < mm lab h b (oth j)) :
    Inv hn lab h b c' := by
  have hother : AgOf hn lab h b c' (oth j) := by
    unfold AgOf; rw [hst, hsta, hpos, hent, hbd]; exact hI.1 (oth j)
  have key : ¬ (Doom lab h b j (c'.state j) ∧ Doom lab h b (oth j) (c'.state (oth j))) := by
    rintro ⟨h1, h2⟩
    rw [hst] at h2
    rcases hdoom h1 with h3 | h3
    · exact hI.2 j ⟨h3, h2⟩
    · have := (hI.1 (oth j)).haeq h2.1
      rw [this, h2.2] at h3; exact lt_irrefl _ h3
  refine ⟨fun i => ?_, fun i => ?_⟩
  · rcases fin2_cases i j with rfl | rfl
    · exact hok
    · exact hother
  · rcases fin2_cases i j with rfl | rfl
    · exact key
    · rw [oth_oth]; exact fun hh => key ⟨hh.2, hh.1⟩

lemma inv_init : Inv hn lab h b (init (k := 2) (ringProtocol n) h) := by
  refine ⟨fun i => ?_, fun i => ?_⟩
  · have hid : (⟨i.val % 2, Nat.mod_lt _ (by norm_num)⟩ : Fin 2) = i :=
      Fin.ext (Nat.mod_eq_of_lt i.isLt)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [init, ringProtocol, st0, hid, get, follow_one, rn_nbr_home]
  · simp [Doom, init, ringProtocol, st0]

/-! ## The measure of progress -/

/-- The position of an agent in its current trip. -/
def tau (s : St) : Status 2 → ℕ
  | .here => if s.out then 2 * s.c + 2 * s.d else 2 * (s.c - s.d)
  | .transit _ => if s.out then 2 * s.c + 2 * s.d - 1 else 2 * (s.c - s.d) - 1
  | _ => 0

/-- **The measure**: it increases with every action of an agent that has not stopped and is
not dead. -/
def mu (n : ℕ) (s : St) (st : Status 2) : ℕ := s.c * (4 * n + 4) + tau s st

/-- The agent has stopped or is dead. -/
def Term (st : Status 2) : Prop := st = .dead ∨ ∃ o, st = .done o

end Inv

/-! ## One step of an agent -/

/-- `omega` after reducing structure projections. -/
macro "om" : tactic => `(tactic| ((try dsimp only at *) <;> omega))

section Step

variable [NeZero n] (h b : ZMod n)

/-- What a step of agent `j` must achieve: the other agent's report is untouched, the facts
about `j` hold, `j` becomes doomed only when the other agent has not reported all its nodes,
and `j` makes progress (or has stopped or died). -/
def Good (c c' : Cfg n) (j : Fin 2) : Prop :=
  get (c'.board h) (oth j) = get (c.board h) (oth j) ∧ AgOf hn lab h b c' j ∧
  (Doom lab h b j (c'.state j) →
    Doom lab h b j (c.state j) ∨ get (c.board h) (oth j) < mm lab h b (oth j)) ∧
  (Term (c'.status j) ∨ mu n (c.state j) (c.status j) < mu n (c'.state j) (c'.status j))

omit [NeZero n] in
lemma mu_jump {c n x : ℕ} (hc : c < n) (hx : x ≤ 4 * c + 2) :
    c * (4 * n + 4) + x < (c + 1) * (4 * n + 4) + 1 := by nlinarith

lemma good_here (hb : b ≠ h) (c : Cfg n) (hI : Inv hn lab h b c) (j : Fin 2)
    (hs : c.status j = .here) :
    Good hn lab h b c (step (RN hn lab) b (ringProtocol n) c (j, true)) j := by
  rw [step_here _ _ _ c j hs]
  have hoth := hI.1 (oth j)
  have hsum := mm_sum lab h b hb j
  obtain ⟨hid, hc, ha, haeq, hpath, hhere, -, -, -⟩ := hI.1 j
  obtain ⟨hx, hho, hhb⟩ := hhere hs
  have hmlt : mm lab h b j + 1 < n := by rw [mm_lt lab h b hb j]; exact bh_lt lab h b j
  generalize hsd : c.state j = s at hid hc ha haeq hpath hx hho hhb
  cases hout : s.out with
  | true =>
    obtain ⟨hd1, hd2, hd3, e, hee, hne⟩ := hho hout
    have haq := haeq hout
    obtain ⟨k, hk⟩ : ∃ k, s.d = k + 1 := ⟨s.d - 1, by om⟩
    rw [hk] at hx hne
    simp only [Nat.add_sub_cancel] at hne
    by_cases hd : s.d = s.c + 1
    · -- a new node is found safe: record the next port, turn back
      have hr : actF n (c.state j) (c.entry j) (c.board (c.pos j)) =
          ({ s with out := false, c := s.c + 1, d := s.c, nxt := s.nxt ++ [oth e] },
            c.board (c.pos j), .go e) := by
        simp [actF, hsd, hout, hd, hee]
      rw [actStep_eq hn lab c j _ _ _ hr]
      simp only [Good, AgOf, Function.update_self, Function.update_eq_self, afterAct_go, hsd]
      have hkc : k = s.c := by om
      subst hkc
      refine ⟨trivial, ⟨hid, by om, by om, by simp, ?_, (by intro hh; cases hh), ?_,
        (by intro hh; cases hh), (by intro o hh; cases hh)⟩,
        (by intro hh; simp [Doom] at hh), Or.inr ?_⟩
      · dsimp only
        rw [follow_append, hpath, Option.bind_some, follow_one, rn_nbr_oth, ← hx, hne, hx,
          node_fwd]
      · intro p hp
        cases hp
        exact ⟨(by intro hh; simp at hh), fun _ => ⟨by om, hx, hne⟩⟩
      · simp only [mu, tau, hs, hout, ite_true, Bool.false_eq_true, ite_false]
        have := mu_jump (n := n) (c := s.c) (x := 2 * s.c + 2 * s.d) (by om) (by om)
        om
    · -- walk on
      have hr : actF n (c.state j) (c.entry j) (c.board (c.pos j)) =
          ({ s with d := s.d + 1 }, c.board (c.pos j), .go (oth e)) := by
        simp [actF, hsd, hout, hd, hee]
      rw [actStep_eq hn lab c j _ _ _ hr]
      simp only [Good, AgOf, Function.update_self, Function.update_eq_self, afterAct_go, hsd]
      refine ⟨trivial, ⟨hid, hc, ha, fun _ => haq, hpath, (by intro hh; cases hh), ?_,
        (by intro hh; cases hh), (by intro o hh; cases hh)⟩,
        (fun hh => Or.inl hh), Or.inr ?_⟩
      · intro p hp
        cases hp
        refine ⟨fun _ => ⟨by om, by om, ?_, ?_⟩, (by intro hh; simp [hout] at hh)⟩
        · dsimp only; rw [hk, hx]; rfl
        · dsimp only; rw [rn_nbr_oth, hne, hx, hk, node_fwd]
      · simp only [mu, tau, hs, hout, ite_true]
        om
  | false =>
    obtain ⟨hdc, hfw⟩ := hhb hout
    by_cases hd0 : s.d = 0
    · have hxh : c.pos j = h := by rw [hx, hd0, node_zero]
      by_cases hstop : n - 2 ≤ s.c + get (c.board h) (oth j)
      · -- stop
        have hr : actF n (c.state j) (c.entry j) (c.board (c.pos j)) =
            (s, put (c.board (c.pos j)) j s.c, .stop s.nxt) := by
          simp [actF, hsd, hout, hd0, hid, hxh, hstop]
        rw [actStep_eq hn lab c j _ _ _ hr]
        simp only [Good, AgOf, Function.update_self, afterAct_stop, hsd, hxh, get_put_oth,
          get_put_self]
        have hcm : s.c = mm lab h b j := by
          have := hoth.ha; have := hoth.hc; omega
        refine ⟨trivial, ⟨hid, hc, le_rfl, (by intro hh; simp [hout] at hh), hpath,
          (by intro hh; cases hh), (by intro p hh; cases hh), (by intro hh; cases hh),
          fun o ho => ⟨rfl, ?_, hout, hcm⟩⟩,
          (by intro hh; simp [Doom, hout] at hh), Or.inl (Or.inr ⟨_, rfl⟩)⟩
        cases ho; rfl
      · -- go out
        have hr : actF n (c.state j) (c.entry j) (c.board (c.pos j)) =
            ({ s with out := true, d := 1 }, put (c.board (c.pos j)) j s.c, .go j) := by
          simp [actF, hsd, hout, hd0, hid, hxh, hstop]
        rw [actStep_eq hn lab c j _ _ _ hr]
        simp only [Good, AgOf, Function.update_self, afterAct_go, hsd, hxh, get_put_oth,
          get_put_self]
        refine ⟨trivial, ⟨hid, hc, le_rfl, fun _ => rfl, hpath, (by intro hh; cases hh),
          ?_, (by intro hh; cases hh), (by intro o hh; cases hh)⟩,
          fun hD => Or.inr ?_, Or.inr ?_⟩
        · intro p hp
          cases hp
          exact ⟨fun _ => ⟨le_rfl, by om, by simp, rn_nbr_home hn lab h j⟩,
            (by intro hh; simp at hh)⟩
        · have := hD.2; simp only at this; omega
        · simp only [mu, tau, hs, hout, hd0, ite_true, Bool.false_eq_true, ite_false]
          omega
    · -- walk back
      obtain ⟨e, hee, hne⟩ := hfw (by om)
      obtain ⟨k, hk⟩ : ∃ k, s.d = k + 1 := ⟨s.d - 1, by om⟩
      rw [hk] at hx hne
      have hr : actF n (c.state j) (c.entry j) (c.board (c.pos j)) =
          ({ s with d := s.d - 1 }, c.board (c.pos j), .go (oth e)) := by
        simp [actF, hsd, hout, hd0, hee]
      rw [actStep_eq hn lab c j _ _ _ hr]
      simp only [Good, AgOf, Function.update_self, Function.update_eq_self, afterAct_go, hsd]
      refine ⟨trivial, ⟨hid, hc, ha, (by intro hh; simp [hout] at hh), hpath,
        (by intro hh; cases hh), ?_, (by intro hh; cases hh), (by intro o hh; cases hh)⟩,
        (by intro hh; simp [Doom, hout] at hh), Or.inr ?_⟩
      · intro p hp
        cases hp
        refine ⟨(by intro hh; simp [hout] at hh), fun _ => ⟨by om, ?_, ?_⟩⟩
        · dsimp only; rw [hk, hx]; rfl
        · dsimp only; rw [rn_nbr_oth, hne, hx, hk, Nat.add_sub_cancel, node_bwd]
      · simp only [mu, tau, hs, hout, Bool.false_eq_true, ite_false]
        om

lemma good_transit (hb : b ≠ h) (c : Cfg n) (hI : Inv hn lab h b c) (j : Fin 2) (p : Fin 2)
    (hs : c.status j = .transit p) :
    Good hn lab h b c (step (RN hn lab) b (ringProtocol n) c (j, true)) j := by
  rw [step_transit _ _ _ c j p hs]
  obtain ⟨hid, hc, ha, haeq, hpath, -, htr, -, -⟩ := hI.1 j
  have hmlt : mm lab h b j + 1 = bh lab h b j := mm_lt lab h b hb j
  have hbl := bh_lt lab h b j
  have hrev := rn_rev hn lab (c.pos j) p
  obtain ⟨hto, htb⟩ := htr p hs
  generalize hsd : c.state j = s at hid hc ha haeq hpath hto htb
  unfold arriveStep
  cases hout : s.out with
  | true =>
    obtain ⟨hd1, hd2, hx, hnp⟩ := hto hout
    rw [hnp] at hrev ⊢
    by_cases hbd : node lab h j s.d = b
    · -- the agent enters the black hole
      simp only [hbd, ↓reduceIte]
      have := (node_eq_b_iff lab h b j (by om)).1 hbd
      simp only [Good, AgOf, Function.update_self, hsd]
      refine ⟨by simp, ⟨hid, hc, ha, haeq, hpath, (by intro hh; cases hh),
        (by intro q hh; cases hh), fun _ => ⟨hout, by om⟩, (by intro o hh; cases hh)⟩,
        (fun hh => Or.inl hh), Or.inl (Or.inl rfl)⟩
    · simp only [hbd, ↓reduceIte]
      have : s.d ≠ bh lab h b j := fun hh => hbd ((node_eq_b_iff lab h b j (by om)).2 hh)
      simp only [Good, AgOf, Function.update_self, hsd]
      refine ⟨by simp, ⟨hid, hc, ha, haeq, hpath, fun _ => ⟨rfl, fun _ => ⟨hd1, hd2, by om,
        _, rfl, by rw [hrev, hx]⟩, (by intro hh; simp [hout] at hh)⟩,
        (by intro q hh; cases hh), (by intro hh; cases hh), (by intro o hh; cases hh)⟩,
        (fun hh => Or.inl hh), Or.inr ?_⟩
      simp only [mu, tau, hs, hout, ite_true]; om
  | false =>
    obtain ⟨hd1, hx, hnp⟩ := htb hout
    rw [hnp] at hrev ⊢
    have hbd : node lab h j s.d ≠ b := fun hh => by
      have := (node_eq_b_iff lab h b j (by om)).1 hh; om
    simp only [hbd, ↓reduceIte]
    simp only [Good, AgOf, Function.update_self, hsd]
    refine ⟨by simp, ⟨hid, hc, ha, haeq, hpath, fun _ => ⟨rfl, (by intro hh; simp [hout] at hh),
      fun _ => ⟨by om, fun _ => ⟨_, rfl, by rw [hrev, hx]⟩⟩⟩, (by intro q hh; cases hh),
      (by intro hh; cases hh), (by intro o hh; cases hh)⟩, (fun hh => Or.inl hh), Or.inr ?_⟩
    simp only [mu, tau, hs, hout, Bool.false_eq_true, ite_false]; om

end Step

/-! ## Every step preserves the invariant -/

section Run

variable [NeZero n] (h b : ZMod n)

omit [NeZero n] in
lemma inv_of_good (c : Cfg n) (hI : Inv hn lab h b c) (j : Fin 2)
    (hG : Good hn lab h b c (step (RN hn lab) b (ringProtocol n) c (j, true)) j) :
    Inv hn lab h b (step (RN hn lab) b (ringProtocol n) c (j, true)) := by
  obtain ⟨h1, h2, h3, -⟩ := hG
  obtain ⟨p1, p2, p3, p4⟩ := step_other (RN hn lab) b (ringProtocol n) c (j, true) (oth j) (oth_ne j)
  exact inv_glue hn lab h b c _ j hI p4 p2 p1 p3 h1 h2 h3

/-- **The invariant is preserved by every event.** -/
lemma inv_step (hb : b ≠ h) (c : Cfg n) (hI : Inv hn lab h b c) (e : Fin 2 × Bool) :
    Inv hn lab h b (step (RN hn lab) b (ringProtocol n) c e) := by
  obtain ⟨j, x⟩ := e
  cases x with
  | false => simpa using hI
  | true =>
    cases hs : c.status j with
    | here => exact inv_of_good hn lab h b c hI j (good_here hn lab h b hb c hI j hs)
    | transit p => exact inv_of_good hn lab h b c hI j (good_transit hn lab h b hb c hI j p hs)
    | dead => rw [step_dead _ _ _ c j hs]; exact hI
    | done o => rw [step_done _ _ _ c j o hs]; exact hI

/-- **The invariant holds along every execution.** -/
lemma inv_run (hb : b ≠ h) (σ : ℕ → Fin 2 × Bool) :
    ∀ t, Inv hn lab h b (run (RN hn lab) b h (ringProtocol n) σ t)
  | 0 => inv_init hn lab h b
  | t + 1 => inv_step hn lab h b hb _ (inv_run hb σ t) (σ t)

omit [NeZero n] in
/-- An event of another agent, or a delay, leaves the state and the status of `i` alone. -/
lemma step_not_mine (c : Cfg n) (e : Fin 2 × Bool) (i : Fin 2) (he : e ≠ (i, true)) :
    (step (RN hn lab) b (ringProtocol n) c e).state i = c.state i ∧
      (step (RN hn lab) b (ringProtocol n) c e).status i = c.status i := by
  by_cases hi : i = e.1
  · obtain ⟨j, x⟩ := e
    simp only at hi
    subst hi
    cases x with
    | false => simp
    | true => exact absurd rfl he
  · obtain ⟨-, h2, -, h4⟩ := step_other (RN hn lab) b (ringProtocol n) c e i hi
    exact ⟨h4, h2⟩

/-- **Progress**: each action of agent `i` that has not stopped or died increases its
measure. -/
lemma live (hb : b ≠ h) (σ : ℕ → Fin 2 × Bool) (i : Fin 2) :
    ∀ t, Term ((run (RN hn lab) b h (ringProtocol n) σ t).status i) ∨
      count σ i t ≤ mu n ((run (RN hn lab) b h (ringProtocol n) σ t).state i)
        ((run (RN hn lab) b h (ringProtocol n) σ t).status i) := by
  intro t
  induction t with
  | zero => right; simp [count]
  | succ t ih =>
    have hI := inv_run hn lab h b hb σ t
    change Term ((step (RN hn lab) b (ringProtocol n) (run (RN hn lab) b h (ringProtocol n) σ t)
        (σ t)).status i) ∨ count σ i (t + 1) ≤
      mu n ((step (RN hn lab) b (ringProtocol n) (run (RN hn lab) b h (ringProtocol n) σ t)
        (σ t)).state i) ((step (RN hn lab) b (ringProtocol n) (run (RN hn lab) b h (ringProtocol n) σ t)
        (σ t)).status i)
    rw [count_succ]
    set c := run (RN hn lab) b h (ringProtocol n) σ t
    by_cases he : σ t = (i, true)
    · simp only [he, ↓reduceIte]
      have hnt : ∀ st : Status 2, ¬ Term st → (st = .here ∨ ∃ p, st = .transit p) := by
        intro st hst
        cases st with
        | here => exact Or.inl rfl
        | transit p => exact Or.inr ⟨p, rfl⟩
        | dead => exact absurd (Or.inl rfl) hst
        | done o => exact absurd (Or.inr ⟨o, rfl⟩) hst
      by_cases ht : Term (c.status i)
      · left
        rcases ht with hd | ⟨o, ho⟩
        · exact Or.inl (step_dead_stable _ _ _ c _ i hd)
        · exact Or.inr ⟨o, (step_done_stable _ _ _ c _ i o ho).1⟩
      · have hih := ih.resolve_left ht
        have hG : Good hn lab h b c (step (RN hn lab) b (ringProtocol n) c (i, true)) i := by
          rcases hnt _ ht with hs | ⟨p, hs⟩
          · exact good_here hn lab h b hb c hI i hs
          · exact good_transit hn lab h b hb c hI i p hs
        rcases hG.2.2.2 with h1 | h1
        · exact Or.inl h1
        · right; omega
    · simp only [he, ↓reduceIte, add_zero]
      obtain ⟨h1, h2⟩ := step_not_mine hn lab b c (σ t) i he
      rw [h1, h2]
      exact ih

omit [NeZero n] in
/-- The measure is bounded. -/
lemma mu_le (c : Cfg n) (i : Fin 2) (hA : AgOf hn lab h b c i) (hb : b ≠ h) (hnz : NeZero n) :
    mu n (c.state i) (c.status i) ≤ n * (4 * n + 4) + 4 * n + 2 := by
  have hc : (c.state i).c ≤ n := by
    have := hA.hc; have := mm_lt lab h b hb i; have := bh_lt lab h b i; omega
  have ht : tau (c.state i) (c.status i) ≤ 4 * (c.state i).c + 2 := by
    cases hs : c.status i with
    | here =>
      obtain ⟨-, h1, h2⟩ := hA.hhere hs
      simp only [tau]
      cases ho : (c.state i).out
      · have := (h2 ho).1; simp; omega
      · have := (h1 ho).2.1; simp; omega
    | transit p =>
      obtain ⟨h1, h2⟩ := hA.htr p hs
      simp only [tau]
      cases ho : (c.state i).out
      · simp; omega
      · have := (h1 ho).2.1; simp; omega
    | dead => simp [tau]
    | done o => simp [tau]
  unfold mu
  have : (c.state i).c * (4 * n + 4) ≤ n * (4 * n + 4) := Nat.mul_le_mul_right _ hc
  omega

end Run

/-! ## The theorems -/

/-- **Two agents locate the black hole on every ring of known size `n ≥ 3`, whatever its port
labelling**, for every home base `h`, every position `b ≠ h` of the black hole, and every
fair schedule. -/
theorem two_agents_solve_ringL (n : ℕ) (hn : 3 ≤ n) (lab : ZMod n → Fin 2) (h b : ZMod n)
    (hb : b ≠ h) : Solves (ringL n hn lab) h b (ringProtocol n) 2 := by
  have hnz : NeZero n := ⟨by omega⟩
  refine ⟨by norm_num, fun σ hσ => ?_⟩
  obtain ⟨t₀, h₀⟩ := count_unbounded σ hσ 0 (n * (4 * n + 4) + 4 * n + 3)
  obtain ⟨t₁, h₁⟩ := count_unbounded σ hσ 1 (n * (4 * n + 4) + 4 * n + 3)
  refine ⟨max t₀ t₁, ?_⟩
  set T := max t₀ t₁
  have hc : ∀ i : Fin 2, n * (4 * n + 4) + 4 * n + 3 ≤ count σ i T := by
    intro i
    fin_cases i
    · exact h₀.trans (count_mono σ 0 (le_max_left _ _))
    · exact h₁.trans (count_mono σ 1 (le_max_right _ _))
  have hI := inv_run hn lab h b hb σ T
  have hterm : ∀ i, Term ((run (RN hn lab) b h (ringProtocol n) σ T).status i) := fun i =>
    (live hn lab h b hb σ i T).resolve_right (by
      have := mu_le hn lab h b _ i (hI.1 i) hb hnz; have := hc i; omega)
  have halive : ∃ i, Alive (run (RN hn lab) b h (ringProtocol n) σ T) i := by
    by_contra hcon
    push Not at hcon
    have d0 := (hI.1 0).hdead (not_not.mp (hcon 0))
    have d1 := (hI.1 (oth 0)).hdead (not_not.mp (hcon (oth 0)))
    exact hI.2 0 ⟨d0, d1⟩
  refine ⟨halive, fun i hi => ?_⟩
  rcases hterm i with hd | ⟨o, ho⟩
  · exact absurd hd hi
  · obtain ⟨hx, hoo, -, hcm⟩ := (hI.1 i).hdone o ho
    refine ⟨o, ho, ?_⟩
    rw [hx, hoo, (hI.1 i).hpath, hcm]
    congr 1
    exact (node_eq_b_iff lab h b i (by rw [mm_lt lab h b hb i]; exact bh_lt lab h b i)).2
      (mm_lt lab h b hb i)

/-- The oriented ring of the model (`lab = fun _ => 0`) is a special case. -/
theorem two_agents_solve_ring (n : ℕ) (hn : 3 ≤ n) (h b : ZMod n) (hb : b ≠ h) :
    Solves (ring n hn 2 le_rfl) h b (ringProtocol n) 2 := by
  have := two_agents_solve_ringL n hn (fun _ => 0) h b hb
  unfold Solves at this ⊢
  rw [net_ring_eq hn]
  exact this

/-! ## The coded protocol

States and whiteboard contents coded by natural numbers.  The coding lemmas are copies of
`encConfig`/`encProtocol`/`step_encode`/`run_encode`/`solves_encode` of
`Survey/BlackHoleSearch/Proofs.lean`, which this file must not import. -/

/-- The code of a state. -/
def encS (s : St) : ℕ :=
  Nat.pair s.id.val (Nat.pair (if s.out then 1 else 0)
    (Nat.pair s.c (Nat.pair s.d (Encodable.encode s.nxt))))

/-- Decoding a state. -/
def decS (k : ℕ) : St :=
  ⟨⟨k.unpair.1 % 2, Nat.mod_lt _ (by norm_num)⟩, decide (k.unpair.2.unpair.1 = 1),
    k.unpair.2.unpair.2.unpair.1, k.unpair.2.unpair.2.unpair.2.unpair.1,
    (Encodable.decode k.unpair.2.unpair.2.unpair.2.unpair.2).getD []⟩

lemma decS_encS (s : St) : decS (encS s) = s := by
  obtain ⟨⟨i, hi⟩, o, c, d, l⟩ := s
  cases o <;> simp [encS, decS, Nat.unpair_pair, Nat.mod_eq_of_lt hi]

/-- The code of a whiteboard content. -/
def encW (w : ℕ × ℕ) : ℕ := Nat.pair w.1 w.2

/-- Decoding a whiteboard content. -/
def decW (k : ℕ) : ℕ × ℕ := Nat.unpair k

lemma decW_encW (w : ℕ × ℕ) : decW (encW w) = w := by simp [encW, decW, Nat.unpair_pair]

section Code

variable {V S W : Type*} {D k : ℕ}

/-- The configuration with the states and the whiteboards coded. -/
def codeConfig (f : S → ℕ) (f' : W → ℕ) (c : Config V S W D k) : Config V ℕ ℕ D k :=
  { pos := c.pos, status := c.status, entry := c.entry, state := f ∘ c.state,
    board := f' ∘ c.board }

/-- The protocol `P` with its states coded by `f` (decoded by `g`) and its whiteboard
contents coded by `f'` (decoded by `g'`). -/
def codeProtocol (P : Protocol S W D) (f : S → ℕ) (g : ℕ → S) (f' : W → ℕ) (g' : ℕ → W) :
    Protocol ℕ ℕ D where
  init i := f (P.init i)
  board0 := f' P.board0
  act s v :=
    let r := P.act (g s) ⟨v.deg, g' v.board, v.entry⟩
    (f r.1, f' r.2.1, r.2.2)

theorem step_code (P : Protocol S W D) (f : S → ℕ) (g : ℕ → S) (f' : W → ℕ) (g' : ℕ → W)
    (hg : ∀ s, g (f s) = s) (hg' : ∀ x, g' (f' x) = x) (N : Net V D) (b : V)
    (c : Config V S W D k) (e : Fin k × Bool) :
    step N b (codeProtocol P f g f' g') (codeConfig f f' c) e =
      codeConfig f f' (step N b P c e) := by
  obtain ⟨i, x⟩ := e
  cases x with
  | false => simp only [step_false]
  | true =>
    cases hs : c.status i with
    | here =>
      rw [step_here _ _ _ _ i (show (codeConfig f f' c).status i = .here from hs),
        step_here _ _ _ _ i hs]
      simp only [actStep, codeConfig, codeProtocol, viewOf, Function.comp_apply, hg, hg',
        Function.comp_update]
    | transit p =>
      rw [step_transit _ _ _ _ i p (show (codeConfig f f' c).status i = .transit p from hs),
        step_transit _ _ _ _ i p hs]
      unfold arriveStep
      by_cases hb : N.nbr (c.pos i) p = b
      · simp only [codeConfig, hb, ↓reduceIte]
      · simp only [codeConfig, hb, ↓reduceIte]
    | dead =>
      rw [step_dead _ _ _ _ i (show (codeConfig f f' c).status i = .dead from hs),
        step_dead _ _ _ _ i hs]
    | done o =>
      rw [step_done _ _ _ _ i o (show (codeConfig f f' c).status i = .done o from hs),
        step_done _ _ _ _ i o hs]

theorem run_code (P : Protocol S W D) (f : S → ℕ) (g : ℕ → S) (f' : W → ℕ) (g' : ℕ → W)
    (hg : ∀ s, g (f s) = s) (hg' : ∀ x, g' (f' x) = x) (N : Net V D) (b h : V)
    (σ : ℕ → Fin k × Bool) (t : ℕ) :
    run N b h (codeProtocol P f g f' g') σ t = codeConfig f f' (run N b h P σ t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    show step N b _ (run N b h (codeProtocol P f g f' g') σ t) (σ t) =
      codeConfig f f' (step N b P (run N b h P σ t) (σ t))
    rw [ih, step_code P f g f' g' hg hg']

theorem solves_code (P : Protocol S W D) (f : S → ℕ) (g : ℕ → S) (f' : W → ℕ)
    (g' : ℕ → W) (hg : ∀ s, g (f s) = s) (hg' : ∀ x, g' (f' x) = x) (G : PortGraph V D)
    (h b : V) (hs : Solves G h b P k) : Solves G h b (codeProtocol P f g f' g') k := by
  refine ⟨hs.1, fun σ hσ => ?_⟩
  obtain ⟨T, hT⟩ := hs.2 σ hσ
  refine ⟨T, ?_⟩
  rw [run_code P f g f' g' hg hg']
  exact hT

end Code

/-- The protocol with states and whiteboards coded by natural numbers. -/
def ringProtocolCoded (n : ℕ) : Protocol ℕ ℕ 2 :=
  codeProtocol (ringProtocol n) encS decS encW decW

/-- **The coded protocol solves every labelled ring.** -/
theorem two_agents_solve_ringL_coded (n : ℕ) (hn : 3 ≤ n) (lab : ZMod n → Fin 2)
    (h b : ZMod n) (hb : b ≠ h) : Solves (ringL n hn lab) h b (ringProtocolCoded n) 2 :=
  solves_code _ _ _ _ _ decS_encS decW_encW _ h b (two_agents_solve_ringL n hn lab h b hb)

/-- **The coded protocol solves the oriented ring.** -/
theorem two_agents_solve_ring_coded (n : ℕ) (hn : 3 ≤ n) (h b : ZMod n) (hb : b ≠ h) :
    Solves (ring n hn 2 le_rfl) h b (ringProtocolCoded n) 2 :=
  solves_code _ _ _ _ _ decS_encS decW_encW _ h b (two_agents_solve_ring n hn h b hb)

end MobilityMatters.Papers.BlackHoleRingTwoAgents

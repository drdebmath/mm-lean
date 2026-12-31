module

public import MobilityMatters.Survey.BlackHoleSearch.Rows.DynamicRingAgentsLower
public import MobilityMatters.Survey.BlackHoleSearch.Rows.DynamicRingUpper

@[expose] public section

/-!
# Black hole search in dynamic rings: three agents need `Ω(n^1.5)` rounds

Hub task 6389.  The variant `dynamic_ring` (synchronous agents that know `n`, one pebble each, at
most one edge missing per round, the snapshot connected), model `Models.model_dynamic_ring`, engine
`Assemble/BlackHoleDynamic.lean`; readings D2-D7 of the accepted audits, hub tasks 171 and 340.

| source | Lean name | status |
|---|---|---|
| [DiLuna2025DynamicBHS] Thm 11 (p. 12): three agents need `Ω(n^1.5)` rounds, for every ring of `n ≥ 240` nodes | `three_agents_time` | PROVED |
| the row `lb_DiLuna2025DynamicBHS_dynamic_ring_1` of that theorem | `obligation_lb_DiLuna2025DynamicBHS_dynamic_ring_1` | PROVED |
| the row `optimal_time_dynamic_ring`: Thm 18 (p. 20), from Thm 17 (hub task 6384) and Thm 11 | `obligation_optimal_time_dynamic_ring` | PROVED |
| the class of the three-agent programs has a solver | `programs_met` | PROVED (from hub task 6384) |
| Observation 2 (p. 6): when the adversary cannot keep the agents in a cut | `gate` | PROVED for the oriented ring |
| Lemma 4 (p. 6): solitary sequences, counted in moves | | NOT STATED (replaced by `P1.window`, counted in rounds) |
| Thm 11: `Ω(n^1.5)` moves | | NOT STATED (the row and the model measure rounds) |

**The proof.**  Let `n ≥ 24 D`, `m = 3 D`.  The nodes are `φ x` for integers `x` (`Fr`), the home
base is `φ 0`.
* **The gate.**  To keep the agents between `lo` and `hi`, the adversary removes the edge at `lo`,
  or the edge at `hi`.  Both fail only if two different agents stand at `lo` and at `hi`; then the
  adversary chooses which of them passes (`gate`).
* **Phase 1** (`P1`).  The agents are kept in a zone, at first from `-m` to `m`, and the black hole
  is outside.  When the zone must grow, the adversary lets the agent pass whose two mates are at
  distance at least `m`.  As long as two nodes are outside the zone nobody can terminate correctly,
  so the zone grows by `2 m` nodes within the time bound `T`.
* **The window** (`P1.window`).  So some agent `a` enters `k` new nodes on one side within `D`
  rounds, where `(T / D + 1) k ≤ 3 D`.  In `D` rounds nobody meets `a` or reaches a node with its
  marks.  If the black hole is one of the `k` nodes, `a` is destroyed, and the two others do not
  know which one it is.
* **Phase 2** (`P2`).  The two others are kept between a node `g` behind the marks of `a` and a
  frontier, which grows only when one of them is at the frontier and the other one at `g`.  If the
  frontier passes two consecutive candidates within fewer than `D` rounds, the agent near `g`
  cannot tell them apart; when the black hole is one of the two it is alone, and it is confined for
  ever (`Solv.confine`).  So every candidate costs `D` rounds (`P2.gap`), and
  `T ≥ (k - 2) D` (`Solv.tradeoff`).  With `D = n / 24` and `k = √D + 2` this gives
  `T ≥ D √D` (`Solv.bound`).

**Readings and declared deviations.**
- The agents see the missing edges (D3).  The adversary therefore looks at what the agents do under
  each of its two choices; the protocol is deterministic, so a schedule fixed in advance is the
  adaptive adversary (D2).
- The theorem holds for pebbles and whiteboards (the paper's Theorem 11 is stated for
  whiteboards), every budget, and both sensing modes.  Co-located agents read each other's states.
- The paper derives the bound on the rounds from the one on the moves.  Here rounds are counted
  directly, and Lemma 4 (moves, `o(n)`) is replaced by the pigeonhole over windows of `D` rounds.
- D6 (operations at a node in identifier order) is not relied on: the runs compared have the same
  agents, boards and operations at every node used.  E8 (terminated mates are invisible) is not
  relied on: whenever two runs are compared, the terminated agents of the region are the same in
  both.  E2: states and boards are unbounded, which makes the bound stronger.
- The lower bound is for exactly three agents, as in the source ("with three agents").

Import closure: 38 files (budget 60).

[DiLuna2025DynamicBHS]: https://arxiv.org/abs/2005.07453
-/

namespace MobilityMatters.Survey.BlackHoleSearch.Rows.DynamicRingTimeLower

open MobilityMatters.Formalization MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Assemble.BlackHoleDynamic
open MobilityMatters.Papers.BlackHoleModel (Net net follow Action)
open MobilityMatters.Papers.BlackHoleSyncModel (SStatus SConfig mateIds writers)
open MobilityMatters.Survey.BlackHoleSearch.Rows.DynamicRingAgentsLower
  (Same AgreeOn move_cases dead_round dafter_hole)

/-! ## The unrolled ring -/

/-- An **unrolled ring**: the nodes are `φ x` for integers `x`, with period `n`; the port `pu`
leads to `x + 1`, the port `pd` to `x - 1`; `cut x` removes the edge `{x, x + 1}`. -/
structure Fr {V : Type*} (G : PortGraph V 2) (n : ℕ) where
  φ : ℤ → V
  pu : Fin 2
  pd : Fin 2
  cut : ℤ → V → Fin 2 → Bool
  ports : ∀ p, p = pu ∨ p = pd
  up : ∀ x, G.nbr (φ x) pu = φ (x + 1)
  dn : ∀ x, G.nbr (φ x) pd = φ (x - 1)
  inj : ∀ x y, φ x = φ y → x < y + n → y < x + n → x = y
  per : ∀ x, φ (x + n) = φ x
  cutU : ∀ x, cut x (φ x) pu = true
  cutD : ∀ x, cut x (φ (x + 1)) pd = true
  adm : ∀ X : ℕ → ℤ, Admissible 1 G fun t => cut (X t)

/-- What a run depends on besides the ring, the black hole and the schedule. -/
structure Env (V S : Type*) where
  h : V
  mrk : Marking
  bud : ℕ
  sn : Sensing
  A : DProtocol S 2

variable {V S : Type*} {G : PortGraph V 2} {n : ℕ}

/-- The same ring read in the other direction. -/
def Fr.flip (F : Fr G n) : Fr G n where
  φ x := F.φ (-x)
  pu := F.pd
  pd := F.pu
  cut x := F.cut (-x - 1)
  ports p := (F.ports p).symm
  up x := by rw [F.dn]; congr 1; ring
  dn x := by rw [F.up]; congr 1; ring
  inj x y h h1 h2 := by have := F.inj _ _ h (by omega) (by omega); omega
  per x := by
    have := F.per (-x - n)
    rw [← this.symm.trans (congrArg F.φ (by ring : -x - (n : ℤ) + n = -x))]
    first | rfl | (congr 1; ring)
  cutU x := by
    have := F.cutD (-x - 1)
    rw [show -x - 1 + 1 = -x by ring] at this
    exact this
  cutD x := by
    have := F.cutU (-x - 1)
    rw [show -x - 1 = -(x + 1) by ring] at this ⊢
    exact this
  adm X := F.adm fun t => -(X t) - 1

variable [DecidableEq V] (F : Fr G n) (P : Env V S)

/-- One round without the edge `{x, x + 1}`. -/
def Fr.stp (b : V) (x : ℤ) (c : DConfig V S 2 3) : DConfig V S 2 3 :=
  dround G b (F.cut x) P.mrk P.sn P.A c

/-- The run in which round `t` misses the edge `{X t, X t + 1}`. -/
def Fr.D (b : V) (X : ℕ → ℤ) (t : ℕ) : DConfig V S 2 3 :=
  drun G b P.h (fun t => F.cut (X t)) P.mrk P.bud P.sn P.A t

variable {F P}

/-- One more round of a run. -/
theorem D_succ (b : V) (X : ℕ → ℤ) (t : ℕ) :
    F.D P b X (t + 1) = F.stp P b (X t) (F.D P b X t) := rfl

/-- A run depends only on the schedule so far. -/
theorem D_congr (b : V) {X X' : ℕ → ℤ} : ∀ {r : ℕ}, (∀ t, t < r → X' t = X t) →
    F.D P b X' r = F.D P b X r
  | 0, _ => rfl
  | r + 1, h => by
    rw [D_succ, D_succ, D_congr b fun t ht => h t (by omega), h r (by omega)]

/-! ## One round -/

omit [DecidableEq V] in
/-- Being in the same situation is transitive. -/
theorem Same.trans' {i : Fin 3} {c c' c'' : DConfig V S 2 3} (h : Same i c c')
    (h' : Same i c' c'') : Same i c c'' :=
  ⟨h.pos.trans h'.pos, h.status.trans h'.status, h.entry.trans h'.entry, h.state.trans h'.state,
    h.failed.trans h'.failed, h.held.trans h'.held⟩

omit [DecidableEq V] in
/-- Being in the same situation is symmetric. -/
theorem Same.symm' {i : Fin 3} {c c' : DConfig V S 2 3} (h : Same i c c') : Same i c' c :=
  ⟨h.pos.symm, h.status.symm, h.entry.symm, h.state.symm, h.failed.symm, h.held.symm⟩

omit [DecidableEq V] in
/-- Every agent is in the same situation as itself. -/
theorem Same.refl' (i : Fin 3) (c : DConfig V S 2 3) : Same i c c := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

omit [DecidableEq V] in
/-- Two configurations with the same boards and the same situations are equal. -/
theorem cfg_ext {c d : DConfig V S 2 3} (h : ∀ i, Same i c d)
    (hb : ∀ x, c.base.board x = d.base.board x) : c = d := by
  obtain ⟨⟨p, s, e, q, w⟩, f, g⟩ := c
  obtain ⟨⟨p', s', e', q', w'⟩, f', g'⟩ := d
  have e1 : p = p' := funext fun i => (h i).pos
  have e2 : s = s' := funext fun i => (h i).status
  have e3 : e = e' := funext fun i => (h i).entry
  have e4 : q = q' := funext fun i => (h i).state
  have e5 : f = f' := funext fun i => (h i).failed
  have e6 : g = g' := funext fun i => (h i).held
  have e7 : w = w' := funext hb
  subst e1 e2 e3 e4 e5 e6 e7
  rfl

/-- **Two runs side by side**: the agents of `T` are in the same situation on the nodes of `R`,
no other agent is active there, and the boards of `R` agree. -/
structure Ag (T : Fin 3 → Prop) (R : V → Prop) (c c' : DConfig V S 2 3) : Prop where
  same : ∀ i, T i → Same i c c'
  inR : ∀ i, T i → R (c.base.pos i)
  out : ∀ i, ¬ T i → c.base.status i = .here → ¬ R (c.base.pos i)
  out' : ∀ i, ¬ T i → c'.base.status i = .here → ¬ R (c'.base.pos i)
  board : ∀ v, R v → c.base.board v = c'.base.board v

/-- **One round of two runs side by side**: the agents of `T` stay in the same situation, unless
they enter one of the two black holes, and the boards of `R` still agree. -/
theorem Ag.step {T : Fin 3 → Prop} {R : V → Prop} {c c' : DConfig V S 2 3} (h : Ag T R c c')
    {b b' : V} {x : ℤ} (hb : ∀ i, T i → (F.stp P b x c).base.pos i ≠ b)
    (hb' : ∀ i, T i → (F.stp P b x c).base.pos i ≠ b') :
    (∀ i, T i → Same i (F.stp P b x c) (F.stp P b' x c')) ∧
      ∀ v, R v → (F.stp P b x c).base.board v = (F.stp P b' x c').base.board v := by
  have hag : AgreeOn R c c' := by
    refine ⟨h.board, fun j hj => ?_⟩
    by_cases hT : T j
    · exact h.same j hT
    · rcases hj with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact absurd h2 (h.out j hT h1)
      · exact absurd h2 (h.out' j hT h1)
  exact ⟨fun i hi => hag.same_round G b b' (F.cut x) P.mrk P.sn P.A (h.same i hi) (h.inR i hi)
      (hb i hi) (hb' i hi),
    fun v hv => hag.board_round G b b' (F.cut x) P.mrk P.sn P.A hv⟩

/-- Where the black hole is does not matter for the next node. -/
theorem stp_pos (b b' : V) (x : ℤ) (c : DConfig V S 2 3) (i : Fin 3) :
    (F.stp P b x c).base.pos i = (F.stp P b' x c).base.pos i := by
  change (dmoveOf _ _ _ _ _ _ _).1 = (dmoveOf _ _ _ _ _ _ _).1
  unfold dmoveOf
  split_ifs
  · exact (dafter_hole _ _ _ _ _ _ _).1
  · rfl

/-- If nobody ends the round in `b` or `b'`, the round is the same for both black holes. -/
theorem stp_eq {b b' : V} {x : ℤ} {c : DConfig V S 2 3}
    (hb : ∀ i, (F.stp P b x c).base.pos i ≠ b) (hb' : ∀ i, (F.stp P b x c).base.pos i ≠ b') :
    F.stp P b x c = F.stp P b' x c := by
  have h : Ag (fun _ => True) (fun _ => True) c c :=
    ⟨fun i _ => Same.refl' i c, fun _ _ => trivial, fun _ h => absurd trivial h,
      fun _ h => absurd trivial h, fun _ _ => rfl⟩
  obtain ⟨h1, h2⟩ := h.step (F := F) (P := P) (x := x) (fun i _ => hb i) fun i _ => hb' i
  exact cfg_ext (fun i => h1 i trivial) fun v => h2 v trivial

/-- An agent that enters the black hole is destroyed. -/
theorem enter_dead {b : V} {x : ℤ} {c : DConfig V S 2 3} {i : Fin 3} (h : c.base.pos i ≠ b)
    (h' : (F.stp P b x c).base.pos i = b) : (F.stp P b x c).base.status i = .dead := by
  rcases move_cases G b (F.cut x) P.mrk P.sn P.A c i with hq | ⟨p, -, hq, hst⟩
  · exact absurd (hq.symm.trans h') h
  · exact hst.trans (ite_eq_left (hq.symm.trans h'))

/-- A destroyed agent stays destroyed for a round. -/
theorem dead_stp {b : V} {x : ℤ} {c : DConfig V S 2 3} {i : Fin 3}
    (h : c.base.status i = .dead) : (F.stp P b x c).base.status i = .dead :=
  dead_round _ _ _ _ _ _ _ _ h

/-- A terminated agent stays as it is. -/
theorem done_stp {b : V} {x : ℤ} {c : DConfig V S 2 3} {i : Fin 3} {o : List (Fin 2)}
    (h : c.base.status i = .done o) : (F.stp P b x c).base.status i = .done o ∧
      (F.stp P b x c).base.pos i = c.base.pos i := by
  change (dmoveOf _ _ _ _ _ _ _).2.2.1 = _ ∧ (dmoveOf _ _ _ _ _ _ _).1 = _
  unfold dmoveOf
  rw [ite_eq_right (by rw [h]; simp)]
  exact ⟨h, rfl⟩

/-- A destroyed agent stays destroyed. -/
theorem dead_D {b : V} {X : ℕ → ℤ} {t : ℕ} {i : Fin 3} (h : (F.D P b X t).base.status i = .dead)
    (d : ℕ) : (F.D P b X (t + d)).base.status i = .dead := by
  induction d with
  | zero => exact h
  | succ d ih => exact dead_stp ih

/-- A terminated agent stays terminated, at the same node. -/
theorem done_D {b : V} {X : ℕ → ℤ} {t : ℕ} {i : Fin 3} {o : List (Fin 2)}
    (h : (F.D P b X t).base.status i = .done o) (d : ℕ) :
    (F.D P b X (t + d)).base.status i = .done o ∧
      (F.D P b X (t + d)).base.pos i = (F.D P b X t).base.pos i := by
  induction d with
  | zero => exact ⟨h, rfl⟩
  | succ d ih =>
    have := done_stp (F := F) (P := P) (b := b) (x := X (t + d)) ih.1
    exact ⟨this.1, this.2.trans ih.2⟩

/-- The board of a node without active agents does not change. -/
theorem board_quiet {b v : V} {x : ℤ} {c : DConfig V S 2 3}
    (h : ∀ i, c.base.status i = .here → c.base.pos i ≠ v) :
    (F.stp P b x c).base.board v = c.base.board v := by
  have hw : writers c.base v = [] := by
    unfold writers
    rw [List.filter_eq_nil_iff]
    intro i _ hi
    have := of_decide_eq_true hi
    exact h i this.1 this.2
  change newBoard P.mrk c _ _ v = _
  cases P.mrk <;> simp [newBoard, hw, pebFold]

/-! ## The gate -/

/-- A round moves an agent by at most one node, and not over the missing edge. -/
theorem lift {b : V} {c : DConfig V S 2 3} {i : Fin 3} {y : ℤ} (x : ℤ)
    (h : c.base.pos i = F.φ y) : ∃ y', (F.stp P b x c).base.pos i = F.φ y' ∧
      (y' = y ∨ (y' = y + 1 ∧ y ≠ x) ∨ (y' = y - 1 ∧ y ≠ x + 1)) := by
  rcases move_cases G b (F.cut x) P.mrk P.sn P.A c i with hq | ⟨p, hm, hq, -⟩
  · exact ⟨y, hq.trans h, Or.inl rfl⟩
  · rw [h] at hm hq
    rcases F.ports p with rfl | rfl
    · refine ⟨y + 1, hq.trans (F.up y), Or.inr (Or.inl ⟨rfl, ?_⟩)⟩
      rintro rfl
      rw [F.cutU] at hm; cases hm
    · refine ⟨y - 1, hq.trans (F.dn y), Or.inr (Or.inr ⟨rfl, ?_⟩)⟩
      rintro rfl
      rw [F.cutD] at hm; cases hm

/-- **The gate** ([DiLuna2025DynamicBHS] Observation 2, p. 6): the agents of `Q` stand between
`lo` and `hi`.  The adversary can keep them there for a round, unless one of them pushes at `hi`
when the edge at `lo` is missing and another one pushes at `lo` when the edge at `hi` is
missing. -/
theorem gate {b : V} {c : DConfig V S 2 3} {Q : Fin 3 → Prop} {y : Fin 3 → ℤ} {lo hi : ℤ}
    (h : ∀ i, Q i → c.base.pos i = F.φ (y i) ∧ lo ≤ y i ∧ y i ≤ hi) :
    (∃ (x : ℤ) (y' : Fin 3 → ℤ),
      ∀ i, Q i → (F.stp P b x c).base.pos i = F.φ (y' i) ∧ lo ≤ y' i ∧ y' i ≤ hi ∧
      y' i ≤ y i + 1 ∧ y i ≤ y' i + 1) ∨
    ((∃ (x : ℤ) (y' : Fin 3 → ℤ),
        (∀ i, Q i → (F.stp P b x c).base.pos i = F.φ (y' i) ∧ lo ≤ y' i ∧ y' i ≤ hi + 1 ∧
        y' i ≤ y i + 1 ∧ y i ≤ y' i + 1) ∧ ∃ i, Q i ∧ y i = hi ∧ y' i = hi + 1) ∧
      ∃ (x : ℤ) (y' : Fin 3 → ℤ),
        (∀ i, Q i → (F.stp P b x c).base.pos i = F.φ (y' i) ∧ lo - 1 ≤ y' i ∧ y' i ≤ hi ∧
        y' i ≤ y i + 1 ∧ y i ≤ y' i + 1) ∧ ∃ i, Q i ∧ y i = lo ∧ y' i = lo - 1) := by
  have hl : ∀ x, ∃ y' : Fin 3 → ℤ, ∀ i, Q i → (F.stp P b x c).base.pos i = F.φ (y' i) ∧
      (y' i = y i ∨ (y' i = y i + 1 ∧ y i ≠ x) ∨ (y' i = y i - 1 ∧ y i ≠ x + 1)) := by
    intro x
    have : ∀ i, ∃ z, Q i → (F.stp P b x c).base.pos i = F.φ z ∧
        (z = y i ∨ (z = y i + 1 ∧ y i ≠ x) ∨ (z = y i - 1 ∧ y i ≠ x + 1)) := by
      intro i
      by_cases hi : Q i
      · obtain ⟨z, hz⟩ := lift (F := F) (P := P) (b := b) x (h i hi).1
        exact ⟨z, fun _ => hz⟩
      · exact ⟨0, fun h => absurd h hi⟩
    choose z hz using this
    exact ⟨z, hz⟩
  obtain ⟨ya, ha⟩ := hl (lo - 1)
  obtain ⟨yb, hb⟩ := hl hi
  by_cases h1 : ∃ i, Q i ∧ y i = hi ∧ ya i = hi + 1
  · by_cases h2 : ∃ i, Q i ∧ y i = lo ∧ yb i = lo - 1
    · refine Or.inr ⟨⟨lo - 1, ya, fun i hq => ?_, h1⟩, hi, yb, fun i hq => ?_, h2⟩
      · have := ha i hq; have := h i hq
        exact ⟨(ha i hq).1, by omega, by omega, by omega, by omega⟩
      · have := hb i hq; have := h i hq
        exact ⟨(hb i hq).1, by omega, by omega, by omega, by omega⟩
    · refine Or.inl ⟨hi, yb, fun i hq => ?_⟩
      have := hb i hq; have := h i hq
      have h3 : ¬ (y i = lo ∧ yb i = lo - 1) := fun q => h2 ⟨i, hq, q⟩
      exact ⟨(hb i hq).1, by omega, by omega, by omega, by omega⟩
  · refine Or.inl ⟨lo - 1, ya, fun i hq => ?_⟩
    have := ha i hq; have := h i hq
    have h3 : ¬ (y i = hi ∧ ya i = hi + 1) := fun q => h1 ⟨i, hq, q⟩
    exact ⟨(ha i hq).1, by omega, by omega, by omega, by omega⟩

/-- **The adversary's run**: a rule that keeps the invariant `I` for one round gives a schedule
that keeps it for ever. -/
theorem drive {ι : Type} {b : V} {I : DConfig V S 2 3 → ι → Prop} {J : ι → ι → Prop}
    (step : ∀ c s, I c s → ∃ x s', I (F.stp P b x c) s' ∧ J s s')
    {c0 : DConfig V S 2 3} {s0 : ι} (h0 : I c0 s0) :
    ∃ (X : ℕ → ℤ) (cs : ℕ → DConfig V S 2 3) (u : ℕ → ι), cs 0 = c0 ∧ u 0 = s0 ∧
      ∀ t, cs (t + 1) = F.stp P b (X t) (cs t) ∧ I (cs t) (u t) ∧ J (u t) (u (t + 1)) := by
  have : ∀ p : {p : DConfig V S 2 3 × ι // I p.1 p.2}, ∃ (x : ℤ)
      (p' : {p : DConfig V S 2 3 × ι // I p.1 p.2}),
      p'.1.1 = F.stp P b x p.1.1 ∧ J p.1.2 p'.1.2 := by
    rintro ⟨⟨c, s⟩, hI⟩
    obtain ⟨x, s', h1, h2⟩ := step c s hI
    exact ⟨x, ⟨(_, s'), h1⟩, rfl, h2⟩
  choose x p' h1 h2 using this
  let q : ℕ → {p : DConfig V S 2 3 × ι // I p.1 p.2} := fun t => Nat.rec ⟨(c0, s0), h0⟩
    (fun _ p => p' p) t
  exact ⟨fun t => x (q t), fun t => (q t).1.1, fun t => (q t).1.2, rfl, rfl,
    fun t => ⟨h1 (q t), (q t).2, h2 (q t)⟩⟩

/-- The same from round `t1` of a run on. -/
theorem drive_from {ι : Type} {b : V} {I : DConfig V S 2 3 → ι → Prop} {J : ι → ι → Prop}
    (step : ∀ c s, I c s → ∃ x s', I (F.stp P b x c) s' ∧ J s s')
    {X : ℕ → ℤ} {t1 : ℕ} {s0 : ι} (h0 : I (F.D P b X t1) s0) :
    ∃ (X' : ℕ → ℤ) (u : ℕ → ι), (∀ t, t < t1 → X' t = X t) ∧ u 0 = s0 ∧
      ∀ s, I (F.D P b X' (t1 + s)) (u s) ∧ J (u s) (u (s + 1)) := by
  obtain ⟨X2, cs, u, e1, e2, h⟩ := drive step h0
  let X' : ℕ → ℤ := fun t => if t < t1 then X t else X2 (t - t1)
  have hX : ∀ t, t < t1 → X' t = X t := fun t ht => ite_eq_left ht
  have hc : ∀ s, F.D P b X' (t1 + s) = cs s := by
    intro s
    induction s with
    | zero => exact (D_congr b hX).trans e1.symm
    | succ s ih =>
      have : X' (t1 + s) = X2 s := by simp [X']
      rw [← Nat.add_assoc, D_succ, ih, this, (h s).1]
  exact ⟨X', u, hX, e2, fun s => ⟨hc s ▸ (h s).2.1, (h s).2.2⟩⟩

/-! ## Solving within `T` rounds -/

/-- The protocol solves the ring within `T` rounds against every schedule of single edges. -/
def Solv (F : Fr G n) (P : Env V S) (T : ℕ) : Prop :=
  ∀ b, b ≠ P.h → ∀ X : ℕ → ℤ, ∃ T0, T0 ≤ T ∧ WSolved G b (F.D P b X T0) ∧ Sound G b (F.D P b X)

/-- **Indistinguishable black holes**: at a round `r ≥ T` the runs for two black holes cannot
agree on every agent that is not destroyed. -/
theorem Solv.clash {T : ℕ} (hs : Solv F P T) {b b' : V} (hb : b ≠ P.h) (hb' : b' ≠ P.h)
    (hne : b ≠ b') (X : ℕ → ℤ) {r : ℕ} (hr : T ≤ r)
    (h : ∀ i, (F.D P b X r).base.status i ≠ .dead → Same i (F.D P b X r) (F.D P b' X r)) :
    False := by
  obtain ⟨T0, hT, ⟨i, o, h1, h2⟩, -⟩ := hs b hb X
  obtain ⟨_, -, -, h3⟩ := hs b' hb' X
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (hT.trans hr)
  obtain ⟨h4, h5⟩ := done_D h1 d
  have hi := h i (by rw [h4]; simp)
  have h6 := h3 _ i o (hi.status ▸ h4)
  rw [← hi.pos, h5] at h6
  exact hne (Option.some.inj (h2.symm.trans h6))

/-- A sequence that grows by at most one per round passes every value. -/
theorem cross {f : ℕ → ℤ} (hf : ∀ s, f (s + 1) = f s ∨ f (s + 1) = f s + 1) {s0 : ℕ} {v : ℤ}
    (h0 : f s0 < v) : ∀ s, s0 ≤ s → v ≤ f s → ∃ r, s0 ≤ r ∧ r < s ∧ f r = v - 1 ∧ f (r + 1) = v
  | 0, hs, hv => by obtain rfl : s0 = 0 := by omega
                    omega
  | s + 1, hs, hv => by
    by_cases h1 : s0 = s + 1
    · subst h1; omega
    by_cases h2 : v ≤ f s
    · obtain ⟨r, h3, h4, h5⟩ := cross hf h0 s (by omega) h2
      exact ⟨r, h3, by omega, h5⟩
    · rcases hf s with h3 | h3
      · omega
      · exact ⟨s, by omega, by omega, by omega, by omega⟩

/-- A sequence that grows by at most one per round is monotone. -/
theorem mono_of_step {f : ℕ → ℤ} (hf : ∀ s, f (s + 1) = f s ∨ f (s + 1) = f s + 1) {s t : ℕ}
    (h : s ≤ t) : f s ≤ f t :=
  monotone_nat_of_le_succ (fun s => by rcases hf s with h | h <;> omega) h

/-! ## Phase 1: the zone grows on the side of a lone agent -/

/-- **Phase 1.**  The agents are in the zone from `L t` to `R t`; when it grows, the agent that
leaves it has both mates at distance at least `m`. -/
structure P1 (F : Fr G n) (P : Env V S) (b : V) (m : ℤ) (X : ℕ → ℤ) (y : ℕ → Fin 3 → ℤ)
    (L R : ℕ → ℤ) : Prop where
  rep : ∀ t i, (F.D P b X t).base.pos i = F.φ (y t i)
  lo : ∀ t i, L t ≤ y t i
  hi : ∀ t i, y t i ≤ R t
  L0 : L 0 = -m
  R0 : R 0 = m
  near1 : ∀ t i, y (t + 1) i ≤ y t i + 1
  near2 : ∀ t i, y t i ≤ y (t + 1) i + 1
  step : ∀ t, (L (t + 1) = L t ∧ R (t + 1) = R t) ∨
    (L (t + 1) = L t - 1 ∧ R (t + 1) = R t ∧
      ∃ a, y t a = L t ∧ y (t + 1) a = L t - 1 ∧ ∀ i, i ≠ a → L t + m ≤ y t i) ∨
    (L (t + 1) = L t ∧ R (t + 1) = R t + 1 ∧
      ∃ a, y t a = R t ∧ y (t + 1) a = R t + 1 ∧ ∀ i, i ≠ a → y t i ≤ R t - m)

/-- Phase 1 read in the other direction. -/
theorem P1.flip {b : V} {m : ℤ} {X : ℕ → ℤ} {y : ℕ → Fin 3 → ℤ} {L R : ℕ → ℤ}
    (H : P1 F P b m X y L R) :
    P1 F.flip P b m (fun t => -(X t) - 1) (fun t i => -(y t i)) (fun t => -(R t))
      (fun t => -(L t)) where
  rep t i := by
    have e : F.flip.D P b (fun t => -(X t) - 1) t = F.D P b X t := by
      have : (fun t => F.cut (-(-(X t) - 1) - 1)) = fun t => F.cut (X t) := by
        funext t; congr 1; ring
      change drun G b P.h (fun t => F.cut (-(-(X t) - 1) - 1)) _ _ _ _ _ = _
      rw [this]; rfl
    rw [e, H.rep]
    change _ = F.φ (- -(y t i))
    rw [neg_neg]
  lo t i := by have := H.hi t i; omega
  hi t i := by have := H.lo t i; omega
  L0 := congrArg Neg.neg H.R0
  R0 := by rw [H.L0, neg_neg]
  near1 t i := by have := H.near2 t i; omega
  near2 t i := by have := H.near1 t i; omega
  step t := by
    rcases H.step t with h | ⟨h1, h2, a, h3, h4, h5⟩ | ⟨h1, h2, a, h3, h4, h5⟩
    · exact Or.inl (by omega)
    · refine Or.inr (Or.inr ⟨by omega, by omega, a, by omega, by omega, fun i hi => ?_⟩)
      have := h5 i hi; omega
    · refine Or.inr (Or.inl ⟨by omega, by omega, a, by omega, by omega, fun i hi => ?_⟩)
      have := h5 i hi; omega

/-- **The adversary of phase 1.** -/
theorem exists_P1 (hh : F.φ 0 = P.h) (b : V) {m : ℤ} (hm : 1 ≤ m) :
    ∃ X y L R, P1 F P b m X y L R := by
  obtain ⟨X, u, -, e, h⟩ := drive_from (F := F) (P := P) (b := b) (ι := (Fin 3 → ℤ) × ℤ × ℤ)
    (I := fun c s => (∀ i, c.base.pos i = F.φ (s.1 i) ∧ s.2.1 ≤ s.1 i ∧ s.1 i ≤ s.2.2) ∧
      s.2.1 ≤ -m ∧ m ≤ s.2.2)
    (J := fun s s' => (∀ i, s'.1 i ≤ s.1 i + 1 ∧ s.1 i ≤ s'.1 i + 1) ∧
      ((s'.2.1 = s.2.1 ∧ s'.2.2 = s.2.2) ∨
      (s'.2.1 = s.2.1 - 1 ∧ s'.2.2 = s.2.2 ∧
        ∃ a, s.1 a = s.2.1 ∧ s'.1 a = s.2.1 - 1 ∧ ∀ i, i ≠ a → s.2.1 + m ≤ s.1 i) ∨
      (s'.2.1 = s.2.1 ∧ s'.2.2 = s.2.2 + 1 ∧
        ∃ a, s.1 a = s.2.2 ∧ s'.1 a = s.2.2 + 1 ∧ ∀ i, i ≠ a → s.1 i ≤ s.2.2 - m)))
    (by
      rintro c ⟨y, L, R⟩ ⟨hr, hL, hR⟩
      dsimp only at hr hL hR ⊢
      rcases gate (F := F) (P := P) (b := b) (Q := fun _ => True) fun i _ => hr i with
        ⟨x, y', h⟩ | ⟨⟨x, y', h, i, -, h1, h2⟩, x', y'', h', i', -, h1', h2'⟩
      · exact ⟨x, ⟨y', L, R⟩, ⟨fun i => ⟨(h i trivial).1, (h i trivial).2.1, (h i trivial).2.2.1⟩,
          hL, hR⟩, fun i => (h i trivial).2.2.2, Or.inl ⟨rfl, rfl⟩⟩
      · by_cases hf : ∀ j, j ≠ i' → L + m ≤ y j
        · refine ⟨x', ⟨y'', L - 1, R⟩, ⟨fun j => ⟨(h' j trivial).1, (h' j trivial).2.1,
            (h' j trivial).2.2.1⟩, by dsimp only; omega, hR⟩, fun j => (h' j trivial).2.2.2,
            Or.inr (Or.inl ⟨rfl, rfl, i', h1', h2', hf⟩)⟩
        · refine ⟨x, ⟨y', L, R + 1⟩, ⟨fun j => ⟨(h j trivial).1, (h j trivial).2.1,
            (h j trivial).2.2.1⟩, hL, by dsimp only; omega⟩, fun j => (h j trivial).2.2.2,
            Or.inr (Or.inr ⟨rfl, rfl, i, h1, h2, fun j hj => ?_⟩)⟩
          push Not at hf
          obtain ⟨j0, hj0, hj1⟩ := hf
          have a1 : j0 ≠ i := by rintro rfl; omega
          have a2 : i' ≠ i := by rintro rfl; omega
          have : j = i' ∨ j = j0 := by omega
          rcases this with rfl | rfl <;> omega)
    (X := fun _ => 0) (t1 := 0) (s0 := (fun _ => 0, -m, m))
    ⟨fun i => ⟨hh.symm, by dsimp only; omega, by dsimp only; omega⟩, le_rfl, le_rfl⟩
  simp only [Nat.zero_add] at h
  exact ⟨X, fun t => (u t).1, fun t => (u t).2.1, fun t => (u t).2.2,
    { rep := fun t i => ((h t).1.1 i).1
      lo := fun t i => ((h t).1.1 i).2.1
      hi := fun t i => ((h t).1.1 i).2.2
      L0 := by rw [e]
      R0 := by rw [e]
      near1 := fun t i => ((h t).2.1 i).1
      near2 := fun t i => ((h t).2.1 i).2
      step := fun t => (h t).2.2 }⟩

section phase1
variable {b : V} {m : ℤ} {X : ℕ → ℤ} {y : ℕ → Fin 3 → ℤ} {L R : ℕ → ℤ}

/-- The left end of the zone moves by at most one per round. -/
theorem P1.L_step (H : P1 F P b m X y L R) (s : ℕ) :
    -L (s + 1) = -L s ∨ -L (s + 1) = -L s + 1 := by
  rcases H.step s with h | h | h <;> omega

/-- The right end of the zone moves by at most one per round. -/
theorem P1.R_step (H : P1 F P b m X y L R) (s : ℕ) : R (s + 1) = R s ∨ R (s + 1) = R s + 1 := by
  rcases H.step s with h | h | h <;> omega

/-- The left end of the zone never moves back. -/
theorem P1.L_anti (H : P1 F P b m X y L R) {s t : ℕ} (h : s ≤ t) : L t ≤ L s := by
  have := mono_of_step (f := fun t => -L t) H.L_step h
  omega

/-- The right end of the zone never moves back. -/
theorem P1.R_mono (H : P1 F P b m X y L R) {s t : ℕ} (h : s ≤ t) : R s ≤ R t :=
  mono_of_step H.R_step h

/-- While two black holes are outside the zone, their runs are equal. -/
theorem P1.world_eq (H : P1 F P b m X y L R) {b' : V} : ∀ t,
    (∀ z, L t ≤ z → z ≤ R t → F.φ z ≠ b) → (∀ z, L t ≤ z → z ≤ R t → F.φ z ≠ b') →
    F.D P b X t = F.D P b' X t
  | 0, _, _ => rfl
  | t + 1, h, h' => by
    have hL := H.L_anti (show t ≤ t + 1 by omega)
    have hR := H.R_mono (show t ≤ t + 1 by omega)
    have ih := H.world_eq (b' := b') t (fun z h1 h2 => h z (by omega) (by omega))
      fun z h1 h2 => h' z (by omega) (by omega)
    rw [D_succ, D_succ, ← ih]
    refine stp_eq (fun i => ?_) fun i => ?_
    · have := h _ (H.lo (t + 1) i) (H.hi (t + 1) i)
      rw [← H.rep] at this
      exact this
    · have := h' _ (H.lo (t + 1) i) (H.hi (t + 1) i)
      rw [← H.rep] at this
      exact this

/-- The nodes outside the zone have their initial board. -/
theorem P1.fresh (H : P1 F P b m X y L R) : ∀ t z, R t < z → z < L t + n →
    (F.D P b X t).base.board (F.φ z) = board0Of P.mrk P.A
  | 0, _, _, _ => rfl
  | t + 1, z, h1, h2 => by
    have hL := H.L_anti (show t ≤ t + 1 by omega)
    have hR := H.R_mono (show t ≤ t + 1 by omega)
    rw [D_succ, board_quiet, H.fresh t z (by omega) (by omega)]
    intro i _ hi
    rw [H.rep] at hi
    have a1 := H.lo t i
    have a2 := H.hi t i
    have := F.inj _ _ hi (by omega) (by omega)
    omega

end phase1

/-- **The result of phase 1**: the agent `a` is destroyed wherever the black hole is among the
`k` nodes `p - 1, …, p - k`; the two others are the same in all these runs, between `g` and `f0`,
and see the same boards up to the black hole. -/
structure Stage (F : Fr G n) (P : Env V S) (k : ℕ) (m : ℤ) (X : ℕ → ℤ) (t1 : ℕ) (a : Fin 3)
    (p g f0 : ℤ) (y0 : Fin 3 → ℤ) : Prop where
  dead : ∀ j : ℤ, 1 ≤ j → j ≤ k → (F.D P (F.φ (p - j)) X t1).base.status a = .dead
  same : ∀ j : ℤ, 1 ≤ j → j ≤ k → ∀ i, i ≠ a →
    Same i (F.D P (F.φ (p - 1)) X t1) (F.D P (F.φ (p - j)) X t1)
  board : ∀ j : ℤ, 1 ≤ j → j ≤ k → ∀ z, g ≤ z → z < p - j + n →
    (F.D P (F.φ (p - 1)) X t1).base.board (F.φ z) = (F.D P (F.φ (p - j)) X t1).base.board (F.φ z)
  rep : ∀ i, i ≠ a → (F.D P (F.φ (p - 1)) X t1).base.pos i = F.φ (y0 i) ∧ g ≤ y0 i ∧ y0 i ≤ f0
  hg : p < g
  hf : f0 < p - k + n
  wide : g + m ≤ f0
  home : ∀ j : ℤ, 1 ≤ j → j ≤ k → F.φ (p - j) ≠ P.h

/-- **A lone agent explores `k` nodes in a window of `W` rounds**: whichever of them is the black
hole, the two others do not know it. -/
theorem P1.window {b : V} {m : ℤ} {X : ℕ → ℤ} {y : ℕ → Fin 3 → ℤ} {L R : ℕ → ℤ}
    (H : P1 F P b m X y L R) (hh : F.φ 0 = P.h) {t0 t1 W k : ℕ} (hn : 8 * m ≤ n)
    (hW : 2 * (W : ℤ) + 1 ≤ m) (hk : 1 ≤ k) (h01 : t0 ≤ t1) (h1 : t1 ≤ t0 + W)
    (hwid : R t1 - L t1 ≤ 4 * m) (hbz : ∀ z, L t1 ≤ z → z ≤ R t1 → F.φ z ≠ b)
    (hdrop : L t1 + k ≤ L t0) : ∃ a p g f0 y0, Stage F P k m X t1 a p g f0 y0 := by
  have hm : 1 ≤ m := by omega
  have hR1 : m ≤ R t1 := by have := H.R_mono (Nat.zero_le t1); rw [H.R0] at this; exact this
  have hL0 : L t0 ≤ -m := by have := H.L_anti (Nat.zero_le t0); rw [H.L0] at this; exact this
  obtain ⟨p, hp⟩ : ∃ p, p = L t0 := ⟨_, rfl⟩
  obtain ⟨ta, ha0, ha1, ha2, ha3⟩ := cross (f := fun t => -L t) H.L_step (s0 := t0)
    (v := -p + 1) (by omega) t1 h01 (by omega)
  obtain ⟨a, hya, -, hfar⟩ : ∃ a, y ta a = L ta ∧ y (ta + 1) a = L ta - 1 ∧
      ∀ i, i ≠ a → L ta + m ≤ y ta i := by
    rcases H.step ta with h | h | h
    · omega
    · exact h.2.2
    · omega
  have far0 : ∀ d : ℕ, y (ta + d) a ≤ p + d ∧ ∀ i, i ≠ a → p + m - d ≤ y (ta + d) i := by
    intro d
    induction d with
    | zero =>
      refine ⟨by rw [Nat.add_zero]; omega, fun i hi => ?_⟩
      have := hfar i hi
      rw [Nat.add_zero]; omega
    | succ d ih =>
      have := H.near1 (ta + d) a
      rw [← Nat.add_assoc]
      refine ⟨by push_cast; omega, fun i hi => ?_⟩
      have := ih.2 i hi
      have := H.near2 (ta + d) i
      push_cast; omega
  have far : ∀ t, ta ≤ t → t ≤ t1 → y t a ≤ p + W ∧ ∀ i, i ≠ a → p + W + 1 ≤ y t i := by
    intro t h2 h3
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h2
    obtain ⟨h4, h5⟩ := far0 d
    refine ⟨by omega, fun i hi => ?_⟩
    have := h5 i hi
    omega
  have zone : ∀ t, t ≤ t1 → ∀ i, L t1 ≤ y t i ∧ y t i ≤ R t1 := fun t ht i =>
    ⟨(H.L_anti ht).trans (H.lo t i), (H.hi t i).trans (H.R_mono ht)⟩
  have main : ∀ j : ℤ, 1 ≤ j → j ≤ k → ∀ t, t ≤ t1 → L t ≤ p - j →
      (F.D P (F.φ (p - j)) X t).base.status a = .dead ∧
      (∀ i, i ≠ a → Same i (F.D P b X t) (F.D P (F.φ (p - j)) X t)) ∧
      (∀ z, p + W + 1 ≤ z → z ≤ R t1 → (F.D P b X t).base.board (F.φ z) =
        (F.D P (F.φ (p - j)) X t).base.board (F.φ z)) ∧
      ∀ z, R t < z → z < p - j + n →
        (F.D P (F.φ (p - j)) X t).base.board (F.φ z) = board0Of P.mrk P.A := by
    intro j hj1 hj2 t
    induction t with
    | zero => intro _ h3; have := H.L_anti (Nat.zero_le t0); omega
    | succ t ih =>
      intro h2 h3
      have hta : ta ≤ t := by
        by_contra hlt
        have := H.L_anti (show t + 1 ≤ ta by omega)
        omega
      obtain ⟨fa, fo⟩ := far t hta (by omega)
      obtain ⟨-, fo'⟩ := far (t + 1) (by omega) h2
      have hRm := H.R_mono (show t ≤ t + 1 by omega)
      have hR' := H.R_mono h2
      have n1 : ∀ i, i ≠ a → (F.stp P b (X t) (F.D P b X t)).base.pos i ≠ b := by
        intro i _
        have h4 := zone (t + 1) h2 i
        have := hbz _ h4.1 h4.2
        rw [← H.rep] at this
        exact this
      have n2 : ∀ i, i ≠ a → (F.stp P b (X t) (F.D P b X t)).base.pos i ≠ F.φ (p - j) := by
        intro i hi q
        have h4 := zone (t + 1) h2 i
        have h5 := fo' i hi
        rw [← D_succ, H.rep] at q
        have := F.inj _ _ q (by omega) (by omega)
        omega
      -- the agent `a` is outside the region
      have hout : ¬ ∃ z, p + W + 1 ≤ z ∧ z ≤ R t1 ∧ (F.D P b X t).base.pos a = F.φ z := by
        rintro ⟨z, h4, h5, h6⟩
        rw [H.rep] at h6
        have h7 := zone t (by omega) a
        have := F.inj _ _ h6 (by omega) (by omega)
        omega
      have hin : ∀ i, i ≠ a →
          ∃ z, p + W + 1 ≤ z ∧ z ≤ R t1 ∧ (F.D P b X t).base.pos i = F.φ z := fun i hi =>
        ⟨y t i, fo i hi, (zone t (by omega) i).2, H.rep t i⟩
      by_cases hL : L t ≤ p - j
      · obtain ⟨i1, i2, i3, i4⟩ := ih (by omega) hL
        have hag : Ag (fun i => i ≠ a)
            (fun v => ∃ z, p + W + 1 ≤ z ∧ z ≤ R t1 ∧ v = F.φ z)
            (F.D P b X t) (F.D P (F.φ (p - j)) X t) := by
          refine ⟨i2, hin, fun i hi _ => ?_, fun i hi h4 => ?_, ?_⟩
          · obtain rfl : i = a := not_not.mp hi
            exact hout
          · obtain rfl : i = a := not_not.mp hi
            rw [i1] at h4; cases h4
          · rintro v ⟨z, h4, h5, rfl⟩; exact i3 z h4 h5
        obtain ⟨s1, s2⟩ := hag.step (F := F) (P := P) (x := X t) n1 n2
        refine ⟨dead_stp i1, s1, fun z h4 h5 => s2 _ ⟨z, h4, h5, rfl⟩, fun z h4 h5 => ?_⟩
        rw [D_succ, board_quiet, i4 z (by omega) h5]
        intro i hi q
        by_cases hia : i = a
        · subst hia; rw [i1] at hi; cases hi
        · rw [← (i2 i hia).pos, H.rep] at q
          have := fo i hia
          have := H.hi t i
          have := F.inj _ _ q (by omega) (by omega)
          omega
      · have hstep : L (t + 1) = L t - 1 ∧ ∃ a', y t a' = L t ∧ y (t + 1) a' = L t - 1 := by
          rcases H.step t with h | ⟨h, -, a', h5, h6, -⟩ | h
          · omega
          · exact ⟨h, a', h5, h6⟩
          · omega
        obtain ⟨hs1, a', hs2, hs3⟩ := hstep
        have hLt := H.L_anti (show t ≤ t + 1 by omega)
        have hLt1 := H.L_anti h2
        have hLa := H.L_anti hta
        have heq : F.D P b X t = F.D P (F.φ (p - j)) X t := by
          refine H.world_eq t (fun z h4 h5 => hbz z (by omega) (by omega)) fun z h4 h5 q => ?_
          have := F.inj _ _ q (by omega) (by omega)
          omega
        obtain rfl : a' = a := by
          by_contra hne
          have := fo a' hne
          omega
        have hag : Ag (fun i => i ≠ a')
            (fun v => ∃ z, p + W + 1 ≤ z ∧ z ≤ R t1 ∧ v = F.φ z)
            (F.D P b X t) (F.D P b X t) := by
          refine ⟨fun i _ => Same.refl' _ _, hin, fun i hi _ => ?_, fun i hi h4 => ?_,
            fun _ _ => rfl⟩
          · obtain rfl : i = a' := not_not.mp hi
            exact hout
          · obtain rfl : i = a' := not_not.mp hi
            exact hout
        obtain ⟨s1, s2⟩ := hag.step (F := F) (P := P) (x := X t) n1 n2
        rw [D_succ, D_succ, ← heq]
        refine ⟨?_, s1, fun z h4 h5 => s2 _ ⟨z, h4, h5, rfl⟩, fun z h4 h5 => ?_⟩
        · refine enter_dead ?_ ?_
          · rw [H.rep]
            intro q
            have := F.inj _ _ q (by omega) (by omega)
            omega
          · rw [stp_pos _ b, ← D_succ, H.rep, hs3]; congr 1; omega
        · rw [board_quiet, H.fresh t z (by omega) (by omega)]
          intro i _ q
          rw [H.rep] at q
          have := H.lo t i
          have := H.hi t i
          have := F.inj _ _ q (by omega) (by omega)
          omega
  have hta1 : ta ≤ t1 := by omega
  obtain ⟨-, m2, m3, m4⟩ := main 1 le_rfl (by omega) t1 le_rfl (by omega)
  refine ⟨a, p, p + W + 1, R t1, y t1, ⟨fun j h2 h3 => (main j h2 h3 t1 le_rfl (by omega)).1,
    fun j h2 h3 i hi => Same.trans' (Same.symm' (m2 i hi))
      ((main j h2 h3 t1 le_rfl (by omega)).2.1 i hi),
    fun j h2 h3 z h4 h5 => ?_, fun i hi => ⟨?_, (far t1 hta1 le_rfl).2 i hi, H.hi t1 i⟩,
    by omega, by omega, by omega, fun j h2 h3 q => ?_⟩⟩
  · obtain ⟨-, -, q3, q4⟩ := main j h2 h3 t1 le_rfl (by omega)
    by_cases hz : z ≤ R t1
    · rw [← m3 z h4 hz, q3 z h4 hz]
    · rw [m4 z (by omega) (by omega), q4 z (by omega) h5]
  · rw [← (m2 i hi).pos, H.rep]
  · rw [← hh] at q
    have := F.inj _ _ q (by omega) (by omega)
    omega

/-! ## Phase 2: two agents and `k` candidate nodes -/

/-- **Phase 2.**  The agent `a` is destroyed; the two others are between `g` and the frontier
`f s`, which grows only when one of them is at the frontier and the other one at `g`.  The run is
the one with the black hole at `p - 1`, the candidate that the frontier reaches last. -/
structure P2 (F : Fr G n) (P : Env V S) (k : ℕ) (m : ℤ) (X : ℕ → ℤ) (t1 : ℕ) (a : Fin 3)
    (p g : ℤ) (y : ℕ → Fin 3 → ℤ) (f : ℕ → ℤ) : Prop where
  dead : ∀ j : ℤ, 1 ≤ j → j ≤ k → (F.D P (F.φ (p - j)) X t1).base.status a = .dead
  same : ∀ j : ℤ, 1 ≤ j → j ≤ k → ∀ i, i ≠ a →
    Same i (F.D P (F.φ (p - 1)) X t1) (F.D P (F.φ (p - j)) X t1)
  board : ∀ j : ℤ, 1 ≤ j → j ≤ k → ∀ z, g ≤ z → z < p - j + n →
    (F.D P (F.φ (p - 1)) X t1).base.board (F.φ z) = (F.D P (F.φ (p - j)) X t1).base.board (F.φ z)
  rep : ∀ s i, i ≠ a → (F.D P (F.φ (p - 1)) X (t1 + s)).base.pos i = F.φ (y s i) ∧
    g ≤ y s i ∧ y s i ≤ f s
  near : ∀ s i, i ≠ a → y (s + 1) i ≤ y s i + 1 ∧ y s i ≤ y (s + 1) i + 1
  step : ∀ s, f (s + 1) = f s ∨ (f (s + 1) = f s + 1 ∧ ∃ i1 i2, i1 ≠ a ∧ i2 ≠ a ∧
    y s i1 = f s ∧ y (s + 1) i1 = f s + 1 ∧ y s i2 = g)
  hg : p < g
  hf : f 0 < p - k + n
  wide : g + m ≤ f 0
  home : ∀ j : ℤ, 1 ≤ j → j ≤ k → F.φ (p - j) ≠ P.h

/-- **The adversary of phase 2.** -/
theorem Stage.exists_P2 {k : ℕ} {m : ℤ} {X : ℕ → ℤ} {t1 : ℕ} {a : Fin 3} {p g f0 : ℤ}
    {y0 : Fin 3 → ℤ} (H : Stage F P k m X t1 a p g f0 y0) :
    ∃ X' y f, P2 F P k m X' t1 a p g y f := by
  obtain ⟨X', u, hX, e, h⟩ := drive_from (F := F) (P := P) (b := F.φ (p - 1))
    (ι := (Fin 3 → ℤ) × ℤ)
    (I := fun c s => ∀ i, i ≠ a → c.base.pos i = F.φ (s.1 i) ∧ g ≤ s.1 i ∧ s.1 i ≤ s.2)
    (J := fun s s' => (∀ i, i ≠ a → s'.1 i ≤ s.1 i + 1 ∧ s.1 i ≤ s'.1 i + 1) ∧
      (s'.2 = s.2 ∨ (s'.2 = s.2 + 1 ∧ ∃ i1 i2, i1 ≠ a ∧ i2 ≠ a ∧
        s.1 i1 = s.2 ∧ s'.1 i1 = s.2 + 1 ∧ s.1 i2 = g)))
    (by
      rintro c ⟨y, f⟩ hr
      dsimp only at hr ⊢
      rcases gate (F := F) (P := P) (b := F.φ (p - 1)) (Q := fun i => i ≠ a) hr with
        ⟨x, y', h⟩ | ⟨⟨x, y', h, i, hi, h1, h2⟩, _, _, -, i', hi', h1', -⟩
      · exact ⟨x, ⟨y', f⟩, fun i hi => ⟨(h i hi).1, (h i hi).2.1, (h i hi).2.2.1⟩,
          fun i hi => (h i hi).2.2.2, Or.inl rfl⟩
      · exact ⟨x, ⟨y', f + 1⟩, fun i hi => ⟨(h i hi).1, (h i hi).2.1, (h i hi).2.2.1⟩,
          fun i hi => (h i hi).2.2.2, Or.inr ⟨rfl, i, i', hi, hi', h1, h2, h1'⟩⟩)
    (X := X) (t1 := t1) (s0 := (y0, f0)) H.rep
  have hc : ∀ b, F.D P b X' t1 = F.D P b X t1 := fun b => D_congr b hX
  exact ⟨X', fun s => (u s).1, fun s => (u s).2,
    { dead := fun j h1 h2 => by rw [hc]; exact H.dead j h1 h2
      same := fun j h1 h2 => by rw [hc, hc]; exact H.same j h1 h2
      board := fun j h1 h2 => by rw [hc, hc]; exact H.board j h1 h2
      rep := fun s => (h s).1
      near := fun s => (h s).2.1
      step := fun s => (h s).2.2
      hg := H.hg
      hf := by rw [e]; exact H.hf
      wide := by rw [e]; exact H.wide
      home := H.home }⟩

/-! ## Phase 3: the last agent is confined for ever -/

/-- **One agent alone** between `g` and `g + W`, with the same view for two places of the black
hole outside, never finds out ([DiLuna2025DynamicBHS] p. 13: "the adversary can perpetually block
a on two neighbor nodes"). -/
theorem Solv.confine {T : ℕ} (hs : Solv F P T) {b b' : V} (hb : b ≠ P.h) (hb' : b' ≠ P.h)
    (hne : b ≠ b') {X : ℕ → ℤ} {r W : ℕ} (hW : 1 ≤ W) {i2 : Fin 3} {g y : ℤ}
    (hd : ∀ i, i ≠ i2 → (F.D P b X r).base.status i = .dead ∧
      (F.D P b' X r).base.status i = .dead)
    (hsm : Same i2 (F.D P b X r) (F.D P b' X r))
    (hbd : ∀ z, g ≤ z → z ≤ g + W →
      (F.D P b X r).base.board (F.φ z) = (F.D P b' X r).base.board (F.φ z))
    (hp : (F.D P b X r).base.pos i2 = F.φ y) (h1 : g ≤ y) (h2 : y ≤ g + W)
    (hz : ∀ z, g ≤ z → z ≤ g + W → F.φ z ≠ b ∧ F.φ z ≠ b') : False := by
  obtain ⟨X', u, hX, -, h⟩ := drive_from (F := F) (P := P) (b := b) (ι := ℤ)
    (I := fun c s => c.base.pos i2 = F.φ s ∧ g ≤ s ∧ s ≤ g + W) (J := fun _ _ => True)
    (by
      intro c s hr
      rcases gate (F := F) (P := P) (b := b) (Q := fun i => i = i2) (y := fun _ => s)
        (lo := g) (hi := g + W) (fun i hi => hi ▸ hr) with
        ⟨x, y', h⟩ | ⟨⟨_, _, -, _, -, h3, -⟩, _, _, -, _, -, h4, -⟩
      · exact ⟨x, y' i2, ⟨(h i2 rfl).1, (h i2 rfl).2.1, (h i2 rfl).2.2.1⟩, trivial⟩
      · omega)
    (X := X) (t1 := r) (s0 := y) ⟨hp, h1, h2⟩
  have hc : ∀ b, F.D P b X' r = F.D P b X r := fun b => D_congr b hX
  have key : ∀ s, (∀ i, i ≠ i2 → (F.D P b X' (r + s)).base.status i = .dead ∧
      (F.D P b' X' (r + s)).base.status i = .dead) ∧
      Same i2 (F.D P b X' (r + s)) (F.D P b' X' (r + s)) ∧
      ∀ z, g ≤ z → z ≤ g + W → (F.D P b X' (r + s)).base.board (F.φ z) =
        (F.D P b' X' (r + s)).base.board (F.φ z) := by
    intro s
    induction s with
    | zero => rw [Nat.add_zero, hc, hc]; exact ⟨hd, hsm, hbd⟩
    | succ s ih =>
      obtain ⟨k1, k2, k3⟩ := ih
      have hag : Ag (fun i => i = i2) (fun v => ∃ z, g ≤ z ∧ z ≤ g + W ∧ v = F.φ z)
          (F.D P b X' (r + s)) (F.D P b' X' (r + s)) := by
        refine ⟨fun i hi => hi ▸ k2, fun i hi => ?_, fun i hi h4 => ?_, fun i hi h4 => ?_, ?_⟩
        · subst hi
          obtain ⟨h5, h6, h7⟩ := (h s).1
          exact ⟨_, h6, h7, h5⟩
        · rw [(k1 i hi).1] at h4; cases h4
        · rw [(k1 i hi).2] at h4; cases h4
        · rintro v ⟨z, h5, h6, rfl⟩; exact k3 z h5 h6
      obtain ⟨h5, h6, h7⟩ := (h (s + 1)).1
      have h8 := hz _ h6 h7
      rw [← h5] at h8
      obtain ⟨s1, s2⟩ := hag.step (F := F) (P := P) (b := b) (b' := b') (x := X' (r + s))
        (fun i hi => hi ▸ h8.1) fun i hi => hi ▸ h8.2
      exact ⟨fun i hi => ⟨dead_stp (k1 i hi).1, dead_stp (k1 i hi).2⟩, s1 i2 rfl,
        fun z h9 h10 => s2 _ ⟨z, h9, h10, rfl⟩⟩
  refine hs.clash hb hb' hne X' (r := r + T) (by omega) fun i hi => ?_
  by_cases hi2 : i = i2
  · exact hi2 ▸ (key T).2.1
  · exact absurd ((key T).1 i hi2).1 hi

section phase2
variable {k : ℕ} {m : ℤ} {X : ℕ → ℤ} {t1 : ℕ} {a : Fin 3} {p g : ℤ} {y : ℕ → Fin 3 → ℤ}
  {f : ℕ → ℤ}

/-- The frontier moves by at most one per round. -/
theorem P2.f_step (H : P2 F P k m X t1 a p g y f) (s : ℕ) : f (s + 1) = f s ∨ f (s + 1) = f s + 1 :=
  (H.step s).imp id fun h => h.1

/-- Until the frontier reaches the candidate `p - j`, the run with the black hole there looks the
same to the two agents as the run with the black hole at `p - 1`. -/
theorem P2.agree (H : P2 F P k m X t1 a p g y f) {j : ℤ} (h1 : 1 ≤ j) (h2 : j ≤ k) : ∀ s,
    f s < p - j + n → (F.D P (F.φ (p - j)) X (t1 + s)).base.status a = .dead ∧
      (∀ i, i ≠ a → Same i (F.D P (F.φ (p - 1)) X (t1 + s)) (F.D P (F.φ (p - j)) X (t1 + s))) ∧
      ∀ z, g ≤ z → z < p - j + n → (F.D P (F.φ (p - 1)) X (t1 + s)).base.board (F.φ z) =
        (F.D P (F.φ (p - j)) X (t1 + s)).base.board (F.φ z) := by
  intro s
  induction s with
  | zero => exact fun _ => ⟨H.dead j h1 h2, H.same j h1 h2, H.board j h1 h2⟩
  | succ s ih =>
    intro hfs
    have hg := H.hg
    obtain ⟨i1, i2, i3⟩ := ih (by rcases H.f_step s with h | h <;> omega)
    have hag : Ag (fun i => i ≠ a) (fun v => ∃ z, g ≤ z ∧ z < p - j + n ∧ v = F.φ z)
        (F.D P (F.φ (p - 1)) X (t1 + s)) (F.D P (F.φ (p - j)) X (t1 + s)) := by
      refine ⟨i2, fun i hi => ?_, fun i hi h4 => ?_, fun i hi h4 => ?_, ?_⟩
      · obtain ⟨h5, h6, h7⟩ := H.rep s i hi
        exact ⟨_, h6, by rcases H.f_step s with h | h <;> omega, h5⟩
      · obtain rfl : i = a := not_not.mp hi
        rw [dead_D (H.dead 1 le_rfl (by omega)) s] at h4; cases h4
      · obtain rfl : i = a := not_not.mp hi
        rw [i1] at h4; cases h4
      · rintro v ⟨z, h5, h6, rfl⟩; exact i3 z h5 h6
    have hn : ∀ j' : ℤ, 1 ≤ j' → j' ≤ j → ∀ i, i ≠ a →
        (F.stp P (F.φ (p - 1)) (X (t1 + s)) (F.D P (F.φ (p - 1)) X (t1 + s))).base.pos i ≠
          F.φ (p - j') := by
      intro j' h3 h4 i hi q
      obtain ⟨h5, h6, h7⟩ := H.rep (s + 1) i hi
      have := F.inj _ _ (h5.symm.trans q) (by omega) (by omega)
      omega
    obtain ⟨s1, s2⟩ := hag.step (F := F) (P := P) (x := X (t1 + s)) (hn 1 le_rfl h1)
      (hn j h1 le_rfl)
    exact ⟨dead_stp i1, s1, fun z h5 h6 => s2 _ ⟨z, h5, h6, rfl⟩⟩

/-- The agent that takes the frontier into the black hole is destroyed. -/
theorem P2.enter (H : P2 F P k m X t1 a p g y f) (hn : 2 ≤ n) {j : ℤ} (h1 : 1 ≤ j) (h2 : j ≤ k)
    {s : ℕ} {i1 : Fin 3} (hi : i1 ≠ a) (e : f s = p - j + n - 1) (e1 : y s i1 = f s)
    (e2 : y (s + 1) i1 = f s + 1) :
    (F.D P (F.φ (p - j)) X (t1 + s + 1)).base.status i1 = .dead := by
  obtain ⟨q1, q2, q3⟩ := H.agree h1 h2 s (by omega)
  have hg := H.hg
  have hgf := (H.rep s i1 hi).2
  have hz : ∀ i, (fun i => i = i1) i → (F.stp P (F.φ (p - 1)) (X (t1 + s))
      (F.D P (F.φ (p - 1)) X (t1 + s))).base.pos i = F.φ (p - j) := by
    rintro i rfl
    refine (H.rep (s + 1) i hi).1.trans ?_
    rw [e2, e, ← F.per (p - j)]; congr 1; omega
  change (F.stp P (F.φ (p - j)) (X (t1 + s))
    (F.D P (F.φ (p - j)) X (t1 + s))).base.status i1 = .dead
  refine enter_dead ?_ ?_
  · rw [← (q2 i1 hi).pos, (H.rep s i1 hi).1]
    intro q
    have := F.inj _ _ q (by omega) (by omega)
    omega
  · -- the move does not depend on the black hole
    have hr := (q2 i1 hi)
    have hag : AgreeOn (fun v => ∃ z, g ≤ z ∧ z < p - j + n ∧ v = F.φ z)
        (F.D P (F.φ (p - 1)) X (t1 + s)) (F.D P (F.φ (p - j)) X (t1 + s)) := by
      refine ⟨?_, fun i h4 => ?_⟩
      · rintro v ⟨z, h5, h6, rfl⟩; exact q3 z h5 h6
      · by_cases hia : i = a
        · subst hia
          rw [q1, dead_D (H.dead 1 le_rfl (by omega)) s] at h4
          rcases h4 with ⟨h4, -⟩ | ⟨h4, -⟩ <;> cases h4
        · exact q2 i hia
    have hd := hag.dres_eq G (F.cut (X (t1 + s))) P.sn P.A hr
      ⟨_, hgf.1, by omega, (H.rep s i1 hi).1⟩
    refine Eq.trans ?_ (hz i1 rfl)
    change (dmoveOf _ _ _ _ _ _ _).1 = (dmoveOf _ _ _ _ _ _ _).1
    unfold dmoveOf
    rw [← hd, ← hr.status, ← hr.pos, ← hr.entry]
    split_ifs
    · exact (dafter_hole _ _ _ _ _ _ _).1
    · rfl

/-- **Every candidate node costs `W` rounds**: if the frontier passes two consecutive candidates
within fewer rounds, the agent near `g` cannot tell them apart. -/
theorem P2.gap (H : P2 F P k m X t1 a p g y f) {T : ℕ} (hs : Solv F P T) {W : ℕ} (hW : 1 ≤ W)
    (hm : 2 * (W : ℤ) + 2 ≤ m) {j : ℤ} (h1 : 2 ≤ j) (h2 : j ≤ k) {s s' : ℕ} (hss : s < s')
    (e1 : f s = p - j + n - 1) (e2 : f (s + 1) = p - j + n) (e3 : f s' = p - j + n)
    (e4 : f (s' + 1) = p - j + n + 1) : s + W ≤ s' := by
  by_contra hlt
  have hg := H.hg
  have hwide := H.wide
  have hf0 := H.hf
  have hfm := mono_of_step H.f_step (Nat.zero_le s)
  obtain ⟨i1, i2, hi1, hi2, a1, a2, a3⟩ : ∃ i1 i2, i1 ≠ a ∧ i2 ≠ a ∧
      y s i1 = f s ∧ y (s + 1) i1 = f s + 1 ∧ y s i2 = g := by
    rcases H.step s with h | h
    · omega
    · exact h.2
  have h12 : i1 ≠ i2 := by rintro rfl; omega
  have hall : ∀ i, i ≠ i2 → i = a ∨ i = i1 := by intro i hi; omega
  have traj : ∀ d : ℕ, y (s + d) i2 ≤ g + d ∧ f s - d ≤ y (s + d) i1 := by
    intro d
    induction d with
    | zero => rw [Nat.add_zero]; constructor <;> push_cast <;> omega
    | succ d ih =>
      have := H.near (s + d) i1 hi1
      have := H.near (s + d) i2 hi2
      rw [← Nat.add_assoc]
      constructor <;> push_cast <;> omega
  have traj' : ∀ r, s ≤ r → r ≤ s' + 1 → y r i2 ≤ g + W ∧ g + W < y r i1 := by
    intro r h3 h4
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h3
    have := traj d
    omega
  -- the region of the agent near `g`
  let Rg : V → Prop := fun v => ∃ z, g ≤ z ∧ z ≤ g + W ∧ v = F.φ z
  have hin : ∀ r, s ≤ r → r ≤ s' + 1 → ∀ i, i = i2 →
      Rg ((F.D P (F.φ (p - 1)) X (t1 + r)).base.pos i) := by
    rintro r h3 h4 i rfl
    exact ⟨_, (H.rep r i hi2).2.1, (traj' r h3 h4).1, (H.rep r i hi2).1⟩
  have hout1 : ∀ r, s ≤ r → r ≤ s' →
      ¬ Rg ((F.D P (F.φ (p - 1)) X (t1 + r)).base.pos i1) := by
    rintro r h3 h4 ⟨z, h5, h6, h7⟩
    obtain ⟨h8, h9, h10⟩ := H.rep r i1 hi1
    have := mono_of_step H.f_step h4
    have := (traj' r h3 (by omega)).2
    have := F.inj _ _ (h8.symm.trans h7) (by omega) (by omega)
    omega
  have hout : ∀ r, s ≤ r → r ≤ s' → ∀ i, i ≠ i2 →
      (F.D P (F.φ (p - 1)) X (t1 + r)).base.status i = .here →
      ¬ Rg ((F.D P (F.φ (p - 1)) X (t1 + r)).base.pos i) := by
    intro r h3 h4 i hi h5
    rcases hall i hi with rfl | rfl
    · rw [dead_D (H.dead 1 le_rfl (by omega)) r] at h5; cases h5
    · exact hout1 r h3 h4
  have hne : ∀ r, s ≤ r → r ≤ s' → ∀ j' : ℤ, 1 ≤ j' → j' ≤ j → ∀ i, i = i2 →
      (F.stp P (F.φ (p - 1)) (X (t1 + r)) (F.D P (F.φ (p - 1)) X (t1 + r))).base.pos i ≠
        F.φ (p - j') := by
    rintro r h3 h4 j' h5 h6 i rfl q
    obtain ⟨h8, h9, h10⟩ := H.rep (r + 1) i hi2
    have := (traj' (r + 1) (by omega) (by omega)).1
    have := F.inj _ _ (h8.symm.trans q) (by omega) (by omega)
    omega
  -- a round in which the frontier has not yet passed the candidate `j'`
  have first : ∀ r, s ≤ r → r ≤ s' → ∀ j' : ℤ, 1 ≤ j' → j' ≤ j → f r < p - j' + n →
      Same i2 (F.D P (F.φ (p - 1)) X (t1 + r + 1)) (F.D P (F.φ (p - j')) X (t1 + r + 1)) ∧
      ∀ v, Rg v → (F.D P (F.φ (p - 1)) X (t1 + r + 1)).base.board v =
        (F.D P (F.φ (p - j')) X (t1 + r + 1)).base.board v := by
    intro r h3 h4 j' h5 h6 h7
    obtain ⟨q1, q2, q3⟩ := H.agree h5 (by omega) r h7
    have := mono_of_step H.f_step h3
    have hag : Ag (fun i => i = i2) Rg (F.D P (F.φ (p - 1)) X (t1 + r))
        (F.D P (F.φ (p - j')) X (t1 + r)) := by
      refine ⟨fun i hi => q2 i (hi ▸ hi2), hin r h3 (by omega), hout r h3 h4,
        fun i hi h8 => ?_, ?_⟩
      · rcases hall i hi with rfl | rfl
        · rw [q1] at h8; cases h8
        · rw [← (q2 i hi1).pos]; exact hout1 r h3 h4
      · rintro v ⟨z, h8, h9, rfl⟩; exact q3 z h8 (by omega)
    obtain ⟨s1, s2⟩ := hag.step (F := F) (P := P) (x := X (t1 + r))
      (hne r h3 h4 1 le_rfl (by omega)) (hne r h3 h4 j' h5 h6)
    exact ⟨s1 i2 rfl, s2⟩
  -- the black hole at `p - j`: `i1` is destroyed in round `s`
  have U : ∀ d, s + d ≤ s' →
      (F.D P (F.φ (p - j)) X (t1 + (s + d) + 1)).base.status i1 = .dead ∧
      Same i2 (F.D P (F.φ (p - 1)) X (t1 + (s + d) + 1))
        (F.D P (F.φ (p - j)) X (t1 + (s + d) + 1)) ∧
      ∀ v, Rg v → (F.D P (F.φ (p - 1)) X (t1 + (s + d) + 1)).base.board v =
        (F.D P (F.φ (p - j)) X (t1 + (s + d) + 1)).base.board v := by
    intro d
    induction d with
    | zero =>
      intro _
      exact ⟨H.enter (by omega) (by omega) h2 hi1 e1 a1 a2,
        first s le_rfl hss.le j (by omega) le_rfl (by omega)⟩
    | succ d ih =>
      intro h3
      obtain ⟨q1, q2, q3⟩ := ih (by omega)
      have hag : Ag (fun i => i = i2) Rg (F.D P (F.φ (p - 1)) X (t1 + (s + d + 1)))
          (F.D P (F.φ (p - j)) X (t1 + (s + d + 1))) := by
        refine ⟨fun i hi => hi ▸ q2, hin (s + d + 1) (by omega) (by omega),
          hout (s + d + 1) (by omega) h3, fun i hi h8 => ?_, q3⟩
        rcases hall i hi with rfl | rfl
        · rw [dead_D (H.dead j (by omega) h2) (s + d + 1)] at h8; cases h8
        · rw [show t1 + (s + d + 1) = t1 + (s + d) + 1 by omega, q1] at h8; cases h8
      obtain ⟨s1, s2⟩ := hag.step (F := F) (P := P) (x := X (t1 + (s + d + 1)))
        (hne (s + d + 1) (by omega) h3 1 le_rfl (by omega))
        (hne (s + d + 1) (by omega) h3 j (by omega) le_rfl)
      exact ⟨dead_stp q1, s1 i2 rfl, s2⟩
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hss.le
  obtain ⟨u1, u2, u3⟩ := U d le_rfl
  -- the black hole at `p - (j - 1)`: `i1` is destroyed in round `s'`
  obtain ⟨w2, w3⟩ := first (s + d) (by omega) le_rfl (j - 1) (by omega) (by omega) (by omega)
  have w1 : (F.D P (F.φ (p - (j - 1))) X (t1 + (s + d) + 1)).base.status i1 = .dead := by
    obtain ⟨i3, -, hi3, -, b1, b2, -⟩ : ∃ i1 i2, i1 ≠ a ∧ i2 ≠ a ∧
        y (s + d) i1 = f (s + d) ∧ y (s + d + 1) i1 = f (s + d) + 1 ∧ y (s + d) i2 = g := by
      rcases H.step (s + d) with h | h
      · omega
      · exact h.2
    have h32 : i3 ≠ i2 := by
      rintro rfl
      have := (traj' (s + d) (by omega) (by omega)).1
      omega
    obtain rfl : i3 = i1 := (hall i3 h32).resolve_left hi3
    exact H.enter (by omega) (by omega) (by omega) hi3 (by omega) b1 b2
  have hdj : ∀ j' : ℤ, 1 ≤ j' → j' ≤ k →
      (F.D P (F.φ (p - j')) X (t1 + (s + d) + 1)).base.status a = .dead := fun j' h3 h4 =>
    dead_D (H.dead j' h3 h4) (s + d + 1)
  have hz : ∀ j' : ℤ, 1 ≤ j' → j' ≤ j → ∀ z, g ≤ z → z ≤ g + W → F.φ z ≠ F.φ (p - j') := by
    intro j' h3 h4 z h5 h6 q
    have := F.inj _ _ q (by omega) (by omega)
    omega
  obtain ⟨r1, r2, -⟩ := H.rep (s + d + 1) i2 hi2
  refine hs.confine (H.home j (by omega) h2) (H.home (j - 1) (by omega) (by omega)) ?_
    (X := X) (r := t1 + (s + d) + 1) hW (i2 := i2) (g := g) (y := y (s + d + 1) i2) ?_
    (Same.trans' (Same.symm' u2) w2) (fun z h3 h4 => ?_) (u2.pos.symm.trans r1) r2
    (traj' (s + d + 1) (by omega) (by omega)).1
    fun z h3 h4 => ⟨hz j (by omega) le_rfl z h3 h4, hz (j - 1) (by omega) (by omega) z h3 h4⟩
  · intro q
    have := F.inj _ _ q (by omega) (by omega)
    omega
  · intro i hi
    rcases hall i hi with rfl | rfl
    · exact ⟨hdj j (by omega) h2, hdj (j - 1) (by omega) (by omega)⟩
    · exact ⟨u1, w1⟩
  · exact (u3 _ ⟨z, h3, h4, rfl⟩).symm.trans (w3 _ ⟨z, h3, h4, rfl⟩)

/-- Passing `i` further candidates takes `i * W` rounds. -/
theorem P2.count (H : P2 F P k m X t1 a p g y f) {T : ℕ} (hs : Solv F P T) {W : ℕ} (hW : 1 ≤ W)
    (hm : 2 * (W : ℤ) + 2 ≤ m) : ∀ i : ℕ, i + 2 ≤ k → ∀ s, p - k + n + i ≤ f s → i * W ≤ s
  | 0, _, _, _ => by simp
  | i + 1, hi, s, h => by
    have hf0 := H.hf
    push_cast at h
    obtain ⟨s', -, h1, h2, h3⟩ := cross H.f_step (s0 := 0) (v := p - k + n + (i + 1)) (by omega) s
      (Nat.zero_le _) (by omega)
    obtain ⟨s'', -, h4, h5, h6⟩ := cross H.f_step (s0 := 0) (v := p - k + n + i) (by omega) s'
      (Nat.zero_le _) (by omega)
    have h7 := H.count hs hW hm i (by omega) (s'' + 1) (by omega)
    have h8 := H.gap hs hW hm (j := k - i) (by omega) (by omega) h4 (by omega) (by omega)
      (by omega) (by omega)
    have : (i + 1) * W = i * W + W := by ring
    omega

/-- **Phase 2 takes `(k - 2) W` rounds.** -/
theorem P2.time (H : P2 F P k m X t1 a p g y f) {T : ℕ} (hs : Solv F P T) {W : ℕ} (hW : 1 ≤ W)
    (hm : 2 * (W : ℤ) + 2 ≤ m) (hk : 2 ≤ k) (hn : 2 ≤ n) (ht : t1 ≤ T) : (k - 2) * W ≤ T := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le ht
  have hreach : p - 2 + n ≤ f s := by
    by_contra hlt
    obtain ⟨-, q2, -⟩ := H.agree (j := 2) (by omega) (by omega) s (by omega)
    refine hs.clash (H.home 1 le_rfl (by omega)) (H.home 2 (by omega) (by omega)) ?_ X le_rfl
      fun i hi => ?_
    · intro q
      have := F.inj _ _ q (by omega) (by omega)
      omega
    · by_cases hia : i = a
      · subst hia; exact absurd (dead_D (H.dead 1 le_rfl (by omega)) s) hi
      · exact q2 i hia
  have := H.count hs hW hm (k - 2) (by omega) s (by omega)
  omega

end phase2

/-! ## The two phases together -/

/-- If a sequence grows by at most `q` in every window of `W` rounds, it grows by at most `i q`
in `i W` rounds. -/
theorem pigeon {f : ℕ → ℤ} {W ts : ℕ} {q : ℤ}
    (h : ∀ t0 t1, t0 ≤ t1 → t1 ≤ t0 + W → t1 ≤ ts → f t1 ≤ f t0 + q) (hq : 0 ≤ q) :
    ∀ i t : ℕ, t ≤ i * W → t ≤ ts → f t ≤ f 0 + i * q
  | 0, t, h1, _ => by obtain rfl : t = 0 := by simpa using h1
                      simp
  | i + 1, t, h1, h2 => by
    have e : (i + 1) * W = i * W + W := by ring
    have h3 := pigeon h hq i (t - W) (by omega) (by omega)
    have h4 := h (t - W) t (by omega) (by omega) h2
    push_cast
    linarith

/-- The time bound when the zone has grown by `m` nodes on the left. -/
theorem P1.time_left {D : ℕ} {b : V} {X : ℕ → ℤ} {y : ℕ → Fin 3 → ℤ} {L R : ℕ → ℤ}
    (H : P1 F P b (3 * (D : ℤ)) X y L R) (hh : F.φ 0 = P.h) {T : ℕ} (hs : Solv F P T)
    (hD : 2 ≤ D) (hn : 24 * D ≤ n) {ts k : ℕ} (hts : ts ≤ T) (hk : 2 ≤ k)
    (hkD : (T / D + 1) * k ≤ 3 * D) (hwid : R ts - L ts ≤ 4 * (3 * (D : ℤ)))
    (hbz : ∀ z, L ts ≤ z → z ≤ R ts → F.φ z ≠ b) (hL : L ts ≤ -(2 * (3 * (D : ℤ)))) :
    (k - 2) * D ≤ T := by
  have : ∃ t0 t1, t0 ≤ t1 ∧ t1 ≤ t0 + D ∧ t1 ≤ ts ∧ L t1 + k ≤ L t0 := by
    by_contra hno
    push Not at hno
    have h1 : ts ≤ (T / D + 1) * D := by
      have h2 := Nat.div_add_mod T D
      have h3 := Nat.mod_lt T (show 0 < D by omega)
      have h4 : (T / D + 1) * D = D * (T / D) + D := by ring
      omega
    have h5 := pigeon (f := fun t => -L t) (W := D) (ts := ts) (q := (k : ℤ) - 1)
      (fun t0 t1 h2 h3 h4 => by have := hno t0 t1 h2 h3 h4; omega) (by omega) _ ts h1 le_rfl
    have h6 := H.L0
    have h7 : (((T / D + 1 : ℕ) : ℤ)) * k ≤ 3 * D := by exact_mod_cast hkD
    have h8 : (1 : ℤ) ≤ ((T / D + 1 : ℕ) : ℤ) := by exact_mod_cast Nat.le_add_left 1 (T / D)
    rw [mul_sub, mul_one] at h5
    omega
  obtain ⟨t0, t1, h1, h2, h3, h4⟩ := this
  have hLm := H.L_anti h3
  have hRm := H.R_mono h3
  obtain ⟨a, p, g, f0, y0, hst⟩ := H.window hh (W := D) (k := k) (by omega) (by omega) (by omega)
    h1 h2 (by omega) (fun z h5 h6 => hbz z (by omega) (by omega)) h4
  obtain ⟨X', y', f, h2'⟩ := hst.exists_P2
  exact h2'.time hs (by omega) (by omega) hk (by omega) (by omega)

/-- Solving does not depend on the direction in which the ring is read. -/
theorem Solv.flip {T : ℕ} (hs : Solv F P T) : Solv F.flip P T := fun b hb X =>
  hs b hb fun t => -(X t) - 1

/-- **The trade-off**: on a ring of `n ≥ 24 D` nodes, a protocol of three agents that solves
within `T` rounds needs `T ≥ (k - 2) D` for every `k` with `(T / D + 1) k ≤ 3 D`. -/
theorem Solv.tradeoff {T : ℕ} (hs : Solv F P T) (hh : F.φ 0 = P.h) {D k : ℕ} (hD : 2 ≤ D)
    (hn : 24 * D ≤ n) (hk : 2 ≤ k) (hkD : (T / D + 1) * k ≤ 3 * D) : (k - 2) * D ≤ T := by
  obtain ⟨m, hm⟩ : ∃ m : ℤ, m = 3 * (D : ℤ) := ⟨_, rfl⟩
  obtain ⟨X, y, L, R, H⟩ := exists_P1 (F := F) (P := P) hh (F.φ (4 * m)) (m := m) (by omega)
  have hL0 := H.L0
  have hR0 := H.R0
  have hz : ∀ t, R t - L t ≤ 4 * m → ∀ x, 4 * m ≤ x → x ≤ 4 * m + 1 → R t - L t < x →
      ∀ z, L t ≤ z → z ≤ R t → F.φ z ≠ F.φ x := by
    intro t h1 x h2 h2' _ z h3 h4 q
    have := H.L_anti (Nat.zero_le t)
    have := H.R_mono (Nat.zero_le t)
    have := F.inj _ _ q (by omega) (by omega)
    omega
  have hz4 : ∀ t, R t - L t ≤ 4 * m → ∀ z, L t ≤ z → z ≤ R t → F.φ z ≠ F.φ (4 * m) := by
    intro t h1 z h3 h4 q
    have := H.L_anti (Nat.zero_le t)
    have := H.R_mono (Nat.zero_le t)
    have := F.inj _ _ q (by omega) (by omega)
    omega
  have hw : 4 * m ≤ R T - L T := by
    by_contra hlt
    have e := H.world_eq (b' := F.φ (4 * m + 1)) T (hz4 T (by omega))
      (hz T (by omega) _ (by omega) le_rfl (by omega))
    refine hs.clash (b := F.φ (4 * m)) (b' := F.φ (4 * m + 1)) ?_ ?_ ?_ X le_rfl
      fun i _ => e ▸ Same.refl' i _
    · rw [← hh]; intro q
      have := F.inj _ _ q (by omega) (by omega)
      omega
    · rw [← hh]; intro q
      have := F.inj _ _ q (by omega) (by omega)
      omega
    · intro q
      have := F.inj _ _ q (by omega) (by omega)
      omega
  obtain ⟨r, -, h1, h2, h3⟩ := cross (f := fun t => R t - L t) (fun t => by
    rcases H.step t with h | h | h <;> omega) (s0 := 0) (v := 4 * m) (by omega) T
    (Nat.zero_le _) hw
  have hb := hz4 (r + 1) (by omega)
  subst hm
  by_cases hside : L (r + 1) ≤ -(2 * (3 * (D : ℤ)))
  · exact H.time_left hh hs hD hn (ts := r + 1) (by omega) hk hkD (by omega) hb hside
  · refine H.flip.time_left (F := F.flip) ?_ hs.flip hD hn (ts := r + 1) (by omega) hk hkD
      (by omega) (fun z h4 h5 => hb (-z) (by omega) (by omega)) (by omega)
    change F.φ (-0) = _
    rw [neg_zero, hh]

/-- **[DiLuna2025DynamicBHS] Theorem 11 (p. 12), for one ring**: three agents that solve within
`T` rounds need `√(n³) ≤ 1000 T`. -/
theorem Solv.bound {T : ℕ} (hs : Solv F P T) (hh : F.φ 0 = P.h) (hn : 240 ≤ n) :
    Nat.sqrt (n ^ 3) ≤ 1000 * T := by
  obtain ⟨D, hD⟩ : ∃ D, D = n / 24 := ⟨_, rfl⟩
  have hD1 : 24 * D ≤ n := by omega
  have hD2 : n ≤ 48 * D := by omega
  obtain ⟨r, hr⟩ : ∃ r, r = Nat.sqrt D := ⟨_, rfl⟩
  have h1 : r * r ≤ D := hr ▸ Nat.sqrt_le D
  have h2 : D < (r + 1) * (r + 1) := hr ▸ Nat.lt_succ_sqrt D
  have h3 : 3 ≤ r := by rw [hr, Nat.le_sqrt]; omega
  have key : r * D ≤ T := by
    by_contra hlt
    have h4 : T / D < r := by rw [Nat.div_lt_iff_lt_mul (by omega)]; omega
    have h5 := hs.tradeoff hh (D := D) (k := r + 2) (by omega) hD1 (by omega) (by
      calc (T / D + 1) * (r + 2) ≤ r * (r + 2) := Nat.mul_le_mul_right _ h4
        _ ≤ 3 * D := by nlinarith)
    simp only [Nat.add_sub_cancel] at h5
    omega
  have h6 : D ≤ 4 * (r * r) := by nlinarith
  have h7 : n ^ 3 ≤ (1000 * T) * (1000 * T) := by
    calc n ^ 3 ≤ (48 * D) ^ 3 := Nat.pow_le_pow_left hD2 3
      _ = 110592 * (D * D) * D := by ring
      _ ≤ 110592 * (D * D) * (4 * (r * r)) := Nat.mul_le_mul_left _ h6
      _ = 442368 * ((r * D) * (r * D)) := by ring
      _ ≤ 1000000 * (T * T) := Nat.mul_le_mul (by norm_num) (Nat.mul_le_mul key key)
      _ = _ := by ring
  calc Nat.sqrt (n ^ 3) ≤ Nat.sqrt ((1000 * T) * (1000 * T)) := Nat.sqrt_le_sqrt h7
    _ = 1000 * T := Nat.sqrt_eq _

/-! ## The oriented ring -/

/-- The oriented ring, unrolled from the node `h`. -/
def ringFr (n : ℕ) (hn : 3 ≤ n) (h : ZMod n) : Fr (oring n hn) n where
  φ x := h + (x : ZMod n)
  pu := 0
  pd := 1
  cut x := ringCut (h + (x : ZMod n))
  ports := by decide
  up x := by
    rw [DynamicRingAgentsLower.oring_nbr, ite_eq_left rfl]; push_cast; ring
  dn x := by
    rw [DynamicRingAgentsLower.oring_nbr, ite_eq_right (by decide)]; push_cast; ring
  inj x y e h1 h2 := by
    have e1 : ((x : ℤ) : ZMod n) = (y : ℤ) := add_left_cancel e
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at e1
    obtain ⟨c, hc⟩ := e1
    have h3 : c < 1 := by by_contra h; nlinarith
    have h4 : -1 < c := by by_contra h; nlinarith
    obtain rfl : c = 0 := by omega
    omega
  per x := by push_cast; simp
  cutU x := by simp [ringCut]
  cutD x := by simp [ringCut, add_assoc]
  adm X := ring_single_admissible n hn (fun t => h + (X t : ZMod n)) 1 le_rfl

/-- **[DiLuna2025DynamicBHS] Theorem 11 (p. 12)**: on the dynamic ring of `n ≥ 240` nodes, if three
co-located agents solve black hole search within `T` rounds, then `√(n³) ≤ 1000 T`, with pebbles
or whiteboards, any budget, seeing the missing edges or not. -/
theorem three_agents_time (n : ℕ) (hn : 240 ≤ n) (h : ZMod n) (mk : Marking) (bud : ℕ)
    (sn : Sensing) (A : DProtocol S 2) (T : ℕ)
    (hT : RoundBound 1 (oring n (by omega)) h mk bud sn A 3 T) :
    Nat.sqrt (n ^ 3) ≤ 1000 * T :=
  Solv.bound (F := ringFr n (by omega) h) (P := ⟨h, mk, bud, sn, A⟩)
    (fun b hb X => hT b hb _ ((ringFr n (by omega) h).adm X)) (by simp [ringFr]) hn

/-! ## The rows -/

open MobilityMatters.Survey.BlackHoleSearch.Models

/-- The bound for an algorithm of three agents, on every ring of at least `240` nodes. -/
theorem time_ge (alg : SizeAlgo) (hk : alg.k = 3) (w : DRingInst) (hn : 240 ≤ w.n)
    (hb : ∃ m, CostBound DynamicRingUpper.ringAxes alg w m) :
    Nat.sqrt (w.n ^ 3) ≤ 1000 * cost DynamicRingUpper.ringAxes alg w := by
  classical
  have ha : Admitted DynamicRingUpper.ringAxes w := ring_footprint_connected w.n w.hn
  have e : cost DynamicRingUpper.ringAxes alg w = Nat.find hb := by
    unfold cost
    rw [dite_eq_left_of_eq_true (eq_true hb)]
    exact ite_eq_left ha
  rw [e]
  have h := Nat.find_spec hb
  obtain ⟨Q, k⟩ := alg
  obtain rfl : k = 3 := hk
  exact three_agents_time w.n hn w.h .tokens 1 .seeing (Q w.n 2) _ h

/-- **The row**: three agents need `Ω(n^1.5)` rounds ([DiLuna2025DynamicBHS] Theorem 11, p. 12). -/
theorem obligation_lb_DiLuna2025DynamicBHS_dynamic_ring_1 :
    Claims.black_hole_search.obligation_lb_DiLuna2025DynamicBHS_dynamic_ring_1_at_model := by
  rintro ⟨alg, hk⟩ -
  refine ⟨1000, by norm_num, fun N => ?_⟩
  let w : DRingInst := ⟨N + 240, by omega, 0⟩
  refine ⟨w, ring_footprint_connected _ _, Nat.le_add_right N 240, ?_⟩
  by_cases hb : ∃ m, CostBound DynamicRingUpper.ringAxes alg w m
  · exact Or.inr ((time_ge alg hk w (Nat.le_add_left 240 N) hb).trans (Nat.le_add_right _ _))
  · exact Or.inl hb

/-- **The row**: the time `Θ(n^1.5)` is optimal for three agents ([DiLuna2025DynamicBHS]
Theorem 18, p. 20): Theorem 17 (hub task 6384) and Theorem 11. -/
theorem obligation_optimal_time_dynamic_ring :
    Claims.black_hole_search.obligation_optimal_time_dynamic_ring_at_model := by
  refine ⟨DynamicRingUpper.obligation_DiLuna2025DynamicBHS_dynamic_ring_0, ?_⟩
  rintro ⟨alg, hk⟩ -
  refine ⟨1000, by norm_num, fun N => ?_⟩
  let w : DRingInst := ⟨N + 240, by omega, 0⟩
  refine ⟨w, ring_footprint_connected _ _, trivial, ?_, ?_⟩
  · change N ≤ Nat.sqrt ((N + 240) ^ 3)
    rw [Nat.le_sqrt]
    calc N * N ≤ (N + 240) * (N + 240) := Nat.mul_le_mul (by omega) (by omega)
      _ ≤ (N + 240) * (N + 240) * (N + 240) := Nat.le_mul_of_pos_right _ (by omega)
      _ = _ := by ring
  by_cases hb : ∃ m, CostBound DynamicRingUpper.ringAxes alg w m
  · exact Or.inr ((time_ge alg hk w (Nat.le_add_left 240 N) hb).trans (Nat.le_add_right _ _))
  · exact Or.inl hb

/-- **The class has a solver**: three agents solve black hole search on every dynamic ring
([DiLuna2025DynamicBHS] Theorem 17, hub task 6384), so the lower bound is not empty. -/
theorem programs_met :
    model_dynamic_ring.ProgramsMet (fun alg => model_dynamic_ring.agents alg = 3) :=
  ⟨DynamicRingUpper.algo, rfl, ⟨(⟨3, le_rfl, 0⟩ : DRingInst), ring_footprint_connected 3 le_rfl⟩,
    fun w _ b hb miss hm =>
      let ⟨T, _, h⟩ := DynamicRingUpper.algo_cost w b hb miss hm
      ⟨T, h⟩⟩

end MobilityMatters.Survey.BlackHoleSearch.Rows.DynamicRingTimeLower

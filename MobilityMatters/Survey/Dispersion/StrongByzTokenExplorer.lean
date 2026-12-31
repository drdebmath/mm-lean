module

public import MobilityMatters.Graphs.AgentsRound
public import MobilityMatters.Survey.Dispersion.Shared.Helpers16
public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Algebra.Order.Star.Int
public import Mathlib.Data.List.GetD

@[expose] public section

/-!
# A token explorer: one agent with one movable token maps an anonymous port graph (subtask of hub task 511)

The abstract half of `StrongByzTokenSolver.sb_rooted_solver` (hub task 511, row
`obligation_Molla2021ByzantineGraphs_strong_byzantine_0`).  The engine program of the compile
half (`StrongByzTokenCompile.lean`) runs a `TokenExplorer` in its explorer group A, with the
token group B as an unforgeable movable token (two agreeing lights, which one strong Byzantine
agent cannot forge).  This file is engine-free: one agent (position `a`) and one token (position
`b`) on a port graph `G : PortGraph (Fin n) D`.

* **One step** (`TokenExplorer.step D s deg arr tok`): from its state `s`, the degree `deg` of
  its node, the reverse ports `arr` of its node (`G.rev a`, the engine view's `arrival`) and
  whether the token is on its node (`tok`), the explorer computes its new state and a command:
  `stay`, or `go p carry` (leave by the port `p`; the token moves with it iff `carry` and the
  token is on its node).  Ports are taken as in the engine: `G.nbr a p`, whatever `p`.
* **Halting** (`TokenExplorer.tour D s = some l`): the explorer has halted with the settling
  tour `l`: a list of entries `some p` (move by the port `p`) and `none` (settle one agent here).
  A halted explorer does not step any more (`TokenExplorer.run`).
* **Correct** (`TokenExplorer.Correct`): on every connected port graph and every root, the
  states are bounded, and within `T` steps the explorer halts with the token on its node and a
  tour `l` with `T + |l| ≤ 256 n³ + 256` whose settling nodes (`tourNodes`) are `n` pairwise
  distinct nodes (hence all nodes).  The explorer reads `n` only through `init n D`.

| source | Lean name | status |
|---|---|---|
| a correct token explorer exists (map construction with one movable token, known `n`; the idea of [Molla2021ByzantineGraphs] §4, O(n³) moves) | `exists_correct` | PROVED |

**The explorer `theX`** (abstract state `TState`, encoded into `ℕ` by `Encodable`).  It keeps a
closed walk `W` from the root that visits every discovered node (`|W| = 2(m - 1)` for `m`
discovered nodes) and, per discovered node, a position in `W` that reaches it.  A test cycle of
the pair (node `v`, port `p`): carry the token from the root to `v`, through `p` to `u`, leave
it there, go back by the reverse port `q = G.rev v p` (read before moving), back to the root
along `W`, walk `W` looking for the token; if it is found, fetch it; otherwise `u` is new: insert
the detour `p, q` into `W` at `v`'s position and bring the token back by `p, q`.  Invalid ports
move the pointer to the next node.  It halts at the root, with the token, once `n` nodes are
discovered (`n` read from `init`); the tour walks to every discovered node along `W` and back.
Bound: at most `n (n + 1)` cycles (`pot`) of at most `6 n + 8` steps each, plus one halting
step, and a tour of length `n (2 n - 1)`: `T + |l| ≤ 6 n³ + 16 n² + 8 n + 1 ≤ 256 n³ + 256`.
The invariant `InvA` (closed walk, injective discovered nodes, tested pairs map into the
discovered nodes); `closure` uses connectivity to show that all pairs tested means `m = n`.
-/

namespace MobilityMatters.Survey.Dispersion.StrongByzTokenExplorer

open MobilityMatters.Graphs.AgentsRound

/-- A command of the explorer: stay, or leave by a port, carrying the token or not. -/
inductive TCmd (D : ℕ) where
  | stay
  | go (p : Fin D) (carry : Bool)

/-- **A token explorer**: an initial state from `n` and `D`, a step, and the halting test with
its settling tour. -/
structure TokenExplorer where
  /-- the initial state, from the number of nodes `n` and the port bound `D` -/
  init : ℕ → ℕ → ℕ
  /-- one step: port bound, state, degree, reverse ports, token here -/
  step : (D : ℕ) → ℕ → ℕ → (Fin D → Fin D) → Bool → ℕ × TCmd D
  /-- `some l` once the explorer has halted, `l` its settling tour -/
  tour : (D : ℕ) → ℕ → Option (List (Option (Fin D)))

/-- Two nodes joined by a valid port of the first. -/
def TAdj {n D : ℕ} (G : PortGraph (Fin n) D) (a b : Fin n) : Prop :=
  ∃ q : Fin D, q.val < G.degree a ∧ G.nbr a q = b

/-- One step of the abstract run: state, explorer position, token position. -/
def TokenExplorer.next (X : TokenExplorer) {n D : ℕ} (G : PortGraph (Fin n) D)
    (c : ℕ × Fin n × Fin n) : ℕ × Fin n × Fin n :=
  match X.tour D c.1 with
  | some _ => c
  | none =>
    match X.step D c.1 (G.degree c.2.1) (G.rev c.2.1) (decide (c.2.1 = c.2.2)) with
    | (s, .stay) => (s, c.2.1, c.2.2)
    | (s, .go p carry) =>
      (s, G.nbr c.2.1 p, if carry = true ∧ c.2.1 = c.2.2 then G.nbr c.2.1 p else c.2.2)

/-- **The abstract run** from the root, with the token on the root: `(state, explorer, token)`
after `t` steps. -/
def TokenExplorer.run (X : TokenExplorer) {n D : ℕ} (G : PortGraph (Fin n) D) (root : Fin n) :
    ℕ → ℕ × Fin n × Fin n
  | 0 => (X.init n D, root, root)
  | t + 1 => X.next G (X.run G root t)

/-- The nodes where a tour settles an agent, walking it from `v`. -/
def tourNodes {n D : ℕ} (G : PortGraph (Fin n) D) : Fin n → List (Option (Fin D)) → List (Fin n)
  | _, [] => []
  | v, none :: l => v :: tourNodes G v l
  | v, some p :: l => tourNodes G (G.nbr v p) l

/-- **A correct token explorer**: on every connected port graph with every root, its states are
bounded, and it halts within `T` steps, with the token on its node, and a tour `l` with
`T + |l| ≤ 256 n³ + 256` that settles at `n` pairwise distinct nodes. -/
def TokenExplorer.Correct (X : TokenExplorer) : Prop :=
  ∀ (n D : ℕ) (G : PortGraph (Fin n) D) (root : Fin n),
    (∀ u v, Relation.ReflTransGen (TAdj G) u v) →
      (∃ B, ∀ t, (X.run G root t).1 ≤ B) ∧
      ∃ T l, T + l.length ≤ 256 * n ^ 3 + 256 ∧
        X.tour D (X.run G root T).1 = some l ∧
        (X.run G root T).2.1 = (X.run G root T).2.2 ∧
        (tourNodes G (X.run G root T).2.1 l).Nodup ∧
        (tourNodes G (X.run G root T).2.1 l).length = n

/-! ## The explorer: a map construction with one movable token

The abstract state `TState D` (encoded into `ℕ` through `Encodable`): the known `n`, a phase,
a closed walk `W` from the root that visits every discovered node, the positions `ks` in `W`
of the discovered nodes, the pointer `(i, p)` to the next (node, port) pair to test, the tested
port and its reverse port, the result of the token search, and a list of pending moves. -/

/-- The abstract state of the explorer. -/
structure TState (D : ℕ) where
  nn : ℕ
  ph : ℕ
  W : List (Fin D)
  ks : List ℕ
  i : ℕ
  p : ℕ
  pq : Option (Fin D × Fin D)
  fnd : Option ℕ
  pend : List (Fin D × Bool × Option ℕ)

/-- The tuple type that carries the `Encodable` instance of `TState`. -/
abbrev TTup (D : ℕ) : Type :=
  ℕ × ℕ × List (Fin D) × List ℕ × ℕ × ℕ × Option (Fin D × Fin D) × Option ℕ ×
    List (Fin D × Bool × Option ℕ)

/-- From a state to its tuple. -/
def TState.toT {D : ℕ} (s : TState D) : TTup D :=
  (s.nn, s.ph, s.W, s.ks, s.i, s.p, s.pq, s.fnd, s.pend)

/-- From a tuple to a state. -/
def TState.ofT {D : ℕ} (t : TTup D) : TState D :=
  ⟨t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.1, t.2.2.2.2.2.2.1,
    t.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2⟩

theorem TState.ofT_toT {D : ℕ} (s : TState D) : TState.ofT s.toT = s := by
  cases s; rfl

/-- The code of a state. -/
def encS {D : ℕ} (s : TState D) : ℕ := Encodable.encode s.toT

/-- Decoding a state. -/
def decS (D : ℕ) (m : ℕ) : Option (TState D) :=
  (Encodable.decode (α := TTup D) m).map TState.ofT

theorem decS_encS {D : ℕ} (s : TState D) : decS D (encS s) = some s := by
  simp [decS, encS, Encodable.encodek, TState.ofT_toT]

/-- Pending moves through the ports `ps`, carrying the token or not. -/
def mvs {D : ℕ} (c : Bool) (ps : List (Fin D)) : List (Fin D × Bool × Option ℕ) :=
  ps.map (fun x => (x, c, none))

/-- Pending moves through the ports `ps` that look for the token before each move, numbering
the positions from `j`. -/
def looks {D : ℕ} : ℕ → List (Fin D) → List (Fin D × Bool × Option ℕ)
  | _, [] => []
  | j, x :: xs => (x, false, some j) :: looks (j + 1) xs

/-- The settling tour of a map: for each discovered node, walk to it along `W`, settle, and walk
back along the rest of `W`. -/
def tourOf {D : ℕ} (W : List (Fin D)) : List ℕ → List (Option (Fin D))
  | [] => []
  | k :: ks => (W.take k).map some ++ (none :: ((W.drop k).map some ++ tourOf W ks))

/-- The plan of phase C (back at the root after the search, token at the tested neighbour):
`fv` is the search result. -/
def planC {D : ℕ} (σ : TState D) (fv : Option ℕ) : TState D :=
  match fv with
  | some j =>
    { σ with
        ph := 0, p := σ.p + 1,
        pend := mvs false (σ.W.take j) ++ mvs true (σ.W.drop j) }
  | none =>
    match σ.pq with
    | some (pp, qq) =>
      { σ with
          ph := 0, p := σ.p + 1,
          W := σ.W.take (σ.ks.getD σ.i 0) ++ pp :: qq :: σ.W.drop (σ.ks.getD σ.i 0),
          ks := σ.ks.map (fun x => if σ.ks.getD σ.i 0 < x then x + 2 else x) ++
            [σ.ks.getD σ.i 0 + 1],
          pend := mvs false (σ.W.take (σ.ks.getD σ.i 0)) ++ mvs false [pp] ++ mvs true [qq] ++
            mvs true (σ.W.drop (σ.ks.getD σ.i 0)) }
    | none => σ

/-- A plan step (no pending move): phase 0 (A) at the root with the token, phase 1 (B) at the
tested node with the token, phase 2 (C) at the root after the search. -/
def plan {D : ℕ} (σ : TState D) (deg : ℕ) (arr : Fin D → Fin D) (tok : Bool) : TState D :=
  if σ.ph = 0 then
    if σ.ks.length = σ.nn then { σ with ph := 3 }
    else { σ with ph := 1, pend := mvs true (σ.W.take (σ.ks.getD σ.i 0)) }
  else if σ.ph = 1 then
    if h : σ.p < deg ∧ σ.p < D then
      { σ with
          ph := 2, pq := some (⟨σ.p, h.2⟩, arr ⟨σ.p, h.2⟩), fnd := none,
          pend := mvs true [⟨σ.p, h.2⟩] ++ mvs false [arr ⟨σ.p, h.2⟩] ++
            mvs false (σ.W.drop (σ.ks.getD σ.i 0)) ++ looks 0 σ.W }
    else
      { σ with
          ph := 0, i := σ.i + 1, p := 0,
          pend := mvs true (σ.W.drop (σ.ks.getD σ.i 0)) }
  else if σ.ph = 2 then planC σ (if tok then some σ.W.length else σ.fnd)
  else σ

/-- The update of the search result by a pending move that looks (`lk = some j`). -/
def updF (lk : Option ℕ) (hit : Bool) (f : Option ℕ) : Option ℕ :=
  match lk with
  | some j => if hit then some j else f
  | none => f

/-- One abstract step: execute the next pending move, or plan. -/
def absStep {D : ℕ} (σ : TState D) (deg : ℕ) (arr : Fin D → Fin D) (tok : Bool) :
    TState D × TCmd D :=
  match σ.pend with
  | (x, c, lk) :: rest =>
    ({ σ with
        pend := rest,
        fnd := updF lk tok σ.fnd }, .go x c)
  | [] => (plan σ deg arr tok, .stay)

/-- The halting test: phase 3, with the settling tour of the map. -/
def absTour {D : ℕ} (σ : TState D) : Option (List (Option (Fin D))) :=
  if σ.ph = 3 then some (tourOf σ.W σ.ks) else none

/-- The initial state. -/
def initS (n D : ℕ) : TState D :=
  ⟨n, 0, [], [0], 0, 0, none, none, []⟩

/-- **The explorer.** -/
def theX : TokenExplorer where
  init n D := encS (initS n D)
  step D s deg arr tok :=
    match decS D s with
    | some σ => ((encS (absStep σ deg arr tok).1), (absStep σ deg arr tok).2)
    | none => (s, .stay)
  tour D s :=
    match decS D s with
    | some σ => absTour σ
    | none => none

/-- The abstract run step on `(state, explorer, token)`. -/
def anext {n D : ℕ} (G : PortGraph (Fin n) D) (c : TState D × Fin n × Fin n) :
    TState D × Fin n × Fin n :=
  match absTour c.1 with
  | some _ => c
  | none =>
    match absStep c.1 (G.degree c.2.1) (G.rev c.2.1) (decide (c.2.1 = c.2.2)) with
    | (s, .stay) => (s, c.2.1, c.2.2)
    | (s, .go p carry) =>
      (s, G.nbr c.2.1 p, if carry = true ∧ c.2.1 = c.2.2 then G.nbr c.2.1 p else c.2.2)

theorem next_enc {n D : ℕ} (G : PortGraph (Fin n) D) (c : TState D × Fin n × Fin n) :
    theX.next G (encS c.1, c.2.1, c.2.2) =
      (encS (anext G c).1, (anext G c).2.1, (anext G c).2.2) := by
  obtain ⟨σ, a, b⟩ := c
  simp only [TokenExplorer.next, theX, decS_encS, anext]
  cases absTour σ with
  | some l => rfl
  | none =>
    simp only
    obtain ⟨s, cmd⟩ := absStep σ (G.degree a) (G.rev a) (decide (a = b))
    cases cmd <;> rfl

theorem run_enc {n D : ℕ} (G : PortGraph (Fin n) D) (root : Fin n) (t : ℕ) :
    theX.run G root t =
      (encS ((anext G)^[t] (initS n D, root, root)).1,
        ((anext G)^[t] (initS n D, root, root)).2.1,
        ((anext G)^[t] (initS n D, root, root)).2.2) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [TokenExplorer.run, ih, next_enc, Function.iterate_succ_apply']

theorem tour_enc {D : ℕ} (σ : TState D) : theX.tour D (encS σ) = absTour σ := by
  simp [theX, decS_encS]

/-! ## Walks -/

/-- The node reached from `v` along the ports `ps`. -/
def walk {n D : ℕ} (G : PortGraph (Fin n) D) (v : Fin n) (ps : List (Fin D)) : Fin n :=
  ps.foldl G.nbr v

theorem walk_nil {n D : ℕ} (G : PortGraph (Fin n) D) (v : Fin n) : walk G v [] = v := rfl

theorem walk_cons {n D : ℕ} (G : PortGraph (Fin n) D) (v : Fin n) (x : Fin D) (ps) :
    walk G v (x :: ps) = walk G (G.nbr v x) ps := rfl

theorem walk_append {n D : ℕ} (G : PortGraph (Fin n) D) (v : Fin n) (l₁ l₂ : List (Fin D)) :
    walk G v (l₁ ++ l₂) = walk G (walk G v l₁) l₂ := by
  simp [walk, List.foldl_append]

theorem walk_drop {n D : ℕ} (G : PortGraph (Fin n) D) (v : Fin n) (W : List (Fin D)) (k : ℕ) :
    walk G (walk G v (W.take k)) (W.drop k) = walk G v W := by
  rw [← walk_append, List.take_append_drop]

/-! ## Executing pending moves -/

/-- The effect of a list of pending moves on `(search result, explorer, token)`. -/
def eff {n D : ℕ} (G : PortGraph (Fin n) D) :
    List (Fin D × Bool × Option ℕ) → Option ℕ × Fin n × Fin n → Option ℕ × Fin n × Fin n
  | [], s => s
  | (x, c, lk) :: is, (f, a, b) =>
    eff G is (updF lk (decide (a = b)) f, G.nbr a x, if c = true ∧ a = b then G.nbr a x else b)

theorem eff_append {n D : ℕ} (G : PortGraph (Fin n) D) (is js) (s : Option ℕ × Fin n × Fin n) :
    eff G (is ++ js) s = eff G js (eff G is s) := by
  induction is generalizing s with
  | nil => rfl
  | cons x is ih =>
    obtain ⟨x, c, lk⟩ := x
    obtain ⟨f, a, b⟩ := s
    simp only [List.cons_append, eff, ih]

theorem eff_false {n D : ℕ} (G : PortGraph (Fin n) D) (ps : List (Fin D)) (f a b) :
    eff G (mvs false ps) (f, a, b) = (f, walk G a ps, b) := by
  induction ps generalizing a with
  | nil => rfl
  | cons x ps ih => simp [mvs, eff, walk_cons] at ih ⊢; exact ih _

theorem eff_true {n D : ℕ} (G : PortGraph (Fin n) D) (ps : List (Fin D)) (f a) :
    eff G (mvs true ps) (f, a, a) = (f, walk G a ps, walk G a ps) := by
  induction ps generalizing a with
  | nil => rfl
  | cons x ps ih => simp [mvs, eff, walk_cons] at ih ⊢; exact ih _

theorem eff_looks {n D : ℕ} (G : PortGraph (Fin n) D) (ps : List (Fin D)) (j : ℕ) (f a b) :
    (eff G (looks j ps) (f, a, b)).2 = (walk G a ps, b) ∧
    (((eff G (looks j ps) (f, a, b)).1 = f ∧ ∀ t < ps.length, walk G a (ps.take t) ≠ b) ∨
      ∃ t < ps.length, (eff G (looks j ps) (f, a, b)).1 = some (j + t) ∧
        walk G a (ps.take t) = b) := by
  induction ps generalizing j f a with
  | nil => simp [looks, eff, walk_nil]
  | cons x ps ih =>
    simp only [looks, eff, updF, Bool.false_eq_true, false_and, ite_false, decide_eq_true_eq]
    obtain ⟨h1, h2⟩ := ih (j + 1) (if a = b then some j else f) (G.nbr a x)
    refine ⟨by simpa [walk_cons] using h1, ?_⟩
    rcases h2 with ⟨hf, hne⟩ | ⟨t, ht, hs, hw⟩
    · by_cases hab : a = b
      · right
        refine ⟨0, by simp, ?_, by simpa [walk_nil] using hab⟩
        rw [hf]; simp [hab]
      · left
        refine ⟨by rw [hf]; simp [hab], ?_⟩
        intro t ht
        cases t with
        | zero => simpa [walk_nil] using hab
        | succ t =>
          simp only [List.take_succ_cons, walk_cons]
          exact hne t (by simpa using ht)
    · right
      refine ⟨t + 1, by simpa using ht, by rw [hs]; congr 1; omega, ?_⟩
      simpa [walk_cons] using hw

theorem len_looks {D : ℕ} (ps : List (Fin D)) (j : ℕ) : (looks j ps).length = ps.length := by
  induction ps generalizing j with
  | nil => rfl
  | cons x ps ih => simp [looks, ih]

theorem len_mvs {D : ℕ} (c : Bool) (ps : List (Fin D)) : (mvs c ps).length = ps.length := by
  simp [mvs]

theorem exec {n D : ℕ} (G : PortGraph (Fin n) D) (is rest : List (Fin D × Bool × Option ℕ)) :
    ∀ (σ : TState D) (a b : Fin n), σ.ph ≠ 3 → σ.pend = is ++ rest →
      (anext G)^[is.length] (σ, a, b) =
        ({ σ with pend := rest, fnd := (eff G is (σ.fnd, a, b)).1 },
          (eff G is (σ.fnd, a, b)).2.1, (eff G is (σ.fnd, a, b)).2.2) := by
  induction is with
  | nil =>
    intro σ a b _ hp
    cases σ; simp_all [eff]
  | cons x is ih =>
    intro σ a b h3 hp
    obtain ⟨x, c, lk⟩ := x
    rw [List.length_cons, Function.iterate_succ_apply]
    have hstep : anext G (σ, a, b) =
        ({ σ with
            pend := is ++ rest,
            fnd := updF lk (decide (a = b)) σ.fnd },
          G.nbr a x, if c = true ∧ a = b then G.nbr a x else b) := by
      simp [anext, absTour, h3, absStep, hp]
    rw [hstep, ih _ _ _ (by simpa using h3) rfl]
    simp [eff]

theorem plan_step {n D : ℕ} (G : PortGraph (Fin n) D) (σ : TState D) (a b : Fin n)
    (h3 : σ.ph ≠ 3) (hp : σ.pend = []) :
    anext G (σ, a, b) = (plan σ (G.degree a) (G.rev a) (decide (a = b)), a, b) := by
  simp [anext, absTour, h3, absStep, hp]

theorem frozen {n D : ℕ} (G : PortGraph (Fin n) D) (c : TState D × Fin n × Fin n)
    (h3 : c.1.ph = 3) (t : ℕ) : (anext G)^[t] c = c := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply', ih]
    simp [anext, absTour, h3]

theorem iter_trans {α : Type*} (f : α → α) {x y z : α} {m k : ℕ} (h1 : f^[m] x = y)
    (h2 : f^[k] y = z) : f^[k + m] x = z := by
  rw [Function.iterate_add_apply, h1, h2]

/-! ## The invariant at the start of a test cycle -/

/-- The discovered nodes: the nodes reached along the prefixes `W.take k`, `k ∈ ks`. -/
def nodes {n D : ℕ} (G : PortGraph (Fin n) D) (root : Fin n) (σ : TState D) : List (Fin n) :=
  σ.ks.map (fun k => walk G root (σ.W.take k))

/-- The invariant at the start of a cycle (phase A, explorer and token on the root). -/
structure InvA {n D : ℕ} (G : PortGraph (Fin n) D) (root : Fin n) (σ : TState D) : Prop where
  nn : σ.nn = n
  ph : σ.ph = 0
  pend : σ.pend = []
  closed : walk G root σ.W = root
  kle : ∀ k ∈ σ.ks, k ≤ σ.W.length
  zero : 0 ∈ σ.ks
  len : σ.W.length + 2 = 2 * σ.ks.length
  pos : ∀ j ≤ σ.W.length, walk G root (σ.W.take j) ∈ nodes G root σ
  nodup : (nodes G root σ).Nodup
  ile : σ.i ≤ σ.ks.length
  ple : σ.p ≤ n
  tested : ∀ i' < σ.ks.length, ∀ q : Fin D, (i' < σ.i ∨ (i' = σ.i ∧ q.val < σ.p)) →
    q.val < G.degree (walk G root (σ.W.take (σ.ks.getD i' 0))) →
    G.nbr (walk G root (σ.W.take (σ.ks.getD i' 0))) q ∈ nodes G root σ

theorem ks_le {n D : ℕ} {G : PortGraph (Fin n) D} {root : Fin n} {σ : TState D}
    (h : InvA G root σ) : σ.ks.length ≤ n := by
  have := h.nodup.length_le_card
  simpa [nodes] using this

theorem mem_nodes {n D : ℕ} {G : PortGraph (Fin n) D} {root : Fin n} {σ : TState D} {y : Fin n}
    (hy : y ∈ nodes G root σ) :
    ∃ i' < σ.ks.length, y = walk G root (σ.W.take (σ.ks.getD i' 0)) := by
  simp only [nodes, List.mem_map] at hy
  obtain ⟨k, hk, rfl⟩ := hy
  obtain ⟨i', hi', rfl⟩ := List.mem_iff_getElem.mp hk
  exact ⟨i', hi', by rw [List.getD_eq_getElem _ _ hi']⟩

theorem closure {n D : ℕ} {G : PortGraph (Fin n) D} {root : Fin n} {σ : TState D}
    (h : InvA G root σ) (hconn : ∀ u v, Relation.ReflTransGen (TAdj G) u v)
    (hi : σ.i = σ.ks.length) : σ.ks.length = n := by
  have hall : ∀ x, x ∈ nodes G root σ := by
    intro x
    induction hconn root x with
    | refl =>
      have : walk G root (σ.W.take 0) ∈ nodes G root σ := h.pos 0 (Nat.zero_le _)
      simpa [walk_nil] using this
    | tail _ hyz ih =>
      obtain ⟨q, hq, rfl⟩ := hyz
      obtain ⟨i', hi', rfl⟩ := mem_nodes ih
      exact h.tested i' hi' q (Or.inl (by omega)) hq
  have h1 := h.nodup.length_le_card
  have h2 : (nodes G root σ).toFinset = Finset.univ := by
    ext x; simp [hall x]
  have h3 := List.toFinset_card_of_nodup h.nodup
  rw [h2, Finset.card_univ] at h3
  simp only [Fintype.card_fin, nodes, List.length_map] at h3 h1
  omega

/-- Inserting the detour `a, b` at position `k` of `W`: prefixes up to `k`. -/
theorem ins_take_le {α : Type*} (W : List α) (k x : ℕ) (a b : α) (hx : x ≤ k)
    (hk : k ≤ W.length) : (W.take k ++ a :: b :: W.drop k).take x = W.take x := by
  rw [List.take_append_of_le_length (by simp; omega), List.take_take, Nat.min_eq_left hx]

theorem ins_take_succ {α : Type*} (W : List α) (k : ℕ) (a b : α) (hk : k ≤ W.length) :
    (W.take k ++ a :: b :: W.drop k).take (k + 1) = W.take k ++ [a] := by
  rw [List.take_append, List.take_of_length_le (by simp)]
  have : k + 1 - (W.take k).length = 1 := by simp; omega
  rw [this]; simp

theorem ins_take_ge {α : Type*} (W : List α) (k x : ℕ) (a b : α) (hx : k ≤ x)
    (hk : k ≤ W.length) :
    (W.take k ++ a :: b :: W.drop k).take (x + 2) =
      W.take k ++ a :: b :: (W.drop k).take (x - k) := by
  rw [List.take_append, List.take_of_length_le (by simp; omega)]
  have : x + 2 - (W.take k).length = (x - k) + 1 + 1 := by simp; omega
  rw [this]; simp

theorem walk_ins_ge {n D : ℕ} (G : PortGraph (Fin n) D) (root : Fin n) (W : List (Fin D))
    (k x : ℕ) (a b : Fin D) (hx : k ≤ x) (hk : k ≤ W.length)
    (hv : G.nbr (G.nbr (walk G root (W.take k)) a) b = walk G root (W.take k)) :
    walk G root ((W.take k ++ a :: b :: W.drop k).take (x + 2)) = walk G root (W.take x) := by
  rw [ins_take_ge W k x a b hx hk, walk_append, walk_cons, walk_cons, hv, ← walk_append,
    ← List.take_add, Nat.add_sub_cancel' hx]

theorem walk_ins_g {n D : ℕ} (G : PortGraph (Fin n) D) (root : Fin n) (W : List (Fin D))
    (k x : ℕ) (a b : Fin D) (hk : k ≤ W.length)
    (hv : G.nbr (G.nbr (walk G root (W.take k)) a) b = walk G root (W.take k)) :
    walk G root ((W.take k ++ a :: b :: W.drop k).take (if k < x then x + 2 else x)) =
      walk G root (W.take x) := by
  split_ifs with h
  · exact walk_ins_ge G root W k x a b h.le hk hv
  · rw [ins_take_le W k x a b (by omega) hk]

theorem init_inv {n D : ℕ} (G : PortGraph (Fin n) D) (root : Fin n) :
    InvA G root (initS n D) where
  nn := rfl
  ph := rfl
  pend := rfl
  closed := rfl
  kle := by simp [initS]
  zero := by simp [initS]
  len := by simp [initS]
  pos := by intro j _; simp [initS, nodes]
  nodup := by simp [initS, nodes]
  ile := by simp [initS]
  ple := by simp [initS]
  tested := by intro i' _ q h; simp [initS] at h

/-- The potential of a cycle start. -/
def pot {D : ℕ} (n : ℕ) (σ : TState D) : ℕ := σ.i * (n + 1) + σ.p

theorem halt_step {n D : ℕ} (G : PortGraph (Fin n) D) (root : Fin n) (σ : TState D)
    (h : InvA G root σ) (hn : σ.ks.length = n) :
    anext G (σ, root, root) = ({ σ with ph := 3 }, root, root) := by
  rw [plan_step G σ root root (by rw [h.ph]; decide) h.pend]
  simp [plan, h.ph, h.nn, hn]

theorem inv_skip {n D : ℕ} {G : PortGraph (Fin n) D} {root : Fin n} {W : List (Fin D)}
    {ks : List ℕ} {i p : ℕ} {pq : Option (Fin D × Fin D)} {fnd : Option ℕ}
    (h : InvA G root ⟨n, 0, W, ks, i, p, pq, fnd, []⟩) (hi : i < ks.length)
    (hpd : ¬ p < G.degree (walk G root (W.take (ks.getD i 0))))
    (pq' : Option (Fin D × Fin D)) (fnd' : Option ℕ) :
    InvA G root ⟨n, 0, W, ks, i + 1, 0, pq', fnd', []⟩ := by
  obtain ⟨_, _, _, hcl, hkl, hz, hlen, hpos, hnd, hile, hple, htest⟩ := h
  refine ⟨rfl, rfl, rfl, hcl, hkl, hz, hlen, hpos, hnd, by simp only; omega, Nat.zero_le _, ?_⟩
  intro i' hi' q hq hdeg
  dsimp only at hq hdeg hi' ⊢
  apply htest i' hi' q _ hdeg
  dsimp only
  rcases hq with hq | ⟨_, hq⟩
  · rcases Nat.lt_succ_iff_lt_or_eq.mp hq with hq | rfl
    · exact Or.inl hq
    · exact Or.inr ⟨rfl, by omega⟩
  · omega

theorem inv_found {n D : ℕ} {G : PortGraph (Fin n) D} {root : Fin n} {W : List (Fin D)}
    {ks : List ℕ} {i p : ℕ} {pq : Option (Fin D × Fin D)} {fnd : Option ℕ}
    (h : InvA G root ⟨n, 0, W, ks, i, p, pq, fnd, []⟩)
    (hpd : p < G.degree (walk G root (W.take (ks.getD i 0))))
    (pp : Fin D) (hpp : pp.val = p) (j : ℕ) (hj : j ≤ W.length)
    (hw : walk G root (W.take j) = G.nbr (walk G root (W.take (ks.getD i 0))) pp)
    (pq' : Option (Fin D × Fin D)) (fnd' : Option ℕ) :
    InvA G root ⟨n, 0, W, ks, i, p + 1, pq', fnd', []⟩ := by
  obtain ⟨_, _, _, hcl, hkl, hz, hlen, hpos, hnd, hile, hple, htest⟩ := h
  have hdn := Shared.portGraph_degree_le_n G (walk G root (W.take (ks.getD i 0)))
  refine ⟨rfl, rfl, rfl, hcl, hkl, hz, hlen, hpos, hnd, hile, by simp only; omega, ?_⟩
  intro i' hi' q hq hdeg
  dsimp only at hq hdeg ⊢
  by_cases hc : i' = i ∧ q.val = p
  · obtain ⟨rfl, hqp⟩ := hc
    have : q = pp := Fin.ext (by omega)
    subst this
    rw [← hw]
    exact hpos j hj
  · apply htest i' hi' q _ hdeg
    dsimp only
    rcases hq with hq | ⟨rfl, hq⟩
    · exact Or.inl hq
    · exact Or.inr ⟨rfl, by omega⟩

theorem getD_ins (ks : List ℕ) (g : ℕ → ℕ) (c i' : ℕ) (hi' : i' < ks.length) :
    (ks.map g ++ [c]).getD i' 0 = g (ks.getD i' 0) := by
  rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ hi',
    List.getElem_append_left (by simpa using hi'), List.getElem_map]

theorem inv_new {n D : ℕ} {G : PortGraph (Fin n) D} {root : Fin n} {W : List (Fin D)}
    {ks : List ℕ} {i p : ℕ} {pq : Option (Fin D × Fin D)} {fnd : Option ℕ}
    (h : InvA G root ⟨n, 0, W, ks, i, p, pq, fnd, []⟩) (hi : i < ks.length)
    (hpd : p < G.degree (walk G root (W.take (ks.getD i 0))))
    (pp qq : Fin D) (hpp : pp.val = p)
    (hret : G.nbr (G.nbr (walk G root (W.take (ks.getD i 0))) pp) qq =
      walk G root (W.take (ks.getD i 0)))
    (hnot : ∀ t ≤ W.length,
      walk G root (W.take t) ≠ G.nbr (walk G root (W.take (ks.getD i 0))) pp)
    (pq' : Option (Fin D × Fin D)) (fnd' : Option ℕ) :
    InvA G root ⟨n, 0, W.take (ks.getD i 0) ++ pp :: qq :: W.drop (ks.getD i 0),
      ks.map (fun x => if ks.getD i 0 < x then x + 2 else x) ++ [ks.getD i 0 + 1],
      i, p + 1, pq', fnd', []⟩ := by
  obtain ⟨_, _, _, hcl, hkl, hz, hlen, hpos, hnd, hile, hple, htest⟩ := h
  dsimp only at hcl hkl hz hlen hpos hnd hile hple htest
  set k := ks.getD i 0 with hk
  set v := walk G root (W.take k) with hv
  set u := G.nbr v pp with hu
  have hkle : k ≤ W.length :=
    hkl _ (by rw [hk, List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi)
  have hdn := Shared.portGraph_degree_le_n G v
  have hnodes : nodes G root ⟨n, 0, W.take k ++ pp :: qq :: W.drop k,
      ks.map (fun x => if k < x then x + 2 else x) ++ [k + 1], i, p + 1, pq', fnd', []⟩ =
      nodes G root ⟨n, 0, W, ks, i, p, pq, fnd, []⟩ ++ [u] := by
    simp only [nodes, List.map_append, List.map_map, List.map_cons, List.map_nil]
    congr 1
    · apply List.map_congr_left
      intro x _
      exact walk_ins_g G root W k x pp qq hkle hret
    · rw [ins_take_succ W k pp qq hkle, walk_append, walk_cons, walk_nil]
  have hunot : u ∉ nodes G root ⟨n, 0, W, ks, i, p, pq, fnd, []⟩ := by
    intro hm
    simp only [nodes, List.mem_map] at hm
    obtain ⟨k', hk', hw⟩ := hm
    exact hnot k' (hkl k' hk') hw
  refine ⟨rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only
    rw [walk_append, walk_cons, walk_cons, hret, walk_drop, hcl]
  · dsimp only
    intro x hx
    simp only [List.mem_append, List.mem_map, List.mem_singleton] at hx
    simp only [List.length_append, List.length_take, List.length_cons, List.length_drop]
    rcases hx with ⟨y, hy, rfl⟩ | rfl
    · have := hkl y hy
      split_ifs <;> omega
    · omega
  · dsimp only
    exact List.mem_append_left _ (List.mem_map.mpr ⟨0, hz, by simp⟩)
  · dsimp only
    simp only [List.length_append, List.length_take, List.length_cons, List.length_drop,
      List.length_map, List.length_nil]
    omega
  · rw [hnodes]
    dsimp only
    intro j hj
    simp only [List.length_append, List.length_take, List.length_cons,
      List.length_drop] at hj
    by_cases hjk : j ≤ k
    · rw [ins_take_le W k j pp qq hjk hkle]
      exact List.mem_append_left _ (hpos j (by omega))
    · by_cases hjk1 : j = k + 1
      · subst hjk1
        rw [ins_take_succ W k pp qq hkle, walk_append, walk_cons, walk_nil]
        exact List.mem_append_right _ (List.mem_singleton_self _)
      · obtain ⟨x, rfl⟩ : ∃ x, j = x + 2 := ⟨j - 2, by omega⟩
        rw [walk_ins_ge G root W k x pp qq (by omega) hkle hret]
        exact List.mem_append_left _ (hpos x (by omega))
  · rw [hnodes, List.nodup_append]
    refine ⟨hnd, List.nodup_singleton _, ?_⟩
    intro a ha b hb
    rw [List.mem_singleton] at hb
    subst hb
    intro hab; subst hab; exact hunot ha
  · dsimp only
    simp only [List.length_append, List.length_map, List.length_singleton]
    omega
  · dsimp only; omega
  · rw [hnodes]
    dsimp only
    intro i' hi' q hq hdeg
    have hi'' : i' < ks.length := by omega
    rw [getD_ins ks _ _ i' hi'', walk_ins_g G root W k _ pp qq hkle hret] at hdeg ⊢
    by_cases hc : i' = i ∧ q.val = p
    · obtain ⟨rfl, hqp⟩ := hc
      have : q = pp := Fin.ext (by omega)
      subst this
      exact List.mem_append_right _ (List.mem_singleton_self _)
    · apply List.mem_append_left
      apply htest i' hi'' q _ hdeg
      rcases hq with hq | ⟨rfl, hq⟩
      · exact Or.inl hq
      · exact Or.inr ⟨rfl, by omega⟩

theorem pot_lt {n D : ℕ} {G : PortGraph (Fin n) D} {root : Fin n} {σ : TState D}
    (h : InvA G root σ) (hi : σ.i < σ.ks.length) : pot n σ < n * (n + 1) := by
  have hks := ks_le h
  have hp := h.ple
  have h1 : (σ.i + 1) * (n + 1) ≤ n * (n + 1) := Nat.mul_le_mul_right _ (by omega)
  rw [Nat.succ_mul] at h1
  unfold pot
  omega

theorem iter_one {α : Type*} (f : α → α) {x y : α} (h : f x = y) : f^[1] x = y := by
  rw [Function.iterate_one]; exact h

/-- **One test cycle**: from a cycle start that has not discovered `n` nodes, the explorer
reaches the next cycle start within `6 n + 8` steps, with a larger potential. -/
theorem cycle {n D : ℕ} (G : PortGraph (Fin n) D) (root : Fin n) (σ : TState D)
    (h : InvA G root σ) (hconn : ∀ u v, Relation.ReflTransGen (TAdj G) u v)
    (hn : σ.ks.length ≠ n) :
    ∃ s σ', s ≤ 6 * n + 8 ∧ (anext G)^[s] (σ, root, root) = (σ', root, root) ∧
      InvA G root σ' ∧ pot n σ < pot n σ' := by
  obtain ⟨nn, ph, W, ks, i, p, pq, fnd, pend⟩ := σ
  have hnn : nn = n := h.nn
  have hph : ph = 0 := h.ph
  have hpe : pend = [] := h.pend
  subst hnn hph hpe
  have hi : i < ks.length := lt_of_le_of_ne h.ile (fun he => hn (closure h hconn he))
  have hks : ks.length ≤ nn := ks_le h
  have hlen : W.length + 2 = 2 * ks.length := h.len
  have hcl : walk G root W = root := h.closed
  have hple : p ≤ nn := h.ple
  obtain ⟨k, hk⟩ : ∃ k, ks.getD i 0 = k := ⟨_, rfl⟩
  have hk' : ks[i]?.getD 0 = k := by rw [← hk]; simp
  have hkle : k ≤ W.length :=
    h.kle _ (by rw [← hk, List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi)
  obtain ⟨v, hv⟩ : ∃ v, walk G root (W.take k) = v := ⟨_, rfl⟩
  have hvd : walk G v (W.drop k) = root := by rw [← hv, walk_drop, hcl]
  have e1 : anext G (⟨nn, 0, W, ks, i, p, pq, fnd, []⟩, root, root) =
      (⟨nn, 1, W, ks, i, p, pq, fnd, mvs true (W.take k)⟩, root, root) := by
    rw [plan_step G _ root root (by simp) rfl]
    simp [plan, hn, hk']
  have e2 : (anext G)^[(mvs true (W.take k)).length]
      (⟨nn, 1, W, ks, i, p, pq, fnd, mvs true (W.take k)⟩, root, root) =
      (⟨nn, 1, W, ks, i, p, pq, fnd, []⟩, v, v) := by
    rw [exec G _ [] _ root root (by simp) (by simp)]
    simp [eff_true, hv]
  have c2 := iter_trans _ (iter_one _ e1) e2
  by_cases hpd : p < G.degree v ∧ p < D
  · -- a test of the port `p` of `v`
    obtain ⟨pp, hpp⟩ : ∃ pp : Fin D, pp = ⟨p, hpd.2⟩ := ⟨_, rfl⟩
    have hppv : pp.val = p := by rw [hpp]
    have hret : G.nbr (G.nbr v pp) (G.rev v pp) = v :=
      G.rev_spec v pp (by rw [hppv]; exact hpd.1)
    have e3 : anext G (⟨nn, 1, W, ks, i, p, pq, fnd, []⟩, v, v) =
        (⟨nn, 2, W, ks, i, p, some (pp, G.rev v pp), none,
          mvs true [pp] ++ mvs false [G.rev v pp] ++ mvs false (W.drop k) ++ looks 0 W⟩, v, v) := by
      rw [plan_step G _ v v (by simp) rfl]
      simp [plan, hpd, hk', hpp]
    have c3 := iter_trans _ c2 (iter_one _ e3)
    obtain ⟨hl1, hl2⟩ := eff_looks G W 0 none root (G.nbr v pp)
    have e4 : (anext G)^[(mvs true [pp] ++ mvs false [G.rev v pp] ++ mvs false (W.drop k) ++
        looks 0 W).length]
        (⟨nn, 2, W, ks, i, p, some (pp, G.rev v pp), none,
          mvs true [pp] ++ mvs false [G.rev v pp] ++ mvs false (W.drop k) ++ looks 0 W⟩, v, v) =
        (⟨nn, 2, W, ks, i, p, some (pp, G.rev v pp),
          (eff G (looks 0 W) (none, root, G.nbr v pp)).1, []⟩, root, G.nbr v pp) := by
      rw [exec G _ [] _ v v (by simp) (by simp)]
      have hE : eff G (mvs true [pp] ++ mvs false [G.rev v pp] ++ mvs false (W.drop k) ++
          looks 0 W) (none, v, v) = eff G (looks 0 W) (none, root, G.nbr v pp) := by
        simp only [eff_append, eff_true, eff_false, walk_cons, walk_nil, hret, hvd]
      have h21 : (eff G (looks 0 W) (none, root, G.nbr v pp)).2.1 = root := by rw [hl1, hcl]
      have h22 : (eff G (looks 0 W) (none, root, G.nbr v pp)).2.2 = G.nbr v pp := by rw [hl1]
      simp only [hE, h21, h22]
    have c4 := iter_trans _ c3 e4
    obtain ⟨fv, hfvdef⟩ : ∃ fv, (if decide (root = G.nbr v pp) = true then some W.length
        else (eff G (looks 0 W) (none, root, G.nbr v pp)).1) = fv := ⟨_, rfl⟩
    have e5 : anext G (⟨nn, 2, W, ks, i, p, some (pp, G.rev v pp),
          (eff G (looks 0 W) (none, root, G.nbr v pp)).1, []⟩, root, G.nbr v pp) =
        (planC ⟨nn, 2, W, ks, i, p, some (pp, G.rev v pp),
          (eff G (looks 0 W) (none, root, G.nbr v pp)).1, []⟩ fv, root, G.nbr v pp) := by
      rw [plan_step G _ root _ (by simp) rfl, ← hfvdef]
      rfl
    have c5 := iter_trans _ c4 (iter_one _ e5)
    have hfv : (∃ j ≤ W.length, fv = some j ∧ walk G root (W.take j) = G.nbr v pp) ∨
        (fv = none ∧ ∀ t ≤ W.length, walk G root (W.take t) ≠ G.nbr v pp) := by
      rw [← hfvdef]
      by_cases hru : root = G.nbr v pp
      · left
        refine ⟨W.length, le_refl _, by simp [hru], ?_⟩
        rw [List.take_length, hcl, hru]
      · simp only [decide_eq_true_eq, hru, ↓reduceIte]
        rcases hl2 with ⟨hr, hne⟩ | ⟨t, ht, hr, hw⟩
        · right
          refine ⟨hr, fun t ht => ?_⟩
          rcases Nat.lt_or_ge t W.length with ht' | ht'
          · exact hne t ht'
          · have : t = W.length := by omega
            subst this
            rw [List.take_length, hcl]; exact hru
        · left
          exact ⟨0 + t, by omega, hr, by simpa using hw⟩
    have hpdv : p < G.degree (walk G root (W.take (ks.getD i 0))) := by
      rw [hk, hv]; exact hpd.1
    have hdn := Shared.portGraph_degree_le_n G v
    rcases hfv with ⟨j, hj, hfj, hw⟩ | ⟨hf0, hno⟩
    · -- the tested neighbour is a discovered node
      subst hfj
      have hwd : walk G (G.nbr v pp) (W.drop j) = root := by rw [← hw, walk_drop, hcl]
      have e6 : (anext G)^[(mvs false (W.take j) ++ mvs true (W.drop j)).length]
          (planC ⟨nn, 2, W, ks, i, p, some (pp, G.rev v pp),
            (eff G (looks 0 W) (none, root, G.nbr v pp)).1, []⟩ (some j), root, G.nbr v pp) =
          (⟨nn, 0, W, ks, i, p + 1, some (pp, G.rev v pp),
            (eff G (looks 0 W) (none, root, G.nbr v pp)).1, []⟩, root, root) := by
        rw [exec G _ [] _ root _ (by simp [planC]) (by simp [planC])]
        simp [planC, eff_append, eff_false, hw, eff_true, hwd]
      have c6 := iter_trans _ c5 e6
      refine ⟨_, _, ?_, c6, ?_, ?_⟩
      · simp only [List.length_append, len_mvs, List.length_take, List.length_drop,
          List.length_cons, List.length_nil, len_looks]
        omega
      · exact inv_found h hpdv pp hppv j hj (by rw [hw, hk, hv]) _ _
      · simp only [pot]; omega
    · -- the tested neighbour is a new node
      subst hf0
      have e6 : (anext G)^[(mvs false (W.take k) ++ mvs false [pp] ++ mvs true [G.rev v pp] ++
            mvs true (W.drop k)).length]
          (planC ⟨nn, 2, W, ks, i, p, some (pp, G.rev v pp),
            (eff G (looks 0 W) (none, root, G.nbr v pp)).1, []⟩ none, root, G.nbr v pp) =
          (⟨nn, 0, W.take k ++ pp :: G.rev v pp :: W.drop k,
            ks.map (fun x => if k < x then x + 2 else x) ++ [k + 1], i, p + 1,
            some (pp, G.rev v pp), (eff G (looks 0 W) (none, root, G.nbr v pp)).1, []⟩,
            root, root) := by
        rw [exec G _ [] _ root _ (by simp [planC]) (by simp [planC, hk'])]
        simp [planC, hk', eff_append, eff_false, eff_true, hv, walk_cons, walk_nil, hret, hvd]
      have c6 := iter_trans _ c5 e6
      refine ⟨_, _, ?_, c6, ?_, ?_⟩
      · simp only [List.length_append, len_mvs, List.length_take, List.length_drop,
          List.length_cons, List.length_nil, len_looks]
        omega
      · have := inv_new h hi hpdv pp (G.rev v pp) hppv (by rw [hk, hv]; exact hret)
          (by rw [hk, hv]; exact hno) (some (pp, G.rev v pp))
          (eff G (looks 0 W) (none, root, G.nbr v pp)).1
        rw [hk] at this
        exact this
      · simp only [pot]; omega
  · -- the pointer passes to the next node
    have hpdv : ¬ p < G.degree (walk G root (W.take (ks.getD i 0))) := by
      rw [hk, hv]
      intro hp
      exact hpd ⟨hp, lt_of_lt_of_le hp (G.degree_le v)⟩
    have e3 : anext G (⟨nn, 1, W, ks, i, p, pq, fnd, []⟩, v, v) =
        (⟨nn, 0, W, ks, i + 1, 0, pq, fnd, mvs true (W.drop k)⟩, v, v) := by
      rw [plan_step G _ v v (by simp) rfl]
      simp [plan, hpd, hk']
    have c3 := iter_trans _ c2 (iter_one _ e3)
    have e4 : (anext G)^[(mvs true (W.drop k)).length]
        (⟨nn, 0, W, ks, i + 1, 0, pq, fnd, mvs true (W.drop k)⟩, v, v) =
        (⟨nn, 0, W, ks, i + 1, 0, pq, fnd, []⟩, root, root) := by
      rw [exec G _ [] _ v v (by simp) (by simp)]
      simp [eff_true, hvd]
    have c4 := iter_trans _ c3 e4
    refine ⟨_, _, ?_, c4, inv_skip h hi hpdv pq fnd, ?_⟩
    · simp only [len_mvs, List.length_take, List.length_drop]
      omega
    · simp only [pot]
      rw [Nat.succ_mul]
      omega

/-- The halted configuration. -/
def Final {n D : ℕ} (G : PortGraph (Fin n) D) (root : Fin n) (σ : TState D) : Prop :=
  σ.ph = 3 ∧ walk G root σ.W = root ∧ (nodes G root σ).Nodup ∧ σ.ks.length = n ∧
    σ.W.length + 2 = 2 * σ.ks.length

theorem main_ind {n D : ℕ} (G : PortGraph (Fin n) D) (root : Fin n)
    (hconn : ∀ u v, Relation.ReflTransGen (TAdj G) u v) :
    ∀ d (σ : TState D), InvA G root σ → n * (n + 1) - pot n σ ≤ d →
      ∃ T ≤ d * (6 * n + 8) + 1, ∃ σ', (anext G)^[T] (σ, root, root) = (σ', root, root) ∧
        Final G root σ' := by
  intro d
  induction d with
  | zero =>
    intro σ h hd
    by_cases hn : σ.ks.length = n
    · exact ⟨1, by omega, { σ with ph := 3 }, iter_one _ (halt_step G root σ h hn),
        rfl, h.closed, h.nodup, hn, h.len⟩
    · have hi : σ.i < σ.ks.length := lt_of_le_of_ne h.ile (fun he => hn (closure h hconn he))
      have := pot_lt h hi
      omega
  | succ d ih =>
    intro σ h hd
    by_cases hn : σ.ks.length = n
    · exact ⟨1, by nlinarith, { σ with ph := 3 }, iter_one _ (halt_step G root σ h hn),
        rfl, h.closed, h.nodup, hn, h.len⟩
    · obtain ⟨s, σ', hs, he, h', hpot⟩ := cycle G root σ h hconn hn
      obtain ⟨T, hT, σ'', he', hf⟩ := ih σ' h' (by omega)
      refine ⟨T + s, by nlinarith, σ'', iter_trans _ he he', hf⟩

theorem tourNodes_some {n D : ℕ} (G : PortGraph (Fin n) D) (ps : List (Fin D))
    (l : List (Option (Fin D))) :
    ∀ v, tourNodes G v (ps.map some ++ l) = tourNodes G (walk G v ps) l := by
  induction ps with
  | nil => intro v; rfl
  | cons x ps ih => intro v; simp only [List.map_cons, List.cons_append, tourNodes, ih,
      walk_cons]

theorem tourNodes_tourOf {n D : ℕ} (G : PortGraph (Fin n) D) (root : Fin n)
    (W : List (Fin D)) (hcl : walk G root W = root) :
    ∀ ks : List ℕ, tourNodes G root (tourOf W ks) = ks.map (fun k => walk G root (W.take k)) := by
  intro ks
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    simp only [tourOf, tourNodes_some, tourNodes, walk_drop, hcl, ih, List.map_cons]

theorem len_tourOf {D : ℕ} (W : List (Fin D)) :
    ∀ ks : List ℕ, (tourOf W ks).length = ks.length * (W.length + 1) := by
  intro ks
  induction ks with
  | nil => simp [tourOf]
  | cons k ks ih =>
    simp only [tourOf, List.length_append, List.length_map, List.length_take, List.length_cons,
      List.length_drop, ih]
    rw [Nat.succ_mul]
    omega

/-- **A correct token explorer exists**: map construction with one movable token and known `n`. -/
theorem exists_correct : ∃ X : TokenExplorer, X.Correct := by
  refine ⟨theX, fun n D G root hconn => ?_⟩
  have hn1 : 0 < n := root.pos
  obtain ⟨T, hT, σ', he, h3, hcl, hnd, hks, hlen⟩ :=
    main_ind G root hconn (n * (n + 1)) (initS n D) (init_inv G root) (by simp [pot, initS])
  have hrunT : theX.run G root T = (encS σ', root, root) := by
    rw [run_enc, he]
  have hfrz : ∀ t, T ≤ t → theX.run G root t = theX.run G root T := by
    intro t ht
    rw [run_enc, run_enc, show t = (t - T) + T by omega, Function.iterate_add_apply, he,
      frozen G _ h3]
  refine ⟨⟨(Finset.range (T + 1)).sup (fun t => (theX.run G root t).1), fun t => ?_⟩,
    T, tourOf σ'.W σ'.ks, ?_, ?_, ?_, ?_, ?_⟩
  · rcases Nat.lt_or_ge t (T + 1) with ht | ht
    · exact Finset.le_sup (f := fun t => (theX.run G root t).1) (Finset.mem_range.mpr ht)
    · rw [hfrz t (by omega)]
      exact Finset.le_sup (f := fun t => (theX.run G root t).1)
        (Finset.mem_range.mpr (by omega))
  · rw [len_tourOf, hks]
    have hW : σ'.W.length + 1 ≤ 2 * n := by omega
    have h1 : n * (σ'.W.length + 1) ≤ n * (2 * n) := Nat.mul_le_mul_left _ hW
    have h2 : n ^ 2 ≤ n ^ 3 := Nat.pow_le_pow_right hn1 (by norm_num)
    have h3' : n ≤ n ^ 3 := by
      calc n = n ^ 1 := (pow_one n).symm
        _ ≤ n ^ 3 := Nat.pow_le_pow_right hn1 (by norm_num)
    nlinarith
  · rw [hrunT]; simp [tour_enc, absTour, h3]
  · rw [hrunT]
  · rw [hrunT]; dsimp only
    rw [tourNodes_tourOf G root σ'.W hcl]
    exact hnd
  · rw [hrunT]; dsimp only
    rw [tourNodes_tourOf G root σ'.W hcl, List.length_map, hks]

end MobilityMatters.Survey.Dispersion.StrongByzTokenExplorer

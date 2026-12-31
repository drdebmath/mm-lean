module

public import MobilityMatters.Papers.BlackHoleModel

@[expose] public section

/-!
# Without a map, no protocol can certify a link of the black hole (Theorem U)

The goal `BlackHoleModel.Solved` asks every survivor to report a **port path to the black
hole**, that is, to know one link of the black hole with certainty.  This file proves that,
for asynchronous agents that are not given the graph, this is impossible, already on three
5-node graphs: **no protocol, with any team, solves all three of the 5-node wheel and its two
"chord" variants** (`no_protocol_knows_a_link`).  This is Theorem U of
`proof/bhs-ignorance-repair.md` (§1.4, §5.1).  The agents destroyed through two links of the
black hole look exactly like two slow agents crossing on a link between its two neighbours.

It is the reason why, since 10 Nov 2026, the goal of the variants in which the agents are
asynchronous, know only `n`, and the graph is arbitrary (`async-whiteboards`, `tokens`) is the
**covering walk** (`BlackHoleModel.SolvedCover`, selected by `Assemble.BlackHole.coverGoal`;
`proof/bhs-goal-repair.md`).  It is **not a row** of the tracker: it is a theorem about the old
goal, which stays the goal of every other variant (a ring, a sense of direction, a map, or
synchronous agents), where Theorem U does not apply.

## The sources

[Dobrev2013Tokens], §1.1: "In the case of asynchronous agents in an unknown network,
termination with an exact complete map in finite time is actually impossible; in fact,
regardless of the protocol, a surviving agent upon termination can be wrong on `∆ − deg(Bh)`
links"; §2: "if an agent has a local map that contains `N − 1` vertices and at most `∆`
unexplored edges, it cannot distinguish between the case when all unexplored ports lead to the
black hole, and the case when some of them are connected to each other".
[Balamohan2016Tokens], §2.2, Lemma 2(3): explicit termination is not possible "if only `n` and
an upper bound `∆̂ ≥ ∆` are known".  Both attribute the remark to [Dobrev2006Searching]; the
sharp form below (three graphs, every protocol, every team) is not in any of them.

## The graphs

Nodes `0, 1, 2, 3, 4`; the **rim** is the cycle `0 – 1 – 2 – 3 – 0`; the home base is `0`, the
black hole is `4`; ports `Fin 4`.

* `wheel`: the hub `4` is adjacent to `0, 1, 2, 3`;
* `wheel02`: the chord `0 – 2` is added, and `4` is adjacent to `1` and `3` only;
* `wheel13`: the chord `1 – 3` is added, and `4` is adjacent to `0` and `2` only.

At the nodes `0` and `2` the rim links have the ports `0, 1` and the third link (to `4`, or the
chord `0 – 2`) has the port `2`; at the nodes `1` and `3` the third link (to `4`, or the chord
`1 – 3`) has the port `0` and the rim links have the ports `1, 2`.  The rim links carry the
same labels in the three graphs; every rim node has degree `3` in each of them.  Each graph is
simple, 2-connected, of maximum degree at most `4` (`wheel_props`, `wheel02_props`,
`wheel13_props`); a port that does not exist leads back to its own node, and its reverse is
itself (these values are never read).

## The proof

Let `P` solve the wheel with the black hole at the hub, and take the solved instant `T` of the
round-robin execution.  A survivor `z` has stopped with a path whose last step is a port `r` of
a rim node `y` leading to the hub: `r = 2` if `y ∈ {0, 2}`, `r = 0` if `y ∈ {1, 3}`
(`last_port`).  Delay, in the execution on `wheel02` (if `r = 2`) or `wheel13` (if `r = 0`),
every delivery into the hub: the agents see the same degrees and the same rim links, so the two
executions agree up to `T` (`BlackHoleModel.transfer`, with the identity on the nodes).  But in
the chord variant no node has a port `r` that leads to `4` (`last_port`): `z`'s report is wrong
there, and that execution is never solved.

| statement | Lean |
|---|---|
| the three graphs; simple, 2-connected, maximum degree at most `4`, `5` nodes | `wheel`, `wheel02`, `wheel13`, `wheel_props`, … |
| the last step of a port path | `follow_append_singleton`, `follow_eq_some_last` |
| an execution on the wheel moved to a chord variant | `not_solves_of_wrong` (from `transfer`) |
| **Theorem U** | `no_protocol_knows_a_link` |
| the class form: three instances of the class "simple, 2-connected, `n = 5`, `Δ ≤ 4`" | `no_link_certificate` |

[Dobrev2006Searching]: https://doi.org/10.1007/s00446-006-0154-y
[Dobrev2013Tokens]: https://doi.org/10.1016/j.tcs.2012.11.022
[Balamohan2016Tokens]: https://doi.org/10.1016/j.tcs.2015.10.040
-/

namespace MobilityMatters.Papers.BlackHoleNoLinkCertificate

open MobilityMatters.Graphs.AgentsRound MobilityMatters.Papers.BlackHoleModel

/-! ## The three graphs -/

/-- The **5-node wheel**: the rim `0 – 1 – 2 – 3 – 0` and the hub `4` adjacent to every rim
node. -/
def wheel : PortGraph (Fin 5) 4 where
  degree := ![3, 3, 3, 3, 4]
  degree_le := by decide
  nbr := ![![1, 3, 4, 0], ![4, 0, 2, 1], ![1, 3, 4, 2], ![4, 2, 0, 3], ![0, 1, 2, 3]]
  nbr_inj := by decide
  rev := ![![1, 2, 0, 3], ![1, 0, 0, 3], ![2, 1, 2, 3], ![3, 1, 1, 3], ![2, 0, 2, 0]]
  rev_valid := by decide
  rev_spec := by decide

/-- The wheel with the links `0 – 4`, `2 – 4` replaced by the **chord `0 – 2`** (port `2` at
both ends). -/
def wheel02 : PortGraph (Fin 5) 4 where
  degree := ![3, 3, 3, 3, 2]
  degree_le := by decide
  nbr := ![![1, 3, 2, 0], ![4, 0, 2, 1], ![1, 3, 0, 2], ![4, 2, 0, 3], ![1, 3, 4, 4]]
  nbr_inj := by decide
  rev := ![![1, 2, 2, 3], ![0, 0, 0, 3], ![2, 1, 2, 3], ![1, 1, 1, 3], ![0, 0, 2, 3]]
  rev_valid := by decide
  rev_spec := by decide

/-- The wheel with the links `1 – 4`, `3 – 4` replaced by the **chord `1 – 3`** (port `0` at
both ends). -/
def wheel13 : PortGraph (Fin 5) 4 where
  degree := ![3, 3, 3, 3, 2]
  degree_le := by decide
  nbr := ![![1, 3, 4, 0], ![3, 0, 2, 1], ![1, 3, 4, 2], ![1, 2, 0, 3], ![0, 2, 4, 4]]
  nbr_inj := by decide
  rev := ![![1, 2, 0, 3], ![0, 0, 0, 3], ![2, 1, 1, 3], ![0, 1, 1, 3], ![2, 2, 2, 3]]
  rev_valid := by decide
  rev_spec := by decide

/-! ## The graphs are instances of the class: simple, 2-connected, `Δ ≤ 4` -/

instance adjDecidable {m D : ℕ} (G : PortGraph (Fin m) D) (a c : Fin m) :
    Decidable (Adj G a c) :=
  inferInstanceAs (Decidable (∃ p : Fin D, p.val < G.degree a ∧ G.nbr a p = c))

/-- **Bounded reachability**, as a Boolean: `x` reaches `y` in at most `n` steps of `R`, through
nodes of the list `l` (the list only supplies candidates; soundness does not need it to be
complete). -/
def reachB {V : Type*} [DecidableEq V] (R : V → V → Bool) (l : List V) : ℕ → V → V → Bool
  | 0, x, y => decide (x = y)
  | n + 1, x, y => decide (x = y) || l.any (fun a => R x a && reachB R l n a y)

lemma reachB_sound {V : Type*} [DecidableEq V] (R : V → V → Bool) (Q : V → V → Prop)
    (hRQ : ∀ a c, R a c = true → Q a c) (l : List V) (n : ℕ) (x y : V)
    (h : reachB R l n x y = true) : Relation.ReflTransGen Q x y := by
  induction n generalizing x with
  | zero =>
    simp only [reachB, decide_eq_true_eq] at h
    subst h; exact Relation.ReflTransGen.refl
  | succ n ih =>
    simp only [reachB, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true,
      Bool.and_eq_true] at h
    rcases h with h | ⟨a, -, hxa, ha⟩
    · subst h; exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.head (hRQ _ _ hxa) (ih a ha)

/-- **2-connectivity from a finite check**: if, for every removed node `z`, every other node
reaches a fixed node `root z ≠ z` avoiding `z` (checked by `reachB`), the graph is
2-connected (the links are symmetric, `rev_spec`). -/
lemma twoConnected_of_reachB {D : ℕ} (G : PortGraph (Fin 5) D) (root : Fin 5 → Fin 5)
    (h : ∀ z x : Fin 5, x ≠ z → root z ≠ z ∧
      reachB (fun a c => decide (a ≠ z ∧ c ≠ z ∧ Adj G a c)) [0, 1, 2, 3, 4] 3 x (root z) =
        true) :
    TwoConnected G := by
  refine ⟨by simp, ?_⟩
  intro z x y hx hy
  have toRoot : ∀ x, x ≠ z →
      Relation.ReflTransGen (fun a c => a ≠ z ∧ c ≠ z ∧ Adj G a c) x (root z) := fun x hx =>
    reachB_sound _ _ (fun a c hac => of_decide_eq_true hac) _ _ _ _ (h z x hx).2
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

/-- The wheel is simple, 2-connected, of maximum degree at most `4`. -/
theorem wheel_props : NoLoops wheel ∧ TwoConnected wheel ∧ MaxDegreeLE wheel 4 :=
  ⟨by unfold NoLoops; decide,
    twoConnected_of_reachB wheel (fun z => if z = 0 then 1 else 0) (by decide),
    by unfold MaxDegreeLE; decide⟩

/-- The chord variant `0 – 2` is simple, 2-connected, of maximum degree at most `4`. -/
theorem wheel02_props : NoLoops wheel02 ∧ TwoConnected wheel02 ∧ MaxDegreeLE wheel02 4 :=
  ⟨by unfold NoLoops; decide,
    twoConnected_of_reachB wheel02 (fun z => if z = 0 then 1 else 0) (by decide),
    by unfold MaxDegreeLE; decide⟩

/-- The chord variant `1 – 3` is simple, 2-connected, of maximum degree at most `4`. -/
theorem wheel13_props : NoLoops wheel13 ∧ TwoConnected wheel13 ∧ MaxDegreeLE wheel13 4 :=
  ⟨by unfold NoLoops; decide,
    twoConnected_of_reachB wheel13 (fun z => if z = 0 then 1 else 0) (by decide),
    by unfold MaxDegreeLE; decide⟩

/-! ## What the agents see is the same in the three graphs -/

/-- The rim nodes have the same degree in the three graphs. -/
lemma degree_rim02 : ∀ x : Fin 5, x ≠ 4 → wheel02.degree x = wheel.degree x := by decide

lemma degree_rim13 : ∀ x : Fin 5, x ≠ 4 → wheel13.degree x = wheel.degree x := by decide

/-- The links of the wheel that do not lead to the hub are the rim links: the same, with the
same labels, in the chord variant `0 – 2`, and they do not lead to the hub there either. -/
lemma link_rim02 : ∀ (x : Fin 5) (p : Fin 4), x ≠ 4 → p.val < wheel.degree x →
    wheel.nbr x p ≠ 4 →
    wheel02.nbr x p = wheel.nbr x p ∧ wheel02.rev x p = wheel.rev x p ∧ wheel02.nbr x p ≠ 4 := by
  decide

lemma link_rim13 : ∀ (x : Fin 5) (p : Fin 4), x ≠ 4 → p.val < wheel.degree x →
    wheel.nbr x p ≠ 4 →
    wheel13.nbr x p = wheel.nbr x p ∧ wheel13.rev x p = wheel.rev x p ∧ wheel13.nbr x p ≠ 4 := by
  decide

/-- **The last port decides which chord defeats it**: a port `r` that leads to the hub in the
wheel leads to the hub from no node of one of the two chord variants (`r = 2`: in `wheel02` the
port `2` of `0` and `2` is the chord, of `1` and `3` a rim link, and the hub has degree `2`;
`r = 0`: the same in `wheel13`). -/
lemma last_port : ∀ (y : Fin 5) (r : Fin 4), r.val < wheel.degree y → wheel.nbr y r = 4 →
    (∀ y' : Fin 5, ¬ (r.val < wheel02.degree y' ∧ wheel02.nbr y' r = 4)) ∨
    (∀ y' : Fin 5, ¬ (r.val < wheel13.degree y' ∧ wheel13.nbr y' r = 4)) := by
  decide

/-! ## The last step of a port path -/

/-- A port path that ends with the port `r` reaches its end through a node where `r` exists. -/
lemma follow_append_singleton {V : Type*} {D : ℕ} (N : Net V D) (x : V) (pre : List (Fin D))
    (r : Fin D) (z : V) (h : follow N x (pre ++ [r]) = some z) :
    ∃ y, follow N x pre = some y ∧ r.val < N.degree y ∧ N.nbr y r = z := by
  induction pre generalizing x with
  | nil =>
    change (if r.val < N.degree x then follow N (N.nbr x r) [] else none) = some z at h
    split_ifs at h with hr
    · exact ⟨x, rfl, hr, Option.some.inj h⟩
  | cons p ps ih =>
    change (if p.val < N.degree x then follow N (N.nbr x p) (ps ++ [r]) else none) = some z at h
    split_ifs at h with hp
    obtain ⟨y, hy, h1, h2⟩ := ih _ h
    refine ⟨y, ?_, h1, h2⟩
    change (if p.val < N.degree x then follow N (N.nbr x p) ps else none) = some y
    simp only [hp, ↓reduceIte]
    exact hy

/-- **The last step of a port path to the black hole**: from a node other than the black hole,
a port path to it ends with a port `r` of a node `y`, and `r` leads from `y` to the black
hole. -/
lemma follow_eq_some_last {V : Type*} {D : ℕ} (N : Net V D) (x b : V) (out : List (Fin D))
    (hx : x ≠ b) (h : follow N x out = some b) :
    ∃ pre r y, out = pre ++ [r] ∧ follow N x pre = some y ∧ r.val < N.degree y ∧
      N.nbr y r = b := by
  rcases List.eq_nil_or_concat' out with rfl | ⟨pre, r, rfl⟩
  · exact absurd (Option.some.inj h) hx
  · obtain ⟨y, h1, h2, h3⟩ := follow_append_singleton N x pre r b h
    exact ⟨pre, r, y, rfl, h1, h2, h3⟩

/-! ## Theorem U -/

/-- **An execution on the wheel moved to a chord variant**: if, at a solved instant of an
execution on the wheel (black hole at the hub, home base `0`), a terminated agent's report does
not lead to the hub in a graph `G₂` that has the same rim (same degrees, same rim links with the
same labels), then the protocol does not solve `G₂` (`BlackHoleModel.transfer`, the identity on
the nodes: the deliveries into the hub are delayed). -/
lemma not_solves_of_wrong (G₂ : PortGraph (Fin 5) 4)
    (hdeg : ∀ x : Fin 5, x ≠ 4 → G₂.degree x = wheel.degree x)
    (hlink : ∀ (x : Fin 5) (p : Fin 4), x ≠ 4 → p.val < wheel.degree x → wheel.nbr x p ≠ 4 →
      G₂.nbr x p = wheel.nbr x p ∧ G₂.rev x p = wheel.rev x p ∧ G₂.nbr x p ≠ 4)
    {S W : Type*} (P : Protocol S W 4) {k : ℕ} (σ : ℕ → Fin k × Bool) (T : ℕ)
    (hsol : Solved (net wheel) 4 (run (net wheel) 4 0 P σ T))
    (hwrong : ∃ i out, (run (net wheel) 4 0 P σ T).status i = .done out ∧
      follow (net G₂) ((run (net wheel) 4 0 P σ T).pos i) out ≠ some 4) :
    ¬ Solves G₂ 0 4 P k := by
  obtain ⟨σ', hσ', hn⟩ := transfer (net wheel) (net G₂) 4 0 4 0 P id id rfl σ T
    (fun t _ _ _ => ⟨fun _ hy => hy, rfl,
      hdeg _ (pos_ne_black (net wheel) 4 0 P σ (by decide) t (σ t).1)⟩)
    (fun t _ p _ hst hne => hlink _ p (pos_ne_black (net wheel) 4 0 P σ (by decide) t (σ t).1)
      (transit_valid (net wheel) 4 0 P σ t (σ t).1 p hst) hne)
    hsol hwrong
  rintro ⟨-, hs⟩
  obtain ⟨T', hT'⟩ := hs σ' hσ'
  exact hn T' hT'

/-- **Theorem U: without a map, no protocol can certify a link of the black hole.**  No
protocol (with any state and whiteboard types) and no team size solves, for the goal `Solved`
(every survivor reports a port path to the black hole), all three of the wheel, the chord
variant `0 – 2` and the chord variant `1 – 3`, with the home base `0` and the black hole at
`4`.  The three graphs have `5` nodes and ports `Fin 4`, so one protocol of agents that know
`n` (and the port bound) runs on all three. -/
theorem no_protocol_knows_a_link {S W : Type*} (P : Protocol S W 4) (k : ℕ) :
    ¬ (Solves wheel 0 4 P k ∧ Solves wheel02 0 4 P k ∧ Solves wheel13 0 4 P k) := by
  rintro ⟨⟨hk, hW⟩, h02, h13⟩
  set σ := roundRobin k hk
  obtain ⟨T, hT⟩ := hW σ (roundRobin_fair k hk)
  obtain ⟨⟨z, hz⟩, hall⟩ := id hT
  obtain ⟨out, hd, hf⟩ := hall z hz
  have hx := pos_ne_black (net wheel) 4 0 P σ (by decide) T z
  obtain ⟨pre, r, y, rfl, -, hr, hy⟩ := follow_eq_some_last (net wheel) _ 4 out hx hf
  have hwrong : ∀ G₂ : PortGraph (Fin 5) 4,
      (∀ y' : Fin 5, ¬ (r.val < G₂.degree y' ∧ G₂.nbr y' r = 4)) →
      follow (net G₂) ((run (net wheel) 4 0 P σ T).pos z) (pre ++ [r]) ≠ some 4 := by
    intro G₂ hG₂ hc
    obtain ⟨y', -, h1, h2⟩ := follow_append_singleton (net G₂) _ pre r 4 hc
    exact hG₂ y' ⟨h1, h2⟩
  rcases last_port y r hr hy with h | h
  · exact not_solves_of_wrong wheel02 degree_rim02 link_rim02 P σ T hT
      ⟨z, _, hd, hwrong _ h⟩ h02
  · exact not_solves_of_wrong wheel13 degree_rim13 link_rim13 P σ T hT
      ⟨z, _, hd, hwrong _ h⟩ h13

/-- **Theorem U in the form of the class**: three simple 2-connected graphs on `5` nodes, of
maximum degree at most `4`, with the same home base and the same black hole, such that no
protocol and no team solves all three for the goal `Solved`.  So the old goal is unattainable,
for every team, on the class "simple, 2-connected, `n = 5`, maximum degree at most `4`" of
agents that know `n` (`async-whiteboards`), and, a token protocol being a protocol, of
`tokens`: the reason for the covering goal there (`Assemble.BlackHole.coverGoal`). -/
theorem no_link_certificate :
    ∃ G₁ G₂ G₃ : PortGraph (Fin 5) 4,
      (NoLoops G₁ ∧ TwoConnected G₁ ∧ MaxDegreeLE G₁ 4) ∧
      (NoLoops G₂ ∧ TwoConnected G₂ ∧ MaxDegreeLE G₂ 4) ∧
      (NoLoops G₃ ∧ TwoConnected G₃ ∧ MaxDegreeLE G₃ 4) ∧
      ∀ {S W : Type} (P : Protocol S W 4) (k : ℕ),
        ¬ (Solves G₁ 0 4 P k ∧ Solves G₂ 0 4 P k ∧ Solves G₃ 0 4 P k) :=
  ⟨wheel, wheel02, wheel13, wheel_props, wheel02_props, wheel13_props,
    fun P k => no_protocol_knows_a_link P k⟩

#print axioms no_protocol_knows_a_link
#print axioms no_link_certificate

end MobilityMatters.Papers.BlackHoleNoLinkCertificate

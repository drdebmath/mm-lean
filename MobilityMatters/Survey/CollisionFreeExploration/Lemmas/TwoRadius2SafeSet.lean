module

public import MobilityMatters.Survey.CollisionFreeExploration.Lemmas.TwoRadius2Run

@[expose] public section

/-!
# Collision-free exploration with vision of radius 2: safe nodes and the majority (hub task 542)

Lemma file of the family `collision-free-exploration`, variant `two_radius_2` (subtask of hub
task 542, the no-collision lemma before the synchronised phase). The geometry of the handshake of
`TwoRadius2Algo.r2Algo`: the *safe nodes* of a base `u` against the other base `v`
([Papin2026Deterministic] Def. 4.1, p. 5: priority to the smaller entering port at a common
neighbour), their disjointness, that one side has one on a connected graph with at least three
nodes, how `safePort` and `walkFrom` read them on the radius-2 view, and the majority of at most
five observations.

| source | Lean name | status |
|---|---|---|
| [Papin2026Deterministic] Def. 4.1 (priority at a common neighbour) | `SafeNode` | DEFINED |
| the safe sets of the two bases are disjoint | `safeNode_disjoint` | STATED (subtask) |
| one of the two bases has a safe node (`n ≥ 3`, connected) | `safeNode_exists` | STATED (subtask) |
| reading `safePort` and `walkFrom` on the view of the run | `safePort_viewOf_iff`, `walkFrom_viewOf` | STATED (subtask) |
| a value seen at least three times among at most five is the majority | `majority_eq` | STATED (subtask) |
-/

namespace MobilityMatters.Survey.CollisionFreeExploration.TwoRadius2SafeSet

open MobilityMatters.Assemble.CollisionFree
open MobilityMatters.Survey.CollisionFreeExploration.Models
open MobilityMatters.Survey.CollisionFreeExploration.TwoRadius2Algo
open MobilityMatters.Survey.CollisionFreeExploration.TwoRadius2Run

/-- `x` is a **safe node** of the base `u` against the other base `v`: a neighbour of `u`, other
than `v`, within distance 2 of `v`, and, if a port of `x` leads to `v`, the port of `x` leading
back to `u` is smaller ([Papin2026Deterministic] Def. 4.1). -/
def SafeNode (g : CFGraph) (u v x : Fin g.n) : Prop :=
  (∃ p, p < g.deg u ∧ g.nbr u p = x) ∧ x ≠ v ∧ Near g x v ∧
    ∀ p q, p < g.deg u → g.nbr u p = x → q < g.deg x → g.nbr x q = v → g.back u p < q

/-- On a graph with at least three nodes (`3 ≤ g.n`), some node `z` differs from both given nodes `u` and `v`. -/
private theorem third_node (g : CFGraph) (hn : 3 ≤ g.n) (u v : Fin g.n) :
    ∃ z : Fin g.n, z ≠ u ∧ z ≠ v := by
  by_contra! h
  have hsub : (Finset.univ : Finset (Fin g.n)) ⊆ {u, v} := by
    intro z _
    rw [Finset.mem_insert, Finset.mem_singleton]
    by_cases hzu : z = u
    · exact Or.inl hzu
    · exact Or.inr (h z hzu)
  have hcard : g.n ≤ ({u, v} : Finset (Fin g.n)).card := by
    simpa using Finset.card_le_card hsub
  exact (by omega : ¬ g.n ≤ 2) (hcard.trans Finset.card_le_two)

/-- If a port walk starting at `a`, where `a = u ∨ a = v`, ends at a node `z` distinct from both `u` and `v` (`hzu`, `hzv`, and `hw`), then some port `p` of `u` or of `v` leads to a neighbour different from both `u` and `v`: the walk must leave the pair `{u, v}` somewhere. -/
private theorem port_leaving_pair (g : CFGraph) {u v z : Fin g.n}
    (hzu : z ≠ u) (hzv : z ≠ v) (ws : List ℕ) (a : Fin g.n) (e : ℕ)
    (ha : a = u ∨ a = v) (hw : (g.walkEnd a e ws).map Prod.fst = some z) :
    ∃ y p, (y = u ∨ y = v) ∧ p < g.deg y ∧ g.nbr y p ≠ u ∧ g.nbr y p ≠ v := by
  induction ws generalizing a e with
  | nil =>
      simp only [CFGraph.walkEnd, Option.map_some, Option.some.injEq] at hw
      exact False.elim (ha.elim (fun h => hzu (hw.symm.trans h))
        (fun h => hzv (hw.symm.trans h)))
  | cons p ws ih =>
      by_cases hpd : p < g.deg a
      · by_cases hn : g.nbr a p = u ∨ g.nbr a p = v
        · exact ih (g.nbr a p) (g.back a p) hn (by simpa [CFGraph.walkEnd, hpd] using hw)
        · exact ⟨a, p, ha, hpd, fun h => hn (Or.inl h), fun h => hn (Or.inr h)⟩
      · simp [CFGraph.walkEnd, hpd] at hw

/-- A neighbour `x` of `u` (`hpd`, `hx`), different from `v` (`hxv`), that is adjacent to `v` by a port `q` (`hqd`, `hqv`) is a safe node of `u` against `v` when the port back to `u`, `g.back u p`, is smaller than `q` (`hlt`); `Near g x v` follows from the one-step walk `q`, and `PortsOk` transfers the priority comparison to any other ports witnessing the same adjacencies. -/
private theorem safeNode_of_priority (g : CFGraph) (hp : g.PortsOk) {u v x : Fin g.n}
    {p q : ℕ} (hpd : p < g.deg u) (hx : g.nbr u p = x) (hxv : x ≠ v)
    (hqd : q < g.deg x) (hqv : g.nbr x q = v) (hlt : g.back u p < q) :
    SafeNode g u v x := by
  refine ⟨⟨p, hpd, hx⟩, hxv, (near_iff g x v).2 (Or.inr (Or.inl ⟨q, hqd, hqv⟩)), ?_⟩
  intro p' q' hp' hx' hq' hv'
  rwa [hp.2.2 u p' p hp' hpd (hx'.trans hx.symm),
    hp.2.2 x q' q hq' hqd (hv'.trans hqv.symm)]

/-- For distinct bases `u ≠ v` (`huv`), a neighbour `x` of `u` (`hpd`, `hx`) with `x ≠ v` (`hxv`) and within distance 2 of `v` (`hnear`) is a safe node of one of the two bases: if `x` is adjacent to `v`, the smaller of `g.back u p` and the port from `x` to `v` decides, and if `x` is not adjacent to `v` then `x` is safe for `u` with the priority condition vacuous. -/
private theorem safeNode_of_neighbour (g : CFGraph) (hp : g.PortsOk) {u v x : Fin g.n}
    (huv : u ≠ v) {p : ℕ} (hpd : p < g.deg u) (hx : g.nbr u p = x)
    (hxv : x ≠ v) (hnear : Near g x v) : SafeNode g u v x ∨ SafeNode g v u x := by
  obtain ⟨hpu, hpx, _⟩ := hp.1 u p hpd
  rw [hx] at hpu hpx
  by_cases hadj : ∃ q, q < g.deg x ∧ g.nbr x q = v
  · obtain ⟨q, hqd, hqv⟩ := hadj
    have hne : g.back u p ≠ q := by
      intro h
      exact huv (hpx.symm.trans (h ▸ hqv))
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact Or.inl (safeNode_of_priority g hp hpd hx hxv hqd hqv hlt)
    · obtain ⟨hqback, hqreturn, hqinv⟩ := hp.1 x q hqd
      rw [hqv] at hqback hqreturn hqinv
      have hxu : x ≠ u := hx ▸ hp.2.1 u p hpd
      exact Or.inr (safeNode_of_priority g hp hqback hqreturn hxu hpu hpx (hqinv.symm ▸ hgt))
  · refine Or.inl ⟨⟨p, hpd, hx⟩, hxv, hnear, ?_⟩
    intro _ q _ _ hqd hqv
    exact False.elim (hadj ⟨q, hqd, hqv⟩)

/-- **The safe sets of the two bases are disjoint.** -/
theorem safeNode_disjoint (g : CFGraph) (hp : g.PortsOk) {u v x : Fin g.n}
    (h1 : SafeNode g u v x) (h2 : SafeNode g v u x) : False := by
  obtain ⟨⟨p, hpd, hpx⟩, _, _, h₁⟩ := h1
  obtain ⟨⟨q, hqd, hqx⟩, _, _, h₂⟩ := h2
  obtain ⟨hpback, hpreturn, _⟩ := hp.1 u p hpd
  obtain ⟨hqback, hqreturn, _⟩ := hp.1 v q hqd
  rw [hpx] at hpback hpreturn
  rw [hqx] at hqback hqreturn
  exact (Nat.lt_asymm (h₁ p (g.back v q) hpd hpx hqback hqreturn))
    (h₂ q (g.back u p) hqd hqx hpback hpreturn)

/-- **One of the two bases has a safe node** on a connected graph with at least three nodes,
when the bases are distinct and within distance 2. -/
theorem safeNode_exists (g : CFGraph) (hp : g.PortsOk) (hc : g.Connected) (hn : 3 ≤ g.n)
    {u v : Fin g.n} (huv : u ≠ v) (hnear : Near g u v) :
    (∃ x, SafeNode g u v x) ∨ ∃ x, SafeNode g v u x := by
  have lift {x : Fin g.n} (h : SafeNode g u v x ∨ SafeNode g v u x) :
      (∃ x, SafeNode g u v x) ∨ ∃ x, SafeNode g v u x :=
    h.elim (fun hs => Or.inl ⟨x, hs⟩) (fun hs => Or.inr ⟨x, hs⟩)
  rcases (near_iff g u v).1 hnear with h | ⟨r, hrd, hrv⟩ | ⟨p, q, hpd, hqd, hqv⟩
  · exact False.elim (huv h)
  · obtain ⟨z, hzu, hzv⟩ := third_node g hn u v
    obtain ⟨ws, hw⟩ := hc u z
    obtain ⟨y, p, hy, hpd, hxu, hxv⟩ := port_leaving_pair g hzu hzv ws u 0 (Or.inl rfl) hw
    rcases hy with hy | hy <;> subst y
    · apply lift
      apply safeNode_of_neighbour g hp huv hpd rfl hxv
      apply (near_iff g _ _).2
      exact Or.inr (Or.inr ⟨g.back u p, r, (hp.1 u p hpd).1,
        by rw [(hp.1 u p hpd).2.1]; exact hrd, by rw [(hp.1 u p hpd).2.1]; exact hrv⟩)
    · obtain ⟨hrback, hrreturn, _⟩ := hp.1 u r hrd
      rw [hrv] at hrback hrreturn
      have hnx : Near g (g.nbr v p) u := by
        apply (near_iff g _ _).2
        exact Or.inr (Or.inr ⟨g.back v p, g.back u r, (hp.1 v p hpd).1,
          by rw [(hp.1 v p hpd).2.1]; exact hrback,
          by rw [(hp.1 v p hpd).2.1]; exact hrreturn⟩)
      exact lift (safeNode_of_neighbour g hp huv.symm hpd rfl hxu hnx).symm
  · have hxv : g.nbr u p ≠ v := fun he => hp.2.1 _ q hqd (hqv.trans he.symm)
    exact lift (safeNode_of_neighbour g hp huv hpd rfl hxv
      ((near_iff g _ _).2 (Or.inr (Or.inl ⟨q, hqd, hqv⟩))))

/-- For valid ports `p` then `q` (`hpd`, `hqd`), the radius-2 view of agent `i` at time `t` reports the degree of the node two steps along from its position: `degAt (viewOf w t i) [p, q]` is `w.g.deg` of `w.g.nbr (w.g.nbr (st w t i).pos p) q`. -/
private theorem degAt_viewOf_two (w : CFInstance) (t : ℕ) (i : Fin w.k) (p q : ℕ)
    (hpd : p < w.g.deg (st w t i).pos) (hqd : q < w.g.deg (w.g.nbr (st w t i).pos p)) :
    degAt (viewOf w t i) [p, q] = w.g.deg (w.g.nbr (w.g.nbr (st w t i).pos p) q) := by
  simp [degAt, viewOf, viewAt, viewCore, axes_two_radius_2, CFVision.radius, CFGraph.walkEnd,
    hpd, hqd]

/-- For view walks `ws` and `wv` of length at most 2 (`hws`, `hwv`) ending at `y` and `v` respectively (`hys`, `hend`), the view link from `ws` by port `r` to `wv` holds exactly when `r` is a valid port at `y` (`r < w.g.deg y`) leading to `v` (`w.g.nbr y r = v`). -/
private theorem link_viewOf_to (w : CFInstance) (t : ℕ) (i : Fin w.k)
    {ws wv : List ℕ} {y v : Fin w.g.n} (hws : ws.length ≤ 2)
    (hys : w.g.endNode (st w t i).pos ws = some y) (hwv : wv.length ≤ 2)
    (hend : w.g.endNode (st w t i).pos wv = some v) (r : ℕ) :
    (viewOf w t i).link ws r wv = true ↔ r < w.g.deg y ∧ w.g.nbr y r = v := by
  rw [link_viewOf, hys, hend]
  simp [hws, hwv, eq_comm]

/-- For a view walk `wv` of length at most 2 ending at `v` (`hwv`, `hend`) and a valid first port `p` (`hpd`), `twoPath` from `p` towards `wv` succeeds exactly when there are ports `q` and `r`, valid at the successive neighbours, whose two-step walk from the neighbour of `(st w t i).pos` by `p` ends at `v`. -/
private theorem twoPath_viewOf_isSome (w : CFInstance) (t : ℕ) (i : Fin w.k)
    (wv : List ℕ) (v : Fin w.g.n) (hwv : wv.length ≤ 2)
    (hend : w.g.endNode (st w t i).pos wv = some v) (p : ℕ) (hpd : p < w.g.deg (st w t i).pos) :
    (twoPath (viewOf w t i) p wv).isSome = true ↔
      ∃ q r, q < w.g.deg (w.g.nbr (st w t i).pos p) ∧
        r < w.g.deg (w.g.nbr (w.g.nbr (st w t i).pos p) q) ∧
        w.g.nbr (w.g.nbr (w.g.nbr (st w t i).pos p) q) r = v := by
  have search (q : ℕ) (hqd : q < w.g.deg (w.g.nbr (st w t i).pos p)) :
      ((List.range (degAt (viewOf w t i) [p, q])).find?
        (fun r => (viewOf w t i).link [p, q] r wv)).isSome = true ↔
      ∃ r, r < w.g.deg (w.g.nbr (w.g.nbr (st w t i).pos p) q) ∧
        w.g.nbr (w.g.nbr (w.g.nbr (st w t i).pos p) q) r = v := by
    rw [List.find?_isSome, degAt_viewOf_two w t i p q hpd hqd]
    simp only [List.mem_range,
      link_viewOf_to w t i (by simp) (endNode_two _ _ p q hpd hqd) hwv hend, and_self_left]
  unfold twoPath
  rw [List.findSome?_isSome_iff, degAt_viewOf_one _ _ _ _ hpd]
  simp only [List.mem_range, Option.isSome_map]
  constructor
  · rintro ⟨q, hqd, hfound⟩
    obtain ⟨r, hrd, hrv⟩ := (search q hqd).1 hfound
    exact ⟨q, r, hqd, hrd, hrv⟩
  · rintro ⟨q, r, hqd, hrd, hrv⟩
    exact ⟨q, hqd, (search q hqd).2 ⟨r, hrd, hrv⟩⟩

/-- When `twoPath` from the valid port `p` (`hpd`) towards a view walk `wv` of length at most 2 ending at `v` (`hwv`, `hend`) returns `some ws`, then `ws` has length at most 2 and is a port walk from the neighbour of `(st w t i).pos` by `p` ending at `v`. -/
private theorem twoPath_viewOf_spec (w : CFInstance) (t : ℕ) (i : Fin w.k)
    (wv : List ℕ) (v : Fin w.g.n) (hwv : wv.length ≤ 2)
    (hend : w.g.endNode (st w t i).pos wv = some v) (p : ℕ) (hpd : p < w.g.deg (st w t i).pos)
    {ws : List ℕ} (hs : twoPath (viewOf w t i) p wv = some ws) :
    ws.length ≤ 2 ∧ w.g.endNode (w.g.nbr (st w t i).pos p) ws = some v := by
  unfold twoPath at hs
  rw [degAt_viewOf_one _ _ _ _ hpd, List.findSome?_eq_some_iff] at hs
  obtain ⟨pre, q, post, hsplit, hsome, _⟩ := hs
  have hqd : q < w.g.deg (w.g.nbr (st w t i).pos p) :=
    List.mem_range.1 (hsplit ▸ List.mem_append_right pre (List.mem_cons_self))
  obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.1 hsome
  have hlink := List.find?_some (p := fun r => (viewOf w t i).link [p, q] r wv) hr
  obtain ⟨hrd, hrv⟩ :=
    (link_viewOf_to w t i (by simp) (endNode_two _ _ p q hpd hqd) hwv hend r).1 hlink
  exact ⟨by simp, (endNode_two _ _ q r hqd hrd).trans (congrArg some hrv)⟩

/-- `safePort` reads `SafeNode` on the view of the run, for a walk `wv` of the view to `v`. -/
theorem safePort_viewOf_iff (w : CFInstance) (hp : w.g.PortsOk) (t : ℕ) (i : Fin w.k)
    (wv : List ℕ) (v : Fin w.g.n) (hwv : wv.length ≤ 2)
    (hend : w.g.endNode (st w t i).pos wv = some v) (p : ℕ) (hpd : p < w.g.deg (st w t i).pos) :
    safePort (viewOf w t i) wv p = true ↔
      SafeNode w.g (st w t i).pos v (w.g.nbr (st w t i).pos p) := by
  let u := (st w t i).pos
  let x := w.g.nbr u p
  change safePort (viewOf w t i) wv p = true ↔ SafeNode w.g u v x
  have hsame : (viewOf w t i).same [p] wv = true ↔ x = v := by
    rw [same_viewOf, endNode_one _ _ p hpd, hend]
    simp [hwv, x, u, eq_comm]
  have hadj (q : ℕ) : adjPort (viewOf w t i) [p] wv = some q ↔
      q < w.g.deg x ∧ w.g.nbr x q = v := by
    rw [adjPort_viewOf_eq_some w hp t i p hpd wv q, hend]
    simp [hwv, x, u, eq_comm]
  have hpriority (q : ℕ) (hqd : q < w.g.deg x) (hqv : w.g.nbr x q = v) :
      (∀ p' q', p' < w.g.deg u → w.g.nbr u p' = x →
        q' < w.g.deg x → w.g.nbr x q' = v → w.g.back u p' < q') ↔ w.g.back u p < q := by
    refine ⟨fun h => h p q hpd rfl hqd hqv, ?_⟩
    intro h p' q' hp' hpx hq' hqv'
    rwa [hp.2.2 u p' p hp' hpd hpx, hp.2.2 x q' q hq' hqd (hqv'.trans hqv.symm)]
  have hne : (!(viewOf w t i).same [p] wv) = true ↔ x ≠ v := by
    simpa using not_congr hsame
  unfold safePort SafeNode
  rw [Bool.and_eq_true, hne]
  cases ha : adjPort (viewOf w t i) [p] wv with
  | some q =>
      obtain ⟨hqd, hqv⟩ := (hadj q).1 ha
      rw [entAt_viewOf_one _ _ _ _ hpd, decide_eq_true_iff, hpriority q hqd hqv]
      have hnear : Near w.g x v := ⟨[q], by simp,
        (endNode_one _ _ q hqd).trans (congrArg some hqv)⟩
      have hx : ∃ p', p' < w.g.deg u ∧ w.g.nbr u p' = x := ⟨p, hpd, rfl⟩
      simp [hx, hnear, u]
  | none =>
      have hno (q : ℕ) (hqd : q < w.g.deg x) (hqv : w.g.nbr x q = v) : False := by
        rw [ha] at hadj
        have he := (hadj q).2 ⟨hqd, hqv⟩
        simp at he
      rw [twoPath_viewOf_isSome w t i wv v hwv hend p hpd]
      constructor
      · rintro ⟨hxv, q, r, hqd, hrd, hrv⟩
        exact ⟨⟨p, hpd, rfl⟩, hxv, (near_iff _ _ _).2 (Or.inr (Or.inr ⟨q, r, hqd, hrd, hrv⟩)),
          fun _ q _ _ hqd hqv => False.elim (hno q hqd hqv)⟩
      · rintro ⟨_, hxv, hnear, _⟩
        refine ⟨hxv, ?_⟩
        rcases (near_iff _ _ _).1 hnear with he | ⟨q, hqd, hqv⟩ | htwo
        · exact False.elim (hxv he)
        · exact False.elim (hno q hqd hqv)
        · exact htwo

/-- From a safe node, `walkFrom` gives a port walk of length at most 2 to `v`. -/
theorem walkFrom_viewOf (w : CFInstance) (hp : w.g.PortsOk) (t : ℕ) (i : Fin w.k)
    (wv : List ℕ) (v : Fin w.g.n) (hwv : wv.length ≤ 2)
    (hend : w.g.endNode (st w t i).pos wv = some v) (p : ℕ) (hpd : p < w.g.deg (st w t i).pos)
    (hs : SafeNode w.g (st w t i).pos v (w.g.nbr (st w t i).pos p)) :
    ∃ ws, walkFrom (viewOf w t i) p wv = some ws ∧ ws.length ≤ 2 ∧
      w.g.endNode (w.g.nbr (st w t i).pos p) ws = some v := by
  have hsafe := (safePort_viewOf_iff w hp t i wv v hwv hend p hpd).2 hs
  unfold safePort at hsafe
  rw [Bool.and_eq_true] at hsafe
  have hpath := hsafe.2
  unfold walkFrom
  cases ha : adjPort (viewOf w t i) [p] wv with
  | some q =>
      obtain ⟨hqd, _, hv⟩ := (adjPort_viewOf_eq_some w hp t i p hpd wv q).1 ha
      exact ⟨[q], rfl, by simp, (endNode_one _ _ q hqd).trans (hend.symm.trans hv).symm⟩
  | none =>
      simp only [ha] at hpath
      obtain ⟨ws, hws⟩ := Option.isSome_iff_exists.1 hpath
      exact ⟨ws, hws, twoPath_viewOf_spec w t i wv v hwv hend p hpd hws⟩

/-- Counts of two distinct values `a` and `b` (`hab`) in a list `l` of optional port walks add up to at most the length of `l`, since the positions counted for `a` and for `b` are disjoint. -/
private theorem sum_counts_le_length (l : List (Option (List ℕ))) {a b : Option (List ℕ)}
    (hab : a ≠ b) : l.count a + l.count b ≤ l.length := by
  induction l with
  | nil => simp
  | cons x l ih =>
      by_cases ha : x = a
      · subst x
        simp [hab] at *
        omega
      · by_cases hb : x = b
        · subst x
          simp [ha] at *
          omega
        · simp [ha, hb] at *
          omega

/-- **The majority**: a value seen at least three times among at most five observations. -/
theorem majority_eq (l : List (Option (List ℕ))) (a : List ℕ) (hl : l.length ≤ 5)
    (h : 3 ≤ l.count (some a)) : majority l = some a := by
  unfold majority
  have hfound : (l.find? (fun o => decide (3 ≤ l.count o))).isSome = true :=
    List.find?_isSome.2 ⟨some a, List.count_pos_iff.1 (by omega), decide_eq_true h⟩
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 hfound
  have htest := List.find?_some (p := fun o => decide (3 ≤ l.count o)) hb
  have hbc : 3 ≤ l.count b := of_decide_eq_true htest
  have he : b = some a := by
    by_contra hne
    have hsum := sum_counts_le_length l hne
    omega
  simp [hb, he]

end MobilityMatters.Survey.CollisionFreeExploration.TwoRadius2SafeSet

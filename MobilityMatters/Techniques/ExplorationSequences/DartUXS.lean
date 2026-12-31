module

public import MobilityMatters.Assemble.CollisionFree
public import MobilityMatters.Techniques.ExplorationSequences.PolynomialHitting

@[expose] public section

/-!
# Collision-free exploration: universal dart words of polynomial length

Hub task 410 (split), lemma file of the family `collision-free-exploration`, for the result row
`obligation_Das2025Collisionfree_two_presence_pebbles_bipartite_0` ([Das2025Collisionfree],
§2.3, Theorem 2.3, p. 30: "ExploreUniversal(n)", a universal exploration sequence of length
polynomial in `n`).

A **dart** of a port-labelled graph `g` is a pair `(v, e)`: a node and a current port. A
**letter** is `none` (*cross*: take the port `e` of `v`; the new current port is the port by
which the agent entered the other end, `g.back v e`, which an agent reads as `View.entry`) or
`some a` (*turn*: stay on `v`, the current port `e` becomes `(a + deg v - e) % deg v`).
Both letters fix the darts with `deg v ≤ e`. Each letter is an involution on the darts of a
graph with proper ports (`CFGraph.PortsOk`), so the universal-word theorem
`PolynomialHitting.exists_universal_word` (involutive step tables on a finite set) applies with
the darts `Fin n × Fin n` and the letters `Option (Fin n)`.

An agent can follow a word knowing only `n`, its degree and its entry port: a *cross* is one
move, a *turn* one round of staying.
-/

namespace MobilityMatters.Survey.CollisionFreeExploration.DartUXS

open MobilityMatters.Assemble.CollisionFree

/-- One letter on a dart: `none` crosses the edge of the current port, `some a` turns the
current port `e` to `(a + deg v - e) % deg v`; darts whose port is not a port of the node are
fixed. -/
def dartStep (g : CFGraph) : Option ℕ → Fin g.n × ℕ → Fin g.n × ℕ
  | none, x => if x.2 < g.deg x.1 then (g.nbr x.1 x.2, g.back x.1 x.2) else x
  | some a, x => if x.2 < g.deg x.1 then (x.1, (a + g.deg x.1 - x.2) % g.deg x.1) else x

/-- The dart reached from `x` after the letters of the word `ws`. -/
def dartWalk (g : CFGraph) : List (Option ℕ) → Fin g.n × ℕ → Fin g.n × ℕ
  | [], x => x
  | c :: cs, x => dartWalk g cs (dartStep g c x)

/-- Ports of a node lead injectively to the other nodes, so a node has fewer ports than the
graph has nodes. -/
theorem deg_lt (g : CFGraph) (hg : g.PortsOk) (v : Fin g.n) : g.deg v < g.n := by
  classical
  have h := Finset.card_le_card_of_injOn (s := Finset.range (g.deg v))
    (t := Finset.univ.erase v) (g.nbr v)
    (fun p hp => by
      simp only [Finset.coe_range, Set.mem_Iio] at hp
      simpa using hg.2.1 v p hp)
    (fun p hp q hq hpq => hg.2.2 v p q (by simpa using hp) (by simpa using hq) hpq)
  simp only [Finset.card_range, Finset.card_erase_of_mem (Finset.mem_univ v),
    Finset.card_univ, Fintype.card_fin] at h
  have := v.pos
  omega

/-- Turning twice by the same letter restores the port. -/
theorem turn_turn (a d e : ℕ) (he : e < d) : (a + d - (a + d - e) % d) % d = e := by
  have h := Nat.div_add_mod (a + d - e) d
  have hm := Nat.mod_lt (a + d - e) (show 0 < d by omega)
  have hle : (a + d - e) % d ≤ a + d - e := Nat.mod_le _ _
  have : a + d - (a + d - e) % d = e + d * ((a + d - e) / d) := by omega
  rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt he]

/-- The letter `(e + e') % d` turns the port `e` to `e'`. -/
theorem turn_to (d e e' : ℕ) (he : e < d) (he' : e' < d) :
    ((e + e') % d + d - e) % d = e' := by
  by_cases h : e + e' < d
  · rw [Nat.mod_eq_of_lt h]
    have : e + e' + d - e = e' + d := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt he']
  · have h1 : (e + e') % d = e + e' - d := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [h1]
    have : e + e' - d + d - e = e' := by omega
    rw [this, Nat.mod_eq_of_lt he']

/-- Each letter is an involution on all darts. -/
theorem dartStep_invol (g : CFGraph) (hg : g.PortsOk) (c : Option ℕ) :
    Function.Involutive (dartStep g c) := by
  intro x
  cases c with
  | none =>
    by_cases hx : x.2 < g.deg x.1
    · obtain ⟨h1, h2, h3⟩ := hg.1 x.1 x.2 hx
      simp only [dartStep, hx, ↓reduceIte, h1, h2, h3]
    · simp only [dartStep, hx, ↓reduceIte]
  | some a =>
    by_cases hx : x.2 < g.deg x.1
    · have hm : (a + g.deg x.1 - x.2) % g.deg x.1 < g.deg x.1 := Nat.mod_lt _ (by omega)
      simp only [dartStep, hx, ↓reduceIte, hm, turn_turn a _ _ hx]
    · simp only [dartStep, hx, ↓reduceIte]

/-- A letter on the darts `Fin n × Fin n`: the letter of `dartStep`, cut back (a dart whose
image port is not below `n` is fixed). -/
def stepV (g : CFGraph) (c : Option (Fin g.n)) (x : Fin g.n × Fin g.n) : Fin g.n × Fin g.n :=
  if h : (dartStep g (c.map Fin.val) (x.1, x.2.val)).2 < g.n then
    ((dartStep g (c.map Fin.val) (x.1, x.2.val)).1, ⟨_, h⟩)
  else x

/-- Every cut-back letter `stepV g c` is an involution on `Fin n × Fin n`, for a graph with proper ports (`g.PortsOk`). It lifts `dartStep_invol`: if the image port is below `n` the step is undone by the same letter, otherwise the dart is fixed. -/
theorem stepV_invol (g : CFGraph) (hg : g.PortsOk) (c : Option (Fin g.n)) :
    Function.Involutive (stepV g c) := by
  intro x
  have hi := dartStep_invol g hg (c.map Fin.val) (x.1, x.2.val)
  by_cases h : (dartStep g (c.map Fin.val) (x.1, x.2.val)).2 < g.n
  · have e1 : stepV g c x = ((dartStep g (c.map Fin.val) (x.1, x.2.val)).1, ⟨_, h⟩) := by
      simp only [stepV, h, ↓reduceDIte]
    rw [e1]
    have e2 : dartStep g (c.map Fin.val)
        ((dartStep g (c.map Fin.val) (x.1, x.2.val)).1,
          (dartStep g (c.map Fin.val) (x.1, x.2.val)).2) = (x.1, x.2.val) := hi
    have hx : (dartStep g (c.map Fin.val)
        ((dartStep g (c.map Fin.val) (x.1, x.2.val)).1,
          (dartStep g (c.map Fin.val) (x.1, x.2.val)).2)).2 < g.n := by
      rw [e2]; exact x.2.isLt
    unfold stepV
    simp only [hx, ↓reduceDIte]
    apply Prod.ext
    · simp only [e2]
    · apply Fin.ext; simp only [e2]
  · simp only [stepV, h, ↓reduceDIte]

/-- On a valid dart, `stepV` is `dartStep` and stays valid. -/
theorem stepV_spec (g : CFGraph) (hg : g.PortsOk) (c : Option (Fin g.n))
    (x : Fin g.n × Fin g.n) (hx : x.2.val < g.deg x.1) :
    dartStep g (c.map Fin.val) (x.1, x.2.val) = ((stepV g c x).1, (stepV g c x).2.val) ∧
      (stepV g c x).2.val < g.deg (stepV g c x).1 := by
  have hv : (dartStep g (c.map Fin.val) (x.1, x.2.val)).2 <
      g.deg (dartStep g (c.map Fin.val) (x.1, x.2.val)).1 := by
    cases c with
    | none => simp only [Option.map_none, dartStep, hx, ↓reduceIte]; exact (hg.1 _ _ hx).1
    | some a =>
      simp only [Option.map_some, dartStep, hx, ↓reduceIte]
      exact Nat.mod_lt _ (by omega)
  have h : (dartStep g (c.map Fin.val) (x.1, x.2.val)).2 < g.n :=
    lt_trans hv (deg_lt g hg _)
  simp only [stepV, h, ↓reduceDIte]
  exact ⟨trivial, hv⟩

/-- On a dart with a valid port (`x.2 < deg x.1`), the walk `dartWalk` of the word `cs` mapped through `Option.map Fin.val` equals, after forgetting the `Fin` structure of the port, the left fold of `stepV` over `cs` from `x`. Needs `g.PortsOk`. -/
theorem dartWalk_fold (g : CFGraph) (hg : g.PortsOk) (cs : List (Option (Fin g.n)))
    (x : Fin g.n × Fin g.n) (hx : x.2.val < g.deg x.1) :
    dartWalk g (cs.map (Option.map Fin.val)) (x.1, x.2.val) =
      ((cs.foldl (fun y c => stepV g c y) x).1, (cs.foldl (fun y c => stepV g c y) x).2.val) := by
  induction cs generalizing x with
  | nil => rfl
  | cons c cs ih =>
    obtain ⟨h1, h2⟩ := stepV_spec g hg c x hx
    simp only [List.map_cons, dartWalk, List.foldl_cons]
    rw [h1]
    exact ih _ h2

/-- Turning: for ports `e, e'` both below `deg v`, the letter `some ((e + e') % deg v)` sends the dart `(v, e)` to `(v, e')` under `stepV`. Needs `g.PortsOk` so that the ports fit in `Fin n`. -/
theorem stepV_turn (g : CFGraph) (hg : g.PortsOk) (v : Fin g.n) (e e' : ℕ)
    (he : e < g.deg v) (he' : e' < g.deg v) :
    stepV g (some ⟨(e + e') % g.deg v, lt_trans (Nat.mod_lt _ (by omega)) (deg_lt g hg v)⟩)
      (v, ⟨e, lt_trans he (deg_lt g hg v)⟩) = (v, ⟨e', lt_trans he' (deg_lt g hg v)⟩) := by
  have ht := turn_to (g.deg v) e e' he he'
  have h : (dartStep g (some ((e + e') % g.deg v)) (v, e)).2 < g.n := by
    simp only [dartStep, he, ↓reduceIte, ht]; exact lt_trans he' (deg_lt g hg v)
  simp only [stepV, Option.map_some, h, ↓reduceDIte]
  simp only [dartStep, he, ↓reduceIte, ht]

/-- Crossing: for a port `p < deg v`, the letter `none` sends the dart `(v, p)` under `stepV` to `(g.nbr v p, g.back v p)`: the agent moves to the neighbour and the current port becomes the port by which it entered. Needs `g.PortsOk`. -/
theorem stepV_cross (g : CFGraph) (hg : g.PortsOk) (v : Fin g.n) (p : ℕ)
    (hp : p < g.deg v) :
    stepV g none (v, ⟨p, lt_trans hp (deg_lt g hg v)⟩) =
      (g.nbr v p, ⟨g.back v p, lt_trans (hg.1 v p hp).1 (deg_lt g hg _)⟩) := by
  have h : (dartStep g none (v, p)).2 < g.n := by
    simp only [dartStep, hp, ↓reduceIte]; exact lt_trans (hg.1 v p hp).1 (deg_lt g hg _)
  simp only [stepV, Option.map_none, h, ↓reduceDIte]
  simp only [dartStep, hp, ↓reduceIte]

open PolynomialPotential in
/-- If the port walk `ps` from `v` (starting at port `i`) ends at `u` (with some port `j`), then for any valid ports `e < deg v` and `e' < deg u`, the dart `(u, e')` is reachable from `(v, e)` by a chain of `stepV` letters (`stepReach`). Each walk step is a turn to the port `p` followed by a cross. -/
theorem walk_reach (g : CFGraph) (hg : g.PortsOk) (ps : List ℕ) :
    ∀ (v : Fin g.n) (i : ℕ) (u : Fin g.n) (j : ℕ), g.walkEnd v i ps = some (u, j) →
      ∀ e (he : e < g.deg v) e' (he' : e' < g.deg u),
        stepReach (stepV g) (v, ⟨e, lt_trans he (deg_lt g hg v)⟩)
          (u, ⟨e', lt_trans he' (deg_lt g hg u)⟩) := by
  induction ps with
  | nil =>
    intro v i u j h e he e' he'
    simp only [CFGraph.walkEnd, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    exact Relation.ReflTransGen.single ⟨_, stepV_turn g hg v e e' he he'⟩
  | cons p ps ih =>
    intro v i u j h e he e' he'
    simp only [CFGraph.walkEnd] at h
    split_ifs at h with hp
    have h1 := ih _ _ u j h (g.back v p) (hg.1 v p hp).1 e' he'
    exact Relation.ReflTransGen.head ⟨_, stepV_turn g hg v e p he hp⟩
      (Relation.ReflTransGen.head ⟨_, stepV_cross g hg v p hp⟩ h1)

/-- If a port walk `ps` from `v` ends at a node `u ≠ v`, then `v` has at least one port, `0 < deg v`: an empty walk stays on `v`, and a non-empty one takes a port `p < deg v` first. -/
theorem walk_deg_pos (g : CFGraph) (ps : List ℕ) (v : Fin g.n) (i : ℕ) (u : Fin g.n) (j : ℕ)
    (h : g.walkEnd v i ps = some (u, j)) (huv : u ≠ v) : 0 < g.deg v := by
  cases ps with
  | nil =>
    simp only [CFGraph.walkEnd, Option.some.injEq, Prod.mk.injEq] at h
    exact absurd h.1.symm huv
  | cons p ps =>
    simp only [CFGraph.walkEnd] at h
    split_ifs at h with hp
    omega

/-- If the word `w` does not avoid `a` from `x` under the step function `step` (`¬ avoids step a t w x`), then some prefix of length `o ≤ t` of `List.ofFn w` takes `x` to `a` when folded with `step`. -/
theorem not_avoids_prefix' {V A : Type*} (step : A → V → V)
    (a : V) (t : ℕ) (w : Fin t → A) (x : V)
    (h : ¬ PolynomialHitting.avoids step a t w x) :
    ∃ o ≤ t, ((List.ofFn w).take o).foldl (fun y c => step c y) x = a := by
  classical
  induction t generalizing x with
  | zero =>
    have : x = a := by simpa [PolynomialHitting.avoids] using h
    exact ⟨0, by omega, by simpa using this⟩
  | succ t ih =>
    by_cases hx : x = a
    · exact ⟨0, by omega, by simpa using hx⟩
    · have hn : ¬ PolynomialHitting.avoids step a t (Fin.tail w) (step (w 0) x) := by
        simpa [PolynomialHitting.avoids, hx] using h
      obtain ⟨o, ho, he⟩ := ih (Fin.tail w) (step (w 0) x) hn
      refine ⟨o + 1, by omega, ?_⟩
      rw [List.ofFn_succ, List.take_succ_cons, List.foldl_cons]
      exact he

/-- Block length. -/
def blockB (n : ℕ) : ℕ := 3 * (n + 1) ^ 5
/-- Number of blocks. -/
def blockR (n : ℕ) : ℕ := 4 * (n + 1) ^ 5

/-- Block-length bound for the universal word: `2 · |Option (Fin n)| · (|Fin n × Fin n| - 1)^2 ≤ blockB n`, as rationals. This is the size hypothesis of `PolynomialHitting.exists_universal_word`, using `blockB n = 3 (n + 1)^5`. -/
theorem blockB_size (n : ℕ) :
    2 * (Fintype.card (Option (Fin n)) : ℚ) * (Fintype.card (Fin n × Fin n) - 1 : ℕ) ^ 2 ≤
      blockB n := by
  simp only [Fintype.card_option, Fintype.card_prod, Fintype.card_fin]
  have h1 : n * n - 1 ≤ (n + 1) ^ 2 := le_trans (Nat.sub_le _ _) (by nlinarith)
  have h2 : 2 * (n + 1) * (n * n - 1) ^ 2 ≤ blockB n := by
    calc 2 * (n + 1) * (n * n - 1) ^ 2 ≤ 2 * (n + 1) * ((n + 1) ^ 2) ^ 2 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h1 2)
      _ = 2 * (n + 1) ^ 5 := by ring
      _ ≤ blockB n := by unfold blockB; omega
  exact_mod_cast h2

/-- Index bound for the universal word: the number of triples (step table, start dart, target dart) is below `2 ^ blockR n`, where `blockR n = 4 (n + 1)^5`. This is the counting hypothesis of `PolynomialHitting.exists_universal_word`. -/
theorem blockR_index (n : ℕ) :
    Fintype.card ((Option (Fin n) → Fin n × Fin n → Fin n × Fin n) ×
      (Fin n × Fin n) × Fin n × Fin n) < 2 ^ blockR n := by
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_option, Fintype.card_fin]
  set N := n * n with hN
  have hc : (N ^ N) ^ (n + 1) * (N * N) = N ^ (N * (n + 1) + 2) := by
    rw [← pow_mul, pow_add, sq]
  rw [hc]
  have h1 : N ^ (N * (n + 1) + 2) ≤ 2 ^ (N * (N * (n + 1) + 2)) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left (Nat.lt_two_pow_self).le _
  have hN1 : N ≤ (n + 1) ^ 2 := by rw [hN]; nlinarith
  have h2 : N * (N * (n + 1) + 2) < blockR n := by
    have h3 : N * (n + 1) + 2 ≤ 3 * (n + 1) ^ 3 := by
      have : N * (n + 1) ≤ (n + 1) ^ 2 * (n + 1) := Nat.mul_le_mul_right _ hN1
      have : 1 ≤ (n + 1) ^ 3 := Nat.one_le_pow _ _ (by omega)
      nlinarith
    have h4 : N * (N * (n + 1) + 2) ≤ (n + 1) ^ 2 * (3 * (n + 1) ^ 3) :=
      Nat.mul_le_mul hN1 h3
    have h5 : (n + 1) ^ 2 * (3 * (n + 1) ^ 3) = 3 * (n + 1) ^ 5 := by ring
    have : 1 ≤ (n + 1) ^ 5 := Nat.one_le_pow _ _ (by omega)
    unfold blockR; omega
  exact lt_of_le_of_lt h1 (Nat.pow_lt_pow_right (by norm_num) h2)

/-- For each `n` there is a word `w` of length `blockB n * blockR n` over `Option (Fin n)` such that for every family of involutive step tables on `Fin n × Fin n`, and every pair of darts `x`, `a` with `a` reachable from `x` (`stepReach`), the word does not avoid `a` from `x`: its walk hits `a`. It is `PolynomialHitting.exists_universal_word` with the bounds `blockB_size` and `blockR_index`. -/
theorem exists_word (n : ℕ) :
    ∃ w : Fin (blockB n * blockR n) → Option (Fin n),
      ∀ step : Option (Fin n) → Fin n × Fin n → Fin n × Fin n,
      (∀ c, Function.Involutive (step c)) → ∀ a x,
      PolynomialPotential.stepReach step a x →
        ¬ PolynomialHitting.avoids step a (blockB n * blockR n) w x :=
  PolynomialHitting.exists_universal_word (blockB n) (blockR n)
    (by unfold blockB; positivity) (blockB_size n) (blockR_index n)

/-- The universal dart word for `n` nodes. -/
noncomputable def uxs (n : ℕ) : List (Option ℕ) :=
  (List.ofFn (Classical.choose (exists_word n))).map (Option.map Fin.val)

/-- **Universal dart words of polynomial length** ([Das2025Collisionfree] §2.3, p. 29:
"it is possible to compute a sequence of port numbers of length polynomial in n such that if
the agent follows this sequence of port numbers, then each node of any graph of size n can be
visited at least once"): one word for each `n`, of length `O((n + 1) ^ q)`, whose walk from the
dart `(v, 0)` of any connected graph with `n` nodes and proper ports passes through every node.
-/
theorem exists_dart_uxs : ∃ (W : ℕ → List (Option ℕ)) (c q : ℕ),
    (∀ n, (W n).length ≤ c * (n + 1) ^ q) ∧
    ∀ g : CFGraph, g.PortsOk → g.Connected → ∀ v u : Fin g.n,
      ∃ k ≤ (W g.n).length, (dartWalk g ((W g.n).take k) (v, 0)).1 = u := by
  refine ⟨uxs, 12, 10, fun n => ?_, ?_⟩
  · simp only [uxs, List.length_map, List.length_ofFn, blockB, blockR]
    exact le_of_eq (by ring)
  · intro g hg hc v u
    by_cases huv : u = v
    · exact ⟨0, Nat.zero_le _, by simp [dartWalk, huv]⟩
    obtain ⟨ps, hps⟩ := hc u v
    obtain ⟨qs, hqs⟩ := hc v u
    simp only [CFGraph.endNode, Option.map_eq_some_iff] at hps hqs
    obtain ⟨⟨v', j⟩, hps, hv'⟩ := hps
    obtain ⟨⟨u', j'⟩, hqs, hu'⟩ := hqs
    simp only at hv' hu'
    rw [hv'] at hps
    rw [hu'] at hqs
    have hu0 : 0 < g.deg u := walk_deg_pos g ps u 0 v j hps (Ne.symm huv)
    have hv0 : 0 < g.deg v := walk_deg_pos g qs v 0 u j' hqs huv
    have hr := walk_reach g hg ps u 0 v j hps 0 hu0 0 hv0
    let w := Classical.choose (exists_word g.n)
    have hw := Classical.choose_spec (exists_word g.n)
    have hn := hw (stepV g) (stepV_invol g hg) _ _ hr
    obtain ⟨o, ho, he⟩ := not_avoids_prefix' (stepV g) _ _ w _ hn
    refine ⟨o, ?_, ?_⟩
    · simpa [uxs, w] using ho
    · have hf := dartWalk_fold g hg ((List.ofFn w).take o)
        (v, ⟨0, lt_trans hv0 (deg_lt g hg v)⟩) hv0
      have ht : (uxs g.n).take o = ((List.ofFn w).take o).map (Option.map Fin.val) := by
        simp only [uxs, List.map_take, w]
      rw [ht]
      have := congrArg Prod.fst hf
      simp only at this
      rw [this, he]

/-- One letter keeps a valid dart valid, and flips the colour exactly when it is a cross. -/
theorem dartStep_valid (g : CFGraph) (hg : g.PortsOk) (c : Option ℕ) (x : Fin g.n × ℕ)
    (hx : x.2 < g.deg x.1) :
    (dartStep g c x).2 < g.deg (dartStep g c x).1 ∧
      (dartStep g c x).1 = (match c with | none => g.nbr x.1 x.2 | some _ => x.1) := by
  cases c with
  | none => simp only [dartStep, hx, ↓reduceIte]; exact ⟨(hg.1 _ _ hx).1, trivial⟩
  | some a =>
    simp only [dartStep, hx, ↓reduceIte]
    exact ⟨Nat.mod_lt _ (by omega), trivial⟩

/-- **Two walks of one word stay apart on a bipartite graph**: from two darts with valid ports
on nodes of different colours of a proper 2-colouring, the two walks of the same word are never
on one node (each letter moves both, or neither). -/
theorem dartWalk_apart (g : CFGraph) (hg : g.PortsOk) (col : Fin g.n → Bool)
    (hcol : ∀ v p, p < g.deg v → col (g.nbr v p) ≠ col v) (ws : List (Option ℕ))
    (x y : Fin g.n × ℕ) (hx : x.2 < g.deg x.1) (hy : y.2 < g.deg y.1)
    (hxy : col x.1 ≠ col y.1) (k : ℕ) :
    (dartWalk g (ws.take k) x).1 ≠ (dartWalk g (ws.take k) y).1 := by
  induction ws generalizing x y k with
  | nil =>
    intro h; exact hxy (by simp only [List.take_nil, dartWalk] at h; rw [h])
  | cons c cs ih =>
    cases k with
    | zero => intro h; exact hxy (by simp only [List.take_zero, dartWalk] at h; rw [h])
    | succ k =>
      simp only [List.take_succ_cons, dartWalk]
      obtain ⟨hx', ex⟩ := dartStep_valid g hg c x hx
      obtain ⟨hy', ey⟩ := dartStep_valid g hg c y hy
      apply ih _ _ hx' hy'
      rw [ex, ey]
      cases c with
      | none =>
        have h1 := hcol x.1 x.2 hx
        have h2 := hcol y.1 y.2 hy
        revert h1 h2 hxy
        cases col x.1 <;> cases col y.1 <;> cases col (g.nbr x.1 x.2) <;>
          cases col (g.nbr y.1 y.2) <;> simp
      | some a => exact hxy

end MobilityMatters.Survey.CollisionFreeExploration.DartUXS

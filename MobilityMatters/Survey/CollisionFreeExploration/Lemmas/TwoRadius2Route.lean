module

public import MobilityMatters.Survey.CollisionFreeExploration.Lemmas.TwoRadius2Algo

@[expose] public section

/-!
# Collision-free exploration with vision of radius 2: the single-agent route (hub task 495)

The route of `TwoRadius2Algo` (the universal dart words for `m = 0, …, N`, each from the port
`0`) as a walk of one agent: it visits every node of a connected graph with at most `N` nodes from
any start (`route_covers`, from `DartUXS.exists_dart_uxs`) and it is over after `fuel N` crosses
(`route_ends`).

| source | Lean name | status |
|---|---|---|
| [Das2025Collisionfree] §2.3 p. 29 / [Bhagat2025Deterministic] §2 EXP(n): the route visits every node | `route_covers` | PROVED (hub task 535) |
| the route is over after `fuel N` crosses | `route_ends` | PROVED (hub task 535) |

Proof (hub task 535): the potential `rPot` (letters left in the route) drops with every recursive
call of `nextCross`, so `nextCross` with the fuel `fuel N > rPot` does not depend on the fuel
(`nextCross_fuel`) and each cross lowers the potential (`nextCross_pot`, giving `route_ends`). The
letter-level route `letStep` (one letter of `DartUXS.dartStep` per step, a new segment from the
port `0`) follows `DartUXS.dartWalk` on each segment (`letStep_seg`) and is simulated by the
crosses of `routeNext` (`rrel_step`, `rrel_iter`); the segment `m = n` gives the visit by
`word_spec`.
-/

namespace MobilityMatters.Survey.CollisionFreeExploration.TwoRadius2Route

open MobilityMatters.Assemble.CollisionFree
open MobilityMatters.Survey.CollisionFreeExploration.TwoRadius2Algo

/-- One cross of the route: node, segment, letter, current port. -/
noncomputable def routeNext (g : CFGraph) (N : ℕ) (x : Fin g.n × ℕ × ℕ × ℕ) :
    Fin g.n × ℕ × ℕ × ℕ :=
  match nextCross N (g.deg x.1) (fuel N) x.2.1 x.2.2.1 x.2.2.2 with
  | some (p, m, k) => (g.nbr x.1 p, m, k, g.back x.1 p)
  | none => x

/-- The route after `s` crosses. -/
noncomputable def routeIter (g : CFGraph) (N s : ℕ) (x : Fin g.n × ℕ × ℕ × ℕ) :
    Fin g.n × ℕ × ℕ × ℕ :=
  (routeNext g N)^[s] x

/-! ## The potential: letters left in the route -/

/-- The letters (and segment ends) left in the route from segment `m`, letter `k`. -/
noncomputable def rPot (N m k : ℕ) : ℕ :=
  (∑ j ∈ Finset.Ico m (N + 1), ((word j).length + 1)) - min k (word m).length

/-- Advancing one letter inside a segment lowers the potential `rPot N m k`. The hypothesis `hm : m ≤ N` keeps segment `m` in the sum over `Finset.Ico m (N + 1)`, and `hk : k < (word m).length` ensures that `min k (word m).length` increases by one when `k` becomes `k + 1`, so the subtracted term grows by one while the sum is unchanged. -/
theorem rPot_succ_k (N m k : ℕ) (hm : m ≤ N) (hk : k < (word m).length) :
    rPot N m (k + 1) < rPot N m k := by
  unfold rPot
  rw [Finset.sum_eq_sum_Ico_succ_bot (show m < N + 1 by omega)]
  omega

/-- Moving to the next segment lowers the potential `rPot`. The hypothesis `hm : m ≤ N` keeps segment `m` in the sum over `Finset.Ico m (N + 1)`, and `hk : (word m).length ≤ k` says the letter index `k` is at or past the end of `word m`, so `min k (word m).length = (word m).length` and `rPot N m k` still counts the one step that ends segment `m`; `rPot N (m + 1) 0` drops that step and starts the next segment at letter `0`. -/
theorem rPot_next_seg (N m k : ℕ) (hm : m ≤ N) (hk : (word m).length ≤ k) :
    rPot N (m + 1) 0 < rPot N m k := by
  unfold rPot
  rw [Finset.sum_eq_sum_Ico_succ_bot (show m < N + 1 by omega)]
  omega

/-- The potential `rPot N m k` is always below `fuel N`, for any segment `m` and letter `k`. The sum defining `rPot` ranges over `Finset.Ico m (N + 1)`, a subset of `Finset.range (N + 1)`, and `fuel N` is that full sum plus one; subtracting `min k (word m).length` can only lower `rPot` further. -/
theorem rPot_lt_fuel (N m k : ℕ) : rPot N m k < fuel N := by
  have h : ∑ j ∈ Finset.Ico m (N + 1), ((word j).length + 1) ≤
      ∑ j ∈ Finset.range (N + 1), ((word j).length + 1) := by
    rw [Finset.range_eq_Ico]
    exact Finset.sum_le_sum_of_subset (Finset.Ico_subset_Ico (Nat.zero_le m) le_rfl)
  unfold rPot fuel
  omega

/-- A successful lookup `l[k]? = some c` in a list `l` implies the index is in range: `k < l.length`. Contrapositively, if `k ≥ l.length` then `l[k]?` is `none`. -/
theorem lt_of_getElem?_some {l : List (Option ℕ)} {k : ℕ} {c : Option ℕ} (h : l[k]? = some c) :
    k < l.length := by
  by_contra hk
  rw [List.getElem?_eq_none_iff.2 (by omega)] at h
  cases h

/-- Each cross lowers the potential. -/
theorem nextCross_pot (N d : ℕ) : ∀ (f m k e p m' k' : ℕ),
    nextCross N d f m k e = some (p, m', k') → rPot N m' k' < rPot N m k := by
  intro f
  induction f with
  | zero => intro m k e p m' k' h; simp [nextCross] at h
  | succ f ih =>
    intro m k e p m' k' h
    by_cases hm : N < m
    · simp [nextCross, hm] at h
    · simp only [nextCross, hm, ↓reduceIte] at h
      obtain hw | ⟨c, hw⟩ := Option.eq_none_or_eq_some ((word m)[k]?)
      · simp only [hw] at h
        exact lt_trans (ih _ _ _ _ _ _ h)
          (rPot_next_seg N m k (by omega) (List.getElem?_eq_none_iff.1 hw))
      · cases c with
        | none =>
          simp only [hw, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          exact rPot_succ_k N m k (by omega) (lt_of_getElem?_some hw)
        | some a =>
          simp only [hw] at h
          exact lt_trans (ih _ _ _ _ _ _ h) (rPot_succ_k N m k (by omega) (lt_of_getElem?_some hw))

/-- With more fuel than the potential, `nextCross` does not depend on the fuel. -/
theorem nextCross_fuel (N d : ℕ) : ∀ (f f' m k e : ℕ), rPot N m k < f → rPot N m k < f' →
    nextCross N d f m k e = nextCross N d f' m k e := by
  intro f
  induction f with
  | zero => intro f' m k e h _; omega
  | succ f ih =>
    intro f' m k e hf hf'
    cases f' with
    | zero => omega
    | succ f' =>
      by_cases hm : N < m
      · simp only [nextCross, hm, ↓reduceIte]
      · simp only [nextCross, hm, ↓reduceIte]
        obtain hw | ⟨c, hw⟩ := Option.eq_none_or_eq_some ((word m)[k]?)
        · simp only [hw]
          have h1 := rPot_next_seg N m k (by omega) (List.getElem?_eq_none_iff.1 hw)
          exact ih f' (m + 1) 0 0 (by omega) (by omega)
        · cases c with
          | none => simp only [hw]
          | some a =>
            simp only [hw]
            have h1 := rPot_succ_k N m k (by omega) (lt_of_getElem?_some hw)
            exact ih f' m (k + 1) _ (by omega) (by omega)

/-- When the letter index `k` is past the end of `word m`, the next cross from `(m, k, e)` is the next cross from the start of the next segment. The hypothesis `hm : m ≤ N` keeps segment `m` in range, and `hw : (word m)[k]? = none` says `k` is past the end of the word; the entry port `e` is discarded and the next segment starts at port `0`, with letter index `0`. The equality uses that `fuel N` exceeds the potential `rPot`, so the fuel does not affect `nextCross`. -/
theorem nc_seg (N d m k e : ℕ) (hm : m ≤ N) (hw : (word m)[k]? = none) :
    nextCross N d (fuel N) m k e = nextCross N d (fuel N) (m + 1) 0 0 := by
  have h1 := rPot_next_seg N m k hm (List.getElem?_eq_none_iff.1 hw)
  have h2 := rPot_lt_fuel N m k
  obtain ⟨f, hf⟩ : ∃ f, fuel N = f + 1 := ⟨fuel N - 1, by omega⟩
  calc nextCross N d (fuel N) m k e = nextCross N d (f + 1) m k e := by rw [hf]
    _ = nextCross N d f (m + 1) 0 0 := by
        simp only [nextCross, show ¬ N < m by omega, ↓reduceIte, hw]
    _ = nextCross N d (fuel N) (m + 1) 0 0 :=
        nextCross_fuel N d f (fuel N) (m + 1) 0 0 (by omega) (rPot_lt_fuel N (m + 1) 0)

/-- A turn letter moves to the next letter of the same segment without crossing. The hypothesis `hm : m ≤ N` keeps segment `m` in range, and `hw : (word m)[k]? = some (some a)` says the letter at `k` is the turn `a`; the next cross is computed from segment `m`, letter `k + 1`, and the turned entry port `(a + d - e) % d`, where `d` is the degree of the current node. -/
theorem nc_turn (N d m k e a : ℕ) (hm : m ≤ N) (hw : (word m)[k]? = some (some a)) :
    nextCross N d (fuel N) m k e = nextCross N d (fuel N) m (k + 1) ((a + d - e) % d) := by
  have h1 := rPot_succ_k N m k hm (lt_of_getElem?_some hw)
  have h2 := rPot_lt_fuel N m k
  obtain ⟨f, hf⟩ : ∃ f, fuel N = f + 1 := ⟨fuel N - 1, by omega⟩
  calc nextCross N d (fuel N) m k e = nextCross N d (f + 1) m k e := by rw [hf]
    _ = nextCross N d f m (k + 1) ((a + d - e) % d) := by
        simp only [nextCross, show ¬ N < m by omega, ↓reduceIte, hw]
    _ = nextCross N d (fuel N) m (k + 1) ((a + d - e) % d) :=
        nextCross_fuel N d f (fuel N) m (k + 1) _ (by omega) (rPot_lt_fuel N m (k + 1))

/-- A cross letter yields the cross to take. The hypothesis `hm : m ≤ N` keeps segment `m` in range, and `hw : (word m)[k]? = some none` says the letter at `k` is a cross; the result is `some (e, m, k + 1)`, i.e. take the current port `e`, stay in segment `m`, and advance to letter `k + 1`. -/
theorem nc_cross (N d m k e : ℕ) (hm : m ≤ N) (hw : (word m)[k]? = some none) :
    nextCross N d (fuel N) m k e = some (e, m, k + 1) := by
  have h2 := rPot_lt_fuel N m k
  obtain ⟨f, hf⟩ : ∃ f, fuel N = f + 1 := ⟨fuel N - 1, by omega⟩
  rw [hf]
  simp only [nextCross, show ¬ N < m by omega, ↓reduceIte, hw]

/-! ## The letter-level route -/

/-- One letter of the route on a dart (`DartUXS.dartStep`); a new segment starts from port `0`. -/
noncomputable def letStep (g : CFGraph) (N : ℕ) (y : (Fin g.n × ℕ) × ℕ × ℕ) :
    (Fin g.n × ℕ) × ℕ × ℕ :=
  if N < y.2.1 then y else
  match (word y.2.1)[y.2.2]? with
  | none => ((y.1.1, 0), y.2.1 + 1, 0)
  | some c => (DartUXS.dartStep g c y.1, y.2.1, y.2.2 + 1)

/-- Appending one letter to a dart word applies that letter last. The walk of `l ++ [c]` from the dart `x` is the walk of `l` from `x` followed by one `DartUXS.dartStep` with the letter `c`. -/
theorem dartWalk_append (g : CFGraph) (l : List (Option ℕ)) (c : Option ℕ) (x : Fin g.n × ℕ) :
    DartUXS.dartWalk g (l ++ [c]) x = DartUXS.dartStep g c (DartUXS.dartWalk g l x) := by
  induction l generalizing x with
  | nil => rfl
  | cons b l ih => exact ih (DartUXS.dartStep g b x)

/-- Iterating `letStep` inside one segment tracks `DartUXS.dartWalk`. If `hm : m ≤ N` and `k ≤ (word m).length`, then `k` iterates of `letStep g N` from the start of segment `m`, the dart `x` at letter `0`, end at `(DartUXS.dartWalk g ((word m).take k) x, m, k)`: the dart is the walk of the first `k` letters of `word m`, still in segment `m` at letter `k`. -/
theorem letStep_seg (g : CFGraph) (N m : ℕ) (hm : m ≤ N) (x : Fin g.n × ℕ) :
    ∀ k ≤ (word m).length,
      (letStep g N)^[k] (x, m, 0) = (DartUXS.dartWalk g ((word m).take k) x, m, k) := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro hk
    rw [Function.iterate_succ_apply', ih (by omega)]
    obtain ⟨c, hw⟩ : ∃ c, (word m)[k]? = some c := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    rw [List.take_add_one, hw, Option.toList_some, dartWalk_append]
    simp only [letStep, show ¬ N < m by omega, ↓reduceIte, hw]

/-- One step past the end of a segment starts the next segment. If `hm : m ≤ N`, then `(word m).length + 1` iterates of `letStep g N` from `(x, m, 0)` end at `((y, 0), m + 1, 0)` for some node `y`: the final step reads past the end of `word m` and resets the port to `0`, the segment becomes `m + 1`, and the letter index resets to `0`. -/
theorem letStep_seg_end (g : CFGraph) (N m : ℕ) (hm : m ≤ N) (x : Fin g.n × ℕ) :
    ∃ y, (letStep g N)^[(word m).length + 1] (x, m, 0) = ((y, 0), m + 1, 0) := by
  refine ⟨(DartUXS.dartWalk g ((word m).take (word m).length) x).1, ?_⟩
  rw [Function.iterate_succ_apply', letStep_seg g N m hm x _ le_rfl]
  have hw : (word m)[(word m).length]? = none := List.getElem?_eq_none_iff.2 le_rfl
  simp only [letStep, show ¬ N < m by omega, ↓reduceIte, hw]

/-- The letter at which segment `m` starts. -/
noncomputable def segStart (m : ℕ) : ℕ := ∑ j ∈ Finset.range m, ((word j).length + 1)

/-- The start of segment `m` is reached after `segStart m` letter steps. If `m ≤ N + 1`, then `segStart m` iterates of `letStep g N` from the initial state `((v, 0), 0, 0)` end at `((y, 0), m, 0)` for some node `y`: segment `m`, letter `0`, port `0`. The offset `segStart m` is the total number of letter steps in the earlier segments, each contributing `(word j).length + 1`. -/
theorem letStep_start (g : CFGraph) (N : ℕ) (v : Fin g.n) :
    ∀ m ≤ N + 1, ∃ y, (letStep g N)^[segStart m] ((v, 0), 0, 0) = ((y, 0), m, 0) := by
  intro m
  induction m with
  | zero => intro _; refine ⟨v, ?_⟩; simp [segStart]
  | succ m ih =>
    intro hm
    obtain ⟨y, hy⟩ := ih (by omega)
    obtain ⟨z, hz⟩ := letStep_seg_end g N m (by omega) (y, 0)
    refine ⟨z, ?_⟩
    have hs : segStart (m + 1) = ((word m).length + 1) + segStart m := by
      unfold segStart
      rw [Finset.sum_range_succ]
      omega
    rw [hs, Function.iterate_add_apply, hy, hz]

/-! ## The crosses simulate the letters -/

/-- A route state and a letter state agree: same node, a valid port, the same next cross. -/
abbrev RRel (g : CFGraph) (N : ℕ) (r : Fin g.n × ℕ × ℕ × ℕ) (y : (Fin g.n × ℕ) × ℕ × ℕ) :
    Prop :=
  r.1 = y.1.1 ∧ y.1.2 < g.deg y.1.1 ∧
    nextCross N (g.deg r.1) (fuel N) r.2.1 r.2.2.1 r.2.2.2 =
      nextCross N (g.deg y.1.1) (fuel N) y.2.1 y.2.2 y.1.2

/-- One letter step preserves the relation `RRel` between a route state `r` and a letter state `y`, possibly with one cross of the route. Given `hg : g.PortsOk`, `hdeg : ∀ x, 0 < g.deg x`, and `h : RRel g N r y` (same node, `y`'s port below the degree, and the two `nextCross` calls agree), either `letStep g N y` is related to the unchanged route state `r` (a turn, a move to the next segment, or the route already past segment `N`), or the letter is a cross and `routeNext g N r` — one cross of the route — is related to `letStep g N y`. -/
theorem rrel_step (g : CFGraph) (hg : g.PortsOk) (N : ℕ) (hdeg : ∀ x, 0 < g.deg x)
    (r : Fin g.n × ℕ × ℕ × ℕ) (y : (Fin g.n × ℕ) × ℕ × ℕ) (h : RRel g N r y) :
    RRel g N r (letStep g N y) ∨ RRel g N (routeNext g N r) (letStep g N y) := by
  obtain ⟨rv, rm, rk, re⟩ := r
  obtain ⟨⟨yv, ye⟩, ym, yk⟩ := y
  obtain ⟨hv, hval, hnc⟩ := h
  have hv' : rv = yv := hv
  have hval' : ye < g.deg yv := hval
  have hnc' : nextCross N (g.deg rv) (fuel N) rm rk re =
      nextCross N (g.deg yv) (fuel N) ym yk ye := hnc
  clear hv hval hnc
  subst yv
  by_cases hm : N < ym
  · left
    have hl : letStep g N ((rv, ye), ym, yk) = ((rv, ye), ym, yk) := by
      simp only [letStep, hm, ↓reduceIte]
    rw [hl]
    exact ⟨rfl, hval', hnc'⟩
  · obtain hw | ⟨c, hw⟩ := Option.eq_none_or_eq_some ((word ym)[yk]?)
    · left
      have hl : letStep g N ((rv, ye), ym, yk) = ((rv, 0), ym + 1, 0) := by
        simp only [letStep, hm, ↓reduceIte, hw]
      rw [hl]
      exact ⟨rfl, hdeg rv, hnc'.trans (nc_seg N (g.deg rv) ym yk ye (by omega) hw)⟩
    · cases c with
      | none =>
        right
        have hl : letStep g N ((rv, ye), ym, yk) =
            ((g.nbr rv ye, g.back rv ye), ym, yk + 1) := by
          simp only [letStep, hm, ↓reduceIte, hw, DartUXS.dartStep, hval']
        have hr : routeNext g N (rv, rm, rk, re) = (g.nbr rv ye, ym, yk + 1, g.back rv ye) := by
          simp only [routeNext, hnc', nc_cross N (g.deg rv) ym yk ye (by omega) hw]
        rw [hl, hr]
        exact ⟨rfl, (hg.1 rv ye hval').1, rfl⟩
      | some a =>
        left
        have hl : letStep g N ((rv, ye), ym, yk) =
            ((rv, (a + g.deg rv - ye) % g.deg rv), ym, yk + 1) := by
          simp only [letStep, hm, ↓reduceIte, hw, DartUXS.dartStep, hval']
        rw [hl]
        exact ⟨rfl, Nat.mod_lt _ (hdeg rv),
          hnc'.trans (nc_turn N (g.deg rv) ym yk ye a (by omega) hw)⟩

theorem rrel_iter (g : CFGraph) (hg : g.PortsOk) (N : ℕ) (hdeg : ∀ x, 0 < g.deg x)
    (v : Fin g.n) : ∀ j, ∃ s ≤ j,
      RRel g N (routeIter g N s (v, 0, 0, 0)) ((letStep g N)^[j] ((v, 0), 0, 0)) := by
  intro j
  induction j with
  | zero => exact ⟨0, le_rfl, rfl, hdeg v, rfl⟩
  | succ j ih =>
    obtain ⟨s, hs, h⟩ := ih
    rw [Function.iterate_succ_apply']
    rcases rrel_step g hg N hdeg _ _ h with h' | h'
    · exact ⟨s, by omega, h'⟩
    · refine ⟨s + 1, by omega, ?_⟩
      unfold routeIter at h' ⊢
      rw [Function.iterate_succ_apply']
      exact h'

theorem deg_pos (g : CFGraph) (hc : g.Connected) (x y : Fin g.n) (hxy : x ≠ y) :
    0 < g.deg x := by
  obtain ⟨w, hw⟩ := hc x y
  cases w with
  | nil => exact absurd (Option.some.inj (show some x = some y from hw)) hxy
  | cons p ps =>
    by_contra h0
    have hp : ¬ p < g.deg x := by omega
    simp [CFGraph.endNode, CFGraph.walkEnd, hp] at hw

/-- **The route visits every node** of a connected graph with at most `N` nodes, from any start,
within `fuel N` crosses. -/
theorem route_covers (g : CFGraph) (hg : g.PortsOk) (hc : g.Connected) (N : ℕ) (hN : g.n ≤ N)
    (v u : Fin g.n) : ∃ s ≤ fuel N, (routeIter g N s (v, 0, 0, 0)).1 = u := by
  by_cases huv : u = v
  · exact ⟨0, Nat.zero_le _, by subst huv; rfl⟩
  have hdeg : ∀ x : Fin g.n, 0 < g.deg x := by
    intro x
    by_cases hx : x = u
    · subst hx; exact deg_pos g hc x v huv
    · exact deg_pos g hc x u hx
  obtain ⟨c, q, -, hw⟩ := word_spec
  obtain ⟨y, hy⟩ := letStep_start g N v g.n (by omega)
  obtain ⟨k, hk, hku⟩ := hw g hg hc y u
  obtain ⟨s, hs, hrel⟩ := rrel_iter g hg N hdeg v (k + segStart g.n)
  rw [Function.iterate_add_apply, hy, letStep_seg g N g.n hN (y, 0) k hk] at hrel
  have h1 : segStart (g.n + 1) ≤ segStart (N + 1) := by
    unfold segStart
    have hsub : Finset.range (g.n + 1) ⊆ Finset.range (N + 1) := by
      intro j hj
      simp only [Finset.mem_range] at hj ⊢
      omega
    exact Finset.sum_le_sum_of_subset hsub
  have h2 : segStart (g.n + 1) = segStart g.n + ((word g.n).length + 1) := by
    unfold segStart
    rw [Finset.sum_range_succ]
  have h3 : fuel N = segStart (N + 1) + 1 := rfl
  refine ⟨s, by omega, ?_⟩
  exact hrel.1.trans hku

/-- The next cross of a route state. -/
noncomputable abbrev rNC (g : CFGraph) (N : ℕ) (r : Fin g.n × ℕ × ℕ × ℕ) : Option (ℕ × ℕ × ℕ) :=
  nextCross N (g.deg r.1) (fuel N) r.2.1 r.2.2.1 r.2.2.2

theorem route_pot (g : CFGraph) (N : ℕ) (v : Fin g.n) : ∀ s,
    rNC g N (routeIter g N s (v, 0, 0, 0)) = none ∨
      rPot N (routeIter g N s (v, 0, 0, 0)).2.1 (routeIter g N s (v, 0, 0, 0)).2.2.1 + s
        < fuel N := by
  intro s
  induction s with
  | zero =>
    right
    have := rPot_lt_fuel N 0 0
    show rPot N 0 0 + 0 < fuel N
    omega
  | succ s ih =>
    have hit : routeIter g N (s + 1) (v, 0, 0, 0) =
        routeNext g N (routeIter g N s (v, 0, 0, 0)) :=
      Function.iterate_succ_apply' _ _ _
    rw [hit]
    generalize routeIter g N s (v, 0, 0, 0) = r at ih ⊢
    obtain ⟨rv, rm, rk, re⟩ := r
    rcases hnc : nextCross N (g.deg rv) (fuel N) rm rk re with _ | ⟨p, m', k'⟩
    · left
      have : routeNext g N (rv, rm, rk, re) = (rv, rm, rk, re) := by
        simp only [routeNext, hnc]
      rw [this]
      exact hnc
    · right
      have : routeNext g N (rv, rm, rk, re) = (g.nbr rv p, m', k', g.back rv p) := by
        simp only [routeNext, hnc]
      rw [this]
      have h1 := nextCross_pot N (g.deg rv) (fuel N) rm rk re p m' k' hnc
      rcases ih with ih | ih
      · have h0 : nextCross N (g.deg rv) (fuel N) rm rk re = none := ih
        rw [h0] at hnc
        cases hnc
      · have h0 : rPot N rm rk + s < fuel N := ih
        show rPot N m' k' + (s + 1) < fuel N
        omega

/-- **The route is over after `fuel N` crosses.** -/
theorem route_ends (g : CFGraph) (N : ℕ) (v : Fin g.n) :
    nextCross N (g.deg (routeIter g N (fuel N) (v, 0, 0, 0)).1) (fuel N)
      (routeIter g N (fuel N) (v, 0, 0, 0)).2.1 (routeIter g N (fuel N) (v, 0, 0, 0)).2.2.1
      (routeIter g N (fuel N) (v, 0, 0, 0)).2.2.2 = none := by
  rcases route_pot g N v (fuel N) with h | h
  · exact h
  · omega

end MobilityMatters.Survey.CollisionFreeExploration.TwoRadius2Route

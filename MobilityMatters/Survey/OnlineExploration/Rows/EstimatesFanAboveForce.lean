module

public import MobilityMatters.Survey.OnlineExploration.Rows.EstimatesGames

@[expose] public section

/-!
# Online exploration, variant `estimates`: ratio `2` from `ϑ = 1827/500` on, by an adversary that answers inside the intervals

Hub task #8113 (continues `EstimatesFanAboveInsideWeights`, #8090, and `EstimatesUpper`, #7488), on row E2,
`obligation_lb_Gehnen2025Graph_estimates_0`: no algorithm has a competitive ratio below `min(ϑ, 2)` ([Gehnen2025Graph],
Theorem 3, p. 7, and Remark 4, p. 9; `ϑ` is the paper's `α`; the problem is Definition 2, p. 3).

**Result.**  No algorithm has a ratio below `2` if `ϑ ≥ 1827/500 = 3.654` (`fanAboveForce_ratio`).  Before, this was known for
`ϑ ≥ 941/251 = 3.7490…` (`EstimatesUpper.ratio_ge_upperI`).  **This is item (1) of the task**: other instances, not ladders,
that force the ratio `2` on every rule for some `ϑ < 941/251`, here for every `ϑ` of `[1827/500, 941/251)`.

**Row E2 is not proved here, and not refuted**: it stays open for `5/3 < ϑ < 1827/500`.

## The idea

In the finite games so far (`EstimatesLowerTwo.Game`, `EstimatesMiddle.Compact`) the adversary answers only with the two ends
`ℓ` and `ϑ ℓ` of an interval.  That is a loss.  For a fixed order of first visits, the travelled weight is a sum of least weights
of known ways, so it is concave in the weights, and minus twice the offline optimum is convex; the difference is neither, and the
best answer can lie strictly inside the interval.

The game is one complete graph with seven nodes.  The adversary fixes the weights at a node when the robot first visits
it, as a function of the order of the first visits, and now takes any weight of the interval.  In the game below sixteen
weights lie inside an interval; all other answers are ends.

`FanAboveForceGame` holds such a game: one byte per answer, the place of the weight in a list; a weight outside its interval is
moved to the nearer end (`fanAboveForceClamp`), so the bounds of the interval hold by definition and need no check.
`FanAboveForceGame.check` goes through all 720 orders of first visits, as `Compact.check` does, and `ratio_ge_of_check` turns a
successful check into a bound for walks of any length and all algorithms.  The parts of `Compact` that do not depend on its table of
answers are used from there (`rnk`, `after`, `cost`, `Entry`, `Const`, `ps`, `upd`, `start`, the packed numbers); the others are stated
for `Compact` only, and are proved here for the wider games by the same steps.

## By computation (no theorem rests on the search)

*Kernel:* `fanAboveForceGame_valid` and `fanAboveForceGame_check` are evaluated by the kernel (`decide +kernel`); the whole file takes
about 15 CPU-seconds.

*Search* (own C++ program, about 1100 CPU-seconds, local, so its values are NOT upper limits): all weights of all answers and the lower
ends vary at once, by gradient steps on a smoothed minimum over the orders.  Ratios found with seven nodes:

| `ϑ` | `3.2` | `3.3` | `3.4` | `3.5` | `3.6` | `3.654` | `3.7` |
|---|---|---|---|---|---|---|---|
| any weights | `1.9091` | `1.9303` | `1.9506` | `1.9701` | `1.9908` | `2.0001` | `2.0064` |
| the two ends only, earlier files | `1.9103` | `1.9289` | `1.9480` | `1.9644` | `1.9795` | `1.9873` (`3.65`) | `1.9938` |

At `3.6` three of four series of restarts ended at the same value `1.9908` (the fourth at `1.9897`), so seven nodes seem to stop near `ϑ = 3.6535`.  Eight nodes at
`3.6`, from the game with one inner node doubled (twelve runs that were started correctly), gave at most `1.9905`.  The game behind
`ratio_ge_upperI` has no slack to speak of with its own answers: its ratio at `941/251` is `2.00002`.

## Status

| source | Lean | status |
|---|---|---|
| (none) a weight moved into the interval | `fanAboveForce_clamp_mem` | PROVED (hypothesis: `l ≤ h`) |
| (none) the games, their weights, the table of lower bounds, the check | `FanAboveForceGame`, `.wt`, `.Wins`, `.check` | DEFINED |
| (none) a table of lower bounds suffices for walks of any length | `FanAboveForceGame.ratio_ge` | PROVED (hypotheses: `Valid p q`; `0 < q`, `0 < Q`; `Wins` from the start with travelled weight `0` there; the algorithm explores every instance; `1 ≤ θ`, `p / q ≤ θ`) |
| (none) the check gives the ratio `P / Q` | `FanAboveForceGame.ratio_ge_of_check` | PROVED (hypotheses: `Valid p q`; `0 < q`, `0 < Q`; the check succeeds; the algorithm explores every instance; `1 ≤ θ`, `p / q ≤ θ`) |
| (none) the game at `1827/500` | `fanAboveForceGame_valid`, `fanAboveForceGame_check` | PROVED (by the kernel; no hypotheses) |
| [Gehnen2025Graph] Thm 3 p. 7, Remark 4 p. 9 for `ϑ ≥ 1827/500` only | `fanAboveForce_ratio` | PROVED (hypotheses: the algorithm explores every instance; `1827/500 ≤ θ`) |
| (none) item (1): ratio `min(ϑ, 2)` at some `ϑ` with `2 < ϑ < 941/251` | `fanAboveForce_below` | PROVED (no hypotheses) |
| [Gehnen2025Graph] Thm 3 p. 7 with `2 min(1, ϑ / 3.654)` for `min(ϑ, 2)` | `fanAboveForce_lower` | PROVED (hypothesis: `1 ≤ θ`) |
| [Gehnen2025Graph] Thm 3 p. 7, Remark 4 p. 9 for `ϑ ≤ 5/3` or `ϑ ≥ 1827/500` only | `fanAboveForce_needsAt` | PROVED (the bound of the row on a smaller domain) |
| (none) item (2): rungs that grow by a factor `1 < q < 49/20` with `2q(q + 1)/(q + 2) ≤ ϑ` | none | OPEN, not attempted |
| [Gehnen2025Graph] Thm 3 p. 7, Remark 4 p. 9 for all `ϑ ≥ 1` (row E2) | none | STATED ONLY: open for `5/3 < ϑ < 1827/500` |

The other theorems are steps of these proofs, PROVED with the hypotheses in their statements.

## What is not covered

1. Row E2 for `5/3 < ϑ < 1827/500`: neither a proof nor an algorithm with a ratio below `min(ϑ, 2)` on all instances.
2. Item (2) of the task, ladders with rungs that grow by a factor `q` other than `2`, among them `1 < q < 49/20` with
   `2q(q + 1)/(q + 2) ≤ ϑ`: not attempted.
3. That `1827/500` is best possible for seven nodes, or that eight nodes do not help: the search only suggests it.
4. A family with a growing number of nodes: the instances are all on one graph with seven nodes, one for each algorithm and `ϑ`.
5. A comparison in Lean of `fanAboveForce_lower` with `EstimatesGames.gamesBound` below `1827/500`; the better games of the table for
   `3.3 ≤ ϑ ≤ 3.6` are not turned into theorems.
6. Randomised algorithms.
-/

namespace MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanAboveForce

open MobilityMatters.Formalization
open MobilityMatters.Assemble.WeightEstimates
open MobilityMatters.Survey.OnlineExploration.EstimatesLowerTwo
open MobilityMatters.Survey.OnlineExploration.EstimatesMiddle
open MobilityMatters.Survey.OnlineExploration.EstimatesMiddle.Compact (rnk after after_append cost Entry Const ps upd upd_spec
  ps_data start)
open MobilityMatters.Survey.OnlineExploration.EstimatesGames (GamesLower)

/-! ## A game whose adversary may answer inside the intervals -/

/-- The entry `i` of a table of 8-bit numbers packed into one natural number. -/
def fanAboveForceByte (v i : ℕ) : ℕ := Nat.mod (Nat.shiftRight v (Nat.mul 8 i)) 256

/-- The number `a`, moved into the interval from `l` to `h`. -/
def fanAboveForceClamp (l h a : ℕ) : ℕ := bif Nat.ble a l then l else bif Nat.ble h a then h else a

theorem fanAboveForce_clamp_mem {l h : ℕ} (hl : l ≤ h) (a : ℕ) :
    l ≤ fanAboveForceClamp l h a ∧ fanAboveForceClamp l h a ≤ h := by
  unfold fanAboveForceClamp
  rcases e1 : Nat.ble a l with _ | _
  · rcases e2 : Nat.ble h a with _ | _
    · have h1 : ¬ a ≤ l := fun h => by rw [Nat.ble_eq_true_of_le h] at e1; simp at e1
      have h2 : ¬ h ≤ a := fun h => by rw [Nat.ble_eq_true_of_le h] at e2; simp at e2
      simp only [Bool.cond_false]; omega
    · simp only [Bool.cond_false, Bool.cond_true]; exact ⟨hl, le_rfl⟩
  · simp only [Bool.cond_true]; exact ⟨le_rfl, hl⟩

/-- **A game with any weights in the intervals**: the graph, the ends `lo`, `hi` and the offline walks are those of
`Game`; `Game.tab` is not used.  Orders of first visits are numbered as in `Compact`.  `ans` holds `n` bytes per order,
at the number plus `off l` when `l` nodes are unvisited: the byte `y` is the place in the packed list `pal` of the weight
of the edge from the newest node to the unvisited node `y`; a weight outside the interval of the edge is moved to the
nearer end.  `pick` holds 8 bits per complete order: the offline walk used there.  `Compact` allows the two ends only. -/
structure FanAboveForceGame extends Game where
  off : List ℕ
  pal : ℕ
  ans : ℕ
  pick : ℕ

namespace FanAboveForceGame

variable (F : FanAboveForceGame)

/-- The adversary's answers for the order with number `r` and `l` unvisited nodes. -/
def mask (l r : ℕ) : ℕ :=
  Nat.mod (Nat.shiftRight F.ans (Nat.mul (Nat.mul 8 F.n) (Nat.add (F.off.getD l 0) r))) (Nat.pow 2 (Nat.mul 8 F.n))

/-- The place in `pal` of the weight of the edge `{x, y}` when the nodes are first visited in the order `o`, starting
with the unvisited nodes `u` and the number `r`: the answer at the first visited end node. -/
def hit : List ℕ → ℕ → List ℕ → ℕ → ℕ → ℕ
  | _, _, [], _, _ => 0
  | u, r, a :: o, x, y =>
    if a = x then fanAboveForceByte (F.mask (rem a u).length (rnk u r a)) y
    else if a = y then fanAboveForceByte (F.mask (rem a u).length (rnk u r a)) x
    else hit (rem a u) (rnk u r a) o x y

/-- **The weights** when the nodes are first visited in the order `o`. -/
def wt (o : List ℕ) (x y : ℕ) : ℕ :=
  fanAboveForceClamp (F.low x y) (F.high x y) (get F.pal (F.hit (List.range F.n) 0 o x y))

variable {F}

theorem hit_symm (x y : ℕ) : ∀ (o u : List ℕ) (r : ℕ), F.hit u r o x y = F.hit u r o y x
  | [], _, _ => rfl
  | a :: o, u, r => by
    simp only [hit]
    rw [hit_symm x y o]
    split_ifs with h1 h2 <;> first | rfl | (subst h1; subst h2; rfl)

theorem hit_append (x y : ℕ) (l : List ℕ) : ∀ (o u : List ℕ) (r : ℕ), x ∈ o ∨ y ∈ o →
    F.hit u r (o ++ l) x y = F.hit u r o x y
  | [], _, _, h => by simp at h
  | a :: o, u, r, h => by
    simp only [List.cons_append, hit]
    split_ifs with h1 h2
    · rfl
    · rfl
    · refine hit_append x y l o _ _ ?_
      simp only [List.mem_cons] at h
      rcases h with (h | h) | (h | h)
      · exact absurd h.symm h1
      · exact Or.inl h
      · exact absurd h.symm h2
      · exact Or.inr h

theorem hit_new (x y : ℕ) : ∀ (o u : List ℕ) (r : ℕ), x ∉ o → y ∉ o →
    F.hit u r (o ++ [x]) x y =
      fanAboveForceByte (F.mask (rem x (after u r o).1).length (rnk (after u r o).1 (after u r o).2 x)) y
  | [], u, r, _, _ => by simp [hit, after]
  | a :: o, u, r, hx, hy => by
    simp only [List.mem_cons, not_or] at hx hy
    simp only [List.cons_append, hit, after]
    rw [ite_eq_right (Ne.symm hx.1), ite_eq_right (Ne.symm hy.1), hit_new x y o _ _ hx.2 hy.2]

theorem wt_append (o l : List ℕ) (x y : ℕ) (h : x ∈ o ∨ y ∈ o) :
    F.wt (o ++ l) x y = F.wt o x y := by
  unfold wt; rw [hit_append x y l o _ 0 h]

theorem wt_symm {p q : ℕ} (hV : F.Valid p q) (o : List ℕ) (x y : Fin F.n) :
    F.wt o x y = F.wt o y x := by
  unfold wt; rw [hit_symm, (hV.2.1 x y).1, (hV.2.1 x y).2.1]

/-! ## Soundness of a table of lower bounds -/

/-- `g` is consistent with every move between visited nodes. -/
def Closed (F : FanAboveForceGame) (o : List ℕ) (g : ℕ → ℕ) : Prop :=
  ∀ p ∈ o, ∀ q ∈ o, p ≠ q → g q ≤ g p + F.wt o p q

/-- **The adversary keeps the ratio `P / Q`** after the first visits `o`, when `g` bounds the
travelled weight at each visited node from below. -/
inductive Wins (F : FanAboveForceGame) (P Q : ℕ) : List ℕ → (ℕ → ℕ) → Prop
  | leaf {o : List ℕ} {g : ℕ → ℕ} (hc : Closed F o g) (hall : ∀ x < F.n, x ∈ o)
      (T : List (Fin F.n)) (hT : T ∈ F.tours)
      (h : P * cost (F.wt o) (T.map Fin.val) ≤ Q * g F.t) : Wins F P Q o g
  | node {o : List ℕ} {g : ℕ → ℕ} (hc : Closed F o g) (hex : ∃ x < F.n, x ∉ o)
      (g' : ℕ → ℕ → ℕ) (h1 : ∀ x < F.n, x ∉ o → ∀ p ∈ o, g' x x ≤ g p + F.wt o p x)
      (h2 : ∀ x < F.n, x ∉ o → Wins F P Q (o ++ [x]) (g' x)) : Wins F P Q o g

theorem Wins.closed {P Q : ℕ} {o : List ℕ} {g : ℕ → ℕ} (h : Wins F P Q o g) : Closed F o g := by
  cases h <;> assumption

/-- **The adversary**: the true weights after the walk `h`. -/
noncomputable def pol {p q : ℕ} (hV : F.Valid p q) (h : List (Fin F.n)) : Sym2 (Fin F.n) → ℝ :=
  Sym2.lift ⟨fun x y => (F.wt (Game.ord h) x y : ℝ), fun x y => by
    exact congrArg Nat.cast (wt_symm hV (Game.ord h) x y)⟩

theorem pol_mk {p q : ℕ} (hV : F.Valid p q) (h : List (Fin F.n)) (x y : Fin F.n) :
    pol hV h s(x, y) = (F.wt (Game.ord h) x y : ℝ) := rfl

theorem pol_stable {p q : ℕ} (hV : F.Valid p q) (h : List (Fin F.n)) (v : Fin F.n)
    (e : Sym2 (Fin F.n)) (he : ∃ x ∈ h, x ∈ e) : pol hV (h ++ [v]) e = pol hV h e := by
  induction e with
  | h x y =>
    have hm : x.val ∈ Game.ord h ∨ y.val ∈ Game.ord h := by
      obtain ⟨z, hz, hze⟩ := he
      rcases Sym2.mem_iff.1 hze with rfl | rfl
      · exact Or.inl ((Game.mem_ord _ _).2 hz)
      · exact Or.inr ((Game.mem_ord _ _).2 hz)
    rw [pol_mk, pol_mk, Game.ord_append, Game.push]
    split_ifs
    · rfl
    · rw [wt_append _ _ _ _ hm]

theorem cost_eq {p q : ℕ} (hV : F.Valid p q) (h : List (Fin F.n)) : ∀ l : List (Fin F.n),
    walkWeight (pol hV h) l = (cost (F.wt (Game.ord h)) (l.map Fin.val) : ℝ)
  | [] => by simp [walkWeight, cost]
  | [_] => by simp [walkWeight, cost]
  | a :: b :: l => by
    have ih := cost_eq hV h (b :: l)
    simp only [List.map_cons] at ih
    simp only [walkWeight, List.map_cons, cost, Nat.cast_add]
    rw [ih, pol_mk]

/-- **Invariant**: after every walk some table `g` that still wins bounds the travelled weight at
the robot's node from below. -/
theorem wins_walk {p q P Q : ℕ} {g₀ : ℕ → ℕ} (hV : F.Valid p q)
    (hc : Wins F P Q [F.s.val] g₀) (h0 : g₀ F.s = 0) (h : List (Fin F.n)) :
    h.head? = some F.s → h.IsChain (· ≠ ·) →
    ∃ g, Wins F P Q (Game.ord h) g ∧ ∃ u, h.getLast? = some u ∧
      ((g u.val : ℕ) : ℝ) ≤ walkWeight (pol hV h) h := by
  induction h using List.reverseRecOn with
  | nil => intro h; simp at h
  | append_singleton h v ih =>
    intro hs hch
    rcases List.eq_nil_or_concat h with rfl | ⟨h', z, hz⟩
    · obtain rfl : v = F.s := by simpa using hs
      refine ⟨g₀, by simpa [Game.ord, Game.push] using hc, F.s, by simp, ?_⟩
      rw [h0]; simp [walkWeight]
    · have hne : h ≠ [] := by rw [hz]; simp
      have hs' : h.head? = some F.s := by
        rw [List.head?_append_of_ne_nil _ hne] at hs; exact hs
      rw [List.isChain_append] at hch
      obtain ⟨g, hf, u, hu, hg⟩ := ih hs' hch.1
      have huv : u ≠ v := hch.2.2 u (by simp [hu]) v (by simp)
      have huh : u ∈ h := List.mem_of_getLast? hu
      have huo : u.val ∈ Game.ord h := (Game.mem_ord _ _).2 huh
      have hw : walkWeight (pol hV (h ++ [v])) (h ++ [v]) =
          walkWeight (pol hV h) h + (F.wt (Game.ord h) u v : ℝ) := by
        rw [Game.walkWeight_concat _ v h u hu, pol_stable hV h v _ ⟨u, huh, by simp⟩, pol_mk]
        congr 1
        exact Game.walkWeight_congr h fun e he => pol_stable hV h v e he
      by_cases hv : v.val ∈ Game.ord h
      · refine ⟨g, ?_, v, by simp, ?_⟩
        · rw [Game.ord_append, Game.push, ite_eq_left hv]; exact hf
        · have h4 := hf.closed _ huo _ hv fun h => huv (Fin.ext h)
          have h5 : ((g v.val : ℕ) : ℝ) ≤ (g u.val : ℕ) + (F.wt (Game.ord h) u v : ℕ) := by
            exact_mod_cast h4
          rw [hw]; linarith
      · cases hf with
        | leaf _ hall => exact absurd (hall v.val v.isLt) hv
        | node _ _ g' h1 h2 =>
          refine ⟨g' v, ?_, v, by simp, ?_⟩
          · rw [Game.ord_append, Game.push, ite_eq_right hv]; exact h2 _ v.isLt hv
          · have h5 : ((g' v.val v.val : ℕ) : ℝ) ≤
                (g u.val : ℕ) + (F.wt (Game.ord h) u v : ℕ) := by
              exact_mod_cast h1 _ v.isLt hv _ huo
            rw [hw]; linarith

/-- **Soundness**: if the adversary keeps `P / Q` in a game with interval ratio `p / q`, then for
every `θ ≥ p / q` every algorithm that explores all instances has ratio at least `P / Q` on an
instance with `ϑ = θ`. -/
theorem ratio_ge {p q P Q : ℕ} {g₀ : ℕ → ℕ} (hV : F.Valid p q) (hq : 0 < q) (hQ : 0 < Q)
    (hc : Wins F P Q [F.s.val] g₀) (h0 : g₀ F.s = 0)
    (A : Algorithm) (hsol : ∀ I : Instance, Solves A I) (θ : ℝ) (hθ1 : 1 ≤ θ)
    (hθ : (p : ℝ) / q ≤ θ) :
    ∃ I : Instance, I.known.vartheta = θ ∧ (P : ℝ) / Q ≤ ratio A I := by
  have hq' : (0 : ℝ) < q := Nat.cast_pos.2 hq
  have hQ' : (0 : ℝ) < Q := Nat.cast_pos.2 hQ
  have hmem : ∀ h, ∀ e ∈ (Game.known hV θ hθ1).G.edgeSet,
      (Game.known hV θ hθ1).lo e ≤ pol hV h e ∧ pol hV h e ≤ (Game.known hV θ hθ1).hi e := by
    intro h e he
    induction e with
    | h x y =>
      obtain ⟨a1, a2, a3⟩ := (hV.2.1 x y).2.2 he
      have b3 : (q : ℝ) * F.high x y ≤ p * F.low x y := by exact_mod_cast a3
      rw [div_le_iff₀ hq'] at hθ
      have b4 : (F.high x y : ℝ) ≤ θ * F.low x y := by
        refine le_of_mul_le_mul_left (b3.trans ?_) hq'
        nlinarith
      show (F.low x y : ℝ) ≤ (F.wt (Game.ord h) x y : ℝ) ∧
        (F.wt (Game.ord h) x y : ℝ) ≤ θ * F.low x y
      unfold wt
      obtain ⟨c1, c2⟩ := fanAboveForce_clamp_mem (l := F.low x y) (h := F.high x y) a2
        (get F.pal (F.hit (List.range F.n) 0 (Game.ord h) x y))
      exact ⟨Nat.cast_le.2 c1, (Nat.cast_le.2 c2).trans b4⟩
  obtain ⟨h, ⟨d1, d2⟩, d3, d4, d5⟩ := EstimatesLower.adaptive_instance A (Game.known hV θ hθ1)
    (pol hV) hmem (fun h v e he => pol_stable hV h v e he) hsol
  have d4' : h.IsChain (· ≠ ·) := d4
  obtain ⟨g, hf, u, hu, hg⟩ := wins_walk hV hc h0 h d3 d4'
  have hut : u = F.t := by
    rw [List.getLastD_eq_getLast?, hu] at d1; exact d1
  subst hut
  refine ⟨⟨Game.known hV θ hθ1, pol hV h, hmem h⟩, Game.known_vartheta hV θ hθ1, ?_⟩
  obtain ⟨T, hT, hle⟩ : ∃ T ∈ F.tours,
      P * cost (F.wt (Game.ord h)) (T.map Fin.val) ≤ Q * g F.t := by
    cases hf with
    | leaf _ _ T hT h => exact ⟨T, hT, h⟩
    | node _ hex =>
      obtain ⟨x, hx, hxo⟩ := hex
      exact absurd ((Game.mem_ord ⟨x, hx⟩ h).2 (d2 ⟨x, hx⟩)) hxo
  obtain ⟨t1, t2, t3, t4⟩ := hV.2.2 T hT
  have hge0 : ∀ l : List (Fin F.n), 0 ≤ walkWeight (pol hV h) l := fun l => by
    rw [cost_eq]; exact Nat.cast_nonneg _
  have hopt : opt ⟨Game.known hV θ hθ1, pol hV h, hmem h⟩ ≤ walkWeight (pol hV h) T :=
    csInf_le ⟨0, by rintro _ ⟨l, -, rfl⟩; exact hge0 l⟩ ⟨T, ⟨t1, t2, t3, t4⟩, rfl⟩
  have hpos : 0 < opt ⟨Game.known hV θ hθ1, pol hV h, hmem h⟩ := by
    refine zero_lt_one.trans_le (le_csInf ⟨_, T, ⟨t1, t2, t3, t4⟩, rfl⟩ ?_)
    rintro _ ⟨l, ⟨q1, q2, q3, -⟩, rfl⟩
    match l, q1, q2, q3 with
    | [], q1, _, _ => simp at q1
    | [x], q1, q2, _ =>
      simp only [List.head?_cons, List.getLast?_singleton, Option.some.injEq] at q1 q2
      exact absurd (q1.symm.trans q2) hV.1
    | x :: y :: l, _, _, q3 =>
      have q4 := (List.isChain_cons_cons.1 q3).1
      have r1 : (F.low x y : ℝ) ≤ pol hV h s(x, y) := (hmem h s(x, y) q4).1
      have r2 : (1 : ℝ) ≤ F.low x y := by exact_mod_cast ((hV.2.1 x y).2.2 q4).1
      have r3 := hge0 (y :: l)
      show 1 ≤ pol hV h s(x, y) + walkWeight (pol hV h) (y :: l)
      linarith
  unfold ratio
  rw [div_le_div_iff₀ hQ' hpos, d5]
  rw [cost_eq] at hopt
  have hle' : (P : ℝ) * cost (F.wt (Game.ord h)) (T.map Fin.val) ≤ Q * (g F.t.val : ℕ) := by
    exact_mod_cast hle
  have e1 := mul_le_mul_of_nonneg_left hopt (Nat.cast_nonneg (α := ℝ) P)
  have e2 := mul_le_mul_of_nonneg_left hg hQ'.le
  calc (P : ℝ) * opt ⟨Game.known hV θ hθ1, pol hV h, hmem h⟩ ≤ Q * walkWeight (pol hV h) h :=
        e1.trans (hle'.trans e2)
    _ = _ := mul_comm _ _

/-! ## The check -/

variable (F) (c : Const)

/-- The weight of the edge from the visited node of `e` to a node `y` that was visited later. -/
def ew (e : Entry) (y : ℕ) : ℕ :=
  force (Nat.add (Nat.mul e.p F.n) y) fun i => force (get c.L i) fun l => force (get c.H i) fun h =>
    force (get F.pal (fanAboveForceByte e.m y)) fun a => fanAboveForceClamp l h a

/-- The weight of the edge `{a, b}`, from its first visited end node. -/
def look : List Entry → ℕ → ℕ → ℕ
  | [], _, _ => 0
  | e :: l, a, b => bif Nat.beq e.p a then F.ew c e b else bif Nat.beq e.p b then F.ew c e a
    else look l a b

/-- All moves between visited nodes are consistent with the packed table `G`. -/
def clos (G : ℕ) : List Entry → Bool
  | [] => true
  | e :: l => (force (get G e.p) fun a => l.all fun e' => force (F.ew c e e'.p) fun w =>
      force (get G e'.p) fun b => Nat.ble b (Nat.add a w) && Nat.ble a (Nat.add b w)) && clos G l

/-- The weight of an offline walk. -/
def tourCost (st : List Entry) : List (Fin F.n) → ℕ
  | a :: b :: l => Nat.add (force a.val fun a => force b.val fun b => F.look c st a b)
      (tourCost st (b :: l))
  | _ => 0

/-- The guessed row of distances from the new node `x`. -/
def row (x : ℕ) : List Entry → ℕ → ℕ
  | [], v => Nat.sub v (Nat.shiftLeft (get v x) (Nat.mul 32 x))
  | e :: l, v => force (smin c.K v (Nat.add (Nat.mul (F.ew c e x) c.J) e.d)) fun v => row x l v

/-- The least travelled weight at the new node `x`. -/
def arr (G x : ℕ) : List Entry → ℕ → ℕ
  | [], v => v
  | e :: l, v => force (Nat.add (get G e.p) (F.ew c e x)) fun a =>
      force (bif Nat.ble a v then a else v) fun v => arr G x l v

/-- **The check** of the ratio `P / Q`: goes through all orders of first visits. -/
def scan (P Q : ℕ) : ℕ → List Entry → List ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _ => false
  | f + 1, st, u, r, G => F.clos c G st &&
    match u with
    | [] =>
      match nth F.tours (Nat.mod (Nat.shiftRight F.pick (Nat.mul 8 r)) 256) with
      | none => false
      | some T => Nat.ble (Nat.mul P (F.tourCost c st T)) (Nat.mul Q (get G F.t))
    | a :: u' => (a :: u').all fun x =>
      force (rnk (a :: u') r x) fun r' => force (F.mask (rem x (a :: u')).length r') fun m =>
      force (F.row c x st (Nat.mul 268435456 c.J)) fun d =>
      force (Nat.add (Nat.mul (F.arr c G x st 268435456) c.J) d) fun G' =>
      (force (get G' x) fun b => st.all fun e => Nat.ble b (Nat.add (get G e.p) (F.ew c e x))) &&
      upd c d st fun st' => scan P Q f (st' ++ [⟨x, m, d⟩]) (rem x (a :: u')) r' G'

/-- The whole check: the packed weights are the weights, and `scan` succeeds from `s`. -/
def check (P Q : ℕ) : Bool :=
  force (pack F.lo) fun L => force (pack F.hi) fun H =>
  force (Nat.div (Nat.sub (Nat.pow 4294967296 F.n) 1) 4294967295) fun J =>
  force (Nat.mul 2147483648 J) fun K =>
  ((List.range F.n).all fun x => (List.range F.n).all fun y =>
    Nat.beq (get L (Nat.add (Nat.mul x F.n) y)) (F.low x y) &&
    Nat.beq (get H (Nat.add (Nat.mul x F.n) y)) (F.high x y)) &&
  force (rnk (List.range F.n) 0 F.s) fun r =>
  force (F.mask (rem F.s (List.range F.n)).length r) fun m => force (start J F.s) fun d =>
  F.scan ⟨L, H, J, K⟩ P Q F.n [⟨F.s, m, d⟩] (rem F.s (List.range F.n)) r 0

/-! ## Soundness of the check -/

variable {F} {c}

/-- The packed weights are the weights of the game. -/
def Packed (F : FanAboveForceGame) (c : Const) : Prop := ∀ x < F.n, ∀ y < F.n,
  get c.L (x * F.n + y) = F.low x y ∧ get c.H (x * F.n + y) = F.high x y

/-- Each entry of `st` knows the weights `w` towards the nodes that are neither in `S` nor before
it in `st`. -/
def Inv (F : FanAboveForceGame) (c : Const) (w : ℕ → ℕ → ℕ) : List ℕ → List Entry → Prop
  | _, [] => True
  | S, e :: l => (∀ y < F.n, y ≠ e.p → y ∉ S → F.ew c e y = w e.p y) ∧ Inv F c w (e.p :: S) l

theorem inv_congr {w w' : ℕ → ℕ → ℕ} : ∀ (l : List Entry) (S : List ℕ),
    (∀ a ∈ ps l, ∀ y, w a y = w' a y) → Inv F c w S l → Inv F c w' S l
  | [], _, _, _ => trivial
  | e :: l, S, h, hi => ⟨fun y h1 h2 h3 => (hi.1 y h1 h2 h3).trans (h _ (by simp [ps]) y),
      inv_congr l _ (fun a ha => h a (List.mem_cons_of_mem _ ha)) hi.2⟩

theorem inv_append {w : ℕ → ℕ → ℕ} (e : Entry) : ∀ (l : List Entry) (S : List ℕ),
    Inv F c w S l → (∀ y < F.n, y ≠ e.p → y ∉ S → y ∉ ps l → F.ew c e y = w e.p y) →
    Inv F c w S (l ++ [e])
  | [], _, _, h => ⟨fun y h1 h2 h3 => h y h1 h2 h3 (by simp [ps]), trivial⟩
  | a :: l, S, hi, h => ⟨hi.1, inv_append e l _ hi.2 fun y h1 h2 h3 h4 => by
      simp only [List.mem_cons, not_or] at h3
      refine h y h1 h2 h3.2 ?_
      simp only [ps, List.map_cons, List.mem_cons, not_or]
      exact ⟨h3.1, h4⟩⟩

/-- `Inv` depends only on the nodes and the answers of the entries. -/
theorem inv_data {w : ℕ → ℕ → ℕ} : ∀ (l l' : List Entry) (S : List ℕ),
    l'.map (fun e => (e.p, e.m)) = l.map (fun e => (e.p, e.m)) → Inv F c w S l → Inv F c w S l'
  | [], [], _, _, _ => trivial
  | [], _ :: _, _, h, _ => by simp at h
  | _ :: _, [], _, h, _ => by simp at h
  | e :: l, e' :: l', S, h, hi => by
    simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq] at h
    have h1 : ∀ y, F.ew c e' y = F.ew c e y := fun y => by unfold ew; rw [h.1.1, h.1.2]
    refine ⟨fun y a1 a2 a3 => ?_, ?_⟩
    · rw [h1, h.1.1]; exact hi.1 y a1 (h.1.1 ▸ a2) a3
    · rw [h.1.1]; exact inv_data l l' _ h.2 hi.2

theorem inv_ew {w : ℕ → ℕ → ℕ} (x : ℕ) (hx : x < F.n) : ∀ (l : List Entry) (S : List ℕ),
    Inv F c w S l → x ∉ S → x ∉ ps l → ∀ e ∈ l, F.ew c e x = w e.p x
  | [], _, _, _, _, _, he => by simp at he
  | a :: l, S, hi, h1, h2, e, he => by
    simp only [ps, List.map_cons, List.mem_cons, not_or] at h2
    rcases List.mem_cons.1 he with rfl | he
    · exact hi.1 x hx h2.1 h1
    · exact inv_ew x hx l _ hi.2 (by simp only [List.mem_cons, not_or]; exact ⟨h2.1, h1⟩) h2.2 e he

theorem look_eq {w : ℕ → ℕ → ℕ} {a b : ℕ} (ha : a < F.n) (hb : b < F.n) (hab : a ≠ b)
    (hs : w a b = w b a) : ∀ (l : List Entry) (S : List ℕ), Inv F c w S l → a ∉ S → b ∉ S →
    a ∈ ps l → F.look c l a b = w a b
  | [], _, _, _, _, h => by simp [ps] at h
  | e :: l, S, hi, h1, h2, h => by
    have beq : ∀ x y : ℕ, x ≠ y → Nat.beq x y = false := fun x y hxy => by
      rw [Bool.eq_false_iff]; intro h; exact hxy (Nat.eq_of_beq_eq_true h)
    unfold look
    by_cases e1 : e.p = a
    · rw [e1, Nat.beq_refl, Bool.cond_true, hi.1 b hb (e1 ▸ hab.symm) h2, e1]
    · rw [beq _ _ e1, Bool.cond_false]
      by_cases e2 : e.p = b
      · rw [e2, Nat.beq_refl, Bool.cond_true, hi.1 a ha (e2 ▸ hab) h1, e2, hs]
      · rw [beq _ _ e2, Bool.cond_false]
        refine look_eq ha hb hab hs l _ hi.2 ?_ ?_ ?_
        · simp only [List.mem_cons, not_or]; exact ⟨Ne.symm e1, h1⟩
        · simp only [List.mem_cons, not_or]; exact ⟨Ne.symm e2, h2⟩
        · simp only [ps, List.map_cons, List.mem_cons] at h
          exact h.resolve_left (Ne.symm e1)

theorem clos_spec {w : ℕ → ℕ → ℕ} {G : ℕ} : ∀ (l : List Entry) (S : List ℕ),
    Inv F c w S l → (∀ a ∈ ps l, a < F.n ∧ a ∉ S) → (ps l).Nodup → F.clos c G l = true →
    (∀ a ∈ ps l, ∀ b ∈ ps l, w a b = w b a) →
    ∀ a ∈ ps l, ∀ b ∈ ps l, a ≠ b → get G b ≤ get G a + w a b
  | [], _, _, _, _, _, _, a, ha, _, _, _ => by simp [ps] at ha
  | e :: l, S, hi, h1, h2, h3, hs, a, ha, b, hb, hab => by
    simp only [clos, force_eq, Bool.and_eq_true, List.all_eq_true] at h3
    have h2' : e.p ∉ ps l ∧ (ps l).Nodup := List.nodup_cons.1 h2
    have key : ∀ y ∈ ps l, get G y ≤ get G e.p + w e.p y ∧ get G e.p ≤ get G y + w e.p y := by
      intro y hy
      obtain ⟨e', he', rfl⟩ := List.mem_map.1 hy
      obtain ⟨k1, k2⟩ := h3.1 e' he'
      have k3 := h1 e'.p (List.mem_cons_of_mem _ hy)
      have k4 : F.ew c e e'.p = w e.p e'.p :=
        hi.1 _ k3.1 (fun h => h2'.1 (h ▸ hy)) k3.2
      rw [k4] at k1 k2
      exact ⟨Nat.le_of_ble_eq_true k1, Nat.le_of_ble_eq_true k2⟩
    rcases List.mem_cons.1 (show a ∈ e.p :: ps l from ha) with rfl | ha'
    · rcases List.mem_cons.1 (show b ∈ e.p :: ps l from hb) with rfl | hb'
      · exact absurd rfl hab
      · exact (key b hb').1
    · rcases List.mem_cons.1 (show b ∈ e.p :: ps l from hb) with rfl | hb'
      · rw [hs a ha _ hb]; exact (key a ha').2
      · refine clos_spec l (e.p :: S) hi.2 (fun x hx => ⟨(h1 x (List.mem_cons_of_mem _ hx)).1, ?_⟩)
          h2'.2 h3.2 (fun x hx y hy => hs x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy))
          a ha' b hb' hab
        simp only [List.mem_cons, not_or]
        exact ⟨fun h => h2'.1 (h ▸ hx), (h1 x (List.mem_cons_of_mem _ hx)).2⟩

theorem tourCost_eq {w : ℕ → ℕ → ℕ} {st : List Entry} (hi : Inv F c w [] st)
    (hs : ∀ a b : Fin F.n, w a b = w b a) (hall : ∀ x < F.n, x ∈ ps st) :
    ∀ T : List (Fin F.n), T.IsChain (· ≠ ·) → F.tourCost c st T = cost w (T.map Fin.val)
  | [], _ => rfl
  | [_], _ => rfl
  | a :: b :: l, h => by
    have h' := List.isChain_cons_cons.1 h
    have ih := tourCost_eq hi hs hall (b :: l) h'.2
    simp only [List.map_cons] at ih
    simp only [tourCost, force_eq, List.map_cons, cost]
    rw [ih, look_eq a.isLt b.isLt (fun h => h'.1 (Fin.ext h)) (hs a b) st [] hi (by simp) (by simp)
      (hall _ a.isLt)]
    rfl

theorem ew_eq (hP : Packed F c) (o : List ℕ) (x m d y : ℕ) (hx : x < F.n) (hy : y < F.n)
    (h : fanAboveForceByte m y = F.hit (List.range F.n) 0 o x y) : F.ew c ⟨x, m, d⟩ y = F.wt o x y := by
  obtain ⟨h1, h2⟩ := hP x hx y hy
  unfold ew wt
  rw [← h]
  simp only [force_eq]
  show fanAboveForceClamp (get c.L (x * F.n + y)) (get c.H (x * F.n + y)) (get F.pal (fanAboveForceByte m y)) = _
  rw [h1, h2]

/-- **The check gives the adversary's guarantee.** -/
theorem wins_of_scan {p q P Q : ℕ} (hV : F.Valid p q) (hP : Packed F c) :
    ∀ (f : ℕ) (st : List Entry) (u : List ℕ) (r G : ℕ), Inv F c (F.wt (ps st)) [] st →
      (∀ a ∈ ps st, a < F.n) → (ps st).Nodup → (∀ x, x ∈ u ↔ x < F.n ∧ x ∉ ps st) →
      after (List.range F.n) 0 (ps st) = (u, r) → F.scan c P Q f st u r G = true →
      Wins F P Q (ps st) (get G)
  | 0, _, _, _, _, _, _, _, _, _, h => by simp [scan] at h
  | f + 1, st, u, r, G, hi, hlt, hnd, hu, haf, h => by
    unfold scan at h
    obtain ⟨hcl, h⟩ := Bool.and_eq_true_iff.1 h
    have hsy : ∀ (o : List ℕ) (a b : ℕ), a < F.n → b < F.n → F.wt o a b = F.wt o b a :=
      fun o a b ha hb => wt_symm hV o ⟨a, ha⟩ ⟨b, hb⟩
    have hclosed : Closed F (ps st) (get G) :=
      clos_spec st [] hi (fun a ha => ⟨hlt a ha, by simp⟩) hnd hcl
        fun a ha b hb => hsy _ a b (hlt a ha) (hlt b hb)
    cases u with
    | nil =>
      have hall : ∀ x < F.n, x ∈ ps st := fun x hx => by
        by_contra hn
        have := (hu x).2 ⟨hx, hn⟩
        simp at this
      simp only at h
      split at h
      · simp at h
      · rename_i T hT
        have hT' := mem_of_nth T _ _ hT
        refine Wins.leaf hclosed hall T hT' ?_
        have h2 := Nat.le_of_ble_eq_true h
        rw [tourCost_eq hi (fun a b => wt_symm hV _ a b) hall T (hV.2.2 T hT').2.2.1] at h2
        exact h2
    | cons a u' =>
      simp only [force_eq, List.all_eq_true] at h
      have key : ∀ x, x < F.n → x ∉ ps st → ∃ g' : ℕ → ℕ,
          (∀ b ∈ ps st, g' x ≤ get G b + F.wt (ps st) b x) ∧ Wins F P Q (ps st ++ [x]) g' := by
        intro x hx hxo
        have h1 := h x ((hu x).2 ⟨hx, hxo⟩)
        obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h1
        refine ⟨get (Nat.add (Nat.mul (F.arr c G x st 268435456) c.J)
          (F.row c x st (Nat.mul 268435456 c.J))), fun b hb => ?_, ?_⟩
        rotate_left
        · obtain ⟨st', e1, e2⟩ := upd_spec (c := c) (F.row c x st (Nat.mul 268435456 c.J)) st
            fun st' => F.scan c P Q f (st' ++ [⟨x, F.mask (rem x (a :: u')).length
              (rnk (a :: u') r x), F.row c x st (Nat.mul 268435456 c.J)⟩]) (rem x (a :: u'))
              (rnk (a :: u') r x) (Nat.add (Nat.mul (F.arr c G x st 268435456) c.J)
              (F.row c x st (Nat.mul 268435456 c.J)))
          rw [e1] at h2
          have hps := ps_data e2
          have hpa : ps (st' ++ [⟨x, F.mask (rem x (a :: u')).length (rnk (a :: u') r x),
              F.row c x st (Nat.mul 268435456 c.J)⟩]) = ps st ++ [x] := by
            rw [← hps]; simp [ps]
          rw [← hpa]
          refine wins_of_scan hV hP f _ _ _ _ ?_ ?_ ?_ ?_ ?_ h2
          · rw [hpa]
            refine inv_append _ st' [] ?_ ?_
            · refine inv_data st st' [] e2 (inv_congr st [] (fun b hb y => ?_) hi)
              exact (wt_append _ _ _ _ (Or.inl hb)).symm
            · intro y hy hyx _ hyo
              rw [hps] at hyo
              refine ew_eq hP _ x _ _ y hx hy ?_
              rw [hit_new x y _ _ _ hxo hyo, haf]
          · rw [hpa]; intro b hb
            rcases List.mem_append.1 hb with hb | hb
            · exact hlt b hb
            · rw [List.mem_singleton.1 hb]; exact hx
          · rw [hpa]
            exact List.nodup_append.2 ⟨hnd, by simp, fun b hb d hd => by
              rw [List.mem_singleton.1 hd]; rintro rfl; exact hxo hb⟩
          · intro y
            rw [hpa, mem_rem, hu, List.mem_append, List.mem_singleton]
            tauto
          · rw [hpa, after_append, haf]
        · obtain ⟨e, he, rfl⟩ := List.mem_map.1 hb
          have h3 := Nat.le_of_ble_eq_true (List.all_eq_true.1 h1 e he)
          rw [inv_ew x hx st [] hi (by simp) hxo e he] at h3
          exact h3
      have key' : ∀ x, ∃ g' : ℕ → ℕ, x < F.n → x ∉ ps st →
          (∀ b ∈ ps st, g' x ≤ get G b + F.wt (ps st) b x) ∧ Wins F P Q (ps st ++ [x]) g' := by
        intro x
        by_cases hx : x < F.n ∧ x ∉ ps st
        · obtain ⟨g', hg⟩ := key x hx.1 hx.2
          exact ⟨g', fun _ _ => hg⟩
        · exact ⟨get G, fun h1 h2 => absurd ⟨h1, h2⟩ hx⟩
      choose g' hg using key'
      exact Wins.node hclosed ⟨a, (hu a).1 (by simp)⟩ g' (fun x h1 h2 => (hg x h1 h2).1)
        fun x h1 h2 => (hg x h1 h2).2

/-- **Soundness of the check**, with `ratio_ge`: the ratio `P / Q` for every `θ ≥ p / q`. -/
theorem ratio_ge_of_check {p q P Q : ℕ} (hV : F.Valid p q) (hq : 0 < q) (hQ : 0 < Q)
    (hc : F.check P Q = true) (A : Algorithm) (hsol : ∀ I : Instance, Solves A I) (θ : ℝ)
    (hθ1 : 1 ≤ θ) (hθ : (p : ℝ) / q ≤ θ) :
    ∃ I : Instance, I.known.vartheta = θ ∧ (P : ℝ) / Q ≤ ratio A I := by
  unfold check at hc
  simp only [force_eq] at hc
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 hc
  have hP : Packed F ⟨pack F.lo, pack F.hi,
      Nat.div (Nat.sub (Nat.pow 4294967296 F.n) 1) 4294967295, Nat.mul 2147483648
        (Nat.div (Nat.sub (Nat.pow 4294967296 F.n) 1) 4294967295)⟩ := by
    intro x hx y hy
    have h3 := List.all_eq_true.1 (List.all_eq_true.1 h1 x (List.mem_range.2 hx)) y
      (List.mem_range.2 hy)
    obtain ⟨h4, h5⟩ := Bool.and_eq_true_iff.1 h3
    exact ⟨Nat.eq_of_beq_eq_true h4, Nat.eq_of_beq_eq_true h5⟩
  have hw := wins_of_scan (P := P) (Q := Q) hV hP F.n _ _ _ _ ?_ ?_ ?_ ?_ ?_ h2
  · exact ratio_ge hV hq hQ hw (by simp [EstimatesMiddle.get]) A hsol θ hθ1 hθ
  · refine ⟨fun y hy hys _ => ew_eq hP _ F.s _ _ y F.s.isLt hy ?_, trivial⟩
    have := hit_new (F := F) F.s y [] (List.range F.n) 0 (by simp) (by simp)
    simpa [ps, after] using this.symm
  · simp [ps]
  · simp [ps]
  · intro x; rw [mem_rem, List.mem_range]; simp [ps]
  · simp [ps, after]

end FanAboveForceGame

/-! ## The game -/

/-- **The game at `θ = 1827/500`**, seven nodes, ratio `2`.  Found by a numerical search, rounded to integers.  The first two
entries of `pal` stand for the lower and the upper end; the other sixteen are weights inside an interval. -/
def fanAboveForceGame : FanAboveForceGame where
  n := 7
  s := 0
  t := 6
  lo := [0, 2706703, 2875266, 12338886, 2947930, 1951230, 10000000,
    2706703, 0, 1785503, 2442868, 1788230, 1586593, 3274777,
    2875266, 1785503, 0, 2401968, 2137127, 1785506, 3150074,
    12338886, 2442868, 2401968, 0, 2387870, 2442850, 3339072,
    2947930, 1788230, 2137127, 2387870, 0, 1788213, 3080943,
    1951230, 1586593, 1785506, 2442850, 1788213, 0, 3274778,
    10000000, 3274777, 3150074, 3339072, 3080943, 3274778, 0]
  hi := [0, 9890292, 10506221, 45086289, 10771736, 7129794, 36540000,
    9890292, 0, 6524227, 8926239, 6534192, 5797410, 11966035,
    10506221, 6524227, 0, 8776791, 7809062, 6524238, 11510370,
    45086289, 8926239, 8776791, 0, 8725276, 8926173, 12200969,
    10771736, 6534192, 7809062, 8725276, 0, 6534130, 11257765,
    7129794, 5797410, 6524238, 8926173, 6534130, 0, 11966038,
    36540000, 11966035, 11510370, 12200969, 11257765, 11966038, 0]
  tab := []
  tours := [[0, 5, 4, 1, 3, 2, 6], [0, 2, 3, 1, 4, 1, 5, 1, 6], [0, 5, 1, 2, 4, 3, 6], [0, 5, 1, 4, 1, 3, 1, 2, 6],
    [0, 5, 2, 1, 3, 1, 4, 1, 6], [0, 2, 3, 1, 4, 5, 6], [0, 4, 5, 1, 2, 3, 6], [0, 1, 4, 5, 2, 3, 6],
    [0, 1, 3, 2, 5, 2, 4, 2, 6], [0, 1, 2, 5, 4, 3, 6], [0, 4, 5, 1, 2, 3, 2, 6],
    [0, 5, 4, 1, 3, 1, 2, 1, 6], [0, 5, 2, 1, 4, 3, 6], [0, 4, 3, 2, 5, 1, 6], [0, 4, 2, 5, 1, 3, 1, 6],
    [0, 2, 5, 1, 4, 3, 6], [0, 2, 3, 2, 5, 4, 1, 6], [0, 5, 2, 1, 3, 4, 6], [0, 5, 1, 2, 3, 4, 6],
    [0, 4, 5, 2, 1, 3, 1, 6], [0, 4, 3, 1, 5, 2, 6], [0, 5, 4, 3, 1, 2, 6], [0, 5, 1, 2, 4, 2, 3, 2, 6],
    [0, 5, 4, 2, 3, 1, 6], [0, 5, 4, 1, 2, 3, 6], [0, 4, 3, 5, 2, 1, 6], [0, 4, 1, 3, 1, 5, 2, 6],
    [0, 2, 5, 1, 3, 4, 6], [0, 5, 1, 4, 2, 4, 1, 4, 1, 3, 1, 4, 2, 6], [0, 5, 1, 3, 2, 4, 6],
    [0, 5, 1, 2, 4, 2, 3, 6], [0, 4, 1, 5, 2, 3, 2, 6], [0, 2, 3, 5, 4, 1, 6], [0, 5, 4, 5, 1, 3, 1, 2, 6],
    [0, 5, 4, 2, 3, 2, 1, 2, 6], [0, 4, 5, 2, 1, 3, 6], [0, 4, 3, 5, 1, 2, 6], [0, 4, 3, 4, 2, 5, 1, 6],
    [0, 4, 3, 1, 2, 5, 6], [0, 4, 2, 5, 1, 3, 6], [0, 4, 1, 5, 2, 3, 6], [0, 1, 4, 5, 3, 2, 6],
    [0, 5, 2, 5, 4, 1, 3, 1, 6], [0, 5, 2, 3, 1, 4, 6], [0, 5, 1, 4, 1, 3, 2, 6], [0, 4, 2, 1, 5, 3, 6],
    [0, 5, 4, 1, 4, 1, 2, 3, 2, 6], [0, 5, 4, 0, 2, 3, 1, 6], [0, 5, 3, 5, 3, 1, 4, 2, 6],
    [0, 5, 2, 4, 2, 4, 1, 4, 2, 3, 2, 6], [0, 4, 3, 2, 1, 5, 6], [0, 4, 1, 2, 5, 3, 6],
    [0, 4, 3, 4, 5, 2, 1, 6], [0, 4, 3, 4, 5, 1, 2, 6], [0, 4, 3, 4, 1, 5, 2, 6], [0, 5, 3, 5, 4, 1, 2, 6],
    [0, 5, 3, 5, 2, 1, 4, 6], [0, 5, 3, 5, 1, 2, 4, 6], [0, 5, 3, 4, 3, 1, 3, 1, 2, 6],
    [0, 5, 2, 1, 3, 4, 3, 6], [0, 5, 1, 4, 3, 2, 6], [0, 5, 1, 3, 4, 3, 2, 6], [0, 4, 5, 2, 3, 1, 6],
    [0, 4, 3, 4, 2, 1, 5, 6], [0, 4, 3, 4, 1, 2, 5, 6], [0, 4, 2, 3, 2, 5, 1, 6], [0, 2, 5, 4, 3, 1, 6],
    [0, 2, 5, 4, 1, 3, 6], [0, 2, 3, 2, 5, 1, 4, 6], [0, 2, 3, 2, 1, 5, 4, 6], [0, 2, 3, 2, 1, 4, 5, 6],
    [0, 2, 1, 5, 4, 3, 6], [0, 2, 1, 4, 5, 3, 6], [0, 1, 5, 4, 3, 2, 6], [0, 1, 5, 2, 4, 3, 6],
    [0, 1, 3, 1, 5, 2, 4, 6], [0, 1, 3, 1, 4, 5, 2, 6], [0, 1, 3, 1, 2, 5, 4, 6]]
  off := [0, 0, 720, 1080, 1200, 1230, 1236, 0]
  pal := pack [0, 2147483647, 3334710, 3189516, 3199491, 3334701, 1826655, 1806065, 1806054, 1826230, 2913243,
    2776793, 2921972, 2921961, 2947758, 2947768, 2777176, 2913546]
  ans := digits [0x1000000000000000100000000010000000000000001000000000001000000000000,
    0x1000000000100000000000000000100000001000000000000000100000000000100000000,
    0x100000000000000000100000000000100000000000000010000000100000000000000000100000000010000,
    0x1000000000000000000010000000000000000000000000000000000000000000000000000010000000000,
    0x100000000000000000100000000000100000000000000010000000001000000000000000100000000,
    0x1000000010000000000000000000100000100000000000000010000,
    0x100000000000000000000000000010000010000000000000000,
    0x100000000000100000000000000000000000000000000000000000000000001000000010000000000,
    0x10000000000010000000000000000000100000000010000000000000000010000000100000000,
    0x100000001000000000000000000000100000001000000000000000000010000010000,
    0x10000000000000000000000000000000000000000000000010000000000010000000000000001000001,
    0x100000000000000000100000000010000000000000000000000000000000000000000000000000000,
    0x10000010000000000000000010000000001000000000000000000010000000000010000000000000001,
    0x1000001000000000000000000010000000100000000000000000000010000000001000000000000,
    0x100000000010000000000000000000000000000000000000000000000000000000001000000,
    0x1000000000100000000000000000000000000000000000000000000000000000000000000,
    0x1000000010000000000000000000000000000000000000000000001000000000000,
    0x0,
    0x0,
    0x100000000000100000000000000010000000001000000000000000100000000000100000000000000000000,
    0x100000000010000000000000000010000000100000000000000010000000000010000000000000000,
    0x10000000000010000000000000001000000010000000000000000010000000001000000000000,
    0x1000000000001000000000000000100000000010000000000000001000000000001000000,
    0x10000000000010000000000000001000000000100000000000000010000000000010000,
    0x1000001000000000000000000000100010000000000000001000000000001,
    0x1000000000000000000010001000000000000000000000000,
    0x10000000000000000000000000000000000000000000000000001000001000000000000000100,
    0x1000000000001000000000000000000010000000001000000000000000001000000010000000000000001,
    0x10000000100000000000000000000000100000100000000000000000000010001000000000000,
    0x10000000001000000000000000001000100000000,
    0x10000000001000000000000000000000000000000000000000000000000000100000100,
    0x1000000000100000000000000000001000000000001000000000000000100000001,
    0x1000100000000000000000001000000010000000000000000000000010000000100000000000000000000,
    0x100000001000000000000000000000000000000000000000000000000000000000100000000000000,
    0x0,
    0x1000001000000000000000000000000000000000000000000000000000000000000000000,
    0x100000100000000000000000000000000000000000000000000000000000000000000,
    0x100000000000000000000000000000000000000000000000000000000,
    0x1000000000100000000000000000000000000000000000000000000000000000000,
    0x10000010000000000000000000000000000000000000000000000000000,
    0x1000000000000000000000000000100000000000000000000,
    0x0,
    0x100000000010000000000000000000000000000000000000000,
    0x10001000000000000000000000000000000000000,
    0x0,
    0x0,
    0x10000000000000000000000000000000000000000000000000000000000,
    0x0,
    0x0,
    0x100000000000000000000000000000000000000000000,
    0x0,
    0x100000000,
    0x0,
    0x10000000000000000,
    0x0,
    0x1000000000000,
    0x0,
    0x1000000010000000000000001000000000001000000000000000000000000000000000000,
    0x100000000000000000001000001000000000000000100000000000100000000000000000001000000000100,
    0x1000000000000000100000100000000000000000001000000010000000000000000000001000000,
    0x10000000100000000000000000000000000000000000000000000000100,
    0x1000000000100000000000000000100000001000000000000000100000000000100000000000000000000,
    0x10000010000000000000000000001000100000000000000010000000000010000000000000000,
    0x1000000000000000000000000000100010000000000000000000100000001000000000000,
    0x10000010000000000000000000000000000000000,
    0x1000000010000000000000000000100000100000000000000010000000000010000,
    0x1000000000000000000000001000001000000000000000000000100010000000000000001000000000001,
    0x100000000000100000000000000010001000000000000000000000000,
    0x1000000010000000000000000000000010000000000000000000000000001000001000000000000000000,
    0x100000001000000000000000000000000000000000000000000000000010000010000000000000000,
    0x100000100000000000000000000000100000000010000000000000000010001000000000000,
    0x10000000000010000000000000001000100000000,
    0x1000000000000000000000000,
    0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x1000001000000000000000000000000000000000000000000000000000000000000000000000000000001,
    0x0,
    0x100000001000000000000000001000000000100000000000000000000000000000000000100000000,
    0x100000000000000000100000000010000000000000000000100000000000100000000,
    0x100000000000000010000010000000000000000000100000001000000000000000000000100000000010000,
    0x1000000000100000000000000000000000000000000000000000000000000000000,
    0x100000000000000010000000100000000000000000100000000010000000000000000000000000000,
    0x1000000010000000000000000000000010000000000000000010000000001000000000000000000010000,
    0x100000000010000000000000000010001000000000000000000010000000100000000000000000000,
    0x1000000010000000000000000000000000000000000000000,
    0x100000000010000000000000000010000010000000000000000010000000001000000000000,
    0x100000001000000000000000000010001000000000000000001000000000100000000,
    0x1000000000000000000010000000000010000000000000001000100000000000000000000010000010000,
    0x1000000000000000000000001000000000000000000000000000000000000000000000000000001000000,
    0x100000000000000000000000000000000010000000000000001000001000000000000000000010000,
    0x10000010000000000000000000000010000000001000000000000000001000100000000000000000000,
    0x1000000000001000000000000000000010000000000000000,
    0x0,
    0x0,
    0x0,
    0x100000000000100000000000000000000,
    0x10000000000010000000000000000,
    0x100000000000000000000000000000000000000000000000000000000000000000000000000,
    0x0,
    0x100000000010000000000000000000000000000000000000000000000000000000000000000,
    0x1000000000000000000000000000000000000000000000000000000000000000000000000,
    0x1000000000001,
    0x1000000000000000000000000000000000000000000000000000000000000,
    0x0,
    0x0,
    0x1000000000000000000000000000000000000000000000000,
    0x1000000000001000000000000000000000000000000000000000001000000000000000000,
    0x100000000000000000000000000000000000000000000000000000000000000000000,
    0x0,
    0x0,
    0x100000000000000000000000000000000000000000000000000000000,
    0x10000000000000000000000000000000000000000,
    0x0,
    0x0,
    0x0,
    0x101000000000100010000000001010000000000000000000000000000000000000000000000000000000000,
    0x100000000000000010000000000010000000000010000000000000000010000000001000000000000,
    0x1000000000000000100000000000100000000000000010000000000010001000000000100000000,
    0x100000000000001000000000000000001000001000100000000000100000100000100000001000001010000,
    0x101000000000000010000000000000000010000000001000000000000000100010000000100000000000001,
    0x100010000000000000100000000000000010000000000010000000001000001000001000000010000,
    0x1000000000100000000000001000000000000000100000000000100000000000000010000000001000000,
    0x1000000000000010000000000000001000000000000000100000000000100000000000100010000010000,
    0x10000000000000101000000000000000100000000000001000000000101000000000000000101000000,
    0x100000000010000000000000101000000000000010100000001000000000000000001000000000001000100,
    0x10000000001000000000000010100000000010001000000000001000000000000000001,
    0x10000000000010000000000000100000000000000010000000000000001000000000001000000000001,
    0x100000001000100000000010001010000000000000100000000000000010000000000010000000000,
    0x100000100000100000000000001000000000000000100000000000000000001000100010000,
    0x10000000001000000010001000000000100010100000000000000000100000000000001000000000100,
    0x100000000000000010001000000000000010000010001000000000000000001000000000000010000,
    0x1000000000100000000000100000100010000000001000000010000000000000100000000000000010000,
    0x100000000000000000100010000000100000000000001000000000000000100000000000000,
    0x1000000000000010001000000000001000001000001000000000000010100000000000001000000000001,
    0x1000000000101000000000000000001000000000001000000000000010000000000000001000100,
    0x10000000001000000000001000000000000000000010000000100000000000001000000,
    0x100000000000000010000000000010000000000000001000000000001000000000000010000000000000001,
    0x100000000000000000001000100010000000000010000000000000000000001000101000000000000,
    0x1000000000001000000010000010000000000000000010000000000010000000000000100000000,
    0x100000100000000010001000000010000000100000000000100000000000001000000,
    0x100000000000000000100000000010000000000000100000000000000000000010000000100000000000001,
    0x1000100000000000001000001000000000100010000000000000000010000000001000000000000,
    0x10000000000000001000000000001000000000000010000000000000000000100000000010000,
    0x1000001000000010000000000000000010000000100000000000001000001000000000100000000000100,
    0x1000000010000010100000000000001000000000000000001000000000100000000000000000001000000,
    0x100000001000000000000010000000000000000010000000000000001000000000001000000000100000100,
    0x100010000000001000101000000000000010000000000000000010000000001000000000000000001,
    0x100010000010000000000000100010000000000000100010000000000000100000000010000000001,
    0x100000001000100000000010001010000000000000100000000000000000001000000010000000000,
    0x100000000000000010000000100000000000001000001000000000000010100000000000001000100000001,
    0x100000000000100000000000000000100000000010000000000000100000000000000010000000000,
    0x10000000000000000000100000000000100010000000000010000000000000101000000000000010001,
    0x1000001000000000000000100000100000000000001000000000000000000010000000100000000,
    0x1000000000001000000000000000001000000000001000000000000010100000000000001010000010000,
    0x1000000000001000000000001000100000100000001000001000100000000000001000000000000,
    0x10000000000010000000000000001010000000001000000000000010000000000000001000000,
    0x100000000000000000100000000010000000000010000000001000000000100000001000000000000010000,
    0x1000000000000000001000000000100000000000000010001000000010000000000000101000000000000,
    0x10100010000000001000100000001000000000100000000000000000001000000010000000000,
    0x100000000000000010000000000010000000000000001000000000100000100000001000100,
    0x1000000000000000101000100000000010001000000010000000000010000000000000000010000000001,
    0x10000000000000000010000000001000000000000010000000000000000010000000000010000000000,
    0x100000000010100000000000001000000000100000100000001000100000000000000010000000100000000,
    0x10000000000000001000000000000000000000000010000000000000000000100000000000100,
    0x10000000000000001000000000100000000000001000000000000000000000000000100,
    0x10000000000000100000000000000000000000000000000000000000100000000000000000100000000,
    0x10000000000000100000000000000010000000001000000000000010000000000000001000000,
    0x100000000000000000000000001000000000000000100000000000100000000000001000000000000000001,
    0x1000000000100000100000001000100000000000001000000010000000000000100000100000000,
    0x10000000001000000000000010000000000000000010000000001000000000000010000000000,
    0x10000000000010001000000000100000000000000010000000100000000000001000001,
    0x1000000000000000100000000000100000000000001000000000000000100000000000100000000000001,
    0x10000000000000000000100000000000100000000000001000000000000000100000000010000000000,
    0x100010001000000010000010000010101000000000001010000000001000100000000010100000000,
    0x100000000010001000000000001000100000001000000010000000100000100000101000000000000010100,
    0x100000000010001000000000101000000000001010000000000000101000000010000000100000000,
    0x100000100000001000101010000000000010100000000010001000000000101000000000000010000000000,
    0x10001000000010000000001000001000000010001010000000000000101000000000100010000,
    0x100010000000001010000000000010101000000000001010000000100000000010000000100000000010001,
    0x1000100000000000101000000000100000000000001000000010000010001000000000000010100000000,
    0x101000100000001000001010000000100010100000000000001010000000001000100000000010000000001,
    0x100000000000101000100000000010001000001000000010000010001000000000100010000000000010000,
    0x1000100000001000000010000000100000000000101000000000000000000010100000100000100000001,
    0x100000100000001000101000001000000010001000000010000000001000001000000010001010000000000,
    0x101000000000001010000000000000001000100000000010001000000010000000100000100000000000001,
    0x100000000010000000001000100000000000000010101000001000001000000010001000000000100,
    0x1000100010000000001010000000100000000010000000100000000010001000000000000010100000001,
    0x100000000000001010001000000000100010000000100000000010001000000000000010100010001000001,
    0x100000000000101010000000000000101000000000100010000000001010001000000010101000000000001,
    0x10100000000010001000000000101000000000001010000000000000101000000000100010000000001,
    0x100010001000001000101000000000100010000000000000100000001010000010000010100000000,
    0x100000000000001010100000001000100000000010100000000000101000000000000010100000000000001,
    0x1000000000001010c010000000001010001000001000b01010000010100000000000101000000000001010a,
    0x100000000000001010000000100010100000100000001010000000001000d010001000100000000010001,
    0x10000010000010f01000101000000000001000000000100010100010e000000010100010000010001000000,
    0x100000000000001010000000100000001000001000000000000010011010001000100100101000000010001,
    0x108010100070001060101000000000000010100000001000100000000010100000000000101000000000001,
    0x105040103020000010101000100010001010009000100000101000001010100000000]
  pick := digits [0xa0a0a161212121212121212121212123232121202022d020202020239392d2d02023f3f0202020202020202,
    0x4747353506060606060606064545060616161616242424240202242402020202020202023232020216161616,
    0xc0c40400c0c0c0c0c0c0c0c0606060609091e1e1e1e2d2d1e1e1e1e06060606060606060a0a0a0a49490a35,
    0x9092626262609090404040404040413111111111111111111111111262611110c0c0c0c0c0c0c0c38383333,
    0x1919090913131313424213340909343423231323132309094d4d232313131919191909090909191909090909,
    0x808080800000000002b00000000050500002b2b05050505040404093b3b0404040433330404040413131919,
    0x10101010000010101010505000000000505010101011717010117171d1d1717050505051d1d05051d1d,
    0x1010101012f01010b0b0e0e0e0e1717010101010e0e010101010303010101012b2b080808081d1d00000000,
    0x707070707070707050507072e2e2e2e29292929484837371818181818181818464618180b0b2f2f17170101,
    0x1010000043434c4c01010b0b1010050500000005000000000000000005050000101010101010070007071020,
    0x444428280b2f0b0b20200b0b0b0b2a2a0b0b0b0b0b0b202010102020042a2a2a3e3e07070707070710100707,
    0xe0e0e0e252525254a4a25250e0e0e270e2727274b4b27271f1f1f1f3c3c1f360f0f363628281f280f280f0f,
    0xd0d0f0f0f0f0f0f0d0d0f0f0d0d14140f0f1414010101010d0d1b1b1b1b1b1b0d0d1b1b0d0d14141b1b1414,
    0x80822220808080a22223a3a151515151a1a1a1a1f1f1a1a1a1a0e0e14141a1a14140d0d41410d0d04040404,
    0x2c2c00000000080808082222030303033d3d03030003000003030303000000000a150a0a0808151515150808,
    0x15150a0a0a0a0a0a031c1c1c16161c03030330301c1c1c1c30303131313129292c032c2c0000000000000000,
    0x212121210a0a03030303212103030303]

theorem fanAboveForceGame_valid : fanAboveForceGame.Valid 1827 500 := by decide +kernel

theorem fanAboveForceGame_check : fanAboveForceGame.check 2 1 = true := by decide +kernel

/-! ## The bounds -/

/-- **Ratio `2` for every algorithm and every `θ ≥ 1827/500 = 3.654`.** -/
theorem fanAboveForce_ratio (A : Algorithm) (hsol : ∀ I : Instance, Solves A I) (θ : ℝ)
    (hθ : 1827 / 500 ≤ θ) : ∃ I : Instance, I.known.vartheta = θ ∧ (2 : ℝ) ≤ ratio A I := by
  simpa using FanAboveForceGame.ratio_ge_of_check fanAboveForceGame_valid (by norm_num) (by norm_num)
    fanAboveForceGame_check A hsol θ (by linarith) (by norm_num; linarith)

/-- **The same with `min(θ, 2)`, for some `θ` below `941/251`**: item (1) of the task. -/
theorem fanAboveForce_below : ∃ θ : ℝ, θ < 941 / 251 ∧ 2 < θ ∧ GamesLower θ (min θ 2) :=
  ⟨1827 / 500, by norm_num, by norm_num, fun A hsol => by
    rw [min_eq_right (by norm_num)]; exact fanAboveForce_ratio A hsol _ le_rfl⟩

/-- **A bound for every `θ ≥ 1`**, `2 min(1, θ / 3.654)`: the game, moved by `GamesLower.move`. -/
theorem fanAboveForce_lower {θ : ℝ} (hθ : 1 ≤ θ) : GamesLower θ (2 * min 1 (θ / (1827 / 500))) :=
  GamesLower.move (fun A hsol => fanAboveForce_ratio A hsol _ le_rfl) (by norm_num) hθ

/-- **[Gehnen2025Graph] Theorem 3 outside `(5/3, 1827/500)`**: the bound `min(ϑ, 2)` of row E2 holds at every instance with
`1 ≤ ϑ ≤ 5/3` or `ϑ ≥ 1827/500`.  The row itself asks for every `ϑ ≥ 1`. -/
theorem fanAboveForce_needsAt :
    RNeedsAt model_estimates.toModel model_estimates.q
      (fun w => (1 : ℝ) ≤ model_estimates.q w ∧
        (model_estimates.q w ≤ 5 / 3 ∨ 1827 / 500 ≤ model_estimates.q w))
      (fun w => min (model_estimates.q w) 2) := by
  intro alg hsol w₀ hw₀ hw ε hε
  rcases hw.2 with h | h
  · exact EstimatesReturn.needsAt_of_le_return alg hsol w₀ hw₀ ⟨hw.1, h⟩ ε hε
  · obtain ⟨I, h1, h2⟩ := fanAboveForce_ratio alg (fun I => hsol I trivial) _ h
    exact ⟨I, trivial, h1, ((sub_le_self _ hε.le).trans (min_le_right _ _)).trans h2⟩

end MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanAboveForce

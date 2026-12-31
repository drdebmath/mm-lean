module

public import MobilityMatters.Survey.OnlineExploration.Rows.EstimatesLowerTwo

@[expose] public section

/-!
# Online exploration, variant `estimates`: the bound `min(ϑ, 2)` for `ϑ ≥ 15/4`, and better bounds below

Continues `Rows/EstimatesLowerTwo.lean` (hub task #7375) on row E2,
`obligation_lb_Gehnen2025Graph_estimates_0`: no algorithm has a competitive ratio below
`min(ϑ, 2)` ([Gehnen2025Graph], Theorem 3, p. 7, and Remark 4, p. 9; `ϑ` is the paper's `α`).  The
proof in the paper has a gap (p. 8, finding 589, notes of hub task #6095).

**Row E2 is not proved here, and not refuted.**  Its bound was open for `3/2 < ϑ < 25/4`; it is
proved here for `ϑ ≥ 15/4` and stays open for `3/2 < ϑ < 15/4`, where only smaller bounds are proved.

## The argument (not the one of the paper)

Seven complete graphs with seven nodes and integer weights.  As in `EstimatesLowerTwo`, the
adversary fixes the weights at a node when the robot first visits it, as a function of the order of
the first visits, and a check goes through all 720 orders with lower bounds of the travelled weight;
at the end it compares the weight at `t` with an explicit offline walk.  The check of that file is
too slow for seven nodes (stopped after 4 minutes on one game).  `Compact.check` is a new check:
the adversary's answers are one packed number (`Compact.mask`), and the lower bounds are computed by
packed arithmetic that is not trusted, only tested (`Compact.clos` and the test at each arrival).
`Compact.Wins` states what a table of lower bounds must satisfy, `Compact.ratio_ge` proves that it
suffices for walks of any length, `Compact.wins_of_scan` that the check gives it.  The kernel
evaluates the check (`decide +kernel`, about 9 s per game).

The games come from a numerical search that alternates an exact minimax over the orders with a
linear program for the weights; the proofs do not rely on that search.

| source | Lean | status |
|---|---|---|
| (none) | `ratio_ge_seventeen_tenths`: ratio `301/200 > 3/2` for `θ ≥ 17/10` | PROVED |
| (none) | `ratio_ge_seven_quarters`: ratio `38/25` for `θ ≥ 7/4` | PROVED |
| (none) | `ratio_ge_two`: ratio `21/13` for `θ ≥ 2` (`14/9` in `EstimatesLowerTwo`) | PROVED |
| (none) | `ratio_ge_five_halves`: ratio `17/10` for `θ ≥ 5/2` | PROVED |
| (none) | `ratio_ge_three`: ratio `13/7` for `θ ≥ 3` (`7/4` in `EstimatesLowerTwo`) | PROVED |
| (none) | `ratio_ge_seven_halves`: ratio `49/25` for `θ ≥ 7/2` | PROVED |
| [Gehnen2025Graph] Thm 3 p. 7 for `ϑ ≥ 15/4` only | `ratio_ge_fifteen_quarters`: ratio `2` | PROVED |
| (none) | `needsAt_bound`: the best of these for each `ϑ ≥ 1` | PROVED |
| [Gehnen2025Graph] Thm 3 p. 7 for `ϑ ≤ 3/2` or `ϑ ≥ 15/4` only | `needsAt_min_two_of_outside` | PROVED |
| [Gehnen2025Graph] Thm 3 p. 7, Remark 4 p. 9 for all `ϑ ≥ 1` (row E2) | none | STATED ONLY: open for `3/2 < ϑ < 15/4` |
| an algorithm with ratio below `min(ϑ, 2)` for some `ϑ` | none | NOT STATED: neither found nor excluded |

Hypotheses.  The `ratio_ge_*` theorems assume that the algorithm explores every instance (`hsol`)
and the stated lower bound on `θ`, nothing else.  The `needsAt_*` theorems are over
`model_estimates`; `needsAt_bound` has the domain `1 ≤ ϑ` of the row and a smaller bound,
`needsAt_min_two_of_outside` the bound of the row and a smaller domain.
-/

namespace MobilityMatters.Survey.OnlineExploration.EstimatesMiddle

open MobilityMatters.Formalization
open MobilityMatters.Assemble.WeightEstimates
open MobilityMatters.Survey.OnlineExploration.EstimatesLowerTwo

/-! ## Arithmetic that the kernel evaluates fast -/

/-- `F a`, after the kernel has evaluated `a` to a numeral. -/
def force {α : Type} (a : ℕ) (F : ℕ → α) : α :=
  match a with
  | 0 => F 0
  | n + 1 => F (Nat.succ n)

theorem force_eq {α : Type} (a : ℕ) (F : ℕ → α) : force a F = F a := by cases a <;> rfl

/-- The entry `i` of a table of 32-bit numbers packed into one natural number. -/
def get (v i : ℕ) : ℕ := Nat.mod (Nat.shiftRight v (Nat.mul 32 i)) 4294967296

/-- The bit `i` of `v`. -/
def bit (v i : ℕ) : Bool := Nat.beq (Nat.mod (Nat.shiftRight v i) 2) 1

/-- The list `l` packed into one natural number, 32 bits per entry. -/
def pack : List ℕ → ℕ
  | [] => 0
  | a :: l => Nat.add a (Nat.mul 4294967296 (pack l))

/-- The entrywise minimum of two packed rows with entries below `2 ^ 31`; `K` holds the top bits.
Nothing is proved about it: `scan` checks its results. -/
def smin (K a b : ℕ) : ℕ :=
  force (Nat.sub (Nat.add a K) b) fun s => force (Nat.land s K) fun t =>
    Nat.sub a (Nat.land s (Nat.sub t (Nat.shiftRight t 31)))

/-- The position of `x` in a list. -/
def pos (x : ℕ) : List ℕ → ℕ
  | [] => 0
  | y :: l => bif Nat.beq y x then 0 else Nat.succ (pos x l)

/-- The list without `x`. -/
def rem (x : ℕ) : List ℕ → List ℕ
  | [] => []
  | y :: l => bif Nat.beq y x then rem x l else y :: rem x l

theorem mem_rem (x a : ℕ) : ∀ l : List ℕ, a ∈ rem x l ↔ a ∈ l ∧ a ≠ x
  | [] => by simp [rem]
  | y :: l => by
    have ih := mem_rem x a l
    by_cases h : y = x
    · subst h
      simp only [rem, Nat.beq_refl, Bool.cond_true, ih, List.mem_cons]
      tauto
    · have h' : Nat.beq y x = false := by
        rw [Bool.eq_false_iff]; intro h1; exact h (Nat.eq_of_beq_eq_true h1)
      simp only [rem, h', Bool.cond_false, ih, List.mem_cons]
      constructor
      · rintro (rfl | h1)
        · exact ⟨Or.inl rfl, h⟩
        · exact ⟨Or.inr h1.1, h1.2⟩
      · rintro ⟨rfl | h1, h2⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨h1, h2⟩

/-- The entry `i` of a list, if there is one. -/
def nth {α : Type} : List α → ℕ → Option α
  | [], _ => none
  | a :: _, 0 => some a
  | _ :: l, i + 1 => nth l i

theorem mem_of_nth {α : Type} (a : α) : ∀ (l : List α) (i : ℕ), nth l i = some a → a ∈ l
  | [], _, h => by simp [nth] at h
  | b :: l, 0, h => by
    simp only [nth, Option.some.injEq] at h
    simp [h]
  | b :: l, i + 1, h => List.mem_cons_of_mem _ (mem_of_nth a l i h)

/-! ## A game with a compact table of answers -/

/-- **A game with a compact adversary**: the graph, the weights `lo`, `hi` and the offline walks
are those of `Game`; `Game.tab` is not used.  The orders of first visits of the same length are
numbered (`rnk`); `msk` holds `n` bits per order, at the number plus `off l` when `l` nodes are
unvisited: the bit `y` says whether the edge from the newest node to the unvisited node `y` is dear.
`pick` holds 8 bits per complete order: the offline walk used there. -/
structure Compact extends Game where
  off : List ℕ
  msk : ℕ
  pick : ℕ

namespace Compact

variable (C : Compact)

/-- The number of an order of first visits with one more node `x`, from the unvisited nodes `u`
and the number `r` before that visit. -/
def rnk (u : List ℕ) (r x : ℕ) : ℕ := Nat.add (Nat.mul r u.length) (pos x u)

/-- The adversary's answers for the order with number `r` and `l` unvisited nodes. -/
def mask (l r : ℕ) : ℕ :=
  Nat.mod (Nat.shiftRight C.msk (Nat.mul C.n (Nat.add (C.off.getD l 0) r))) (Nat.pow 2 C.n)

/-- Whether the edge `{x, y}` is dear when the nodes are first visited in the order `o`, starting
with the unvisited nodes `u` and the number `r`: the answer at the first visited end node. -/
def hit : List ℕ → ℕ → List ℕ → ℕ → ℕ → Bool
  | _, _, [], _, _ => false
  | u, r, a :: o, x, y =>
    if a = x then bit (C.mask (rem a u).length (rnk u r a)) y
    else if a = y then bit (C.mask (rem a u).length (rnk u r a)) x
    else hit (rem a u) (rnk u r a) o x y

/-- **The weights** when the nodes are first visited in the order `o`. -/
def wt (o : List ℕ) (x y : ℕ) : ℕ :=
  bif C.hit (List.range C.n) 0 o x y then C.high x y else C.low x y

/-- The unvisited nodes and the number after the visits `o`. -/
def after : List ℕ → ℕ → List ℕ → List ℕ × ℕ
  | u, r, [] => (u, r)
  | u, r, a :: o => after (rem a u) (rnk u r a) o

/-- The weight of an offline walk for the weights `w`. -/
def cost (w : ℕ → ℕ → ℕ) : List ℕ → ℕ
  | a :: b :: l => w a b + cost w (b :: l)
  | _ => 0

variable {C}

theorem hit_symm (x y : ℕ) : ∀ (o u : List ℕ) (r : ℕ), C.hit u r o x y = C.hit u r o y x
  | [], _, _ => rfl
  | a :: o, u, r => by
    simp only [hit]
    rw [hit_symm x y o]
    split_ifs with h1 h2 <;> first | rfl | (subst h1; subst h2; rfl)

theorem hit_append (x y : ℕ) (l : List ℕ) : ∀ (o u : List ℕ) (r : ℕ), x ∈ o ∨ y ∈ o →
    C.hit u r (o ++ l) x y = C.hit u r o x y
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
    C.hit u r (o ++ [x]) x y =
      bit (C.mask (rem x (after u r o).1).length (rnk (after u r o).1 (after u r o).2 x)) y
  | [], u, r, _, _ => by simp [hit, after]
  | a :: o, u, r, hx, hy => by
    simp only [List.mem_cons, not_or] at hx hy
    simp only [List.cons_append, hit, after]
    rw [ite_eq_right (Ne.symm hx.1), ite_eq_right (Ne.symm hy.1), hit_new x y o _ _ hx.2 hy.2]

theorem after_append (x : ℕ) : ∀ (o u : List ℕ) (r : ℕ), after u r (o ++ [x]) =
    (rem x (after u r o).1, rnk (after u r o).1 (after u r o).2 x)
  | [], _, _ => rfl
  | a :: o, u, r => by simp only [List.cons_append, after]; exact after_append x o _ _

theorem wt_append (o l : List ℕ) (x y : ℕ) (h : x ∈ o ∨ y ∈ o) :
    C.wt (o ++ l) x y = C.wt o x y := by
  unfold wt; rw [hit_append x y l o _ 0 h]

theorem wt_symm {p q : ℕ} (hV : C.Valid p q) (o : List ℕ) (x y : Fin C.n) :
    C.wt o x y = C.wt o y x := by
  unfold wt; rw [hit_symm, (hV.2.1 x y).1, (hV.2.1 x y).2.1]

/-! ## Soundness of a table of lower bounds -/

/-- `g` is consistent with every move between visited nodes. -/
def Closed (C : Compact) (o : List ℕ) (g : ℕ → ℕ) : Prop :=
  ∀ p ∈ o, ∀ q ∈ o, p ≠ q → g q ≤ g p + C.wt o p q

/-- **The adversary keeps the ratio `P / Q`** after the first visits `o`, when `g` bounds the
travelled weight at each visited node from below. -/
inductive Wins (C : Compact) (P Q : ℕ) : List ℕ → (ℕ → ℕ) → Prop
  | leaf {o : List ℕ} {g : ℕ → ℕ} (hc : Closed C o g) (hall : ∀ x < C.n, x ∈ o)
      (T : List (Fin C.n)) (hT : T ∈ C.tours)
      (h : P * cost (C.wt o) (T.map Fin.val) ≤ Q * g C.t) : Wins C P Q o g
  | node {o : List ℕ} {g : ℕ → ℕ} (hc : Closed C o g) (hex : ∃ x < C.n, x ∉ o)
      (g' : ℕ → ℕ → ℕ) (h1 : ∀ x < C.n, x ∉ o → ∀ p ∈ o, g' x x ≤ g p + C.wt o p x)
      (h2 : ∀ x < C.n, x ∉ o → Wins C P Q (o ++ [x]) (g' x)) : Wins C P Q o g

theorem Wins.closed {P Q : ℕ} {o : List ℕ} {g : ℕ → ℕ} (h : Wins C P Q o g) : Closed C o g := by
  cases h <;> assumption

/-- **The adversary**: the true weights after the walk `h`. -/
noncomputable def pol {p q : ℕ} (hV : C.Valid p q) (h : List (Fin C.n)) : Sym2 (Fin C.n) → ℝ :=
  Sym2.lift ⟨fun x y => (C.wt (Game.ord h) x y : ℝ), fun x y => by
    exact congrArg Nat.cast (wt_symm hV (Game.ord h) x y)⟩

theorem pol_mk {p q : ℕ} (hV : C.Valid p q) (h : List (Fin C.n)) (x y : Fin C.n) :
    pol hV h s(x, y) = (C.wt (Game.ord h) x y : ℝ) := rfl

theorem pol_stable {p q : ℕ} (hV : C.Valid p q) (h : List (Fin C.n)) (v : Fin C.n)
    (e : Sym2 (Fin C.n)) (he : ∃ x ∈ h, x ∈ e) : pol hV (h ++ [v]) e = pol hV h e := by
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

theorem cost_eq {p q : ℕ} (hV : C.Valid p q) (h : List (Fin C.n)) : ∀ l : List (Fin C.n),
    walkWeight (pol hV h) l = (cost (C.wt (Game.ord h)) (l.map Fin.val) : ℝ)
  | [] => by simp [walkWeight, cost]
  | [_] => by simp [walkWeight, cost]
  | a :: b :: l => by
    have ih := cost_eq hV h (b :: l)
    simp only [List.map_cons] at ih
    simp only [walkWeight, List.map_cons, cost, Nat.cast_add]
    rw [ih, pol_mk]

/-- **Invariant**: after every walk some table `g` that still wins bounds the travelled weight at
the robot's node from below. -/
theorem wins_walk {p q P Q : ℕ} {g₀ : ℕ → ℕ} (hV : C.Valid p q)
    (hc : Wins C P Q [C.s.val] g₀) (h0 : g₀ C.s = 0) (h : List (Fin C.n)) :
    h.head? = some C.s → h.IsChain (· ≠ ·) →
    ∃ g, Wins C P Q (Game.ord h) g ∧ ∃ u, h.getLast? = some u ∧
      ((g u.val : ℕ) : ℝ) ≤ walkWeight (pol hV h) h := by
  induction h using List.reverseRecOn with
  | nil => intro h; simp at h
  | append_singleton h v ih =>
    intro hs hch
    rcases List.eq_nil_or_concat h with rfl | ⟨h', z, hz⟩
    · obtain rfl : v = C.s := by simpa using hs
      refine ⟨g₀, by simpa [Game.ord, Game.push] using hc, C.s, by simp, ?_⟩
      rw [h0]; simp [walkWeight]
    · have hne : h ≠ [] := by rw [hz]; simp
      have hs' : h.head? = some C.s := by
        rw [List.head?_append_of_ne_nil _ hne] at hs; exact hs
      rw [List.isChain_append] at hch
      obtain ⟨g, hf, u, hu, hg⟩ := ih hs' hch.1
      have huv : u ≠ v := hch.2.2 u (by simp [hu]) v (by simp)
      have huh : u ∈ h := List.mem_of_getLast? hu
      have huo : u.val ∈ Game.ord h := (Game.mem_ord _ _).2 huh
      have hw : walkWeight (pol hV (h ++ [v])) (h ++ [v]) =
          walkWeight (pol hV h) h + (C.wt (Game.ord h) u v : ℝ) := by
        rw [Game.walkWeight_concat _ v h u hu, pol_stable hV h v _ ⟨u, huh, by simp⟩, pol_mk]
        congr 1
        exact Game.walkWeight_congr h fun e he => pol_stable hV h v e he
      by_cases hv : v.val ∈ Game.ord h
      · refine ⟨g, ?_, v, by simp, ?_⟩
        · rw [Game.ord_append, Game.push, ite_eq_left hv]; exact hf
        · have h4 := hf.closed _ huo _ hv fun h => huv (Fin.ext h)
          have h5 : ((g v.val : ℕ) : ℝ) ≤ (g u.val : ℕ) + (C.wt (Game.ord h) u v : ℕ) := by
            exact_mod_cast h4
          rw [hw]; linarith
      · cases hf with
        | leaf _ hall => exact absurd (hall v.val v.isLt) hv
        | node _ _ g' h1 h2 =>
          refine ⟨g' v, ?_, v, by simp, ?_⟩
          · rw [Game.ord_append, Game.push, ite_eq_right hv]; exact h2 _ v.isLt hv
          · have h5 : ((g' v.val v.val : ℕ) : ℝ) ≤
                (g u.val : ℕ) + (C.wt (Game.ord h) u v : ℕ) := by
              exact_mod_cast h1 _ v.isLt hv _ huo
            rw [hw]; linarith

/-- **Soundness**: if the adversary keeps `P / Q` in a game with interval ratio `p / q`, then for
every `θ ≥ p / q` every algorithm that explores all instances has ratio at least `P / Q` on an
instance with `ϑ = θ`. -/
theorem ratio_ge {p q P Q : ℕ} {g₀ : ℕ → ℕ} (hV : C.Valid p q) (hq : 0 < q) (hQ : 0 < Q)
    (hc : Wins C P Q [C.s.val] g₀) (h0 : g₀ C.s = 0)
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
      have b1 : (0 : ℝ) < C.low x y := Nat.cast_pos.2 a1
      have b2 : (C.low x y : ℝ) ≤ C.high x y := Nat.cast_le.2 a2
      have b3 : (q : ℝ) * C.high x y ≤ p * C.low x y := by exact_mod_cast a3
      rw [div_le_iff₀ hq'] at hθ
      have b4 : (C.high x y : ℝ) ≤ θ * C.low x y := by
        refine le_of_mul_le_mul_left (b3.trans ?_) hq'
        nlinarith
      show (C.low x y : ℝ) ≤ (C.wt (Game.ord h) x y : ℝ) ∧
        (C.wt (Game.ord h) x y : ℝ) ≤ θ * C.low x y
      unfold wt
      cases C.hit (List.range C.n) 0 (Game.ord h) x y
      · exact ⟨le_rfl, by simp only [Bool.cond_false]; nlinarith⟩
      · exact ⟨b2, b4⟩
  obtain ⟨h, ⟨d1, d2⟩, d3, d4, d5⟩ := EstimatesLower.adaptive_instance A (Game.known hV θ hθ1)
    (pol hV) hmem (fun h v e he => pol_stable hV h v e he) hsol
  have d4' : h.IsChain (· ≠ ·) := d4
  obtain ⟨g, hf, u, hu, hg⟩ := wins_walk hV hc h0 h d3 d4'
  have hut : u = C.t := by
    rw [List.getLastD_eq_getLast?, hu] at d1; exact d1
  subst hut
  refine ⟨⟨Game.known hV θ hθ1, pol hV h, hmem h⟩, Game.known_vartheta hV θ hθ1, ?_⟩
  obtain ⟨T, hT, hle⟩ : ∃ T ∈ C.tours,
      P * cost (C.wt (Game.ord h)) (T.map Fin.val) ≤ Q * g C.t := by
    cases hf with
    | leaf _ _ T hT h => exact ⟨T, hT, h⟩
    | node _ hex =>
      obtain ⟨x, hx, hxo⟩ := hex
      exact absurd ((Game.mem_ord ⟨x, hx⟩ h).2 (d2 ⟨x, hx⟩)) hxo
  obtain ⟨t1, t2, t3, t4⟩ := hV.2.2 T hT
  have hge0 : ∀ l : List (Fin C.n), 0 ≤ walkWeight (pol hV h) l := fun l => by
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
      have r1 : (C.low x y : ℝ) ≤ pol hV h s(x, y) := (hmem h s(x, y) q4).1
      have r2 : (1 : ℝ) ≤ C.low x y := by exact_mod_cast ((hV.2.1 x y).2.2 q4).1
      have r3 := hge0 (y :: l)
      show 1 ≤ pol hV h s(x, y) + walkWeight (pol hV h) (y :: l)
      linarith
  unfold ratio
  rw [div_le_div_iff₀ hQ' hpos, d5]
  rw [cost_eq] at hopt
  have hle' : (P : ℝ) * cost (C.wt (Game.ord h)) (T.map Fin.val) ≤ Q * (g C.t.val : ℕ) := by
    exact_mod_cast hle
  have e1 := mul_le_mul_of_nonneg_left hopt (Nat.cast_nonneg (α := ℝ) P)
  have e2 := mul_le_mul_of_nonneg_left hg hQ'.le
  calc (P : ℝ) * opt ⟨Game.known hV θ hθ1, pol hV h, hmem h⟩ ≤ Q * walkWeight (pol hV h) h :=
        e1.trans (hle'.trans e2)
    _ = _ := mul_comm _ _

/-! ## The check -/

/-- A visited node `p` with the adversary's answers `m` at it and a packed row `d` of distances to
the visited nodes (`d` is a guess that the check does not trust). -/
structure Entry where
  p : ℕ
  m : ℕ
  d : ℕ

/-- The constants of a check: the packed weights and two masks for `smin`. -/
structure Const where
  L : ℕ
  H : ℕ
  J : ℕ
  K : ℕ

variable (C) (c : Const)

/-- The weight of the edge from the visited node of `e` to a node `y` that was visited later. -/
def ew (e : Entry) (y : ℕ) : ℕ :=
  force (Nat.add (Nat.mul e.p C.n) y) fun i => bif bit e.m y then get c.H i else get c.L i

/-- The weight of the edge `{a, b}`, from its first visited end node. -/
def look : List Entry → ℕ → ℕ → ℕ
  | [], _, _ => 0
  | e :: l, a, b => bif Nat.beq e.p a then C.ew c e b else bif Nat.beq e.p b then C.ew c e a
    else look l a b

/-- All moves between visited nodes are consistent with the packed table `G`. -/
def clos (G : ℕ) : List Entry → Bool
  | [] => true
  | e :: l => (force (get G e.p) fun a => l.all fun e' => force (C.ew c e e'.p) fun w =>
      force (get G e'.p) fun b => Nat.ble b (Nat.add a w) && Nat.ble a (Nat.add b w)) && clos G l

/-- The weight of an offline walk. -/
def tourCost (st : List Entry) : List (Fin C.n) → ℕ
  | a :: b :: l => Nat.add (force a.val fun a => force b.val fun b => C.look c st a b)
      (tourCost st (b :: l))
  | _ => 0

/-- The guessed row of distances from the new node `x`. -/
def row (x : ℕ) : List Entry → ℕ → ℕ
  | [], v => Nat.sub v (Nat.shiftLeft (get v x) (Nat.mul 32 x))
  | e :: l, v => force (smin c.K v (Nat.add (Nat.mul (C.ew c e x) c.J) e.d)) fun v => row x l v

/-- The least travelled weight at the new node `x`. -/
def arr (G x : ℕ) : List Entry → ℕ → ℕ
  | [], v => v
  | e :: l, v => force (Nat.add (get G e.p) (C.ew c e x)) fun a =>
      force (bif Nat.ble a v then a else v) fun v => arr G x l v

/-- The guessed rows of distances with the new row `d`, passed to `F`. -/
def upd (d : ℕ) : List Entry → (List Entry → Bool) → Bool
  | [], F => F []
  | e :: l, F => force (smin c.K e.d (Nat.add (Nat.mul (get d e.p) c.J) d)) fun v =>
      upd d l fun l' => F (⟨e.p, e.m, v⟩ :: l')

/-- **The check** of the ratio `P / Q`: goes through all orders of first visits. -/
def scan (P Q : ℕ) : ℕ → List Entry → List ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _ => false
  | f + 1, st, u, r, G => C.clos c G st &&
    match u with
    | [] =>
      match nth C.tours (Nat.mod (Nat.shiftRight C.pick (Nat.mul 8 r)) 256) with
      | none => false
      | some T => Nat.ble (Nat.mul P (C.tourCost c st T)) (Nat.mul Q (get G C.t))
    | a :: u' => (a :: u').all fun x =>
      force (rnk (a :: u') r x) fun r' => force (C.mask (rem x (a :: u')).length r') fun m =>
      force (C.row c x st (Nat.mul 268435456 c.J)) fun d =>
      force (Nat.add (Nat.mul (C.arr c G x st 268435456) c.J) d) fun G' =>
      (force (get G' x) fun b => st.all fun e => Nat.ble b (Nat.add (get G e.p) (C.ew c e x))) &&
      upd c d st fun st' => scan P Q f (st' ++ [⟨x, m, d⟩]) (rem x (a :: u')) r' G'

/-- The first row of guessed distances, at the start `s`. -/
def start (J s : ℕ) : ℕ :=
  Nat.sub (Nat.mul 268435456 J) (Nat.shiftLeft 268435456 (Nat.mul 32 s))

/-- The whole check: the packed weights are the weights, and `scan` succeeds from `s`. -/
def check (P Q : ℕ) : Bool :=
  force (pack C.lo) fun L => force (pack C.hi) fun H =>
  force (Nat.div (Nat.sub (Nat.pow 4294967296 C.n) 1) 4294967295) fun J =>
  force (Nat.mul 2147483648 J) fun K =>
  ((List.range C.n).all fun x => (List.range C.n).all fun y =>
    Nat.beq (get L (Nat.add (Nat.mul x C.n) y)) (C.low x y) &&
    Nat.beq (get H (Nat.add (Nat.mul x C.n) y)) (C.high x y)) &&
  force (rnk (List.range C.n) 0 C.s) fun r =>
  force (C.mask (rem C.s (List.range C.n)).length r) fun m => force (start J C.s) fun d =>
  C.scan ⟨L, H, J, K⟩ P Q C.n [⟨C.s, m, d⟩] (rem C.s (List.range C.n)) r 0

/-! ## Soundness of the check -/

variable {C} {c}

/-- The packed weights are the weights of the game. -/
def Packed (C : Compact) (c : Const) : Prop := ∀ x < C.n, ∀ y < C.n,
  get c.L (x * C.n + y) = C.low x y ∧ get c.H (x * C.n + y) = C.high x y

/-- The visited nodes in the order of their first visits. -/
def ps (st : List Entry) : List ℕ := st.map Entry.p

/-- Each entry of `st` knows the weights `w` towards the nodes that are neither in `S` nor before
it in `st`. -/
def Inv (C : Compact) (c : Const) (w : ℕ → ℕ → ℕ) : List ℕ → List Entry → Prop
  | _, [] => True
  | S, e :: l => (∀ y < C.n, y ≠ e.p → y ∉ S → C.ew c e y = w e.p y) ∧ Inv C c w (e.p :: S) l

theorem inv_congr {w w' : ℕ → ℕ → ℕ} : ∀ (l : List Entry) (S : List ℕ),
    (∀ a ∈ ps l, ∀ y, w a y = w' a y) → Inv C c w S l → Inv C c w' S l
  | [], _, _, _ => trivial
  | e :: l, S, h, hi => ⟨fun y h1 h2 h3 => (hi.1 y h1 h2 h3).trans (h _ (by simp [ps]) y),
      inv_congr l _ (fun a ha => h a (List.mem_cons_of_mem _ ha)) hi.2⟩

theorem inv_append {w : ℕ → ℕ → ℕ} (e : Entry) : ∀ (l : List Entry) (S : List ℕ),
    Inv C c w S l → (∀ y < C.n, y ≠ e.p → y ∉ S → y ∉ ps l → C.ew c e y = w e.p y) →
    Inv C c w S (l ++ [e])
  | [], _, _, h => ⟨fun y h1 h2 h3 => h y h1 h2 h3 (by simp [ps]), trivial⟩
  | a :: l, S, hi, h => ⟨hi.1, inv_append e l _ hi.2 fun y h1 h2 h3 h4 => by
      simp only [List.mem_cons, not_or] at h3
      refine h y h1 h2 h3.2 ?_
      simp only [ps, List.map_cons, List.mem_cons, not_or]
      exact ⟨h3.1, h4⟩⟩

/-- `Inv` depends only on the nodes and the answers of the entries. -/
theorem inv_data {w : ℕ → ℕ → ℕ} : ∀ (l l' : List Entry) (S : List ℕ),
    l'.map (fun e => (e.p, e.m)) = l.map (fun e => (e.p, e.m)) → Inv C c w S l → Inv C c w S l'
  | [], [], _, _, _ => trivial
  | [], _ :: _, _, h, _ => by simp at h
  | _ :: _, [], _, h, _ => by simp at h
  | e :: l, e' :: l', S, h, hi => by
    simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq] at h
    have h1 : ∀ y, C.ew c e' y = C.ew c e y := fun y => by unfold ew; rw [h.1.1, h.1.2]
    refine ⟨fun y a1 a2 a3 => ?_, ?_⟩
    · rw [h1, h.1.1]; exact hi.1 y a1 (h.1.1 ▸ a2) a3
    · rw [h.1.1]; exact inv_data l l' _ h.2 hi.2

theorem inv_ew {w : ℕ → ℕ → ℕ} (x : ℕ) (hx : x < C.n) : ∀ (l : List Entry) (S : List ℕ),
    Inv C c w S l → x ∉ S → x ∉ ps l → ∀ e ∈ l, C.ew c e x = w e.p x
  | [], _, _, _, _, _, he => by simp at he
  | a :: l, S, hi, h1, h2, e, he => by
    simp only [ps, List.map_cons, List.mem_cons, not_or] at h2
    rcases List.mem_cons.1 he with rfl | he
    · exact hi.1 x hx h2.1 h1
    · exact inv_ew x hx l _ hi.2 (by simp only [List.mem_cons, not_or]; exact ⟨h2.1, h1⟩) h2.2 e he

theorem look_eq {w : ℕ → ℕ → ℕ} {a b : ℕ} (ha : a < C.n) (hb : b < C.n) (hab : a ≠ b)
    (hs : w a b = w b a) : ∀ (l : List Entry) (S : List ℕ), Inv C c w S l → a ∉ S → b ∉ S →
    a ∈ ps l → C.look c l a b = w a b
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
    Inv C c w S l → (∀ a ∈ ps l, a < C.n ∧ a ∉ S) → (ps l).Nodup → C.clos c G l = true →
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
      have k4 : C.ew c e e'.p = w e.p e'.p :=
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

theorem tourCost_eq {w : ℕ → ℕ → ℕ} {st : List Entry} (hi : Inv C c w [] st)
    (hs : ∀ a b : Fin C.n, w a b = w b a) (hall : ∀ x < C.n, x ∈ ps st) :
    ∀ T : List (Fin C.n), T.IsChain (· ≠ ·) → C.tourCost c st T = cost w (T.map Fin.val)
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

theorem upd_spec (d : ℕ) : ∀ (l : List Entry) (F : List Entry → Bool), ∃ l',
    upd c d l F = F l' ∧ l'.map (fun e => (e.p, e.m)) = l.map (fun e => (e.p, e.m))
  | [], F => ⟨[], rfl, rfl⟩
  | e :: l, F => by
    simp only [upd, force_eq]
    obtain ⟨l', h1, h2⟩ := upd_spec d l
      fun l' => F (⟨e.p, e.m, smin c.K e.d (Nat.add (Nat.mul (get d e.p) c.J) d)⟩ :: l')
    exact ⟨_, h1, by simp [h2]⟩

theorem ps_data {l l' : List Entry}
    (h : l'.map (fun e => (e.p, e.m)) = l.map (fun e => (e.p, e.m))) : ps l' = ps l := by
  have := congrArg (List.map Prod.fst) h
  simpa [ps, List.map_map, Function.comp_def] using this

theorem ew_eq (hP : Packed C c) (o : List ℕ) (x m d y : ℕ) (hx : x < C.n) (hy : y < C.n)
    (h : bit m y = C.hit (List.range C.n) 0 o x y) : C.ew c ⟨x, m, d⟩ y = C.wt o x y := by
  obtain ⟨h1, h2⟩ := hP x hx y hy
  unfold ew wt
  rw [force_eq, ← h]
  show (bif bit m y then get c.H (x * C.n + y) else get c.L (x * C.n + y)) = _
  rw [h1, h2]

/-- **The check gives the adversary's guarantee.** -/
theorem wins_of_scan {p q P Q : ℕ} (hV : C.Valid p q) (hP : Packed C c) :
    ∀ (f : ℕ) (st : List Entry) (u : List ℕ) (r G : ℕ), Inv C c (C.wt (ps st)) [] st →
      (∀ a ∈ ps st, a < C.n) → (ps st).Nodup → (∀ x, x ∈ u ↔ x < C.n ∧ x ∉ ps st) →
      after (List.range C.n) 0 (ps st) = (u, r) → C.scan c P Q f st u r G = true →
      Wins C P Q (ps st) (get G)
  | 0, _, _, _, _, _, _, _, _, _, h => by simp [scan] at h
  | f + 1, st, u, r, G, hi, hlt, hnd, hu, haf, h => by
    unfold scan at h
    obtain ⟨hcl, h⟩ := Bool.and_eq_true_iff.1 h
    have hsy : ∀ (o : List ℕ) (a b : ℕ), a < C.n → b < C.n → C.wt o a b = C.wt o b a :=
      fun o a b ha hb => wt_symm hV o ⟨a, ha⟩ ⟨b, hb⟩
    have hclosed : Closed C (ps st) (get G) :=
      clos_spec st [] hi (fun a ha => ⟨hlt a ha, by simp⟩) hnd hcl
        fun a ha b hb => hsy _ a b (hlt a ha) (hlt b hb)
    cases u with
    | nil =>
      have hall : ∀ x < C.n, x ∈ ps st := fun x hx => by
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
      have key : ∀ x, x < C.n → x ∉ ps st → ∃ g' : ℕ → ℕ,
          (∀ b ∈ ps st, g' x ≤ get G b + C.wt (ps st) b x) ∧ Wins C P Q (ps st ++ [x]) g' := by
        intro x hx hxo
        have h1 := h x ((hu x).2 ⟨hx, hxo⟩)
        obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h1
        refine ⟨get (Nat.add (Nat.mul (C.arr c G x st 268435456) c.J)
          (C.row c x st (Nat.mul 268435456 c.J))), fun b hb => ?_, ?_⟩
        rotate_left
        · obtain ⟨st', e1, e2⟩ := upd_spec (c := c) (C.row c x st (Nat.mul 268435456 c.J)) st
            fun st' => C.scan c P Q f (st' ++ [⟨x, C.mask (rem x (a :: u')).length
              (rnk (a :: u') r x), C.row c x st (Nat.mul 268435456 c.J)⟩]) (rem x (a :: u'))
              (rnk (a :: u') r x) (Nat.add (Nat.mul (C.arr c G x st 268435456) c.J)
              (C.row c x st (Nat.mul 268435456 c.J)))
          rw [e1] at h2
          have hps := ps_data e2
          have hpa : ps (st' ++ [⟨x, C.mask (rem x (a :: u')).length (rnk (a :: u') r x),
              C.row c x st (Nat.mul 268435456 c.J)⟩]) = ps st ++ [x] := by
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
      have key' : ∀ x, ∃ g' : ℕ → ℕ, x < C.n → x ∉ ps st →
          (∀ b ∈ ps st, g' x ≤ get G b + C.wt (ps st) b x) ∧ Wins C P Q (ps st ++ [x]) g' := by
        intro x
        by_cases hx : x < C.n ∧ x ∉ ps st
        · obtain ⟨g', hg⟩ := key x hx.1 hx.2
          exact ⟨g', fun _ _ => hg⟩
        · exact ⟨get G, fun h1 h2 => absurd ⟨h1, h2⟩ hx⟩
      choose g' hg using key'
      exact Wins.node hclosed ⟨a, (hu a).1 (by simp)⟩ g' (fun x h1 h2 => (hg x h1 h2).1)
        fun x h1 h2 => (hg x h1 h2).2

/-- **Soundness of the check**, with `ratio_ge`: the ratio `P / Q` for every `θ ≥ p / q`. -/
theorem ratio_ge_of_check {p q P Q : ℕ} (hV : C.Valid p q) (hq : 0 < q) (hQ : 0 < Q)
    (hc : C.check P Q = true) (A : Algorithm) (hsol : ∀ I : Instance, Solves A I) (θ : ℝ)
    (hθ1 : 1 ≤ θ) (hθ : (p : ℝ) / q ≤ θ) :
    ∃ I : Instance, I.known.vartheta = θ ∧ (P : ℝ) / Q ≤ ratio A I := by
  unfold check at hc
  simp only [force_eq] at hc
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 hc
  have hP : Packed C ⟨pack C.lo, pack C.hi,
      Nat.div (Nat.sub (Nat.pow 4294967296 C.n) 1) 4294967295, Nat.mul 2147483648
        (Nat.div (Nat.sub (Nat.pow 4294967296 C.n) 1) 4294967295)⟩ := by
    intro x hx y hy
    have h3 := List.all_eq_true.1 (List.all_eq_true.1 h1 x (List.mem_range.2 hx)) y
      (List.mem_range.2 hy)
    obtain ⟨h4, h5⟩ := Bool.and_eq_true_iff.1 h3
    exact ⟨Nat.eq_of_beq_eq_true h4, Nat.eq_of_beq_eq_true h5⟩
  have hw := wins_of_scan (P := P) (Q := Q) hV hP C.n _ _ _ _ ?_ ?_ ?_ ?_ ?_ h2
  · exact ratio_ge hV hq hQ hw (by simp [get]) A hsol θ hθ1 hθ
  · refine ⟨fun y hy hys _ => ew_eq hP _ C.s _ _ y C.s.isLt hy ?_, trivial⟩
    have := hit_new (C := C) C.s y [] (List.range C.n) 0 (by simp) (by simp)
    simpa [ps, after] using this.symm
  · simp [ps]
  · simp [ps]
  · intro x; rw [mem_rem, List.mem_range]; simp [ps]
  · simp [ps, after]

end Compact

/-! ## The seven games -/

/-- A natural number from its digits in base `2 ^ 352`, the lowest first. -/
def digits : List ℕ → ℕ
  | [] => 0
  | a :: l => Nat.add a (Nat.mul (Nat.pow 2 352) (digits l))

/-- **The game at `θ = 17/10`**, seven nodes, ratio `301/200`. -/
def gameSeventeen : Compact where
  n := 7
  s := 0
  t := 6
  lo := [0, 4404, 2020, 4080, 4390, 1496, 5660,
    4404, 0, 2660, 3860, 560, 1010, 6430,
    2020, 2660, 0, 940, 3220, 8000, 6670,
    4080, 3860, 940, 0, 2830, 2850, 6280,
    4390, 560, 3220, 2830, 0, 1150, 5870,
    1496, 1010, 8000, 2850, 1150, 0, 6850,
    5660, 6430, 6670, 6280, 5870, 6850, 0]
  hi := [0, 4404, 3434, 6936, 7463, 1496, 9622,
    4404, 0, 4522, 6562, 952, 1717, 10931,
    3434, 4522, 0, 1598, 5474, 13600, 11339,
    6936, 6562, 1598, 0, 4811, 4845, 10676,
    7463, 952, 5474, 4811, 0, 1955, 9979,
    1496, 1717, 13600, 4845, 1955, 0, 11645,
    9622, 10931, 11339, 10676, 9979, 11645, 0]
  tab := []
  tours := [[0, 5, 4, 1, 2, 3, 6], [0, 2, 3, 5, 1, 4, 6], [0, 5, 1, 4, 3, 2, 6], [0, 5, 1, 4, 2, 3, 6],
    [0, 2, 3, 4, 1, 5, 6], [0, 2, 3, 5, 4, 1, 6], [0, 2, 3, 2, 1, 4, 1, 5, 6],
    [0, 5, 1, 4, 1, 2, 3, 6], [0, 5, 4, 1, 2, 3, 2, 6], [0, 2, 3, 2, 0, 5, 1, 4, 1, 6]]
  off := [0, 517, 157, 37, 7, 1, 0, 0]
  msk := digits [0x28288913030a181830a18181850c1830303a142a8a2460c181850c183030a1819506141660c0e2a686963250,
    0x8198301448c1814894282489830308583030a11301850c1818144a828148b030850b030a18181850c1818194,
    0xa141448c181850c181850c180c2860c0c850a214884a818904a818191240c48a140c89222248983028918302,
    0x401042010210080840804448082040410201040808408082040410201040808408082040410100c2860c0c48,
    0x804408082040402101040808408082140410201040808082080420410100820404204041020208100820404,
    0x104080840808204041030104080840808204041020082040420404102020810082040440804204020208084,
    0x4102008408044080820204101004204022040410202081004204024080420402102004408024080820404102,
    0x210202080410202204021020108100410202408022040101200440802408082040410200840804408082040,
    0x202081010408041020202802204011020042040202084214020108082040440104204020220082040440804,
    0x2022040210201081004204022040410202081008204042040410202081008204042040410202081004102021,
    0x800200000000000000000000000000000000000000800000410202102020810104080410,
    0x20000002000800000000020000000000000000080020000000000800000000020000000000000000000000,
    0x8002000000200080000008002000000000000000000000000000000000000000000000000000000000008,
    0x800200000020008000000800200000000000000000800200000020008000000800200000000000000,
    0x20000002000800000080020000000000,
    0x8002000000200080000008002000000000000000008000000000200000000000000000000,
    0x200000000000000000800200000000000000000000200000000000000000800000,
    0x80020000000000000000000000000000000000000000000000000000000000000,
    0x200080000,
    0x8000000800200000000000000000000000000000000000000000000000000000000000800000000020000,
    0x2000800000080020000000000000000000020000002000800000000000000000000000000080020000002,
    0x8000000000200000000008002000000000000000000002000]
  pick := digits [0x20001000000020004000000020002000000000000000000030001000000030004000000000003,
    0x1000100000001010200000000000000000000000100010001000100000001000100000001000100000000,
    0x400000000000000000000000000000000000000000000000000000000000000000000000000000001,
    0x40000000000000000000000000000000000000000000000000000000000000000000000010000,
    0x1000100000000000000000001000000000000000000000004000400000000,
    0x0,
    0x3000000000000,
    0x700000003000000000000,
    0x30000000000040000000000000000000400060000000200080000000000000000000000000000,
    0x30003000000000000000000000002000000090006000000000000000000000000000000000000,
    0x1000300000000000000000000000000000000000000000000000000000000000000000000000200000000,
    0x500050000000300030000000100010000000000000101000100010000010101020000,
    0x1010001000000010001010100010001000000000000000000020105010200020002000000010002]

theorem gameSeventeen_valid : gameSeventeen.Valid 17 10 := by decide +kernel

theorem gameSeventeen_check : gameSeventeen.check 301 200 = true := by decide +kernel

/-- **The game at `θ = 7/4`**, seven nodes, ratio `38/25`. -/
def gameSevenFour : Compact where
  n := 7
  s := 0
  t := 6
  lo := [0, 278, 128, 306, 337, 100, 332,
    278, 0, 164, 236, 36, 60, 384,
    128, 164, 0, 64, 256, 136, 400,
    306, 236, 64, 0, 172, 176, 368,
    337, 36, 256, 172, 0, 68, 348,
    100, 60, 136, 176, 68, 0, 388,
    332, 384, 400, 368, 348, 388, 0]
  hi := [0, 278, 224, 306, 337, 100, 581,
    278, 0, 287, 413, 63, 105, 672,
    224, 287, 0, 112, 448, 238, 700,
    306, 413, 112, 0, 301, 308, 644,
    337, 63, 448, 301, 0, 119, 609,
    100, 105, 238, 308, 119, 0, 679,
    581, 672, 700, 644, 609, 679, 0]
  tab := []
  tours := [[0, 5, 4, 1, 2, 3, 6], [0, 5, 1, 4, 3, 2, 6], [0, 2, 3, 5, 1, 4, 6], [0, 2, 3, 4, 1, 5, 6],
    [0, 2, 3, 5, 4, 1, 6], [0, 5, 2, 3, 1, 4, 6], [0, 2, 3, 2, 5, 1, 4, 1, 6],
    [0, 5, 1, 4, 1, 2, 3, 6], [0, 2, 3, 4, 1, 4, 5, 4, 6], [0, 2, 3, 1, 4, 5, 6],
    [0, 5, 4, 1, 3, 2, 6], [0, 5, 1, 4, 2, 3, 6]]
  off := [0, 517, 157, 37, 7, 1, 0, 0]
  msk := digits [0x28281983030a183030a18181850c1830303a150a8a2460c091850c0c3030a1819506143060c0e2a68c9a3440,
    0x8890301448c1814884a824890b030a182030a18281850c1818144a828148b030850b030a18181850c1818191,
    0xa141448c181850c181850c180c2860c0c850a214884a818904a818191240c48a140c8920624888b028908b02,
    0x408040210202080840804408080220402101040808408082040410201040808408082040410100c2860c0c48,
    0x804408082040402101040808408082160410201040808082080420410100820404204041020208100820404,
    0x104080840808204041430104080804208022040410082040420404102020810082040440804204020208084,
    0x4102008408044080820204102004204022040410202081004204024008420402010804408020208801404011,
    0x210202080410202204021020108100410202028020140110200440802408082040410200840804408082020,
    0x202081010408041020202802204011020042040202084214020108082040440804204020208082040440804,
    0x2022040210201081004204022040410202081008204042040410202081008204042040410202081004102021,
    0x800200410202102020810104080410,
    0x20000002000800000000020000000000000000080020000000000800000000020000000000000000000000,
    0x8002000000200080000008002000000000000000000000000000000000000000000000000000000000008,
    0x800200000020008000000800200000000000000000800200000020008000000800200000000000000,
    0x20000002000800000080020000000000,
    0x8002000000200080000008002000000000000000008002000000200080000008002000000,
    0x8000000800000000000000000000000000000020000000000800200,
    0x80020000002000800000000020000000000000000000000000000000000000000,
    0x8002000000000000000000000000000200080000000000000000000000000000000000000000080000,
    0x8000000000200000000000000000000000000000000000000000000000000000000000800000000000000,
    0x2000800000080020000000000000000000000000002000800000080000000000000000000080020000002,
    0x8000000000200000000008002000000000000000000002000]
  pick := digits [0x2000000010003000000080003000000000000000000000002000000000003000000000000,
    0x2000200000002010100000000000000000000000000000003000300000001000100000000000000000000,
    0x300000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x30000000000000000000000000000000000000000000000000000000000000000000000020000,
    0x2000200000000000000000002000000000000000000000003000300000000,
    0x500010000000300010000000300050000000000000000000000000000000000000000,
    0x10101000000030003000000030001000000000000000000010001000000010001000000010001,
    0x6010100000001000100000005000100000000,
    0x90000000000010001000400040000000401040000000400040000000000000000,
    0x70001000600060000000000000000000000010000000100010000000a0003000000000000000000000000,
    0x2000b00000000000000000000000000000000000000000000000000000000000000000001000100000007,
    0x400000000000000070000000200000000000000000102000200020000010201010000,
    0x1020002000000020002010100020002000000000000000001010104010100010001000001020001]

theorem gameSevenFour_valid : gameSevenFour.Valid 7 4 := by decide +kernel

theorem gameSevenFour_check : gameSevenFour.check 38 25 = true := by decide +kernel

/-- **The game at `θ = 2`**, seven nodes, ratio `21/13`. -/
def gameTwo : Compact where
  n := 7
  s := 0
  t := 6
  lo := [0, 2, 10, 7, 2, 10, 7,
    2, 0, 4, 4, 4, 4, 8,
    10, 4, 0, 4, 4, 4, 8,
    7, 4, 4, 0, 4, 4, 8,
    2, 4, 4, 4, 0, 4, 8,
    10, 4, 4, 4, 4, 0, 8,
    7, 8, 8, 8, 8, 8, 0]
  hi := [0, 2, 10, 14, 4, 10, 14,
    2, 0, 8, 8, 4, 8, 16,
    10, 8, 0, 8, 8, 8, 16,
    14, 8, 8, 0, 8, 8, 16,
    4, 4, 8, 8, 0, 8, 16,
    10, 8, 8, 8, 8, 0, 16,
    14, 16, 16, 16, 16, 16, 0]
  tab := []
  tours := [[0, 4, 1, 5, 3, 2, 6], [0, 4, 1, 5, 2, 3, 6], [0, 4, 5, 3, 2, 1, 6], [0, 4, 1, 2, 5, 3, 6],
    [0, 4, 1, 2, 3, 5, 6], [0, 1, 4, 3, 5, 2, 6], [0, 1, 4, 3, 2, 5, 6], [0, 1, 4, 5, 3, 2, 6],
    [0, 4, 1, 3, 5, 2, 6], [0, 4, 1, 3, 2, 5, 6], [0, 1, 5, 2, 3, 4, 6], [0, 1, 2, 3, 5, 4, 6],
    [0, 1, 3, 4, 5, 2, 6], [0, 4, 3, 2, 5, 1, 6], [0, 4, 2, 3, 1, 5, 6], [0, 1, 4, 5, 2, 3, 6],
    [0, 1, 3, 2, 4, 5, 6], [0, 1, 4, 2, 3, 5, 6], [0, 1, 4, 2, 5, 3, 6], [0, 4, 3, 2, 1, 5, 6],
    [0, 4, 2, 3, 5, 1, 6], [0, 4, 2, 5, 1, 3, 6], [0, 4, 2, 5, 3, 1, 6]]
  off := [0, 517, 157, 37, 7, 1, 0, 0]
  msk := digits [0xc2881020302901830310181850c1828312285090a214284b1850c183030a1828606141650a0e2c40e1c2048,
    0x8810201440c1014804a02489830302502030a11281840c1018804a028910a4302501030a02281850c1818905,
    0xa141440c101840c101850c1808286040c890a214804a0188048418094280c48a140c0c2a4240c8b028148b02,
    0x410402102020808408040410802204021010408080420802204041010408080820804204041008286040c48,
    0x804021080140402201000008000080120410201040808082082040404100820404204041020208100820404,
    0x100000800008012040410104080804208024040420002000420404000020810002000402104204020208084,
    0x4021008408040410802204021000200022040400002081000200020208400002010804408024008801404012,
    0x210202080410202204021020108100410202020820108101040440802020880120401100840804021080120,
    0x80010408041020202082014010120002000202084204020108002000402104000021008082040440804,
    0x2022040210201081000200022040400002081000200042040400002081008204042040410202081004102001,
    0x20008000000800200000000000000000800200000020008000000800200410200100000800104080410,
    0x20000002000800000080020000000000000000080020000002000800000080020000000000000000080020,
    0x8002000000200080000008000000000000000000000000000000000000000000000000000000000000008,
    0x200000000000000000000000000000000000000800200000000000000000800200000000000000,
    0x80020000002000800000080020000000000,
    0x8002000000000000000000000000000000000000000002000000200000000000000000000,
    0x20008000000800200000000000000000000000000000000000000000000,
    0x80020000000000000000080020000002000800000080020000000000000000000000000000000000000000,
    0x8002000000000000000008002000000200080000008002000000000000000008002000000200080000,
    0x8000000000200000000000000000000000000000000000000000000000000000000000800200000020008,
    0x2000800000080020000000000000000000000000002000800000080020000000000000000080020000002,
    0x2000000000000000000000000000000000000008002000,
    0x10404400000000000000000000000000000000000000000000]
  pick := digits [0x40000000000040000000000000000000000000101010101090101000101060101010101010101,
    0x303030803030303030303030308030300000000000000000303030800000004000000010109010100000000,
    0x303030b020b0002040404040000000000000000000000000000000000000000000000000000000000000000,
    0x40000011300040000000000000202020402040000020202020202020202020000000001010000030b0303,
    0x10101010000000000000000010101020001000100010000010b010100000000000000000101010d00000204,
    0x808080000040401090101040901090000000000000000000000000000010001010000,
    0x14000000000204000e0000000401090000000000000202020402040000021002100000040e040e,
    0xa000000000000,
    0x1010606060f01010606060f05050505070700000512050500000711070701010606060f0000000000000000,
    0x505000003030305000000000202020207070711000007070707000004040407010101010202060606060606,
    0x10101010000000000000000000002020c0c0c0c020202020202000002020202020203030505051205050505,
    0x1010000010101010101010101010101010d01010000000000000000000a010a0000000a00000001,
    0x10008081600000101000100000115000100000000000000000000000d0000000000000000000a0000,
    0x20200000000000000000000000000000000000000000000000000000000,
    0x2020000000000050500]

theorem gameTwo_valid : gameTwo.Valid 2 1 := by decide +kernel

theorem gameTwo_check : gameTwo.check 21 13 = true := by decide +kernel

/-- **The game at `θ = 5/2`**, seven nodes, ratio `17/10`. -/
def gameFive : Compact where
  n := 7
  s := 0
  t := 6
  lo := [0, 98, 98, 133, 64, 65, 110,
    98, 0, 52, 92, 64, 64, 150,
    98, 52, 0, 92, 64, 64, 150,
    133, 92, 92, 0, 78, 76, 144,
    64, 64, 64, 78, 0, 130, 128,
    65, 64, 64, 76, 130, 0, 124,
    110, 150, 150, 144, 128, 124, 0]
  hi := [0, 98, 245, 133, 160, 65, 275,
    98, 0, 130, 230, 160, 160, 375,
    245, 130, 0, 230, 160, 160, 375,
    133, 230, 230, 0, 195, 190, 360,
    160, 160, 160, 195, 0, 325, 320,
    65, 160, 160, 190, 325, 0, 310,
    275, 375, 375, 360, 320, 310, 0]
  tab := []
  tours := [[0, 5, 2, 4, 3, 1, 6], [0, 5, 1, 4, 3, 2, 6], [0, 5, 2, 1, 4, 3, 6], [0, 5, 3, 4, 2, 1, 6],
    [0, 5, 3, 1, 4, 2, 6], [0, 4, 2, 1, 5, 3, 6], [0, 5, 1, 2, 3, 4, 6], [0, 4, 3, 1, 5, 2, 6],
    [0, 4, 1, 5, 2, 3, 6], [0, 5, 2, 1, 3, 4, 6], [0, 4, 2, 1, 3, 5, 6], [0, 4, 2, 5, 1, 3, 6],
    [0, 5, 3, 2, 4, 1, 6], [0, 4, 3, 2, 5, 1, 6], [0, 4, 3, 2, 1, 5, 6], [0, 4, 1, 2, 5, 3, 6],
    [0, 5, 1, 2, 4, 3, 6], [0, 4, 2, 5, 2, 3, 1, 6], [0, 4, 3, 5, 1, 2, 6],
    [0, 4, 3, 1, 2, 5, 6], [0, 5, 1, 4, 2, 3, 6], [0, 4, 1, 5, 1, 3, 2, 6],
    [0, 2, 5, 1, 3, 4, 6], [0, 5, 2, 4, 1, 3, 6], [0, 5, 3, 2, 1, 4, 6], [0, 5, 3, 1, 2, 4, 6],
    [0, 3, 5, 1, 4, 2, 6], [0, 3, 5, 2, 4, 1, 6], [0, 5, 4, 3, 1, 2, 6], [0, 5, 4, 2, 3, 1, 6],
    [0, 5, 4, 1, 3, 2, 6], [0, 3, 2, 4, 1, 5, 6], [0, 2, 4, 1, 5, 3, 6], [0, 3, 1, 4, 2, 5, 6],
    [0, 1, 4, 2, 5, 3, 6], [0, 2, 4, 1, 3, 5, 6], [0, 3, 2, 5, 1, 4, 6], [0, 3, 4, 1, 5, 2, 6],
    [0, 2, 5, 1, 4, 3, 6], [0, 3, 1, 5, 2, 4, 6], [0, 3, 4, 2, 5, 1, 6], [0, 1, 5, 2, 4, 3, 6]]
  off := [0, 517, 157, 37, 7, 1, 0, 0]
  msk := digits [0x28288893030a113030a18181850c1830311224a98a22449531850c182830a1830506143060a0e2c688122440,
    0x8888301448c18140c48a240c89230a109830a08181850c1818844a828848b030a10b030a18181850c1818885,
    0xa141448c181850c181850c180c2860c0c0d0a2140d40a188442818884280c48a140c0d0a2240d83028848302,
    0x41050250202080840804041082260402101040808042080220404101040808082080420410200c2860c0c48,
    0x804021082160402101040808022080120404101040808082080420410200820404204041020208100820404,
    0x104080802208012041020104080804208022041010082040420404102020810082040402104815020208084,
    0x4021008408040410822204021004204022040410202081004204020288401102010804408020208801204011,
    0x210202080410202204021020108100410202408020108101040440802400880120401100840804021082120,
    0x202081010408041020240802010810104042040240084011020108082040402104211020208082040404104,
    0x2022040210201081004204022040410202081008204042040410202081008204042040410202081004102021,
    0x20008000000800200000000000000008804200000220208000000800200410202102020810104080410,
    0x20000002010800000880420000000000000000080020000002000800000880820000000000000000000000,
    0x88042000002202080000008002000000000000000000000000000000000000000000000000000000000008,
    0x800200000020008000008808200000000000000000000000000020008000000800200000000000000,
    0x80020000002010800000880420000000000,
    0x8002000000200080000008002000000000000000008042000000202080000008002000000,
    0x8002000200a01080008048042000000000000000008002000400a0208001004808200,
    0x880820000000000000000480220044002020800000880820000000000000000000000000000000000000000,
    0x48022000000000000000008002000000000000000000082000000000000000028022002400202080000,
    0x108000808804200000000000000000000000000000000000000000000000000000000000800200000020008,
    0x80020000000000000000280220022002010800080880420000000000000000480220002012,
    0x8002000000200080000048022000000000000000008002000]
  pick := digits [0x1010101010101060101010e01010101060e060602020202020202020618020f02020e0e0202080808080208,
    0x20f021202020f0f020f02020618020f01010101010101010505051202020210101002020e0e021001010101,
    0x2020a1302100b0b0b0b050b0101010101010101010101010101010101010101010101010101010101010101,
    0x20202020a130202000000000000000000000009000000130000000009130909020202020202020209190505,
    0x505030302020505020502020919050500000000000000000202020302020202,
    0x10100000101010706060112060606060106060606120e060000000000000000000000000000000000000000,
    0x3030404040c0100010400040000000c00040000000000000000030603030000030a0a03030303030303,
    0x101010101010000000000000000000000000606060701160100010700070000000d000700000000,
    0x170017020b0a210b17010101010101011a0520041a01010114011405050e1f08140001000000000000,
    0xc0c0101050504040000000000000a0a030a04230000030a0a0a0404040a0404000000000000001b0222031b,
    0x62402080004000001010004000000000404040403030c0c0c0c030300030000030305050205050500030c14,
    0x22900280000000b000b02020927050b0101010101010101022601250801020801080202,
    0xd0d02020202020200000808080d010102020107000000000000090900090716000000090909000007160707,
    0x303111111111d1d03030303031c0007000001010007000000000707070700000d0d0d0d010100000000,
    0x10101010101000000000000010101010101010101010404151515151e1e03030303031c0000000000000000,
    0x10d01010101000400000101000000000000000400000303010c01010303010101010003010101010011,
    0x70000010100000000000000070000]

theorem gameFive_valid : gameFive.Valid 5 2 := by decide +kernel

theorem gameFive_check : gameFive.check 17 10 = true := by decide +kernel

/-- **The game at `θ = 3`**, seven nodes, ratio `13/7`. -/
def gameThree : Compact where
  n := 7
  s := 0
  t := 6
  lo := [0, 65, 61, 80, 49, 49, 63,
    65, 0, 24, 49, 38, 38, 69,
    61, 24, 0, 47, 34, 34, 68,
    80, 49, 47, 0, 39, 39, 62,
    49, 38, 34, 39, 0, 44, 61,
    49, 38, 34, 39, 44, 0, 61,
    63, 69, 68, 62, 61, 61, 0]
  hi := [0, 65, 183, 80, 147, 49, 189,
    65, 0, 72, 147, 114, 114, 207,
    183, 72, 0, 141, 102, 102, 204,
    80, 147, 141, 0, 117, 117, 186,
    147, 114, 102, 117, 0, 132, 183,
    49, 114, 102, 117, 132, 0, 183,
    189, 207, 204, 186, 183, 183, 0]
  tab := []
  tours := [[0, 5, 3, 4, 2, 1, 6], [0, 4, 1, 2, 5, 3, 6], [0, 5, 1, 4, 3, 2, 6], [0, 4, 2, 1, 5, 3, 6],
    [0, 5, 2, 4, 3, 1, 6], [0, 5, 1, 3, 1, 4, 2, 6], [0, 5, 3, 4, 1, 2, 6],
    [0, 1, 2, 5, 3, 4, 6], [0, 4, 2, 1, 3, 5, 6], [0, 5, 4, 1, 2, 3, 2, 6],
    [0, 2, 5, 1, 4, 3, 6], [0, 5, 4, 2, 1, 3, 1, 6], [0, 4, 2, 5, 1, 3, 6],
    [0, 1, 2, 4, 3, 5, 6], [0, 4, 1, 3, 5, 2, 6], [0, 2, 4, 1, 5, 3, 6], [0, 4, 3, 2, 5, 1, 6],
    [0, 3, 5, 2, 4, 1, 6], [0, 3, 5, 1, 2, 4, 6], [0, 5, 4, 1, 2, 3, 6], [0, 5, 4, 2, 1, 3, 6],
    [0, 3, 5, 1, 4, 2, 6], [0, 5, 3, 2, 4, 1, 6], [0, 4, 0, 5, 2, 1, 3, 6],
    [0, 3, 4, 1, 2, 5, 6], [0, 5, 4, 3, 2, 1, 2, 6], [0, 1, 4, 2, 5, 3, 6],
    [0, 5, 3, 1, 4, 2, 6], [0, 1, 5, 2, 4, 3, 6], [0, 4, 2, 5, 2, 3, 1, 6],
    [0, 4, 1, 5, 1, 3, 2, 6], [0, 5, 2, 1, 4, 3, 6], [0, 3, 2, 1, 4, 5, 6],
    [0, 5, 1, 4, 2, 3, 6], [0, 2, 4, 1, 3, 5, 6], [0, 5, 2, 3, 2, 4, 1, 6],
    [0, 3, 4, 1, 5, 2, 6], [0, 3, 1, 5, 2, 4, 6], [0, 4, 2, 3, 2, 5, 1, 6],
    [0, 4, 1, 3, 1, 5, 2, 6], [0, 3, 5, 2, 1, 4, 6], [0, 4, 3, 2, 1, 5, 6],
    [0, 3, 5, 4, 1, 2, 6], [0, 5, 1, 2, 4, 3, 6], [0, 3, 4, 2, 1, 5, 6], [0, 3, 1, 2, 4, 5, 6],
    [0, 3, 5, 4, 2, 1, 6], [0, 4, 3, 5, 2, 1, 6], [0, 3, 2, 4, 1, 5, 6], [0, 5, 2, 4, 1, 3, 6],
    [0, 3, 2, 5, 1, 4, 6], [0, 3, 4, 2, 5, 1, 6], [0, 4, 3, 1, 5, 2, 6], [0, 5, 4, 1, 3, 2, 6],
    [0, 5, 2, 1, 2, 3, 4, 6], [0, 2, 1, 4, 5, 3, 6], [0, 5, 1, 2, 1, 3, 4, 6],
    [0, 5, 4, 3, 4, 2, 1, 6], [0, 1, 2, 4, 5, 3, 6], [0, 2, 1, 4, 3, 5, 6],
    [0, 4, 1, 5, 3, 2, 6], [0, 3, 1, 4, 2, 5, 6], [0, 4, 2, 5, 3, 1, 6],
    [0, 5, 2, 4, 1, 3, 1, 6], [0, 5, 1, 4, 2, 3, 2, 6], [0, 4, 1, 5, 2, 3, 6],
    [0, 4, 1, 2, 5, 1, 3, 6], [0, 4, 2, 5, 1, 3, 1, 6], [0, 4, 1, 5, 2, 3, 2, 6],
    [0, 5, 4, 2, 3, 1, 6], [0, 4, 5, 1, 3, 2, 6], [0, 4, 2, 3, 5, 1, 6]]
  off := [0, 517, 157, 37, 7, 1, 0, 0]
  msk := digits [0x282888830302912830a18181850c18303110a4a98a22449531852c583030a12b0586142660b0e2c688da3440,
    0x8889301448c18140d408240d81030250a830a18281850c1818844a8288483030250a830a18181850c1818885,
    0xa141448c181850c181850c180c2860c0c0d0a2148440a18844a818885280c48a140c0d0a2240d81228848b02,
    0x41042010202080840804041080220402101040808402080220404101040808082080420414300c2860c0c48,
    0x804021080120502101040808402080120404101040808082080420414300820404204041020208100820404,
    0x104080840208012040410104080840208022040410082040420404102020810082040402104204020208084,
    0x4021008408040410922604021004204022040410202081004204034080401102010804408034080801204011,
    0x225020208041020220402102010810041020240882010810104044080240808012040110084080402108a120,
    0x202081010408041020240882010810104042040202884015021020082040402104a11010208082040404105,
    0x2022040210201081004204022040410202081008204042040410202081008204042040410202081004102021,
    0x120208000010808200000000000000808804200040220208041000808200410202102020810104080410,
    0x2000800000080420000000000000000480220004012020800000880820000000000000080080420,
    0x8088042000402202080410008002000000000000000000000000000000000000000000000000000000000000,
    0x28022000000a02080000088082000000000000008008002000000a0208000010808200000000000000,
    0x80000000002000800000880420000000000,
    0x8008002000000a02080000108082000000000000000000000000000000080000108002000000,
    0x8012000200a01080008048042000000000000000008012000400a0208001004808200,
    0x880820000000000000000480220004002000800000880820000000000000000000000000000000000000000,
    0x48022000000000000002008002000000000000010048082000000000000000028022000400202080000,
    0x1080000088042000000000000000000000000000000000000000000000000000000002008002000000a0008,
    0x201080008008002000000000000004028022000000a010802080880420000000000000000480220002012,
    0x2008002000000a00080000048022000000000020002028012000,
    0x20010000000000000000000000000000000000000000000000000000000000000000000000000000]
  pick := digits [0x20206060229022902061820021907071818073601010101011f01010728010101011818011f010101010101,
    0x1010101010101010101010101280101090909090909062a0137062a13091313091301132020131302020202,
    0x3030d2c032b0303030303030101010101010101010101010101010109090101010606090101010106060101,
    0xb140808082d14140000000000000000000800000000082d00391212082c123803030303032b030312120303,
    0xb0000000000000000000300030303000303030303121203030b0b0b0b0b0b002e033a002e14141414,
    0x600010006060600060606060601070d3b0707000300010000000300010000030303030b0b0000,
    0xd0d000d000d0000080d00000000000000000000000000000000000d00000000080d000000070d0d0712,
    0x600000000000000000000000007070007070700000707002f00000707002f00000000,
    0x1011a1a011a0101223d3131020202021515153c030f151501030f0f030f0303303021210000000000000000,
    0xf160205030f05150000000000110822080808080000080808080e1b08220e1b040404041111113e011a1111,
    0x3232214100050005024005050005043f050505051b1b232316231616000000001616030f00030f0f0011030f,
    0x4040404040404041c1c33330101011c031c250c25250c0c02020202020202020a0a24240101010a010a0a0a,
    0x10100a0a011f0a0a04040a0a0a1002020a0a0224014201170c1701030c0c010c0117171701170c0c0c0c0c0c,
    0x40400001d1d1d1d0b45000000001919050e050e0244050e050e044327270e27343426261026101000040004,
    0x20202020909040404040b0b021e02020210021e020206061e461e3509350000000019190404040404040404,
    0x404101000100202000500000002000500000404050500050000091100110000020202020547020202020e0e,
    0x40e04050202040501040404050e0505]

theorem gameThree_valid : gameThree.Valid 3 1 := by decide +kernel

theorem gameThree_check : gameThree.check 13 7 = true := by decide +kernel

/-- **The game at `θ = 7/2`**, seven nodes, ratio `49/25`. -/
def gameSeven : Compact where
  n := 7
  s := 0
  t := 6
  lo := [0, 222, 222, 500, 203, 212, 238,
    222, 0, 130, 168, 146, 140, 234,
    222, 130, 0, 168, 146, 140, 234,
    500, 168, 168, 0, 162, 152, 234,
    203, 146, 146, 162, 0, 156, 218,
    212, 140, 140, 152, 156, 0, 204,
    238, 234, 234, 234, 218, 204, 0]
  hi := [0, 222, 222, 500, 203, 742, 833,
    222, 0, 455, 588, 511, 490, 819,
    222, 455, 0, 588, 511, 490, 819,
    500, 588, 588, 0, 567, 532, 819,
    203, 511, 511, 567, 0, 546, 763,
    742, 490, 490, 532, 546, 0, 714,
    833, 819, 819, 819, 763, 714, 0]
  tab := []
  tours := [[0, 5, 3, 4, 2, 1, 6], [0, 4, 2, 5, 1, 3, 1, 6], [0, 5, 3, 4, 1, 2, 6],
    [0, 4, 1, 5, 2, 3, 2, 6], [0, 4, 2, 1, 5, 3, 6], [0, 5, 2, 1, 4, 3, 6],
    [0, 5, 3, 1, 4, 2, 6], [0, 4, 3, 1, 5, 2, 6], [0, 2, 1, 5, 3, 4, 6], [0, 4, 3, 2, 5, 1, 6],
    [0, 4, 2, 5, 2, 3, 1, 6], [0, 4, 1, 5, 1, 3, 2, 6], [0, 5, 4, 1, 2, 3, 6],
    [0, 5, 4, 2, 1, 3, 6], [0, 4, 1, 2, 5, 3, 6], [0, 5, 1, 2, 4, 3, 6], [0, 5, 1, 4, 2, 3, 6],
    [0, 5, 2, 4, 1, 3, 6], [0, 2, 1, 4, 3, 5, 6], [0, 2, 5, 1, 4, 3, 6], [0, 4, 2, 1, 3, 5, 6],
    [0, 5, 3, 2, 4, 1, 6], [0, 5, 4, 1, 2, 3, 2, 6], [0, 5, 4, 2, 1, 3, 1, 6],
    [0, 5, 2, 1, 3, 4, 6], [0, 4, 3, 5, 3, 1, 2, 6], [0, 2, 4, 1, 5, 3, 6],
    [0, 5, 3, 5, 2, 4, 1, 6], [0, 1, 2, 3, 4, 0, 5, 6], [0, 2, 1, 3, 4, 0, 5, 6],
    [0, 4, 3, 5, 2, 1, 6], [0, 4, 1, 3, 1, 5, 2, 6], [0, 5, 4, 3, 2, 1, 2, 6],
    [0, 5, 3, 5, 1, 4, 2, 6], [0, 4, 2, 5, 1, 3, 6], [0, 4, 1, 2, 5, 2, 3, 6],
    [0, 4, 2, 1, 5, 1, 3, 6], [0, 5, 1, 3, 1, 4, 2, 6], [0, 4, 1, 5, 2, 3, 6],
    [0, 5, 3, 5, 2, 1, 4, 6], [0, 5, 2, 1, 2, 3, 4, 6], [0, 5, 3, 5, 1, 2, 4, 6],
    [0, 2, 4, 1, 3, 5, 6], [0, 4, 2, 3, 5, 1, 6], [0, 5, 4, 1, 3, 2, 6],
    [0, 4, 3, 4, 1, 2, 5, 6], [0, 2, 3, 2, 1, 4, 5, 6], [0, 5, 3, 5, 4, 1, 2, 6],
    [0, 2, 1, 4, 5, 3, 6], [0, 4, 3, 4, 2, 1, 5, 6], [0, 5, 1, 2, 1, 3, 4, 6],
    [0, 5, 3, 5, 4, 2, 1, 6], [0, 1, 2, 4, 5, 3, 6], [0, 1, 2, 4, 3, 5, 6],
    [0, 2, 3, 2, 4, 1, 5, 6], [0, 1, 3, 1, 4, 2, 5, 6], [0, 1, 4, 2, 5, 3, 6],
    [0, 4, 2, 5, 3, 1, 6], [0, 5, 2, 3, 2, 4, 1, 6], [0, 5, 2, 4, 1, 3, 1, 6],
    [0, 2, 3, 2, 5, 1, 4, 6], [0, 4, 3, 4, 1, 5, 2, 6], [0, 1, 3, 1, 5, 2, 4, 6],
    [0, 4, 3, 4, 2, 5, 1, 6], [0, 1, 5, 2, 4, 3, 6], [0, 2, 5, 1, 3, 4, 6],
    [0, 4, 2, 3, 2, 5, 1, 6], [0, 5, 4, 2, 3, 1, 6], [0, 5, 3, 1, 2, 4, 2, 6],
    [0, 4, 3, 1, 2, 5, 2, 6], [0, 5, 3, 1, 4, 1, 2, 6], [0, 4, 3, 1, 5, 1, 2, 6],
    [0, 1, 4, 3, 2, 5, 6], [0, 1, 2, 3, 4, 5, 6], [0, 1, 4, 5, 3, 2, 6], [0, 5, 3, 2, 1, 4, 6],
    [0, 2, 4, 3, 1, 5, 6], [0, 5, 4, 3, 1, 2, 1, 6], [0, 2, 1, 3, 4, 5, 6],
    [0, 1, 3, 1, 2, 4, 5, 6], [0, 2, 4, 5, 3, 1, 6], [0, 5, 3, 1, 2, 4, 6],
    [0, 4, 1, 5, 3, 2, 6], [0, 5, 1, 4, 2, 3, 2, 6], [0, 5, 1, 4, 3, 2, 6],
    [0, 5, 2, 4, 3, 1, 6], [0, 4, 3, 1, 2, 5, 1, 6]]
  off := [0, 517, 157, 37, 7, 1, 0, 0]
  msk := digits [0x282888830302912830a18101850c1830311224a98a22449531850c183030a12b0586142660b0e2c688da3440,
    0x8888301448c18140d408240d81030a182834201081850c1818844a8288483030250a830a18101850c1818885,
    0xa141448c181850c181850c180c2860c0c0d0a2140d428188442818884280c48a140c0c2a2240d83028848302,
    0x41042050202080840804041080220402101040808442080220404101040808082080420410100c2860c0c48,
    0x804021080120402101040808422080120404101040808082080420410100820404204041020208100820404,
    0x104080840808012040410000080804208022060410082040420404102020810082040402104205020208084,
    0x4021008408040410802204021004204022040410202081004204034080401102812804408034080801204011,
    0x2010202080410202204009020088100410202408822040101040440802400880120401100840804021080120,
    0x200881008408041020240882010810104042040202884011020108082040402104201020208082040404104,
    0x2022040210201081004204022040410202081008204042040410202081008204042040410202081004102021,
    0x120208000010808200000000000000008804200000220208001000808200410202102020810104080410,
    0x20002002000800000880420000000000000040480220004000020800000880820000000000001080080420,
    0x88042000002202080010008082000000000000000000000000000000000000000000000000000000000048,
    0x4028022000400002080000088082000000000000088008042000000a0208000010808200000000000000,
    0x280020002002000800000880420000000000,
    0x8000000200100000000048042004401202000000108082000000,
    0x2028012002200a01080000048042000000000000000028012000000a0208001004808200,
    0x880820000000000000040480220004000020800000880820000000000000000000000000000000000000000,
    0x48022000000000000002008012000000000000000048082000000000000004028022000400002080000,
    0x108000008804200000000000000000000000000000000000000000000000000000000200800200000020008,
    0x800000480420000000000000040280220002002010800000880420000000000000040480220002002,
    0x2008002000000a00080000048022000000000000002028002000]
  pick := digits [0x2161c1c021c021c02161c49022018281c482828050505050505050e27270e0e05052d2d0505050505050505,
    0x50502020e0e0e0e0e0e0505274b0e0e161616162f4a16023030022f0c0c0c0c0c0c0c0c2e2e0c0c02020202,
    0x40431310f0f0f0f0f0f0f0f030e03050505030e03030404232323230c0c020202020c0c0202020202020202,
    0xd0d0d0d144f0d0d0000000000171d1d001d001d00171d4e004d08321d4c1832040404040f0f040429290404,
    0xd0d0000000000000000040400000404040404040404295104041717171733501700343400330d0d0d0d,
    0x200000000020208120202020212120202020202020202010401040f0f010401010404242424240d0d0000,
    0x121200120012000012120000000000000000000000000000000000000808000000001212040835350808,
    0x20202020202000000000000000000000000080808080808000008081e1e0000081e1e1e00000000,
    0x11111111111111113737111103030303215221211a1a21211010101010101010363610100000000000000000,
    0x60606061a1a0606000000001b1b142a14142a2a000014141414020614140606010101011b391b1b38381b1b,
    0x3c3c2626012501252b53010601063b3b06062525060615153a3a1515003900001515041a04041a1a06060606,
    0x10101010155010940403f3f11010111012222223e3e2222030303030354030713133d3d1003031003261313,
    0x909051305051313010913132609030313130707010901090101184107070741010918181856070718180707,
    0xa0a44440a0a0a0a4343191919192020011f011f0303011f0107010107071f1f0707090942420909011e0109,
    0x30b0b0b1616010a0a0a17170b0b0b0b47470b0b0b0b46460b0b0b0b2c2c1919191920200a0a0a0a45450a0a,
    0x707032b0309090901010101031501010101010601060106000603150315001503030303012b03030303032c,
    0x10701010303010101010101011f0107]

theorem gameSeven_valid : gameSeven.Valid 7 2 := by decide +kernel

theorem gameSeven_check : gameSeven.check 49 25 = true := by decide +kernel

/-- **The game at `θ = 15/4`**, seven nodes, ratio `2`. -/
def gameFifteen : Compact where
  n := 7
  s := 0
  t := 6
  lo := [0, 18848, 18849, 12100, 20000, 18708, 17756,
    18848, 0, 13140, 13656, 12144, 13268, 18500,
    18849, 13140, 0, 13620, 12144, 13268, 18500,
    12100, 13656, 13620, 0, 12144, 13520, 18552,
    20000, 12144, 12144, 12144, 0, 12280, 17092,
    18708, 13268, 13268, 13520, 12280, 0, 18388,
    17756, 18500, 18500, 18552, 17092, 18388, 0]
  hi := [0, 70680, 18849, 45375, 20000, 70155, 66585,
    70680, 0, 49275, 51210, 45540, 49755, 69375,
    18849, 49275, 0, 51075, 45540, 49755, 69375,
    45375, 51210, 51075, 0, 45540, 50700, 69570,
    20000, 45540, 45540, 45540, 0, 46050, 64095,
    70155, 49755, 49755, 50700, 46050, 0, 68955,
    66585, 69375, 69375, 69570, 64095, 68955, 0]
  tab := []
  tours := [[0, 5, 2, 4, 1, 3, 1, 6], [0, 5, 1, 4, 3, 2, 6], [0, 5, 1, 2, 4, 3, 6],
    [0, 5, 2, 1, 4, 3, 6], [0, 5, 3, 1, 4, 2, 6], [0, 4, 3, 2, 5, 1, 6], [0, 5, 3, 2, 4, 1, 6],
    [0, 5, 2, 4, 2, 3, 1, 6], [0, 5, 1, 3, 2, 4, 6], [0, 5, 1, 4, 1, 3, 2, 6],
    [0, 4, 3, 1, 5, 2, 6], [0, 2, 4, 1, 5, 3, 6], [0, 2, 5, 4, 3, 1, 6], [0, 5, 2, 3, 1, 4, 6],
    [0, 5, 1, 2, 3, 4, 6], [0, 4, 5, 1, 2, 3, 6], [0, 5, 2, 1, 3, 4, 6], [0, 4, 5, 2, 1, 3, 6],
    [0, 5, 4, 2, 3, 1, 6], [0, 5, 4, 1, 3, 2, 6], [0, 4, 1, 5, 2, 3, 6], [0, 4, 2, 5, 1, 3, 6],
    [0, 1, 5, 4, 2, 3, 2, 6], [0, 2, 4, 1, 3, 5, 6], [0, 4, 3, 5, 1, 2, 6],
    [0, 5, 1, 2, 4, 2, 3, 6], [0, 4, 3, 5, 2, 1, 6], [0, 5, 2, 1, 4, 1, 3, 6],
    [0, 5, 1, 4, 2, 3, 2, 6], [0, 2, 5, 1, 4, 3, 6], [0, 5, 3, 4, 3, 2, 1, 6],
    [0, 5, 2, 4, 1, 3, 6], [0, 4, 2, 3, 1, 5, 6], [0, 4, 1, 3, 2, 5, 6],
    [0, 5, 1, 3, 1, 4, 2, 6], [0, 4, 3, 4, 2, 1, 5, 6], [0, 4, 3, 4, 1, 2, 5, 6],
    [0, 2, 5, 4, 1, 3, 1, 6], [0, 4, 1, 3, 1, 5, 2, 6], [0, 4, 3, 4, 5, 1, 2, 6],
    [0, 4, 3, 4, 2, 5, 1, 6], [0, 5, 4, 3, 1, 2, 6], [0, 2, 3, 2, 1, 5, 4, 6],
    [0, 1, 3, 1, 2, 5, 4, 6], [0, 4, 3, 4, 5, 2, 1, 6], [0, 4, 5, 1, 3, 2, 6],
    [0, 5, 2, 3, 2, 4, 1, 6], [0, 4, 3, 4, 1, 5, 2, 6], [0, 4, 2, 3, 2, 5, 1, 6],
    [0, 4, 2, 1, 5, 3, 6], [0, 5, 3, 5, 1, 2, 4, 6], [0, 2, 1, 5, 4, 3, 6],
    [0, 1, 5, 4, 3, 2, 6], [0, 5, 1, 2, 3, 4, 3, 6], [0, 4, 1, 2, 5, 3, 6],
    [0, 5, 3, 5, 2, 1, 4, 6], [0, 1, 2, 5, 4, 3, 6], [0, 5, 2, 1, 3, 4, 3, 6],
    [0, 4, 5, 2, 3, 1, 6], [0, 5, 2, 3, 1, 4, 1, 6], [0, 5, 1, 4, 2, 3, 6],
    [0, 2, 3, 2, 4, 1, 5, 6], [0, 5, 3, 5, 1, 4, 2, 6], [0, 4, 1, 5, 3, 2, 6],
    [0, 1, 3, 1, 4, 2, 5, 6], [0, 5, 3, 5, 2, 4, 1, 6], [0, 1, 4, 2, 5, 3, 6],
    [0, 4, 2, 5, 3, 1, 6], [0, 2, 3, 2, 5, 1, 4, 6], [0, 1, 3, 1, 5, 2, 4, 6],
    [0, 1, 5, 2, 4, 3, 6], [0, 5, 2, 4, 3, 1, 6], [0, 4, 2, 5, 1, 3, 1, 6],
    [0, 5, 3, 2, 4, 2, 1, 6], [0, 5, 2, 3, 4, 3, 1, 6], [0, 5, 3, 2, 1, 4, 1, 6],
    [0, 5, 1, 3, 4, 3, 2, 6], [0, 4, 3, 2, 1, 5, 6], [0, 5, 2, 1, 4, 6, 3, 6],
    [0, 4, 1, 2, 5, 6, 3, 6], [0, 4, 3, 1, 2, 5, 6], [0, 2, 3, 1, 5, 4, 6],
    [0, 1, 3, 2, 5, 4, 6], [0, 5, 1, 3, 2, 4, 1, 6], [0, 5, 1, 4, 2, 6, 3, 6],
    [0, 2, 4, 1, 5, 6, 3, 6], [0, 5, 2, 4, 1, 6, 3, 6], [0, 1, 4, 2, 5, 6, 3, 6],
    [0, 5, 2, 3, 1, 6, 4, 6], [0, 5, 1, 3, 2, 6, 4, 6], [0, 4, 1, 5, 2, 3, 2, 6]]
  off := [0, 517, 157, 37, 7, 1, 0, 0]
  msk := digits [0x28288893030a093030a18101850c1830311284a98a22449531850c14283095830686133060d0e2c68e162c48,
    0x8889301448c1814890a224890a2308483030888301850c18188442828848b030a08b030a18181850c1818884,
    0xa141448c181850c181850c180c2860c0c0d0a2140d0a2188442818884280c48a140c0d0a2240d0b028848b02,
    0x41040210202080840804041082060402101040808042082020404101040808082080420404100c2860c0c48,
    0x804021082060402101040808022082020404101040808082080420604100820404204041020208100820404,
    0x104080802208812060410104080804208022040410082040420404102020810082040402104011020208084,
    0x4021008408040410902204021004204022040410202081004204024008401102010804408020208801204011,
    0x210202080410202204009020088100410203408820108101040440802028880120401100840804021088120,
    0x200881008408041020240882010810104042040302084011020108082040402104011020208082040404104,
    0x2022040210201081004204022040410202081008204042040410202081008204042040410202081004102021,
    0x40020208000010808200000000000020808804200840220208001010808200410202102020810104080410,
    0x220002000010800000880420000000000000000480020004002020800000880820000000000000000000000,
    0x8088042008402202080000108082000000000000000000000000000000000000000000000000000000004048,
    0x2800200040020208000008808200000000000000000000000040020208000010808200000000000020,
    0x40280220002000010800000880420000000000,
    0x88028042000000a02080410108082000000000000000048042000000202080000108082000000,
    0x12000000800000000040000000000000000000000012000000a0000000004800000,
    0x880820000000000000040480220004012020800000880820000000000000000000000000000000000000000,
    0x48022000000000000002028002000000200000000048082000000000000004028022000400a02080000,
    0x1080000088042000000000000000000000000000000000000000000000000000000002008002000000a0088,
    0xa010800000480420000000000000040280220002000010800000880420000000000000040480220002000,
    0x2008012000000a00080000048022000000000000002028012000,
    0x10000000000000000000000000000000000000000010000000000000000000000000000000000]
  pick := digits [0x161601010e0e0e0e0e0e0e0e0e0e0e0e23230e0e020202020202020232323131020223230202020202020202,
    0x333327270f0f0f0f0f0f0f0f2a2a0f0f0101010118180118020202180202020202020202234d020201010101,
    0x303242403030303034f034e021902023535021902021919191919190f0f181818180f0f1616161634342727,
    0x303030324500303000500050c0c000c10101010101010101010101024241010030303030303030337373636,
    0x1a1a0c0c25250c250c0c0c2c38382c2c11111111111111112b2b1111000c000c1a1a0c1a0303031a03030303,
    0xa0a0a0a1616162d2a512d2d080808080808080820200808001b00033939001b00031b1b1b1b1b1b11111a1a,
    0x6090912530000212121210109202020200505050525250c0c2b523a3a0d0d0d0d0d0d0d0d21210d0d,
    0x10113130909090913130707070712120000000005050005003b053b0000080808080109080d0d0d00000000,
    0xb1f1f571f561f1f40401f1f011c011c3f3f1c040b0b3e3e0b0b0b550b540b0b3d3d3c3c0101010112120101,
    0x60604040b0b0404060606060000171704040417000017171717040417170404000000004343000642424141,
    0x4444141400220422011c04220404000004042222040406062e2e06060006000606060b0b0b0b0b0b06060b0b,
    0x47472828464628281515151515151515454515151c1c011c0101012f1d1d2f2f1414141414141414,
    0x505031d0303031d0505141d1d0501011d1d0a0a00050005070708080859055800000808070701090d0d0909,
    0x70749490707071212121e1e1e1e29290026000a015a0026000a48480a0a26260a0a050530300505000c000c,
    0x10901011313070707071212090901094c4c010901094b4b0909091313131e1e1e1e2929070707074a4a0707,
    0xa0a05300505010500040004011c000400000000042204040404062e06060606010101011212010101011313,
    0xa00000101000000000a0a0a26000a]

theorem gameFifteen_valid : gameFifteen.Valid 15 4 := by decide +kernel

theorem gameFifteen_check : gameFifteen.check 2 1 = true := by decide +kernel

/-! ## The bounds -/

/-- **Ratio `301/200 > 3/2` for every `θ ≥ 17/10`.** -/
theorem ratio_ge_seventeen_tenths (A : Algorithm) (hsol : ∀ I : Instance, Solves A I) (θ : ℝ)
    (hθ : 17 / 10 ≤ θ) : ∃ I : Instance, I.known.vartheta = θ ∧ (301 / 200 : ℝ) ≤ ratio A I := by
  simpa using Compact.ratio_ge_of_check gameSeventeen_valid (by norm_num) (by norm_num)
    gameSeventeen_check A hsol θ (by linarith) (by norm_num; linarith)

/-- **Ratio `38/25` for every `θ ≥ 7/4`.** -/
theorem ratio_ge_seven_quarters (A : Algorithm) (hsol : ∀ I : Instance, Solves A I) (θ : ℝ)
    (hθ : 7 / 4 ≤ θ) : ∃ I : Instance, I.known.vartheta = θ ∧ (38 / 25 : ℝ) ≤ ratio A I := by
  simpa using Compact.ratio_ge_of_check gameSevenFour_valid (by norm_num) (by norm_num)
    gameSevenFour_check A hsol θ (by linarith) (by norm_num; linarith)

/-- **Ratio `21/13` for every `θ ≥ 2`.** -/
theorem ratio_ge_two (A : Algorithm) (hsol : ∀ I : Instance, Solves A I) (θ : ℝ)
    (hθ : 2 ≤ θ) : ∃ I : Instance, I.known.vartheta = θ ∧ (21 / 13 : ℝ) ≤ ratio A I := by
  simpa using Compact.ratio_ge_of_check gameTwo_valid (by norm_num) (by norm_num)
    gameTwo_check A hsol θ (by linarith) (by norm_num; linarith)

/-- **Ratio `17/10` for every `θ ≥ 5/2`.** -/
theorem ratio_ge_five_halves (A : Algorithm) (hsol : ∀ I : Instance, Solves A I) (θ : ℝ)
    (hθ : 5 / 2 ≤ θ) : ∃ I : Instance, I.known.vartheta = θ ∧ (17 / 10 : ℝ) ≤ ratio A I := by
  simpa using Compact.ratio_ge_of_check gameFive_valid (by norm_num) (by norm_num)
    gameFive_check A hsol θ (by linarith) (by norm_num; linarith)

/-- **Ratio `13/7` for every `θ ≥ 3`.** -/
theorem ratio_ge_three (A : Algorithm) (hsol : ∀ I : Instance, Solves A I) (θ : ℝ)
    (hθ : 3 ≤ θ) : ∃ I : Instance, I.known.vartheta = θ ∧ (13 / 7 : ℝ) ≤ ratio A I := by
  simpa using Compact.ratio_ge_of_check gameThree_valid (by norm_num) (by norm_num)
    gameThree_check A hsol θ (by linarith) (by norm_num; linarith)

/-- **Ratio `49/25` for every `θ ≥ 7/2`.** -/
theorem ratio_ge_seven_halves (A : Algorithm) (hsol : ∀ I : Instance, Solves A I) (θ : ℝ)
    (hθ : 7 / 2 ≤ θ) : ∃ I : Instance, I.known.vartheta = θ ∧ (49 / 25 : ℝ) ≤ ratio A I := by
  simpa using Compact.ratio_ge_of_check gameSeven_valid (by norm_num) (by norm_num)
    gameSeven_check A hsol θ (by linarith) (by norm_num; linarith)

/-- **Ratio `2` for every `θ ≥ 15/4`: the value of [Gehnen2025Graph] Theorem 3 there.** -/
theorem ratio_ge_fifteen_quarters (A : Algorithm) (hsol : ∀ I : Instance, Solves A I) (θ : ℝ)
    (hθ : 15 / 4 ≤ θ) : ∃ I : Instance, I.known.vartheta = θ ∧ (2 : ℝ) ≤ ratio A I := by
  simpa using Compact.ratio_ge_of_check gameFifteen_valid (by norm_num) (by norm_num)
    gameFifteen_check A hsol θ (by linarith) (by norm_num; linarith)

/-- The bound proved for each `ϑ`: `min ϑ (3/2)` below `17/10` (`EstimatesLower`), then the ratios
of the seven games, `2` from `15/4` on. -/
noncomputable def bound (θ : ℝ) : ℝ :=
  if 15 / 4 ≤ θ then 2
  else if 7 / 2 ≤ θ then 49 / 25
  else if 3 ≤ θ then 13 / 7
  else if 5 / 2 ≤ θ then 17 / 10
  else if 2 ≤ θ then 21 / 13
  else if 7 / 4 ≤ θ then 38 / 25
  else if 17 / 10 ≤ θ then 301 / 200
  else min θ (3 / 2)

/-- **The lower bound `bound ϑ` on `model_estimates`**, for every `ϑ ≥ 1`.  It is above `3/2` for
every `ϑ ≥ 17/10`; it is weaker than row E2 for `3/2 < ϑ < 15/4`. -/
theorem needsAt_bound :
    RNeedsAt model_estimates.toModel model_estimates.q
      (fun w => (1 : ℝ) ≤ model_estimates.q w) (fun w => bound (model_estimates.q w)) := by
  intro alg hsol w₀ hw₀ hw ε hε
  have hs : ∀ I, Solves alg I := fun I => hsol I trivial
  have fin : ∀ r : ℝ, bound (model_estimates.q w₀) = r →
      (∃ I : Instance, I.known.vartheta = model_estimates.q w₀ ∧ r ≤ ratio alg I) →
      ∃ w, model_estimates.admits alg w ∧ model_estimates.q w = model_estimates.q w₀ ∧
        bound (model_estimates.q w₀) - ε ≤ model_estimates.toModel.cost alg w := by
    rintro r hr ⟨I, h1, h2⟩
    exact ⟨I, trivial, h1, by rw [hr]; exact (sub_le_self r hε.le).trans h2⟩
  by_cases h1 : 15 / 4 ≤ model_estimates.q w₀
  · exact fin (2) (by simp only [bound, h1, ite_true])
      (ratio_ge_fifteen_quarters alg hs _ h1)
  by_cases h2 : 7 / 2 ≤ model_estimates.q w₀
  · exact fin (49 / 25) (by simp only [bound, h1, h2, ite_true, ite_false])
      (ratio_ge_seven_halves alg hs _ h2)
  by_cases h3 : 3 ≤ model_estimates.q w₀
  · exact fin (13 / 7) (by simp only [bound, h1, h2, h3, ite_true, ite_false])
      (ratio_ge_three alg hs _ h3)
  by_cases h4 : 5 / 2 ≤ model_estimates.q w₀
  · exact fin (17 / 10) (by simp only [bound, h1, h2, h3, h4, ite_true, ite_false])
      (ratio_ge_five_halves alg hs _ h4)
  by_cases h5 : 2 ≤ model_estimates.q w₀
  · exact fin (21 / 13) (by simp only [bound, h1, h2, h3, h4, h5, ite_true, ite_false])
      (ratio_ge_two alg hs _ h5)
  by_cases h6 : 7 / 4 ≤ model_estimates.q w₀
  · exact fin (38 / 25) (by simp only [bound, h1, h2, h3, h4, h5, h6, ite_true, ite_false])
      (ratio_ge_seven_quarters alg hs _ h6)
  by_cases h7 : 17 / 10 ≤ model_estimates.q w₀
  · exact fin (301 / 200) (by simp only [bound, h1, h2, h3, h4, h5, h6, h7, ite_true, ite_false])
      (ratio_ge_seventeen_tenths alg hs _ h7)
  have hb : bound (model_estimates.q w₀) = min (model_estimates.q w₀) (3 / 2) := by
    simp only [bound, h1, h2, h3, h4, h5, h6, h7, ite_false]
  obtain ⟨w, a1, a2, a3⟩ := EstimatesLower.needsAt_min_three_halves alg hsol w₀ hw₀ hw ε hε
  exact ⟨w, a1, a2, by simp only [hb]; exact a3⟩

/-- **[Gehnen2025Graph] Theorem 3 outside `(3/2, 15/4)`**: the bound `min(ϑ, 2)` of row E2 holds at
every instance with `1 ≤ ϑ ≤ 3/2` or `ϑ ≥ 15/4`.  The row itself asks for every `ϑ ≥ 1`. -/
theorem needsAt_min_two_of_outside :
    RNeedsAt model_estimates.toModel model_estimates.q
      (fun w => (1 : ℝ) ≤ model_estimates.q w ∧
        (model_estimates.q w ≤ 3 / 2 ∨ 15 / 4 ≤ model_estimates.q w))
      (fun w => min (model_estimates.q w) 2) := by
  intro alg hsol w₀ hw₀ hw ε hε
  rcases hw.2 with h | h
  · exact EstimatesLower.needsAt_of_le_three_halves alg hsol w₀ hw₀ ⟨hw.1, h⟩ ε hε
  · obtain ⟨I, h1, h2⟩ := ratio_ge_fifteen_quarters alg (fun I => hsol I trivial) _ h
    exact ⟨I, trivial, h1, ((sub_le_self _ hε.le).trans (min_le_right _ _)).trans h2⟩

end MobilityMatters.Survey.OnlineExploration.EstimatesMiddle

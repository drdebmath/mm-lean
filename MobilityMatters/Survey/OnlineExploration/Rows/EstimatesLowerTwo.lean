module

public import MobilityMatters.Survey.OnlineExploration.Rows.EstimatesLower

@[expose] public section

/-!
# Online exploration, variant `estimates`: lower bounds above `3/2`, and the bound `2` for large `ϑ`

Continues `Rows/EstimatesLower.lean` (hub task #7369: `min(ϑ, 3/2)` for every `ϑ ≥ 1`) on row E2,
`obligation_lb_Gehnen2025Graph_estimates_0`: no algorithm has a competitive ratio below
`min(ϑ, 2)` ([Gehnen2025Graph], Theorem 3, p. 7, and Remark 4, p. 9; `ϑ` is the paper's `α`).  The
proof in the paper has a gap (p. 8, finding 589, notes of hub task #6095).

**Row E2 is not proved here.**  Its bound is proved for `ϑ ≥ 25/4`, hence with #7369 outside the
interval `(3/2, 25/4)`; inside the interval only smaller bounds are proved in this file, and nothing
is refuted.  `Rows/EstimatesMiddle.lean` (hub task #7380) extends the bound to `ϑ ≥ 15/4`, so the row
is open only for `3/2 < ϑ < 15/4`.

## The argument (not the one of the paper)

Four complete graphs with five or six nodes and integer weights.  The adversary fixes the weights of
the edges at a node when the robot first visits it, as a function of the order of the first visits
(`Game.tab`).  So the weights depend on that order only, and `Game.check` goes through all orders
with a table of lower bounds of the travelled weight at each visited node; at the end it compares
the weight at `t` with an explicit offline walk.  `Game.ratio_ge` proves that the check is sound for
walks of any length; the kernel evaluates it (`decide +kernel`).  The announced intervals are
`[lo, θ lo]`, and the adversary uses only weights up to `(p / q) lo`, so a game for `p / q` gives
its ratio for every `θ ≥ p / q`.  The instances and the adversary's answers come from a numerical
search; the proof does not rely on that search.

| source | Lean | status |
|---|---|---|
| (none; the instance of the notes of #7369) | `ratio_ge_two`: ratio `14/9` for `θ ≥ 2` | PROVED |
| (none) | `ratio_ge_three`: ratio `7/4` for `θ ≥ 3` | PROVED |
| (none) | `ratio_ge_four`: ratio `19/10` for `θ ≥ 4` | PROVED |
| [Gehnen2025Graph] Thm 3 p. 7 for `ϑ ≥ 25/4` only | `ratio_ge_large`: ratio `2` | PROVED |
| (none) | `needsAt_bound`: the best of these for each `ϑ ≥ 1` | PROVED |
| [Gehnen2025Graph] Thm 3 p. 7 for `ϑ ≤ 3/2` or `ϑ ≥ 25/4` only | `needsAt_min_two_of_outside` | PROVED |
| [Gehnen2025Graph] Thm 3 p. 7, Remark 4 p. 9 for all `ϑ ≥ 1` (row E2) | none | STATED ONLY: open for `3/2 < ϑ < 15/4` (`ϑ ≥ 15/4`: `Rows/EstimatesMiddle.lean`) |
| a gadget with online closed tour above twice the offline open optimum | none | NOT STATED: neither found nor excluded |

Hypotheses.  The `ratio_ge_*` theorems assume that the algorithm explores every instance (`hsol`)
and the stated lower bound on `θ`, nothing else.  The `needsAt_*` theorems are over
`model_estimates`; `needsAt_bound` has the domain `1 ≤ ϑ` of the row and a smaller bound,
`needsAt_min_two_of_outside` the bound of the row and a smaller domain.
-/

namespace MobilityMatters.Survey.OnlineExploration.EstimatesLowerTwo

open MobilityMatters.Formalization
open MobilityMatters.Assemble.WeightEstimates

/-! ## A finite game and its adversary -/

/-- **A finite game**: the complete graph on `Fin n` with integer weights.  Edge `{x, y}` weighs
`lo` (cheap) or `hi` (dear), the entry `x * n + y` of the lists.  `tab` holds the adversary's
answers as bits, in blocks of 256: the bit `k * n + y`, with `k` the visited nodes in the order of
their first visits read in base `n`, says whether the edge from the newest node to the unvisited
node `y` is dear.  `tours` are the offline walks used to bound the optimum. -/
structure Game where
  n : ℕ
  s : Fin n
  t : Fin n
  lo : List ℕ
  hi : List ℕ
  tab : List ℕ
  tours : List (List (Fin n))

namespace Game

variable (D : Game)

/-- The cheap weight of the edge `{x, y}`. -/
def low (x y : ℕ) : ℕ := D.lo.getD (x * D.n + y) 0

/-- The dear weight of the edge `{x, y}`. -/
def high (x y : ℕ) : ℕ := D.hi.getD (x * D.n + y) 0

/-- The adversary's answer for the unvisited node `y` when the visited nodes have the code `k`. -/
def dear (k y : ℕ) : Bool :=
  Nat.testBit (D.tab.getD ((k * D.n + y) / 256) 0) ((k * D.n + y) % 256)

/-- Whether the edge `{x, y}` is dear when the nodes are first visited in the order `o` (after
nodes with the code `k`): the answer given at the first visited end node. -/
def hit : ℕ → List ℕ → ℕ → ℕ → Bool
  | _, [], _, _ => false
  | k, a :: o, x, y =>
    if a = x then D.dear (k * D.n + a) y
    else if a = y then D.dear (k * D.n + a) x
    else hit (k * D.n + a) o x y

/-- **The weights** when the nodes are first visited in the order `o`. -/
def wt (o : List ℕ) (x y : ℕ) : ℕ := bif D.hit 0 o x y then D.high x y else D.low x y

/-- The order of the first visits, one more node. -/
def push (o : List ℕ) (x : ℕ) : List ℕ := if x ∈ o then o else o ++ [x]

/-- The weight of an offline walk. -/
def cost (o : List ℕ) : List ℕ → ℕ
  | a :: b :: l => D.wt o a b + cost o (b :: l)
  | _ => 0

/-- One relaxation of the travelled weights `g` at the visited nodes `o`. -/
def relax (o g : List ℕ) : List ℕ :=
  (List.range D.n).map fun q => bif o.elem q then
    o.foldl (fun m p => bif p == q then m else min m (g.getD p 0 + D.wt o p q)) (g.getD q 0) else 0

/-- The least travelled weights after the first visit of `x`, for the visited nodes. -/
def next (o g : List ℕ) (x : ℕ) : List ℕ :=
  let c := o.foldl (fun m p => min m (g.getD p 0 + D.wt o p x)) (10 ^ 9)
  let o' := o ++ [x]
  D.relax o' (D.relax o' (D.relax o' (D.relax o' ((List.range D.n).map fun q =>
    bif q == x then c else bif o.elem q then c + D.wt o q x else 0))))

/-- `g` is consistent with every move between visited nodes. -/
def closed (o g : List ℕ) : Bool :=
  o.all fun p => o.all fun q => p == q || Nat.ble (g.getD q 0) (g.getD p 0 + D.wt o p q)

/-- **The check** of the ratio `P / Q`: `g` is a lower bound of the travelled weight at each visited
node, along every order of first visits; at the end some offline walk is `P / Q` times shorter. -/
def check (P Q : ℕ) : ℕ → List ℕ → List ℕ → Bool
  | 0, _, _ => false
  | f + 1, o, g => D.closed o g &&
    bif o.length == D.n then
      D.tours.any fun T => Nat.ble (P * D.cost o (T.map Fin.val)) (Q * g.getD D.t 0)
    else (List.range D.n).all fun x => o.elem x ||
      (o.all (fun p => Nat.ble ((D.next o g x).getD x 0) (g.getD p 0 + D.wt o p x)) &&
        check P Q f (o ++ [x]) (D.next o g x))

/-- **A valid game** for the interval ratio `p / q`: weights symmetric and positive,
`lo ≤ hi ≤ (p / q) lo`, and `tours` are walks from `s` to `t` through all nodes. -/
def Valid (p q : ℕ) : Prop :=
  D.s ≠ D.t ∧
  (∀ x y : Fin D.n, D.low x y = D.low y x ∧ D.high x y = D.high y x ∧
    (x ≠ y → 0 < D.low x y ∧ D.low x y ≤ D.high x y ∧ q * D.high x y ≤ p * D.low x y)) ∧
  ∀ T ∈ D.tours, T.head? = some D.s ∧ T.getLast? = some D.t ∧ T.IsChain (· ≠ ·) ∧ ∀ v, v ∈ T

instance (p q : ℕ) : Decidable (D.Valid p q) := by unfold Valid; infer_instance

/-! ## The weights do not depend on later visits -/

variable {D}

theorem hit_symm (x y : ℕ) : ∀ (o : List ℕ) (k : ℕ), D.hit k o x y = D.hit k o y x
  | [], _ => rfl
  | a :: o, k => by
    simp only [hit]
    rw [hit_symm x y o]
    split_ifs with h1 h2 <;> first | rfl | (subst h1; subst h2; rfl)

theorem hit_append (x y : ℕ) (r : List ℕ) : ∀ (o : List ℕ) (k : ℕ), x ∈ o ∨ y ∈ o →
    D.hit k (o ++ r) x y = D.hit k o x y
  | [], _, h => by simp at h
  | a :: o, k, h => by
    simp only [List.cons_append, hit]
    split_ifs with h1 h2
    · rfl
    · rfl
    · refine hit_append x y r o _ ?_
      simp only [List.mem_cons] at h
      rcases h with (h | h) | (h | h)
      · exact absurd h.symm h1
      · exact Or.inl h
      · exact absurd h.symm h2
      · exact Or.inr h

theorem wt_push (o : List ℕ) (v x y : ℕ) (h : x ∈ o ∨ y ∈ o) :
    D.wt (push o v) x y = D.wt o x y := by
  unfold push
  split_ifs
  · rfl
  · unfold wt; rw [hit_append x y [v] o 0 h]

/-- The order of the first visits of a walk. -/
def ord (h : List (Fin D.n)) : List ℕ := h.foldl (fun o x => push o x.val) []

theorem ord_append (h : List (Fin D.n)) (v : Fin D.n) :
    ord (h ++ [v]) = push (ord h) v.val := by simp [ord, List.foldl_append]

theorem mem_ord (x : Fin D.n) (h : List (Fin D.n)) : x.val ∈ ord h ↔ x ∈ h := by
  induction h using List.reverseRecOn with
  | nil => simp [ord]
  | append_singleton h v ih =>
    rw [ord_append, push]
    split_ifs with hv
    · rw [ih, List.mem_append, List.mem_singleton]
      constructor
      · exact Or.inl
      · rintro (h1 | rfl)
        · exact h1
        · exact ih.1 hv
    · rw [List.mem_append, ih, List.mem_append, List.mem_singleton, List.mem_singleton, Fin.ext_iff]

theorem ord_lt (h : List (Fin D.n)) : ∀ a ∈ ord h, a < D.n := by
  induction h using List.reverseRecOn with
  | nil => simp [ord]
  | append_singleton h v ih =>
    rw [ord_append, push]
    split_ifs with hv
    · exact ih
    · intro a ha
      rcases List.mem_append.1 ha with h1 | h1
      · exact ih a h1
      · rw [List.mem_singleton.1 h1]; exact v.isLt

theorem ord_nodup (h : List (Fin D.n)) : (ord h).Nodup := by
  induction h using List.reverseRecOn with
  | nil => simp [ord]
  | append_singleton h v ih =>
    rw [ord_append, push]
    split_ifs with hv
    · exact ih
    · exact List.nodup_append.2 ⟨ih, by simp, fun a ha b hb => by
        rw [List.mem_singleton.1 hb]; rintro rfl; exact hv ha⟩

/-- **The adversary**: the true weights after the walk `h`. -/
noncomputable def pol {p q : ℕ} (hV : D.Valid p q) (h : List (Fin D.n)) : Sym2 (Fin D.n) → ℝ :=
  Sym2.lift ⟨fun x y => (D.wt (ord h) x y : ℝ), fun x y => by
    show ((D.wt (ord h) x y : ℕ) : ℝ) = (D.wt (ord h) y x : ℕ)
    unfold wt; rw [hit_symm, (hV.2.1 x y).1, (hV.2.1 x y).2.1]⟩

theorem pol_mk {p q : ℕ} (hV : D.Valid p q) (h : List (Fin D.n)) (x y : Fin D.n) :
    pol hV h s(x, y) = (D.wt (ord h) x y : ℝ) := rfl

theorem pol_stable {p q : ℕ} (hV : D.Valid p q) (h : List (Fin D.n)) (v : Fin D.n)
    (e : Sym2 (Fin D.n)) (he : ∃ x ∈ h, x ∈ e) : pol hV (h ++ [v]) e = pol hV h e := by
  induction e with
  | h x y =>
    rw [pol_mk, pol_mk, ord_append, wt_push]
    obtain ⟨z, hz, hze⟩ := he
    rcases Sym2.mem_iff.1 hze with rfl | rfl
    · exact Or.inl ((mem_ord _ _).2 hz)
    · exact Or.inr ((mem_ord _ _).2 hz)

/-! ## Weights of walks -/

theorem walkWeight_congr {α : Type} {w w' : Sym2 α → ℝ} : ∀ l : List α,
    (∀ e, (∃ x ∈ l, x ∈ e) → w e = w' e) → walkWeight w l = walkWeight w' l
  | [], _ => rfl
  | [_], _ => rfl
  | a :: b :: l, h => by
    simp only [walkWeight]
    rw [h s(a, b) ⟨a, by simp, by simp⟩, walkWeight_congr (b :: l) fun e ⟨x, hx, hxe⟩ =>
      h e ⟨x, List.mem_cons_of_mem _ hx, hxe⟩]

theorem walkWeight_concat {α : Type} (w : Sym2 α → ℝ) (v : α) : ∀ (l : List α) (u : α),
    l.getLast? = some u → walkWeight w (l ++ [v]) = walkWeight w l + w s(u, v)
  | [], _, h => by simp at h
  | [a], u, h => by
    obtain rfl : a = u := by simpa using h
    simp [walkWeight]
  | a :: b :: l, u, h => by
    have h' : (b :: l).getLast? = some u := by rwa [List.getLast?_cons_cons] at h
    have ih := walkWeight_concat w v (b :: l) u h'
    simp only [List.cons_append, walkWeight] at ih ⊢
    rw [ih, add_assoc]

theorem cost_eq {p q : ℕ} (hV : D.Valid p q) (h : List (Fin D.n)) : ∀ l : List (Fin D.n),
    walkWeight (pol hV h) l = (D.cost (ord h) (l.map Fin.val) : ℝ)
  | [] => by simp [walkWeight, cost]
  | [_] => by simp [walkWeight, cost]
  | a :: b :: l => by
    have ih := cost_eq hV h (b :: l)
    simp only [List.map_cons] at ih
    simp only [walkWeight, List.map_cons, cost, Nat.cast_add]
    rw [ih, pol_mk]

/-! ## Soundness of the check -/

/-- **Invariant**: after every walk the check has a table `g` that bounds the travelled weight at
the robot's node from below. -/
theorem check_walk {p q P Q f₀ : ℕ} {g₀ : List ℕ} (hV : D.Valid p q)
    (hc : D.check P Q f₀ [D.s.val] g₀ = true) (h0 : g₀.getD D.s 0 = 0) (h : List (Fin D.n)) :
    h.head? = some D.s → h.IsChain (· ≠ ·) →
    ∃ f g, D.check P Q f (ord h) g = true ∧ ∃ u, h.getLast? = some u ∧
      ((g.getD u.val 0 : ℕ) : ℝ) ≤ walkWeight (pol hV h) h := by
  induction h using List.reverseRecOn with
  | nil => intro h; simp at h
  | append_singleton h v ih =>
    intro hs hch
    rcases List.eq_nil_or_concat h with rfl | ⟨h', z, hz⟩
    · obtain rfl : v = D.s := by simpa using hs
      refine ⟨f₀, g₀, by simpa [ord, push] using hc, D.s, by simp, ?_⟩
      rw [h0]; simp [walkWeight]
    · have hne : h ≠ [] := by rw [hz]; simp
      have hs' : h.head? = some D.s := by
        rw [List.head?_append_of_ne_nil _ hne] at hs; exact hs
      rw [List.isChain_append] at hch
      obtain ⟨f, g, hf, u, hu, hg⟩ := ih hs' hch.1
      have huv : u ≠ v := hch.2.2 u (by simp [hu]) v (by simp)
      have huh : u ∈ h := List.mem_of_getLast? hu
      have huo : u.val ∈ ord h := (mem_ord _ _).2 huh
      have hw : walkWeight (pol hV (h ++ [v])) (h ++ [v]) =
          walkWeight (pol hV h) h + (D.wt (ord h) u v : ℝ) := by
        rw [walkWeight_concat _ v h u hu, pol_stable hV h v _ ⟨u, huh, by simp⟩, pol_mk]
        congr 1
        exact walkWeight_congr h fun e he => pol_stable hV h v e he
      cases f with
      | zero => simp [check] at hf
      | succ f =>
        by_cases hv : v.val ∈ ord h
        · refine ⟨f + 1, g, ?_, v, by simp, ?_⟩
          · rw [ord_append, push, ite_eq_left hv]; exact hf
          · have h1 := (Bool.and_eq_true_iff.1 (by rw [check] at hf; exact hf)).1
            unfold closed at h1
            have h2 := List.all_eq_true.1 (List.all_eq_true.1 h1 _ huo) _ hv
            have h3 : ¬ u.val = v.val := fun h => huv (Fin.ext h)
            rw [Bool.or_eq_true, beq_iff_eq, or_iff_right h3] at h2
            have h4 : g.getD v.val 0 ≤ g.getD u.val 0 + D.wt (ord h) u v := Nat.le_of_ble_eq_true h2
            rw [hw]
            have h5 : ((g.getD v.val 0 : ℕ) : ℝ) ≤ (g.getD u.val 0 : ℕ) + (D.wt (ord h) u v : ℕ) := by
              exact_mod_cast h4
            linarith
        · have h1 := (Bool.and_eq_true_iff.1 (by rw [check] at hf; exact hf)).2
          have hlen : ((ord h).length == D.n) = false := by
            rw [beq_eq_false_iff_ne]
            intro hl
            have hnd : (ord h).Nodup := ord_nodup h
            have hsub : (ord h).toFinset ⊆ Finset.range D.n := fun a ha =>
              Finset.mem_range.2 (ord_lt h a (List.mem_toFinset.1 ha))
            have := Finset.eq_of_subset_of_card_le hsub
              (by rw [Finset.card_range, List.toFinset_card_of_nodup hnd, hl])
            exact hv (List.mem_toFinset.1 (this ▸ Finset.mem_range.2 v.isLt))
          rw [hlen, Bool.cond_false] at h1
          have h2 := List.all_eq_true.1 h1 v.val (List.mem_range.2 v.isLt)
          have h3 : (ord h).elem v.val = false := by
            rw [Bool.eq_false_iff]; intro h; exact hv (List.elem_iff.1 h)
          rw [h3, Bool.false_or, Bool.and_eq_true] at h2
          refine ⟨f, D.next (ord h) g v, ?_, v, by simp, ?_⟩
          · rw [ord_append, push, ite_eq_right hv]; exact h2.2
          · have h4 := Nat.le_of_ble_eq_true (List.all_eq_true.1 h2.1 _ huo)
            rw [hw]
            have h5 : (((D.next (ord h) g v).getD v.val 0 : ℕ) : ℝ) ≤
                (g.getD u.val 0 : ℕ) + (D.wt (ord h) u v : ℕ) := by exact_mod_cast h4
            linarith

/-- The announced lower bound `lo` of each edge. -/
noncomputable def lower {p q : ℕ} (hV : D.Valid p q) : Sym2 (Fin D.n) → ℝ :=
  Sym2.lift ⟨fun x y => (D.low x y : ℝ), fun x y => congrArg Nat.cast (hV.2.1 x y).1⟩

/-- The instance data of the game: the complete graph, the interval `[lo, θ lo]` on each edge. -/
noncomputable abbrev known {p q : ℕ} (hV : D.Valid p q) (θ : ℝ) (hθ : 1 ≤ θ) : Known where
  n := D.n
  G := ⊤
  connected := by
    have : Nonempty (Fin D.n) := ⟨D.s⟩
    exact SimpleGraph.connected_top
  lo := lower hV
  hi e := θ * lower hV e
  lo_pos e he := by
    induction e with
    | h x y => exact Nat.cast_pos.2 ((hV.2.1 x y).2.2 he).1
  lo_le_hi e he := by
    induction e with
    | h x y =>
      have h : (0 : ℝ) < D.low x y := Nat.cast_pos.2 ((hV.2.1 x y).2.2 he).1
      show (D.low x y : ℝ) ≤ θ * D.low x y
      nlinarith
  s := D.s
  t := D.t
  s_ne_t := hV.1

theorem known_vartheta {p q : ℕ} (hV : D.Valid p q) (θ : ℝ) (hθ : 1 ≤ θ) :
    (known hV θ hθ).vartheta = θ := by
  have : Nonempty (known hV θ hθ).G.edgeSet := ⟨⟨s(D.s, D.t), hV.1⟩⟩
  have hc : ∀ e : (known hV θ hθ).G.edgeSet, (known hV θ hθ).hi e / (known hV θ hθ).lo e = θ :=
    fun e => mul_div_cancel_right₀ θ ((known hV θ hθ).lo_pos e e.2).ne'
  simp only [Known.vartheta, hc, ciSup_const]

/-- **Soundness**: if the check of `P / Q` succeeds on a game with interval ratio `p / q`, then for
every `θ ≥ p / q` every algorithm that explores all instances has ratio at least `P / Q` on an
instance with `ϑ = θ`. -/
theorem ratio_ge {p q P Q f₀ : ℕ} {g₀ : List ℕ} (hV : D.Valid p q) (hq : 0 < q) (hQ : 0 < Q)
    (hc : D.check P Q f₀ [D.s.val] g₀ = true) (h0 : g₀.getD D.s 0 = 0)
    (A : Algorithm) (hsol : ∀ I : Instance, Solves A I) (θ : ℝ) (hθ1 : 1 ≤ θ)
    (hθ : (p : ℝ) / q ≤ θ) :
    ∃ I : Instance, I.known.vartheta = θ ∧ (P : ℝ) / Q ≤ ratio A I := by
  have hq' : (0 : ℝ) < q := Nat.cast_pos.2 hq
  have hQ' : (0 : ℝ) < Q := Nat.cast_pos.2 hQ
  have hmem : ∀ h, ∀ e ∈ (known hV θ hθ1).G.edgeSet,
      (known hV θ hθ1).lo e ≤ pol hV h e ∧ pol hV h e ≤ (known hV θ hθ1).hi e := by
    intro h e he
    induction e with
    | h x y =>
      obtain ⟨a1, a2, a3⟩ := (hV.2.1 x y).2.2 he
      have b1 : (0 : ℝ) < D.low x y := Nat.cast_pos.2 a1
      have b2 : (D.low x y : ℝ) ≤ D.high x y := Nat.cast_le.2 a2
      have b3 : (q : ℝ) * D.high x y ≤ p * D.low x y := by exact_mod_cast a3
      rw [div_le_iff₀ hq'] at hθ
      have b4 : (D.high x y : ℝ) ≤ θ * D.low x y := by
        refine le_of_mul_le_mul_left (b3.trans ?_) hq'
        nlinarith
      show (D.low x y : ℝ) ≤ (D.wt (ord h) x y : ℝ) ∧ (D.wt (ord h) x y : ℝ) ≤ θ * D.low x y
      unfold wt
      cases D.hit 0 (ord h) x y
      · exact ⟨le_rfl, by simp only [Bool.cond_false]; nlinarith⟩
      · exact ⟨b2, b4⟩
  obtain ⟨h, ⟨d1, d2⟩, d3, d4, d5⟩ := EstimatesLower.adaptive_instance A (known hV θ hθ1) (pol hV)
    hmem (fun h v e he => pol_stable hV h v e he) hsol
  have d4' : h.IsChain (· ≠ ·) := d4
  obtain ⟨f, g, hf, u, hu, hg⟩ := check_walk hV hc h0 h d3 d4'
  have hut : u = D.t := by
    rw [List.getLastD_eq_getLast?, hu] at d1; exact d1
  subst hut
  refine ⟨⟨known hV θ hθ1, pol hV h, hmem h⟩, known_vartheta hV θ hθ1, ?_⟩
  -- the check at the end
  obtain ⟨T, hT, hle⟩ : ∃ T ∈ D.tours,
      P * D.cost (ord h) (T.map Fin.val) ≤ Q * g.getD D.t 0 := by
    cases f with
    | zero => simp [check] at hf
    | succ f =>
      have h1 := (Bool.and_eq_true_iff.1 (by rw [check] at hf; exact hf)).2
      have hlen : ((ord h).length == D.n) = true := by
        rw [beq_iff_eq]
        have hsub : (ord h).toFinset = Finset.range D.n := by
          ext a
          rw [List.mem_toFinset, Finset.mem_range]
          exact ⟨ord_lt h a, fun ha => (mem_ord ⟨a, ha⟩ h).2 (d2 ⟨a, ha⟩)⟩
        rw [← List.toFinset_card_of_nodup (ord_nodup h), hsub, Finset.card_range]
      rw [hlen, Bool.cond_true] at h1
      obtain ⟨T, hT, h2⟩ := List.any_eq_true.1 h1
      exact ⟨T, hT, Nat.le_of_ble_eq_true h2⟩
  obtain ⟨t1, t2, t3, t4⟩ := hV.2.2 T hT
  have hw0 : ∀ e, 0 ≤ pol hV h e := by
    intro e
    induction e with
    | h x y => rw [pol_mk]; exact Nat.cast_nonneg _
  have hge0 : ∀ l : List (Fin D.n), 0 ≤ walkWeight (pol hV h) l := fun l => by
    rw [cost_eq]; exact Nat.cast_nonneg _
  have hopt : opt ⟨known hV θ hθ1, pol hV h, hmem h⟩ ≤ walkWeight (pol hV h) T :=
    csInf_le ⟨0, by rintro _ ⟨l, -, rfl⟩; exact hge0 l⟩ ⟨T, ⟨t1, t2, t3, t4⟩, rfl⟩
  have hpos : 0 < opt ⟨known hV θ hθ1, pol hV h, hmem h⟩ := by
    refine zero_lt_one.trans_le (le_csInf ⟨_, T, ⟨t1, t2, t3, t4⟩, rfl⟩ ?_)
    rintro _ ⟨l, ⟨q1, q2, q3, -⟩, rfl⟩
    match l, q1, q2, q3 with
    | [], q1, _, _ => simp at q1
    | [x], q1, q2, _ =>
      simp only [List.head?_cons, List.getLast?_singleton, Option.some.injEq] at q1 q2
      exact absurd (q1.symm.trans q2) hV.1
    | x :: y :: l, _, _, q3 =>
      have q4 := (List.isChain_cons_cons.1 q3).1
      have r1 : (D.low x y : ℝ) ≤ pol hV h s(x, y) := (hmem h s(x, y) q4).1
      have r2 : (1 : ℝ) ≤ D.low x y := by exact_mod_cast ((hV.2.1 x y).2.2 q4).1
      have r3 := hge0 (y :: l)
      show 1 ≤ pol hV h s(x, y) + walkWeight (pol hV h) (y :: l)
      linarith
  unfold ratio
  rw [div_le_div_iff₀ hQ' hpos, d5]
  rw [cost_eq] at hopt
  have hle' : (P : ℝ) * D.cost (ord h) (T.map Fin.val) ≤ Q * (g.getD D.t.val 0 : ℕ) := by
    exact_mod_cast hle
  have e1 := mul_le_mul_of_nonneg_left hopt (Nat.cast_nonneg (α := ℝ) P)
  have e2 := mul_le_mul_of_nonneg_left hg hQ'.le
  calc (P : ℝ) * opt ⟨known hV θ hθ1, pol hV h, hmem h⟩ ≤ Q * walkWeight (pol hV h) h :=
        e1.trans (hle'.trans e2)
    _ = _ := mul_comm _ _

end Game

/-! ## The four games -/

/-- **The game at `θ = 2`**, five nodes, ratio `14/9` (the instance found in hub task #7369). -/
def gameTwo : Game where
  n := 5
  s := 0
  t := 4
  lo := [0, 2, 2, 2, 2,
    2, 0, 2, 2, 3,
    2, 2, 0, 2, 3,
    2, 2, 2, 0, 3,
    2, 3, 3, 3, 0]
  hi := [0, 4, 2, 2, 4,
    4, 0, 4, 4, 6,
    2, 4, 0, 4, 6,
    2, 4, 4, 0, 6,
    4, 6, 6, 6, 0]
  tab := [0x4400040400044000000000000000000000001004400840400844000e84210,
    0x4400000000400400404000000000004040040040000000044000000000,
    0x4400040400044000000]
  tours := [[0, 1, 2, 3, 4], [0, 1, 3, 2, 4], [0, 2, 1, 3, 4], [0, 2, 3, 1, 4], [0, 3, 1, 2, 4],
    [0, 3, 2, 1, 4]]

theorem gameTwo_valid : gameTwo.Valid 2 1 := by decide +kernel

set_option maxRecDepth 100000 in
theorem gameTwo_check : gameTwo.check 14 9 5 [0] [0, 0, 0, 0, 0] = true := by decide +kernel

/-- **The game at `θ = 3`**, five nodes, all lower bounds `2`, ratio `7/4`. -/
def gameThree : Game where
  n := 5
  s := 0
  t := 4
  lo := [0, 2, 2, 2, 2,
    2, 0, 2, 2, 2,
    2, 2, 0, 2, 2,
    2, 2, 2, 0, 2,
    2, 2, 2, 2, 0]
  hi := [0, 2, 2, 2, 6,
    2, 0, 6, 6, 6,
    2, 6, 0, 6, 6,
    2, 6, 6, 0, 6,
    6, 6, 6, 6, 0]
  tab := [0x4400040400044000000000000000000100001004400840400844000684210,
    0x4400000000400400404000000000004040040040000000044000000000,
    0x40400044000000]
  tours := [[0, 1, 2, 3, 4], [0, 2, 1, 3, 4], [0, 1, 3, 2, 4], [0, 2, 3, 1, 4], [0, 3, 1, 2, 4],
    [0, 3, 2, 1, 4]]

theorem gameThree_valid : gameThree.Valid 3 1 := by decide +kernel

set_option maxRecDepth 100000 in
theorem gameThree_check : gameThree.check 7 4 5 [0] [0, 0, 0, 0, 0] = true := by decide +kernel

/-- **The game at `θ = 4`**, six nodes, ratio `19/10`. -/
def gameFour : Game where
  n := 6
  s := 0
  t := 5
  lo := [0, 24, 24, 25, 27, 16,
    24, 0, 20, 16, 15, 20,
    24, 20, 0, 16, 16, 19,
    25, 16, 16, 0, 15, 18,
    27, 15, 16, 15, 0, 15,
    16, 20, 19, 18, 15, 0]
  hi := [0, 24, 24, 100, 27, 64,
    24, 0, 80, 64, 60, 80,
    24, 80, 0, 64, 64, 76,
    100, 64, 64, 0, 60, 72,
    27, 60, 64, 60, 0, 60,
    64, 80, 76, 72, 60, 0]
  tab := [0x20825001800a2900182022900282880a00304928000728c30c20,
    0x20840000000000000000410800030090800010401000020840000000000000,
    0x820004001040100000000000000020802002808802000820004000000000,
    0x180022100080080200100108000000000000002002100180022100000000,
    0x10810000401010000840020000010000000000000000008210000000,
    0x0,
    0x0,
    0x2000000000000000000000000000840000020080000042000000000000000000,
    0x1000200002008000000000000000000000000040100001000200000000000004,
    0x108000004010000008400000000000000000000000000108000000000000,
    0x0,
    0x84000002008000004200000000000000000000000000000000,
    0x420000000000000000000000000000000000000000000000000000000000,
    0x80000000000020080000000000000000200040008000080000000000000000,
    0x802000020004000000000000084000000000000000000802000000000000800,
    0x0,
    0x401000010002000000000000042000000000000000000000000000,
    0x20004000800008000000000000000000004200000000,
    0x80000800100020000000000000000000000000000000000000000000000000,
    0x200040000401000000000000000000210000000000000000000,
    0x21,
    0x108000000000000100020000200800000000000000000000000000000,
    0x2000000000000000008020000000000008000080000000000020080000000000,
    0x21000000000000000000000800008001000,
    0x2100000080200000108000000000000000000000000000000000000000000,
    0x0,
    0x1080000000000000084000000000000000000000000000000000,
    0x80200002000400000000000008400000000000000,
    0x10800000000000000000000000000210000000000000200040000401000,
    0x21000000802]
  tours := [[0, 1, 3, 2, 4, 5], [0, 1, 2, 3, 4, 5], [0, 1, 4, 2, 3, 5], [0, 2, 1, 3, 4, 5],
    [0, 2, 4, 3, 1, 5], [0, 3, 2, 4, 1, 5], [0, 2, 4, 1, 3, 5], [0, 2, 3, 1, 4, 5],
    [0, 4, 2, 3, 1, 5], [0, 3, 1, 2, 4, 5], [0, 4, 3, 2, 1, 5], [0, 3, 1, 4, 2, 5],
    [0, 3, 2, 1, 4, 5], [0, 4, 1, 2, 3, 5], [0, 4, 1, 3, 2, 5], [0, 4, 2, 1, 3, 5],
    [0, 4, 3, 1, 2, 5], [0, 2, 3, 4, 1, 5], [0, 3, 4, 2, 1, 5]]

theorem gameFour_valid : gameFour.Valid 4 1 := by decide +kernel

set_option maxRecDepth 100000 in
theorem gameFour_check : gameFour.check 19 10 6 [0] [0, 0, 0, 0, 0, 0] = true := by decide +kernel

/-- **The game at `θ = 25/4`**, six nodes, ratio `2`. -/
def gameLarge : Game where
  n := 6
  s := 0
  t := 5
  lo := [0, 19, 19, 20, 25, 11,
    19, 0, 15, 13, 14, 8,
    19, 15, 0, 13, 14, 8,
    20, 13, 13, 0, 16, 8,
    25, 14, 14, 16, 0, 8,
    11, 8, 8, 8, 8, 0]
  hi := [0, 19, 19, 125, 156, 68,
    19, 0, 93, 81, 87, 50,
    19, 93, 0, 81, 87, 50,
    125, 81, 81, 0, 100, 50,
    156, 87, 87, 100, 0, 50,
    68, 50, 50, 50, 50, 0]
  tab := [0xa4104001800a2900182022900282880a003049280003a8c30c20,
    0x20840000000000000000410800030090800010401000020840000000000000,
    0x820004001040100000000000000020802002808802000820004000000000,
    0x180022100080080200100108000000000000002002100180022100000000,
    0x200000200210000208020000410800000000000000008210000000,
    0x0,
    0x0,
    0x2000000000000000000000000000840000020080000042000000000000000000,
    0x1000200002008000000000000000000000000040100001000200000000000004,
    0x108000004010000008400000000000000000000000000108000000000000,
    0x0,
    0x84000002008000004200000000000000000000000000000000,
    0x420000000000000000000000000000000000000000000000000000000000,
    0x80000000000020080000000000000000200040008000080000000000000000,
    0x802000020004000000000000084000000000000000000802000000000000800,
    0x0,
    0x401000010002000000000000042000000000000000000000000000,
    0x20004000800008000000000000000000004200000000,
    0x80000800100020000000000000000000000000000000000000000000000000,
    0x200040000401000000000000000000210000000000000000000,
    0x21,
    0x108000000000000100020000200800000000000000000000000000000,
    0x2000000000000000008020000000000008000080000000000020080000000000,
    0x21000000000000000000000800008001000,
    0x2100000080200000108000000000000000000000000000000000000000000,
    0x0,
    0x1080000040100000084000000000000000000000000000000000,
    0x80200002000400000000000008400000000000000,
    0x10800000000000000000000000000210000000000000200040000401000,
    0x21000000000]
  tours := [[0, 1, 3, 2, 4, 5], [0, 1, 2, 3, 4, 5], [0, 2, 1, 3, 4, 5], [0, 1, 4, 2, 3, 5],
    [0, 3, 1, 2, 4, 5], [0, 2, 3, 1, 4, 5], [0, 3, 2, 1, 4, 5], [0, 2, 4, 1, 3, 5],
    [0, 3, 1, 4, 2, 5], [0, 3, 2, 4, 1, 5], [0, 4, 1, 2, 3, 5], [0, 4, 1, 3, 2, 5],
    [0, 4, 2, 1, 3, 5], [0, 4, 2, 3, 1, 5], [0, 4, 3, 1, 2, 5], [0, 4, 3, 2, 1, 5]]

theorem gameLarge_valid : gameLarge.Valid 25 4 := by decide +kernel

set_option maxRecDepth 100000 in
theorem gameLarge_check : gameLarge.check 2 1 6 [0] [0, 0, 0, 0, 0, 0] = true := by decide +kernel

/-! ## The bounds -/

/-- **Ratio `14/9 > 3/2` for every `θ ≥ 2`.** -/
theorem ratio_ge_two (A : Algorithm) (hsol : ∀ I : Instance, Solves A I) (θ : ℝ) (hθ : 2 ≤ θ) :
    ∃ I : Instance, I.known.vartheta = θ ∧ (14 / 9 : ℝ) ≤ ratio A I := by
  simpa using Game.ratio_ge gameTwo_valid one_pos (by norm_num) gameTwo_check rfl A hsol θ
    (by linarith) (by simpa using hθ)

/-- **Ratio `7/4` for every `θ ≥ 3`.** -/
theorem ratio_ge_three (A : Algorithm) (hsol : ∀ I : Instance, Solves A I) (θ : ℝ) (hθ : 3 ≤ θ) :
    ∃ I : Instance, I.known.vartheta = θ ∧ (7 / 4 : ℝ) ≤ ratio A I := by
  simpa using Game.ratio_ge gameThree_valid one_pos (by norm_num) gameThree_check rfl A hsol θ
    (by linarith) (by simpa using hθ)

/-- **Ratio `19/10` for every `θ ≥ 4`.** -/
theorem ratio_ge_four (A : Algorithm) (hsol : ∀ I : Instance, Solves A I) (θ : ℝ) (hθ : 4 ≤ θ) :
    ∃ I : Instance, I.known.vartheta = θ ∧ (19 / 10 : ℝ) ≤ ratio A I := by
  simpa using Game.ratio_ge gameFour_valid one_pos (by norm_num) gameFour_check rfl A hsol θ
    (by linarith) (by simpa using hθ)

/-- **Ratio `2` for every `θ ≥ 25/4`**: the value of [Gehnen2025Graph] Theorem 3 there. -/
theorem ratio_ge_large (A : Algorithm) (hsol : ∀ I : Instance, Solves A I) (θ : ℝ)
    (hθ : 25 / 4 ≤ θ) : ∃ I : Instance, I.known.vartheta = θ ∧ (2 : ℝ) ≤ ratio A I := by
  simpa using Game.ratio_ge gameLarge_valid (by norm_num) one_pos gameLarge_check rfl A hsol θ
    (by linarith) (by simpa using hθ)

/-- The bound proved for each `ϑ`: `min ϑ (3/2)` below `2` (`EstimatesLower`), then `14/9`, `7/4`,
`19/10` and `2` from `2`, `3`, `4` and `25/4` on. -/
noncomputable def bound (θ : ℝ) : ℝ :=
  if 25 / 4 ≤ θ then 2 else if 4 ≤ θ then 19 / 10 else if 3 ≤ θ then 7 / 4
  else if 2 ≤ θ then 14 / 9 else min θ (3 / 2)

/-- **The lower bound `bound ϑ` on `model_estimates`**, for every `ϑ ≥ 1`.  It is above `3/2` for
every `ϑ ≥ 2`; it is weaker than row E2 for `3/2 < ϑ < 25/4`. -/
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
  by_cases h1 : 25 / 4 ≤ model_estimates.q w₀
  · exact fin 2 (by simp only [bound, h1, ite_true]) (ratio_ge_large alg hs _ h1)
  by_cases h2 : 4 ≤ model_estimates.q w₀
  · exact fin (19 / 10) (by simp only [bound, h1, h2, ite_true, ite_false]) (ratio_ge_four alg hs _ h2)
  by_cases h3 : 3 ≤ model_estimates.q w₀
  · exact fin (7 / 4) (by simp only [bound, h1, h2, h3, ite_true, ite_false])
      (ratio_ge_three alg hs _ h3)
  by_cases h4 : 2 ≤ model_estimates.q w₀
  · exact fin (14 / 9) (by simp only [bound, h1, h2, h3, h4, ite_true, ite_false])
      (ratio_ge_two alg hs _ h4)
  · have hb : bound (model_estimates.q w₀) = min (model_estimates.q w₀) (3 / 2) := by
      simp only [bound, h1, h2, h3, h4, ite_false]
    obtain ⟨w, a1, a2, a3⟩ := EstimatesLower.needsAt_min_three_halves alg hsol w₀ hw₀ hw ε hε
    exact ⟨w, a1, a2, by simp only [hb]; exact a3⟩

/-- **[Gehnen2025Graph] Theorem 3 outside `(3/2, 25/4)`**: the bound `min(ϑ, 2)` of row E2 holds at
every instance with `1 ≤ ϑ ≤ 3/2` or `ϑ ≥ 25/4`.  The row itself asks for every `ϑ ≥ 1`. -/
theorem needsAt_min_two_of_outside :
    RNeedsAt model_estimates.toModel model_estimates.q
      (fun w => (1 : ℝ) ≤ model_estimates.q w ∧
        (model_estimates.q w ≤ 3 / 2 ∨ 25 / 4 ≤ model_estimates.q w))
      (fun w => min (model_estimates.q w) 2) := by
  intro alg hsol w₀ hw₀ hw ε hε
  rcases hw.2 with h | h
  · exact EstimatesLower.needsAt_of_le_three_halves alg hsol w₀ hw₀ ⟨hw.1, h⟩ ε hε
  · obtain ⟨I, h1, h2⟩ := ratio_ge_large alg (fun I => hsol I trivial) _ h
    exact ⟨I, trivial, h1, ((sub_le_self _ hε.le).trans (min_le_right _ _)).trans h2⟩

end MobilityMatters.Survey.OnlineExploration.EstimatesLowerTwo

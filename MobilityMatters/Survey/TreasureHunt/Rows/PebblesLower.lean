module

public import MobilityMatters.Survey.TreasureHunt.PebbleModel
public import MobilityMatters.Survey.TreasureHunt.Rows.AdviceLower.Engine.TreeFacts

@[expose] public section

/-!
# Treasure hunt guided by pebbles: time `Ω(D log Δ)` for any number of pebbles (hub task #6468)

**Source** ([Gorain2022Pebble], arXiv 2103.05933v1, Lemma 3.1 and Theorem 3.1, p.23): the oracle's
pebbles give the agent one bit per visited node, so in `t` traversals the agent follows at most
`2^t` port sequences, while the treasure has exponentially many (in `D`) possible places.

**Proof here.**  The same counting, on the trees `T x` (`x : Fin D → Fin k`) of
`AdviceLower/Engine/Tree.lean`: a path `v_0 … v_D` from the start `v_0` to the treasure `v_D`, with
`k` children at each `v_i`, `i < D`, of which `v_(i+1)` is the one with the slot `x i`.  At a
node the agent learns at most three bits (`pebbleLetter`: internal or leaf, pebble or not,
treasure or not).  Two trees that agree above the agent's node and show the same three bits there
make the agent take the same step (`pebbleNext_same`), rounds in which it stays included.  So at most
`8 ^ (m + 1)` of the `k ^ D` trees are solved within `m` traversals (`card_le_of_hits`).  With
`time ≥ D` (`depth_le_of_hits`) this gives the constant `c = 7`.

| Source | Lean | Status |
|---|---|---|
| Lemma 3.1 p.23 (few port sequences in `t` traversals) | `card_le_of_letter`, `card_le_of_hits` (as a bound on the trees solved; base `8`, not `2`) | PROVED (in this form) |
| Thm 3.1 p.23: `Ω(D log Δ)` time, any number of pebbles | `gorainLower_proved : gorainLower` | PROVED |

**Declared deviations.**
* The hard trees are the caterpillars `T x` and not the paper's complete trees; the statement
  `gorainLower` asks for a tree of maximum degree `Δ` with the treasure at distance `D`, and does not
  fix its shape.  The degrees of `T x` tell the agent whether a node is a leaf, hence the larger base.
* `k = Δ` for `D = 1` and `k = Δ - 1` for `D ≥ 2`, so that the maximum degree is exactly `Δ`.
* `D` is the distance from the start to the treasure, as in the paper's proof (its theorem says
  "diameter"); see the paragraph "Quantifiers" of `PebbleModel.lean`.
* `Δ = 2`, `D ≥ 1` are included.
* The instances carry node labels (`labelsVisible`), which the view `OracleView` of the model
  never shows: the nodes are anonymous for the agent.
-/

namespace MobilityMatters.Survey.TreasureHunt.PebblesLower

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.TreasureHunt.Models
open MobilityMatters.Survey.TreasureHunt.AdviceLower

variable {D k : ℕ}

/-! ### The maximum degree of the trees -/

/-- The neighbours of a node are as many as its ports. -/
theorem card_neighborFinset_eq (w : GraphAgentInstance) (v : Fin w.n) :
    (letI := w.hAdj; (w.H.neighborFinset v).card) = w.G.degree v := by
  let := w.hAdj
  let f : Fin (w.G.degree v) → Fin w.n := fun p =>
    w.G.nbr v ⟨p.val, p.isLt.trans_le (w.G.degree_le v)⟩
  have hf : Function.Injective f := by
    intro p q h
    by_contra hpq
    exact w.G.nbr_inj v _ _ p.isLt q.isLt
      (fun e => hpq (Fin.ext (Fin.mk.inj e))) h
  have h : w.H.neighborFinset v = Finset.univ.image f := by
    ext u
    rw [SimpleGraph.mem_neighborFinset, w.compat, Finset.mem_image]
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨⟨p.val, hp⟩, Finset.mem_univ _, rfl⟩
    · rintro ⟨p, -, rfl⟩
      exact ⟨_, p.isLt, rfl⟩
  show (w.H.neighborFinset v).card = _
  rw [h, Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_fin]

/-- The tree `T x` with one hunter. -/
noncomputable abbrev pebbleTree (x : Fin D → Fin k) : GraphAgentInstance :=
  millerTree D k 1 le_rfl x

/-- The maximum degree of `T x` is `d`, when `d` bounds the degrees and one node has it. -/
theorem pebbleΔ_eq (x : Fin D → Fin k) {d : ℕ}
    (hle : ∀ v : Fin (D * k + 1), mDeg x v.val ≤ d)
    (hex : ∃ v : Fin (D * k + 1), mDeg x v.val = d) : pebbleΔ (pebbleTree x) = d := by
  have key : ∀ v : Fin (pebbleTree x).n, (letI := (pebbleTree x).hAdj;
      ((pebbleTree x).H.neighborFinset v).card) = mDeg x v.val :=
    fun v => card_neighborFinset_eq (pebbleTree x) v
  unfold pebbleΔ DesignerLabels.maxDegree
  apply le_antisymm
  · exact Finset.sup_le fun v _ => (key v).le.trans (hle v)
  · obtain ⟨v, hv⟩ := hex
    rw [← hv, ← key v]
    let := (pebbleTree x).hAdj
    exact Finset.le_sup (f := fun v => ((pebbleTree x).H.neighborFinset v).card)
      (Finset.mem_univ v)

/-- For `D = 1` the tree is the star with `k` leaves. -/
theorem pebbleΔ_one (hk : 1 ≤ k) (x : Fin 1 → Fin k) : pebbleΔ (pebbleTree x) = k := by
  refine pebbleΔ_eq x (fun v => ?_) ⟨0, by simp [mDeg]⟩
  unfold mDeg mInternal
  split_ifs with h1 h2 h3
  · exact le_rfl
  · omega
  · have := of_decide_eq_true h3; omega
  · exact hk

/-- For `D ≥ 2` the internal nodes of the path have degree `k + 1`. -/
theorem pebbleΔ_two (hD : 2 ≤ D) (x : Fin D → Fin k) : pebbleΔ (pebbleTree x) = k + 1 := by
  refine pebbleΔ_eq x (mDeg_le x) ⟨⟨mSpine x 1, tfSpine_lt x (by omega)⟩, ?_⟩
  have h := lvl_of (l := 0) (xAt_lt x (show 0 < D by omega))
  have hs : mSpine x 1 = 0 * k + 1 + xAt x 0 := spine_succ x 0
  have hi : mInternal x (mSpine x 1) = true := by
    rw [internal_iff, hs, h.1, h.2]
    exact ⟨by omega, rfl, by omega⟩
  show mDeg x (mSpine x 1) = k + 1
  rw [deg_ne x (by omega), ite_eq_left hi]

/-! ### Two trees that agree above the agent's node -/

/-- `x` and `y` agree at the levels above the node `v`. -/
def AgreeAbove (x y : Fin D → Fin k) (v : ℕ) : Prop :=
  ∀ i < mLvl k v, xAt x i = xAt y i

/-- If two trees agree above `v` and `v` is internal in both or in none, its degree and its
neighbours are the same, and the trees agree above each neighbour. -/
theorem nbr_same {x y : Fin D → Fin k} {v : ℕ} (hv : v < D * k + 1) (hA : AgreeAbove x y v)
    (hI : mInternal x v = mInternal y v) :
    mDeg x v = mDeg y v ∧ ∀ p < mDeg x v,
      mNbrN x v p = mNbrN y v p ∧ AgreeAbove x y (mNbrN x v p) := by
  by_cases hv0 : v = 0
  · subst hv0
    refine ⟨by simp [mDeg], fun p hp => ?_⟩
    have hD : 0 < D := by
      by_contra hD; simp [mDeg, hD] at hp
    have hpk : p < k := by simpa [mDeg, hD] using hp
    have hn : ∀ z : Fin D → Fin k, mNbrN z 0 p = 1 + p := fun z => by
      simp [mNbrN, mDeg, hD, hpk]
    refine ⟨by rw [hn, hn], ?_⟩
    intro i hi
    have hl := (lvl_of (l := 0) hpk).1
    simp only [zero_mul, zero_add] at hl
    rw [hn, hl] at hi
    omega
  · have hd : mDeg x v = mDeg y v := by rw [deg_ne x hv0, deg_ne y hv0, hI]
    refine ⟨hd, fun p hp => ?_⟩
    obtain ⟨hlD, -, -⟩ := decomp_node hv0 hv
    rcases nbrN_cases x hv0 hp with ⟨hp0, hn⟩ | ⟨hp0, hpk, hi, hn⟩
    · subst hp0
      have hny : mNbrN y v 0 = mSpine y (mLvl k v) := by simp [mNbrN, hv0]
      rw [hn, hny]
      rcases hl : mLvl k v with _ | m
      · refine ⟨by simp [mSpine], ?_⟩
        intro i hi
        simp [mSpine, mLvl] at hi
      · have hm : xAt x m = xAt y m := hA m (by omega)
        refine ⟨by rw [spine_succ, spine_succ, hm], ?_⟩
        intro i hi
        rw [spine_succ, (lvl_of (xAt_lt x (show m < D by omega))).1] at hi
        exact hA i (by omega)
    · have hiy := hI ▸ hi
      have hny : mNbrN y v p = (mLvl k v + 1) * k + p := by
        simp [mNbrN, hv0, hp0, hiy, hpk]
      refine ⟨by rw [hn, hny], ?_⟩
      intro i hi'
      have e : (mLvl k v + 1) * k + p = (mLvl k v + 1) * k + 1 + (p - 1) := by omega
      rw [hn, e, (lvl_of (show p - 1 < k by omega)).1] at hi'
      rw [internal_iff] at hi hiy
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi' with h | h
      · exact hA i h
      · rw [h, ← hi.2.1, ← hiy.2.1]

/-- Two trees that agree above `v` and both have the treasure at `v` are the same. -/
theorem eq_of_treasure (hD : 1 ≤ D) {x y : Fin D → Fin k} {v : ℕ} (hA : AgreeAbove x y v)
    (hx : v = mSpine x D) (hy : v = mSpine y D) : x = y := by
  obtain ⟨m, rfl⟩ : ∃ m, D = m + 1 := ⟨D - 1, by omega⟩
  rw [spine_succ] at hx hy
  have hl : mLvl k v = m := by rw [hx]; exact (lvl_of (xAt_lt x (Nat.lt_succ_self m))).1
  funext i
  have hi : xAt x i.val = xAt y i.val := by
    rcases Nat.lt_succ_iff_lt_or_eq.1 i.isLt with h | h
    · exact hA i.val (by omega)
    · rw [h]; omega
  unfold xAt at hi
  rw [dite_eq_left i.isLt, dite_eq_left i.isLt] at hi
  exact Fin.ext hi

/-! ### One step of the run -/

/-- One step of the run on `T x`: the next node, entry port and state. -/
noncomputable def pebbleNext (a : OraclePebbleAlgo) (x : Fin D → Fin k)
    (c : Fin (D * k + 1) × Option ℕ × ℕ) : Fin (D * k + 1) × Option ℕ × ℕ :=
  let r := a.step c.2.2 (pebbleView a (pebbleTree x) c.1 c.2.1)
  let m := pebbleMove (pebbleTree x) c.1 c.2.1 r.2
  (m.1, m.2, r.1)

/-- The three bits a node shows: internal or not, pebble or not, treasure or not. -/
noncomputable def pebbleLetter (a : OraclePebbleAlgo) (x : Fin D → Fin k)
    (v : Fin (D * k + 1)) : Bool × Bool × Bool :=
  (mInternal x v.val, a.oracle (pebbleTree x) v, decide (v.val = mSpine x D))

/-- A valid port leads to its neighbour. -/
theorem pebbleMove_valid (w : GraphAgentInstance) (v : Fin w.n) (e : Option ℕ) {p : ℕ}
    (h : p < w.G.degree v) :
    pebbleMove w v e (some p) = (w.G.nbr v ⟨p, lt_of_lt_of_le h (w.G.degree_le v)⟩,
      some (w.G.rev v ⟨p, lt_of_lt_of_le h (w.G.degree_le v)⟩).val) :=
  dite_eq_left h

/-- An invalid port is a stay. -/
theorem pebbleMove_invalid (w : GraphAgentInstance) (v : Fin w.n) (e : Option ℕ) {p : ℕ}
    (h : ¬ p < w.G.degree v) : pebbleMove w v e (some p) = (v, e) :=
  dite_eq_right h

/-- A move stays, or goes through a valid port. -/
theorem pebbleMove_cases (x : Fin D → Fin k) (v : Fin (D * k + 1)) (e : Option ℕ)
    (o : Option ℕ) :
    (pebbleMove (pebbleTree x) v e o).1 = v ∨
      ∃ p : Fin (k + 1), p.val < mDeg x v.val ∧
        (pebbleMove (pebbleTree x) v e o).1 = mNbr x v p := by
  cases o with
  | none => exact Or.inl rfl
  | some p =>
    by_cases h : p < mDeg x v.val
    · refine Or.inr ⟨⟨p, h.trans_le (mDeg_le x v)⟩, h, ?_⟩
      exact congrArg Prod.fst (pebbleMove_valid (pebbleTree x) v e h)
    · exact Or.inl (congrArg Prod.fst (pebbleMove_invalid (pebbleTree x) v e h))

/-- Two trees that agree above `v`, with `v` internal in both or in none: the same port leads to
the same node, with the same entry port. -/
theorem pebbleMove_same {x y : Fin D → Fin k} {v : Fin (D * k + 1)}
    (hA : AgreeAbove x y v.val) (hI : mInternal x v.val = mInternal y v.val)
    (e o : Option ℕ) :
    (pebbleMove (pebbleTree x) v e o : Fin (D * k + 1) × Option ℕ) =
      pebbleMove (pebbleTree y) v e o := by
  obtain ⟨hd, hn⟩ := nbr_same v.isLt hA hI
  cases o with
  | none => rfl
  | some p =>
    by_cases h : p < mDeg x v.val
    · have hy : p < mDeg y v.val := hd ▸ h
      refine (pebbleMove_valid (pebbleTree x) v e h).trans
        (Eq.trans ?_ (pebbleMove_valid (pebbleTree y) v e hy).symm)
      refine Prod.ext (Fin.ext ?_) rfl
      show (mNbr x v ⟨p, _⟩).val = (mNbr y v ⟨p, _⟩).val
      rw [mNbr_val x v _ h, mNbr_val y v _ hy]
      exact (hn p h).1
    · have hy : ¬ p < mDeg y v.val := hd ▸ h
      exact (pebbleMove_invalid (pebbleTree x) v e h).trans
        (pebbleMove_invalid (pebbleTree y) v e hy).symm

/-- **The same three bits give the same step**, and the trees agree above the next node. -/
theorem pebbleNext_same (a : OraclePebbleAlgo) {x y : Fin D → Fin k}
    (c : Fin (D * k + 1) × Option ℕ × ℕ) (hA : AgreeAbove x y c.1.val)
    (hL : pebbleLetter a x c.1 = pebbleLetter a y c.1) :
    pebbleNext a x c = pebbleNext a y c ∧ AgreeAbove x y (pebbleNext a x c).1.val := by
  have hI : mInternal x c.1.val = mInternal y c.1.val := congrArg Prod.fst hL
  have hP : a.oracle (pebbleTree x) c.1 = a.oracle (pebbleTree y) c.1 :=
    congrArg (fun b => b.2.1) hL
  obtain ⟨hd, hn⟩ := nbr_same c.1.isLt hA hI
  have hview : pebbleView a (pebbleTree x) c.1 c.2.1 = pebbleView a (pebbleTree y) c.1 c.2.1 := by
    show OracleView.mk (mDeg x c.1.val) c.2.1 (a.oracle (pebbleTree x) c.1) =
      OracleView.mk (mDeg y c.1.val) c.2.1 (a.oracle (pebbleTree y) c.1)
    rw [hd, hP]
  constructor
  · unfold pebbleNext
    rw [hview]
    have h := pebbleMove_same hA hI c.2.1
      (a.step c.2.2 (pebbleView a (pebbleTree y) c.1 c.2.1)).2
    exact congrArg (fun m : Fin (D * k + 1) × Option ℕ => (m.1, m.2,
      (a.step c.2.2 (pebbleView a (pebbleTree y) c.1 c.2.1)).1)) h
  · rcases pebbleMove_cases x c.1 c.2.1
      (a.step c.2.2 (pebbleView a (pebbleTree x) c.1 c.2.1)).2 with h | ⟨p, hp, h⟩
    · have h' : (pebbleNext a x c).1 = c.1 := h
      rw [h']; exact hA
    · have h' : (pebbleNext a x c).1 = mNbr x c.1 p := h
      rw [h', mNbr_val x c.1 p hp]
      exact (hn p.val hp).2

/-! ### Reaching the treasure with a budget of traversals -/

/-- From the configuration `c`, the run on `T x` is at the treasure within `T` steps, of which at
most `m` are edge traversals. -/
def Hits (a : OraclePebbleAlgo) (x : Fin D → Fin k) :
    ℕ → ℕ → Fin (D * k + 1) × Option ℕ × ℕ → Prop
  | 0, _, c => c.1.val = mSpine x D
  | T + 1, m, c => c.1.val = mSpine x D ∨
      ((pebbleNext a x c).1 = c.1 ∧ Hits a x T m (pebbleNext a x c)) ∨
      ((pebbleNext a x c).1 ≠ c.1 ∧ ∃ m', m = m' + 1 ∧ Hits a x T m' (pebbleNext a x c))

/-- More steps and more traversals only help. -/
theorem Hits.mono {a : OraclePebbleAlgo} {x : Fin D → Fin k} :
    ∀ {T T' m m' : ℕ} {c : Fin (D * k + 1) × Option ℕ × ℕ}, T ≤ T' → m ≤ m' →
      Hits a x T m c → Hits a x T' m' c := by
  intro T
  induction T with
  | zero =>
    intro T' m m' c _ _ h
    cases T' with
    | zero => exact h
    | succ T' => exact Or.inl h
  | succ T ih =>
    intro T' m m' c hT hm h
    obtain ⟨S, rfl⟩ : ∃ S, T' = S + 1 := ⟨T' - 1, by omega⟩
    rcases h with h | ⟨h1, h2⟩ | ⟨h1, n, rfl, h2⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨h1, ih (by omega) hm h2⟩)
    · exact Or.inr (Or.inr ⟨h1, m' - 1, by omega, ih (by omega) (by omega) h2⟩)

/-- The treasure at depth `D` needs at least `D` minus the depth of the agent traversals. -/
theorem depth_le_of_hits {a : OraclePebbleAlgo} {x : Fin D → Fin k} :
    ∀ {T m : ℕ} {c : Fin (D * k + 1) × Option ℕ × ℕ}, Hits a x T m c →
      D ≤ tfDep k c.1.val + m := by
  have h0 : ∀ v : ℕ, v = mSpine x D → tfDep k v = D := by
    rintro _ rfl; exact tfDep_spine x le_rfl
  intro T
  induction T with
  | zero => intro m c h; have := h0 _ h; omega
  | succ T ih =>
    intro m c h
    rcases h with h | ⟨h1, h2⟩ | ⟨h1, n, rfl, h2⟩
    · have := h0 _ h; omega
    · have := ih h2; rwa [h1] at this
    · have h3 := ih h2
      rcases pebbleMove_cases x c.1 c.2.1
        (a.step c.2.2 (pebbleView a (pebbleTree x) c.1 c.2.1)).2 with h | ⟨p, hp, h⟩
      · exact absurd h h1
      · have hadj : (millerH x).Adj c.1 (pebbleNext a x c).1 :=
          (millerH_adj x _ _).2 ⟨p, hp, h.symm⟩
        have h4 := tf_walk_dep x hadj.toWalk
        simp only [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil] at h4
        omega

/-- The actual run: if it is at the treasure at step `s + T`, then from its configuration at step
`s` it reaches the treasure with the traversals it makes in between. -/
theorem hits_of_run (a : OraclePebbleAlgo) (x : Fin D → Fin k) :
    ∀ T s : ℕ, (pebbleWalk a (pebbleTree x) (s + T)).val = mSpine x D →
      Hits a x T (MoveCost (fun t => pebbleWalk a (pebbleTree x) (s + t)) T)
        (pebbleConf a (pebbleTree x) s) := by
  intro T
  induction T with
  | zero => intro s h; exact h
  | succ T ih =>
    intro s h
    have h1 := ih (s + 1) (by rw [show s + 1 + T = s + (T + 1) by omega]; exact h)
    have hc : MoveCost (fun t => pebbleWalk a (pebbleTree x) (s + t)) (T + 1) =
        MoveCost (fun t => pebbleWalk a (pebbleTree x) (s + 1 + t)) T +
          (if pebbleWalk a (pebbleTree x) (s + 1) = pebbleWalk a (pebbleTree x) s
            then 0 else 1) := by
      unfold MoveCost
      rw [Finset.sum_range_succ']
      refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun t _ => ?_) (by congr)
      simp only [show s + (t + 1 + 1) = s + 1 + (t + 1) by omega,
        show s + (t + 1) = s + 1 + t by omega]
      congr
    rw [hc]
    by_cases hs : pebbleWalk a (pebbleTree x) (s + 1) = pebbleWalk a (pebbleTree x) s
    · rw [ite_eq_left hs, Nat.add_zero]
      exact Or.inr (Or.inl ⟨hs, h1⟩)
    · rw [ite_eq_right hs]
      exact Or.inr (Or.inr ⟨hs, _, rfl, h1⟩)

/-! ### Counting the trees solved within `m` traversals -/

/-- Splitting a set of trees by the three bits shown at the agent's node. -/
theorem card_le_of_letters (a : OraclePebbleAlgo) {T m : ℕ}
    (hQ : ∀ (c : Fin (D * k + 1) × Option ℕ × ℕ) (S : Finset (Fin D → Fin k))
      (b : Bool × Bool × Bool),
      (∀ x ∈ S, ∀ y ∈ S, AgreeAbove x y c.1.val) → (∀ x ∈ S, pebbleLetter a x c.1 = b) →
      (∀ x ∈ S, Hits a x T m c) → S.card ≤ 8 ^ m)
    (c : Fin (D * k + 1) × Option ℕ × ℕ) (S : Finset (Fin D → Fin k))
    (hA : ∀ x ∈ S, ∀ y ∈ S, AgreeAbove x y c.1.val) (hH : ∀ x ∈ S, Hits a x T m c) :
    S.card ≤ 8 ^ (m + 1) := by
  classical
  rw [Finset.card_eq_sum_card_fiberwise (f := fun x => pebbleLetter a x c.1)
    (t := Finset.univ) (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _))]
  refine (Finset.sum_le_card_nsmul _ _ (8 ^ m) fun b _ => ?_).trans ?_
  · refine hQ c _ b (fun x hx y hy => hA x (Finset.mem_filter.1 hx).1 y (Finset.mem_filter.1 hy).1)
      (fun x hx => (Finset.mem_filter.1 hx).2) (fun x hx => hH x (Finset.mem_filter.1 hx).1)
  · have h8 : (Finset.univ : Finset (Bool × Bool × Bool)).card = 8 := by decide
    rw [h8, smul_eq_mul, pow_succ, Nat.mul_comm]

/-- Trees that agree above the agent's node and show the same three bits there: at most `8 ^ m` of
them are solved within `m` further traversals. -/
theorem card_le_of_letter (a : OraclePebbleAlgo) (hD : 1 ≤ D) :
    ∀ (T m : ℕ) (c : Fin (D * k + 1) × Option ℕ × ℕ) (S : Finset (Fin D → Fin k))
      (b : Bool × Bool × Bool),
      (∀ x ∈ S, ∀ y ∈ S, AgreeAbove x y c.1.val) → (∀ x ∈ S, pebbleLetter a x c.1 = b) →
      (∀ x ∈ S, Hits a x T m c) → S.card ≤ 8 ^ m := by
  have hone : ∀ (m : ℕ) (v : ℕ) (S : Finset (Fin D → Fin k)),
      (∀ x ∈ S, ∀ y ∈ S, AgreeAbove x y v) → (∀ x ∈ S, v = mSpine x D) → S.card ≤ 8 ^ m := by
    intro m v S hA hS
    exact (Finset.card_le_one.2 fun x hx y hy =>
      eq_of_treasure hD (hA x hx y hy) (hS x hx) (hS y hy)).trans (Nat.one_le_pow _ _ (by omega))
  intro T
  induction T with
  | zero => intro m c S b hA _ hH; exact hone m _ S hA hH
  | succ T ih =>
    intro m c S b hA hL hH
    rcases S.eq_empty_or_nonempty with rfl | ⟨z, hz⟩
    · simp
    have hbit : ∀ x ∈ S, (decide (c.1.val = mSpine x D)) = b.2.2 := fun x hx =>
      congrArg (fun b => b.2.2) (hL x hx)
    by_cases ht : c.1.val = mSpine z D
    · refine hone m _ S hA fun x hx => ?_
      have h := (hbit x hx).trans (hbit z hz).symm
      rw [decide_eq_true ht] at h
      exact of_decide_eq_true h
    · have hne : ∀ x ∈ S, c.1.val ≠ mSpine x D := fun x hx => by
        have h := (hbit x hx).trans (hbit z hz).symm
        rw [decide_eq_false ht] at h
        exact of_decide_eq_false h
      have hs : ∀ x ∈ S, pebbleNext a x c = pebbleNext a z c := fun x hx =>
        (pebbleNext_same a c (hA x hx z hz) ((hL x hx).trans (hL z hz).symm)).1
      have hA' : ∀ x ∈ S, ∀ y ∈ S, AgreeAbove x y (pebbleNext a z c).1.val := by
        intro x hx y hy
        rw [← hs x hx]
        exact (pebbleNext_same a c (hA x hx y hy) ((hL x hx).trans (hL y hy).symm)).2
      by_cases hst : (pebbleNext a z c).1 = c.1
      · refine ih m (pebbleNext a z c) S b hA' (fun x hx => by rw [hst]; exact hL x hx)
          fun x hx => ?_
        rcases hH x hx with h | ⟨-, h2⟩ | ⟨h1, -⟩
        · exact absurd h (hne x hx)
        · rwa [hs x hx] at h2
        · rw [hs x hx] at h1; exact absurd hst h1
      · obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := by
          rcases hH z hz with h | ⟨h1, -⟩ | ⟨-, n, hn, -⟩
          · exact absurd h ht
          · exact absurd h1 hst
          · exact ⟨n, hn⟩
        refine card_le_of_letters a (ih n) (pebbleNext a z c) S hA' fun x hx => ?_
        rcases hH x hx with h | ⟨h1, -⟩ | ⟨-, n', hn, h2⟩
        · exact absurd h (hne x hx)
        · rw [hs x hx] at h1; exact absurd h1 hst
        · obtain rfl : n = n' := by omega
          rwa [hs x hx] at h2

/-- **Few trees are solved fast** (the counting of [Gorain2022Pebble] Lemma 3.1, p.23): at most
`8 ^ (m + 1)` trees that agree above the agent's node are solved within `m` traversals. -/
theorem card_le_of_hits (a : OraclePebbleAlgo) (hD : 1 ≤ D) (T m : ℕ)
    (c : Fin (D * k + 1) × Option ℕ × ℕ) (S : Finset (Fin D → Fin k))
    (hA : ∀ x ∈ S, ∀ y ∈ S, AgreeAbove x y c.1.val) (hH : ∀ x ∈ S, Hits a x T m c) :
    S.card ≤ 8 ^ (m + 1) :=
  card_le_of_letters a (card_le_of_letter a hD T m) c S hA hH

/-! ### The lower bound -/

/-- If the algorithm solves every tree `T x` within `M` traversals, then `D ≤ M` and
`k ^ D ≤ 8 ^ (M + 1)`. -/
theorem pow_le_of_solves (a : OraclePebbleAlgo) (hD : 1 ≤ D) (hk : 1 ≤ k) (M : ℕ)
    (h : ∀ x : Fin D → Fin k, ∃ hs : PebbleSolves a (pebbleTree x),
      HuntCost (pebbleWalk a (pebbleTree x)) (pebbleTree x).treasure hs ≤ M) :
    D ≤ M ∧ k ^ D ≤ 8 ^ (M + 1) := by
  choose hs hM using h
  let τ : (Fin D → Fin k) → ℕ := fun x =>
    TreasureTime (pebbleWalk a (pebbleTree x)) (pebbleTree x).treasure (hs x)
  let c₀ : Fin (D * k + 1) × Option ℕ × ℕ := (0, none, a.init)
  have hit : ∀ x, Hits a x (Finset.univ.sup τ) M c₀ := by
    intro x
    have h1 : (pebbleWalk a (pebbleTree x) (0 + τ x)).val = mSpine x D := by
      rw [Nat.zero_add]
      exact (congrArg Fin.val (treasureTime_spec (h := hs x))).trans
        (millerTree_treasure hD hk 1 le_rfl x)
    have h2 := hits_of_run a x (τ x) 0 h1
    simp only [Nat.zero_add] at h2
    exact Hits.mono (Finset.le_sup (Finset.mem_univ x)) (hM x) h2
  constructor
  · have h1 := depth_le_of_hits (hit fun _ => ⟨0, hk⟩)
    have h2 : tfDep k c₀.1.val = 0 := by simp [c₀, tfDep]
    omega
  · have h1 := card_le_of_hits a hD _ M c₀ Finset.univ
      (fun x _ y _ i hi => by simp [c₀, mLvl] at hi) (fun x _ => hit x)
    simpa using h1

/-- **[Gorain2022Pebble] Theorem 3.1** (p.23): for all `Δ ≥ 2`, `D ≥ 1` and every algorithm (agent
and oracle, any number of pebbles) some tree of maximum degree `Δ` with the treasure at distance
`D` is not solved in fewer than `D log₂ Δ / 7` edge traversals. -/
theorem gorainLower_proved : gorainLower := by
  refine ⟨7, by omega, fun Δ D hΔ hD a => ?_⟩
  have hL : 1 ≤ Nat.log2 Δ := (Nat.le_log2 (by omega)).2 (by omega)
  have hpow : 2 ^ Nat.log2 Δ ≤ Δ := Nat.log2_self_le (by omega)
  obtain ⟨L, hLe⟩ : ∃ L, Nat.log2 Δ = L + 1 := ⟨Nat.log2 Δ - 1, by omega⟩
  rw [hLe, pow_succ] at hpow
  have hLp : 1 ≤ 2 ^ L := Nat.one_le_two_pow
  obtain ⟨k, hk, hkL, hdeg⟩ : ∃ k, 1 ≤ k ∧ 2 ^ L ≤ k ∧
      ∀ x : Fin D → Fin k, pebbleΔ (pebbleTree x) = Δ := by
    rcases Nat.lt_or_ge D 2 with h | h
    · obtain rfl : D = 1 := by omega
      exact ⟨Δ, by omega, by omega, fun x => pebbleΔ_one (by omega) x⟩
    · refine ⟨Δ - 1, by omega, by omega, fun x => ?_⟩
      rw [pebbleΔ_two h x]; omega
  by_contra hcon
  have hall : ∀ x : Fin D → Fin k, model_pebbles_hunt.Solves a (pebbleTree x) ∧
      7 * model_pebbles_hunt.time a (pebbleTree x) < D * Nat.log2 Δ := by
    intro x
    by_contra hx
    exact hcon ⟨pebbleTree x, ⟨tf_connected x, rfl⟩, millerTree_isTree hD hk 1 le_rfl x,
      millerTree_dist hD hk 1 le_rfl x, hdeg x, hx⟩
  rw [hLe, Nat.mul_succ] at hall
  obtain ⟨h1, h2⟩ := pow_le_of_solves a hD hk ((D * L + D - 1) / 7) fun x => by
    obtain ⟨hs, ht⟩ := hall x
    refine ⟨hs, ?_⟩
    rw [model_pebbles_hunt_time a _ hs] at ht
    omega
  have h3 : 2 ^ (L * D) ≤ 2 ^ (3 * ((D * L + D - 1) / 7 + 1)) := by
    rw [pow_mul, pow_mul]
    exact (Nat.pow_le_pow_left hkL D).trans h2
  have h4 := (Nat.pow_le_pow_iff_right (by omega)).1 h3
  rw [Nat.mul_comm L D] at h4
  omega

end MobilityMatters.Survey.TreasureHunt.PebblesLower

module

public import MobilityMatters.Survey.TreasureHunt.Labelled.Hunt.GETwo.Program

@[expose] public section

/-!
# Treasure hunt with labelled nodes: `GlobalExpansion(l, m)` for `l ≥ 2`: cost definitions and the model-free CDFS cost

Piece of hub task 2411 (`geTwo_cost`, [Bouchard2023Almost] Lemma 5.3 for `l ≥ 2`, `m ≠ ⊥`,
Claims 5.3, 5.5-5.7, PDF p.13-16 and p.19-24), about the program `geTwoProg` of `GETwo/Program.lean`.

| source | Lean | status |
|---|---|---|
| cost definitions and the model-free CDFS cost | `geTwo_cdfs_cost` (helper `cdfsLoop_costOK`) | PROVED |
| cost definitions and the model-free CDFS cost | `trGood_card_le` | PROVED |
-/

namespace MobilityMatters.Survey.TreasureHunt.LabelledHunt.Algo

open MobilityMatters.Assemble.GraphAgents

/-- The number of darts of a tree of the tree set. -/
def trSize (T : Tr) : ℕ := T.2.length

/-- The number of darts of a tree set. -/
def tsSize (Ts : List Tr) : ℕ := (Ts.map trSize).sum

/-- A good tree: its darts join labels of the tree, and they span a tree on its labels. -/
def TrGood (T : Tr) : Prop :=
  (∀ e ∈ T.2, e.1 ∈ T.1 ∧ e.2.2.1 ∈ T.1) ∧ (exploreDartGraph T.1.toFinset T.2).IsTree

/-- A tree with at least `⌊l/8⌋ + 1` distinct labels (so at least `⌊l/8⌋` edges). -/
def TrBig (l : ℕ) (T : Tr) : Prop := l / 8 + 1 ≤ T.1.toFinset.card

/-- The potential of the amortised cost of `GlobalExpansion(l, m)`: `40` per unit of bound, `20` per
dart of the tree set, and a reserve `100 (m + 1)` for the iteration that exhausts the bound; zero once
the bound is negative. -/
def geTwoPot (m0 : ℕ) (s : LEState) : ℤ :=
  if s.1 < 0 then 0 else 40 * s.1 + 20 * (tsSize s.2.2 : ℤ) + 100 * ((m0 : ℤ) + 1)

/-- The cost property of a CDFS-shaped run from the bound `b` at the node `u`. -/
def CdfsCostOK (w : GraphAgentInstance) (P : Prog w.D (ℤ × Map × Tr)) (b : ℤ) (u : Fin w.n) :
    Prop :=
  -1 ≤ (P.run w u).1.1 ∧ (P.run w u).1.1 ≤ b ∧
    ((P.run w u).2.length : ℤ) ≤ 2 * (b - (P.run w u).1.1)

theorem cdfsLoop_costOK (w : GraphAgentInstance)
    (child : Obs → List ℕ → Map → ℤ → Prog w.D (ℤ × Map × Tr))
    (hchild : ∀ o mk M b u, -1 ≤ b → CdfsCostOK w (child o mk M b) b u)
    (marked : List ℕ) (o : Obs) :
    ∀ (k : ℕ) (M : Map) (b : ℤ) (T : Tr) (u : Fin w.n), -1 ≤ b →
      CdfsCostOK w (cdfsLoop child marked o k M b T) b u := by
  intro k
  induction k with
  | zero =>
      intro M b T u hb
      simp only [CdfsCostOK, cdfsLoop, Prog.run, List.length_nil]
      omega
  | succ k ih =>
      intro M b T u hb
      by_cases hneg : b < 0
      · simp only [CdfsCostOK, cdfsLoop, hneg, ↓reduceIte, Prog.run, List.length_nil]
        omega
      · simp only [cdfsLoop, hneg, ↓reduceIte]
        cases hfp : M.freePort o.1 o.2.1 with
        | none =>
            simp only [CdfsCostOK, Prog.run, List.length_nil]
            omega
        | some p =>
            simp only []
            by_cases hp : p < w.D
            · simp only [hp, ↓reduceDIte]
              simp only [CdfsCostOK, Prog.run, List.length_cons]
              generalize w.G.nbr u ⟨p, hp⟩ = v
              by_cases hq : o.2.2.getD p 0 < w.D
              · simp only [hq, ↓reduceDIte]
                split
                · simp only [Prog.run, List.length_cons]
                  obtain ⟨h1, h2, h3⟩ := ih _ (b - 1) T (w.G.nbr v ⟨_, hq⟩) (by omega)
                  push_cast at h3 ⊢
                  refine ⟨h1, by omega, by omega⟩
                · rw [Prog.run_bind]
                  simp only [Prog.run, List.length_append, List.length_cons]
                  obtain ⟨c1, c2, c3⟩ := hchild (obsAt w v) marked (M.addEdge o p (obsAt w v))
                    (b - 1) v (by omega)
                  generalize hR : (child (obsAt w v) marked (M.addEdge o p (obsAt w v)) (b - 1)).run
                    w v = R at c1 c2 c3
                  obtain ⟨h1, h2, h3⟩ := ih R.1.2.1 R.1.1 (T.1 ++ R.1.2.2.1 ++ _, T.2 ++ R.1.2.2.2 ++ _)
                    (w.G.nbr ((child (obsAt w v) marked (M.addEdge o p (obsAt w v)) (b - 1)).endAt w v) ⟨_, hq⟩) c1
                  push_cast at h3 c3 ⊢
                  refine ⟨h1, by omega, by omega⟩
              · simp only [hq, ↓reduceDIte]
                simp only [Prog.run, List.length_nil]
                push_cast
                omega
            · simp only [hp, ↓reduceDIte]
              simp only [CdfsCostOK, Prog.run, List.length_nil]
              omega

/-- **CDFS cost** (model-free): from a bound `b ≥ -1`, a run of `CDFS` keeps the bound `≥ -1`,
never raises it, and makes at most two moves per unit of bound it spends. Holds on any observation
and from any node. -/
theorem geTwo_cdfs_cost (w : GraphAgentInstance) :
    ∀ (depth : ℕ) (marked : List ℕ) (o : Obs) (M : Map) (b : ℤ) (u : Fin w.n), -1 ≤ b →
      -1 ≤ ((cdfs (D := w.D) depth marked o M b).run w u).1.1 ∧
      ((cdfs (D := w.D) depth marked o M b).run w u).1.1 ≤ b ∧
      (((cdfs (D := w.D) depth marked o M b).run w u).2.length : ℤ) ≤
        2 * (b - ((cdfs (D := w.D) depth marked o M b).run w u).1.1) := by
  intro depth
  induction depth with
  | zero =>
      intro marked o M b u hb
      simp only [cdfs, Prog.run, List.length_nil]
      omega
  | succ l ih =>
      intro marked o M b u hb
      exact cdfsLoop_costOK w _ (fun o' mk M' b' u' hb' => by
        simpa [CdfsCostOK] using ih mk o' M' b' u' hb') _ o _ M b _ u hb

/-- A good tree has at most one more distinct label than darts. -/
theorem trGood_card_le (T : Tr) (hT : TrGood T) : T.1.toFinset.card ≤ trSize T + 1 := by
  classical
  have hcard := (SimpleGraph.isTree_iff_connected_and_card.mp hT.2).2
  let S : Finset (Sym2 ℕ) := (T.2.map fun e => s(e.1, e.2.2.1)).toFinset
  have hf : ∀ x : (exploreDartGraph T.1.toFinset T.2).edgeSet,
      Sym2.map Subtype.val x.1 ∈ S := by
    rintro ⟨x, hx⟩
    induction x using Sym2.ind with
    | h a b =>
      rw [SimpleGraph.mem_edgeSet] at hx
      obtain ⟨_, e, he, h⟩ := hx
      simp only [S, List.mem_toFinset, List.mem_map]
      refine ⟨e, he, ?_⟩
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]; rfl
      · rw [h1, h2, Sym2.eq_swap]; rfl
  have hinj : Function.Injective
      (fun x : (exploreDartGraph T.1.toFinset T.2).edgeSet => (⟨_, hf x⟩ : S)) := by
    intro x y hxy
    apply Subtype.ext
    exact Sym2.map.injective Subtype.val_injective (congrArg Subtype.val hxy)
  have hle : Nat.card (exploreDartGraph T.1.toFinset T.2).edgeSet ≤ trSize T :=
    calc Nat.card (exploreDartGraph T.1.toFinset T.2).edgeSet ≤ Nat.card S :=
          Nat.card_le_card_of_injective _ hinj
      _ = S.card := Nat.card_eq_finsetCard S
      _ ≤ (T.2.map fun e => s(e.1, e.2.2.1)).length := List.toFinset_card_le _
      _ = trSize T := by simp [trSize]
  have hV : Nat.card T.1.toFinset = T.1.toFinset.card := Nat.card_eq_finsetCard _
  omega

end MobilityMatters.Survey.TreasureHunt.LabelledHunt.Algo

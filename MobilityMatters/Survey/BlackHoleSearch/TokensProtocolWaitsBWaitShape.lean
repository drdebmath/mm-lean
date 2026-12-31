module

public import MobilityMatters.Survey.BlackHoleSearch.TokensProtocolImplementation

@[expose] public section

/-!
# Dobrev token protocol: the known part of β is a walk along the safe tree (hub #3286 split)

Source: Dobrev, Flocchini, Královič, Santoro, *Exploring an unknown dangerous graph using tokens*,
TCS 472 (2013), β_w (p. 33), Alg. 3 l. 3 and 6–8 (p. 34), Lemma 10 (p. 41).
`mkBeta mp prim e u l1 l2 x` is β: Sr → H (`(e, prim)`), the tree path of `u`, the new link
`(l1, l2)`, the reversed tree path of the candidate `x`, H → Sr (`(prim, e)`); `mkNodes` lists the
map node (plus one) expected at each position. From position `k = 2 + |path u|` on, β follows
the safe tree from `x` up to H, then the storeroom link.

`TreeOK w b mp φ`: `φ` places map node `0` at H, every map node off the black hole, and every
non-root node's `par = (parent, port at parent, port here)` is a real link from an earlier node
with the right reverse port.

Pure list lemma, no protocol semantics. Proof: `tree_path_rev` (induction on the fuel; the fuel
`|mp|` suffices since `par.1 < x`) gives the node list `x :: t = (0 :: pathNodes x).reverse`
ending at `0`, inside the map, with each reversed step `(s.2, s.1)` a real link (reverse port by
`PortGraph.rev_valid`, `rev_spec`); the rest is `getD` index arithmetic into the appends.

| source | Lean name | status |
|---|---|---|
| port and reverse port as numbers | `nbN`, `rvN` | DEFINED |
| safe tree of the local map placed in the graph (Lemma 10, p. 41) | `TreeOK` | DEFINED |
| `|pathSteps| = |pathNodes|` | `pathSteps_length_eq` | PROVED |
| `getD` index arithmetic into the appends of `mkBeta`/`mkNodes` (list lemmas, no source) | `getD_append_skip`, `getD_map_succ_append`, `getD_swap_append`, `getD_swap_last` | PROVED |
| reversed safe-tree path of `x` is a walk to H inside the map | `tree_path_rev` | PROVED |
| β_w (p. 33): a position `j ≥ k` of β is a tree link from the expected node to the next one, or the last step H → Sr | `bwait_beta_suffix_step` | PROVED |
-/

namespace MobilityMatters.Survey.BlackHoleSearch.TokensProtocolWaitsBWaitShape
open MobilityMatters.Assemble.BlackHole
open TokensProtocolImplementation

/-- The node reached from `z` through port number `p` (`z` itself if `p ≥ D`). -/
def nbN (w : GraphInst) (z : Fin w.n) (p : ℕ) : Fin w.n :=
  if h : p < w.D then w.G.nbr z ⟨p, h⟩ else z

/-- The reverse port of port number `p` of `z` (`0` if `p ≥ D`). -/
def rvN (w : GraphInst) (z : Fin w.n) (p : ℕ) : ℕ :=
  if h : p < w.D then (w.G.rev z ⟨p, h⟩).val else 0

/-- The safe tree of the local map `mp` is placed in the graph by `φ`, off the black hole `b`. -/
def TreeOK (w : GraphInst) (b : Fin w.n) (mp : List NodeRec) (φ : ℕ → Fin w.n) : Prop :=
  φ 0 = w.h ∧
  (∀ x, x < mp.length → φ x ≠ b) ∧
  (∀ x, 0 < x → x < mp.length →
    (nodeAt mp x).par.1 < x ∧
    (nodeAt mp x).par.2.1 < w.G.degree (φ (nodeAt mp x).par.1) ∧
    nbN w (φ (nodeAt mp x).par.1) (nodeAt mp x).par.2.1 = φ x ∧
    (nodeAt mp x).par.2.2 = rvN w (φ (nodeAt mp x).par.1) (nodeAt mp x).par.2.1)

/-- Steps and nodes of the safe-tree path have the same length. -/
theorem pathSteps_length_eq (mp : List NodeRec) (f x : ℕ) :
    (pathSteps mp f x).length = (pathNodes mp f x).length := by
  induction f generalizing x with
  | zero => simp [pathSteps, pathNodes]
  | succ f ih => by_cases hx : x = 0 <;> simp [pathSteps, pathNodes, hx, ih]

/-- `getD` past a prefix of known length. -/
theorem getD_append_skip {α : Type*} (l l' : List α) (d : α) (n i : ℕ) (h : n = l.length) :
    (l ++ l').getD (n + i) d = l'.getD i d := by
  subst h
  induction l with
  | nil => simp
  | cons a l ih => simpa [Nat.add_right_comm] using ih

/-- Reading `l.map (· + 1) ++ [0]` (default `0`) at an index `i < |l|` gives `l[i] + 1`: the
trailing `0` is never reached. In `bwait_beta_suffix_step` this reads the suffix of `mkNodes`,
`(x :: t).map (· + 1) ++ [0]`, where each map node is stored shifted by one (`0` = not in the
map, here the storeroom at the last position); so the expected node at a position `j ≥ k` with
`j - k ≤ |pathSteps x|` is the map node `(x :: t)[j - k]`. -/
theorem getD_map_succ_append (l : List ℕ) (i : ℕ) (h : i < l.length) :
    (l.map (· + 1) ++ [0]).getD i 0 = l.getD i 0 + 1 := by
  induction l generalizing i with
  | nil => simp at h
  | cons a l ih =>
    cases i with
    | zero => simp
    | succ i => simpa using ih i (by simpa using h)

/-- Reading `l.map (fun s => (s.2, s.1)) ++ [c]` (default `(0, 0)`) at an index `i < |l|` gives
the pair `l[i]` with its components swapped; the appended `c` is never reached. In
`bwait_beta_suffix_step`, with `l` the reversed safe-tree path of `x` (`(pathSteps x).reverse`,
pairs (port at the parent, port at the child)) and `c = (prim, e)`, this reads the part of β
after the new link: step `i` leaves the child through the port `l[i].2` (the `.1` of the swapped
pair), which `tree_path_rev` shows is a real link to the parent. -/
theorem getD_swap_append (l : List (ℕ × ℕ)) (c : ℕ × ℕ) (i : ℕ) (h : i < l.length) :
    (l.map (fun s => (s.2, s.1)) ++ [c]).getD i (0, 0) =
      ((l.getD i (0, 0)).2, (l.getD i (0, 0)).1) := by
  induction l generalizing i with
  | nil => simp at h
  | cons a l ih =>
    cases i with
    | zero => simp
    | succ i => simpa using ih i (by simpa using h)

/-- The entry at index `|l|` of `l.map (fun s => (s.2, s.1)) ++ [c]` is the appended pair `c`.
In `bwait_beta_suffix_step` this is the last position of β, `c = (prim, e)`: the step from H
into the storeroom through port `prim` (the right disjunct of the conclusion). -/
theorem getD_swap_last (l : List (ℕ × ℕ)) (c : ℕ × ℕ) :
    (l.map (fun s => (s.2, s.1)) ++ [c]).getD l.length (0, 0) = c := by
  induction l with
  | nil => simp
  | cons a l ih => simp

/-- The reversed safe-tree path of `x`: its node list starts at `x`, ends at H (`0`), stays in
the map, and each reversed step is a real link (TreeOK, Lemma 10 p. 41). -/
theorem tree_path_rev (w : GraphInst) (b : Fin w.n) (mp : List NodeRec) (φ : ℕ → Fin w.n)
    (hT : TreeOK w b mp φ) (f : ℕ) : ∀ x, x < f → x < mp.length →
    ∃ t, (0 :: pathNodes mp f x).reverse = x :: t ∧ t.length = (pathSteps mp f x).length ∧
      (x :: t).getD (pathSteps mp f x).length 0 = 0 ∧
      (∀ i, i < (pathSteps mp f x).length + 1 → (x :: t).getD i 0 < mp.length) ∧
      ∀ i, i < (pathSteps mp f x).length →
        ((pathSteps mp f x).reverse.getD i (0, 0)).2 < w.G.degree (φ ((x :: t).getD i 0)) ∧
        nbN w (φ ((x :: t).getD i 0)) ((pathSteps mp f x).reverse.getD i (0, 0)).2 =
          φ ((x :: t).getD (i + 1) 0) := by
  induction f with
  | zero => intro x hx; omega
  | succ f ih =>
    intro x hxf hxL
    by_cases x0 : x = 0
    · subst x0
      refine ⟨[], by simp [pathNodes], by simp [pathSteps], by simp [pathSteps], ?_, ?_⟩
      · intro i hi
        simp [pathSteps] at hi
        subst hi; simpa using hxL
      · intro i hi; simp [pathSteps] at hi
    · obtain ⟨hp, hdeg, hnb, hrv⟩ := hT.2.2 x (Nat.pos_of_ne_zero x0) hxL
      obtain ⟨t, ht, htl, hlast, hlt, hst⟩ := ih (nodeAt mp x).par.1 (by omega) (by omega)
      have hS : pathSteps mp (f + 1) x =
          pathSteps mp f (nodeAt mp x).par.1 ++ [((nodeAt mp x).par.2.1, (nodeAt mp x).par.2.2)] := by
        simp [pathSteps, x0]
      have hN : pathNodes mp (f + 1) x = pathNodes mp f (nodeAt mp x).par.1 ++ [x] := by
        simp [pathNodes, x0]
      refine ⟨(nodeAt mp x).par.1 :: t, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hN, ← List.cons_append, List.reverse_append, ht]; rfl
      · rw [hS]; simp [htl]
      · rw [hS]; simpa using hlast
      · intro i hi
        rw [hS] at hi
        cases i with
        | zero => simpa using hxL
        | succ i => simpa using hlt i (by simpa using hi)
      · intro i hi
        rw [hS] at hi ⊢
        simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
          List.singleton_append] at ⊢
        cases i with
        | zero =>
          have hpD : (nodeAt mp x).par.2.1 < w.D := lt_of_lt_of_le hdeg (w.G.degree_le _)
          have hn : w.G.nbr (φ (nodeAt mp x).par.1) ⟨(nodeAt mp x).par.2.1, hpD⟩ = φ x := by
            simpa [nbN, hpD] using hnb
          have hr : (nodeAt mp x).par.2.2 =
              (w.G.rev (φ (nodeAt mp x).par.1) ⟨(nodeAt mp x).par.2.1, hpD⟩).val := by
            simpa [rvN, hpD] using hrv
          simp only [List.getD_cons_zero, List.getD_cons_succ]
          refine ⟨?_, ?_⟩
          · rw [hr, ← hn]; exact w.G.rev_valid _ _ hdeg
          · have hval := (w.G.rev (φ (nodeAt mp x).par.1) ⟨(nodeAt mp x).par.2.1, hpD⟩).isLt
            rw [hr]
            simp only [nbN, hval, ↓reduceDIte, Fin.eta]
            rw [← hn]
            exact w.G.rev_spec _ _ hdeg
        | succ i =>
          simp only [List.getD_cons_succ]
          exact hst i (by simpa using hi)

/-- **β_w (p. 33).** For a position `j` of β at or after `k = 2 + |path u|`, the expected node
`mkNodes[j] - 1` is a map node and either step `j` leaves it through a real port to the next
expected map node (the reversed tree path of `x`), or `j` is the last position, at H, and the
step is the storeroom port `prim`. -/
theorem bwait_beta_suffix_step (w : GraphInst) (b : Fin w.n) (mp : List NodeRec)
    (φ : ℕ → Fin w.n) (hT : TreeOK w b mp φ) (prim e u l1 l2 x j : ℕ) (hx : x < mp.length)
    (hk : 2 + (pathSteps mp mp.length u).length ≤ j)
    (hj : j < (mkBeta mp prim e u l1 l2 x).length) :
    1 ≤ (mkNodes mp u x).getD j 0 ∧ (mkNodes mp u x).getD j 0 - 1 < mp.length ∧
    ((j + 1 < (mkBeta mp prim e u l1 l2 x).length ∧ 1 ≤ (mkNodes mp u x).getD (j + 1) 0 ∧
        (mkNodes mp u x).getD (j + 1) 0 - 1 < mp.length ∧
        ((mkBeta mp prim e u l1 l2 x).getD j (0, 0)).1 <
          w.G.degree (φ ((mkNodes mp u x).getD j 0 - 1)) ∧
        nbN w (φ ((mkNodes mp u x).getD j 0 - 1)) ((mkBeta mp prim e u l1 l2 x).getD j (0, 0)).1 =
          φ ((mkNodes mp u x).getD (j + 1) 0 - 1)) ∨
     (j + 1 = (mkBeta mp prim e u l1 l2 x).length ∧ (mkNodes mp u x).getD j 0 = 1 ∧
        ((mkBeta mp prim e u l1 l2 x).getD j (0, 0)).1 = prim)) := by
  obtain ⟨t, ht, htl, hlast, hlt, hst⟩ := tree_path_rev w b mp φ hT mp.length x hx hx
  have hlu := pathSteps_length_eq mp mp.length u
  have hBeta : mkBeta mp prim e u l1 l2 x =
      ([(e, prim)] ++ pathSteps mp mp.length u ++ [(l1, l2)]) ++
        ((pathSteps mp mp.length x).reverse.map (fun s => (s.2, s.1)) ++ [(prim, e)]) := by
    unfold mkBeta; simp only [List.append_assoc]
  have hNodes : mkNodes mp u x =
      ([0, 1] ++ (pathNodes mp mp.length u).map (· + 1)) ++ ((x :: t).map (· + 1) ++ [0]) := by
    unfold mkNodes; rw [ht]; simp
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hk
  have hlen : (mkBeta mp prim e u l1 l2 x).length =
      2 + (pathSteps mp mp.length u).length + (pathSteps mp mp.length x).length + 1 := by
    rw [hBeta]; simp; omega
  have e1 : (mkBeta mp prim e u l1 l2 x).getD (2 + (pathSteps mp mp.length u).length + i) (0, 0) =
      ((pathSteps mp mp.length x).reverse.map (fun s => (s.2, s.1)) ++ [(prim, e)]).getD i (0, 0) := by
    rw [hBeta]; exact getD_append_skip _ _ _ _ _ (by simp; omega)
  have e2 : ∀ i', (mkNodes mp u x).getD (2 + (pathSteps mp mp.length u).length + i') 0 =
      ((x :: t).map (· + 1) ++ [0]).getD i' 0 := by
    intro i'
    rw [hNodes]; exact getD_append_skip _ _ _ _ _ (by simp; omega)
  have e3 : (mkNodes mp u x).getD (2 + (pathSteps mp mp.length u).length + i + 1) 0 =
      ((x :: t).map (· + 1) ++ [0]).getD (i + 1) 0 := by
    rw [Nat.add_assoc]; exact e2 (i + 1)
  rw [hlen] at hj ⊢
  rw [e1, e2, e3]
  rcases Nat.lt_or_ge i (pathSteps mp mp.length x).length with hi | hi
  · have hr : i < (pathSteps mp mp.length x).reverse.length := by simpa using hi
    rw [getD_swap_append _ _ _ hr, getD_map_succ_append _ _ (by simp; omega),
      getD_map_succ_append _ _ (by simp; omega)]
    simp only [Nat.add_sub_cancel]
    refine ⟨by omega, hlt i (by omega), Or.inl ⟨by omega, by omega, hlt (i + 1) (by omega),
      (hst i hi).1, (hst i hi).2⟩⟩
  · have hie : i = (pathSteps mp mp.length x).length := by omega
    subst hie
    have hl := getD_swap_last (pathSteps mp mp.length x).reverse (prim, e)
    rw [List.length_reverse] at hl
    rw [hl, getD_map_succ_append _ _ (by simp; omega), hlast]
    refine ⟨le_rfl, by simpa using (by omega : 0 < mp.length), Or.inr ⟨by omega, rfl, rfl⟩⟩

end MobilityMatters.Survey.BlackHoleSearch.TokensProtocolWaitsBWaitShape

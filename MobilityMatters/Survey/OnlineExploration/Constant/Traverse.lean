module

public import MobilityMatters.Survey.OnlineExploration.Constant.Lightness
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Data.Finset.Sym
public import Mathlib.Algebra.Order.Field.Power

@[expose] public section

/-!
# The clusters of the constant-competitive traversal (hub task #6286)

The algorithm of [Baligacs2026Constant] (arXiv 2612.00170), section 2, at one scale `W`, with
`α = 132` and `δ = 663 = 5 α + 3`, and the invariants of its clusters.

| source | Lean name | status |
|---|---|---|
| eligible and dominated boundary edges, pp. 4-6 | `El`, `Dom` | DEFINED |
| Algorithm 2 (`OrganizeClusters`), p. 7 | `mkCl`, `setR`, `join`, `stab`, `disc` | DEFINED |
| Observation 2 (clusters have diameter `2 α W`), p. 6 | `Inv.cl_mem` (distance `α W` to the centre) | PROVED |
| clusters linked on a cluster path are within `(5 α + 2) W`, proof of Lemma 3, p. 7 | `Inv.lnk_ok` | PROVED |
| Lemma 6, counting of joins and cleared references, p. 8 | `Inv.lnk_dead`, `Inv.clr_card` | PROVED |
| Lemma 8 a (initial edges are separated), p. 9 | `Inv.ctr_sep`, `Inv.ctr_init` | PROVED |
| Lemma 8 b (replaced edges form two separated families), p. 9 | `Inv.good`, `Good.colour` | PROVED |
| the invariant is kept by a discovery | `Inv.grow`, `Inv.mkCl`, `Inv.setR`, `Inv.join`, `Inv.stab`, `Inv.disc` | PROVED |

Differences from the paper (the algorithm is a variant; every step is proved for the variant).
* A cluster without a boundary edge of its scale is not deleted but ignored (`Al`): it keeps its
  nodes, and it does not count as a neighbour on a cluster path.
* References at distance exactly `α W` are joined too (the paper joins below `α W`).
* The cluster paths are a graph with at most two living neighbours per cluster and no cycle.
-/

namespace MobilityMatters.Survey.OnlineExploration.Constant

open Classical

/-! ## The clusters of one scale -/

section Defs

variable {V : Type}

/-- **What the agent sees**: `B x y r` is a boundary edge of weight `r` (`x` explored, `y` not);
`P u l v r` is an explored walk `u :: l` to `v` of weight at most `r`. -/
structure Loc (V : Type) where
  B : V → V → ℝ → Prop
  P : V → List V → V → ℝ → Prop

/-- An edge between explored nodes. -/
def Ex (A : V → V → Prop) (S : Set V) (a b : V) : Prop := a ∈ S ∧ b ∈ S ∧ A a b

/-- The local picture of a weighted graph with explored set `S`. -/
def loc (A : V → V → Prop) (w : V → V → ℝ) (S : Set V) : Loc V where
  B x y r := x ∈ S ∧ y ∉ S ∧ A x y ∧ w x y = r
  P := Pth (Ex A S) w

/-- Explored distance at most `r`. -/
def Loc.N (L : Loc V) (u v : V) (r : ℝ) : Prop := ∃ l, L.P u l v r

/-- **The state of one scale**: `cl u` is the centre of the cluster of `u`; `ctr` the centres;
`lnk` the links of the cluster paths; `ref c` the new endpoint of the reference edge of the cluster of
`c`; `rpl` the replaced edges in the order of replacement, and `clr` the cleared ones (both by their
new endpoints). Clusters without a boundary edge of the scale are "deleted" in the paper; here
they stay recorded and are ignored (`Al`). -/
structure Sc (V : Type) where
  cl : V → Option V
  ctr : Finset V
  lnk : Finset (Sym2 V)
  ref : V → Option V
  rpl : List V
  clr : Finset V

/-- The empty state. -/
def Sc.empty : Sc V := ⟨fun _ => none, ∅, ∅, fun _ => none, [], ∅⟩

/-- **The cluster of `c` is alive**: it has a boundary edge of weight `W`. -/
def Al (L : Loc V) (W : ℝ) (σ : Sc V) (c : V) : Prop := ∃ u v, σ.cl u = some c ∧ L.B u v W

/-- The living neighbours on the cluster path. -/
noncomputable def nb (L : Loc V) (W : ℝ) (σ : Sc V) (c : V) : Finset V :=
  σ.ctr.filter fun d => s(c, d) ∈ σ.lnk ∧ Al L W σ d

/-- An endpoint cluster. -/
def Op (L : Loc V) (W : ℝ) (σ : Sc V) (c : V) : Prop := (nb L W σ c).card ≤ 1

/-- The graph of the cluster paths. -/
def lg (L : Loc V) (W : ℝ) (σ : Sc V) : SimpleGraph V where
  Adj c d := c ≠ d ∧ s(c, d) ∈ σ.lnk ∧ Al L W σ c ∧ Al L W σ d
  symm := ⟨fun _ _ h => ⟨h.1.symm, by rw [Sym2.eq_swap]; exact h.2.1, h.2.2.2, h.2.2.1⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- `x` starts a boundary edge of weight `r` that is `δ`-dominated (`δ = 663`). -/
def Dom (L : Loc V) (x : V) (r : ℝ) : Prop :=
  ∃ u v r', L.B u v r' ∧ r' < r ∧ L.N x u (663 * r - r')

/-- **Eligible boundary edge**; an edge of weight `0` needs no cluster. -/
def El (L : Loc V) (σ : ℤ → Sc V) (x y : V) (r : ℝ) : Prop :=
  L.B x y r ∧ ¬ Dom L x r ∧
    (r = 0 ∨ ∃ i : ℤ, r = 2 ^ i ∧ ∀ c, (σ i).cl x = some c → Op L (2 ^ i) (σ i) c)

/-- Line 1-3 of Algorithm 2: a new cluster around `x`, if `x` is in none (`α = 132`). -/
noncomputable def mkCl (L : Loc V) (W : ℝ) (x : V) (σ : Sc V) : Sc V :=
  if σ.cl x = none then
    { σ with
      cl := fun u => if σ.cl u = none ∧ L.N x u (132 * W) then some x else σ.cl u
      ctr := insert x σ.ctr }
  else σ

/-- Line 4 of Algorithm 2: `y` becomes the reference of the cluster of `c`. -/
noncomputable def setR (c y : V) (σ : Sc V) : Sc V :=
  { σ with ref := Function.update σ.ref c (some y), rpl := σ.rpl ++ (σ.ref c).toList }

/-- Two clusters whose paths have to be joined. -/
def Jn (L : Loc V) (W : ℝ) (σ : Sc V) (c d a b : V) : Prop :=
  Al L W σ c ∧ Al L W σ d ∧ σ.ref c = some a ∧ σ.ref d = some b ∧ L.N a b (132 * W) ∧
    ¬ (lg L W σ).Reachable c d

/-- The join operation. -/
noncomputable def join (c d a b : V) (σ : Sc V) : Sc V :=
  { σ with
    lnk := insert s(c, d) σ.lnk
    ref := Function.update (Function.update σ.ref c none) d none
    clr := insert a (insert b σ.clr) }

/-- One join. -/
def JStep (L : Loc V) (W : ℝ) (σ σ' : Sc V) : Prop :=
  ∃ c d a b, Jn L W σ c d a b ∧ σ' = join c d a b σ

/-- No join is left. -/
def Stb (L : Loc V) (W : ℝ) (σ : Sc V) : Prop := ∀ c d a b, ¬ Jn L W σ c d a b

/-- The while loop of Algorithm 2. -/
noncomputable def stab (L : Loc V) (W : ℝ) (σ : Sc V) : Sc V :=
  if h : ∃ σ', Relation.ReflTransGen (JStep L W) σ σ' ∧ Stb L W σ' then Classical.choose h else σ

/-- **Algorithm 2** (`Organize`) at every scale, after the edge `(x, y)` of weight `r`. -/
noncomputable def disc (L : Loc V) (x y : V) (r : ℝ) (σ : ℤ → Sc V) (i : ℤ) : Sc V :=
  stab L (2 ^ i) (if r = 2 ^ i then
    setR (((mkCl L (2 ^ i) x (σ i)).cl x).getD x) y (mkCl L (2 ^ i) x (σ i)) else σ i)

end Defs

/-! ## Lists with at most one later conflict -/

section Good

variable {V : Type}

/-- Every entry of the list has at most one conflict among the later entries and `X`. -/
def Good (C : V → V → Prop) (X : Set V) : List V → Prop
  | [] => True
  | g :: l => (∀ v v', (v ∈ l ∨ v ∈ X) → (v' ∈ l ∨ v' ∈ X) → v ≠ g → v' ≠ g → C g v → C g v' →
      v = v') ∧ Good C X l

/-- If `Good C X l` holds and every `v ∈ X'` is either already in `X` or satisfies `∀ g ∈ l, ¬ C g v` (it conflicts with no entry of `l`), then `Good C X' l` holds. Thus the set `X` of external candidates may be enlarged by non-conflicting entries without destroying the at-most-one-later-conflict property of `l`. -/
theorem Good.mono {C : V → V → Prop} {X X' : Set V} : ∀ {l : List V}, Good C X l →
    (∀ v ∈ X', v ∈ X ∨ ∀ g ∈ l, ¬ C g v) → Good C X' l
  | [], _, _ => trivial
  | g :: l, h, hX => by
    refine ⟨fun v v' hv hv' h1 h2 h3 h4 => h.1 v v' ?_ ?_ h1 h2 h3 h4,
      h.2.mono fun v hv => (hX v hv).imp_right fun h g hg => h g (List.mem_cons_of_mem _ hg)⟩
    · exact hv.imp_right fun hv => (hX v hv).resolve_right fun h => h g List.mem_cons_self h3
    · exact hv'.imp_right fun hv => (hX v' hv).resolve_right fun h => h g List.mem_cons_self h4

/-- If `y ∈ X` and `h1` says that `y` has at most one conflict among the distinct elements of `X` other than `y` itself, then `Good C X l` implies `Good C X (l ++ [y])`. Appending `y` at the end preserves the property, since conflicts of `y` with entries of `l` are already controlled by `Good C X l` and conflicts of `y` within `X` are bounded by `h1`. -/
theorem Good.append {C : V → V → Prop} {X : Set V} {y : V} (hy : y ∈ X)
    (h1 : ∀ v v', v ∈ X → v' ∈ X → v ≠ y → v' ≠ y → C y v → C y v' → v = v') :
    ∀ {l : List V}, Good C X l → Good C X (l ++ [y])
  | [], _ => ⟨fun v v' hv hv' => h1 v v' (hv.resolve_left List.not_mem_nil)
      (hv'.resolve_left List.not_mem_nil), trivial⟩
  | g :: l, h => by
    have key : ∀ v, (v ∈ l ++ [y] ∨ v ∈ X) → (v ∈ l ∨ v ∈ X) := by
      rintro v (hv | hv)
      · rcases List.mem_append.1 hv with hv | hv
        · exact Or.inl hv
        · rw [List.mem_singleton] at hv; exact Or.inr (hv ▸ hy)
      · exact Or.inr hv
    exact ⟨fun v v' hv hv' => h.1 v v' (key v hv) (key v' hv'), Good.append hy h1 h.2⟩

/-- **Two families** ([Baligacs2026Constant] Lemma 8 b, p. 9): two colours without conflicts. -/
theorem Good.colour {C : V → V → Prop} (hC : ∀ a b, C a b → C b a) : ∀ {l : List V}, Good C ∅ l →
    ∃ P Q : Finset V, (∀ x, x ∈ l ↔ x ∈ P ∨ x ∈ Q) ∧ Disjoint P Q ∧
      (∀ a ∈ P, ∀ b ∈ P, a ≠ b → ¬ C a b) ∧ (∀ a ∈ Q, ∀ b ∈ Q, a ≠ b → ¬ C a b)
  | [], _ => ⟨∅, ∅, by simp, by simp, by simp, by simp⟩
  | g :: l, h => by
    obtain ⟨P, Q, h1, h2, h3, h4⟩ := Good.colour hC h.2
    by_cases hg : g ∈ l
    · refine ⟨P, Q, fun x => ?_, h2, h3, h4⟩
      rw [← h1, List.mem_cons]
      exact ⟨fun h => h.elim (fun h => h ▸ hg) id, Or.inr⟩
    have hgP : g ∉ P := fun h => hg ((h1 g).2 (Or.inl h))
    have hgQ : g ∉ Q := fun h => hg ((h1 g).2 (Or.inr h))
    -- adding `g` to a colour without conflict
    have add : ∀ T : Finset V, (∀ a ∈ T, ∀ b ∈ T, a ≠ b → ¬ C a b) → (∀ b ∈ T, ¬ C g b) →
        ∀ a ∈ insert g T, ∀ b ∈ insert g T, a ≠ b → ¬ C a b := by
      intro T hT hgT a ha b hb hab
      rcases Finset.mem_insert.1 ha with ha | ha <;> rcases Finset.mem_insert.1 hb with hb | hb
      · exact absurd (ha.trans hb.symm) hab
      · rw [ha]; exact hgT b hb
      · rw [hb]; exact fun h => hgT a ha (hC _ _ h)
      · exact hT a ha b hb hab
    by_cases hP : ∃ v ∈ P, C g v
    · obtain ⟨v, hv, hgv⟩ := hP
      refine ⟨P, insert g Q, fun x => ?_, ?_, h3, add Q h4 fun b hb hgb => ?_⟩
      · rw [List.mem_cons, h1, Finset.mem_insert]; tauto
      · exact Finset.disjoint_insert_right.2 ⟨hgP, h2⟩
      · have : v = b := h.1 v b (Or.inl ((h1 v).2 (Or.inl hv))) (Or.inl ((h1 b).2 (Or.inr hb)))
          (fun h => hgP (h ▸ hv)) (fun h => hgQ (h ▸ hb)) hgv hgb
        exact Finset.disjoint_left.1 h2 hv (this ▸ hb)
    · refine ⟨insert g P, Q, fun x => ?_, ?_, add P h3 fun b hb hgb => hP ⟨b, hb, hgb⟩, h4⟩
      · rw [List.mem_cons, h1, Finset.mem_insert]; tauto
      · exact Finset.disjoint_insert_left.2 ⟨hgQ, h2⟩

end Good

/-! ## Paths: at most two ends, and an end exists -/

section Paths

variable {V : Type} {H : SimpleGraph V}

/-- Auxiliary form of the fact that a path has at most two ends. The hypothesis `hd` says every node has at most two distinct neighbours: from three adjacencies `H.Adj u a`, `H.Adj u b` and `H.Adj u c`, two of `a`, `b`, `c` are equal. Given paths `P : H.Walk u b` and `Q : H.Walk u c`, both paths, a neighbour `p` of `u` occurring in neither support, and the degree-at-most-one conditions at `b` and at `c`, the two endpoints coincide: `b = c`. -/
theorem ends_aux (hd : ∀ u a b c, H.Adj u a → H.Adj u b → H.Adj u c → a = b ∨ a = c ∨ b = c)
    {u b : V} (P : H.Walk u b) : ∀ {c p : V} (Q : H.Walk u c), P.IsPath → Q.IsPath → H.Adj u p →
      p ∉ P.support → p ∉ Q.support → (∀ x y, H.Adj b x → H.Adj b y → x = y) →
      (∀ x y, H.Adj c x → H.Adj c y → x = y) → b = c := by
  induction P with
  | nil =>
    intro c p Q _ _ hp _ hpQ hb _
    cases Q with
    | nil => rfl
    | cons h Q =>
      exfalso
      rw [hb _ _ hp h] at hpQ
      exact hpQ (List.mem_cons_of_mem _ Q.start_mem_support)
  | cons h P ih =>
    intro c p Q hP hQ hp hpP hpQ hb hc
    cases Q with
    | nil =>
      exfalso
      rw [hc _ _ hp h] at hpP
      exact hpP (List.mem_cons_of_mem _ P.start_mem_support)
    | cons h' Q =>
      rw [SimpleGraph.Walk.cons_isPath_iff] at hP hQ
      rcases hd _ _ _ _ hp h h' with e | e | e
      · rw [e] at hpP; exact absurd (List.mem_cons_of_mem _ P.start_mem_support) hpP
      · rw [e] at hpQ; exact absurd (List.mem_cons_of_mem _ Q.start_mem_support) hpQ
      · subst e
        exact ih Q hP.1 hQ.1 h.symm hP.2 hQ.2 hb hc

/-- **A path has at most two ends**: in a graph of maximum degree two, a node of degree at most one
reaches at most one other node of degree at most one. -/
theorem ends_unique (hd : ∀ u a b c, H.Adj u a → H.Adj u b → H.Adj u c → a = b ∨ a = c ∨ b = c)
    {a b c : V} (ha : ∀ x y, H.Adj a x → H.Adj a y → x = y)
    (hb : ∀ x y, H.Adj b x → H.Adj b y → x = y) (hc : ∀ x y, H.Adj c x → H.Adj c y → x = y)
    (hab : H.Reachable a b) (hac : H.Reachable a c) (h1 : b ≠ a) (h2 : c ≠ a) : b = c := by
  obtain ⟨P, hP⟩ := hab.exists_isPath
  obtain ⟨Q, hQ⟩ := hac.exists_isPath
  cases P with
  | nil => exact absurd rfl h1
  | cons h P =>
    cases Q with
    | nil => exact absurd rfl h2
    | cons h' Q =>
      rw [SimpleGraph.Walk.cons_isPath_iff] at hP hQ
      have e := ha _ _ h h'
      subst e
      exact ends_aux hd P Q hP.1 hQ.1 h.symm hP.2 hQ.2 hb hc

/-- **A finite forest has a node of degree at most one.** -/
theorem exists_end (hH : H.IsAcyclic) (T : Finset V) (hT : ∀ a b, H.Adj a b → a ∈ T) {t : V}
    (ht : t ∈ T) : ∃ u ∈ T, ∀ x y, H.Adj u x → H.Adj u y → x = y := by
  have hsupp : ∀ {u : V} (P : H.Walk u t), ∀ x ∈ P.support, x ∈ T := by
    intro u P
    induction P with
    | nil => intro x hx; rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at hx; exact hx ▸ ht
    | cons h P ih =>
      intro x hx
      rw [SimpleGraph.Walk.support_cons] at hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact hT _ _ h
      · exact ih ht x hx
  have hlen : ∀ {u : V} (P : H.Walk u t), P.IsPath → P.length + 1 ≤ T.card := by
    intro u P hP
    rw [← P.length_support, ← List.toFinset_card_of_nodup hP.support_nodup]
    exact Finset.card_le_card fun x hx => hsupp P x (List.mem_toFinset.1 hx)
  by_contra hcon
  push Not at hcon
  have grow : ∀ n : ℕ, ∃ u, ∃ P : H.Walk u t, P.IsPath ∧ P.length = n := by
    intro n
    induction n with
    | zero => exact ⟨t, SimpleGraph.Walk.nil, SimpleGraph.Walk.IsPath.nil, rfl⟩
    | succ n ih =>
      obtain ⟨u, P, hP, hn⟩ := ih
      obtain ⟨x, y, hx, hy, hxy⟩ := hcon u (hsupp P u P.start_mem_support)
      have : ∃ z, H.Adj u z ∧ z ∉ P.support := by
        by_contra hno
        push Not at hno
        exact hxy ((hH.eq_snd_of_adj_start hP hx (hno x hx)).trans
          (hH.eq_snd_of_adj_start hP hy (hno y hy)).symm)
      obtain ⟨z, hz, hzP⟩ := this
      exact ⟨z, SimpleGraph.Walk.cons hz.symm P, (SimpleGraph.Walk.cons_isPath_iff _ _).2 ⟨hP, hzP⟩,
        by rw [SimpleGraph.Walk.length_cons, hn]⟩
  obtain ⟨u, P, hP, hn⟩ := grow T.card
  have := hlen P hP
  omega

end Paths

/-! ## The invariant of one scale -/

section Invariant

variable {V : Type}

/-- **`W`-light closeness**: a walk of edges lighter than `W` and of weight below `132 W`. -/
def LN (A : V → V → Prop) (w : V → V → ℝ) (W : ℝ) (a b : V) : Prop :=
  ∃ r < 132 * W, Nr (Lt A w W) w a b r

/-- The references of living clusters. -/
def LR (L : Loc V) (W : ℝ) (σ : Sc V) : Set V := {f | ∃ d, Al L W σ d ∧ σ.ref d = some f}

/-- **The invariant of the scale `W`** for the explored set `S`; `par y` is the node from which `y`
was discovered. -/
structure Inv (A : V → V → Prop) (w : V → V → ℝ) (S : Set V) (par : V → V) (W : ℝ) (σ : Sc V) :
    Prop where
  cl_mem : ∀ u c, σ.cl u = some c → u ∈ S ∧ c ∈ σ.ctr ∧ (loc A w S).N c u (132 * W)
  ctr_cl : ∀ c ∈ σ.ctr, σ.cl c = some c
  ctr_init : ∀ c ∈ σ.ctr, ∃ y, A c y ∧ w c y = W ∧ ¬ LN A w W c y
  ctr_ex : ∀ c ∈ σ.ctr, ∀ v, LN A w W c v → v ∈ S ∧ σ.cl v ≠ none
  ctr_sep : ∀ c ∈ σ.ctr, ∀ c' ∈ σ.ctr, LN A w W c c' → c = c'
  ref_ok : ∀ c y, σ.ref c = some y → c ∈ σ.ctr ∧ y ∈ S ∧ σ.cl (par y) = some c ∧ A (par y) y ∧
    w (par y) y = W ∧ ¬ LN A w W (par y) y
  ref_op : ∀ c, σ.ref c ≠ none → Al (loc A w S) W σ c → Op (loc A w S) W σ c
  deg : ∀ c, Al (loc A w S) W σ c → (nb (loc A w S) W σ c).card ≤ 2
  acyc : (lg (loc A w S) W σ).IsAcyclic
  lnk_ok : ∀ c d, s(c, d) ∈ σ.lnk → c ∈ σ.ctr ∧ d ∈ σ.ctr ∧ c ≠ d ∧
    ∀ u v, σ.cl u = some c → σ.cl v = some d → (loc A w S).N u v (662 * W)
  lnk_dead : (σ.lnk.filter fun e => ∃ c ∈ e, ¬ Al (loc A w S) W σ c).card ≤
    2 * (σ.ctr.filter fun c => ¬ Al (loc A w S) W σ c).card
  clr_card : σ.clr.card ≤ 2 * σ.lnk.card
  rpl_ok : ∀ y ∈ σ.rpl, A (par y) y ∧ w (par y) y = W ∧ ¬ LN A w W (par y) y ∧
    ∀ v, LN A w W y v → v ∈ S
  good : Good (LN A w W) (LR (loc A w S) W σ) σ.rpl

variable {A : V → V → Prop} {w : V → V → ℝ} {S : Set V}

/-- An explored walk ends in the explored set: if `u ∈ S` and `h : (loc A w S).N u v r`, i.e. there is a walk from `u` to `v` through explored nodes of weight at most `r`, then `v ∈ S`. -/
theorem N_mem {u v : V} {r : ℝ} (hu : u ∈ S) (h : (loc A w S).N u v r) : v ∈ S := by
  obtain ⟨l, hl⟩ := h
  change Pth (Ex A S) w u l v r at hl
  induction l generalizing u r with
  | nil => exact hl.1 ▸ hu
  | cons a l ih => exact ih hl.1.2.1 hl.2

/-- Every intermediate node of an explored walk is explored: if `(loc A w S).P u l v r`, then every `a ∈ l` lies in `S`. -/
theorem P_mem : ∀ {l : List V} {u v : V} {r : ℝ}, (loc A w S).P u l v r → ∀ a ∈ l, a ∈ S
  | [], _, _, _, _, a, ha => absurd ha List.not_mem_nil
  | b :: l, _, _, _, h, a, ha => by
    have h : Ex A S _ b ∧ Pth (Ex A S) w b l _ _ := h
    rcases List.mem_cons.1 ha with rfl | ha
    · exact h.1.2.1
    · exact P_mem (l := l) h.2 a ha

/-- Closeness in the explored set is symmetric when the adjacency `A` and the weight `w` are symmetric (`hA` and `hws`). From `h : (loc A w S).N u v r` it concludes `(loc A w S).N v u r`, by reversing the witnessing walk. -/
theorem N_symm (hA : ∀ a b, A a b → A b a) (hws : ∀ a b, w a b = w b a) {u v : V} {r : ℝ}
    (h : (loc A w S).N u v r) : (loc A w S).N v u r :=
  Nr.symm (R := Ex A S) (fun _ _ h => ⟨h.2.1, h.1, hA _ _ h.2.2⟩) hws h

/-- Closeness in the explored set is transitive with weights adding: from `h : (loc A w S).N u v r` and `h' : (loc A w S).N v x r'` it concludes `(loc A w S).N u x (r + r')`, by concatenating the two witnessing walks. -/
theorem N_trans {u v x : V} {r r' : ℝ} (h : (loc A w S).N u v r) (h' : (loc A w S).N v x r') :
    (loc A w S).N u x (r + r') := Nr.trans (R := Ex A S) h h'

/-- Closeness in the explored set is monotone in the bound: if `h : (loc A w S).N u v r` and `r ≤ r'`, then `(loc A w S).N u v r'`; a walk of weight at most `r` is also a walk of weight at most `r'`. -/
theorem N_mono {u v : V} {r r' : ℝ} (h : (loc A w S).N u v r) (hr : r ≤ r') :
    (loc A w S).N u v r' := Nr.mono (R := Ex A S) h hr

/-- A single explored edge is a closeness witness: if `u ∈ S`, `v ∈ S` and `h : A u v`, then `(loc A w S).N u v (w u v)`. -/
theorem N_edge {u v : V} (hu : u ∈ S) (hv : v ∈ S) (h : A u v) : (loc A w S).N u v (w u v) :=
  Nr.single (R := Ex A S) ⟨hu, hv, h⟩

/-- Closeness is monotone in the explored set: if `S ⊆ S'` and `h : (loc A w S).N u v r`, then `(loc A w S').N u v r`, since every edge explored in `S` is explored in `S'`. -/
theorem N_sub {S' : Set V} (hS : S ⊆ S') {u v : V} {r : ℝ} (h : (loc A w S).N u v r) :
    (loc A w S').N u v r :=
  Nr.imp (R := Ex A S) (R' := Ex A S') (fun _ _ h => ⟨⟨hS h.1, hS h.2.1, h.2.2⟩, le_rfl⟩) h

/-- `W`-light closeness is symmetric when the adjacency `A` and the weight `w` are symmetric (`hA` and `hws`): from `h : LN A w W a b`, i.e. a walk of edges lighter than `W` of weight below `132 * W`, it concludes `LN A w W b a` with the same bound, by reversing the walk. -/
theorem LN_symm (hA : ∀ a b, A a b → A b a) (hws : ∀ a b, w a b = w b a) {W : ℝ} (a b : V)
    (h : LN A w W a b) : LN A w W b a := by
  obtain ⟨r, hr, h⟩ := h
  exact ⟨r, hr, h.symm (fun a b hab => ⟨hA _ _ hab.1, hws a b ▸ hab.2⟩) hws⟩

/-- A light walk from an explored node is explored, or it meets a light boundary edge. -/
theorem explore (hw : ∀ a b, 0 ≤ w a b) {W : ℝ} : ∀ {l : List V} {u v : V} {r : ℝ},
    Pth (Lt A w W) w u l v r → u ∈ S → (v ∈ S ∧ (loc A w S).N u v r) ∨
      ∃ a b, (loc A w S).B a b (w a b) ∧ w a b < W ∧ (loc A w S).N u a (r - w a b)
  | [], u, v, r, h, hu => Or.inl ⟨h.1 ▸ hu, by rw [← h.1]; exact Nr.refl h.2⟩
  | b :: l, u, v, r, h, hu => by
    by_cases hb : b ∈ S
    · have hub : (loc A w S).N u b (w u b) := N_edge hu hb h.1.1
      rcases explore hw h.2 hb with ⟨h1, h2⟩ | ⟨a, b', h1, h2, h3⟩
      · exact Or.inl ⟨h1, N_mono (N_trans hub h2) (by linarith)⟩
      · exact Or.inr ⟨a, b', h1, h2, N_mono (N_trans hub h3) (by linarith)⟩
    · have := h.2.nonneg fun a b _ => hw a b
      exact Or.inr ⟨u, b, ⟨hu, hb, h.1.1, rfl⟩, h.1.2, Nr.refl this⟩

/-- If no light boundary edge is near `x`, everything light-close to `u` near `x` is explored. -/
theorem LN_explored (hw : ∀ a b, 0 ≤ w a b) {W ρ : ℝ} {x u v : V} (hx : x ∈ S)
    (hdom : ¬ Dom (loc A w S) x W) (hxu : (loc A w S).N x u ρ) (hρ : ρ + 132 * W ≤ 663 * W)
    (h : LN A w W u v) : v ∈ S ∧ (loc A w S).N u v (132 * W) := by
  obtain ⟨r, hr, l, hl⟩ := h
  rcases explore hw hl (N_mem hx hxu) with ⟨h1, h2⟩ | ⟨a, b, h1, h2, h3⟩
  · exact ⟨h1, N_mono h2 hr.le⟩
  · exact absurd ⟨a, b, _, h1, h2, N_mono (N_trans hxu h3) (by linarith)⟩ hdom

/-! ### A node is discovered -/

/-- Aliveness of a cluster is preserved when the explored set shrinks. If `hI : Inv A w S par W σ`, `S ⊆ S'`, and `h : Al (loc A w S') W σ c` (some `u` with `σ.cl u = some c` has a boundary edge of weight `W` with respect to `S'`), then `Al (loc A w S) W σ c`: the invariant gives `u ∈ S`, and the other endpoint is outside `S'` and hence outside `S`. -/
theorem Al_grow {W : ℝ} {σ : Sc V} {par : V → V} (hI : Inv A w S par W σ) {S' : Set V}
    (hS : S ⊆ S') {c : V} (h : Al (loc A w S') W σ c) : Al (loc A w S) W σ c := by
  obtain ⟨u, v, h1, h2⟩ := h
  exact ⟨u, v, h1, (hI.cl_mem u c h1).1, fun h => h2.2.1 (hS h), h2.2.2⟩

/-- Growing the explored set can only shrink the living neighbourhood. If `hI : Inv A w S par W σ` and `hS : S ⊆ S'`, then `nb (loc A w S') W σ c ⊆ nb (loc A w S) W σ c`: membership in `σ.ctr` and in `σ.lnk` is unchanged, and aliveness in the larger explored set implies aliveness in `S` by `Al_grow`. -/
theorem nb_grow {W : ℝ} {σ : Sc V} {par : V → V} (hI : Inv A w S par W σ) {S' : Set V}
    (hS : S ⊆ S') (c : V) : nb (loc A w S') W σ c ⊆ nb (loc A w S) W σ c := by
  intro d hd
  have hd := Finset.mem_filter.1 hd
  exact Finset.mem_filter.2 ⟨hd.1, hd.2.1, Al_grow hI hS hd.2.2⟩

/-- Transition 1: the explored set grows; clusters may die. -/
theorem Inv.grow {W : ℝ} {σ : Sc V} {par par' : V → V} (hI : Inv A w S par W σ) {S' : Set V}
    (hS : S ⊆ S') (hpar : ∀ y ∈ S, par' y = par y)
    (hrpl : ∀ y ∈ σ.rpl, par' y = par y) : Inv A w S' par' W σ where
  cl_mem u c h := by
    obtain ⟨h1, h2, h3⟩ := hI.cl_mem u c h
    exact ⟨hS h1, h2, N_sub hS h3⟩
  ctr_cl := hI.ctr_cl
  ctr_init := hI.ctr_init
  ctr_ex c hc v hv := ⟨hS (hI.ctr_ex c hc v hv).1, (hI.ctr_ex c hc v hv).2⟩
  ctr_sep := hI.ctr_sep
  ref_ok c y h := by
    obtain ⟨h1, h2, h3⟩ := hI.ref_ok c y h
    rw [hpar y h2]
    exact ⟨h1, hS h2, h3⟩
  ref_op c h1 h2 := (Finset.card_le_card (nb_grow hI hS c)).trans (hI.ref_op c h1 (Al_grow hI hS h2))
  deg c h := (Finset.card_le_card (nb_grow hI hS c)).trans (hI.deg c (Al_grow hI hS h))
  acyc := by
    refine hI.acyc.anti fun c d h => ?_
    exact ⟨h.1, h.2.1, Al_grow hI hS h.2.2.1, Al_grow hI hS h.2.2.2⟩
  lnk_ok c d h := by
    obtain ⟨h1, h2, h3, h4⟩ := hI.lnk_ok c d h
    exact ⟨h1, h2, h3, fun u v hu hv => N_sub hS (h4 u v hu hv)⟩
  lnk_dead := by
    set D := σ.ctr.filter fun c => Al (loc A w S) W σ c ∧ ¬ Al (loc A w S') W σ c with hD
    have h1 : (σ.lnk.filter fun e => ∃ c ∈ e, ¬ Al (loc A w S') W σ c) ⊆
        (σ.lnk.filter fun e => ∃ c ∈ e, ¬ Al (loc A w S) W σ c) ∪
          D.biUnion fun c => (nb (loc A w S) W σ c).image fun d => s(c, d) := by
      intro e he
      obtain ⟨he, c, hce, hc⟩ := Finset.mem_filter.1 he
      by_cases hold : ∃ c ∈ e, ¬ Al (loc A w S) W σ c
      · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨he, hold⟩)
      · push Not at hold
        obtain ⟨d, rfl⟩ := Sym2.mem_iff_exists.1 hce
        obtain ⟨m1, m2, -⟩ := hI.lnk_ok c d he
        refine Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨c, Finset.mem_filter.2
          ⟨m1, hold c hce, hc⟩, Finset.mem_image.2 ⟨d, Finset.mem_filter.2
          ⟨m2, he, hold d (Sym2.mem_mk_right c d)⟩, rfl⟩⟩)
    have h2 : (D.biUnion fun c => (nb (loc A w S) W σ c).image fun d => s(c, d)).card ≤
        D.card * 2 := by
      refine Finset.card_biUnion_le_card_mul _ _ _ fun c hc => Finset.card_image_le.trans ?_
      exact hI.deg c (Finset.mem_filter.1 hc).2.1
    have h3 : (σ.ctr.filter fun c => ¬ Al (loc A w S) W σ c).card + D.card ≤
        (σ.ctr.filter fun c => ¬ Al (loc A w S') W σ c).card := by
      rw [← Finset.card_union_of_disjoint]
      · refine Finset.card_le_card fun c hc => ?_
        rcases Finset.mem_union.1 hc with hc | hc
        · have hc := Finset.mem_filter.1 hc
          exact Finset.mem_filter.2 ⟨hc.1, fun h => hc.2 (Al_grow hI hS h)⟩
        · have hc := Finset.mem_filter.1 hc
          exact Finset.mem_filter.2 ⟨hc.1, hc.2.2⟩
      · rw [Finset.disjoint_left]
        intro c hc hc'
        exact (Finset.mem_filter.1 hc).2 (Finset.mem_filter.1 hc').2.1
    have h4 := (Finset.card_le_card h1).trans (Finset.card_union_le _ _)
    have h5 := hI.lnk_dead
    omega
  clr_card := hI.clr_card
  rpl_ok y hy := by
    obtain ⟨h1, h2, h3, h4⟩ := hI.rpl_ok y hy
    rw [hrpl y hy]
    exact ⟨h1, h2, h3, fun v hv => hS (h4 v hv)⟩
  good := hI.good.mono fun v hv => by
    obtain ⟨d, h1, h2⟩ := hv
    exact Or.inl ⟨d, Al_grow hI hS h1, h2⟩

/-! ### A cluster is created -/

/-- Transition 2a: the cluster around `x`. -/
theorem Inv.mkCl {W : ℝ} {σ : Sc V} {par : V → V} (hA : ∀ a b, A a b → A b a)
    (hws : ∀ a b, w a b = w b a) (hW : 0 < W) (hI : Inv A w S par W σ) {x y : V} (hx : x ∈ S)
    (hxy : A x y) (hwxy : w x y = W) (hnl : ¬ LN A w W x y)
    (hLN : ∀ v, LN A w W x v → v ∈ S ∧ (loc A w S).N x v (132 * W))
    (hop : ∀ c, σ.cl x = some c → Op (loc A w S) W σ c) :
    let τ := Constant.mkCl (loc A w S) W x σ
    Inv A w S par W τ ∧ (∃ c, τ.cl x = some c ∧ Op (loc A w S) W τ c ∧
      (σ.cl x = some c ∨ σ.ref c = none)) ∧
      (∀ u c, σ.cl u = some c → τ.cl u = some c) ∧ τ.lnk = σ.lnk ∧ τ.ref = σ.ref ∧ τ.rpl = σ.rpl ∧
      τ.clr = σ.clr ∧ σ.ctr ⊆ τ.ctr ∧ LR (loc A w S) W τ ⊆ LR (loc A w S) W σ := by
  intro τ
  by_cases hcl : σ.cl x = none
  swap
  · have hτ : τ = σ := ite_eq_right hcl
    rw [hτ]
    obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.1 hcl
    exact ⟨hI, ⟨c, hc, hop c hc, Or.inl hc⟩, fun _ _ h => h, rfl, rfl, rfl, rfl, Finset.Subset.refl _,
      fun _ h => h⟩
  have hτ : τ = { σ with
      cl := fun u => if σ.cl u = none ∧ (loc A w S).N x u (132 * W) then some x else σ.cl u
      ctr := insert x σ.ctr } := ite_eq_left hcl
  have tcl : ∀ u, τ.cl u =
      if σ.cl u = none ∧ (loc A w S).N x u (132 * W) then some x else σ.cl u := by rw [hτ]; simp
  have tctr : τ.ctr = insert x σ.ctr := by rw [hτ]
  have tlnk : τ.lnk = σ.lnk := by rw [hτ]
  have tref : τ.ref = σ.ref := by rw [hτ]
  have trpl : τ.rpl = σ.rpl := by rw [hτ]
  have tclr : τ.clr = σ.clr := by rw [hτ]
  clear_value τ
  have hxx : (loc A w S).N x x (132 * W) := Nr.refl (by linarith)
  have F1 : ∀ u c, σ.cl u = some c → τ.cl u = some c := by
    intro u c h
    rw [tcl, ite_eq_right (by rw [h]; simp), h]
  have F2 : ∀ u c, τ.cl u = some c → σ.cl u = some c ∨ (c = x ∧ (loc A w S).N x u (132 * W)) := by
    intro u c h
    rw [tcl] at h
    split_ifs at h with hc
    · exact Or.inr ⟨(Option.some.inj h).symm, hc.2⟩
    · exact Or.inl h
  have hxc : x ∉ σ.ctr := fun h => by rw [hI.ctr_cl x h] at hcl; exact absurd hcl (by simp)
  have hne : ∀ c ∈ σ.ctr, c ≠ x := fun c hc h => hxc (h ▸ hc)
  have hAl : ∀ c, c ≠ x → (Al (loc A w S) W τ c ↔ Al (loc A w S) W σ c) := by
    intro c hc
    constructor
    · rintro ⟨u, v, h1, h2⟩
      exact ⟨u, v, (F2 u c h1).resolve_right fun h => hc h.1, h2⟩
    · rintro ⟨u, v, h1, h2⟩
      exact ⟨u, v, F1 u c h1, h2⟩
  have hlk : ∀ c d, s(c, d) ∈ σ.lnk → c ≠ x ∧ d ≠ x := fun c d h =>
    ⟨hne c (hI.lnk_ok c d h).1, hne d (hI.lnk_ok c d h).2.1⟩
  have hnb : ∀ c, nb (loc A w S) W τ c = nb (loc A w S) W σ c := by
    intro c
    ext d
    simp only [nb, Finset.mem_filter, tctr, tlnk, Finset.mem_insert]
    constructor
    · rintro ⟨h1, h2, h3⟩
      have hd := (hlk c d h2).2
      exact ⟨h1.resolve_left hd, h2, (hAl d hd).1 h3⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨Or.inr h1, h2, (hAl d (hlk c d h2).2).2 h3⟩
  have hnbx : nb (loc A w S) W σ x = ∅ := by
    refine Finset.eq_empty_of_forall_notMem fun d hd => ?_
    exact (hlk x d (Finset.mem_filter.1 hd).2.1).1 rfl
  have hlr : LR (loc A w S) W τ ⊆ LR (loc A w S) W σ := by
    rintro f ⟨d, h1, h2⟩
    rw [tref] at h2
    exact ⟨d, (hAl d (hne d (hI.ref_ok d f h2).1)).1 h1, h2⟩
  have hclx : τ.cl x = some x := by rw [tcl, ite_eq_left ⟨hcl, hxx⟩]
  have hrefx : σ.ref x = none := by
    by_contra h
    obtain ⟨f, hf⟩ := Option.ne_none_iff_exists'.1 h
    exact hxc (hI.ref_ok x f hf).1
  refine ⟨?_, ⟨x, hclx, ?_, Or.inr hrefx⟩, F1, tlnk, tref, trpl, tclr, ?_, hlr⟩
  swap
  · unfold Op; rw [hnb, hnbx]; simp
  swap
  · rw [tctr]; exact Finset.subset_insert _ _
  constructor
  · intro u c h
    rw [tctr]
    rcases F2 u c h with h | ⟨rfl, h⟩
    · obtain ⟨h1, h2, h3⟩ := hI.cl_mem u c h
      exact ⟨h1, Finset.mem_insert_of_mem h2, h3⟩
    · exact ⟨N_mem hx h, Finset.mem_insert_self _ _, h⟩
  · intro c hc
    rw [tctr] at hc
    rcases Finset.mem_insert.1 hc with rfl | hc
    · exact hclx
    · exact F1 _ _ (hI.ctr_cl c hc)
  · intro c hc
    rw [tctr] at hc
    rcases Finset.mem_insert.1 hc with rfl | hc
    · exact ⟨y, hxy, hwxy, hnl⟩
    · exact hI.ctr_init c hc
  · intro c hc v hv
    rw [tctr] at hc
    rcases Finset.mem_insert.1 hc with rfl | hc
    · obtain ⟨h1, h2⟩ := hLN v hv
      refine ⟨h1, ?_⟩
      rw [tcl]
      split_ifs with h
      · simp
      · exact fun h' => h ⟨h', h2⟩
    · obtain ⟨h1, h2⟩ := hI.ctr_ex c hc v hv
      obtain ⟨d, hd⟩ := Option.ne_none_iff_exists'.1 h2
      exact ⟨h1, by rw [F1 v d hd]; simp⟩
  · intro c hc c' hc' h
    rw [tctr] at hc hc'
    rcases Finset.mem_insert.1 hc with e | e <;> rcases Finset.mem_insert.1 hc' with e' | e'
    · rw [e, e']
    · rw [e] at h; exact absurd hcl (hI.ctr_ex c' e' _ (LN_symm hA hws _ _ h)).2
    · rw [e'] at h; exact absurd hcl (hI.ctr_ex c e _ h).2
    · exact hI.ctr_sep c e c' e' h
  · intro c f h
    rw [tref] at h
    obtain ⟨h1, h2, h3, h4⟩ := hI.ref_ok c f h
    exact ⟨by rw [tctr]; exact Finset.mem_insert_of_mem h1, h2, F1 _ _ h3, h4⟩
  · intro c h1 h2
    rw [tref] at h1
    obtain ⟨f, hf⟩ := Option.ne_none_iff_exists'.1 h1
    unfold Op
    rw [hnb]
    exact hI.ref_op c h1 ((hAl c (hne c (hI.ref_ok c f hf).1)).1 h2)
  · intro c h
    rw [hnb]
    by_cases hc : c = x
    · rw [hc, hnbx]; simp
    · exact hI.deg c ((hAl c hc).1 h)
  · refine hI.acyc.anti fun c d h => ?_
    have h2 : s(c, d) ∈ σ.lnk := tlnk ▸ h.2.1
    exact ⟨h.1, h2, (hAl c (hlk c d h2).1).1 h.2.2.1, (hAl d (hlk c d h2).2).1 h.2.2.2⟩
  · intro c d h
    rw [tlnk] at h
    obtain ⟨h1, h2, h3, h4⟩ := hI.lnk_ok c d h
    refine ⟨by rw [tctr]; exact Finset.mem_insert_of_mem h1,
      by rw [tctr]; exact Finset.mem_insert_of_mem h2, h3, fun u v hu hv => h4 u v ?_ ?_⟩
    · exact (F2 u c hu).resolve_right fun h => hne c h1 h.1
    · exact (F2 v d hv).resolve_right fun h => hne d h2 h.1
  · have e1 : (τ.lnk.filter fun e => ∃ c ∈ e, ¬ Al (loc A w S) W τ c) ⊆
        (σ.lnk.filter fun e => ∃ c ∈ e, ¬ Al (loc A w S) W σ c) := by
      intro e he
      obtain ⟨he, c, hce, hc⟩ := Finset.mem_filter.1 he
      rw [tlnk] at he
      obtain ⟨d, rfl⟩ := Sym2.mem_iff_exists.1 hce
      exact Finset.mem_filter.2 ⟨he, c, hce, fun h => hc ((hAl c (hlk c d he).1).2 h)⟩
    have e2 : (σ.ctr.filter fun c => ¬ Al (loc A w S) W σ c) ⊆
        (τ.ctr.filter fun c => ¬ Al (loc A w S) W τ c) := by
      intro c hc
      have hc := Finset.mem_filter.1 hc
      exact Finset.mem_filter.2 ⟨by rw [tctr]; exact Finset.mem_insert_of_mem hc.1,
        fun h => hc.2 ((hAl c (hne c hc.1)).1 h)⟩
    have := Finset.card_le_card e1
    have := Finset.card_le_card e2
    have := hI.lnk_dead
    omega
  · rw [tclr, tlnk]; exact hI.clr_card
  · rw [trpl]; exact hI.rpl_ok
  · rw [trpl]; exact hI.good.mono fun v hv => Or.inl (hlr hv)

/-! ### A reference is set -/

/-- Transition 2b: `y`, discovered from `x`, becomes the reference of the cluster of `x`. -/
theorem Inv.setR {W : ℝ} {σ : Sc V} {par : V → V} (hI : Inv A w S par W σ) {x y c : V}
    (hy : y ∈ S) (hpar : par y = x) (hxy : A x y) (hwxy : w x y = W) (hnl : ¬ LN A w W x y)
    (hcl : σ.cl x = some c) (hop : Op (loc A w S) W σ c)
    (hrep : ∀ y0, σ.ref c = some y0 → (∀ v, LN A w W y0 v → v ∈ S) ∧
      Good (LN A w W) (LR (loc A w S) W σ) (σ.rpl ++ [y0]) ∧ ¬ LN A w W y0 y)
    (hny : ∀ g ∈ σ.rpl, ¬ LN A w W g y) : Inv A w S par W (Constant.setR c y σ) where
  cl_mem := hI.cl_mem
  ctr_cl := hI.ctr_cl
  ctr_init := hI.ctr_init
  ctr_ex := hI.ctr_ex
  ctr_sep := hI.ctr_sep
  ref_ok d f h := by
    by_cases hd : d = c
    · subst hd
      have : f = y := by simpa [Constant.setR] using h.symm
      subst this
      rw [hpar]
      exact ⟨(hI.cl_mem x d hcl).2.1, hy, hcl, hxy, hwxy, hnl⟩
    · refine hI.ref_ok d f ?_
      simpa [Constant.setR, hd] using h
  ref_op d h1 h2 := by
    by_cases hd : d = c
    · subst hd; exact hop
    · refine hI.ref_op d ?_ h2
      simpa [Constant.setR, hd] using h1
  deg := hI.deg
  acyc := hI.acyc
  lnk_ok := hI.lnk_ok
  lnk_dead := hI.lnk_dead
  clr_card := hI.clr_card
  rpl_ok g hg := by
    rcases List.mem_append.1 hg with hg | hg
    · exact hI.rpl_ok g hg
    · have hg : σ.ref c = some g := by simpa using hg
      obtain ⟨-, -, -, h1, h2, h3⟩ := hI.ref_ok c g hg
      exact ⟨h1, h2, h3, (hrep g hg).1⟩
  good := by
    have hLR : ∀ v ∈ LR (loc A w S) W (Constant.setR c y σ), v ∈ LR (loc A w S) W σ ∨ v = y := by
      rintro v ⟨d, h1, h2⟩
      by_cases hd : d = c
      · subst hd; right; simpa [Constant.setR] using h2.symm
      · left; exact ⟨d, h1, by simpa [Constant.setR, hd] using h2⟩
    show Good _ _ (σ.rpl ++ (σ.ref c).toList)
    cases hr : σ.ref c with
    | none =>
      rw [Option.toList_none, List.append_nil]
      refine hI.good.mono fun v hv => (hLR v hv).imp_right ?_
      rintro rfl; exact hny
    | some y0 =>
      rw [Option.toList_some]
      obtain ⟨-, h2, h3⟩ := hrep y0 hr
      refine h2.mono fun v hv => (hLR v hv).imp_right ?_
      rintro rfl g hg
      rcases List.mem_append.1 hg with hg | hg
      · exact hny g hg
      · rw [List.mem_singleton] at hg; subst hg; exact h3

/-! ### Two cluster paths are joined -/

/-- Transition 3: a join. -/
theorem Inv.join {W : ℝ} {σ : Sc V} {par : V → V} (hA : ∀ a b, A a b → A b a)
    (hws : ∀ a b, w a b = w b a) (hI : Inv A w S par W σ) {c d a b : V}
    (hJ : Jn (loc A w S) W σ c d a b) : Inv A w S par W (Constant.join c d a b σ) := by
  obtain ⟨hc, hd, ha, hb, hab, hnr⟩ := hJ
  obtain ⟨c1, c2, c3, c4, c5, -⟩ := hI.ref_ok c a ha
  obtain ⟨d1, d2, d3, d4, d5, -⟩ := hI.ref_ok d b hb
  have hcd : c ≠ d := fun h => hnr (h ▸ SimpleGraph.Reachable.refl _)
  have href : ∀ e f, (Constant.join c d a b σ).ref e = some f → e ≠ c ∧ e ≠ d ∧ σ.ref e = some f := by
    intro e f h
    have h : Function.update (Function.update σ.ref c none) d none e = some f := h
    by_cases h1 : e = d
    · subst h1; simp at h
    · by_cases h2 : e = c
      · subst h2; simp [h1] at h
      · exact ⟨h2, h1, by simpa [h1, h2] using h⟩
  have hmem : ∀ e f, s(e, f) ∈ (Constant.join c d a b σ).lnk ↔
      s(e, f) = s(c, d) ∨ s(e, f) ∈ σ.lnk := fun e f => Finset.mem_insert
  -- neighbourhoods
  have hnb1 : ∀ e, e ≠ c → e ≠ d → nb (loc A w S) W (Constant.join c d a b σ) e =
      nb (loc A w S) W σ e := by
    intro e h1 h2
    refine Finset.filter_congr fun f _ => ?_
    rw [hmem]
    refine and_congr_left fun _ => or_iff_right fun h => ?_
    have := Sym2.mem_mk_left e f
    rw [h, Sym2.mem_iff] at this
    exact this.elim h1 h2
  have hnb2 : ∀ e e', (e = c ∧ e' = d ∨ e = d ∧ e' = c) →
      nb (loc A w S) W (Constant.join c d a b σ) e ⊆ insert e' (nb (loc A w S) W σ e) := by
    intro e e' he f hf
    obtain ⟨f1, f2, f3⟩ := Finset.mem_filter.1 hf
    rw [hmem] at f2
    rcases f2 with f2 | f2
    · refine Finset.mem_insert.2 (Or.inl ?_)
      rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [Sym2.eq_iff] at f2
        rcases f2 with ⟨-, h⟩ | ⟨h, -⟩
        · exact h
        · exact absurd h hcd
      · rw [Sym2.eq_iff] at f2
        rcases f2 with ⟨h, -⟩ | ⟨-, h⟩
        · exact absurd h.symm hcd
        · exact h
    · exact Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨f1, f2, f3⟩)
  constructor
  · exact hI.cl_mem
  · exact hI.ctr_cl
  · exact hI.ctr_init
  · exact hI.ctr_ex
  · exact hI.ctr_sep
  · intro e f h
    exact hI.ref_ok e f (href e f h).2.2
  · intro e h1 h2
    obtain ⟨f, hf⟩ := Option.ne_none_iff_exists'.1 h1
    obtain ⟨k1, k2, k3⟩ := href e f hf
    unfold Op
    rw [hnb1 e k1 k2]
    exact hI.ref_op e (by rw [k3]; simp) h2
  · intro e h
    by_cases h1 : e = c
    · have k := hI.ref_op c (by rw [ha]; simp) hc
      have := (Finset.card_le_card (hnb2 e d (Or.inl ⟨h1, rfl⟩))).trans (Finset.card_insert_le _ _)
      unfold Op at k
      rw [h1] at this ⊢
      omega
    · by_cases h2 : e = d
      · have k := hI.ref_op d (by rw [hb]; simp) hd
        have := (Finset.card_le_card (hnb2 e c (Or.inr ⟨h2, rfl⟩))).trans (Finset.card_insert_le _ _)
        unfold Op at k
        rw [h2] at this ⊢
        omega
      · rw [hnb1 e h1 h2]; exact hI.deg e h
  · refine ((SimpleGraph.isAcyclic_add_edge_iff_of_not_reachable c d hnr).2 hI.acyc).anti ?_
    intro e f h
    have h2 := (hmem e f).1 h.2.1
    rcases h2 with h2 | h2
    · right
      rw [SimpleGraph.edge_adj]
      exact ⟨by rw [Sym2.eq_iff] at h2; tauto, h.1⟩
    · left; exact ⟨h.1, h2, h.2.2⟩
  · have hnear : ∀ u v, σ.cl u = some c → σ.cl v = some d → (loc A w S).N u v (662 * W) := by
      intro u v hu hv
      have e1 := N_symm hA hws (hI.cl_mem u c hu).2.2
      have e2 := (hI.cl_mem _ c c3).2.2
      have e3 := N_edge (w := w) (hI.cl_mem _ c c3).1 c2 c4
      have e4 := N_symm hA hws (N_edge (w := w) (hI.cl_mem _ d d3).1 d2 d4)
      have e5 := N_symm hA hws (hI.cl_mem _ d d3).2.2
      have e6 := (hI.cl_mem v d hv).2.2
      rw [c5] at e3
      rw [d5] at e4
      exact N_mono (N_trans (N_trans (N_trans (N_trans (N_trans (N_trans e1 e2) e3) hab) e4) e5) e6)
        (by linarith)
    intro e f h
    rcases (hmem e f).1 h with h | h
    · rw [Sym2.eq_iff] at h
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨c1, d1, hcd, hnear⟩
      · exact ⟨d1, c1, hcd.symm, fun u v hu hv => N_symm hA hws (hnear v u hv hu)⟩
    · exact hI.lnk_ok e f h
  · have : ((Constant.join c d a b σ).lnk.filter
        fun e => ∃ c' ∈ e, ¬ Al (loc A w S) W (Constant.join c d a b σ) c') ⊆
        σ.lnk.filter fun e => ∃ c' ∈ e, ¬ Al (loc A w S) W σ c' := by
      intro e he
      obtain ⟨he, c', hce, hc'⟩ := Finset.mem_filter.1 he
      rcases Finset.mem_insert.1 he with rfl | he
      · rcases Sym2.mem_iff.1 hce with rfl | rfl
        · exact absurd hc hc'
        · exact absurd hd hc'
      · exact Finset.mem_filter.2 ⟨he, c', hce, hc'⟩
    exact (Finset.card_le_card this).trans hI.lnk_dead
  · have hnew : s(c, d) ∉ σ.lnk := fun h =>
      hnr (SimpleGraph.Adj.reachable (G := lg (loc A w S) W σ) ⟨hcd, h, hc, hd⟩)
    show (insert a (insert b σ.clr)).card ≤ 2 * (insert s(c, d) σ.lnk).card
    rw [Finset.card_insert_of_notMem hnew]
    have := Finset.card_insert_le a (insert b σ.clr)
    have := Finset.card_insert_le b σ.clr
    have := hI.clr_card
    omega
  · exact hI.rpl_ok
  · refine hI.good.mono fun v hv => ?_
    obtain ⟨e, h1, h2⟩ := hv
    exact Or.inl ⟨e, h1, (href e v h2).2.2⟩

/-! ### The while loop -/

/-- What later states of a scale keep. -/
structure Keeps (σ τ : Sc V) : Prop where
  cl : ∀ u c, σ.cl u = some c → τ.cl u = some c
  ctr : σ.ctr ⊆ τ.ctr
  lnk : σ.lnk ⊆ τ.lnk
  seen : ∀ y, (y ∈ σ.rpl ∨ y ∈ σ.clr ∨ ∃ c, σ.ref c = some y) →
    (y ∈ τ.rpl ∨ y ∈ τ.clr ∨ ∃ c, τ.ref c = some y)

/-- Reflexivity of `Keeps`: a state keeps itself. The cluster assignment, the centre set `ctr` and the link set `lnk` are unchanged, and every node seen in `σ` is seen in `σ` itself. -/
theorem Keeps.refl (σ : Sc V) : Keeps σ σ :=
  ⟨fun _ _ h => h, Finset.Subset.refl _, Finset.Subset.refl _, fun _ h => h⟩

/-- Transitivity of `Keeps`: if `h : Keeps σ τ` and `h' : Keeps τ υ`, then `Keeps σ υ`. The cluster assignments, the centre sets and the link sets compose by transitivity of implication and inclusion, and a node seen in `σ` is carried through `τ` to `υ` by `seen`. -/
theorem Keeps.trans {σ τ υ : Sc V} (h : Keeps σ τ) (h' : Keeps τ υ) : Keeps σ υ :=
  ⟨fun u c k => h'.cl u c (h.cl u c k), h.ctr.trans h'.ctr, h.lnk.trans h'.lnk,
    fun y k => h'.seen y (h.seen y k)⟩

/-- A join keeps the state: if `hJ : Jn L W σ c d a b`, then `Keeps σ (Constant.join c d a b σ)`. The join leaves `cl` and `ctr` unchanged and only adds `s(c, d)` to `lnk`; nodes previously in `rpl` stay there, nodes in `clr` stay there, and the references `a` and `b` of `c` and `d` are moved into `clr` when their references are cleared. -/
theorem Keeps.join {W : ℝ} {L : Loc V} {σ : Sc V} {c d a b : V} (hJ : Jn L W σ c d a b) :
    Keeps σ (Constant.join c d a b σ) := by
  refine ⟨fun _ _ h => h, Finset.Subset.refl _, Finset.subset_insert _ _, ?_⟩
  rintro y (h | h | ⟨e, h⟩)
  · exact Or.inl h
  · exact Or.inr (Or.inl (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h)))
  · by_cases h1 : e = d
    · subst h1
      rw [hJ.2.2.2.1] at h
      right; left
      rw [← Option.some.inj h]
      exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    · by_cases h2 : e = c
      · subst h2
        rw [hJ.2.2.1] at h
        right; left
        rw [← Option.some.inj h]
        exact Finset.mem_insert_self _ _
      · right; right
        exact ⟨e, by simpa [Constant.join, h1, h2] using h⟩

/-- The while loop ends, keeps the invariant and leaves no join. -/
theorem Inv.stab {W : ℝ} {σ : Sc V} {par : V → V} (hA : ∀ a b, A a b → A b a)
    (hws : ∀ a b, w a b = w b a) (hI : Inv A w S par W σ) :
    Inv A w S par W (Constant.stab (loc A w S) W σ) ∧
      Stb (loc A w S) W (Constant.stab (loc A w S) W σ) ∧
      Keeps σ (Constant.stab (loc A w S) W σ) := by
  have hex : ∀ (n : ℕ) (σ : Sc V), Inv A w S par W σ →
      (σ.ctr.filter fun c => σ.ref c ≠ none).card ≤ n →
      ∃ σ', Relation.ReflTransGen (JStep (loc A w S) W) σ σ' ∧ Stb (loc A w S) W σ' := by
    intro n
    induction n with
    | zero =>
      intro σ hI hn
      refine ⟨σ, Relation.ReflTransGen.refl, fun c d a b hJ => ?_⟩
      have h0 := Finset.card_eq_zero.1 (Nat.le_zero.1 hn)
      have : c ∈ σ.ctr.filter fun c => σ.ref c ≠ none :=
        Finset.mem_filter.2 ⟨(hI.ref_ok c a hJ.2.2.1).1, by rw [hJ.2.2.1]; simp⟩
      rw [h0] at this
      exact absurd this (Finset.notMem_empty _)
    | succ n ih =>
      intro σ hI hn
      by_cases hs : Stb (loc A w S) W σ
      · exact ⟨σ, Relation.ReflTransGen.refl, hs⟩
      · unfold Stb at hs
        push Not at hs
        obtain ⟨c, d, a, b, hJ⟩ := hs
        have hlt : ((Constant.join c d a b σ).ctr.filter
            fun e => (Constant.join c d a b σ).ref e ≠ none).card <
            (σ.ctr.filter fun c => σ.ref c ≠ none).card := by
          refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨fun e he => ?_, fun h => ?_⟩)
          · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 he
            refine Finset.mem_filter.2 ⟨h1, ?_⟩
            by_cases e1 : e = d
            · subst e1; simp [Constant.join] at h2
            · by_cases e2 : e = c
              · subst e2; simp [Constant.join, e1] at h2
              · simpa [Constant.join, e1, e2] using h2
          · have hm : d ∈ σ.ctr.filter fun c => σ.ref c ≠ none :=
              Finset.mem_filter.2 ⟨(hI.ref_ok d b hJ.2.2.2.1).1, by rw [hJ.2.2.2.1]; simp⟩
            rw [← h] at hm
            have := (Finset.mem_filter.1 hm).2
            simp [Constant.join] at this
        obtain ⟨σ', h1, h2⟩ := ih _ (hI.join hA hws hJ) (by omega)
        exact ⟨σ', Relation.ReflTransGen.head ⟨c, d, a, b, hJ, rfl⟩ h1, h2⟩
  have h := hex _ σ hI le_rfl
  have hdef : Constant.stab (loc A w S) W σ = Classical.choose h := dite_eq_left h
  rw [hdef]
  obtain ⟨h1, h2⟩ := Classical.choose_spec h
  clear hdef
  generalize Classical.choose h = τ at h1 h2 ⊢
  refine ⟨?_, h2, ?_⟩
  · clear h2
    induction h1 with
    | refl => exact hI
    | tail _ hs ih =>
      obtain ⟨c, d, a, b, hJ, rfl⟩ := hs
      exact ih.join hA hws hJ
  · clear h2
    induction h1 with
    | refl => exact Keeps.refl _
    | tail _ hs ih =>
      obtain ⟨c, d, a, b, hJ, rfl⟩ := hs
      exact ih.trans (Keeps.join hJ)

/-! ### One discovery -/

/-- Adjacency in the cluster-path graph gives membership in the living neighbourhood. If `hI : Inv A w S par W σ` and `h : (lg L W σ).Adj c d`, then `d ∈ nb L W σ c`: `h` supplies `s(c, d) ∈ σ.lnk` and `Al L W σ d`, and `hI.lnk_ok` supplies `d ∈ σ.ctr`. -/
theorem adj_of_card {W : ℝ} {L : Loc V} {σ : Sc V} {par : V → V} {S : Set V}
    (hI : Inv A w S par W σ) {c d : V} (h : (lg L W σ).Adj c d) : d ∈ nb L W σ c :=
  Finset.mem_filter.2 ⟨(hI.lnk_ok c d h.2.1).2.1, h.2.1, h.2.2.2⟩

/-- **One discovery at one scale**: the edge `(x, y)` was not dominated and, if it has the
weight of this scale, `x` was in an endpoint cluster or in none. -/
theorem Inv.disc (hA : ∀ a b, A a b → A b a) (hws : ∀ a b, w a b = w b a) (hw : ∀ a b, 0 ≤ w a b)
    {σ : ℤ → Sc V} {par : V → V} {i : ℤ} (hI : Inv A w S par (2 ^ i) (σ i))
    (hst : Stb (loc A w S) (2 ^ i) (σ i)) {x y : V} {r : ℝ} (hB : (loc A w S).B x y r)
    (hdom : ¬ Dom (loc A w S) x r)
    (hop : r = 2 ^ i → ∀ c, (σ i).cl x = some c → Op (loc A w S) (2 ^ i) (σ i) c) :
    Inv A w (insert y S) (Function.update par y x) (2 ^ i)
        (Constant.disc (loc A w (insert y S)) x y r σ i) ∧
      Stb (loc A w (insert y S)) (2 ^ i) (Constant.disc (loc A w (insert y S)) x y r σ i) ∧
      Keeps (σ i) (Constant.disc (loc A w (insert y S)) x y r σ i) ∧
      (r = 2 ^ i → y ∈ (Constant.disc (loc A w (insert y S)) x y r σ i).rpl ∨
        y ∈ (Constant.disc (loc A w (insert y S)) x y r σ i).clr ∨
        ∃ c, (Constant.disc (loc A w (insert y S)) x y r σ i).ref c = some y) := by
  obtain ⟨hx, hy, hxy, hwr⟩ := hB
  have hW : (0 : ℝ) < 2 ^ i := by positivity
  have hS : S ⊆ insert y S := Set.subset_insert _ _
  have hnotrpl : ∀ g ∈ (σ i).rpl, g ∈ S := fun g hg =>
    (hI.rpl_ok g hg).2.2.2 g ⟨0, by linarith, Nr.refl le_rfl⟩
  have hI1 : Inv A w (insert y S) (Function.update par y x) (2 ^ i) (σ i) := by
    have hu : ∀ z ∈ S, Function.update par y x z = par z := fun z hz =>
      Function.update_of_ne (fun h => hy (by rw [← h]; exact hz)) _ _
    exact hI.grow hS hu fun g hg => hu g (hnotrpl g hg)
  by_cases hr : r = 2 ^ i
  swap
  · have hd : Constant.disc (loc A w (insert y S)) x y r σ i =
        Constant.stab (loc A w (insert y S)) (2 ^ i) (σ i) := by
      unfold Constant.disc; rw [ite_eq_right hr]
    rw [hd]
    obtain ⟨h1, h2, h3⟩ := hI1.stab hA hws
    exact ⟨h1, h2, h3, fun h => absurd h hr⟩
  have hd : Constant.disc (loc A w (insert y S)) x y r σ i =
      Constant.stab (loc A w (insert y S)) (2 ^ i)
        (Constant.setR (((Constant.mkCl (loc A w (insert y S)) (2 ^ i) x (σ i)).cl x).getD x) y
          (Constant.mkCl (loc A w (insert y S)) (2 ^ i) x (σ i))) := by
    unfold Constant.disc; rw [ite_eq_left hr]
  have hop := hop hr
  rw [hr] at hdom hwr
  generalize (2 : ℝ) ^ i = W at *
  generalize σ i = ς at *
  -- light-close nodes of `x` are explored
  have hLx : ∀ v, LN A w W x v → v ∈ S ∧ (loc A w S).N x v (132 * W) := fun v hv =>
    LN_explored hw hx hdom (Nr.refl le_rfl) (by linarith) hv
  have hnl : ¬ LN A w W x y := fun h => hy (hLx y h).1
  obtain ⟨hI2, ⟨c, hc, hcop, hcold⟩, k1, k2, k3, k4, k5, k6, k7⟩ := hI1.mkCl hA hws hW (hS hx) hxy hwr
    hnl (fun v hv => ⟨hS (hLx v hv).1, N_sub hS (hLx v hv).2⟩)
    (fun c hc => (Finset.card_le_card (nb_grow hI hS c)).trans (hop c hc))
  rw [hc, Option.getD_some] at hd
  have hrep : ∀ y0, ς.ref c = some y0 → (∀ v, LN A w W y0 v → v ∈ S ∧ (loc A w S).N y0 v (132 * W)) ∧
      Good (LN A w W) (LR (loc A w S) W ς) (ς.rpl ++ [y0]) := by
    intro y0 hy0
    have hcx : ς.cl x = some c := hcold.resolve_right (by rw [hy0]; simp)
    obtain ⟨c1, c2, c3, c4, c5, -⟩ := hI.ref_ok c y0 hy0
    have hnear : (loc A w S).N x y0 (265 * W) := by
      have e1 := N_symm hA hws (hI.cl_mem x c hcx).2.2
      have e2 := (hI.cl_mem _ c c3).2.2
      have e3 := N_edge (w := w) (hI.cl_mem _ c c3).1 c2 c4
      rw [c5] at e3
      exact N_mono (N_trans (N_trans e1 e2) e3) (by linarith)
    have hL0 : ∀ v, LN A w W y0 v → v ∈ S ∧ (loc A w S).N y0 v (132 * W) := fun v hv =>
      LN_explored hw hx hdom hnear (by linarith) hv
    refine ⟨hL0, ?_⟩
    have hAlc : Al (loc A w S) W ς c := ⟨x, y, hcx, hx, hy, hxy, hwr⟩
    refine Good.append (X := LR (loc A w S) W ς) (show y0 ∈ LR (loc A w S) W ς from ⟨c, hAlc, hy0⟩) ?_ hI.good
    rintro v v' ⟨d, d1, d2⟩ ⟨d', d1', d2'⟩ hv hv' hC hC'
    have ho : ∀ e f, Al (loc A w S) W ς e → ς.ref e = some f →
        ∀ x y, (lg (loc A w S) W ς).Adj e x → (lg (loc A w S) W ς).Adj e y → x = y := by
      intro e f he hf x y hx hy
      exact Finset.card_le_one.1 (hI.ref_op e (by rw [hf]; simp) he) x (adj_of_card hI hx) y
        (adj_of_card hI hy)
    have hreach : ∀ e f, Al (loc A w S) W ς e → ς.ref e = some f → LN A w W y0 f →
        (lg (loc A w S) W ς).Reachable c e := by
      intro e f he hf hC
      by_contra hn
      exact hst c e y0 f ⟨hAlc, he, hy0, hf, (hL0 f hC).2, hn⟩
    have hdc : ∀ e f, ς.ref e = some f → f ≠ y0 → e ≠ c := by
      rintro e f hf hne rfl
      rw [hy0] at hf; exact hne (Option.some.inj hf).symm
    have : d = d' := by
      refine ends_unique (H := lg (loc A w S) W ς) ?_ (ho c y0 hAlc hy0) (ho d v d1 d2)
        (ho d' v' d1' d2') (hreach d v d1 d2 hC) (hreach d' v' d1' d2' hC') (hdc d v d2 hv)
        (hdc d' v' d2' hv')
      intro u p q s hp hq hs
      by_contra hcon
      push Not at hcon
      have h3 : ({p, q, s} : Finset V).card = 3 := Finset.card_eq_three.2
        ⟨p, q, s, hcon.1, hcon.2.1, hcon.2.2, rfl⟩
      have h4 : ({p, q, s} : Finset V) ⊆ nb (loc A w S) W ς u := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl
        · exact adj_of_card hI hp
        · exact adj_of_card hI hq
        · exact adj_of_card hI hs
      have := Finset.card_le_card h4
      have := hI.deg u hp.2.2.1
      omega
    subst this
    rw [d2] at d2'
    exact Option.some.inj d2'
  have hI3 := hI2.setR (x := x) (y := y) (Set.mem_insert _ _) (Function.update_self _ _ _) hxy hwr hnl hc hcop
    (fun y0 hy0 => by
      rw [k3] at hy0
      obtain ⟨h1, h2⟩ := hrep y0 hy0
      refine ⟨fun v hv => hS (h1 v hv).1, ?_, fun h => hy (h1 y h).1⟩
      rw [k4]
      refine h2.mono fun v hv => Or.inl ?_
      obtain ⟨e, e1, e2⟩ := k7 hv
      exact ⟨e, Al_grow hI hS e1, e2⟩)
    (fun g hg h => by rw [k4] at hg; exact hy ((hI.rpl_ok g hg).2.2.2 y h))
  obtain ⟨h1, h2, h3⟩ := hI3.stab hA hws
  rw [hd]
  have hk : Keeps ς (Constant.setR c y (Constant.mkCl (loc A w (insert y S)) W x ς)) := by
    refine ⟨k1, k6, k2 ▸ Finset.Subset.refl _, ?_⟩
    rintro z (hz | hz | ⟨e, he⟩)
    · exact Or.inl (List.mem_append_left _ (by rw [k4]; exact hz))
    · exact Or.inr (Or.inl (by show z ∈ (Constant.mkCl _ W x ς).clr; rw [k5]; exact hz))
    · by_cases hec : e = c
      · subst hec
        exact Or.inl (List.mem_append_right _ (by rw [k3, he]; simp))
      · refine Or.inr (Or.inr ⟨e, ?_⟩)
        show Function.update (Constant.mkCl _ W x ς).ref c (some y) e = some z
        rw [Function.update_of_ne hec, k3]; exact he
  exact ⟨h1, h2, hk.trans h3, fun _ => h3.seen y (Or.inr (Or.inr ⟨c, Function.update_self _ _ _⟩))⟩

end Invariant

end MobilityMatters.Survey.OnlineExploration.Constant

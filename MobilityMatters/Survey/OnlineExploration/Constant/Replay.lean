module

public import MobilityMatters.Survey.OnlineExploration.Constant.Traverse
public import Mathlib.Data.Int.Log

@[expose] public section

/-!
# The constant-competitive traversal as a machine (hub task #6286)

Algorithm 1 of [Baligacs2026Constant] (arXiv 2612.00170), p. 6, as a machine with an explicit
recursion stack, on graphs whose weights are `0` or powers of two; `α = 132`, `δ = 663`.

| source | Lean name | status |
|---|---|---|
| Algorithm 1 (`Traverse`), p. 6 | `step`, `mach` | DEFINED |
| Lemma 3 (what becomes eligible is near), p. 7 | `near_new` | PROVED |
| Lemma 4 (correctness), p. 8 | `exists_El`, `MI.step`, `machine_main` | PROVED |
| Observation 5 (cost at most `(2 δ + 2) w(P)`), p. 8 | `MI.cost` | PROVED |
| Lemma 6 with Lemma 8 and Theorem 9: `w(P) ≤ 7 · 8` times a tour | `MI.bound` | PROVED |

Edges of weight `0` are not contracted (the paper contracts them, p. 3): such an edge is never
dominated and always eligible, and it costs nothing.  The bound is against any walk from the start
through all nodes, so no minimum spanning tree occurs.
-/

namespace MobilityMatters.Survey.OnlineExploration.Constant

open Classical

/-! ## The machine -/

section Machine

variable {V : Type}

/-- **The state of the machine**: `stk` is the recursion stack of Algorithm 1 (the arguments `z` of the
open calls, the current one first, each with the weight of the edge that discovered it), `par y`
the node from which `y` was discovered, `sc` the clusters at every scale, and `pend` an edge that has
just been traversed and still has to be entered in the clusters. -/
structure St (V : Type) where
  stk : List (V × ℝ)
  par : V → V
  sc : ℤ → Sc V
  pend : Option (V × V × ℝ)

/-- The first state. -/
def St.init (s : V) : St V := ⟨[(s, 0)], fun v => v, fun _ => Sc.empty, none⟩

/-- The clusters after the pending edge has been entered. -/
noncomputable def proc (L : Loc V) (st : St V) : ℤ → Sc V :=
  match st.pend with
  | none => st.sc
  | some p => disc L p.1 p.2.1 p.2.2 st.sc

/-- `m = (x, y, r, l)`: the eligible edge `(x, y)` of weight `r` is near `z`, `l` leads to `x`. -/
def DW (L : Loc V) (σ : ℤ → Sc V) (z : V) (m : V × V × ℝ × List V) : Prop :=
  El L σ m.1 m.2.1 m.2.2.1 ∧ L.P z m.2.2.2 m.1 (663 * m.2.2.1)

/-- **One step of Algorithm 1**: traverse a near eligible edge, or go back to the previous call.
It returns the nodes to walk through and the new state. -/
noncomputable def step (L : Loc V) (st : St V) : List V × St V :=
  match st.stk with
  | [] => ([], st)
  | z :: t =>
    if h : ∃ m, DW L (proc L st) z.1 m then
      ((Classical.choose h).2.2.2 ++ [(Classical.choose h).2.1],
        ⟨((Classical.choose h).2.1, (Classical.choose h).2.2.1) :: z :: t,
          Function.update st.par (Classical.choose h).2.1 (Classical.choose h).1, proc L st,
          some ((Classical.choose h).1, (Classical.choose h).2.1, (Classical.choose h).2.2.1)⟩)
    else
      match t with
      | [] => ([], ⟨[z], st.par, proc L st, none⟩)
      | z' :: t' =>
        if h : ∃ l, L.P z.1 l z'.1 (664 * z.2) then
          (Classical.choose h, ⟨z' :: t', st.par, proc L st, none⟩)
        else ([], ⟨z :: z' :: t', st.par, proc L st, none⟩)

/-- The walk and the state after `k` steps; `F h` is what the agent sees after the walk `h`. -/
noncomputable def mach (F : List V → Loc V) (s : V) : ℕ → List V × St V
  | 0 => ([s], St.init s)
  | k + 1 => ((mach F s k).1 ++ (step (F (mach F s k).1) (mach F s k).2).1,
      (step (F (mach F s k).1) (mach F s k).2).2)

/-- The walk after `j` steps is a prefix of the walk after `k` steps when `j ≤ k`.
`F` gives the local picture seen after each walk and `s` is the start node; each further
step only appends nodes to the walk produced so far. -/
theorem mach_prefix (F : List V → Loc V) (s : V) {j k : ℕ} (h : j ≤ k) :
    (mach F s j).1 <+: (mach F s k).1 := by
  induction k, h using Nat.le_induction with
  | base => exact List.prefix_refl _
  | succ k _ ih => exact ih.trans (List.prefix_append _ _)

/-- If `F` and `F'` agree on the walk `(mach F s j).1` for every `j < k`, then they produce
the same walk and state after `k` steps from `s`. The hypothesis only concerns the walks
along the trajectory of `F`, not all lists. -/
theorem mach_congr {F F' : List V → Loc V} {s : V} : ∀ {k : ℕ},
    (∀ j < k, F (mach F s j).1 = F' (mach F s j).1) → mach F' s k = mach F s k
  | 0, _ => rfl
  | k + 1, h => by
    have ih := mach_congr (k := k) fun j hj => h j (Nat.lt_succ_of_lt hj)
    simp only [mach, ih, h k (Nat.lt_succ_self k)]

/-- The stack: each node can be left for the one below it. -/
def StkOk (L : Loc V) (s : V) : List (V × ℝ) → Prop
  | [] => False
  | [z] => z.1 = s ∧ z.2 = 0
  | z :: z' :: t => L.N z.1 z'.1 (664 * z.2) ∧ StkOk L s (z' :: t)

variable (A : V → V → Prop) (w : V → V → ℝ)

/-- **The invariant of the machine** after the walk `h`. -/
structure MI (X : Finset V) (s : V) (h : List V) (st : St V) : Prop where
  inv : ∀ i : ℤ, Inv A w {a | a ∈ h} st.par (2 ^ i) (proc (loc A w {a | a ∈ h}) st i)
  stb : ∀ i : ℤ, Stb (loc A w {a | a ∈ h}) (2 ^ i) (proc (loc A w {a | a ∈ h}) st i)
  seen : ∀ y ∈ h, y = s ∨ (A (st.par y) y ∧ (w (st.par y) y = 0 ∨ ∃ i : ℤ, w (st.par y) y = 2 ^ i ∧
    (y ∈ (proc (loc A w {a | a ∈ h}) st i).rpl ∨ y ∈ (proc (loc A w {a | a ∈ h}) st i).clr ∨
      ∃ c, (proc (loc A w {a | a ∈ h}) st i).ref c = some y)))
  stk : StkOk (loc A w {a | a ∈ h}) s st.stk
  near : ∀ x y r, El (loc A w {a | a ∈ h}) (proc (loc A w {a | a ∈ h}) st) x y r →
    ∃ z ∈ st.stk, (loc A w {a | a ∈ h}).N z.1 x (663 * r)
  cost : ∃ t z c, h = s :: t ∧ st.stk.head? = some z ∧ Pth A w s t z.1 c ∧
    c + 664 * (st.stk.map Prod.snd).sum ≤ 1328 * ∑ y ∈ h.toFinset.erase s, w (st.par y) y
  sub : ∀ a ∈ h, a ∈ X

variable {A w}

/-- The endpoint `v` of a walk `Pth R c u l v r` — a walk along `R` from `u` through the
intermediate nodes `l` within budget `r` — lies in `u :: l`: it is `u` when `l` is empty,
and otherwise the last node of the walk. -/
theorem Pth.last_mem {R : V → V → Prop} {c : V → V → ℝ} : ∀ {l : List V} {u v : V} {r : ℝ},
    Pth R c u l v r → v ∈ u :: l
  | [], _, _, _, h => by rw [h.1]; exact List.mem_cons_self
  | _ :: _, _, _, _, h => List.mem_cons_of_mem _ (Pth.last_mem h.2)

/-- A valid recursion stack remains valid when the explored set grows: if `S ⊆ S'` and
`l` satisfies `StkOk (loc A w S) s l`, then it also satisfies `StkOk (loc A w S') s l`.
The stack `l`, start `s`, adjacency `A` and weights `w` are unchanged; only the explored
set in `loc` is enlarged. -/
theorem StkOk.sub {S S' : Set V} (hS : S ⊆ S') {s : V} : ∀ {l : List (V × ℝ)},
    StkOk (loc A w S) s l → StkOk (loc A w S') s l
  | [], h => h
  | [_], h => h
  | _ :: _ :: _, h => ⟨N_sub hS h.1, StkOk.sub hS h.2⟩

/-- Integer powers of `2` as a real number determine the exponent: `(2 : ℝ) ^ i = 2 ^ j`
implies `i = j`, since the base `2` exceeds `1`. -/
theorem zpow_inj {i j : ℤ} (h : (2 : ℝ) ^ i = 2 ^ j) : i = j :=
  (zpow_right_strictMono₀ (by norm_num : (1 : ℝ) < 2)).injective h

/-- The first state satisfies the invariant. -/
theorem MI.init (hw : ∀ a b, 0 ≤ w a b) {X : Finset V} {s : V} (hs : s ∈ X) : MI A w X s [s] (St.init s) where
  inv i := by
    have hnA : ∀ c, ¬ Al (loc A w {a | a ∈ [s]}) (2 ^ i) (Sc.empty : Sc V) c := by
      rintro c ⟨u, v, h, -⟩; exact absurd h (by simp [Sc.empty])
    show Inv A w _ _ _ Sc.empty
    constructor
    · intro u c h; exact absurd h (by simp [Sc.empty])
    · intro c h; exact absurd h (Finset.notMem_empty c)
    · intro c h; exact absurd h (Finset.notMem_empty c)
    · intro c h; exact absurd h (Finset.notMem_empty c)
    · intro c h; exact absurd h (Finset.notMem_empty c)
    · intro c y h; exact absurd h (by simp [Sc.empty])
    · intro c _ h; exact absurd h (hnA c)
    · intro c h; exact absurd h (hnA c)
    · refine SimpleGraph.isAcyclic_bot.anti fun c d h => ?_
      exact absurd h.2.2.1 (hnA c)
    · intro c d h; exact absurd h (Finset.notMem_empty _)
    · simp [Sc.empty]
    · simp [Sc.empty]
    · intro y h; exact absurd h List.not_mem_nil
    · trivial
  stb i := by
    rintro c d a b ⟨-, -, h, -⟩
    exact absurd h (by simp [proc, St.init, Sc.empty])
  seen y hy := Or.inl (List.mem_singleton.1 hy)
  stk := ⟨rfl, rfl⟩
  near x y r h := by
    obtain ⟨⟨hx, -, -, hr⟩, -, -⟩ := h
    have hx : x = s := List.mem_singleton.1 hx
    refine ⟨(s, 0), List.mem_cons_self, ?_⟩
    rw [hx]
    exact Nr.refl (by have := hw x y; rw [hr] at this; linarith)
  cost := ⟨[], (s, 0), 0, rfl, rfl, ⟨rfl, le_rfl⟩, by simp [St.init]⟩
  sub a ha := by rw [List.mem_singleton.1 ha]; exact hs

/-- **What becomes eligible is near** ([Baligacs2026Constant] Lemma 3, p. 7): after the discovery of
`y`, an eligible edge was eligible before or starts within `663` times its weight of `y`. -/
theorem near_new (hA : ∀ a b, A a b → A b a) (hws : ∀ a b, w a b = w b a) (hw : ∀ a b, 0 ≤ w a b)
    {S : Set V} {par : V → V} {σ σ' : ℤ → Sc V} (hI : ∀ i : ℤ, Inv A w S par (2 ^ i) (σ i))
    (hk : ∀ i, Keeps (σ i) (σ' i)) {y x' y' : V} {r' : ℝ}
    (hE : El (loc A w (insert y S)) σ' x' y' r') :
    El (loc A w S) σ x' y' r' ∨ (loc A w (insert y S)).N y x' (663 * r') := by
  obtain ⟨⟨hx', hy', hxy', hr'⟩, hdom', hthird⟩ := hE
  have hr0 : 0 ≤ r' := hr' ▸ hw x' y'
  have hS : S ⊆ insert y S := Set.subset_insert _ _
  rcases Set.mem_insert_iff.1 hx' with rfl | hxS
  · exact Or.inr (Nr.refl (by linarith))
  have hyS : y' ∉ S := fun h => hy' (hS h)
  have hB : (loc A w S).B x' y' r' := ⟨hxS, hyS, hxy', hr'⟩
  -- a boundary edge that is gone led to `y`
  have hgone : ∀ u v ρ, (loc A w S).B u v ρ → ¬ (loc A w (insert y S)).B u v ρ → v = y := by
    rintro u v ρ ⟨h1, h2, h3, h4⟩ hn
    by_contra hne
    exact hn ⟨hS h1, fun h => (Set.mem_insert_iff.1 h).elim hne h2, h3, h4⟩
  have hback : ∀ u ρ, u ∈ S → A u y → w u y = ρ → (loc A w (insert y S)).N y u ρ := by
    intro u ρ hu huy hρ
    have := N_symm hA hws (N_edge (w := w) (hS hu) (Set.mem_insert y S) huy)
    rwa [hρ] at this
  by_cases hd : Dom (loc A w S) x' r'
  · right
    obtain ⟨u, v, ρ, h1, h2, h3⟩ := hd
    have hv : v = y := hgone u v ρ h1 fun h => hdom' ⟨u, v, ρ, h, h2, N_sub hS h3⟩
    subst hv
    have := N_trans (hback u ρ h1.1 h1.2.2.1 h1.2.2.2) (N_symm hA hws (N_sub hS h3))
    exact N_mono this (by linarith)
  rcases hthird with h0 | ⟨i, hi, hop⟩
  · exact Or.inl ⟨hB, hd, Or.inl h0⟩
  by_cases hold : ∀ c, (σ i).cl x' = some c → Op (loc A w S) (2 ^ i) (σ i) c
  · exact Or.inl ⟨hB, hd, Or.inr ⟨i, hi, hold⟩⟩
  right
  push Not at hold
  obtain ⟨c, hc, hnop⟩ := hold
  have hop' := hop c ((hk i).cl _ _ hc)
  have hnsub : ¬ nb (loc A w S) (2 ^ i) (σ i) c ⊆ nb (loc A w (insert y S)) (2 ^ i) (σ' i) c :=
    fun h => hnop ((Finset.card_le_card h).trans hop')
  obtain ⟨d, hd1, hd2⟩ := Finset.not_subset.1 hnsub
  obtain ⟨m1, m2, u, v, m3, m4⟩ := Finset.mem_filter.1 hd1
  have hv : v = y := hgone u v _ m4 fun h => hd2 (Finset.mem_filter.2
    ⟨(hk i).ctr m1, (hk i).lnk m2, u, v, (hk i).cl _ _ m3, h⟩)
  subst hv
  have h1 := ((hI i).lnk_ok c d m2).2.2.2 x' u hc m3
  have := N_trans (hback u _ m4.1 m4.2.2.1 m4.2.2.2) (N_symm hA hws (N_sub hS h1))
  exact N_mono this (by rw [hi]; linarith)

/-- **Step 1**: a near eligible edge is traversed. -/
theorem MI.go (hA : ∀ a b, A a b → A b a) (hws : ∀ a b, w a b = w b a) (hw : ∀ a b, 0 ≤ w a b)
    {X : Finset V} (hX : ∀ a b, A a b → a ∈ X ∧ b ∈ X) {s : V} {h : List V} {st : St V}
    (hM : MI A w X s h st) {z : V × ℝ} {T : List (V × ℝ)} (hst : st.stk = z :: T) {x y : V} {r : ℝ}
    {l : List V} (hE : El (loc A w {a | a ∈ h}) (proc (loc A w {a | a ∈ h}) st) x y r)
    (hl : (loc A w {a | a ∈ h}).P z.1 l x (663 * r)) :
    MI A w X s (h ++ (l ++ [y])) ⟨(y, r) :: z :: T, Function.update st.par y x,
      proc (loc A w {a | a ∈ h}) st, some (x, y, r)⟩ := by
  set S : Set V := {a | a ∈ h} with hSdef
  set σ := proc (loc A w S) st with hσ
  have hS' : {a | a ∈ h ++ (l ++ [y])} = insert y S := by
    ext a
    simp only [Set.mem_ofPred_eq, List.mem_append, List.mem_singleton, Set.mem_insert_iff]
    constructor
    · rintro (h1 | h1 | h1)
      · exact Or.inr h1
      · exact Or.inr (P_mem (l := l) hl a h1)
      · exact Or.inl h1
    · rintro (h1 | h1)
      · exact Or.inr (Or.inr h1)
      · exact Or.inl h1
  obtain ⟨hB, hdom, hthird⟩ := hE
  obtain ⟨hx, hy, hxy, hwr⟩ := id hB
  have hr0 : 0 ≤ r := hwr ▸ hw x y
  have hD : ∀ i : ℤ, _ := fun i => (hM.inv i).disc hA hws hw (hM.stb i) hB hdom fun hri c hc => by
    rcases hthird with h0 | ⟨j, hj, hop⟩
    · have : (0 : ℝ) < 2 ^ i := by positivity
      linarith
    · have : i = j := zpow_inj (hri.symm.trans hj)
      subst this
      exact hop c hc
  have hne : ∀ a ∈ h, a ≠ y := fun a ha e => hy (by rw [← e]; exact ha)
  obtain ⟨t, z0, c, e1, e2, e3, e4⟩ := hM.cost
  have hz0 : z0 = z := by rw [hst] at e2; exact (Option.some.inj e2).symm
  subst hz0
  have hsh : s ∈ h := by rw [e1]; exact List.mem_cons_self
  have hzS : z0.1 ∈ S := by show z0.1 ∈ h; rw [e1]; exact e3.last_mem
  constructor
  · intro i; rw [hS']; exact (hD i).1
  · intro i; rw [hS']; exact (hD i).2.1
  · intro a ha
    rw [hS']
    have ha : a ∈ insert y S := hS' ▸ ha
    rcases Set.mem_insert_iff.1 ha with rfl | ha
    · right
      simp only [Function.update_self]
      refine ⟨hxy, ?_⟩
      rw [hwr]
      rcases hthird with h0 | ⟨j, hj, -⟩
      · exact Or.inl h0
      · exact Or.inr ⟨j, hj, (hD j).2.2.2 hj⟩
    · rcases hM.seen a ha with h1 | ⟨h1, h2⟩
      · exact Or.inl h1
      · right
        simp only [Function.update_of_ne (hne a ha)]
        refine ⟨h1, h2.imp_right ?_⟩
        rintro ⟨i, hi, h3⟩
        exact ⟨i, hi, (hD i).2.2.1.seen a h3⟩
  · rw [hS']
    refine ⟨?_, ?_⟩
    · have h1 := N_symm hA hws (N_edge (w := w) (S := insert y S) (Or.inr hx) (Or.inl rfl) hxy)
      rw [hwr] at h1
      have h2 : (loc A w (insert y S)).N x z0.1 (663 * r) :=
        N_symm hA hws (N_sub (Set.subset_insert _ _) ⟨l, hl⟩)
      exact N_mono (N_trans h1 h2) (by linarith)
    · have := hM.stk
      rw [hst] at this
      exact this.sub (Set.subset_insert _ _)
  · intro x' y' r' hE'
    rw [hS'] at hE' ⊢
    rcases near_new hA hws hw hM.inv (fun i => (hD i).2.2.1) hE' with h1 | h1
    · obtain ⟨z', h2, h3⟩ := hM.near x' y' r' h1
      rw [hst] at h2
      exact ⟨z', List.mem_cons_of_mem _ h2, N_sub (Set.subset_insert _ _) h3⟩
    · exact ⟨(y, r), List.mem_cons_self, h1⟩
  · have hP : Pth A w z0.1 l x (663 * r) :=
      Pth.imp (R := Ex A S) (fun a b h => ⟨h.2.2, le_rfl⟩) hl
    have hP2 : Pth A w x [y] y r := ⟨hxy, rfl, by rw [hwr]; linarith⟩
    refine ⟨t ++ (l ++ [y]), (y, r), c + (663 * r + r), by rw [e1]; rfl, rfl,
      e3.append (hP.append hP2), ?_⟩
    have hf : (h ++ (l ++ [y])).toFinset.erase s = insert y (h.toFinset.erase s) := by
      ext a
      have := Set.ext_iff.1 hS' a
      simp only [Set.mem_ofPred_eq, Set.mem_insert_iff] at this
      rw [Finset.mem_erase, List.mem_toFinset, this, Finset.mem_insert, Finset.mem_erase,
        List.mem_toFinset]
      constructor
      · rintro ⟨h1, h2 | h2⟩
        · exact Or.inl h2
        · exact Or.inr ⟨h1, h2⟩
      · rintro (h1 | ⟨h1, h2⟩)
        · exact ⟨fun h => hne s hsh (h ▸ h1), Or.inl h1⟩
        · exact ⟨h1, Or.inr h2⟩
    have hnot : y ∉ h.toFinset.erase s := fun h1 =>
      hy (List.mem_toFinset.1 (Finset.mem_erase.1 h1).2)
    have hsum : ∑ a ∈ h.toFinset.erase s, w (Function.update st.par y x a) a =
        ∑ a ∈ h.toFinset.erase s, w (st.par a) a := by
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [Function.update_of_ne (hne a (List.mem_toFinset.1 (Finset.mem_erase.1 ha).2))]
    rw [hf, Finset.sum_insert hnot]
    show _ ≤ 1328 * (w (Function.update st.par y x y) y +
      ∑ a ∈ h.toFinset.erase s, w (Function.update st.par y x a) a)
    rw [hsum, Function.update_self, hwr]
    rw [hst] at e4
    simp only [List.map_cons, List.sum_cons] at e4 ⊢
    linarith
  · intro a ha
    have ha : a ∈ insert y S := hS' ▸ ha
    rcases Set.mem_insert_iff.1 ha with rfl | ha
    · exact (hX _ _ hxy).2
    · exact hM.sub a ha

/-- **Step 2**: no eligible edge is near; the call ends and the agent goes back. -/
theorem MI.back {X : Finset V} {s : V} {h : List V} {st : St V}
    (hM : MI A w X s h st) {z z' : V × ℝ} {T : List (V × ℝ)} (hst : st.stk = z :: z' :: T)
    (hno : ¬ ∃ m, DW (loc A w {a | a ∈ h}) (proc (loc A w {a | a ∈ h}) st) z.1 m)
    {l : List V} (hl : (loc A w {a | a ∈ h}).P z.1 l z'.1 (664 * z.2)) :
    MI A w X s (h ++ l) ⟨z' :: T, st.par, proc (loc A w {a | a ∈ h}) st, none⟩ := by
  set S : Set V := {a | a ∈ h} with hSdef
  have hS' : {a | a ∈ h ++ l} = S := by
    ext a
    simp only [Set.mem_ofPred_eq, List.mem_append]
    exact ⟨fun h1 => h1.elim id fun h1 => P_mem (l := l) hl a h1, Or.inl⟩
  constructor
  · intro i; rw [hS']; exact hM.inv i
  · intro i; rw [hS']; exact hM.stb i
  · intro a ha
    rw [hS']
    exact hM.seen a (show a ∈ S from hS' ▸ ha)
  · rw [hS']
    have := hM.stk
    rw [hst] at this
    exact this.2
  · intro x y r hE
    rw [hS'] at hE ⊢
    obtain ⟨z0, h1, h2⟩ := hM.near x y r hE
    rw [hst] at h1
    rcases List.mem_cons.1 h1 with rfl | h1
    · obtain ⟨l', hl'⟩ := h2
      exact absurd ⟨(x, y, r, l'), hE, hl'⟩ hno
    · exact ⟨z0, h1, h2⟩
  · obtain ⟨t, z0, c, e1, e2, e3, e4⟩ := hM.cost
    have hz0 : z0 = z := by rw [hst] at e2; exact (Option.some.inj e2).symm
    subst hz0
    have hP : Pth A w z0.1 l z'.1 (664 * z0.2) :=
      Pth.imp (R := Ex A S) (fun a b h => ⟨h.2.2, le_rfl⟩) hl
    refine ⟨t ++ l, z', c + 664 * z0.2, by rw [e1]; rfl, rfl, e3.append hP, ?_⟩
    have hf : (h ++ l).toFinset = h.toFinset := by
      ext a
      rw [List.mem_toFinset, List.mem_toFinset]
      exact Set.ext_iff.1 hS' a
    rw [hf]
    rw [hst] at e4
    simp only [List.map_cons, List.sum_cons] at e4 ⊢
    linarith
  · intro a ha
    exact hM.sub a (show a ∈ S from hS' ▸ ha)

/-- **Some edge is eligible while a boundary edge exists** ([Baligacs2026Constant] Lemma 4, p. 8). -/
theorem exists_El {X : Finset V} (hX : ∀ a b, A a b → a ∈ X ∧ b ∈ X)
    (hr : ∀ a b, A a b → w a b = 0 ∨ ∃ i : ℤ, w a b = 2 ^ i) {S : Set V} {par : V → V}
    {σ : ℤ → Sc V} (hI : ∀ i : ℤ, Inv A w S par (2 ^ i) (σ i)) {a b : V} (ha : a ∈ S) (hb : b ∉ S)
    (hab : A a b) : ∃ x y r, El (loc A w S) σ x y r := by
  set T := (X ×ˢ X).filter fun p => p.1 ∈ S ∧ p.2 ∉ S ∧ A p.1 p.2 with hT
  obtain ⟨⟨x, y⟩, hxy, hmin⟩ := Finset.exists_min_image T (fun p => w p.1 p.2)
    ⟨(a, b), Finset.mem_filter.2 ⟨Finset.mem_product.2 (hX _ _ hab), ha, hb, hab⟩⟩
  obtain ⟨-, h1, h2, h3⟩ := Finset.mem_filter.1 hxy
  have hdom : ∀ u, ¬ Dom (loc A w S) u (w x y) := by
    rintro u ⟨u', v', ρ, ⟨k1, k2, k3, k4⟩, k5, -⟩
    have := hmin (u', v') (Finset.mem_filter.2 ⟨Finset.mem_product.2 (hX _ _ k3), k1, k2, k3⟩)
    simp only at this
    linarith
  rcases hr x y h3 with h0 | ⟨i, hi⟩
  · exact ⟨x, y, _, ⟨h1, h2, h3, rfl⟩, hdom x, Or.inl h0⟩
  cases hc : (σ i).cl x with
  | none =>
    exact ⟨x, y, _, ⟨h1, h2, h3, rfl⟩, hdom x, Or.inr ⟨i, hi, fun c h => by rw [hc] at h; cases h⟩⟩
  | some c =>
    have hAl : Al (loc A w S) (2 ^ i) (σ i) c := ⟨x, y, hc, h1, h2, h3, hi⟩
    obtain ⟨d, hd, hdeg⟩ := exists_end (hI i).acyc
      ((σ i).ctr.filter fun c => Al (loc A w S) (2 ^ i) (σ i) c)
      (fun e f h => Finset.mem_filter.2 ⟨((hI i).lnk_ok e f h.2.1).1, h.2.2.1⟩)
      (Finset.mem_filter.2 ⟨((hI i).cl_mem x c hc).2.1, hAl⟩)
    obtain ⟨hd1, u, v, hu, hB⟩ := Finset.mem_filter.1 hd
    refine ⟨u, v, 2 ^ i, hB, hi ▸ hdom u, Or.inr ⟨i, rfl, fun c' hc' => ?_⟩⟩
    rw [hu] at hc'
    cases hc'
    refine Finset.card_le_one.2 fun e he f hf => ?_
    have adj : ∀ e ∈ nb (loc A w S) (2 ^ i) (σ i) d, (lg (loc A w S) (2 ^ i) (σ i)).Adj d e := by
      intro e he
      obtain ⟨-, m2, m3⟩ := Finset.mem_filter.1 he
      exact ⟨((hI i).lnk_ok d e m2).2.2.1, m2, ⟨u, v, hu, hB⟩, m3⟩
    exact hdeg e f (adj e he) (adj f hf)

/-- The measure that every step lowers. -/
noncomputable def meas (X : Finset V) (h : List V) (st : St V) : ℕ :=
  2 * (X \ h.toFinset).card + st.stk.length

/-- **One step**: the machine goes on with a smaller measure, or it has explored everything and
stands at the start. -/
theorem MI.step (hA : ∀ a b, A a b → A b a) (hws : ∀ a b, w a b = w b a) (hw : ∀ a b, 0 ≤ w a b)
    {X : Finset V} (hX : ∀ a b, A a b → a ∈ X ∧ b ∈ X)
    (hr : ∀ a b, A a b → w a b = 0 ∨ ∃ i : ℤ, w a b = 2 ^ i) {s : V}
    (hconn : ∀ S : Set V, s ∈ S → (∀ a b, a ∈ S → A a b → b ∈ S) → ∀ x ∈ X, x ∈ S)
    {h : List V} {st : St V} (hM : MI A w X s h st) :
    (MI A w X s (h ++ (step (loc A w {a | a ∈ h}) st).1) (step (loc A w {a | a ∈ h}) st).2 ∧
      meas X (h ++ (step (loc A w {a | a ∈ h}) st).1) (step (loc A w {a | a ∈ h}) st).2 <
        meas X h st) ∨
    ((∀ x ∈ X, x ∈ h) ∧ ∃ t c, h = s :: t ∧ Pth A w s t s c ∧
      c ≤ 1328 * ∑ y ∈ h.toFinset.erase s, w (st.par y) y) := by
  cases hstk : st.stk with
  | nil => have := hM.stk; rw [hstk] at this; exact this.elim
  | cons z T =>
  by_cases hex : ∃ m, DW (loc A w {a | a ∈ h}) (proc (loc A w {a | a ∈ h}) st) z.1 m
  · left
    have hs : Constant.step (loc A w {a | a ∈ h}) st =
        ((Classical.choose hex).2.2.2 ++ [(Classical.choose hex).2.1],
        ⟨((Classical.choose hex).2.1, (Classical.choose hex).2.2.1) :: z :: T,
          Function.update st.par (Classical.choose hex).2.1 (Classical.choose hex).1,
          proc (loc A w {a | a ∈ h}) st,
          some ((Classical.choose hex).1, (Classical.choose hex).2.1,
            (Classical.choose hex).2.2.1)⟩) := by
      unfold Constant.step
      rw [hstk]
      exact dite_eq_left hex
    rw [hs]
    have hm := Classical.choose_spec hex
    generalize Classical.choose hex = m at hm ⊢
    obtain ⟨x, y, r, l⟩ := m
    refine ⟨hM.go hA hws hw hX hstk hm.1 hm.2, ?_⟩
    obtain ⟨⟨h1, h2, h3, -⟩, -, -⟩ := hm.1
    have hlt : (X \ (h ++ (l ++ [y])).toFinset).card < (X \ h.toFinset).card := by
      refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨fun a ha => ?_, fun he => ?_⟩)
      · obtain ⟨k1, k2⟩ := Finset.mem_sdiff.1 ha
        exact Finset.mem_sdiff.2 ⟨k1, fun k => k2 (List.mem_toFinset.2
          (List.mem_append_left _ (List.mem_toFinset.1 k)))⟩
      · have : y ∈ X \ h.toFinset :=
          Finset.mem_sdiff.2 ⟨(hX _ _ h3).2, fun k => h2 (List.mem_toFinset.1 k)⟩
        rw [← he] at this
        exact (Finset.mem_sdiff.1 this).2 (List.mem_toFinset.2 (by simp))
    simp only [meas, hstk, List.length_cons]
    omega
  · cases T with
    | nil =>
      right
      have hnoEl : ¬ ∃ x y r, El (loc A w {a | a ∈ h}) (proc (loc A w {a | a ∈ h}) st) x y r := by
        rintro ⟨x, y, r, hE⟩
        obtain ⟨z0, h1, l, h2⟩ := hM.near x y r hE
        rw [hstk, List.mem_singleton] at h1
        subst h1
        exact hex ⟨(x, y, r, l), hE, h2⟩
      obtain ⟨t, z0, c, e1, e2, e3, e4⟩ := hM.cost
      have hz0 : z0 = z := by rw [hstk] at e2; exact (Option.some.inj e2).symm
      subst hz0
      have hstk' := hM.stk
      rw [hstk] at hstk'
      obtain ⟨hz1, hz2⟩ : z0.1 = s ∧ z0.2 = 0 := hstk'
      refine ⟨hconn {a | a ∈ h} (by show s ∈ h; rw [e1]; exact List.mem_cons_self) ?_, t, c, e1,
        by rw [hz1] at e3; exact e3, ?_⟩
      · intro a b ha hab
        by_contra hb
        exact hnoEl (exists_El hX hr hM.inv ha hb hab)
      · rw [hstk] at e4
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hz2] at e4
        linarith
    | cons z' T =>
      left
      have hst := hM.stk
      rw [hstk] at hst
      have hl : ∃ l, (loc A w {a | a ∈ h}).P z.1 l z'.1 (664 * z.2) := hst.1
      have hs : Constant.step (loc A w {a | a ∈ h}) st = (Classical.choose hl,
          ⟨z' :: T, st.par, proc (loc A w {a | a ∈ h}) st, none⟩) := by
        unfold Constant.step
        rw [hstk]
        exact (dite_eq_right hex).trans (dite_eq_left hl)
      rw [hs]
      have hm := Classical.choose_spec hl
      generalize Classical.choose hl = l at hm ⊢
      refine ⟨hM.back hstk hex hm, ?_⟩
      have hle : (X \ (h ++ l).toFinset).card ≤ (X \ h.toFinset).card := by
        refine Finset.card_le_card fun a ha => ?_
        obtain ⟨k1, k2⟩ := Finset.mem_sdiff.1 ha
        exact Finset.mem_sdiff.2 ⟨k1, fun k => k2 (List.mem_toFinset.2
          (List.mem_append_left _ (List.mem_toFinset.1 k)))⟩
      simp only [meas, hstk, List.length_cons]
      omega

/-! ## The cost against a tour -/

/-- `lightness` for a graph supported on a finite set `X`. -/
theorem lightness_on (hA : ∀ a b, A a b → A b a) (hws : ∀ a b, w a b = w b a)
    (hw : ∀ a b, 0 ≤ w a b) {X : Finset V} (hX : ∀ a b, A a b → a ∈ X ∧ b ∈ X)
    (n : ℕ) (P : ℕ → Finset V) (q : ℕ → V → V) {W : ℝ} (hW : 0 < W)
    (h1 : ∀ k, ∀ p ∈ P k, A p (q k p) ∧ w p (q k p) = W * 2 ^ k)
    (h2 : ∀ k, ∀ p ∈ P k, ¬ LN A w (W * 2 ^ k) p (q k p))
    (h3 : ∀ k, ∀ p ∈ P k, ∀ p' ∈ P k, p ≠ p' → ¬ LN A w (W * 2 ^ k) p p')
    {l : List V} {u v : V} {r : ℝ} (hu : u ∈ X) (hl : Pth A w u l v r)
    (hall : ∀ x ∈ X, x ∈ u :: l) :
    ∑ k ∈ Finset.range n, ((P k).card : ℝ) * (W * 2 ^ k) ≤ 8 * r := by
  -- the subtype of `X`
  let A' : {x // x ∈ X} → {x // x ∈ X} → Prop := fun a b => A a.1 b.1
  let w' : {x // x ∈ X} → {x // x ∈ X} → ℝ := fun a b => w a.1 b.1
  have hdown : ∀ {l : List V} {u : V} {r : ℝ} (hu : u ∈ X), Pth A w u l v r →
      ∃ (l' : List {x // x ∈ X}) (v' : {x // x ∈ X}), Pth A' w' ⟨u, hu⟩ l' v' r ∧
        l'.map Subtype.val = l := by
    intro l
    induction l with
    | nil => intro u r hu h; exact ⟨[], ⟨u, hu⟩, ⟨rfl, h.2⟩, rfl⟩
    | cons a l ih =>
      intro u r hu h
      obtain ⟨l', v', h4, h5⟩ := ih (hX _ _ h.1).2 h.2
      exact ⟨⟨a, (hX _ _ h.1).2⟩ :: l', v', ⟨h.1, h4⟩, by rw [List.map_cons, h5]⟩
  have hup : ∀ {W' : ℝ} {l : List {x // x ∈ X}} {a b : {x // x ∈ X}} {r : ℝ},
      Pth (Lt A' w' W') w' a l b r → Pth (Lt A w W') w a.1 (l.map Subtype.val) b.1 r := by
    intro W' l
    induction l with
    | nil => intro a b r h; exact ⟨congrArg _ h.1, h.2⟩
    | cons c l ih => intro a b r h; exact ⟨h.1, ih h.2⟩
  obtain ⟨l', v', hl', hmap⟩ := hdown hu hl
  have hq : ∀ k p, p ∈ P k → q k p ∈ X := fun k p hp => (hX _ _ (h1 k p hp).1).2
  let q' : ℕ → {x // x ∈ X} → {x // x ∈ X} := fun k p => if h : q k p.1 ∈ X then ⟨q k p.1, h⟩ else p
  have hq' : ∀ k (p : {x // x ∈ X}), p.1 ∈ P k → (q' k p).1 = q k p.1 := by
    intro k p hp
    simp only [q', dite_eq_left (hq k p.1 hp)]
  have hcard : ∀ k, ((P k).subtype (· ∈ X)).card = (P k).card := by
    intro k
    rw [Finset.card_subtype, Finset.filter_true_of_mem]
    exact fun p hp => (hX _ _ (h1 k p hp).1).1
  have key := lightness (V := {x // x ∈ X}) (A := A') (w := w') (fun a b h => hA _ _ h)
    (fun a b => hws _ _) (fun a b => hw _ _) n (fun k => (P k).subtype (· ∈ X)) q' hW
    (fun k p hp => by
      have hp := Finset.mem_subtype.1 hp
      show A p.1 (q' k p).1 ∧ w p.1 (q' k p).1 = _
      rw [hq' k p hp]; exact h1 k p.1 hp)
    (fun k p hp r ⟨m, hm⟩ => by
      have hp := Finset.mem_subtype.1 hp
      by_contra hlt
      have := hup hm
      rw [hq' k p hp] at this
      exact h2 k p.1 hp ⟨r, not_le.1 hlt, _, this⟩)
    (fun k p hp p' hp' hne r ⟨m, hm⟩ => by
      by_contra hlt
      exact h3 k p.1 (Finset.mem_subtype.1 hp) p'.1 (Finset.mem_subtype.1 hp')
        (fun h => hne (Subtype.ext h)) ⟨r, not_le.1 hlt, _, hup hm⟩)
    hl' (fun x => by
      have := hall x.1 x.2
      rcases List.mem_cons.1 this with h | h
      · exact List.mem_cons.2 (Or.inl (Subtype.ext h))
      · rw [← hmap] at h
        obtain ⟨x', h4, h5⟩ := List.mem_map.1 h
        exact List.mem_cons_of_mem _ (Subtype.ext h5 ▸ h4))
  simpa only [hcard] using key

/-- The scales in use lie in an interval. -/
theorem scales {X : Finset V} (hX : ∀ a b, A a b → a ∈ X ∧ b ∈ X) :
    ∃ (a : ℤ) (n : ℕ), ∀ u v, A u v → ∀ i : ℤ, w u v = 2 ^ i → ∃ k < n, i = a + (k : ℕ) := by
  let f : V × V → ℤ := fun p => if h : ∃ i : ℤ, w p.1 p.2 = 2 ^ i then Classical.choose h else 0
  let N : ℕ := ∑ p ∈ X ×ˢ X, (f p).natAbs
  refine ⟨-(N : ℤ), 2 * N + 1, fun u v huv i hi => ?_⟩
  have hf : f (u, v) = i := by
    have h : ∃ i : ℤ, w (u, v).1 (u, v).2 = 2 ^ i := ⟨i, hi⟩
    have h1 : f (u, v) = Classical.choose h := dite_eq_left h
    rw [h1]
    exact zpow_inj ((Classical.choose_spec h).symm.trans hi)
  have hle : (f (u, v)).natAbs ≤ N :=
    Finset.single_le_sum (f := fun p => (f p).natAbs) (fun _ _ => Nat.zero_le _)
      (Finset.mem_product.2 (hX _ _ huv))
  rw [hf] at hle
  exact ⟨(i + N).toNat, by omega, by omega⟩

/-- **The discovery edges weigh at most `56` times any walk through all nodes**
([Baligacs2026Constant] Lemmas 6 and 8 with Theorem 9, pp. 8-12). -/
theorem MI.bound (hA : ∀ a b, A a b → A b a) (hws : ∀ a b, w a b = w b a) (hw : ∀ a b, 0 ≤ w a b)
    {X : Finset V} (hX : ∀ a b, A a b → a ∈ X ∧ b ∈ X) {s : V} (hs : s ∈ X)
    {h : List V} {st : St V} (hM : MI A w X s h st) (hall : ∀ x ∈ X, x ∈ h)
    {l : List V} {v : V} {r : ℝ} (hl : Pth A w s l v r) (hcov : ∀ x ∈ X, x ∈ s :: l) :
    ∑ y ∈ h.toFinset.erase s, w (st.par y) y ≤ 56 * r := by
  obtain ⟨a, n, han⟩ := scales (w := w) hX
  set S : Set V := {a | a ∈ h} with hSdef
  set τ : ℕ → Sc V := fun k => proc (loc A w S) st (a + (k : ℤ)) with hτ
  have hWk : ∀ k : ℕ, (2 : ℝ) ^ (a + (k : ℤ)) = 2 ^ a * 2 ^ k := fun k => by
    rw [zpow_add₀ (by norm_num), zpow_natCast]
  have hI : ∀ k, Inv A w S st.par (2 ^ a * 2 ^ k) (τ k) := fun k => by
    rw [← hWk]; exact hM.inv _
  have hdead : ∀ k c, ¬ Al (loc A w S) (2 ^ a * 2 ^ k) (τ k) c := by
    rintro k c ⟨u, v, -, -, h2, h3, -⟩
    exact h2 (hall v (hX _ _ h3).2)
  have hsym : ∀ W a b, LN A w W a b → LN A w W b a := fun W => LN_symm hA hws
  -- the two families of replaced edges
  have hcol : ∀ k, ∃ P Q : Finset V, (∀ x, x ∈ (τ k).rpl ↔ x ∈ P ∨ x ∈ Q) ∧
      (∀ a' ∈ P, ∀ b ∈ P, a' ≠ b → ¬ LN A w (2 ^ a * 2 ^ k) a' b) ∧
      (∀ a' ∈ Q, ∀ b ∈ Q, a' ≠ b → ¬ LN A w (2 ^ a * 2 ^ k) a' b) := by
    intro k
    have hg : Good (LN A w (2 ^ a * 2 ^ k)) ∅ (τ k).rpl := by
      refine (hI k).good.mono fun v hv => absurd hv (Set.notMem_empty v)
    obtain ⟨P, Q, h1, -, h2, h3⟩ := hg.colour (hsym _)
    exact ⟨P, Q, h1, h2, h3⟩
  choose P Q hPQ hP hQ using hcol
  have hrp : ∀ k y, y ∈ (τ k).rpl → (A y (st.par y) ∧ w y (st.par y) = 2 ^ a * 2 ^ k) ∧
      ¬ LN A w (2 ^ a * 2 ^ k) y (st.par y) := by
    intro k y hy
    obtain ⟨h1, h2, h3, -⟩ := (hI k).rpl_ok y hy
    exact ⟨⟨hA _ _ h1, hws _ _ ▸ h2⟩, fun h => h3 (hsym _ _ _ h)⟩
  have h2a : (0 : ℝ) < 2 ^ a := by positivity
  have bP := lightness_on hA hws hw hX n P (fun _ => st.par) h2a
    (fun k p hp => (hrp k p ((hPQ k p).2 (Or.inl hp))).1)
    (fun k p hp => (hrp k p ((hPQ k p).2 (Or.inl hp))).2) hP hs hl hcov
  have bQ := lightness_on hA hws hw hX n Q (fun _ => st.par) h2a
    (fun k p hp => (hrp k p ((hPQ k p).2 (Or.inr hp))).1)
    (fun k p hp => (hrp k p ((hPQ k p).2 (Or.inr hp))).2) hQ hs hl hcov
  -- the initial edges
  have hini : ∀ k c, ∃ y, c ∈ (τ k).ctr → A c y ∧ w c y = 2 ^ a * 2 ^ k ∧
      ¬ LN A w (2 ^ a * 2 ^ k) c y := by
    intro k c
    by_cases hc : c ∈ (τ k).ctr
    · obtain ⟨y, hy⟩ := (hI k).ctr_init c hc
      exact ⟨y, fun _ => hy⟩
    · exact ⟨c, fun h => absurd h hc⟩
  choose q hq using hini
  have bC := lightness_on hA hws hw hX n (fun k => (τ k).ctr) q h2a
    (fun k p hp => ⟨(hq k p hp).1, (hq k p hp).2.1⟩) (fun k p hp => (hq k p hp).2.2)
    (fun k p hp p' hp' hne h => hne ((hI k).ctr_sep p hp p' hp' h)) hs hl hcov
  -- counting one scale
  let D : ℕ → Finset V := fun k => P k ∪ Q k ∪ (τ k).clr ∪
    (τ k).ctr.image fun c => ((τ k).ref c).getD c
  have hDcard : ∀ k, (D k).card ≤ (P k).card + (Q k).card + 5 * (τ k).ctr.card := by
    intro k
    have e1 : (τ k).lnk.card ≤ 2 * (τ k).ctr.card := by
      have h1 := (hI k).lnk_dead
      rw [Finset.filter_true_of_mem, Finset.filter_true_of_mem] at h1
      · exact h1
      · exact fun c _ => hdead k c
      · intro e _
        induction e using Sym2.inductionOn with
        | hf x y => exact ⟨x, Sym2.mem_mk_left x y, hdead k x⟩
    have e2 := (hI k).clr_card
    have e3 := Finset.card_union_le (P k) (Q k)
    have e4 := Finset.card_union_le (P k ∪ Q k) (τ k).clr
    have e5 := Finset.card_union_le (P k ∪ Q k ∪ (τ k).clr)
      ((τ k).ctr.image fun c => ((τ k).ref c).getD c)
    have e6 := Finset.card_image_le (s := (τ k).ctr) (f := fun c => ((τ k).ref c).getD c)
    show (P k ∪ Q k ∪ (τ k).clr ∪ (τ k).ctr.image fun c => ((τ k).ref c).getD c).card ≤ _
    omega
  have hpt : ∀ y ∈ h.toFinset.erase s, w (st.par y) y ≤
      ∑ k ∈ Finset.range n, if y ∈ D k then (2 : ℝ) ^ a * 2 ^ k else 0 := by
    intro y hy
    obtain ⟨hys, hyh⟩ := Finset.mem_erase.1 hy
    have hnn : ∀ k ∈ Finset.range n, (0 : ℝ) ≤ if y ∈ D k then (2 : ℝ) ^ a * 2 ^ k else 0 := by
      intro k _; split_ifs <;> positivity
    obtain ⟨h1, h2⟩ := (hM.seen y (List.mem_toFinset.1 hyh)).resolve_left hys
    rcases h2 with h2 | ⟨i, hi, h3⟩
    · rw [h2]; exact Finset.sum_nonneg hnn
    · obtain ⟨k, hk, rfl⟩ := han _ _ h1 i hi
      have hyD : y ∈ D k := by
        rcases h3 with h3 | h3 | ⟨c, h3⟩
        · refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union.2 ?_))
          exact (hPQ k y).1 h3
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ h3)
        · refine Finset.mem_union_right _ (Finset.mem_image.2 ⟨c, ((hI k).ref_ok c y h3).1, ?_⟩)
          have h3 : (τ k).ref c = some y := h3
          simp only [h3, Option.getD_some]
      have h4 := Finset.single_le_sum hnn (Finset.mem_range.2 hk)
      rw [ite_eq_left hyD, ← hWk, ← hi] at h4
      exact h4
  calc ∑ y ∈ h.toFinset.erase s, w (st.par y) y
      ≤ ∑ y ∈ h.toFinset.erase s, ∑ k ∈ Finset.range n,
          if y ∈ D k then (2 : ℝ) ^ a * 2 ^ k else 0 := Finset.sum_le_sum hpt
    _ = ∑ k ∈ Finset.range n, ∑ y ∈ h.toFinset.erase s,
          if y ∈ D k then (2 : ℝ) ^ a * 2 ^ k else 0 := Finset.sum_comm
    _ ≤ ∑ k ∈ Finset.range n, (((P k).card : ℝ) * (2 ^ a * 2 ^ k) +
          ((Q k).card : ℝ) * (2 ^ a * 2 ^ k) + 5 * (((τ k).ctr.card : ℝ) * (2 ^ a * 2 ^ k))) := by
        refine Finset.sum_le_sum fun k _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        have e1 : ((h.toFinset.erase s).filter fun y => y ∈ D k).card ≤ (D k).card :=
          Finset.card_le_card fun y hy => (Finset.mem_filter.1 hy).2
        have e2 : ((((h.toFinset.erase s).filter fun y => y ∈ D k).card : ℕ) : ℝ) ≤
            (P k).card + (Q k).card + 5 * (τ k).ctr.card := by
          exact_mod_cast e1.trans (hDcard k)
        have e3 : (0 : ℝ) < 2 ^ a * 2 ^ k := by positivity
        have := mul_le_mul_of_nonneg_right e2 e3.le
        linarith
    _ ≤ 56 * r := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
        linarith

/-- **The traversal is constant-competitive** on graphs whose weights are `0` or powers of two:
the machine explores all of `X`, returns to `s`, and its walk weighs at most `74368` times any walk
from `s` through all nodes. -/
theorem machine_main (hA : ∀ a b, A a b → A b a) (hws : ∀ a b, w a b = w b a)
    (hw : ∀ a b, 0 ≤ w a b) {X : Finset V} (hX : ∀ a b, A a b → a ∈ X ∧ b ∈ X)
    (hr : ∀ a b, A a b → w a b = 0 ∨ ∃ i : ℤ, w a b = 2 ^ i) {s : V} (hs : s ∈ X)
    (hconn : ∀ S : Set V, s ∈ S → (∀ a b, a ∈ S → A a b → b ∈ S) → ∀ x ∈ X, x ∈ S) :
    ∃ K t c, (mach (fun h => loc A w {a | a ∈ h}) s K).1 = s :: t ∧ (∀ x ∈ X, x ∈ s :: t) ∧
      Pth A w s t s c ∧ ∀ l v r, Pth A w s l v r → (∀ x ∈ X, x ∈ s :: l) → c ≤ 74368 * r := by
  have key : ∀ (n k : ℕ), meas X (mach (fun h => loc A w {a | a ∈ h}) s k).1
      (mach (fun h => loc A w {a | a ∈ h}) s k).2 ≤ n →
      MI A w X s (mach (fun h => loc A w {a | a ∈ h}) s k).1
        (mach (fun h => loc A w {a | a ∈ h}) s k).2 →
      ∃ K t c, (mach (fun h => loc A w {a | a ∈ h}) s K).1 = s :: t ∧ (∀ x ∈ X, x ∈ s :: t) ∧
        Pth A w s t s c ∧ ∀ l v r, Pth A w s l v r → (∀ x ∈ X, x ∈ s :: l) → c ≤ 74368 * r := by
    intro n
    induction n with
    | zero =>
      intro k hk hM
      exfalso
      have h1 := hM.stk
      unfold meas at hk
      have h2 : (mach (fun h => loc A w {a | a ∈ h}) s k).2.stk = [] :=
        List.length_eq_zero_iff.1 (by omega)
      rw [h2] at h1
      exact h1
    | succ n ih =>
      intro k hk hM
      rcases hM.step hA hws hw hX hr hconn with ⟨h1, h2⟩ | ⟨h1, t, c, h2, h3, h4⟩
      · exact ih (k + 1) (by simp only [mach]; omega) h1
      · refine ⟨k, t, c, h2, h2 ▸ h1, h3, fun l v r hl hcov => ?_⟩
        have := hM.bound hA hws hw hX hs h1 hl hcov
        linarith
  exact key _ 0 le_rfl (MI.init hw hs)

end Machine

end MobilityMatters.Survey.OnlineExploration.Constant

module

public import MobilityMatters.Theorems.UniversalExploration.Definitions

@[expose] public section

/-! Hub task #2138 piece: the uniform random walk covers a connected port graph within `r` blocks
of `2 n^3` steps except on a `2^-r` fraction of the port sequences ([Aleliunas1979Random]).

| source | Lean name | status |
|---|---|---|
| [Aleliunas1979Random] cover time, Markov bound and repeated blocks | `cover_count` | PROVED |

The proof first bounds the sum of the two truncated hitting times across each undirected edge.
The difference of the two hitting-time functions is maximal and minimal at the two endpoints,
by induction on the horizon. Reversing darts bounds the sum of the resulting differences at an
endpoint by the sum of degrees. A covering tour formed by adjacent excursions traverses each
chosen edge once in each direction. The ordered target walk bounds the cover time by the sum
along that tour. Counting failed blocks gives the exponential tail.
-/

namespace MobilityMatters.Survey.Rendezvous.Rows.KowalskiUXSCover

open MobilityMatters.Graphs.AgentsRound

open Classical in
/-- **Assembly**: the Markov step (`T · #fail ≤ Σ capped cover times ≤ (n-1) n (n-1) L^T ≤ n^3 L^T`
with `T = 2 n^3`) and the product over blocks, from the four pieces. -/
theorem cover_count_of_pieces {V : Type} [Fintype V] {D : ℕ} (G : PortGraph V D)
    (H : SimpleGraph V) (L : ℕ)
    (hEdge : ∀ u v : V, H.Adj u v → ∀ T : ℕ,
      ∑ x : Fin T → Fin L,
        (((Finset.range T).filter (fun j => ∀ i ≤ j,
            DelayRows.follow G u ((List.ofFn (fun k => (x k : ℕ))).take i) ≠ v)).card +
          ((Finset.range T).filter (fun j => ∀ i ≤ j,
            DelayRows.follow G v ((List.ofFn (fun k => (x k : ℕ))).take i) ≠ u)).card)
        ≤ Fintype.card V * (Fintype.card V - 1) * L ^ T)
    (hTour : ∀ s : V, ∃ tour : List V, tour.head? = some s ∧ tour.IsChain H.Adj ∧
      (∀ v, v ∈ tour) ∧ ∀ (f : V → V → ℕ) (K : ℕ), (∀ a b, H.Adj a b → f a b + f b a ≤ K) →
        (List.zipWith f tour tour.tail).sum ≤ (Fintype.card V - 1) * K)
    (hSeq : ∀ (T : ℕ) (s : V) (tour : List V), tour.head? = some s →
      ∑ x : Fin T → Fin L, ((Finset.range T).filter (fun j => ∃ v ∈ tour, ∀ i ≤ j,
          DelayRows.follow G s ((List.ofFn (fun k => (x k : ℕ))).take i) ≠ v)).card ≤
        (List.zipWith (fun a b => ∑ y : Fin T → Fin L, ((Finset.range T).filter (fun j =>
          ∀ i ≤ j, DelayRows.follow G a ((List.ofFn (fun k => (y k : ℕ))).take i) ≠ b)).card)
          tour tour.tail).sum)
    (hBlocks : ∀ T : ℕ, (∀ s : V, 2 * Nat.card {x : Fin T → Fin L //
        ∃ v : V, ∀ j ≤ T, DelayRows.follow G s ((List.ofFn (fun i => (x i : ℕ))).take j) ≠ v}
          ≤ L ^ T) → ∀ (r : ℕ) (s : V),
      2 ^ r * Nat.card {x : Fin (r * T) → Fin L //
        ∃ v : V, ∀ j ≤ r * T, DelayRows.follow G s ((List.ofFn (fun i => (x i : ℕ))).take j) ≠ v}
        ≤ L ^ (r * T))
    (r : ℕ) (s : V) :
    2 ^ r * Nat.card {x : Fin (r * (2 * Fintype.card V ^ 3)) → Fin L //
      ∃ v : V, ∀ j ≤ r * (2 * Fintype.card V ^ 3),
        DelayRows.follow G s ((List.ofFn (fun i => (x i : ℕ))).take j) ≠ v}
      ≤ L ^ (r * (2 * Fintype.card V ^ 3)) := by
  refine hBlocks _ (fun s0 => ?_) r s
  -- the Markov step for one block from `s0`
  have hfail : ∀ T : ℕ, T * Nat.card {x : Fin T → Fin L //
      ∃ v : V, ∀ j ≤ T, DelayRows.follow G s0 ((List.ofFn (fun i => (x i : ℕ))).take j) ≠ v} ≤
      (Fintype.card V - 1) * (Fintype.card V * (Fintype.card V - 1) * L ^ T) := by
    intro T
    obtain ⟨tour, hs, -, hall, hsum⟩ := hTour s0
    have hkey := (hSeq T s0 tour hs).trans (hsum _ (Fintype.card V * (Fintype.card V - 1) * L ^ T)
      (fun a b hab => by
        have := hEdge a b hab T
        rw [Finset.sum_add_distrib] at this
        convert this))
    refine le_trans ?_ hkey
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    calc T * (Finset.univ.filter _).card
        = (Finset.univ.filter (fun x : Fin T → Fin L => ∃ v : V, ∀ j ≤ T,
            DelayRows.follow G s0 ((List.ofFn (fun i => (x i : ℕ))).take j) ≠ v)).card • T := by
          rw [smul_eq_mul, mul_comm]
      _ ≤ ∑ x ∈ Finset.univ.filter (fun x : Fin T → Fin L => ∃ v : V, ∀ j ≤ T,
            DelayRows.follow G s0 ((List.ofFn (fun i => (x i : ℕ))).take j) ≠ v),
            ((Finset.range T).filter (fun j => ∃ v ∈ tour, ∀ i ≤ j,
              DelayRows.follow G s0 ((List.ofFn (fun k => (x k : ℕ))).take i) ≠ v)).card := by
          refine Finset.card_nsmul_le_sum _ _ _ (fun x hx => ?_)
          obtain ⟨v, hv⟩ := (Finset.mem_filter.1 hx).2
          rw [Finset.filter_true_of_mem (fun j hj => ⟨v, hall v, fun i hi => hv i
            (by have := Finset.mem_range.1 hj; omega)⟩), Finset.card_range]
      _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  set n := Fintype.card V with hn_def
  have hn : 0 < n := Fintype.card_pos_iff.2 ⟨s⟩
  have h1 : (n - 1) * (n * (n - 1) * L ^ (2 * n ^ 3)) ≤ n ^ 3 * L ^ (2 * n ^ 3) := by
    have h3 : (n - 1) * (n * (n - 1)) ≤ n ^ 3 :=
      calc (n - 1) * (n * (n - 1)) ≤ n * (n * n) :=
            Nat.mul_le_mul (Nat.sub_le _ _) (Nat.mul_le_mul le_rfl (Nat.sub_le _ _))
        _ = n ^ 3 := by ring
    calc (n - 1) * (n * (n - 1) * L ^ (2 * n ^ 3))
        = (n - 1) * (n * (n - 1)) * L ^ (2 * n ^ 3) := by ring
      _ ≤ n ^ 3 * L ^ (2 * n ^ 3) := Nat.mul_le_mul_right _ h3
  have h2 := hfail (2 * n ^ 3)
  refine Nat.le_of_mul_le_mul_left (c := n ^ 3) ?_ (by positivity)
  calc n ^ 3 * (2 * Nat.card _) = 2 * n ^ 3 * Nat.card _ := by ring
    _ ≤ _ := h2
    _ ≤ _ := h1

/-! ## Counting consecutive failed blocks -/

/-- `coverFails G s f` says that the port sequence `f` of length `N` fails to cover `G` from `s`: some vertex `v` is missed by the walk `DelayRows.follow G s` at every prefix length `j ≤ N`, where the `j`-th prefix is the `take j` of the list of ports given by `f`. -/
abbrev coverFails {V : Type} {D N L : ℕ} (G : PortGraph V D) (s : V)
    (f : Fin N → Fin L) : Prop :=
  ∃ v : V, ∀ j ≤ N, DelayRows.follow G s ((List.ofFn (fun i => (f i : ℕ))).take j) ≠ v

/-- If a port sequence `f` of length `m + n` fails to cover `G` from `s`, then its first `m` ports (`Fin.castAdd n`) fail from `s` and its last `n` ports (`Fin.natAdd m`) fail from the node reached after the first `m` ports, with the same missed vertex `v`. -/
private theorem fail_append_parts {V : Type} {D m n L : ℕ} (G : PortGraph V D) (s : V)
    (f : Fin (m + n) → Fin L) (hf : coverFails G s f) :
    coverFails G s (fun i => f (Fin.castAdd n i)) ∧
    coverFails G (DelayRows.follow G s (List.ofFn (fun i : Fin m => (f (Fin.castAdd n i) : ℕ))))
      (fun i => f (Fin.natAdd m i)) := by
  let a : Fin m → ℕ := fun i => (f (Fin.castAdd n i) : ℕ)
  let b : Fin n → ℕ := fun i => (f (Fin.natAdd m i) : ℕ)
  have hab : (fun i : Fin (m+n) => (f i : ℕ)) = Fin.append a b := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp [a]
    · simp [b]
  obtain ⟨v, hv⟩ := hf
  rw [hab, List.ofFn_fin_append] at hv
  refine ⟨⟨v, fun j hj => ?_⟩, ⟨v, fun j hj => ?_⟩⟩
  · have hh := hv j (by omega)
    rw [List.take_append_of_le_length (by simpa using hj)] at hh
    exact hh
  · have hh := hv (m + j) (by omega)
    have ht : (List.ofFn a ++ List.ofFn b).take (m + j) =
        List.ofFn a ++ (List.ofFn b).take j := by
      simpa only [List.length_ofFn] using List.take_length_add_append (l₁ := List.ofFn a) (l₂ := List.ofFn b) j
    rwa [ht, DelayRows.follow_append] at hh

/-- Counting bound for concatenating blocks: if at most `K / 2` port sequences of length `n` fail from every starting node `t` (hypothesis `hK`), then at most `Nat.card {a // coverFails G s a} * K` port sequences of length `m + n` fail from `s`, i.e. twice their number is bounded by the number of failing first blocks times `K`. -/
private theorem card_fails_append_le {V : Type} {D m n L : ℕ} (G : PortGraph V D) (s : V)
    (K : ℕ) (hK : ∀ t, 2 * Nat.card {f : Fin n → Fin L // coverFails G t f} ≤ K) :
    2 * Nat.card {f : Fin (m + n) → Fin L // coverFails G s f} ≤
      Nat.card {a : Fin m → Fin L // coverFails G s a} * K := by
  classical
  let A := {a : Fin m → Fin L // coverFails G s a}
  let t (a : A) := DelayRows.follow G s (List.ofFn (fun i => (a.val i : ℕ)))
  let B (a : A) := {b : Fin n → Fin L // coverFails G (t a) b}
  let split : {f : Fin (m + n) → Fin L // coverFails G s f} → (a : A) × B a :=
    fun f => ⟨⟨fun i => f.val (Fin.castAdd n i), (fail_append_parts G s f.val f.property).1⟩,
      ⟨fun i => f.val (Fin.natAdd m i), (fail_append_parts G s f.val f.property).2⟩⟩
  have hinj : Function.Injective split := by
    intro x y h
    apply Subtype.ext
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · exact congrFun (congrArg (fun z : (a : A) × B a => z.1.val) h) j
    · exact congrFun (congrArg (fun z : (a : A) × B a => z.2.val) h) j
  have hab := Nat.card_le_card_of_injective split hinj
  rw [Nat.card_sigma] at hab
  calc
    2 * Nat.card {f : Fin (m + n) → Fin L // coverFails G s f} ≤
        2 * ∑ a : A, Nat.card (B a) := Nat.mul_le_mul_left _ hab
    _ = ∑ a : A, 2 * Nat.card (B a) := Finset.mul_sum _ _ _
    _ ≤ ∑ _a : A, K := Finset.sum_le_sum (fun a _ => hK (t a))
    _ = Nat.card A * K := by simp [Nat.card_eq_fintype_card]

/-- By induction on the number `r` of blocks, from the one-block bound `hOne` (`2 * #fails ≤ L ^ T` from every start): among the `Fin (r * T) → Fin L` port sequences, the number failing to cover `G` from `s` is at most `L ^ (r * T) / 2 ^ r`, stated as `2 ^ r * #fails ≤ L ^ (r * T)`. -/
private theorem blocks_count {V : Type} [Fintype V] {D : ℕ} (G : PortGraph V D) (L T : ℕ)
    (hOne : ∀ s : V, 2 * Nat.card {f : Fin T → Fin L // coverFails G s f} ≤ L ^ T)
    (r : ℕ) (s : V) :
    2 ^ r * Nat.card {f : Fin (r * T) → Fin L // coverFails G s f} ≤ L ^ (r * T) := by
  induction r with
  | zero =>
    have hle := Nat.card_le_card_of_injective
      (fun f : {x : Fin (0 * T) → Fin L // coverFails G s x} => f.val) Subtype.val_injective
    simpa using hle
  | succ r ih =>
    rw [Nat.succ_mul, pow_succ 2, pow_add L]
    have h := card_fails_append_le (m := r * T) (n := T) G s (L ^ T) hOne
    calc
      2 ^ r * 2 * Nat.card {f : Fin (r * T + T) → Fin L // coverFails G s f}
        = 2 ^ r * (2 * Nat.card {f : Fin (r * T + T) → Fin L // coverFails G s f}) := by rw [Nat.mul_assoc]
      _ ≤ 2 ^ r * (Nat.card {f : Fin (r * T) → Fin L // coverFails G s f} * L ^ T) :=
        Nat.mul_le_mul_left _ h
      _ ≤ L ^ (r * T) * L ^ T := by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ ih

/-! ## A covering tour with bounded cost -/

/-- `tourCost f l` is the cost of the walk along the consecutive pairs of the vertex list `l`, i.e. the sum of `f a b` over `List.zipWith f l l.tail`. -/
abbrev tourCost {V : Type} (f : V → V → ℕ) (l : List V) : ℕ :=
  (List.zipWith f l l.tail).sum

/-- Peeling the first two entries `a, b` of a tour: `tourCost f (a :: b :: l)` is `f a b` plus `tourCost f (b :: l)`. This holds definitionally. -/
private theorem tourCost_cons_cons {V : Type} (f : V → V → ℕ) (a b : V) (l : List V) :
    tourCost f (a :: b :: l) = f a b + tourCost f (b :: l) := rfl

/-- Given a chain `l` containing `x` and an edge `hxy : H.Adj x y` to a vertex `y` (possibly already in `l`), produce a chain `l'` with the same head as `l` whose vertex set is `l` together with `y`, and whose `tourCost` under every `f` is `tourCost f l` plus the round trip `f x y + f y x`. -/
private theorem excursion {V : Type} (H : SimpleGraph V) (x y : V) (hxy : H.Adj x y)
    (l : List V) (hl : l.IsChain H.Adj) (hx : x ∈ l) :
    ∃ l', l'.head? = l.head? ∧ l'.IsChain H.Adj ∧
      (∀ z, z ∈ l' ↔ z = y ∨ z ∈ l) ∧
      ∀ f : V → V → ℕ, tourCost f l' = tourCost f l + (f x y + f y x) := by
  induction l with
  | nil => simp at hx
  | cons a l ih =>
      rcases List.mem_cons.mp hx with hax | hx
      · subst a
        refine ⟨x :: y :: x :: l, rfl, ?_, ?_, ?_⟩
        · exact List.isChain_cons_cons.mpr ⟨hxy, List.isChain_cons_cons.mpr ⟨hxy.symm, hl⟩⟩
        · intro z
          simp only [List.mem_cons]
          tauto
        · intro f
          simp only [tourCost_cons_cons]
          omega
      · cases l with
        | nil => simp at hx
        | cons b l =>
            obtain ⟨l', hhead, hchain, hmem, hcost⟩ :=
              ih (List.isChain_cons_cons.mp hl).2 hx
            cases l' with
            | nil => simp at hhead
            | cons b' l' =>
              have hb : b' = b := Option.some.inj hhead
              subst b'
              refine ⟨a :: b :: l', rfl, ?_, ?_, ?_⟩
              · exact List.isChain_cons_cons.mpr ⟨(List.isChain_cons_cons.mp hl).1, hchain⟩
              · intro z
                simp only [List.mem_cons]
                have := hmem z
                simp only [List.mem_cons] at this
                tauto
              · intro f
                rw [tourCost_cons_cons, tourCost_cons_cons, hcost f]
                omega

/-- In a connected simple graph `H`, if `s ∈ l` and `z ∉ l`, some edge of a path from `s` to `z` crosses from a vertex `a ∈ l` to a vertex `b ∉ l`. -/
private theorem exists_cross_edge {V : Type} (H : SimpleGraph V) (hc : H.Connected)
    (l : List V) {s z : V} (hs : s ∈ l) (hz : z ∉ l) :
    ∃ a ∈ l, ∃ b ∉ l, H.Adj a b := by
  obtain ⟨p⟩ := hc s z
  revert hs hz
  induction p with
  | nil => intro ha hb; exact (hb ha).elim
  | @cons a b c hab p ih =>
      intro ha hc'
      classical
      by_cases hb : b ∈ l
      · exact ih hb hc'
      · exact ⟨a, ha, b, hb, hab⟩

/-- A connected finite simple graph has a covering tour starting at `s`: a chain `tour` with head `s` visiting every vertex, whose cost under any `f` with `f a b + f b a ≤ K` on every edge is at most `(Fintype.card V - 1) * K`. -/
private theorem exists_cover_tour {V : Type} [Fintype V] (H : SimpleGraph V) (hc : H.Connected)
    (s : V) :
    ∃ tour : List V, tour.head? = some s ∧ tour.IsChain H.Adj ∧ (∀ v, v ∈ tour) ∧
      ∀ (f : V → V → ℕ) (K : ℕ), (∀ a b, H.Adj a b → f a b + f b a ≤ K) →
        tourCost f tour ≤ (Fintype.card V - 1) * K := by
  classical
  have grow (N : ℕ) : ∀ l : List V, Fintype.card V - l.toFinset.card = N →
      l.head? = some s → l.IsChain H.Adj →
      (∀ (f : V → V → ℕ) (K : ℕ), (∀ a b, H.Adj a b → f a b + f b a ≤ K) →
        tourCost f l ≤ (l.toFinset.card - 1) * K) →
      ∃ tour : List V, tour.head? = some s ∧ tour.IsChain H.Adj ∧ (∀ v, v ∈ tour) ∧
        ∀ (f : V → V → ℕ) (K : ℕ), (∀ a b, H.Adj a b → f a b + f b a ≤ K) →
          tourCost f tour ≤ (Fintype.card V - 1) * K := by
    induction N using Nat.strong_induction_on with
    | h N ih =>
      intro l he hs hl hcost
      by_cases hall : ∀ v, v ∈ l
      · exact ⟨l, hs, hl, hall, fun f K hf => (hcost f K hf).trans
          (Nat.mul_le_mul_right K (Nat.sub_le_sub_right (Finset.card_le_univ _) _))⟩
      push Not at hall
      obtain ⟨z, hz⟩ := hall
      have hsl : s ∈ l := by
        cases l with
        | nil => simp at hs
        | cons a l =>
          have h : a = s := Option.some.inj hs
          simp [h]
      obtain ⟨a, ha, b, hb, hab⟩ := exists_cross_edge H hc l hsl hz
      obtain ⟨l', hs', hl', hmem, hcost'⟩ := excursion H a b hab l hl ha
      have hfin : l'.toFinset = insert b l.toFinset := by ext w; simp [hmem]
      have hcd : l'.toFinset.card = l.toFinset.card + 1 := by
        rw [hfin, Finset.card_insert_of_notMem (by simpa using hb)]
      have hpos : 0 < l.toFinset.card := Finset.card_pos.mpr ⟨s, by simpa using hsl⟩
      have hle : l'.toFinset.card ≤ Fintype.card V := Finset.card_le_univ _
      refine ih (Fintype.card V - l'.toFinset.card) (by omega) l' rfl
        (hs'.trans hs) hl' (fun f K hf => ?_)
      rw [hcost', hcd, Nat.add_sub_cancel]
      calc
        tourCost f l + (f a b + f b a) ≤ (l.toFinset.card - 1) * K + K :=
          Nat.add_le_add (hcost f K hf) (hf a b hab)
        _ = l.toFinset.card * K := by
          rw [← Nat.add_one_mul, Nat.sub_add_cancel (by omega)]
  exact grow _ [s] rfl rfl (by simp) (by intro f K hf; simp [tourCost])

/-! ## Capped times for ordered visits -/

/-- `trimTargets s l` drops the leading run of copies of `s` from the target list `l`, stopping at the first entry different from `s`; later copies of `s` stay (e.g. `trimTargets s [s, a, s] = [a, s]`). -/
def trimTargets {V : Type} [DecidableEq V] (s : V) : List V → List V
  | [] => []
  | z :: l => if s = z then trimTargets s l else z :: l

/-- A vertex `v ≠ s` (`hsv`) that occurs in `l` still occurs in `trimTargets s l`, since trimming only removes occurrences of `s`. -/
private theorem mem_trimTargets {V : Type} [DecidableEq V] {s v : V}
    (hsv : s ≠ v) {l : List V} (hv : v ∈ l) : v ∈ trimTargets s l := by
  induction l with
  | nil => simp at hv
  | cons a l ih =>
    by_cases h : s = a
    · subst a
      simpa [trimTargets] using ih ((List.mem_cons.mp hv).resolve_left (Ne.symm hsv))
    · simpa [trimTargets, h] using hv

/-- `nextNode G s b` is the node reached from `s` by following the single port `b` in the port graph `G`, i.e. `DelayRows.follow G s [b]`. -/
abbrev nextNode {V : Type} {D : ℕ} (G : PortGraph V D) (s : V) (b : ℕ) :=
  DelayRows.follow G s [b]

/-- Following the port list `b :: w` from `s` in `G` first moves along port `b` to `nextNode G s b` and then follows the remaining ports `w`. -/
private theorem follows_cons {V : Type} {D : ℕ} (G : PortGraph V D) (s : V)
    (b : ℕ) (w : List ℕ) :
    DelayRows.follow G s (b :: w) = DelayRows.follow G (nextNode G s b) w :=
  DelayRows.follow_append G s [b] w

/-- The capped number of steps for the walk from `s` following the port list `w` in `G` to reach the targets `l` in order: `0` if `w` is empty or every target is already reached (`trimTargets s l` is empty), and otherwise one step along the first port plus the time for the rest of the walk from `nextNode G s b` to the trimmed target list. -/
def targetTime {V : Type} [DecidableEq V] {D : ℕ} (G : PortGraph V D) :
    List ℕ → V → List V → ℕ
  | [], _, _ => 0
  | b :: w, s, l =>
    match trimTargets s l with
    | [] => 0
    | u :: us => 1 + targetTime G w (nextNode G s b) (u :: us)

/-- With `s ≠ y`, a port sequence headed by `b` followed by `w` misses `y` at every prefix of length at most `j + 1` from `s` if and only if the remaining ports `w` miss `y` at every prefix of length at most `j` from `nextNode G s b`. -/
private theorem misses_cons_iff {V : Type} {D : ℕ} (G : PortGraph V D)
    (s y : V) (hs : s ≠ y) (b : ℕ) (w : List ℕ) (j : ℕ) :
    (∀ i ≤ j + 1, DelayRows.follow G s ((b :: w).take i) ≠ y) ↔
      (∀ i ≤ j, DelayRows.follow G (nextNode G s b) (w.take i) ≠ y) := by
  constructor
  · intro h i hi
    have hh := h (i + 1) (by omega : i + 1 ≤ j + 1)
    rw [List.take_succ_cons, follows_cons] at hh
    exact hh
  · intro h i hi
    cases i with
    | zero => simpa [DelayRows.follow] using hs
    | succ i =>
      rw [List.take_succ_cons, follows_cons]
      exact h i (by omega)

open Classical in
/-- For a single target `y`, `targetTime G w s [y]` is the number of prefix lengths `j < w.length` at which the walk from `s` following `w` has missed `y` at every prefix of length at most `j`. -/
private theorem targetTime_single {V : Type} {D : ℕ} (G : PortGraph V D)
    (w : List ℕ) (s y : V) :
    targetTime G w s [y] =
      ((Finset.range w.length).filter
        (fun j => ∀ i ≤ j, DelayRows.follow G s (w.take i) ≠ y)).card := by
  induction w generalizing s with
  | nil => simp [targetTime]
  | cons b w ih =>
    by_cases hs : s = y
    · subst s
      have h0 (j : ℕ) : ¬ (∀ i ≤ j, DelayRows.follow G y ((b :: w).take i) ≠ y) :=
        fun h => h 0 (Nat.zero_le _) rfl
      simp [targetTime, trimTargets, h0]
    · simp only [targetTime, trimTargets, hs, ite_false, List.length_cons]
      rw [ih, Finset.card_filter, Finset.card_filter, Finset.sum_range_succ']
      have h0 : ∀ i ≤ 0, DelayRows.follow G s ((b :: w).take i) ≠ y := by
        intro i hi
        have : i = 0 := by omega
        simpa [this, DelayRows.follow] using hs
      rw [ite_eq_left h0, Nat.add_comm 1]
      congr 1
      exact Finset.sum_congr rfl (fun j _ => by simp only [misses_cons_iff G s y hs])

open Classical in
/-- The number of prefix lengths `j < w.length` at which some target in `l` is missed by the walk from `s` following `w` at every prefix of length at most `j` is at most `targetTime G w s l`. -/
private theorem misses_le_targetTime {V : Type} {D : ℕ} (G : PortGraph V D)
    (w : List ℕ) (s : V) (l : List V) :
    ((Finset.range w.length).filter (fun j => ∃ v ∈ l, ∀ i ≤ j,
        DelayRows.follow G s (w.take i) ≠ v)).card ≤ targetTime G w s l := by
  induction w generalizing s l with
  | nil => simp [targetTime]
  | cons b w ih =>
    have surv (j : ℕ) (hj : ∃ v ∈ l, ∀ i ≤ j + 1,
        DelayRows.follow G s ((b :: w).take i) ≠ v) :
        ∃ v ∈ trimTargets s l, ∀ i ≤ j, DelayRows.follow G (nextNode G s b) (w.take i) ≠ v := by
      obtain ⟨v, hv, he⟩ := hj
      have hs : s ≠ v := he 0 (Nat.zero_le _)
      exact ⟨v, mem_trimTargets hs hv, (misses_cons_iff G s v hs b w j).mp he⟩
    cases he : trimTargets s l with
    | nil =>
      have h0 (j : ℕ) : ¬ (∃ v ∈ l, ∀ i ≤ j, DelayRows.follow G s ((b :: w).take i) ≠ v) := by
        rintro ⟨v, hv, ha⟩
        have hh := mem_trimTargets (show s ≠ v from ha 0 (Nat.zero_le _)) hv
        simp [he] at hh
      simp [targetTime, he, h0]
    | cons u us =>
      simp only [targetTime, he, List.length_cons]
      rw [Finset.card_filter, Finset.sum_range_succ', Nat.add_comm 1]
      apply Nat.add_le_add
      · have hi := ih (nextNode G s b) (u :: us)
        rw [Finset.card_filter] at hi
        refine le_trans (Finset.sum_le_sum (fun j hj => ?_)) hi
        by_cases h : ∃ v ∈ l, ∀ i ≤ j + 1, DelayRows.follow G s ((b :: w).take i) ≠ v
        · have hv : ∃ v ∈ u :: us, ∀ i ≤ j,
              DelayRows.follow G (nextNode G s b) (w.take i) ≠ v := by
            simpa only [he] using surv j h
          rw [ite_eq_left h, ite_eq_left hv]
        · simp [h]
      · split <;> omega

open Classical in
/-- The sum, over all port sequences `f : Fin T → Fin L`, of `targetTime G` for the port list given by `f`, starting from `s` with targets `l` in `G`. -/
noncomputable def totalTime {V : Type} {D : ℕ} (G : PortGraph V D) (L T : ℕ)
    (s : V) (l : List V) : ℕ :=
  ∑ f : Fin T → Fin L, targetTime G (List.ofFn (fun i => (f i : ℕ))) s l

/-- With no ports available (`T = 0`), `totalTime G L 0 s l` is `0` for every starting node `s` and target list `l`. -/
private theorem totalTime_zero {V : Type} {D : ℕ} (G : PortGraph V D) (L : ℕ)
    (s : V) (l : List V) : totalTime G L 0 s l = 0 := by
  unfold totalTime
  apply Finset.sum_eq_zero
  intro f _
  simp [targetTime]

open Classical in
/-- Splitting the first port of a sequence of length `T + 1`: if `trimTargets s l` is empty the total time is `0`; if it starts with `u`, the total time is `L ^ (T + 1)` (one step for each of the `L ^ (T + 1)` sequences) plus, summed over the first ports `b : Fin L`, the total time of length `T` from `nextNode G s b.val` to the trimmed target list `u :: us`. -/
private theorem totalTime_succ {V : Type} {D : ℕ} (G : PortGraph V D) (L T : ℕ)
    (s : V) (l : List V) :
    totalTime G L (T + 1) s l =
      match trimTargets s l with
      | [] => 0
      | u :: us => L ^ (T + 1) + ∑ b : Fin L, totalTime G L T (nextNode G s b.val) (u :: us) := by
  unfold totalTime
  let e : (Fin (T + 1) → Fin L) ≃ Fin L × (Fin T → Fin L) :=
    { toFun := fun f => (f 0, Fin.tail f)
      invFun := fun q => Fin.cons q.1 q.2
      left_inv := fun f => Fin.cons_self_tail f
      right_inv := fun q => by simp }
  rw [← Equiv.sum_comp e.symm]
  simp only [Fintype.sum_prod_type]
  cases he : trimTargets s l with
  | nil => simp [e, List.ofFn_succ, targetTime, he]
  | cons u us =>
      simp only [e, Equiv.coe_fn_symm_mk, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ,
        targetTime, he, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, mul_one]
      simp [pow_succ, Nat.mul_comm]

open Classical in
/-- Extending the sequence length from `T` to `T + 1` multiplies the number of sequences by `L`, and `totalTime` grows by at least that factor: `L * totalTime G L T s l ≤ totalTime G L (T + 1) s l`. -/
private theorem totalTime_grow {V : Type} {D : ℕ} (G : PortGraph V D) (L T : ℕ)
    (s : V) (l : List V) : L * totalTime G L T s l ≤ totalTime G L (T + 1) s l := by
  induction T generalizing s l with
  | zero => rw [totalTime_zero, Nat.mul_zero]; exact Nat.zero_le _
  | succ T ih =>
      rw [totalTime_succ, totalTime_succ]
      cases h : trimTargets s l with
      | nil => simp
      | cons u us =>
        rw [Nat.mul_add, Finset.mul_sum]
        refine Nat.add_le_add (le_of_eq ?_) (Finset.sum_le_sum (fun b _ => ih _ _))
        rw [pow_succ' L (T + 1)]

open Classical in
/-- With no targets, `totalTime G L T s []` is `0` for every length `T`, starting node `s` and number of ports `L`. -/
private theorem totalTime_none {V : Type} {D : ℕ} (G : PortGraph V D) (L T : ℕ)
    (s : V) : totalTime G L T s [] = 0 := by
  cases T with
  | zero => apply totalTime_zero
  | succ T => rw [totalTime_succ, trimTargets]

open Classical in
/-- Dropping a leading target equal to the starting node `s` does not change `totalTime`: the walk starts at that target, so it is already reached. -/
private theorem totalTime_drop_head {V : Type} {D : ℕ} (G : PortGraph V D) (L T : ℕ)
    (s : V) (l : List V) : totalTime G L T s (s :: l) = totalTime G L T s l := by
  cases T with
  | zero => rw [totalTime_zero, totalTime_zero]
  | succ T => rw [totalTime_succ, totalTime_succ]; simp [trimTargets]

open Classical in
/-- Triangle inequality for `totalTime`: summed over all port sequences, reaching the whole list `u :: l` from `s` costs no more than reaching `u` from `s` plus reaching the remaining targets `l` from `u`. -/
private theorem totalTime_triangle {V : Type} {D : ℕ} (G : PortGraph V D) (L T : ℕ)
    (s u : V) (l : List V) :
    totalTime G L T s (u :: l) ≤ totalTime G L T s [u] + totalTime G L T u l := by
  induction T generalizing s u l with
  | zero => simp only [totalTime_zero, Nat.zero_add, le_refl]
  | succ T ih =>
    by_cases hs : s = u
    · subst u
      rw [totalTime_drop_head, totalTime_drop_head, totalTime_none, Nat.zero_add]
    · rw [totalTime_succ, totalTime_succ]
      simp only [trimTargets, hs, ite_false]
      rw [Nat.add_assoc]
      apply Nat.add_le_add_left
      calc
        (∑ b : Fin L, totalTime G L T (nextNode G s b.val) (u :: l)) ≤
            ∑ b : Fin L, (totalTime G L T (nextNode G s b.val) [u] + totalTime G L T u l) :=
          Finset.sum_le_sum (fun b _ => ih _ _ _)
        _ ≤ _ := by
          rw [Finset.sum_add_distrib]
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          exact Nat.add_le_add_left (totalTime_grow G L T u l) _

open Classical in
/-- The capped time to visit the targets in `l` in order, starting from `s` (the list is
`totalTime G L T s (s :: l)`, so `s` itself is already reached), is at most the
`tourCost` of `s :: l` under the pairwise capped times `fun a b => totalTime G L T a [b]`.
That is, visiting the targets successively costs no more than the sum, over the
consecutive pairs of `s :: l`, of the capped time for the single next target. -/
private theorem totalTime_tour {V : Type} {D : ℕ} (G : PortGraph V D) (L T : ℕ)
    (s : V) (l : List V) :
    totalTime G L T s (s :: l) ≤ tourCost (fun a b => totalTime G L T a [b]) (s :: l) := by
  induction l generalizing s with
  | nil => rw [totalTime_drop_head, totalTime_none]; exact Nat.zero_le _
  | cons u l ih =>
      rw [totalTime_drop_head, tourCost_cons_cons]
      have h := totalTime_triangle G L T s u l
      rw [← totalTime_drop_head G L T u l] at h
      exact h.trans (Nat.add_le_add_left (ih u) _)

open Classical in
/-- For a tour with head `s` (hypothesis `hs : tour.head? = some s`), the summed count
of prefix lengths `j < T` at which some vertex `v ∈ tour` is missed by the walk from
`s` following the port sequence `x` is at most the sum, over the consecutive pairs of
`tour` and `tour.tail`, of the summed counts for the single target: for a pair `a, b`,
the number of prefix lengths at which `b` is missed from `a`. The left side therefore
splits into one single-target hitting count per step of the tour. -/
private theorem seq_hit_count {V : Type} {D : ℕ} (G : PortGraph V D) (L T : ℕ)
    (s : V) (tour : List V) (hs : tour.head? = some s) :
    (∑ x : Fin T → Fin L, ((Finset.range T).filter (fun j => ∃ v ∈ tour, ∀ i ≤ j,
          DelayRows.follow G s ((List.ofFn (fun k => (x k : ℕ))).take i) ≠ v)).card) ≤
        (List.zipWith (fun a b => ∑ y : Fin T → Fin L, ((Finset.range T).filter (fun j =>
          ∀ i ≤ j, DelayRows.follow G a ((List.ofFn (fun k => (y k : ℕ))).take i) ≠ b)).card)
          tour tour.tail).sum := by
  cases tour with
  | nil => simp at hs
  | cons a l =>
    have ha : a = s := Option.some.inj hs
    subst a
    have h := totalTime_tour G L T s l
    refine le_trans (b := totalTime G L T s (s :: l)) ?_ ?_
    · unfold totalTime
      exact Finset.sum_le_sum (fun x _ => by
        simpa only [List.length_ofFn] using misses_le_targetTime G (List.ofFn (fun k => (x k : ℕ))) s (s :: l))
    · unfold tourCost at h
      simp only [totalTime, targetTime_single, List.length_ofFn] at h
      exact h

/-! ## Truncated hitting times across an edge -/

/-- The port of `G` at `v` indexed by `p : Fin (G.degree v)`: the underlying natural
number `p.val`, viewed as a `Fin D`, which is legitimate because `p.val < G.degree v`
and `G.degree v ≤ D` (`G.degree_le v`). -/
def validPort {V : Type} {D : ℕ} (G : PortGraph V D) (v : V)
    (p : Fin (G.degree v)) : Fin D :=
  ⟨p.val, p.isLt.trans_le (G.degree_le v)⟩

/-- The neighbour of `v` reached by the `p`-th port of `v` in `G`, i.e.
`G.nbr v (validPort G v p)` for `p : Fin (G.degree v)`. -/
abbrev portNbr {V : Type} {D : ℕ} (G : PortGraph V D) (v : V)
    (p : Fin (G.degree v)) : V :=
  G.nbr v (validPort G v p)

/-- Distinct indices `p, q : Fin (G.degree v)` give distinct neighbours
`portNbr G v p ≠ portNbr G v q`: `portNbr` is injective at each vertex `v`, because
`G.nbr v` is injective on ports below `G.degree v`. -/
private theorem portNbr_inj {V : Type} {D : ℕ} (G : PortGraph V D) (v : V) :
    Function.Injective (portNbr G v) := by
  intro p q h
  by_contra hpq
  exact G.nbr_inj v _ _ p.isLt q.isLt (fun h => hpq (Fin.ext (congrArg (fun k : Fin D => k.val) h))) h

/-- Under hypothesis `hH`, `H.Adj v w` holds exactly when some port `p : Fin D` with
`p.val < G.degree v` has `G.nbr v p = w`. Then the `G.degree v` neighbours
`portNbr G v p` are pairwise distinct (by `portNbr_inj`) and different from `v`, so
they inject into the `Fintype.card V - 1` vertices other than `v`, giving
`G.degree v ≤ Fintype.card V - 1`. -/
private theorem degree_le_simple {V : Type} [Fintype V] {D : ℕ} (G : PortGraph V D)
    (H : SimpleGraph V)
    (hH : ∀ v w, H.Adj v w ↔ ∃ p : Fin D, p.val < G.degree v ∧ G.nbr v p = w)
    (v : V) : G.degree v ≤ Fintype.card V - 1 := by
  classical
  let pmap : Fin (G.degree v) → {w : V // w ∈ Finset.univ.erase v} :=
    fun p => ⟨portNbr G v p, Finset.mem_erase.mpr
      ⟨(hH v _).mpr ⟨validPort G v p, p.isLt, rfl⟩ |>.ne.symm, Finset.mem_univ _⟩⟩
  have h := Fintype.card_le_of_injective pmap (fun a b hab =>
    portNbr_inj G v (congrArg Subtype.val hab))
  simpa [Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ v)] using h

/-- With `hd : 0 < G.degree s`, following the single port `b` from `s` (that is,
`nextNode G s b`) lands on `portNbr G s ⟨b % G.degree s, _⟩`: the port is reduced
modulo `G.degree s`, so out-of-range ports wrap around the `G.degree s` genuine
ports at `s`. -/
private theorem step_validPort {V : Type} {D : ℕ} (G : PortGraph V D)
    (s : V) (hd : 0 < G.degree s) (b : ℕ) :
    nextNode G s b = portNbr G s ⟨b % G.degree s, Nat.mod_lt _ hd⟩ := by
  have hm := Nat.mod_lt b hd
  simp [nextNode, DelayRows.follow, hm, hm.trans_le (G.degree_le s), portNbr, validPort]

/-- Summing a function of the residue `k % d` over `d * m` consecutive values `k`
counts each residue class `k ∈ Finset.range d` exactly `m` times:
`∑ k ∈ Finset.range (d * m), F (k % d) = m * ∑ k ∈ Finset.range d, F k`. -/
private theorem sum_multiple_residues (d m : ℕ) (F : ℕ → ℝ) :
    ∑ k ∈ Finset.range (d * m), F (k % d) = m * ∑ k ∈ Finset.range d, F k := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih]
    have h : ∀ k ∈ Finset.range d, F ((d * m + k) % d) = F k := by
      intro k hk
      rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (Finset.mem_range.mp hk)]
    rw [Finset.sum_congr rfl h]
    push_cast
    ring

/-- With `hd : 0 < G.degree s` and `hdL : G.degree s ∣ L`, the sum of `g` over the
successors `nextNode G s b.val` for all ports `b : Fin L` is uniform over the
`G.degree s` neighbours: each `portNbr G s p` occurs `L / G.degree s` times, because
`b % G.degree s` runs evenly through the residues (see `sum_multiple_residues`).
Hence the sum equals `(L : ℝ) / G.degree s * ∑ p : Fin (G.degree s), g (portNbr G s p)`. -/
private theorem sum_uniform_port {V : Type} {D L : ℕ} (G : PortGraph V D)
    (s : V) (hd : 0 < G.degree s) (hdL : G.degree s ∣ L) (g : V → ℝ) :
    (∑ b : Fin L, g (nextNode G s b.val)) =
      (L : ℝ) / G.degree s * ∑ p : Fin (G.degree s), g (portNbr G s p) := by
  let F (k : ℕ) := if hk : k < G.degree s then g (portNbr G s ⟨k, hk⟩) else 0
  have hF (k : ℕ) : g (nextNode G s k) = F (k % G.degree s) := by
    rw [step_validPort _ _ hd]
    simp [F, Nat.mod_lt k hd]
  have hsum : ∑ k ∈ Finset.range (G.degree s), F k =
      ∑ p : Fin (G.degree s), g (portNbr G s p) := by
    rw [← Fin.sum_univ_eq_sum_range F]
    exact Finset.sum_congr rfl (fun p _ => by simp [F, p.isLt])
  obtain ⟨m, rfl⟩ := hdL
  have hd' : (G.degree s : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  rw [Fin.sum_univ_eq_sum_range (fun k => g (nextNode G s k)), Finset.sum_congr rfl (fun k _ => hF k),
    sum_multiple_residues, hsum, Nat.cast_mul, mul_div_cancel_left₀ _ hd']

/-- The same dart reversal used in EmergingSyncUxsCover.cdc, on an arbitrary node type. -/
def reverseDart {V : Type} {D : ℕ} (G : PortGraph V D) :
    (Σ v : V, Fin (G.degree v)) → (Σ v : V, Fin (G.degree v)) :=
  fun x => ⟨portNbr G x.1 x.2, ⟨(G.rev x.1 (validPort G x.1 x.2)).val,
    G.rev_valid x.1 (validPort G x.1 x.2) x.2.isLt⟩⟩

/-- `reverseDart G` sends the dart `(v, p)` to the dart at `portNbr G v p` indexed by
the reverse port `G.rev v (validPort G v p)`. It is injective: from the image one
recovers `v` via `G.rev_spec` and then `p` via `portNbr_inj`. -/
private theorem reverseDart_inj {V : Type} {D : ℕ} (G : PortGraph V D) :
    Function.Injective (reverseDart G) := by
  rintro ⟨v, p⟩ ⟨w, q⟩ h
  simp only [reverseDart, Sigma.mk.injEq] at h
  obtain ⟨he, hp⟩ := h
  have hrev : G.rev v (validPort G v p) = G.rev w (validPort G w q) := by
    apply Fin.ext
    have := (Fin.heq_ext_iff (by rw [he])).1 hp
    simpa using this
  have hvw : v = w := by
    calc
      v = G.nbr (portNbr G v p) (G.rev v (validPort G v p)) :=
        (G.rev_spec v _ p.isLt).symm
      _ = G.nbr (portNbr G w q) (G.rev w (validPort G w q)) := by rw [hrev, he]
      _ = w := G.rev_spec w _ q.isLt
  subst w
  obtain rfl := portNbr_inj G v he
  rfl

/-- Reindexing the sum over all darts `(v, p)` by the dart reversal `reverseDart G`
(which is bijective by `reverseDart_inj`) gives
`∑ v : V, ∑ p : Fin (G.degree v), g (portNbr G v p) = ∑ v : V, (G.degree v : ℝ) * g v`:
each vertex `v` appears once for each of its `G.degree v` incoming darts. -/
private theorem sum_darts {V : Type} [Fintype V] {D : ℕ} (G : PortGraph V D) (g : V → ℝ) :
    (∑ v : V, ∑ p : Fin (G.degree v), g (portNbr G v p)) =
      ∑ v : V, (G.degree v : ℝ) * g v := by
  have he (f : (Σ v : V, Fin (G.degree v)) → ℝ) :
      (∑ v : V, ∑ p : Fin (G.degree v), f ⟨v, p⟩) = ∑ x, f x :=
    (Finset.sum_sigma Finset.univ (fun v => (Finset.univ : Finset (Fin (G.degree v)))) f).symm
  have hbij : Function.Bijective (reverseDart G) :=
    Finite.injective_iff_bijective.mp (reverseDart_inj G)
  calc
    (∑ v : V, ∑ p : Fin (G.degree v), g (portNbr G v p))
        = ∑ x : (Σ v : V, Fin (G.degree v)), g (portNbr G x.1 x.2) := he (fun x => g (portNbr G x.1 x.2))
    _ = ∑ x : (Σ v : V, Fin (G.degree v)), g x.1 :=
      Fintype.sum_bijective (reverseDart G) hbij _ _ (fun _ => rfl)
    _ = ∑ v : V, ∑ _p : Fin (G.degree v), g v := (he (fun x => g x.1)).symm
    _ = ∑ v : V, (G.degree v : ℝ) * g v := by simp

open Classical in
/-- The mean capped hitting time of the single target `y` from `s` in `G`: the total
capped time `totalTime G L T s [y]`, summed over all port sequences
`Fin T → Fin L`, divided by the number `L ^ T` of such sequences. -/
noncomputable def meanHit {V : Type} {D : ℕ} (G : PortGraph V D) (L T : ℕ)
    (s y : V) : ℝ :=
  (totalTime G L T s [y] : ℝ) / (L : ℝ)^T

private theorem meanHit_at_target {V : Type} {D : ℕ} (G : PortGraph V D) (L T : ℕ)
    (s : V) : meanHit G L T s s = 0 := by
  simp [meanHit, totalTime_drop_head, totalTime_none]

private theorem meanHit_nonneg {V : Type} {D : ℕ} (G : PortGraph V D) (L T : ℕ)
    (s y : V) : 0 ≤ meanHit G L T s y := by
  unfold meanHit
  positivity

private theorem meanHit_grow {V : Type} {D : ℕ} (G : PortGraph V D) {L : ℕ} (hL : 0 < L)
    (T : ℕ) (s y : V) : meanHit G L T s y ≤ meanHit G L (T + 1) s y := by
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have hh := totalTime_grow G L T s [y]
  have hr : (L : ℝ) * (totalTime G L T s [y] : ℝ) ≤ (totalTime G L (T + 1) s [y] : ℝ) := by
    exact_mod_cast hh
  unfold meanHit
  apply (div_le_div_iff₀ (pow_pos hL' _) (pow_pos hL' _)).mpr
  rw [pow_succ]
  calc
    (totalTime G L T s [y] : ℝ) * ((L : ℝ)^T * L)
        = (L : ℝ) * (totalTime G L T s [y] : ℝ) * (L : ℝ)^T := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hr (by positivity)

open Classical in
private theorem meanHit_step {V : Type} {D : ℕ} (G : PortGraph V D)
    {L : ℕ} (hL : 0 < L) (T : ℕ) (s y : V)
    (hsy : s ≠ y) (hd : 0 < G.degree s) (hdL : G.degree s ∣ L) :
    (G.degree s : ℝ) * meanHit G L (T + 1) s y =
      (G.degree s : ℝ) + ∑ p : Fin (G.degree s), meanHit G L T (portNbr G s p) y := by
  have hL' : (L : ℝ) ≠ 0 := by exact_mod_cast hL.ne'
  have hd' : (G.degree s : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have hs := totalTime_succ G L T s [y]
  simp only [trimTargets, hsy, ite_false] at hs
  unfold meanHit
  rw [hs]
  push_cast
  have hu := sum_uniform_port G s hd hdL (fun v => (totalTime G L T v [y] : ℝ))
  rw [hu, ← Finset.sum_div]
  field_simp [pow_succ, hL', hd']
  ring

open Classical in
private theorem meanHit_neighbor_bound {V : Type} [Fintype V] {D : ℕ} (G : PortGraph V D)
    {L : ℕ} (hL : 0 < L) (hpos : ∀ v, 0 < G.degree v) (hdiv : ∀ v, G.degree v ∣ L)
    (T : ℕ) (y : V) :
    (G.degree y : ℝ) + (∑ p : Fin (G.degree y), meanHit G L T (portNbr G y p) y) ≤
      ∑ v : V, (G.degree v : ℝ) := by
  let F v := ∑ p : Fin (G.degree v), meanHit G L T (portNbr G v p) y
  have hdc : (∑ v : V, F v) = ∑ v : V, (G.degree v : ℝ) * meanHit G L T v y :=
    sum_darts G (fun v => meanHit G L T v y)
  have hmono : (∑ v : V, (G.degree v : ℝ) * meanHit G L T v y) ≤
      ∑ v : V, (G.degree v : ℝ) * meanHit G L (T + 1) v y :=
    Finset.sum_le_sum (fun v _ =>
      mul_le_mul_of_nonneg_left (meanHit_grow G hL T v y) (Nat.cast_nonneg _))
  have hsum : (∑ v : V, (G.degree v : ℝ) * meanHit G L (T + 1) v y) =
      ∑ v ∈ (Finset.univ : Finset V).erase y, ((G.degree v : ℝ) + F v) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ y), meanHit_at_target, mul_zero, zero_add]
    exact Finset.sum_congr rfl (fun v hv =>
      meanHit_step G hL T v y (Finset.ne_of_mem_erase hv) (hpos v) (hdiv v))
  rw [← hdc, hsum, Finset.sum_add_distrib, ← Finset.add_sum_erase _ _ (Finset.mem_univ y)] at hmono
  have hd := Finset.add_sum_erase (Finset.univ : Finset V) (fun v => (G.degree v : ℝ))
    (Finset.mem_univ y)
  change (G.degree y : ℝ) + F y ≤ _
  linarith

noncomputable abbrev hitDiff {V : Type} {D : ℕ} (G : PortGraph V D) (L T : ℕ) (x y v : V) : ℝ :=
  meanHit G L T v y - meanHit G L T v x

open Classical in
private theorem hitDiff_extremes {V : Type} {D : ℕ} (G : PortGraph V D)
    {L : ℕ} (hL : 0 < L) (hpos : ∀ v, 0 < G.degree v) (hdiv : ∀ v, G.degree v ∣ L)
    (x y : V) (T : ℕ) (v : V) :
    hitDiff G L T x y y ≤ hitDiff G L T x y v ∧
      hitDiff G L T x y v ≤ hitDiff G L T x y x := by
  induction T generalizing v with
  | zero => simp [hitDiff, meanHit, totalTime_zero]
  | succ T ih =>
    have hxy : hitDiff G L (T + 1) x y y ≤ hitDiff G L (T + 1) x y x := by
      simp only [hitDiff, meanHit_at_target, zero_sub, sub_zero]
      linarith [meanHit_nonneg G L (T + 1) y x, meanHit_nonneg G L (T + 1) x y]
    by_cases hx : v = x
    · subst v
      exact ⟨hxy, le_rfl⟩
    by_cases hy : v = y
    · subst v
      exact ⟨le_rfl, hxy⟩
    have hd : (0 : ℝ) < G.degree v := by exact_mod_cast hpos v
    have hstep : (G.degree v : ℝ) * hitDiff G L (T + 1) x y v =
        ∑ p : Fin (G.degree v), hitDiff G L T x y (portNbr G v p) := by
      simp only [hitDiff, mul_sub, Finset.sum_sub_distrib]
      rw [meanHit_step G hL T v y hy (hpos v) (hdiv v),
        meanHit_step G hL T v x hx (hpos v) (hdiv v)]
      ring
    have hmine : hitDiff G L (T + 1) x y y ≤ hitDiff G L T x y y := by
      simp only [hitDiff, meanHit_at_target, zero_sub]
      exact neg_le_neg (meanHit_grow G hL T y x)
    have hmaxe : hitDiff G L T x y x ≤ hitDiff G L (T + 1) x y x := by
      simp only [hitDiff, meanHit_at_target, sub_zero]
      exact meanHit_grow G hL T x y
    constructor
    · refine hmine.trans ((mul_le_mul_iff_right₀ hd).mp ?_)
      rw [hstep]
      calc
        (G.degree v : ℝ) * hitDiff G L T x y y =
            ∑ _p : Fin (G.degree v), hitDiff G L T x y y := by simp [hitDiff, mul_sub]
        _ ≤ _ := Finset.sum_le_sum (fun p _ => (ih (portNbr G v p)).1)
    · refine le_trans ((mul_le_mul_iff_right₀ hd).mp ?_) hmaxe
      rw [hstep]
      calc
        (∑ p : Fin (G.degree v), hitDiff G L T x y (portNbr G v p)) ≤
            ∑ _p : Fin (G.degree v), hitDiff G L T x y x :=
          Finset.sum_le_sum (fun p _ => (ih (portNbr G v p)).2)
        _ = _ := by simp [hitDiff, mul_sub]

open Classical in
private theorem meanHit_commute {V : Type} [Fintype V] {D : ℕ} (G : PortGraph V D)
    {L : ℕ} (hL : 0 < L) (hpos : ∀ v, 0 < G.degree v) (hdiv : ∀ v, G.degree v ∣ L)
    {x y : V} (hxy : x ≠ y) (p : Fin (G.degree x)) (hp : portNbr G x p = y) (T : ℕ) :
    meanHit G L T x y + meanHit G L T y x ≤ ∑ v : V, (G.degree v : ℝ) := by
  let F := hitDiff G L T x y
  let F' := hitDiff G L (T + 1) x y
  have hg : F x ≤ F' x := by
    simpa [F, F', hitDiff, meanHit_at_target] using meanHit_grow G hL T x y
  have hsum : (G.degree x : ℝ) * F' x - (∑ q : Fin (G.degree x), F (portNbr G x q)) =
      (G.degree x : ℝ) + ∑ q : Fin (G.degree x), meanHit G L T (portNbr G x q) x := by
    simp only [F, F', hitDiff, meanHit_at_target, sub_zero, Finset.sum_sub_distrib]
    rw [meanHit_step G hL T x y hxy (hpos x) (hdiv x)]
    ring
  have hle : F x - F y ≤ ∑ q : Fin (G.degree x), (F x - F (portNbr G x q)) := by
    have h := Finset.single_le_sum (f := fun q => F x - F (portNbr G x q))
      (fun q _ => sub_nonneg.mpr (hitDiff_extremes G hL hpos hdiv x y T (portNbr G x q)).2)
      (Finset.mem_univ p)
    rwa [hp] at h
  have heq : meanHit G L T x y + meanHit G L T y x = F x - F y := by
    simp [F, hitDiff, meanHit_at_target, sub_neg_eq_add]
  rw [heq]
  calc
    F x - F y ≤ ∑ q : Fin (G.degree x), (F x - F (portNbr G x q)) := hle
    _ = (G.degree x : ℝ) * F x - (∑ q : Fin (G.degree x), F (portNbr G x q)) := by
      simp [Finset.sum_sub_distrib]
    _ ≤ (G.degree x : ℝ) * F' x - (∑ q : Fin (G.degree x), F (portNbr G x q)) :=
      sub_le_sub_right (mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg _)) _
    _ ≤ _ := by
      rw [hsum]
      exact meanHit_neighbor_bound G hL hpos hdiv T x

open Classical in
private theorem edge_commute_count {V : Type} [Fintype V] {D : ℕ} (G : PortGraph V D)
    (H : SimpleGraph V)
    (hH : ∀ v w, H.Adj v w ↔ ∃ p : Fin D, p.val < G.degree v ∧ G.nbr v p = w)
    (hc : H.Connected) (L : ℕ) (hL : ∀ d, 1 ≤ d → d ≤ Fintype.card V → d ∣ L)
    (x y : V) (hxy : H.Adj x y) (T : ℕ) :
      (∑ f : Fin T → Fin L,
        (((Finset.range T).filter (fun j => ∀ i ≤ j,
            DelayRows.follow G x ((List.ofFn (fun k => (f k : ℕ))).take i) ≠ y)).card +
          ((Finset.range T).filter (fun j => ∀ i ≤ j,
            DelayRows.follow G y ((List.ofFn (fun k => (f k : ℕ))).take i) ≠ x)).card))
        ≤ Fintype.card V * (Fintype.card V - 1) * L ^ T := by
  by_cases h : L = 0
  · subst L
    cases T with
    | zero => simp
    | succ T =>
      let _ : IsEmpty (Fin (T + 1) → Fin 0) := ⟨fun g => Fin.elim0 (g 0)⟩
      simp
  have hL' : 0 < L := Nat.pos_of_ne_zero h
  have hpos (v : V) : 0 < G.degree v := by
    obtain ⟨b, hb⟩ : ∃ b, v ≠ b := by
      by_cases hv : v = x
      · exact ⟨y, hv.trans_ne hxy.ne⟩
      · exact ⟨x, hv⟩
    obtain ⟨q⟩ := hc v b
    cases q with
    | nil => exact (hb rfl).elim
    | cons h1 _ =>
      obtain ⟨p, hp, -⟩ := (hH _ _).mp h1
      exact Nat.zero_lt_of_lt hp
  have hdeg (v : V) : G.degree v ≤ Fintype.card V - 1 := degree_le_simple G H hH v
  have hdiv (v : V) : G.degree v ∣ L :=
    hL _ (hpos v) ((hdeg v).trans (Nat.sub_le _ _))
  obtain ⟨p, hp, hpy⟩ := (hH _ _).mp hxy
  have he : portNbr G x ⟨p.val, hp⟩ = y := hpy
  have hh := meanHit_commute G hL' hpos hdiv hxy.ne ⟨p.val, hp⟩ he T
  have hsum : (∑ v : V, (G.degree v : ℝ)) ≤
      (Fintype.card V : ℝ) * ((Fintype.card V - 1 : ℕ) : ℝ) := by
    calc
      (∑ v : V, (G.degree v : ℝ)) ≤ ∑ _v : V, ((Fintype.card V - 1 : ℕ) : ℝ) :=
        Finset.sum_le_sum (fun v _ => by exact_mod_cast hdeg v)
      _ = _ := by simp
  have hu := hh.trans hsum
  have hd : 0 < (L : ℝ) ^ T := by exact pow_pos (by exact_mod_cast hL') _
  unfold meanHit at hu
  rw [← add_div] at hu
  have he' := (div_le_iff₀ hd).mp hu
  rw [Finset.sum_add_distrib]
  have hc' (a b : V) : (∑ f : Fin T → Fin L,
      ((Finset.range T).filter (fun j => ∀ i ≤ j,
        DelayRows.follow G a ((List.ofFn (fun k => (f k : ℕ))).take i) ≠ b)).card) =
      totalTime G L T a [b] := by
    simp only [totalTime, targetTime_single, List.length_ofFn]
  rw [hc', hc']
  exact_mod_cast he'

/-- **Cover bound in counting form.** Among the sequences `x : Fin (r * (2 n^3)) → Fin L`
(`n = card V`, every degree `d ≤ n` divides `L`), at most a `2^-r` fraction leave some node
unvisited by every prefix of the walk `DelayRows.follow G s`. -/
theorem cover_count {V : Type} [Fintype V] {D : ℕ} (G : PortGraph V D) (H : SimpleGraph V)
    (hH : ∀ v w, H.Adj v w ↔ ∃ p : Fin D, p.val < G.degree v ∧ G.nbr v p = w) (hc : H.Connected)
    (L : ℕ) (hL : ∀ d, 1 ≤ d → d ≤ Fintype.card V → d ∣ L) (r : ℕ) (s : V) :
    2 ^ r * Nat.card {x : Fin (r * (2 * Fintype.card V ^ 3)) → Fin L //
      ∃ v : V, ∀ j ≤ r * (2 * Fintype.card V ^ 3),
        DelayRows.follow G s ((List.ofFn (fun i => (x i : ℕ))).take j) ≠ v}
      ≤ L ^ (r * (2 * Fintype.card V ^ 3)) := by
  classical
  exact cover_count_of_pieces G H L
    (fun u v huv T => edge_commute_count G H hH hc L hL u v huv T)
    (exists_cover_tour H hc)
    (fun T v tour hs => seq_hit_count G L T v tour hs)
    (fun T hOne r v => blocks_count G L T hOne r v) r s

end MobilityMatters.Survey.Rendezvous.Rows.KowalskiUXSCover

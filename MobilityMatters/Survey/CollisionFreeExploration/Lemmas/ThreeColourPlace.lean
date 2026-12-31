module

public import MobilityMatters.Survey.CollisionFreeExploration.Lemmas.ThreeColourAlgo

@[expose] public section

/-!
# Collision-free exploration with three pebble colours: the placement

Hub task 494 (split), lemma file of the family `collision-free-exploration`
([Das2025Collisionfree] §2.2, Theorem 2.2, p. 28). On every admitted instance the pebbles of
`ThreeColourAlgo.algo3` meet the contract `Good` for X on one start node and Y on the other.

Proof (hub task 653). Star case (`tpStar`): a start node `y` of degree `n - 1` is Y; its
colour makes `x` sit at a scan index `iq ≥ 1`, the neighbour before `x` gets `1` (or `3`); if
`x` has degree `n - 1` (case b) nothing else is pebbled, otherwise (case a) `x` gets `3` and a
neighbour `b` of `y` that is not a neighbour of `x` (`tpNonadj`) gets `2` (or `3`).
General case (`tpGen`): with `f` the first-visit order of `E(x)` (`eWalk_first`) and `z_x` a
node of largest `f` (`tpFar`, at the largest distance from `x`, so not a neighbour of `x`,
`tpFar_nadj`), one of the two role assignments has a walk from `y` to `z_x` avoiding `x`
(`tpSep`: otherwise `ecc y ≥ d + ecc x` and `ecc x ≥ d + ecc y`). A shortest such list `P`
(`tpShort`) has no repeated node, no chord, and every node off `P` other than `x` is adjacent
to path nodes within a window of three (`tpRep`, `tpChord`, `tpWin`, shortcut arguments via
`tpGlue`); hence `Σ_P deg ≤ 3 n` (`tpCost`, counting the edges at each node). Colour `2` on a
path node exactly when its port to `x` is below its port to the next path node, else `1`;
pebble `3` on the off-path node other than `x` with the largest `f` (or on `x` when there is
none). `E(x)` first visits every such node no later, and `z_x` strictly later (corrected
contract of hub task 652).

| source | Lean name | status |
|---|---|---|
| the placement of the protocol exists | `placement_exists` | PROVED |
| the pebbles of the run meet the contract | `pebbles_good` | PROVED |
-/

namespace MobilityMatters.Survey.CollisionFreeExploration.ThreeColourPlace

open MobilityMatters.Assemble.CollisionFree
open MobilityMatters.Survey.CollisionFreeExploration.Models
open MobilityMatters.Survey.CollisionFreeExploration.ThreeColourAlgo

/-! ## Adjacency and neighbours under the ports -/

/-- Port adjacency implies adjacency in `g.toSimpleGraph`. Under `hp : g.PortsOk`, the hypothesis `h : Adj g u v` gives a port `p` below `g.deg u` with `g.nbr u p = v`, and the conclusion is `g.toSimpleGraph.Adj u v`. -/
theorem tpAdj_sg (g : CFGraph) (hp : g.PortsOk) {u v : Fin g.n} (h : Adj g u v) :
    g.toSimpleGraph.Adj u v := by
  obtain ⟨p, hpd, rfl⟩ := h
  exact tcPort_adj g hp hpd

/-- Adjacency in `g.toSimpleGraph` gives port adjacency. Under `hp : g.PortsOk`, the hypothesis `h : g.toSimpleGraph.Adj u v` yields the conclusion `Adj g u v`, i.e. a port below `g.deg u` whose neighbour is `v`. -/
theorem tpSg_adj (g : CFGraph) (hp : g.PortsOk) {u v : Fin g.n}
    (h : g.toSimpleGraph.Adj u v) : Adj g u v := tcAdj_port g hp h

/-- Port adjacency is symmetric. Under `hp : g.PortsOk`, the hypothesis `h : Adj g u v` yields `Adj g v u`, via adjacency in `g.toSimpleGraph` and its symmetry. -/
theorem tpAdj_symm (g : CFGraph) (hp : g.PortsOk) {u v : Fin g.n} (h : Adj g u v) :
    Adj g v u :=
  tpSg_adj g hp (tpAdj_sg g hp h).symm

/-- Adjacent nodes are distinct. Under `hp : g.PortsOk`, the hypothesis `h : Adj g u v` yields `u ≠ v`, since adjacency in `g.toSimpleGraph` excludes a node being adjacent to itself. -/
theorem tpAdj_ne (g : CFGraph) (hp : g.PortsOk) {u v : Fin g.n} (h : Adj g u v) : u ≠ v :=
  (tpAdj_sg g hp h).ne

/-- The neighbours of `u` are counted without duplication. Under `hp : g.PortsOk`, the image of `Finset.range (g.deg u)` under `g.nbr u` has cardinality `g.deg u`: the ports below `g.deg u` give distinct neighbours. -/
theorem tpNbr_image (g : CFGraph) (hp : g.PortsOk) (u : Fin g.n) :
    ((Finset.range (g.deg u)).image (g.nbr u)).card = g.deg u := by
  rw [Finset.card_image_of_injOn, Finset.card_range]
  intro p hp' q hq' e
  exact hp.2.2 u p q (by simpa using hp') (by simpa using hq') e

/-- The neighbours of `u` are all other nodes. Under `hp : g.PortsOk`, the image of `Finset.range (g.deg u)` under `g.nbr u` is a subset of `Finset.univ.erase u`: each port below `g.deg u` leads to a node different from `u`. -/
theorem tpNbr_sub (g : CFGraph) (hp : g.PortsOk) (u : Fin g.n) :
    (Finset.range (g.deg u)).image (g.nbr u) ⊆ Finset.univ.erase u := by
  intro v hv
  obtain ⟨p, hp', rfl⟩ := Finset.mem_image.mp hv
  exact Finset.mem_erase.mpr ⟨hp.2.1 u p (Finset.mem_range.mp hp'), Finset.mem_univ _⟩

/-- A node's degree leaves room for the node itself. Under `hp : g.PortsOk`, for `u : Fin g.n` the conclusion is `g.deg u + 1 ≤ g.n`, from the neighbours of `u` being distinct nodes different from `u`. -/
theorem tpDeg_lt (g : CFGraph) (hp : g.PortsOk) (u : Fin g.n) : g.deg u + 1 ≤ g.n := by
  have h := Finset.card_le_card (tpNbr_sub g hp u)
  rw [tpNbr_image g hp u, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    Fintype.card_fin] at h
  have := u.pos
  omega

/-- A node of degree `n - 1` is adjacent to every other node. -/
theorem tpFull (g : CFGraph) (hp : g.PortsOk) (u : Fin g.n) (hu : g.deg u + 1 = g.n)
    (v : Fin g.n) (hv : v ≠ u) : ∃ p, p < g.deg u ∧ g.nbr u p = v := by
  have heq : (Finset.range (g.deg u)).image (g.nbr u) = Finset.univ.erase u := by
    apply Finset.eq_of_subset_of_card_le (tpNbr_sub g hp u)
    rw [tpNbr_image g hp u, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Fintype.card_fin]
    omega
  have hm : v ∈ Finset.univ.erase u := Finset.mem_erase.mpr ⟨hv, Finset.mem_univ _⟩
  rw [← heq] at hm
  obtain ⟨p, hp', e⟩ := Finset.mem_image.mp hm
  exact ⟨p, Finset.mem_range.mp hp', e⟩

/-- A node of degree other than `n - 1` has a non-neighbour. -/
theorem tpNonadj (g : CFGraph) (hp : g.PortsOk) (u : Fin g.n) (hu : g.deg u + 1 ≠ g.n) :
    ∃ v, v ≠ u ∧ ¬ Adj g v u := by
  by_contra hcon
  push Not at hcon
  have hsub : Finset.univ.erase u ⊆ (Finset.range (g.deg u)).image (g.nbr u) := by
    intro v hv
    obtain ⟨p, hpd, hpe⟩ := hcon v (Finset.mem_erase.mp hv).1
    have hb := hp.1 v p hpd
    rw [hpe] at hb
    exact Finset.mem_image.mpr ⟨g.back v p, Finset.mem_range.mpr hb.1, hb.2.1⟩
  have h := Finset.card_le_card hsub
  rw [tpNbr_image g hp u, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    Fintype.card_fin] at h
  have := tpDeg_lt g hp u
  omega

/-! ## The star case -/

/-- A scan index below `d` gives a port below `d`. For `scanPort c d i`, which is `i` when `c ≠ 2` and `d - 1 - i` when `c = 2`, the hypothesis `hi : i < d` yields `scanPort c d i < d`. -/
theorem tpScan_lt {c d i : ℕ} (hi : i < d) : scanPort c d i < d := by
  unfold scanPort; split_ifs <;> omega

/-- Scanning twice returns the original index. For `scanPort c d i`, which reverses the order when `c = 2` and is the identity otherwise, the hypothesis `hi : i < d` yields `scanPort c d (scanPort c d i) = i`. -/
theorem tpScan_inv {c d i : ℕ} (hi : i < d) : scanPort c d (scanPort c d i) = i := by
  unfold scanPort; split_ifs <;> omega

/-- `scanPort c d` is injective on indices below `d`. Under `hi : i < d` and `hj : j < d`, equality `scanPort c d i = scanPort c d j` yields `i = j`; the map is the identity when `c ≠ 2` and the reversal `d - 1 - i` when `c = 2`. -/
theorem tpScan_inj {c d i j : ℕ} (hi : i < d) (hj : j < d)
    (h : scanPort c d i = scanPort c d j) : i = j := by
  unfold scanPort at h; split_ifs at h <;> omega

/-- **The star placement**: Y on a start node `y` of degree `n - 1`. -/
theorem tpStar (g : CFGraph) (hp : g.PortsOk) (hn : 3 ≤ g.n) (x y : Fin g.n) (hxy : x ≠ y)
    (hy : g.deg y + 1 = g.n) : ∃ peb iq, StarOk g peb x y iq := by
  classical
  obtain ⟨q, hq, hqx⟩ := tpFull g hp y hy x hxy
  obtain ⟨c, iq, hc, hiq1, hiqd, hiqx⟩ : ∃ c iq, (c = 1 ∨ c = 2) ∧ 1 ≤ iq ∧ iq < g.deg y ∧
      scanPort c (g.deg y) iq = q := by
    by_cases hq0 : q = 0
    · exact ⟨2, g.deg y - 1, Or.inr rfl, by omega, by omega,
        by unfold scanPort; rw [ite_eq_left rfl]; omega⟩
    · exact ⟨1, q, Or.inl rfl, by omega, hq, by unfold scanPort; rw [ite_eq_right (by decide)]⟩
  have hNy : ∀ i, i < g.deg y → g.nbr y (scanPort c (g.deg y) i) ≠ y :=
    fun i hi => hp.2.1 y _ (tpScan_lt hi)
  have hNinj : ∀ i j, i < g.deg y → j < g.deg y →
      g.nbr y (scanPort c (g.deg y) i) = g.nbr y (scanPort c (g.deg y) j) → i = j :=
    fun i j hi hj e => tpScan_inj hi hj (hp.2.2 y _ _ (tpScan_lt hi) (tpScan_lt hj) e)
  have hNx : g.nbr y (scanPort c (g.deg y) iq) = x := by rw [hiqx, hqx]
  have hNx_iff : ∀ i, i < g.deg y → (g.nbr y (scanPort c (g.deg y) i) = x ↔ i = iq) :=
    fun i hi => ⟨fun e => hNinj i iq hi hiqd (e.trans hNx.symm), fun e => by rw [e]; exact hNx⟩
  have hNpr_iff : ∀ i, i < g.deg y → (g.nbr y (scanPort c (g.deg y) i) =
      g.nbr y (scanPort c (g.deg y) (iq - 1)) ↔ i = iq - 1) :=
    fun i hi => ⟨fun e => hNinj i _ hi (by omega) e, fun e => by rw [e]⟩
  by_cases hx : g.deg x + 1 = g.n
  · -- case b
    obtain ⟨peb, hle, hpy, hpN⟩ : ∃ peb : Fin g.n → ℕ, (∀ v, peb v ≤ 3) ∧ peb y = c ∧
        ∀ i, i < g.deg y → peb (g.nbr y (scanPort c (g.deg y) i)) =
          if i = iq - 1 then 1 else 0 := by
      refine ⟨fun v => if v = y then c else
          if v = g.nbr y (scanPort c (g.deg y) (iq - 1)) then 1 else 0,
        fun v => ?_, by simp, fun i hi => ?_⟩
      · dsimp only; split_ifs <;> omega
      · dsimp only
        rw [ite_eq_right (hNy i hi)]
        simp only [hNpr_iff i hi]
    refine ⟨peb, iq, hle, hy, by rw [hpy]; exact hc, hiq1, hiqd, by rw [hpy]; exact hNx,
      ?_, ?_, Or.inl ⟨hx, ?_, ?_⟩⟩
    · rw [hpy, hpN (iq - 1) (by omega)]; split_ifs <;> omega
    · intro i hi h1 h2; rw [hpy, hpN i hi]; split_ifs <;> omega
    · rw [← hNx, hpN iq hiqd]; split_ifs <;> omega
    · intro i hi h1; rw [hpy, hpN i hi]; split_ifs <;> omega
  · -- case a
    obtain ⟨b, hbx, hbn⟩ := tpNonadj g hp x hx
    have hyx : Adj g y x := ⟨q, hq, hqx⟩
    have hby : b ≠ y := fun e => hbn (by rw [e]; exact hyx)
    obtain ⟨pb, hpb, hpbe⟩ := tpFull g hp y hy b hby
    obtain ⟨ib, hibd, hNb⟩ : ∃ ib, ib < g.deg y ∧ g.nbr y (scanPort c (g.deg y) ib) = b :=
      ⟨_, tpScan_lt hpb, by rw [tpScan_inv hpb, hpbe]⟩
    have hNb_iff : ∀ i, i < g.deg y → (g.nbr y (scanPort c (g.deg y) i) = b ↔ i = ib) :=
      fun i hi => ⟨fun e => hNinj i ib hi hibd (e.trans hNb.symm), fun e => by rw [e]; exact hNb⟩
    have hibq : ib ≠ iq := fun e => hbx (by rw [← hNb, e, hNx])
    obtain ⟨peb, hle, hpy, hpx, hpN⟩ : ∃ peb : Fin g.n → ℕ, (∀ v, peb v ≤ 3) ∧ peb y = c ∧
        peb x = 3 ∧ ∀ i, i < g.deg y → peb (g.nbr y (scanPort c (g.deg y) i)) =
          if i = iq then 3 else if i = iq - 1 then (if i = ib then 3 else 1)
            else if i = ib then 2 else 0 := by
      refine ⟨fun v => if v = y then c else if v = x then 3 else
          if v = g.nbr y (scanPort c (g.deg y) (iq - 1)) then (if v = b then 3 else 1)
            else if v = b then 2 else 0,
        fun v => ?_, by simp, by simp [hxy], fun i hi => ?_⟩
      · dsimp only; split_ifs <;> omega
      · dsimp only
        rw [ite_eq_right (hNy i hi)]
        simp only [hNx_iff i hi, hNpr_iff i hi, hNb_iff i hi]
    refine ⟨peb, iq, hle, hy, by rw [hpy]; exact hc, hiq1, hiqd, by rw [hpy]; exact hNx,
      ?_, ?_, Or.inr ⟨hx, hpx, ib, hibd, hibq, ?_, ?_, ?_⟩⟩
    · rw [hpy, hpN (iq - 1) (by omega)]; split_ifs <;> omega
    · intro i hi h1 h2; rw [hpy, hpN i hi]; split_ifs <;> omega
    · rw [hpy, hpN ib hibd]; split_ifs <;> omega
    · rw [hpy, hNb]; exact hbn
    · intro i hi h1 h2; rw [hpy, hpN i hi]; split_ifs <;> omega

/-! ## Lists of adjacent nodes avoiding `x` -/

/-- Consecutive nodes of the list are adjacent. -/
def Steps (g : CFGraph) (P : List (Fin g.n)) : Prop :=
  ∀ i u v, P[i]? = some u → P[i + 1]? = some v → Adj g u v

/-- A list of adjacent nodes from `y` to `z` avoiding `x`. -/
structure VP (g : CFGraph) (x y z : Fin g.n) (P : List (Fin g.n)) : Prop where
  head : P.head? = some y
  last : P.getLast? = some z
  xn : x ∉ P
  step : Steps g P

/-- Concatenating step-valid lists gives a step-valid list, when the boundary is adjacent. The hypotheses `hA : Steps g A` and `hB : Steps g B` give adjacency inside each part, and `hAB` gives adjacency from the last node of `A` to the first node of `B` whenever both are present; the conclusion is `Steps g (A ++ B)`. -/
theorem tpSteps_append (g : CFGraph) {A B : List (Fin g.n)} (hA : Steps g A) (hB : Steps g B)
    (hAB : ∀ a b, A.getLast? = some a → B.head? = some b → Adj g a b) :
    Steps g (A ++ B) := by
  intro i u v h1 h2
  by_cases hi : i + 1 < A.length
  · rw [List.getElem?_append_left (by omega)] at h1
    rw [List.getElem?_append_left hi] at h2
    exact hA i u v h1 h2
  · by_cases hi' : i + 1 = A.length
    · rw [List.getElem?_append_left (by omega)] at h1
      rw [List.getElem?_append_right (by omega), show i + 1 - A.length = 0 by omega] at h2
      refine hAB u v ?_ ?_
      · rw [List.getLast?_eq_getElem?, show A.length - 1 = i by omega]; exact h1
      · rw [List.head?_eq_getElem?]; exact h2
    · rw [List.getElem?_append_right (by omega)] at h1
      rw [List.getElem?_append_right (by omega),
        show i + 1 - A.length = i - A.length + 1 by omega] at h2
      exact hB _ u v h1 h2

/-- A prefix of a step-valid list is step-valid. The hypothesis `h : Steps g P` yields `Steps g (P.take n)` for every `n`: consecutive entries of the prefix are consecutive entries of `P`. -/
theorem tpSteps_take (g : CFGraph) {P : List (Fin g.n)} (h : Steps g P) (n : ℕ) :
    Steps g (P.take n) := by
  intro i u v h1 h2
  rw [List.getElem?_take] at h1 h2
  by_cases hb : i + 1 < n
  · rw [ite_eq_left hb] at h2
    rw [ite_eq_left (by omega)] at h1
    exact h i u v h1 h2
  · rw [ite_eq_right hb] at h2
    cases h2

theorem tpSteps_drop (g : CFGraph) {P : List (Fin g.n)} (h : Steps g P) (j : ℕ) :
    Steps g (P.drop j) := by
  intro i u v h1 h2
  rw [List.getElem?_drop] at h1 h2
  exact h (j + i) u v h1 h2

theorem tpTake_head {α : Type*} {P : List α} {y : α} (h : P.head? = some y) (n : ℕ)
    (hn : 0 < n) : (P.take n).head? = some y := by
  rw [List.head?_eq_getElem?, List.getElem?_take, ite_eq_left hn, ← List.head?_eq_getElem?]
  exact h

theorem tpTake_last {α : Type*} {P : List α} {i : ℕ} (hi : i < P.length) :
    (P.take (i + 1)).getLast? = P[i]? := by
  rw [List.getLast?_eq_getElem?, List.length_take, List.getElem?_take, ite_eq_left (by omega),
    show min (i + 1) P.length - 1 = i by omega]

theorem tpLt {α : Type*} {P : List α} {j : ℕ} {v : α} (h : P[j]? = some v) : j < P.length :=
  (List.getElem?_eq_some_iff.mp h).1

/-- Gluing a list in front of a suffix of a valid list. -/
theorem tpGlue (g : CFGraph) {x y z : Fin g.n} {P : List (Fin g.n)} (hP : VP g x y z P)
    {j : ℕ} (hj : j < P.length) (A : List (Fin g.n))
    (hAh : A.head? = some y ∨ (A = [] ∧ P[j]? = some y)) (hAx : x ∉ A) (hA : Steps g A)
    (hAP : ∀ a b, A.getLast? = some a → P[j]? = some b → Adj g a b) :
    VP g x y z (A ++ P.drop j) where
  head := by
    rcases hAh with h | ⟨rfl, h⟩
    · rw [List.head?_append, h]; rfl
    · rw [List.nil_append, List.head?_eq_getElem?, List.getElem?_drop, Nat.add_zero]; exact h
  last := by
    have hl := hP.last
    rw [List.getLast?_eq_getElem?] at hl ⊢
    have hlen : (A ++ P.drop j).length = A.length + (P.length - j) := by simp
    rw [hlen, List.getElem?_append_right (by omega), List.getElem?_drop,
      show j + (A.length + (P.length - j) - 1 - A.length) = P.length - 1 by omega]
    exact hl
  xn := by
    rw [List.mem_append]
    rintro (h | h)
    · exact hAx h
    · exact hP.xn (List.mem_of_mem_drop h)
  step := tpSteps_append g hA (tpSteps_drop g hP.step j) (fun a b ha hb => hAP a b ha (by
    rwa [List.head?_eq_getElem?, List.getElem?_drop, Nat.add_zero] at hb))

/-- A shortest list has no repeated node. -/
theorem tpRep (g : CFGraph) {x y z : Fin g.n} {P : List (Fin g.n)}
    (hP : VP g x y z P) (hmin : ∀ Q, VP g x y z Q → P.length ≤ Q.length)
    {i j : ℕ} {u : Fin g.n} (hij : i < j) (hi : P[i]? = some u)
    (hj : P[j]? = some u) : False := by
  have hjl := tpLt hj
  cases i with
  | zero =>
    have hQ := tpGlue g hP hjl [] (Or.inr ⟨rfl, by
        rw [hj, ← hi, ← List.head?_eq_getElem?, hP.head]⟩) (by simp)
      (fun _ _ _ h _ => by simp at h) (fun a _ ha _ => by simp at ha)
    have := hmin _ hQ
    simp only [List.nil_append, List.length_drop] at this
    omega
  | succ i =>
    have hQ := tpGlue g hP hjl (P.take (i + 1)) (Or.inl (tpTake_head hP.head _ (by omega)))
      (fun h => hP.xn (List.mem_of_mem_take h)) (tpSteps_take g hP.step _)
      (fun a b ha hb => by
        rw [tpTake_last (by omega)] at ha
        rw [hj] at hb
        cases hb
        exact hP.step i a u ha hi)
    have := hmin _ hQ
    simp only [List.length_append, List.length_drop, List.length_take] at this
    omega

/-- A shortest list has no chord. -/
theorem tpChord (g : CFGraph) {x y z : Fin g.n} {P : List (Fin g.n)}
    (hP : VP g x y z P) (hmin : ∀ Q, VP g x y z Q → P.length ≤ Q.length)
    {i j : ℕ} {u v : Fin g.n} (hij : i + 2 ≤ j) (hu : P[i]? = some u)
    (hv : P[j]? = some v) : ¬ Adj g u v := by
  intro huv
  have hjl := tpLt hv
  have hQ := tpGlue g hP hjl (P.take (i + 1)) (Or.inl (tpTake_head hP.head _ (by omega)))
    (fun h => hP.xn (List.mem_of_mem_take h)) (tpSteps_take g hP.step _)
    (fun a b ha hb => by
      rw [tpTake_last (by omega), hu] at ha
      rw [hv] at hb
      cases ha; cases hb
      exact huv)
  have := hmin _ hQ
  simp only [List.length_append, List.length_drop, List.length_take] at this
  omega

/-- A node off a shortest list (other than `x`) sees it within a window of three. -/
theorem tpWin (g : CFGraph) (hp : g.PortsOk) {x y z : Fin g.n} {P : List (Fin g.n)}
    (hP : VP g x y z P) (hmin : ∀ Q, VP g x y z Q → P.length ≤ Q.length)
    {w : Fin g.n} (hwx : w ≠ x) {i j : ℕ} {a b : Fin g.n}
    (hij : i + 3 ≤ j) (ha : P[i]? = some a) (hb : P[j]? = some b) (haw : Adj g a w)
    (hbw : Adj g b w) : False := by
  have hjl := tpLt hb
  have hQ := tpGlue g hP hjl (P.take (i + 1) ++ [w])
    (Or.inl (by rw [List.head?_append, tpTake_head hP.head _ (by omega)]; rfl))
    (by
      rw [List.mem_append, List.mem_singleton]
      rintro (h | h)
      · exact hP.xn (List.mem_of_mem_take h)
      · exact hwx h.symm)
    (tpSteps_append g (tpSteps_take g hP.step _) (fun _ _ _ _ h => by simp at h)
      (fun a' b' ha' hb' => by
        rw [tpTake_last (by omega), ha] at ha'
        simp only [List.head?_cons, Option.some.injEq] at hb'
        cases ha'; subst hb'; exact haw))
    (fun a' b' ha' hb' => by
      rw [hb] at hb'
      cases hb'
      simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or,
        Option.some.injEq] at ha'
      subst ha'
      exact tpAdj_symm g hp hbw)
  have := hmin _ hQ
  simp only [List.length_append, List.length_drop, List.length_take, List.length_singleton]
    at this
  omega

/-- **A shortest list** from `y` to `z` avoiding `x`: no repeated node, no chord, windows. -/
theorem tpShort (g : CFGraph) (hp : g.PortsOk) {x y z : Fin g.n} (h : ∃ P, VP g x y z P) :
    ∃ P, VP g x y z P ∧ P.Nodup ∧
      (∀ i j u v, P[i]? = some u → P[j]? = some v → Adj g u v → i + 1 = j ∨ j + 1 = i) ∧
      (∀ w, w ∉ P → w ≠ x → ∀ i j a b, i ≤ j → P[i]? = some a → P[j]? = some b →
        Adj g a w → Adj g b w → j ≤ i + 2) := by
  classical
  have hex : ∃ L, ∃ P, VP g x y z P ∧ P.length = L := by
    obtain ⟨P, hP⟩ := h
    exact ⟨_, P, hP, rfl⟩
  obtain ⟨P, hP, hPl⟩ := Nat.find_spec hex
  have hmin : ∀ Q, VP g x y z Q → P.length ≤ Q.length := fun Q hQ => by
    rw [hPl]; exact Nat.find_min' hex ⟨Q, hQ, rfl⟩
  refine ⟨P, hP, ?_, ?_, ?_⟩
  · rw [List.nodup_iff_getElem?_ne_getElem?]
    intro i j hij hj e
    exact tpRep g hP hmin hij (e.trans (List.getElem?_eq_getElem hj))
      (List.getElem?_eq_getElem hj)
  · intro i j u v hu hv huv
    rcases lt_trichotomy i j with h | rfl | h
    · by_contra hc
      exact tpChord g hP hmin (by omega) hu hv huv
    · rw [hu] at hv
      cases hv
      exact absurd rfl (tpAdj_ne g hp huv)
    · by_contra hc
      exact tpChord g hP hmin (by omega) hv hu (tpAdj_symm g hp huv)
  · intro w _ hwx i j a b hij ha hb haw hbw
    by_contra hc
    exact tpWin g hp hP hmin hwx (by omega) ha hb haw hbw

/-! ## The cost of a shortest list -/

theorem tpSum_list {α : Type*} (h : α → ℕ) : ∀ P : List α,
    (P.map h).sum = ∑ j ∈ Finset.range P.length, (P[j]?.map h).getD 0
  | [] => by simp
  | a :: P => by
    rw [List.map_cons, List.sum_cons, List.length_cons, Finset.sum_range_succ', tpSum_list h P]
    simp [Nat.add_comm]

open Classical in
theorem tpDeg_card (g : CFGraph) (hp : g.PortsOk) (v : Fin g.n) :
    g.deg v = (Finset.univ.filter (fun u => Adj g v u)).card := by
  rw [← tpNbr_image g hp v]
  congr 1
  ext u
  simp only [Finset.mem_image, Finset.mem_range, Finset.mem_filter, Finset.mem_univ, true_and]
  exact Iff.rfl

open Classical in
theorem tpBound (g : CFGraph) {x : Fin g.n} {P : List (Fin g.n)} (hx : x ∉ P)
    (hind : ∀ i j u v, P[i]? = some u → P[j]? = some v → Adj g u v → i + 1 = j ∨ j + 1 = i)
    (hwin : ∀ w, w ∉ P → w ≠ x → ∀ i j a b, i ≤ j → P[i]? = some a → P[j]? = some b →
        Adj g a w → Adj g b w → j ≤ i + 2) (u : Fin g.n) :
    ((Finset.range P.length).filter (fun j => ∃ a, P[j]? = some a ∧ Adj g a u)).card
      + (if u ∈ P then 1 else 0) + (if u = x then 3 else 0) ≤
        3 + (if u = x then P.length else 0) := by
  by_cases hux : u = x
  · subst hux
    rw [ite_eq_right hx, ite_eq_left rfl, ite_eq_left rfl]
    have := Finset.card_filter_le (Finset.range P.length)
      (fun j => ∃ a, P[j]? = some a ∧ Adj g a u)
    rw [Finset.card_range] at this
    omega
  · rw [ite_eq_right hux, ite_eq_right hux]
    by_cases huP : u ∈ P
    · rw [ite_eq_left huP]
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp huP
      have hsub : (Finset.range P.length).filter (fun j => ∃ a, P[j]? = some a ∧ Adj g a u) ⊆
          {i + 1, i - 1} := by
        intro j hj
        obtain ⟨-, a, ha, hau⟩ := Finset.mem_filter.mp hj
        rw [Finset.mem_insert, Finset.mem_singleton]
        rcases hind j i a u ha hi hau with h | h <;> omega
      have := (Finset.card_le_card hsub).trans Finset.card_le_two
      omega
    · rw [ite_eq_right huP]
      rcases ((Finset.range P.length).filter
          (fun j => ∃ a, P[j]? = some a ∧ Adj g a u)).eq_empty_or_nonempty with h | h
      · rw [h]; simp
      · have hsub : (Finset.range P.length).filter (fun j => ∃ a, P[j]? = some a ∧ Adj g a u) ⊆
            Finset.Icc (Finset.min' _ h) (Finset.min' _ h + 2) := by
          intro j hj
          have hmn := Finset.min'_le _ j hj
          obtain ⟨-, a, ha, hau⟩ := Finset.mem_filter.mp hj
          obtain ⟨-, b, hb, hbu⟩ := Finset.mem_filter.mp (Finset.min'_mem _ h)
          exact Finset.mem_Icc.mpr ⟨hmn, hwin u huP hux _ j b a hmn hb ha hbu hau⟩
        have := Finset.card_le_card hsub
        rw [Nat.card_Icc] at this
        omega

open Classical in
/-- **`Σ_P deg ≤ 3 n`** for a list without repetition, chord, and with windows of three. -/
theorem tpCost (g : CFGraph) (hp : g.PortsOk) {x : Fin g.n} {P : List (Fin g.n)}
    (hx : x ∉ P) (hnd : P.Nodup)
    (hind : ∀ i j u v, P[i]? = some u → P[j]? = some v → Adj g u v → i + 1 = j ∨ j + 1 = i)
    (hwin : ∀ w, w ∉ P → w ≠ x → ∀ i j a b, i ≤ j → P[i]? = some a → P[j]? = some b →
        Adj g a w → Adj g b w → j ≤ i + 2) :
    (P.map g.deg).sum ≤ 3 * g.n := by
  rw [tpSum_list g.deg P]
  have hdeg : ∀ j ∈ Finset.range P.length, (P[j]?.map g.deg).getD 0 =
      ∑ u, if (∃ a, P[j]? = some a ∧ Adj g a u) then 1 else 0 := by
    intro j hj
    have hjl := Finset.mem_range.mp hj
    rw [List.getElem?_eq_getElem hjl]
    show g.deg P[j] = _
    rw [tpDeg_card g hp, Finset.card_filter]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    simp
  rw [Finset.sum_congr rfl hdeg, Finset.sum_comm]
  have hb : ∀ u ∈ (Finset.univ : Finset (Fin g.n)),
      (∑ j ∈ Finset.range P.length, if (∃ a, P[j]? = some a ∧ Adj g a u) then 1 else 0)
        + (if u ∈ P then 1 else 0) + (if u = x then 3 else 0) ≤
          3 + (if u = x then P.length else 0) := by
    intro u _
    rw [← Finset.card_filter]
    exact tpBound g hx hind hwin u
  have hs := Finset.sum_le_sum hb
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib] at hs
  have hPl : (∑ u : Fin g.n, if u ∈ P then 1 else 0) = P.length := by
    rw [← Finset.card_filter, ← List.toFinset_card_of_nodup hnd]
    congr 1
    ext u
    simp
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul, hPl] at hs
  omega

/-! ## The far node of `E(x)` and the role lemma -/

/-- A walk avoiding `x` gives a valid list (its support). -/
theorem tpWalk_vp (g : CFGraph) (hp : g.PortsOk) (x : Fin g.n) :
    ∀ {a b : Fin g.n} (W : g.toSimpleGraph.Walk a b), x ∉ W.support → VP g x a b W.support
  | _, _, .nil, hx => ⟨rfl, rfl, hx, fun _ _ _ _ h2 => by simp at h2⟩
  | a, b, .cons h W, hx => by
    have hx' : x ∉ W.support := fun hm =>
      hx (by rw [SimpleGraph.Walk.support_cons]; exact List.mem_cons_of_mem _ hm)
    have ih := tpWalk_vp g hp x W hx'
    rw [SimpleGraph.Walk.support_cons] at hx ⊢
    refine ⟨rfl, ?_, hx, ?_⟩
    · rw [List.getLast?_cons, ih.last]; rfl
    · intro i u v h1 h2
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at h1
        simp only [List.getElem?_cons_succ] at h2
        rw [← List.head?_eq_getElem?, ih.head] at h2
        cases h1
        cases h2
        exact tpSg_adj g hp h
      | succ i =>
        simp only [List.getElem?_cons_succ] at h1 h2
        exact ih.step i u v h1 h2

/-- If no list from `y` to `z` avoids `x`, then `x` lies on a shortest walk. -/
theorem tpSep (g : CFGraph) (hp : g.PortsOk) (hc : g.Connected) (hn : 3 ≤ g.n)
    (x y z : Fin g.n) (h : ¬ ∃ P, VP g x y z P) :
    g.toSimpleGraph.dist y x + g.toSimpleGraph.dist x z ≤ g.toSimpleGraph.dist y z := by
  classical
  obtain ⟨W, hW⟩ := (tcConnected g hp hc hn).exists_walk_length_eq_dist y z
  by_cases hx : x ∈ W.support
  · have e := congrArg SimpleGraph.Walk.length (W.take_spec hx)
    rw [SimpleGraph.Walk.length_append] at e
    have h1 := SimpleGraph.dist_le (W.takeUntil x hx)
    have h2 := SimpleGraph.dist_le (W.dropUntil x hx)
    omega
  · exact absurd ⟨_, tpWalk_vp g hp x W hx⟩ h

/-- **The far node** of `E(v)`: the node `z` first visited last, at the largest distance. -/
theorem tpFar (g : CFGraph) (hp : g.PortsOk) (hc : g.Connected) (hn : 3 ≤ g.n) (v : Fin g.n) :
    ∃ (f : Fin g.n → ℕ) (z : Fin g.n),
      (∀ u, u ≠ v → eNode g v (f u) = u ∧ (eDfs g v (f u)).out = true ∧ f u ≤ 16 * dd g ∧
        ∀ j, j < f u → eNode g v j ≠ u) ∧
      (∀ u, u ≠ v → f u ≤ f z) ∧
      ∀ u, g.toSimpleGraph.dist v u ≤ g.toSimpleGraph.dist v z := by
  classical
  obtain ⟨f, hf, hmono⟩ := eWalk_first g hp hc hn v
  have hne : (Finset.univ.erase v).Nonempty := Finset.card_pos.mp (by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    omega)
  obtain ⟨z, hz, hzmax⟩ := Finset.exists_max_image _ f hne
  have hzv := (Finset.mem_erase.mp hz).1
  have hmax : ∀ u, u ≠ v → f u ≤ f z := fun u hu =>
    hzmax u (Finset.mem_erase.mpr ⟨hu, Finset.mem_univ _⟩)
  refine ⟨f, z, hf, hmax, fun u => ?_⟩
  by_cases hu : u = v
  · rw [hu, SimpleGraph.dist_self]; exact Nat.zero_le _
  · by_contra hlt
    push Not at hlt
    have h1 := hmono z u hzv hu hlt
    have h2 := hmax u hu
    omega

/-- The far node is not a neighbour of `x` when `x` has degree other than `n - 1`. -/
theorem tpFar_nadj (g : CFGraph) (hp : g.PortsOk) (hc : g.Connected) (hn : 3 ≤ g.n)
    {x z : Fin g.n} (hx : g.deg x + 1 ≠ g.n)
    (hz : ∀ u, g.toSimpleGraph.dist x u ≤ g.toSimpleGraph.dist x z) : ¬ Adj g z x := by
  intro hzx
  obtain ⟨b, hbx, hb⟩ := tpNonadj g hp x hx
  have h1 : g.toSimpleGraph.dist x z = 1 :=
    SimpleGraph.dist_eq_one_iff_adj.mpr (tpAdj_sg g hp hzx).symm
  have h2 := hz b
  have h3 : 0 < g.toSimpleGraph.dist x b := (tcConnected g hp hc hn).pos_dist_of_ne hbx.symm
  have h4 : g.toSimpleGraph.dist x b = 1 := by omega
  exact hb (tpAdj_symm g hp (tpSg_adj g hp (SimpleGraph.dist_eq_one_iff_adj.mp h4)))

/-! ## The general placement -/

/-- **The general placement**, given a list from `y` to the far node of `E(x)` avoiding `x`. -/
theorem tpGen (g : CFGraph) (hp : g.PortsOk) (hc : g.Connected) (hn : 3 ≤ g.n)
    {x y z : Fin g.n} (hdx : g.deg x + 1 ≠ g.n) (hdy : g.deg y + 1 ≠ g.n) (f : Fin g.n → ℕ)
    (hf : ∀ u, u ≠ x → eNode g x (f u) = u ∧ (eDfs g x (f u)).out = true ∧
      f u ≤ 16 * dd g ∧ ∀ j, j < f u → eNode g x j ≠ u)
    (hzmax : ∀ u, u ≠ x → f u ≤ f z)
    (hzd : ∀ u, g.toSimpleGraph.dist x u ≤ g.toSimpleGraph.dist x z)
    (hex : ∃ P, VP g x y z P) : ∃ peb, Good g peb x y := by
  classical
  obtain ⟨P, hP, hnd, hind, hwin⟩ := tpShort g hp hex
  have hcost := tpCost g hp hP.xn hnd hind hwin
  have hfar := tpFar_nadj g hp hc hn hdx hzd
  have hzP : z ∈ P := List.mem_iff_getElem?.mpr
    ⟨_, by rw [← List.getLast?_eq_getElem?]; exact hP.last⟩
  have hzx : z ≠ x := fun e => hP.xn (e ▸ hzP)
  obtain ⟨m, hm⟩ : ∃ m, (m = x ∧ ∀ u, u ∉ P → u = x) ∨
      (m ∉ P ∧ m ≠ x ∧ ∀ u, u ∉ P → u ≠ x → f u ≤ f m) := by
    by_cases hS : ∃ u, u ∉ P ∧ u ≠ x
    · have hne : (Finset.univ.filter (fun u => u ∉ P ∧ u ≠ x)).Nonempty := by
        obtain ⟨u, hu⟩ := hS
        exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩⟩
      obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image _ f hne
      have hm' := (Finset.mem_filter.mp hm).2
      exact ⟨m, Or.inr ⟨hm'.1, hm'.2, fun u hu hux =>
        hmax u (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu, hux⟩)⟩⟩
    · push Not at hS
      exact ⟨x, Or.inl ⟨rfl, hS⟩⟩
  let C : Fin g.n → Prop := fun v => ∃ i q p, P[i]? = some v ∧ P[i + 1]? = some (g.nbr v p) ∧
    p < g.deg v ∧ q < g.deg v ∧ g.nbr v q = x ∧ q < p
  let peb : Fin g.n → ℕ := fun v => if v ∈ P then (if C v then 2 else 1)
    else if v = m then 3 else 0
  have hpP : ∀ v, v ∈ P → peb v = if C v then 2 else 1 := fun v hv => ite_eq_left hv
  have hpN : ∀ v, v ∉ P → peb v = if v = m then 3 else 0 := fun v hv => ite_eq_right hv
  have hidx : ∀ (i j : ℕ) (v : Fin g.n), P[i]? = some v → P[j]? = some v → i = j := by
    intro i j v hi hj
    have H := List.nodup_iff_getElem?_ne_getElem?.mp hnd
    rcases lt_trichotomy i j with h | h | h
    · exact absurd (hi.trans hj.symm) (H i j h (tpLt hj))
    · exact h
    · exact absurd (hj.trans hi.symm) (H j i h (tpLt hi))
  refine ⟨peb, Or.inl ⟨P, ?_⟩⟩
  refine
    { le3 := fun v => ?_
      degx := hdx
      degy := hdy
      head := hP.head
      nodup := hnd
      x_notin := hP.xn
      col := fun v => ?_
      step := hP.step
      induced := hind
      dir := ?_
      far := fun z' hz' => ?_
      cost := hcost
      e_stop := ?_ }
  · by_cases hv : v ∈ P
    · rw [hpP v hv]; split_ifs <;> omega
    · rw [hpN v hv]; split_ifs <;> omega
  · by_cases hv : v ∈ P
    · rw [hpP v hv]
      exact ⟨fun _ => hv, fun _ => by split_ifs <;> omega⟩
    · rw [hpN v hv]
      have hne : ¬ ((if v = m then 3 else 0) = 1 ∨ (if v = m then 3 else 0) = 2) := by
        by_cases hvm : v = m
        · rw [ite_eq_left hvm]; omega
        · rw [ite_eq_right hvm]; omega
      exact ⟨fun h => absurd h hne, fun h => absurd h hv⟩
  · intro i u v p q hu hv hpd hpv hq hqx
    have huP : u ∈ P := List.mem_iff_getElem?.mpr ⟨i, hu⟩
    rw [hpP u huP]
    by_cases hC : C u
    · rw [ite_eq_left hC, ite_eq_left rfl]
      obtain ⟨i', q', p', hi', hv', hp'd, hq'd, hq'x, hlt⟩ := hC
      have := hidx _ _ _ hu hi'
      subst this
      have e1 : g.nbr u p = g.nbr u p' := by rw [hpv]; exact Option.some.inj (hv.symm.trans hv')
      have e2 : g.nbr u q = g.nbr u q' := by rw [hqx, hq'x]
      have := hp.2.2 u p p' hpd hp'd e1
      have := hp.2.2 u q q' hq hq'd e2
      omega
    · rw [ite_eq_right hC, ite_eq_right (by decide)]
      have hne : p ≠ q := by
        intro e
        subst e
        rw [hpv] at hqx
        exact hP.xn (by rw [← hqx]; exact List.mem_iff_getElem?.mpr ⟨_, hv⟩)
      by_contra hcon
      exact hC ⟨i, q, p, hu, by rw [hpv]; exact hv, hpd, hq, hqx, by omega⟩
  · rw [hP.last] at hz'
    cases hz'
    exact hfar
  · rcases hm with ⟨rfl, hall⟩ | ⟨hmP, hmx, hmax⟩
    · left
      exact ⟨by rw [hpN _ hP.xn, ite_eq_left rfl], hall⟩
    · right
      obtain ⟨hfm1, hfm2, hfm3, hfm4⟩ := hf m hmx
      obtain ⟨hfz1, -, -, hfz4⟩ := hf z hzx
      have hzm : z ≠ m := fun e => hmP (e ▸ hzP)
      have hlt : f m < f z := by
        rcases lt_or_eq_of_le (hzmax m hmx) with h | h
        · exact h
        · rw [h] at hfm1
          exact absurd (hfz1.symm.trans hfm1) hzm
      refine ⟨by rw [hpN x hP.xn, ite_eq_right hmx.symm], f m, hfm3, hfm2, ?_, ?_, ?_, ?_⟩
      · show peb (eNode g x (f m)) = 3
        rw [hfm1, hpN m hmP, ite_eq_left rfl]
      · intro j z' hj hz'
        rw [hP.last] at hz'
        cases hz'
        exact hfz4 j (by omega)
      · intro j hj _
        show peb (eNode g x j) ≠ 3
        by_cases hjP : eNode g x j ∈ P
        · rw [hpP _ hjP]; split_ifs <;> omega
        · rw [hpN _ hjP, ite_eq_right (hfm4 j hj)]; omega
      · intro u hu
        by_cases hux : u = x
        · exact Or.inl hux
        · exact Or.inr ⟨f u, hmax u hu hux, (hf u hux).1⟩

/-! ## The placement -/

/-- **A placement exists** for X on one start node and Y on the other. -/
theorem placement_exists (w : CFInstance) (hw : WellFormed ax w) :
    ∃ a b : Fin w.k, a ≠ b ∧ ∃ peb, Good w.g peb (w.start a) (w.start b) := by
  classical
  obtain ⟨hp, hc, hinj, hteam, -⟩ := hw
  have hteam' : w.k = 2 ∧ 3 ≤ w.g.n := hteam
  obtain ⟨hk, hn⟩ := hteam'
  have h01 : (⟨0, by omega⟩ : Fin w.k) ≠ ⟨1, by omega⟩ := by simp
  have hs : w.start ⟨0, by omega⟩ ≠ w.start ⟨1, by omega⟩ := fun e => h01 (hinj e)
  by_cases h1 : w.g.deg (w.start ⟨1, by omega⟩) + 1 = w.g.n
  · obtain ⟨peb, iq, h⟩ := tpStar w.g hp hn _ _ hs h1
    exact ⟨_, _, h01, peb, Or.inr ⟨iq, h⟩⟩
  by_cases h0 : w.g.deg (w.start ⟨0, by omega⟩) + 1 = w.g.n
  · obtain ⟨peb, iq, h⟩ := tpStar w.g hp hn _ _ hs.symm h0
    exact ⟨_, _, h01.symm, peb, Or.inr ⟨iq, h⟩⟩
  obtain ⟨f0, z0, hf0, hm0, hd0⟩ := tpFar w.g hp hc hn (w.start ⟨0, by omega⟩)
  obtain ⟨f1, z1, hf1, hm1, hd1⟩ := tpFar w.g hp hc hn (w.start ⟨1, by omega⟩)
  by_cases hA : ∃ P, VP w.g (w.start ⟨0, by omega⟩) (w.start ⟨1, by omega⟩) z0 P
  · exact ⟨_, _, h01, tpGen w.g hp hc hn h0 h1 f0 hf0 hm0 hd0 hA⟩
  by_cases hB : ∃ P, VP w.g (w.start ⟨1, by omega⟩) (w.start ⟨0, by omega⟩) z1 P
  · exact ⟨_, _, h01.symm, tpGen w.g hp hc hn h1 h0 f1 hf1 hm1 hd1 hB⟩
  exfalso
  have e1 := tpSep w.g hp hc hn _ _ _ hA
  have e2 := tpSep w.g hp hc hn _ _ _ hB
  have e3 := hd1 z0
  have e4 := hd0 z1
  have e5 := SimpleGraph.dist_comm (G := w.g.toSimpleGraph) (u := w.start ⟨0, by omega⟩)
    (v := w.start ⟨1, by omega⟩)
  have e6 := (tcConnected w.g hp hc hn).pos_dist_of_ne hs
  omega

/-- **The pebbles of the run meet the contract** (the oracle chooses such a placement). -/
theorem pebbles_good (w : CFInstance) (hw : WellFormed ax w) :
    ∃ a b : Fin w.k, a ≠ b ∧ Good w.g (pebbles algo3 w) (w.start a) (w.start b) := by
  classical
  have hk2 : w.k = 2 := hw.2.2.2.1.1
  have hk : 2 ≤ w.k := by omega
  have hpeb : pebbles algo3 w = oracle3 w := rfl
  rw [hpeb]
  have hne : (⟨0, by omega⟩ : Fin w.k) ≠ ⟨1, by omega⟩ := by simp
  by_cases h0 : ∃ peb, Good w.g peb (w.start ⟨0, by omega⟩) (w.start ⟨1, by omega⟩)
  · refine ⟨_, _, hne, ?_⟩
    have e : oracle3 w = Classical.choose h0 := by
      unfold oracle3; simp only [hk, h0, ↓reduceDIte]
    rw [e]; exact Classical.choose_spec h0
  · by_cases h1 : ∃ peb, Good w.g peb (w.start ⟨1, by omega⟩) (w.start ⟨0, by omega⟩)
    · refine ⟨_, _, hne.symm, ?_⟩
      have e : oracle3 w = Classical.choose h1 := by
        unfold oracle3; simp only [hk, h0, h1, ↓reduceDIte]
      rw [e]; exact Classical.choose_spec h1
    · exfalso
      obtain ⟨a, b, hab, peb, hg⟩ := placement_exists w hw
      have ha := a.isLt
      have hb := b.isLt
      have hab' : a.val ≠ b.val := fun e => hab (Fin.ext e)
      rcases (by omega : (a.val = 0 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 0)) with
        ⟨e1, e2⟩ | ⟨e1, e2⟩
      · rw [show a = ⟨0, by omega⟩ from Fin.ext e1, show b = ⟨1, by omega⟩ from Fin.ext e2]
          at hg
        exact h0 ⟨peb, hg⟩
      · rw [show a = ⟨1, by omega⟩ from Fin.ext e1, show b = ⟨0, by omega⟩ from Fin.ext e2]
          at hg
        exact h1 ⟨peb, hg⟩

end MobilityMatters.Survey.CollisionFreeExploration.ThreeColourPlace

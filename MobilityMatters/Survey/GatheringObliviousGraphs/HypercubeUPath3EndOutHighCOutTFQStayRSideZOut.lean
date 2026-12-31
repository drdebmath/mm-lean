module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.HypercubeRr
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.DupZmOccTwoHyp

@[expose] public section

/-!
# Hypercubes, round robin: a three-node path, dimension at least 4, the far robot moved along b or f, the end robot of Z moves along a fresh coordinate

Source: [Cicerone2025Gathering] Theorem 3 p.7, Corollary 1 p.8, §5.2 p.9, §3 p.4 (an occupancy
is gatherable if one algorithm gathers all its placements).  Subtask of #2045
(`path3_bad_endOut_high_cOut_tOut_qStay_rSide`, `HypercubeUPath3EndOutHighCOutTFQStayRSide.lean`), split by the answers of the rule
at the views `Z` (robot at the end `flipR y b`, frame `1`, occupied `flipR (flipR (flipR y a) g) f`,
`flipR y b`, `flipR y f`) and `M` (robot at the middle `flipR y f`, same occupancy): here the end robot of Z moves along a fresh coordinate.

| Source | Lean name | Status |
| --- | --- | --- |
| Corollary 1 p.8, dimension at least 4, the end robot of Z moves along a fresh coordinate | `path3_bad_endOut_high_cOut_tOut_qStay_rSide_zOut` | PROVED (the answer `hZ` is not needed: a round-robin adversary on three single robots from `![x, z, y]` keeps them ungathered using only `hA`, `hE`, `hC`; argument copied from the sibling #2225 `..._zMid` under the prefix `zo`) |
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeUPath3EndOutHighCOutTFQStayRSideZOut

open MobilityMatters.Formalization
open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs

/-- The word `p` with the coordinate `i` flipped. -/
def flipR {d : ℕ} (p : Fin d → Bool) (i : Fin d) : Fin d → Bool :=
  fun l => xor (p l) (decide (l = i))

/-- `zoWord d` is the type of hypercube words on the coordinates `Fin d`, namely `Fin d → Bool`: a word assigns a `Bool` to each coordinate `l : Fin d`. -/
abbrev zoWord (d : ℕ) := Fin d → Bool

/-- Flipping the coordinate `i` twice leaves the word `p` unchanged: for `p : zoWord d` and `i : Fin d`, `flipR (flipR p i) i = p`. -/
private theorem zo_cancel {d : ℕ} (p : zoWord d) (i : Fin d) :
    flipR (flipR p i) i = p := by
  funext l
  change xor (xor (p l) (decide (l = i))) (decide (l = i)) = p l
  cases p l <;> cases (decide (l = i)) <;> rfl

/-- Flipping two coordinates commutes: for `p : zoWord d` and `i j : Fin d`, flipping `i` and then `j` gives the same word as flipping `j` and then `i`, namely `flipR (flipR p i) j = flipR (flipR p j) i`. -/
private theorem zo_commute {d : ℕ} (p : zoWord d) (i j : Fin d) :
    flipR (flipR p i) j = flipR (flipR p j) i := by
  funext l
  change xor (xor (p l) (decide (l = i))) (decide (l = j)) =
    xor (xor (p l) (decide (l = j))) (decide (l = i))
  cases p l <;> cases (decide (l = i)) <;> cases (decide (l = j)) <;> rfl

/-- Flipping any coordinate `i` changes the word: for `p : zoWord d` and `i : Fin d`, `flipR p i ≠ p`. -/
private theorem zo_flip_ne {d : ℕ} (p : zoWord d) (i : Fin d) :
    flipR p i ≠ p := by
  intro h
  have hh := congrFun h i
  cases hb : p i <;> simp [flipR, hb] at hh

/-- For a fixed word `p : zoWord d`, the map `flipR p : Fin d → zoWord d` is injective: distinct coordinates `i` and `j` give distinct words `flipR p i` and `flipR p j`. -/
private theorem zo_flip_injective {d : ℕ} (p : zoWord d) :
    Function.Injective (flipR p) := by
  intro i j h
  by_contra hij
  have hh := congrFun h i
  cases hb : p i <;> simp [flipR, hb, hij] at hh

/-- `zoNear p q` says that the words `p` and `q` differ by a single coordinate flip: there exists `i : Fin d` with `flipR p i = q`. -/
def zoNear {d : ℕ} (p q : zoWord d) : Prop :=
  ∃ i, flipR p i = q

/-- `zoTwo p q` says that `q` is obtained from `p` by flipping two distinct coordinates `i` and `j`: there exist `i j : Fin d` with `i ≠ j` and `flipR (flipR p i) j = q`. -/
def zoTwo {d : ℕ} (p q : zoWord d) : Prop :=
  ∃ i j, i ≠ j ∧ flipR (flipR p i) j = q

/-- The relation `zoNear` is symmetric: for `p q : zoWord d`, `zoNear p q` implies `zoNear q p`. -/
private theorem zo_near_symm {d : ℕ} {p q : zoWord d} :
    zoNear p q → zoNear q p := by
  rintro ⟨i, rfl⟩
  exact ⟨i, zo_cancel p i⟩

/-- The relation `zoTwo` is symmetric: for `p q : zoWord d`, `zoTwo p q` implies `zoTwo q p`. -/
private theorem zo_two_symm {d : ℕ} {p q : zoWord d} :
    zoTwo p q → zoTwo q p := by
  rintro ⟨i, j, hij, rfl⟩
  exact ⟨j, i, hij.symm, by simp only [zo_cancel]⟩

/-- Flipping two distinct coordinates changes the word: for `p : zoWord d` and `i j : Fin d` with `hij : i ≠ j`, `flipR (flipR p i) j ≠ p`. -/
private theorem zo_two_ne {d : ℕ} (p : zoWord d) {i j : Fin d} (hij : i ≠ j) :
    flipR (flipR p i) j ≠ p := by
  intro h
  have hh := congrFun h i
  cases hb : p i <;> simp [flipR, hb, hij] at hh

/-- Flipping two distinct coordinates never yields a word near the original: for `p : zoWord d` and `i j : Fin d` with `hij : i ≠ j`, `¬ zoNear p (flipR (flipR p i) j)`. -/
private theorem zo_two_not_near {d : ℕ} (p : zoWord d) {i j : Fin d} (hij : i ≠ j) :
    ¬ zoNear p (flipR (flipR p i) j) := by
  rintro ⟨k, hk⟩
  have hi : i = k := by
    by_contra hn
    have hh := congrFun hk i
    cases hb : p i <;> simp [flipR, hb, hn, hij] at hh
  have hj : j = k := by
    by_contra hn
    have hh := congrFun hk j
    cases hb : p j <;> simp [flipR, hb, hn, hij.symm] at hh
  exact hij (hi.trans hj.symm)

/-- For `p : zoWord d` and coordinates `i j k : Fin d` with `hij : i ≠ j`, `hki : k ≠ i` and `hkj : k ≠ j`, the word obtained by flipping `i` and `j` and the word obtained by flipping `k` are not near: `¬ zoNear (flipR (flipR p i) j) (flipR p k)`. -/
private theorem zo_out_not_near {d : ℕ} (p : zoWord d) {i j k : Fin d}
    (hij : i ≠ j) (hki : k ≠ i) (hkj : k ≠ j) :
    ¬ zoNear (flipR (flipR p i) j) (flipR p k) := by
  intro h
  obtain ⟨l, hl⟩ := zo_near_symm h
  have hkl : k ≠ l := by
    rintro rfl
    rw [zo_cancel] at hl
    exact zo_two_ne p hij hl.symm
  have hh := congrFun hl k
  cases hb : p k <;> simp [flipR, hb, hkl, hki, hkj] at hh

/-- If `p ≠ q`, `s` is near `p` and `q` is near `s`, then `q` is obtained from `p` by flipping two distinct coordinates: `zoTwo p q`. -/
private theorem zo_near_near {d : ℕ} {p q s : zoWord d}
    (hn : p ≠ q) (hps : zoNear p s) (hsq : zoNear s q) : zoTwo p q := by
  obtain ⟨i, rfl⟩ := hps
  obtain ⟨j, hj⟩ := hsq
  refine ⟨i, j, ?_, hj⟩
  rintro rfl
  exact hn (by simpa only [zo_cancel] using hj)

/-- `zoPair c p q` says that the range of `c : Fin 3 → zoWord d` is exactly the two words `p` and `q`: for every word `w`, `w` occurs among the values of `c` if and only if `p = w` or `q = w`. -/
def zoPair {d : ℕ} (c : Fin 3 → zoWord d) (p q : zoWord d) : Prop :=
  ∀ w, (∃ j, c j = w) ↔ p = w ∨ q = w

/-- `zoTriple c p q r` says that the range of `c : Fin 3 → zoWord d` is exactly the three words `p`, `q` and `r`: for every word `w`, `w` occurs among the values of `c` if and only if `p = w`, `q = w` or `r = w`. -/
def zoTriple {d : ℕ} (c : Fin 3 → zoWord d) (p q r : zoWord d) : Prop :=
  ∀ w, (∃ j, c j = w) ↔ p = w ∨ q = w ∨ r = w

/-- For `p q w : α`, the two-entry vector `![p, q]` contains `w` among its entries if and only if `p = w` or `q = w`. -/
private theorem zo_occ_two {α : Type*} (p q w : α) :
    (∃ j : Fin 2, (![p, q] : Fin 2 → α) j = w) ↔ p = w ∨ q = w := MobilityMatters.Survey.GatheringObliviousGraphs.Shared.dup_occ_two p q w

/-- For `p q r w : α`, the three-entry vector `![p, q, r]` contains `w` among its entries if and only if `p = w`, `q = w` or `r = w`. -/
private theorem zo_occ_three {α : Type*} (p q r w : α) :
    (∃ j : Fin 3, (![p, q, r] : Fin 3 → α) j = w) ↔ p = w ∨ q = w ∨ r = w := MobilityMatters.Survey.GatheringObliviousGraphs.Shared.dup_occ_three p q r w

/-- The no-multiplicity view `hview .none c p π` at the word `z` is `1` when the framed word `hframe p π z` occurs among the values of `c`, and `0` otherwise. -/
private theorem zo_view_none {d k : ℕ} (c : Fin k → zoWord d) (p : zoWord d)
    (π : Equiv.Perm (Fin d)) (z : zoWord d) :
    hview .none c p π z = if ∃ r, c r = hframe p π z then 1 else 0 := by
  show min (hcount c (hframe p π z)) 1 = _
  unfold hcount
  split_ifs with h
  · obtain ⟨r, hr⟩ := h
    have : 0 < (Finset.univ.filter (fun j => c j = hframe p π z)).card :=
      Finset.card_pos.mpr ⟨r, by simp [hr]⟩
    omega
  · have : Finset.univ.filter (fun j => c j = hframe p π z) = ∅ :=
      Finset.filter_eq_empty_iff.mpr (fun r _ hr => h ⟨r, hr⟩)
    simp [this]

/-- `zoMap p y π` re-roots words at `y` and re-orients them by the permutation `π`: at coordinate `l`, its value is `xor (p l) (xor (y (π.symm l)) (w (π.symm l)))`. In particular it sends `y` to `p` (see `zo_map_origin`) and transports flips by `π` (see `zo_map_flip`). -/
def zoMap {d : ℕ} (p y : zoWord d) (π : Equiv.Perm (Fin d))
    (w : zoWord d) : zoWord d :=
  fun l => xor (p l) (xor (y (π.symm l)) (w (π.symm l)))

/-- For a permutation `π` of `Fin d` and coordinates `l i`, the test `π.symm l = i` holds exactly when `l = π i`. -/
private theorem zo_coord {d : ℕ} (π : Equiv.Perm (Fin d)) (l i : Fin d) :
    decide (π.symm l = i) = decide (l = π i) := by
  have he : π.symm l = i ↔ l = π i := by
    constructor
    · intro h
      exact (π.apply_symm_apply l).symm.trans (congrArg π h)
    · intro h
      exact (congrArg π.symm h).trans (π.symm_apply_apply i)
  by_cases h : l = π i
  · have h' := he.mpr h
    simp [h]
  · have h' : π.symm l ≠ i := fun hi => h (he.mp hi)
    simp [h', h]

/-- The map `zoMap p y π` sends the origin word `y` to `p`. -/
private theorem zo_map_origin {d : ℕ} (p y : zoWord d) (π : Equiv.Perm (Fin d)) :
    zoMap p y π y = p := by
  funext l
  change xor (p l) (xor (y (π.symm l)) (y (π.symm l))) = p l
  cases p l <;> cases y (π.symm l) <;> rfl

/-- Flipping coordinate `i` before applying `zoMap p y π` is the same as applying `zoMap p y π` first and then flipping coordinate `π i`. -/
private theorem zo_map_flip {d : ℕ} (p y w : zoWord d) (π : Equiv.Perm (Fin d)) (i : Fin d) :
    zoMap p y π (flipR w i) = flipR (zoMap p y π w) (π i) := by
  have assoc (a b c x : Bool) : xor a (xor b (xor c x)) = xor (xor a (xor b c)) x := by
    cases a <;> cases b <;> cases c <;> cases x <;> rfl
  funext l
  simp only [zoMap, flipR, zo_coord π l i]
  exact assoc _ _ _ _

/-- `zoMap p y π` transports the frame at `y` with the identity permutation to the frame at `p` with the permutation `π`: `zoMap p y π (hframe y 1 z) = hframe p π z`. -/
private theorem zo_map_frame {d : ℕ} (p y : zoWord d) (π : Equiv.Perm (Fin d))
    (z : zoWord d) :
    zoMap p y π (hframe y 1 z) = hframe p π z := by
  funext l
  change xor (p l) (xor (y (π.symm l)) (xor (y (π.symm l)) (z (π.symm l)))) =
    xor (p l) (z (π.symm l))
  cases p l <;> cases y (π.symm l) <;> cases z (π.symm l) <;> rfl

/-- For any words `p y : zoWord d` and permutation `π` of `Fin d`, the map `zoMap p y π` is injective. -/
private theorem zo_map_injective {d : ℕ} (p y : zoWord d) (π : Equiv.Perm (Fin d)) :
    Function.Injective (zoMap p y π) := by
  have cancel (a b x z : Bool) (h : xor a (xor b x) = xor a (xor b z)) : x = z := by
    cases a <;> cases b <;> cases x <;> cases z <;> first | rfl | cases h
  intro v w h
  funext j
  have hh := congrFun h (π j)
  simp only [zoMap, Equiv.symm_apply_apply] at hh
  exact cancel _ _ _ _ hh

/-- If `hc` says that the words occurring among the values of `c` are exactly the `zoMap p y π`-images of the words occurring among the values of `c'`, then the no-multiplicity views agree: at the robot's word `p` with frame `π`, the configuration `c` gives the same view as at the word `y` with the identity frame, for the configuration `c'`. -/
private theorem zo_view_image {d k : ℕ} (c : Fin 3 → zoWord d) (c' : Fin k → zoWord d)
    (p y : zoWord d) (π : Equiv.Perm (Fin d))
    (hc : ∀ w, (∃ j, c j = w) ↔ ∃ j, zoMap p y π (c' j) = w) :
    hview .none c p π = hview .none c' y 1 := by
  classical
  funext z
  rw [zo_view_none, zo_view_none, ← zo_map_frame p y π z]
  have he : (∃ j, c j = zoMap p y π (hframe y 1 z)) ↔ ∃ j, c' j = hframe y 1 z := by
    rw [hc]
    constructor
    · rintro ⟨j, hj⟩
      exact ⟨j, zo_map_injective p y π hj⟩
    · rintro ⟨j, hj⟩
      exact ⟨j, congrArg (zoMap p y π) hj⟩
  simp only [he]

/-- If `hc` says that `c` has exactly the two `zoMap p y π`-images of `v` and `w` (as recorded by `zoPair`), then the no-multiplicity view of `c` at `p` with frame `π` equals the view of the two-entry configuration `![v, w]` at `y` with the identity frame. -/
private theorem zo_view_pair {d : ℕ} (c : Fin 3 → zoWord d)
    (p y : zoWord d) (π : Equiv.Perm (Fin d)) (v w : zoWord d)
    (hc : zoPair c (zoMap p y π v) (zoMap p y π w)) :
    hview .none c p π = hview .none ![v, w] y 1 := by
  apply zo_view_image
  intro z
  have he : (fun j : Fin 2 => zoMap p y π ((![v, w] : Fin 2 → zoWord d) j)) =
      ![zoMap p y π v, zoMap p y π w] := by
    funext j
    fin_cases j <;> rfl
  change _ ↔ ∃ j, (fun l : Fin 2 => zoMap p y π ((![v, w] : Fin 2 → zoWord d) l)) j = z
  rw [he, zo_occ_two]
  exact hc z

/-- If `hc` says that `c` has exactly the three `zoMap p y π`-images of `v`, `w` and `x` (as recorded by `zoTriple`), then the no-multiplicity view of `c` at `p` with frame `π` equals the view of the three-entry configuration `![v, w, x]` at `y` with the identity frame. -/
private theorem zo_view_triple {d : ℕ} (c : Fin 3 → zoWord d)
    (p y : zoWord d) (π : Equiv.Perm (Fin d)) (v w x : zoWord d)
    (hc : zoTriple c (zoMap p y π v) (zoMap p y π w) (zoMap p y π x)) :
    hview .none c p π = hview .none ![v, w, x] y 1 := by
  apply zo_view_image
  intro z
  have he : (fun j : Fin 3 => zoMap p y π ((![v, w, x] : Fin 3 → zoWord d) j)) =
      ![zoMap p y π v, zoMap p y π w, zoMap p y π x] := by
    funext j
    fin_cases j <;> rfl
  change _ ↔ ∃ j, (fun l : Fin 3 => zoMap p y π ((![v, w, x] : Fin 3 → zoWord d) l)) j = z
  rw [he, zo_occ_three]
  exact hc z

/-- Post-composing the permutation `π` with the swap of `π a` and `x` moves `a` to `x`: `(Equiv.swap (π a) x * π) a = x`. -/
private theorem zo_place {α : Type*} [DecidableEq α] (π : Equiv.Perm α) (a x : α) :
    (Equiv.swap (π a) x * π) a = x := by
  simp [Equiv.Perm.mul_apply]

/-- If `a ≠ b` and `π a ≠ x`, then post-composing `π` with the swap of `π b` and `x` leaves the image of `a` unchanged: `(Equiv.swap (π b) x * π) a = π a`. -/
private theorem zo_keep {α : Type*} [DecidableEq α] (π : Equiv.Perm α)
    {a b x : α} (hab : a ≠ b) (hax : π a ≠ x) :
    (Equiv.swap (π b) x * π) a = π a := by
  have hn : π a ≠ π b := fun h => hab (π.injective h)
  simp [Equiv.Perm.mul_apply, Equiv.swap_apply_def, hn, hax]

/-- If `a ≠ b` and `i ≠ j`, some permutation `π` sends `a` to `i` and `b` to `j`. -/
private theorem zo_perm_two {α : Type*} [DecidableEq α] {a b i j : α}
    (hab : a ≠ b) (hij : i ≠ j) : ∃ π : Equiv.Perm α, π a = i ∧ π b = j := by
  let σ := Equiv.swap a i
  have ha : σ a = i := by simp [σ]
  refine ⟨Equiv.swap (σ b) j * σ, ?_, zo_place σ b j⟩
  rw [zo_keep σ hab (by simpa only [ha] using hij), ha]

/-- If `a`, `b` and `f` are pairwise distinct and `i`, `j` and `k` are pairwise distinct, some permutation `π` sends `a` to `i`, `b` to `j` and `f` to `k`. -/
private theorem zo_perm_three {α : Type*} [DecidableEq α] {a b f i j k : α}
    (hab : a ≠ b) (haf : a ≠ f) (hbf : b ≠ f)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ∃ π : Equiv.Perm α, π a = i ∧ π b = j ∧ π f = k := by
  obtain ⟨σ, ha, hb⟩ := zo_perm_two hab hij
  refine ⟨Equiv.swap (σ f) k * σ, ?_, ?_, zo_place σ f k⟩
  · rw [zo_keep σ haf (by simpa only [ha] using hik), ha]
  · rw [zo_keep σ hbf (by simpa only [hb] using hjk), hb]

/-- A move answering coordinate `some i` in the frame `π` flips coordinate `π i` in the word `p`: `hdest p π (some i) = flipR p (π i)`. -/
private theorem zo_hdest {d : ℕ} (p : zoWord d) (π : Equiv.Perm (Fin d)) (i : Fin d) :
    hdest p π (some i) = flipR p (π i) := by
  funext l
  change xor (p l) (decide (π.symm l = i)) = xor (p l) (decide (l = π i))
  rw [zo_coord π l i]

/-- The destination of the robot at word `p`, under the rule `u`, in the configuration `c` and frame `π`: the answer `u.move d (hview .none c p π)` applied to `p` by `hdest p π`, so it is either `p` itself or a neighbouring word. -/
def zoDest {d : ℕ} (u : HRule) (c : Fin 3 → zoWord d) (p : zoWord d)
    (π : Equiv.Perm (Fin d)) : zoWord d :=
  hdest p π (u.move d (hview .none c p π))

/-- For any rule `u`, configuration `c`, word `p` and frame `π`, the destination `zoDest u c p π` is either `p` itself or near `p` in the sense of `zoNear` (one coordinate flip away). -/
private theorem zo_stay_or_near {d : ℕ} (u : HRule) (c : Fin 3 → zoWord d)
    (p : zoWord d) (π : Equiv.Perm (Fin d)) :
    zoDest u c p π = p ∨ zoNear p (zoDest u c p π) := by
  unfold zoDest
  cases u.move d (hview .none c p π) with
  | none => exact Or.inl rfl
  | some i => exact Or.inr ⟨π i, (zo_hdest p π i).symm⟩

/-- One round-robin step of the configuration `c` under the rule `u` and frame `π`: the robot at index `0` moves to `zoDest u c (c 0) π`, and the remaining robots shift one place, giving `![c 1, c 2, zoDest u c (c 0) π]`; the new robot at index `0` is the former robot at index `1`. -/
def zoStep {d : ℕ} (u : HRule) (c : Fin 3 → zoWord d)
    (π : Equiv.Perm (Fin d)) : Fin 3 → zoWord d :=
  ![c 1, c 2, zoDest u c (c 0) π]

/-- The cyclic permutation of the three indices, `Equiv.swap 0 1 * Equiv.swap 1 2`, sending each index `j` to the next one modulo `3`; it tracks which robot is active in successive round-robin steps. -/
def zoRotate : Equiv.Perm (Fin 3) :=
  Equiv.swap 0 1 * Equiv.swap 1 2

private theorem zo_active (t : ℕ) :
    (zoRotate ^ t) 0 = ⟨t % 3, Nat.mod_lt _ (by decide)⟩ := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih]
    apply Fin.ext
    have hv (j : Fin 3) : (zoRotate j).val = (j.val + 1) % 3 := by
      fin_cases j <;> decide
    rw [hv]
    exact (Nat.add_mod t 1 3).symm

private theorem zo_view_reindex {d : ℕ} (c : Fin 3 → zoWord d) (p : zoWord d)
    (π : Equiv.Perm (Fin d)) (σ : Equiv.Perm (Fin 3)) :
    hview .none (fun j => c (σ j)) p π = hview .none c p π := by
  classical
  funext z
  rw [zo_view_none, zo_view_none]
  have he : (∃ j, c (σ j) = hframe p π z) ↔ ∃ j, c j = hframe p π z := by
    constructor
    · rintro ⟨j, hj⟩
      exact ⟨σ j, hj⟩
    · rintro ⟨j, hj⟩
      exact ⟨σ.symm j, by simpa only [Equiv.apply_symm_apply] using hj⟩
  simp only [he]

private theorem zo_never {d : ℕ} (hd : 1 ≤ d) (u : HRule) (c : Fin 3 → zoWord d)
    (P : (Fin 3 → zoWord d) → Prop) (hc : P c)
    (hstep : ∀ s, P s → ∃ π, P (zoStep u s π))
    (hne : ∀ s, P s → ¬ Gathered s) :
    ¬ hSolves Models.axes_hypercube_rr u ⟨d, hd, 3, by decide, c⟩ := by
  classical
  intro hsol
  let State := {s : Fin 3 → zoWord d // P s}
  let frame : State → Equiv.Perm (Fin d) := fun s => Classical.choose (hstep s.1 s.2)
  let next : State → State := fun s =>
    ⟨zoStep u s.1 (frame s), Classical.choose_spec (hstep s.1 s.2)⟩
  let seq : ℕ → State := fun t => Nat.rec ⟨c, hc⟩ (fun _ s => next s) t
  let pos : ℕ → Fin 3 → zoWord d := fun t j => (seq t).1 ((zoRotate ^ t).symm j)
  have hseq (t : ℕ) : (seq (t + 1)).1 = zoStep u (seq t).1 (frame (seq t)) := rfl
  have hpos (t : ℕ) (j : Fin 3) : pos t ((zoRotate ^ t) j) = (seq t).1 j := by
    simp [pos]
  have hpos' (t : ℕ) (j : Fin 3) :
      pos (t + 1) ((zoRotate ^ t) (zoRotate j)) = (seq (t + 1)).1 j := by
    simpa only [pow_succ, Equiv.Perm.mul_apply] using hpos (t + 1) j
  let run : HExecution Models.axes_hypercube_rr ⟨d, hd, 3, by decide, c⟩ u :=
    { pos := pos
      active := fun t => {(zoRotate ^ t) 0}
      frame := fun t _ => frame (seq t)
      start := by
        funext j
        change c ((zoRotate ^ 0).symm j) = c j
        rw [pow_zero]; rfl
      step_active := by
        intro t j hj
        have hj' : j = (zoRotate ^ t) 0 := Set.mem_singleton_iff.mp hj
        subst j
        have hs := hpos' t 2
        rw [show zoRotate 2 = 0 by decide, hseq] at hs
        change pos (t + 1) ((zoRotate ^ t) 0) = zoDest u (seq t).1 ((seq t).1 0) (frame (seq t)) at hs
        have hv := zo_view_reindex (seq t).1 ((seq t).1 0) (frame (seq t)) ((zoRotate ^ t).symm)
        change hview .none (pos t) ((seq t).1 0) (frame (seq t)) =
          hview .none (seq t).1 ((seq t).1 0) (frame (seq t)) at hv
        change pos (t + 1) ((zoRotate ^ t) 0) = zoDest u (pos t) (pos t ((zoRotate ^ t) 0)) (frame (seq t))
        rw [hs, hpos]; simp only [zoDest, hv]
      step_idle := by
        intro t j hj
        have idle (l : Fin 3) (hl : l ≠ 0) :
            pos (t + 1) ((zoRotate ^ t) l) = pos t ((zoRotate ^ t) l) := by
          fin_cases l
          · exact (hl rfl).elim
          · have hs := hpos' t 0
            rw [show zoRotate 0 = 1 by decide, hseq] at hs
            exact hs.trans (hpos t 1).symm
          · have hs := hpos' t 1
            rw [show zoRotate 1 = 2 by decide, hseq] at hs
            exact hs.trans (hpos t 2).symm
        let l := (zoRotate ^ t).symm j
        have he : (zoRotate ^ t) l = j := Equiv.apply_symm_apply _ _
        have hl : l ≠ 0 := by
          intro h
          apply hj
          exact Set.mem_singleton_iff.mpr (by simpa only [h] using he.symm)
        simpa only [he] using idle l hl
      sched := by
        refine ⟨⟨fun t => ⟨(zoRotate ^ t) 0, rfl⟩, fun a t => ?_⟩, ⟨1, fun t j hj => ?_⟩⟩
        · refine ⟨t * 3 + a.val, by omega, ?_⟩
          change a ∈ ({(zoRotate ^ (t * 3 + a.val)) 0} : Set (Fin 3))
          rw [Set.mem_singleton_iff, zo_active]
          apply Fin.ext
          change a.val = (t * 3 + a.val) % 3
          have ha : a.val < 3 := a.isLt
          omega
        · change ({(zoRotate ^ t) 0} : Set (Fin 3)) = {(1 : Equiv.Perm (Fin 3)) j}
          have he : (zoRotate ^ t) 0 = j := by
            rw [zo_active]
            exact Fin.ext hj
          rw [he, Equiv.Perm.one_apply] }
  have hn (t : ℕ) : ¬ Gathered (pos t) := by
    intro hw
    apply hne (seq t).1 (seq t).2
    intro j k
    exact (hpos t j).symm.trans ((hw _ _).trans (hpos t k))
  exact not_gathers_of_forall hn (hsol.2 run)

structure zoControls (u : HRule) (d : ℕ) (close touch : Prop) where
  edge : ∀ (c : Fin 3 → zoWord d) (p : zoWord d) (i : Fin d),
    zoPair c p (flipR p i) →
    ∃ π : Equiv.Perm (Fin d), zoDest u c p π = flipR p i
  two : ∀ (c : Fin 3 → zoWord d) (p : zoWord d) (i j : Fin d),
    i ≠ j → zoPair c p (flipR (flipR p i) j) →
    ∃ π : Equiv.Perm (Fin d), (close → zoDest u c p π ≠ p) ∧
      (¬ close → ¬ zoNear (flipR (flipR p i) j) (zoDest u c p π))
  toward : close → ∀ (c : Fin 3 → zoWord d) (p : zoWord d) (i j : Fin d),
    i ≠ j → zoPair c p (flipR (flipR p i) j) →
    ∃ π : Equiv.Perm (Fin d), zoDest u c p π = flipR p i
  endpoint : ∀ (c : Fin 3 → zoWord d) (p : zoWord d) (i j : Fin d),
    i ≠ j → zoTriple c p (flipR p i) (flipR (flipR p i) j) →
    ∃ (π : Equiv.Perm (Fin d)) (k : Fin d), k ≠ i ∧ k ≠ j ∧ zoDest u c p π = flipR p k
  center : ∀ (c : Fin 3 → zoWord d) (p : zoWord d) (i j : Fin d),
    i ≠ j → zoTriple c p (flipR p i) (flipR p j) →
    ∃ π : Equiv.Perm (Fin d), zoDest u c p π ≠ flipR p i
  tail : ∀ (c : Fin 3 → zoWord d) (p : zoWord d) (i j k : Fin d),
    i ≠ j → i ≠ k → j ≠ k →
    zoTriple c p (flipR p i) (flipR (flipR (flipR p i) j) k) →
    ∃ π : Equiv.Perm (Fin d), (zoDest u c p π = flipR p i ↔ touch)

private theorem zo_avoid_merge {d : ℕ} {u : HRule} {close touch : Prop}
    (ctrl : zoControls u d close touch) (ht : close → ¬ touch) (p q r : zoWord d)
    (hqr : q ≠ r) (hpq : p = q → ¬ zoNear q r)
    (hazard : zoNear q r ∨ (close ∧ zoTwo q r)) :
    ∃ π, zoDest u ![p, q, r] p π ≠ r := by
  classical
  by_cases hp : p = r
  · subst r
    have hc : zoPair ![p, q, p] p q := by
      intro w
      rw [zo_occ_three]
      tauto
    rcases hazard with h | ⟨hclose, h⟩
    · obtain ⟨i, hi⟩ := zo_near_symm h
      obtain ⟨π, hπ⟩ := ctrl.edge ![p, q, p] p i (by simpa only [hi] using hc)
      exact ⟨π, fun he => hqr ((hπ.trans hi).symm.trans he)⟩
    · obtain ⟨i, j, hij, he⟩ := zo_two_symm h
      obtain ⟨π, hπ, _⟩ := ctrl.two ![p, q, p] p i j hij (by simpa only [he] using hc)
      exact ⟨π, hπ hclose⟩
  · by_cases hn : zoNear p r
    · obtain ⟨i, hi⟩ := hn
      have hpq' : p ≠ q := by
        intro he
        apply hpq he
        rw [← he]
        exact ⟨i, hi⟩
      rcases hazard with h | ⟨hclose, h⟩
      · obtain ⟨j, hj⟩ := zo_near_symm h
        have hij : i ≠ j := by
          intro he
          subst j
          exact hpq' (by simpa only [← hi, zo_cancel] using hj)
        have hc : zoTriple ![p, q, r] p (flipR p i) (flipR (flipR p i) j) := by
          intro w
          rw [zo_occ_three, hi, hj]
          tauto
        obtain ⟨π, k, hki, _, hπ⟩ := ctrl.endpoint ![p, q, r] p i j hij hc
        exact ⟨π, fun he => hki (zo_flip_injective p (hπ.symm.trans (he.trans hi.symm)))⟩
      · obtain ⟨j, k, hjk, he⟩ := zo_two_symm h
        have hcenter (l : Fin d) (hil : i ≠ l) (hl : flipR p l = q) :
            ∃ π, zoDest u ![p, q, r] p π ≠ r := by
          have hc : zoTriple ![p, q, r] p (flipR p i) (flipR p l) := by
            intro w
            rw [zo_occ_three, hi, hl]
            tauto
          simpa only [hi] using ctrl.center ![p, q, r] p i l hil hc
        by_cases hij : i = j
        · subst j
          apply hcenter k hjk
          simpa only [← hi, zo_cancel] using he
        · by_cases hik : i = k
          · subst k
            apply hcenter j hij
            rwa [zo_commute r j i, ← hi, zo_cancel] at he
          · have hc : zoTriple ![p, q, r] p (flipR p i)
                (flipR (flipR (flipR p i) j) k) := by
              intro w
              rw [zo_occ_three, hi, he]
              tauto
            obtain ⟨π, hπ⟩ := ctrl.tail ![p, q, r] p i j k hij hik hjk hc
            exact ⟨π, fun hs => ht hclose (hπ.mp (hs.trans hi.symm))⟩
    · refine ⟨1, fun hs => ?_⟩
      rcases zo_stay_or_near u ![p, q, r] p 1 with h | h
      · exact hp (h.symm.trans hs)
      · exact hn (by simpa only [hs] using h)

def zoSafe {d : ℕ} (close : Prop) (c : Fin 3 → zoWord d) : Prop :=
  (c 1 = c 2 → c 0 ≠ c 1 ∧ ¬ zoNear (c 0) (c 1) ∧ (close → ¬ zoTwo (c 0) (c 1))) ∧
  (c 0 = c 1 → ¬ zoNear (c 1) (c 2))

private theorem zo_safe_step {d : ℕ} {u : HRule} {close touch : Prop}
    (ctrl : zoControls u d close touch) (ht : close → ¬ touch)
    (p q r : zoWord d) (hc : zoSafe close ![p, q, r]) :
    ∃ π, zoSafe close (zoStep u ![p, q, r] π) := by
  classical
  change (q = r → p ≠ q ∧ ¬ zoNear p q ∧ (close → ¬ zoTwo p q)) ∧
    (p = q → ¬ zoNear q r) at hc
  by_cases hqr : q = r
  · subst r
    obtain ⟨hn, ha, hb⟩ := hc.1 rfl
    have keep (π : Equiv.Perm (Fin d))
        (h : ¬ zoNear q (zoDest u ![p, q, q] p π)) :
        zoSafe close (zoStep u ![p, q, q] π) := by
      change (q = zoDest u ![p, q, q] p π →
        q ≠ q ∧ ¬ zoNear q q ∧ (close → ¬ zoTwo q q)) ∧
        (q = q → ¬ zoNear q (zoDest u ![p, q, q] p π))
      refine ⟨fun hs => ?_, fun _ => h⟩
      exfalso
      rcases zo_stay_or_near u ![p, q, q] p π with he | he
      · exact hn (he.symm.trans hs.symm)
      · exact ha (by rw [hs]; exact he)
    by_cases htwo : zoTwo p q
    · obtain ⟨i, j, hij, he⟩ := htwo
      have hpair : zoPair ![p, q, q] p (flipR (flipR p i) j) := by
        intro w
        rw [zo_occ_three, he]
        tauto
      obtain ⟨π, _, hπ⟩ := ctrl.two ![p, q, q] p i j hij hpair
      exact ⟨π, keep π (by simpa only [he] using hπ (fun h => hb h ⟨i, j, hij, he⟩))⟩
    · refine ⟨1, keep 1 (fun h => ?_)⟩
      rcases zo_stay_or_near u ![p, q, q] p 1 with he | he
      · exact ha (zo_near_symm (by simpa only [he] using h))
      · exact htwo (zo_near_near hn he (zo_near_symm h))
  · change ∃ π : Equiv.Perm (Fin d),
      (r = zoDest u ![p, q, r] p π →
        q ≠ r ∧ ¬ zoNear q r ∧ (close → ¬ zoTwo q r)) ∧
      (q = r → ¬ zoNear r (zoDest u ![p, q, r] p π))
    by_cases hazard : zoNear q r ∨ (close ∧ zoTwo q r)
    · obtain ⟨π, hπ⟩ := zo_avoid_merge ctrl ht p q r hqr hc.2 hazard
      exact ⟨π, fun h => (hπ h.symm).elim, fun h => (hqr h).elim⟩
    · refine ⟨1, ⟨fun _ => ⟨hqr, ?_, ?_⟩, fun h => (hqr h).elim⟩⟩
      · exact fun h => hazard (.inl h)
      · exact fun h he => hazard (.inr ⟨h, he⟩)

inductive zoCycle {d : ℕ} : (Fin 3 → zoWord d) → Prop
  | path (p : zoWord d) (i j : Fin d) (hij : i ≠ j) :
      zoCycle ![flipR p i, flipR p j, p]
  | tail (p : zoWord d) (i j k : Fin d) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
      zoCycle ![p, flipR p i, flipR (flipR (flipR p i) j) k]
  | pair (p : zoWord d) (i j : Fin d) (hij : i ≠ j) :
      zoCycle ![p, flipR (flipR p i) j, p]

private theorem zo_cycle_step {d : ℕ} {u : HRule} {close touch : Prop}
    (ctrl : zoControls u d close touch) (hclose : close) (htouch : touch)
    (c : Fin 3 → zoWord d) (hc : zoCycle c) : ∃ π, zoCycle (zoStep u c π) := by
  cases hc with
  | path p i j hij =>
    let x := flipR p i
    let z := flipR p j
    have hp : flipR x i = p := zo_cancel p i
    have hz : flipR z j = p := zo_cancel p j
    have hocc : zoTriple ![x, z, p] x (flipR x i) (flipR (flipR x i) j) := by
      intro w
      rw [zo_occ_three, hp]
      change (x = w ∨ z = w ∨ p = w) ↔ x = w ∨ p = w ∨ z = w
      tauto
    obtain ⟨π, k, hki, hkj, hm⟩ := ctrl.endpoint ![x, z, p] x i j hij hocc
    refine ⟨π, ?_⟩
    change zoCycle ![z, p, zoDest u ![x, z, p] x π]
    rw [hm]
    simpa only [hz] using (zoCycle.tail z j i k hij.symm hkj.symm hki.symm)
  | tail p i j k hij hik hjk =>
    let q := flipR p i
    let r := flipR (flipR (flipR p i) j) k
    have hocc : zoTriple ![p, q, r] p q r := zo_occ_three p q r
    obtain ⟨π, hm⟩ := ctrl.tail ![p, q, r] p i j k hij hik hjk hocc
    refine ⟨π, ?_⟩
    change zoCycle ![q, r, zoDest u ![p, q, r] p π]
    rw [hm.mpr htouch]
    exact zoCycle.pair q j k hjk
  | pair p i j hij =>
    let q := flipR (flipR p i) j
    have hocc : zoPair ![p, q, p] p q := by
      intro w
      rw [zo_occ_three]
      tauto
    obtain ⟨π, hm⟩ := ctrl.toward hclose ![p, q, p] p i j hij hocc
    refine ⟨π, ?_⟩
    change zoCycle ![q, p, zoDest u ![p, q, p] p π]
    rw [hm]
    simpa only [zo_cancel] using (zoCycle.path (flipR p i) j i hij.symm)

private theorem zo_distinct_not_gathered {d : ℕ} (p q r : zoWord d)
    (h : p ≠ q ∨ p ≠ r) : ¬ Gathered (![p, q, r] : Fin 3 → zoWord d) := by
  intro hw
  rcases h with h | h
  · exact h (hw 0 1)
  · exact h (hw 0 2)

private theorem zo_cycle_not_gathered {d : ℕ} (c : Fin 3 → zoWord d) (h : zoCycle c) :
    ¬ Gathered c := by
  cases h with
  | path p i j hij =>
    exact zo_distinct_not_gathered _ _ _ (.inr (zo_flip_ne p i))
  | tail p i j k hij hik hjk =>
    exact zo_distinct_not_gathered _ _ _ (.inl (zo_flip_ne p i).symm)
  | pair p i j hij =>
    exact zo_distinct_not_gathered _ _ _ (.inl (zo_two_ne p hij).symm)

private theorem zo_safe_not_gathered {d : ℕ} (close : Prop) (c : Fin 3 → zoWord d)
    (h : zoSafe close c) : ¬ Gathered c := by
  intro hw
  exact (h.1 (hw 1 2)).1 (hw 0 1)

/-- After the far robot moved along b or f: the end robot of Z moves along a fresh coordinate. -/
theorem path3_bad_endOut_high_cOut_tOut_qStay_rSide_zOut (u : HRule) {d : ℕ} (hd : 1 ≤ d) (hd4 : 4 ≤ d) (y : Fin d → Bool)
    (a b e : Fin d) (hab : a ≠ b) (hea : e ≠ a) (heb : e ≠ b)
    (hA : u.move d (hview .none ![y, flipR y a] y 1) = some a)
    (hE : u.move d (hview .none ![flipR y a, y, flipR y b] (flipR y a) 1) = some e)
    (f : Fin d) (hfa : f ≠ a) (hfb : f ≠ b)
    (hC : u.move d (hview .none ![flipR y a, y, flipR y b] y 1) = some f)
    (g : Fin d) (hga : g ≠ a) (hgb : g ≠ b) (hgf : g ≠ f) (hT : u.move d (hview .none ![flipR y a, flipR y b, flipR y f] (flipR y a) 1) = some g)
    (hQ : u.move d (hview .none ![flipR (flipR y a) g, flipR y b, flipR y f] (flipR y b) 1) = none)
    (h : Fin d) (hh : h = b ∨ h = f)
    (hR : u.move d (hview .none ![flipR (flipR y a) g, flipR y b, flipR y f] (flipR (flipR y a) g) 1) = some h)
    (i : Fin d) (hia : i ≠ a) (hib : i ≠ b) (hif : i ≠ f) (hig : i ≠ g)
    (hZ : u.move d (hview .none ![flipR (flipR (flipR y a) g) f, flipR y b, flipR y f] (flipR y b) 1) = some i) :
    ∃ k, ∃ hk : 1 ≤ k, ∃ c : Fin k → (Fin d → Bool),
      (∀ j, c j = flipR y a ∨ c j = y ∨ c j = flipR y b) ∧ (∃ j, c j = flipR y a) ∧
      (∃ j, c j = y) ∧ (∃ j, c j = flipR y b) ∧
      ¬ hSolves Models.axes_hypercube_rr u ⟨d, hd, k, hk, c⟩ := by
  classical
  let D := u.move d (hview .none ![y, flipR (flipR y a) b] y 1)
  let S := u.move d (hview .none ![y, flipR y a, flipR (flipR (flipR y a) b) f] y 1)
  let close : Prop := D = some a ∨ D = some b
  let touch : Prop := S = some a
  have pairFrame (c : Fin 3 → zoWord d) (p : zoWord d) (j k : Fin d) (hjk : j ≠ k)
      (hc : zoPair c p (flipR (flipR p j) k)) :
      ∃ π : Equiv.Perm (Fin d), π a = j ∧ π b = k ∧
        u.move d (hview .none c p π) = D := by
    obtain ⟨π, ha, hb⟩ := zo_perm_two hab hjk
    refine ⟨π, ha, hb, congrArg (u.move d) (zo_view_pair c p y π y (flipR (flipR y a) b) ?_)⟩
    simpa only [zo_map_flip, zo_map_origin, ha, hb] using hc
  have ctrl : zoControls u d close touch := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro c p j hc
      let π := Equiv.swap a j
      have ha : π a = j := by simp [π]
      have hv : hview .none c p π = hview .none ![y, flipR y a] y 1 := by
        apply zo_view_pair
        simpa only [zo_map_flip, zo_map_origin, ha] using hc
      exact ⟨π, by rw [zoDest, hv, hA, zo_hdest, ha]⟩
    · intro c p j k hjk hc
      obtain ⟨π, ha, hb, hm⟩ := pairFrame c p j k hjk hc
      refine ⟨π, ?_⟩
      rw [zoDest, hm]
      constructor
      · intro hclose
        change D = some a ∨ D = some b at hclose
        rcases hclose with hD | hD
        · rw [hD, zo_hdest]
          exact zo_flip_ne _ _
        · rw [hD, zo_hdest]
          exact zo_flip_ne _ _
      · intro hn
        cases hD : D with
        | none =>
          exact fun he => zo_two_not_near p hjk (zo_near_symm he)
        | some l =>
          rw [zo_hdest]
          have hla : l ≠ a := fun he => hn (Or.inl (hD.trans (congrArg some he)))
          have hlb : l ≠ b := fun he => hn (Or.inr (hD.trans (congrArg some he)))
          apply zo_out_not_near p hjk
          · intro he
            exact hla (π.injective (he.trans ha.symm))
          · intro he
            exact hlb (π.injective (he.trans hb.symm))
    · intro hclose c p j k hjk hc
      change D = some a ∨ D = some b at hclose
      rcases hclose with hD | hD
      · obtain ⟨π, ha, _, hm⟩ := pairFrame c p j k hjk hc
        exact ⟨π, by rw [zoDest, hm, hD, zo_hdest, ha]⟩
      · have hc' : zoPair c p (flipR (flipR p k) j) := by
          rwa [zo_commute p k j]
        obtain ⟨π, _, hb, hm⟩ := pairFrame c p k j hjk.symm hc'
        exact ⟨π, by rw [zoDest, hm, hD, zo_hdest, hb]⟩
    · intro c p j k hjk hc
      obtain ⟨π, ha, hb⟩ := zo_perm_two hab hjk
      let x := flipR y a
      have hv : hview .none c p π = hview .none ![x, flipR x a, flipR (flipR x a) b] x 1 := by
        apply zo_view_triple
        simpa only [zo_map_flip, zo_map_origin, ha, hb] using hc
      have hm : zoDest u c p π = flipR p (π e) := by
        rw [zoDest, hv, show flipR x a = y from zo_cancel y a, hE, zo_hdest]
      refine ⟨π, π e, ?_, ?_, hm⟩
      · exact fun he => hea (π.injective (he.trans ha.symm))
      · exact fun he => heb (π.injective (he.trans hb.symm))
    · intro c p j k hjk hc
      obtain ⟨π, ha, hb⟩ := zo_perm_two hab hjk
      have hv : hview .none c p π = hview .none ![flipR y a, y, flipR y b] y 1 := by
        apply zo_view_triple
        simp only [zo_map_flip, zo_map_origin, ha, hb]
        intro w
        rw [hc w]
        tauto
      refine ⟨π, ?_⟩
      rw [zoDest, hv, hC, zo_hdest]
      exact fun he => hfa (π.injective ((zo_flip_injective p he).trans ha.symm))
    · intro c p j k l hjk hjl hkl hc
      obtain ⟨π, ha, hb, hf⟩ := zo_perm_three hab hfa.symm hfb.symm hjk hjl hkl
      have hv : hview .none c p π = hview .none ![y, flipR y a, flipR (flipR (flipR y a) b) f] y 1 := by
        apply zo_view_triple
        simpa only [zo_map_flip, zo_map_origin, ha, hb, hf] using hc
      have hm : u.move d (hview .none c p π) = S := congrArg (u.move d) hv
      refine ⟨π, ?_⟩
      change zoDest u c p π = flipR p j ↔ S = some a
      rw [zoDest, hm]
      cases S with
      | none => simp [hdest, (zo_flip_ne p j).symm]
      | some m =>
        rw [zo_hdest, Option.some.injEq]
        exact ⟨fun he => π.injective ((zo_flip_injective p he).trans ha.symm),
          fun he => by rw [he, ha]⟩
  let c : Fin 3 → zoWord d := ![flipR y a, flipR y b, y]
  refine ⟨3, by decide, c, ?_, ⟨0, rfl⟩, ⟨2, rfl⟩, ⟨1, rfl⟩, ?_⟩
  · intro j
    fin_cases j
    · exact Or.inl rfl
    · exact Or.inr (Or.inr rfl)
    · exact Or.inr (Or.inl rfl)
  · by_cases hl : close ∧ touch
    · exact zo_never hd u c zoCycle (zoCycle.path y a b hab)
        (zo_cycle_step ctrl hl.1 hl.2) zo_cycle_not_gathered
    · have ht : close → ¬ touch := fun hcl hto => hl ⟨hcl, hto⟩
      apply zo_never hd u c (zoSafe close)
      · exact ⟨fun h => (zo_flip_ne y b h).elim,
          fun h => (hab (zo_flip_injective y h)).elim⟩
      · intro s hs
        have he : s = ![s 0, s 1, s 2] := by
          funext j
          fin_cases j <;> rfl
        have hs' : zoSafe close ![s 0, s 1, s 2] := he ▸ hs
        obtain ⟨π, hπ⟩ := zo_safe_step ctrl ht (s 0) (s 1) (s 2) hs'
        refine ⟨π, ?_⟩
        rwa [he]
      · exact zo_safe_not_gathered close

end MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeUPath3EndOutHighCOutTFQStayRSideZOut

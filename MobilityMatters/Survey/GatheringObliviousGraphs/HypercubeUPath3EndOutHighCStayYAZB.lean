module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.HypercubeRr
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.DupYazbPermTwo

@[expose] public section

/-!
# Hypercubes, round robin: a three-node path, the endpoint leaves the square, dimension at least 4, the centre stays, the centre moves towards the departed endpoint, then the other endpoint moves onto the centre

Source: [Cicerone2025Gathering] Theorem 3 p.7, Corollary 1 p.8, §5.2 p.9, §3 p.4 (an occupancy
is gatherable if one algorithm gathers all its placements).  Subtask of #1494
(`path3_bad_endOut_high_cStay_yToward`, `HypercubeUPath3EndOutHighCStayYA.lean`), split by the
answer `Z` of the rule at the endpoint `flipR y b` (frame `1`) in `Q1`: occupied
`flipR (flipR y a) e`, `y`, `flipR y b`.

| Source | Lean name | Status |
| --- | --- | --- |
| Corollary 1 p.8, dimension at least 4, centre stays, centre moves towards the departed endpoint, then the other endpoint moves onto the centre | `path3_bad_endOut_high_cStay_yToward_zOnto` | PROVED |
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeUPath3EndOutHighCStayYAZB

open MobilityMatters.Formalization
open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs

/-- The word `p` with the coordinate `i` flipped. -/
def flipR {d : ℕ} (p : Fin d → Bool) (i : Fin d) : Fin d → Bool :=
  fun l => xor (p l) (decide (l = i))

/-- A word of dimension `d`: a function assigning a `Bool` to each coordinate `Fin d`. -/
abbrev yazbWord (d : ℕ) := Fin d → Bool

/-- For any word `p : yazbWord d` and coordinate `i : Fin d`, flipping coordinate `i` changes the word: `flipR p i ≠ p`. -/
private theorem yazb_flip_ne {d : ℕ} (p : yazbWord d) (i : Fin d) : flipR p i ≠ p := by
  intro h
  have hbit := congrFun h i
  cases hp : p i <;> simp [flipR, hp] at hbit

/-- Flipping coordinate `i` twice returns the original word: for any `p : yazbWord d` and `i : Fin d`, `flipR (flipR p i) i = p`. -/
private theorem yazb_flip_twice {d : ℕ} (p : yazbWord d) (i : Fin d) :
    flipR (flipR p i) i = p := by
  funext k
  simp only [flipR]
  cases p k <;> cases decide (k = i) <;> rfl

/-- Flips at different coordinates commute: for any `p : yazbWord d` and `i j : Fin d`, `flipR (flipR p i) j = flipR (flipR p j) i`. -/
private theorem yazb_flip_comm {d : ℕ} (p : yazbWord d) (i j : Fin d) :
    flipR (flipR p i) j = flipR (flipR p j) i := by
  funext k
  simp only [flipR]
  cases p k <;> cases decide (k = i) <;> cases decide (k = j) <;> rfl

/-- `yazbApart p q` means `p` and `q` are apart: `p ≠ q` and no single flip of `p`, `flipR p i` for any coordinate `i`, equals `q`. -/
def yazbApart {d : ℕ} (p q : yazbWord d) : Prop :=
  p ≠ q ∧ ∀ i, flipR p i ≠ q

/-- Apartness is symmetric: if `h : yazbApart p q`, then `yazbApart q p`. -/
private theorem yazb_apart_symm {d : ℕ} {p q : yazbWord d} (h : yazbApart p q) :
    yazbApart q p := by
  refine ⟨h.1.symm, fun i hi => h.2 i ?_⟩
  rw [← hi, yazb_flip_twice]

/-- If `p` and `q` are not apart, i.e. `h : ¬ yazbApart p q`, then either `p = q` or `q` is a single flip of `p`: `∃ i, flipR p i = q`. -/
private theorem yazb_close {d : ℕ} {p q : yazbWord d} (h : ¬ yazbApart p q) :
    p = q ∨ ∃ i, flipR p i = q := by
  classical
  by_cases he : p = q
  · exact Or.inl he
  · right
    by_contra hn
    exact h ⟨he, fun i hi => hn ⟨i, hi⟩⟩

/-- If `i ≠ j`, `p i ≠ q i` and `p j ≠ q j`, then `p` and `q` are apart. The two differing coordinates rule out both `p = q` and every single flip of `p` reaching `q`. -/
private theorem yazb_apart_bits {d : ℕ} {p q : yazbWord d} {i j : Fin d}
    (hij : i ≠ j) (hi : p i ≠ q i) (hj : p j ≠ q j) : yazbApart p q := by
  refine ⟨fun h => hi (congrFun h i), ?_⟩
  intro k h
  by_cases hik : i = k
  · have hjk : j ≠ k := fun hjk => hij (hik.trans hjk.symm)
    exact hj (by simpa [flipR, hjk] using congrFun h j)
  · exact hi (by simpa [flipR, hik] using congrFun h i)

/-- If `hij : i ≠ j`, then the words obtained by flipping `p` at `i` and at `j` are apart: `yazbApart (flipR p i) (flipR p j)`. -/
private theorem yazb_apart_flips {d : ℕ} (p : yazbWord d) {i j : Fin d} (hij : i ≠ j) :
    yazbApart (flipR p i) (flipR p j) := by
  apply yazb_apart_bits hij
  · cases hp : p i <;> simp [flipR, hp, hij]
  · cases hp : p j <;> simp [flipR, hp, hij.symm]

/-- If `hij : i ≠ j`, then `p` is apart from the word obtained by flipping `p` at `i` and then at `j`: `yazbApart p (flipR (flipR p i) j)`. -/
private theorem yazb_apart_double {d : ℕ} (p : yazbWord d) {i j : Fin d} (hij : i ≠ j) :
    yazbApart p (flipR (flipR p i) j) := by
  simpa only [yazb_flip_twice] using yazb_apart_flips (flipR p i) hij

/-- If `i`, `j` and `l` are pairwise distinct (`hij : i ≠ j`, `hil : i ≠ l`, `hjl : j ≠ l`), then flipping `p` successively at `i`, `j` and `l` gives a word apart from `p`: `yazbApart (flipR (flipR (flipR p i) j) l) p`. -/
private theorem yazb_apart_triple {d : ℕ} (p : yazbWord d) {i j l : Fin d}
    (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) :
    yazbApart (flipR (flipR (flipR p i) j) l) p := by
  apply yazb_apart_bits hij
  · cases hp : p i <;> simp [flipR, hp, hij, hil]
  · cases hp : p j <;> simp [flipR, hp, hij.symm, hjl]

/-- If `hab : a ≠ b` and `hij : i ≠ j`, there is a permutation `π : Equiv.Perm (Fin d)` sending `a` to `i` and `b` to `j`: `∃ π, π a = i ∧ π b = j`. -/
private theorem yazb_perm_two {d : ℕ} {a b i j : Fin d} (hab : a ≠ b) (hij : i ≠ j) :
    ∃ π : Equiv.Perm (Fin d), π a = i ∧ π b = j :=
  MobilityMatters.Survey.GatheringObliviousGraphs.Shared.DupYazbPermTwo.perm_two hab hij

/-- If `hab : a ≠ b`, `hea : e ≠ a` and `heb : e ≠ b`, and the targets are pairwise distinct (`hij : i ≠ j`, `hil : i ≠ l`, `hjl : j ≠ l`), then there is a permutation `π : Equiv.Perm (Fin d)` sending `a` to `i`, `b` to `j` and `e` to `l`: `∃ π, π a = i ∧ π b = j ∧ π e = l`. -/
private theorem yazb_perm_three {d : ℕ} {a b e i j l : Fin d}
    (hab : a ≠ b) (hea : e ≠ a) (heb : e ≠ b)
    (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) :
    ∃ π : Equiv.Perm (Fin d), π a = i ∧ π b = j ∧ π e = l :=
  MobilityMatters.Survey.GatheringObliviousGraphs.Shared.DupYazbPermTwo.perm_three hab hea heb hij hil hjl

/-- For a permutation `π : Equiv.Perm (Fin d)` and coordinates `i j : Fin d`, the test `π.symm i = j` holds exactly when `i = π j`: `decide (π.symm i = j) = decide (i = π j)`. -/
private theorem yazb_perm_bit {d : ℕ} (π : Equiv.Perm (Fin d)) (i j : Fin d) :
    decide (π.symm i = j) = decide (i = π j) := by
  by_cases h : i = π j
  · have h' : π.symm i = j := by rw [h, π.symm_apply_apply]
    simp [h, h']
  · have h' : π.symm i ≠ j := fun he => h (by rw [← he, π.apply_symm_apply])
    simp [h, h']

/-- The destination `hdest p π (some j)` of a robot at `p` answering coordinate `j` in the frame `π` is the word obtained from `p` by flipping coordinate `π j`: `hdest p π (some j) = flipR p (π j)`. -/
private theorem yazb_dest_flip {d : ℕ} (p : yazbWord d) (π : Equiv.Perm (Fin d))
    (j : Fin d) : hdest p π (some j) = flipR p (π j) := by
  funext i
  change xor (p i) (decide (π.symm i = j)) = xor (p i) (decide (i = π j))
  rw [yazb_perm_bit]

/-- The transport of a word `x` from the frame at `p` to the frame at `q` along the permutation `π`: coordinate `i` of `yazbMap p q π x` is `xor (q i) (xor (p (π.symm i)) (x (π.symm i)))`, i.e. the value of `x` pulled back by `π.symm` is xored with the difference of `q` and `p` at the pulled-back coordinate. -/
def yazbMap {d : ℕ} (p q : yazbWord d) (π : Equiv.Perm (Fin d))
    (x : yazbWord d) : yazbWord d :=
  fun i => xor (q i) (xor (p (π.symm i)) (x (π.symm i)))

/-- The transport fixes the root in the sense that it sends `p` to `q`: `yazbMap p q π p = q`, for any words `p q : yazbWord d` and permutation `π : Equiv.Perm (Fin d)`. -/
private theorem yazb_map_root {d : ℕ} (p q : yazbWord d) (π : Equiv.Perm (Fin d)) :
    yazbMap p q π p = q := by
  funext i
  simp only [yazbMap]
  cases q i <;> cases p (π.symm i) <;> rfl

/-- Transport commutes with flipping: for any words `p q x : yazbWord d`, permutation `π : Equiv.Perm (Fin d)` and coordinate `j : Fin d`, flipping `x` at `j` and then transporting equals transporting first and then flipping at the image coordinate `π j`: `yazbMap p q π (flipR x j) = flipR (yazbMap p q π x) (π j)`. -/
private theorem yazb_map_flip {d : ℕ} (p q : yazbWord d) (π : Equiv.Perm (Fin d))
    (x : yazbWord d) (j : Fin d) :
    yazbMap p q π (flipR x j) = flipR (yazbMap p q π x) (π j) := by
  funext i
  simp only [yazbMap, flipR, yazb_perm_bit]
  cases q i <;> cases p (π.symm i) <;> cases x (π.symm i) <;>
    cases decide (i = π j) <;> rfl

/-- Transport sends the frame word at `p` for the identity permutation to the frame word at `q` for `π`: for any words `p q z : yazbWord d` and permutation `π : Equiv.Perm (Fin d)`, `yazbMap p q π (hframe p 1 z) = hframe q π z`. -/
private theorem yazb_map_frame {d : ℕ} (p q : yazbWord d) (π : Equiv.Perm (Fin d))
    (z : yazbWord d) : yazbMap p q π (hframe p 1 z) = hframe q π z := by
  funext i
  change xor (q i) (xor (p (π.symm i)) (xor (p (π.symm i)) (z (π.symm i)))) =
    xor (q i) (z (π.symm i))
  cases q i <;> cases p (π.symm i) <;> cases z (π.symm i) <;> rfl

/-- Cancellation for `xor`: if `h : xor q (xor p x) = xor q (xor p z)`, then `x = z`. The common factors `p` and `q` do not affect the equality of the remaining factors. -/
private theorem yazb_xor_cancel (p q x z : Bool)
    (h : xor q (xor p x) = xor q (xor p z)) : x = z := by
  cases p <;> cases q <;> cases x <;> cases z <;> first | rfl | cases h

/-- Transport is injective: for any words `p q : yazbWord d` and permutation `π : Equiv.Perm (Fin d)`, `Function.Injective (yazbMap p q π)`, so `yazbMap p q π x = yazbMap p q π z` implies `x = z`. -/
private theorem yazb_map_injective {d : ℕ} (p q : yazbWord d) (π : Equiv.Perm (Fin d)) :
    Function.Injective (yazbMap p q π) := by
  intro x z h
  funext i
  apply yazb_xor_cancel (p i) (q (π i))
  simpa only [yazbMap, π.symm_apply_apply] using congrFun h (π i)

/-- Transporting `y` along `π` from the source rooted at `flipR y a` to the target rooted at `flipR c (π a)` recovers `c`: `yazbMap (flipR y a) (flipR c (π a)) π y = c`, for any words `y c : yazbWord d`, permutation `π : Equiv.Perm (Fin d)` and coordinate `a : Fin d`. -/
private theorem yazb_map_unflip {d : ℕ} (y c : yazbWord d) (π : Equiv.Perm (Fin d))
    (a : Fin d) : yazbMap (flipR y a) (flipR c (π a)) π y = c := by
  calc
    _ = yazbMap (flipR y a) (flipR c (π a)) π (flipR (flipR y a) a) := by
      rw [yazb_flip_twice]
    _ = c := by rw [yazb_map_flip, yazb_map_root, yazb_flip_twice]

/-- With no multiplicity detection (`.none`), the view of a robot at `p` through the frame `π`, evaluated at the frame word `z`, is `1` when some robot position `c r` equals `hframe p π z`, and `0` otherwise: `hview .none c p π z = if ∃ r, c r = hframe p π z then 1 else 0`. -/
private theorem yazb_view_none {d k : ℕ} (c : Fin k → yazbWord d) (p : yazbWord d)
    (π : Equiv.Perm (Fin d)) (z : yazbWord d) :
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

/-- If the two configurations `s` and `t` have the same framed occupancy for every frame word `z`, i.e. `h : ∀ z, (∃ i, s i = hframe p π z) ↔ (∃ i, t i = hframe q ρ z)`, then their `.none` views coincide as functions of `z`: `hview .none s p π = hview .none t q ρ`. -/
private theorem yazb_view_same {d k l : ℕ} {s : Fin k → yazbWord d} {t : Fin l → yazbWord d}
    {p q : yazbWord d} {π ρ : Equiv.Perm (Fin d)}
    (h : ∀ z, (∃ i, s i = hframe p π z) ↔ (∃ i, t i = hframe q ρ z)) :
    hview .none s p π = hview .none t q ρ := by
  funext z
  simp only [yazb_view_none, h z]

/-- Occupancy of the three-word team `![p, q, r]`: some index `i : Fin 3` has `(![p, q, r] : Fin 3 → yazbWord d) i = z` exactly when `p = z ∨ q = z ∨ r = z`, by checking the three indices `0`, `1` and `2`. -/
private theorem yazb_occ {d : ℕ} (p q r z : yazbWord d) :
    (∃ i : Fin 3, (![p, q, r] : Fin 3 → yazbWord d) i = z) ↔ p = z ∨ q = z ∨ r = z := by
  constructor
  · rintro ⟨i, hi⟩
    fin_cases i
    · exact Or.inl hi
    · exact Or.inr (Or.inl hi)
    · exact Or.inr (Or.inr hi)
  · rintro (h | h | h)
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
    · exact ⟨2, h⟩

/-- Transport of a `.none` view along `yazbMap p q π`: if for every frame word `z`, occupancy of `z` by `s₁, s₂, s₃` is equivalent to occupancy of `z` by the transported words `yazbMap p q π x₁`, `yazbMap p q π x₂` and `yazbMap p q π x₃`, then the view of `![s₁, s₂, s₃]` at `q` through frame `π` equals the view of `![x₁, x₂, x₃]` at `p` through the identity frame `1`. -/
private theorem yazb_view_transport {d : ℕ} {p q x₁ x₂ x₃ s₁ s₂ s₃ : yazbWord d}
    {π : Equiv.Perm (Fin d)}
    (h : ∀ z, (s₁ = z ∨ s₂ = z ∨ s₃ = z) ↔
      (yazbMap p q π x₁ = z ∨ yazbMap p q π x₂ = z ∨ yazbMap p q π x₃ = z)) :
    hview .none ![s₁, s₂, s₃] q π = hview .none ![x₁, x₂, x₃] p 1 := by
  apply yazb_view_same
  intro z
  have htest (x : yazbWord d) :
      yazbMap p q π x = yazbMap p q π (hframe p 1 z) ↔ x = hframe p 1 z :=
    ⟨fun he => yazb_map_injective p q π he, fun he => congrArg (yazbMap p q π) he⟩
  rw [yazb_occ, yazb_occ, h, ← yazb_map_frame p q π z]
  simp only [htest]

/-- The word reached after one activation of the rule `u : HRule` by the robot at `p`, when the three robots are at `p`, `q` and `r` and the frame is `π`: the destination `hdest p π` of the coordinate answered by `u.move` to the `.none` view of `![p, q, r]` at `p` through `π`. -/
def yazbAfter {d : ℕ} (u : HRule) (p q r : yazbWord d) (π : Equiv.Perm (Fin d)) :
    yazbWord d :=
  hdest p π (u.move d (hview .none ![p, q, r] p π))

/-- Endpoint move in a transported configuration. If `hE` says the rule `u` answers `some e` to the `.none` view of `![flipR y a, y, flipR y b]` at `flipR y a` through `1`, and `hst` says the other two words `s` and `t` are `c` and `flipR c (π b)` in either order, then the robot at `flipR c (π a)` moves to `flipR (flipR c (π a)) (π e)`: it flips the coordinate `π a` it started from and then `π e`. -/
private theorem yazb_end_move {d : ℕ} (u : HRule) (y : yazbWord d) (a b e : Fin d)
    (hE : u.move d (hview .none ![flipR y a, y, flipR y b] (flipR y a) 1) = some e)
    (c : yazbWord d) (π : Equiv.Perm (Fin d)) (s t : yazbWord d)
    (hst : (s = c ∧ t = flipR c (π b)) ∨ (s = flipR c (π b) ∧ t = c)) :
    yazbAfter u (flipR c (π a)) s t π = flipR (flipR c (π a)) (π e) := by
  have hv : hview .none ![flipR c (π a), s, t] (flipR c (π a)) π =
      hview .none ![flipR y a, y, flipR y b] (flipR y a) 1 := by
    apply yazb_view_transport
    intro z
    rcases hst with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp only [yazb_map_root, yazb_map_flip, yazb_map_unflip] <;> tauto
  unfold yazbAfter
  rw [hv, hE, yazb_dest_flip]

/-- Onto move in a transported configuration. If `hZ` says the rule `u` answers `some b` to the `.none` view of `![flipR (flipR y a) e, y, flipR y b]` at `flipR y b` through `1`, then the robot at `flipR c (π b)`, with the other words `c` and `flipR (flipR c (π a)) (π e)`, moves by flipping `π b` back to `c`. -/
private theorem yazb_onto_move {d : ℕ} (u : HRule) (y : yazbWord d) (a b e : Fin d)
    (hZ : u.move d (hview .none ![flipR (flipR y a) e, y, flipR y b] (flipR y b) 1) = some b)
    (c : yazbWord d) (π : Equiv.Perm (Fin d)) :
    yazbAfter u (flipR c (π b)) c (flipR (flipR c (π a)) (π e)) π = c := by
  have hv : hview .none ![flipR c (π b), c, flipR (flipR c (π a)) (π e)] (flipR c (π b)) π =
      hview .none ![flipR (flipR y a) e, y, flipR y b] (flipR y b) 1 := by
    apply yazb_view_transport
    intro z
    simp only [yazb_map_root, yazb_map_flip, yazb_map_unflip]
    tauto
  unfold yazbAfter
  rw [hv, hZ, yazb_dest_flip, yazb_flip_twice]

/-- Pair move in a transported configuration. If `hD` says the rule `u` answers `m` to the `.none` view of `![y, flipR (flipR y a) e, y]` at `y` through `1`, and the third word `t` is `c` or `flipR (flipR c (π a)) (π e)`, then the robot at `c`, with the second word `flipR (flipR c (π a)) (π e)`, moves to `hdest c π m`, exactly as at `y` through `1`. -/
private theorem yazb_pair_move {d : ℕ} (u : HRule) (y : yazbWord d) (a e : Fin d)
    (m : Option (Fin d))
    (hD : u.move d (hview .none ![y, flipR (flipR y a) e, y] y 1) = m)
    (c : yazbWord d) (π : Equiv.Perm (Fin d)) (t : yazbWord d)
    (ht : t = c ∨ t = flipR (flipR c (π a)) (π e)) :
    yazbAfter u c (flipR (flipR c (π a)) (π e)) t π = hdest c π m := by
  have hv : hview .none ![c, flipR (flipR c (π a)) (π e), t] c π =
      hview .none ![y, flipR (flipR y a) e, y] y 1 := by
    apply yazb_view_transport
    intro z
    rcases ht with rfl | rfl <;> simp only [yazb_map_flip, yazb_map_root] <;> tauto
  unfold yazbAfter
  rw [hv, hD]

/-- The three words `p`, `q` and `r` are alive when at least one pair is apart in the sense of `yazbApart`: `yazbApart p q ∨ yazbApart p r ∨ yazbApart q r`. -/
def yazbAlive {d : ℕ} (p q r : yazbWord d) : Prop :=
  yazbApart p q ∨ yazbApart p r ∨ yazbApart q r

/-- Alive is cyclically symmetric: if `h : yazbAlive p q r`, then `yazbAlive q r p`, by moving the apart pair forward and using symmetry of `yazbApart` when the pair wraps around. -/
private theorem yazb_alive_rotate {d : ℕ} {p q r : yazbWord d} (h : yazbAlive p q r) :
    yazbAlive q r p := by
  rcases h with h | h | h
  · exact Or.inr (Or.inl (yazb_apart_symm h))
  · exact Or.inr (Or.inr (yazb_apart_symm h))
  · exact Or.inl h

/-- An alive triple is not collapsed at its first two words: if `h : yazbAlive p q r`, then `¬ (p = q ∧ p = r)`, since any apart pair among `p`, `q` and `r` excludes both equalities. -/
private theorem yazb_alive_separated {d : ℕ} (p q r : yazbWord d) (h : yazbAlive p q r) :
    ¬ (p = q ∧ p = r) := by
  rintro ⟨hq, hr⟩
  rcases h with h | h | h
  · exact h.1 hq
  · exact h.1 hr
  · exact h.1 (hq.symm.trans hr)

/-- One-step preservation of aliveness, under the endpoint and pair answers of `u`. Given `hab : a ≠ b`, `hea : e ≠ a` and `heb : e ≠ b`, the endpoint answer `hE` (`some e` at `![flipR y a, y, flipR y b]`), the pair answer `hD` (`m` at `![y, flipR (flipR y a) e, y]`) and `hm` (every coordinate `f` with `m = some f` differs from `a` and from `e`), and an alive triple `hp : yazbAlive p q r`, there is a frame `π` with `yazbAlive q r (yazbAfter u p q r π)`: after the robot at `p` moves, the remaining triple `q, r, yazbAfter u p q r π` is still alive. -/
private theorem yazb_alive_step {d : ℕ} (u : HRule) (y : yazbWord d) (a b e : Fin d)
    (hab : a ≠ b) (hea : e ≠ a) (heb : e ≠ b)
    (hE : u.move d (hview .none ![flipR y a, y, flipR y b] (flipR y a) 1) = some e)
    (m : Option (Fin d))
    (hD : u.move d (hview .none ![y, flipR (flipR y a) e, y] y 1) = m)
    (hm : ∀ f, m = some f → f ≠ a ∧ f ≠ e)
    (p q r : yazbWord d) (hp : yazbAlive p q r) :
    ∃ π, yazbAlive q r (yazbAfter u p q r π) := by
  classical
  let w := yazbAfter u p q r 1
  by_cases hw : yazbAlive q r w
  · exact ⟨1, hw⟩
  have hqr : ¬ yazbApart q r := fun h => hw (Or.inl h)
  have hqw : ¬ yazbApart q w := fun h => hw (Or.inr (Or.inl h))
  have hrw : ¬ yazbApart r w := fun h => hw (Or.inr (Or.inr h))
  obtain ⟨j, hj⟩ : ∃ j, w = flipR p j := by
    cases ha : u.move d (hview .none ![p, q, r] p 1) with
    | none =>
      have he : w = p := by simp [w, yazbAfter, ha, hdest]
      exact (hw (he.symm ▸ yazb_alive_rotate hp)).elim
    | some j =>
      refine ⟨j, ?_⟩
      change hdest p 1 (u.move d (hview .none ![p, q, r] p 1)) = _
      rw [ha, yazb_dest_flip] <;> rfl
  have hpw : p = flipR w j := by rw [hj, yazb_flip_twice]
  rcases yazb_close hqr with he | ⟨i, hi⟩
  · subst r
    have hpq : yazbApart p q := by
      rcases hp with h | h | h
      · exact h
      · exact h
      · exact (h.1 rfl).elim
    rcases yazb_close hqw with he | ⟨i, hi⟩
    · exact (hpq.2 j (hj.symm.trans he.symm)).elim
    have hp' : p = flipR (flipR q i) j := by rw [hpw, hi]
    have hij : i ≠ j := by
      intro he
      subst j
      exact hpq.1 (hp'.trans (yazb_flip_twice q i))
    obtain ⟨π, ha, he⟩ := yazb_perm_two hea.symm hij.symm
    have hfar : flipR (flipR p (π a)) (π e) = q := by
      rw [ha, he]
      simp only [hp', yazb_flip_twice]
    have hd' := yazb_pair_move u y a e m hD p π q (Or.inr hfar.symm)
    rw [hfar] at hd'
    refine ⟨π, Or.inr (Or.inl ?_)⟩
    cases m with
    | none =>
      rw [hd']
      exact yazb_apart_symm hpq
    | some f =>
      have hf := hm f rfl
      have hif : i ≠ π f := fun h => hf.2 (π.injective (h.symm.trans he.symm))
      have hjf : j ≠ π f := fun h => hf.1 (π.injective (h.symm.trans ha.symm))
      rw [hd', yazb_dest_flip, hp']
      exact yazb_apart_symm (yazb_apart_triple q hij hif hjf)
  · have hwedge : w = q ∨ w = r := by
      rcases yazb_close hqw with h | ⟨l, hl⟩
      · exact Or.inl h.symm
      · by_cases hil : i = l
        · exact Or.inr (hl.symm.trans (by simpa only [hil] using hi))
        · have hh := yazb_apart_flips q hil
          rw [hi, hl] at hh
          exact (hrw hh).elim
    have hpedge : p ≠ q ∧ p ≠ r := by
      constructor
      · intro he
        have hh : yazbAlive q q r := by simpa only [he] using hp
        rcases hh with h | h | h
        · exact h.1 rfl
        · exact hqr h
        · exact hqr h
      · intro he
        have hh : yazbAlive r q r := by simpa only [he] using hp
        rcases hh with h | h | h
        · exact hqr (yazb_apart_symm h)
        · exact h.1 rfl
        · exact hqr h
    have hpair : (q = w ∧ r = flipR w i) ∨ (q = flipR w i ∧ r = w) := by
      rcases hwedge with h | h
      · exact Or.inl ⟨h.symm, hi.symm.trans (congrArg (fun x => flipR x i) h.symm)⟩
      · refine Or.inr ⟨?_, h.symm⟩
        calc
          q = flipR (flipR q i) i := (yazb_flip_twice q i).symm
          _ = flipR r i := congrArg (fun x => flipR x i) hi
          _ = flipR w i := congrArg (fun x => flipR x i) h.symm
    have hji : j ≠ i := by
      intro h
      have hp' : p = flipR w i := hpw.trans (congrArg (flipR w) h)
      exact hpair.elim (fun h => hpedge.2 (hp'.trans h.2.symm))
        (fun h => hpedge.1 (hp'.trans h.1.symm))
    obtain ⟨π, ha, hb⟩ := yazb_perm_two hab hji
    have hst : (q = w ∧ r = flipR w (π b)) ∨ (q = flipR w (π b) ∧ r = w) := by
      simpa only [hb] using hpair
    have hpa : p = flipR w (π a) := by simpa only [ha] using hpw
    have hmove : yazbAfter u p q r π = flipR (flipR w (π a)) (π e) :=
      (congrArg (fun s => yazbAfter u s q r π) hpa).trans
        (yazb_end_move u y a b e hE w π q r hst)
    have hgood : yazbApart w (yazbAfter u p q r π) := by
      rw [hmove]
      exact yazb_apart_double w (show π a ≠ π e from fun h => hea (π.injective h.symm))
    rcases hpair with h | h
    · refine ⟨π, Or.inr (Or.inl ?_)⟩
      exact Eq.mpr (congrArg (fun x => yazbApart x (yazbAfter u p q r π)) h.1) hgood
    · refine ⟨π, Or.inr (Or.inr ?_)⟩
      exact Eq.mpr (congrArg (fun x => yazbApart x (yazbAfter u p q r π)) h.2) hgood

/-- A three-word cycle configuration around a centre word `c`. Either `p = flipR c i`, `q = flipR c j` and `r = c` for distinct `i ≠ j`; or `p = flipR c j`, `q = c` and `r = flipR (flipR c i) l` for pairwise distinct `i, j, l`; or `p = c`, `q = flipR (flipR c i) l` and `r = c` for `i ≠ l`. -/
def yazbCycle {d : ℕ} (p q r : yazbWord d) : Prop :=
  (∃ c i j, i ≠ j ∧ p = flipR c i ∧ q = flipR c j ∧ r = c) ∨
  (∃ c i j l, i ≠ j ∧ i ≠ l ∧ j ≠ l ∧
    p = flipR c j ∧ q = c ∧ r = flipR (flipR c i) l) ∨
  (∃ c i l, i ≠ l ∧ p = c ∧ q = flipR (flipR c i) l ∧ r = c)

/-- A cycle triple is not collapsed at its first two words: if `h : yazbCycle p q r`, then `¬ (p = q ∧ p = r)`, since in each of the three forms a flip (or double flip) of `c` is equated with `c` under the assumed equalities. -/
private theorem yazb_cycle_separated {d : ℕ} (p q r : yazbWord d) (h : yazbCycle p q r) :
    ¬ (p = q ∧ p = r) := by
  intro hEq
  rcases h with ⟨c, i, j, _, hp, _, hr⟩ |
    ⟨c, i, j, l, _, _, _, hp, hq, _⟩ | ⟨c, i, l, hil, hp, hq, _⟩
  · exact yazb_flip_ne c i (hp.symm.trans (hEq.2.trans hr))
  · exact yazb_flip_ne c j (hp.symm.trans (hEq.1.trans hq))
  · exact (yazb_apart_double c hil).1 (hp.symm.trans (hEq.1.trans hq))

private theorem yazb_cycle_step {d : ℕ} (u : HRule) (y : yazbWord d) (a b e : Fin d)
    (hab : a ≠ b) (hea : e ≠ a) (heb : e ≠ b)
    (hE : u.move d (hview .none ![flipR y a, y, flipR y b] (flipR y a) 1) = some e)
    (hZ : u.move d (hview .none ![flipR (flipR y a) e, y, flipR y b] (flipR y b) 1) = some b)
    (m : Option (Fin d))
    (hD : u.move d (hview .none ![y, flipR (flipR y a) e, y] y 1) = m)
    (hm : m = some a ∨ m = some e)
    (p q r : yazbWord d) (hp : yazbCycle p q r) :
    ∃ π, yazbCycle q r (yazbAfter u p q r π) := by
  rcases hp with ⟨c, i, j, hij, hp, hq, hr⟩ |
    ⟨c, i, j, l, hij, hil, hjl, hp, hq, hr⟩ | ⟨c, i, l, hil, hp, hq, hr⟩
  · subst p
    subst q
    subst r
    obtain ⟨π, ha, hb⟩ := yazb_perm_two hab hij
    have hst : (flipR c j = c ∧ c = flipR c (π b)) ∨
        (flipR c j = flipR c (π b) ∧ c = c) :=
      Or.inr ⟨congrArg (flipR c) hb.symm, rfl⟩
    have hmove := yazb_end_move u y a b e hE c π (flipR c j) c hst
    rw [ha] at hmove
    refine ⟨π, Or.inr (Or.inl ⟨c, i, j, π e, hij, ?_, ?_, rfl, rfl, hmove⟩)⟩
    · rw [← ha]
      exact fun h => hea (π.injective h.symm)
    · rw [← hb]
      exact fun h => heb (π.injective h.symm)
  · subst p
    subst q
    subst r
    obtain ⟨π, ha, hb, he⟩ := yazb_perm_three hab hea heb hij hil hjl
    have hmove := yazb_onto_move u y a b e hZ c π
    rw [ha, hb, he] at hmove
    exact ⟨π, Or.inr (Or.inr ⟨c, i, l, hil, rfl, rfl, hmove⟩)⟩
  · subst p
    subst q
    subst r
    obtain ⟨π, ha, he⟩ := yazb_perm_two hea.symm hil
    have hmove := yazb_pair_move u y a e m hD c π c (Or.inl rfl)
    rw [ha, he] at hmove
    rcases hm with h | h
    · rw [h, yazb_dest_flip, ha] at hmove
      exact ⟨π, Or.inl ⟨flipR c i, l, i, hil.symm, rfl,
        (yazb_flip_twice c i).symm, hmove⟩⟩
    · rw [h, yazb_dest_flip, he] at hmove
      exact ⟨π, Or.inl ⟨flipR c l, i, l, hil, yazb_flip_comm c i l,
        (yazb_flip_twice c l).symm, hmove⟩⟩

def yazbAct (k : ℕ) (hk : 1 ≤ k) (t : ℕ) : Fin k :=
  ⟨t % k, Nat.mod_lt _ hk⟩

open MobilityMatters.Schedule in
def yazbSched (k : ℕ) (hk : 1 ≤ k) : RoundSchedule (Fin k) :=
  fun t => {yazbAct k hk t}

open MobilityMatters.Schedule in
theorem yazb_sched_ok (k : ℕ) (hk : 1 ≤ k) :
    Models.axes_hypercube_rr.scheduler.allows Models.axes_hypercube_rr.order (yazbSched k hk) := by
  show IsSequential (yazbSched k hk) ∧ RoundRobin (yazbSched k hk)
  refine ⟨⟨fun t => ⟨yazbAct k hk t, rfl⟩, fun a t => ?_⟩, ⟨1, fun t j hj => ?_⟩⟩
  · refine ⟨t * k + a.val, by nlinarith, ?_⟩
    show a ∈ ({yazbAct k hk (t * k + a.val)} : Set (Fin k))
    rw [Set.mem_singleton_iff]
    ext
    simp [yazbAct, Nat.add_comm (t * k), Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt a.isLt]
  · show ({yazbAct k hk t} : Set (Fin k)) = {(1 : Equiv.Perm (Fin k)) j}
    congr 1
    ext
    simp [yazbAct, hj]

def yazbExec {d k : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k) (st : Fin k → yazbWord d)
    (u : HRule) (pos : ℕ → Fin k → yazbWord d) (F : ℕ → Equiv.Perm (Fin d))
    (h0 : pos 0 = st)
    (hstep : ∀ t, pos (t + 1) = Function.update (pos t) (yazbAct k hk t)
      (hdest (pos t (yazbAct k hk t)) (F t)
        (u.move d (hview .none (pos t) (pos t (yazbAct k hk t)) (F t))))) :
    HExecution Models.axes_hypercube_rr ⟨d, hd, k, hk, st⟩ u where
  pos := pos
  active := yazbSched k hk
  frame := fun t _ => F t
  start := h0
  sched := yazb_sched_ok k hk
  step_active t j hj := by
    have hj' : j = yazbAct k hk t := hj
    subst j
    rw [hstep, Function.update_self] <;> rfl
  step_idle t j hj := by
    have hj' : j ≠ yazbAct k hk t := hj
    rw [hstep]
    exact Function.update_of_ne hj' _ _

def yazbIndex (a i : Fin 3) : Fin 3 :=
  ⟨(i.val + 3 - a.val) % 3, by omega⟩

private theorem yazb_index_zero (i : Fin 3) : yazbIndex 0 i = i := by
  apply Fin.ext
  change (i.val + 3 - 0) % 3 = i.val
  omega

private theorem yazb_index_self (a : Fin 3) : yazbIndex a a = 0 := by
  fin_cases a <;> decide

private theorem yazb_index_surj (a : Fin 3) : Function.Surjective (yazbIndex a) := by
  intro i
  fin_cases a <;> fin_cases i <;> decide

private theorem yazb_rotate {d : ℕ} (a : Fin 3) (p q r w : yazbWord d) :
    (fun i => (![q, r, w] : Fin 3 → yazbWord d) (yazbIndex (a + 1) i)) =
      Function.update (fun i => (![p, q, r] : Fin 3 → yazbWord d) (yazbIndex a i)) a w := by
  funext i
  fin_cases a <;> fin_cases i <;> rfl

private theorem yazb_run {d : ℕ} (hd : 1 ≤ d) (u : HRule)
    (P : yazbWord d → yazbWord d → yazbWord d → Prop)
    (hsep : ∀ p q r, P p q r → ¬ (p = q ∧ p = r))
    (hstep : ∀ p q r, P p q r → ∃ π, P q r (yazbAfter u p q r π))
    (p q r : yazbWord d) (hinit : P p q r) :
    ¬ hSolves Models.axes_hypercube_rr u ⟨d, hd, 3, by decide, ![p, q, r]⟩ := by
  classical
  let T := {s : yazbWord d × yazbWord d × yazbWord d // P s.1 s.2.1 s.2.2}
  let F (s : T) := Classical.choose (hstep s.val.1 s.val.2.1 s.val.2.2 s.property)
  let next (s : T) : T :=
    ⟨(s.val.2.1, s.val.2.2, yazbAfter u s.val.1 s.val.2.1 s.val.2.2 (F s)),
      Classical.choose_spec (hstep s.val.1 s.val.2.1 s.val.2.2 s.property)⟩
  let seq : ℕ → T := Nat.rec ⟨(p, q, r), hinit⟩ (fun _ s => next s)
  let ac := yazbAct 3 (by decide)
  let cfg (t : ℕ) : Fin 3 → yazbWord d :=
    ![(seq t).val.1, (seq t).val.2.1, (seq t).val.2.2]
  let pos (t : ℕ) (i : Fin 3) := cfg t (yazbIndex (ac t) i)
  have hac (t : ℕ) : ac (t + 1) = ac t + 1 := by
    apply Fin.ext
    exact (Nat.mod_add_mod t 3 1).symm
  have hp (t : ℕ) : pos t (ac t) = (seq t).val.1 := by
    change cfg t (yazbIndex (ac t) (ac t)) = _
    rw [yazb_index_self] <;> rfl
  have hv (t : ℕ) :
      hview .none (pos t) (seq t).val.1 (F (seq t)) =
        hview .none (cfg t) (seq t).val.1 (F (seq t)) := by
    apply yazb_view_same
    intro z
    constructor
    · rintro ⟨i, hi⟩
      exact ⟨yazbIndex (ac t) i, hi⟩
    · rintro ⟨i, hi⟩
      obtain ⟨j, hj⟩ := yazb_index_surj (ac t) i
      exact ⟨j, by change cfg t (yazbIndex (ac t) j) = _; rw [hj]; exact hi⟩
  have h0 : pos 0 = ![p, q, r] := by
    have hzero : ac 0 = 0 := by
      apply Fin.ext
      change 0 % 3 = 0
      decide
    have hcfg : cfg 0 = ![p, q, r] := rfl
    funext i
    change cfg 0 (yazbIndex (ac 0) i) = _
    rw [hzero, yazb_index_zero, hcfg]
  have hs (t : ℕ) : pos (t + 1) = Function.update (pos t) (ac t)
      (hdest (pos t (ac t)) (F (seq t))
        (u.move d (hview .none (pos t) (pos t (ac t)) (F (seq t))))) := by
    rw [hp t, hv t]
    change (fun i => cfg (t + 1) (yazbIndex (ac (t + 1)) i)) =
      Function.update (fun i => cfg t (yazbIndex (ac t) i)) (ac t)
        (yazbAfter u (seq t).val.1 (seq t).val.2.1 (seq t).val.2.2 (F (seq t)))
    rw [hac t]
    exact yazb_rotate (ac t) (seq t).val.1 (seq t).val.2.1 (seq t).val.2.2 _
  let ex := yazbExec hd (by decide : 1 ≤ 3) ![p, q, r] u pos (fun t => F (seq t)) h0 hs
  intro hsolve
  refine not_gathers_of_forall (pos := pos) ?_ (hsolve.2 ex)
  intro t hg
  have heq (i : Fin 3) : (seq t).val.1 = cfg t i := by
    obtain ⟨j, hj⟩ := yazb_index_surj (ac t) i
    have h := hg (ac t) j
    change pos t (ac t) = pos t j at h
    rw [hp t] at h
    change (seq t).val.1 = cfg t (yazbIndex (ac t) j) at h
    rwa [hj] at h
  exact hsep _ _ _ (seq t).property ⟨heq 1, heq 2⟩

/-- After the endpoint leaves along `e`, the centre moves along `a` or `e`; in `Q1` the endpoint `flipR y b` moves along `b` onto `y`. -/
theorem path3_bad_endOut_high_cStay_yToward_zOnto (u : HRule) {d : ℕ} (hd : 1 ≤ d) (hd4 : 4 ≤ d) (y : Fin d → Bool)
    (a b e : Fin d) (hab : a ≠ b) (hea : e ≠ a) (heb : e ≠ b)
    (hA : u.move d (hview .none ![y, flipR y a] y 1) = some a)
    (hE : u.move d (hview .none ![flipR y a, y, flipR y b] (flipR y a) 1) = some e)
    (hC : u.move d (hview .none ![flipR y a, y, flipR y b] y 1) = none)
    (j : Fin d) (hj : j = a ∨ j = e) (hY : u.move d (hview .none ![flipR (flipR y a) e, y, flipR y b] y 1) = some j)
    (hZ : u.move d (hview .none ![flipR (flipR y a) e, y, flipR y b] (flipR y b) 1) = some b) :
    ∃ k, ∃ hk : 1 ≤ k, ∃ c : Fin k → (Fin d → Bool),
      (∀ j, c j = flipR y a ∨ c j = y ∨ c j = flipR y b) ∧ (∃ j, c j = flipR y a) ∧
      (∃ j, c j = y) ∧ (∃ j, c j = flipR y b) ∧
      ¬ hSolves Models.axes_hypercube_rr u ⟨d, hd, k, hk, c⟩ := by
  classical
  refine ⟨3, by decide, ![flipR y a, flipR y b, y], ?_, ⟨0, rfl⟩, ⟨2, rfl⟩, ⟨1, rfl⟩, ?_⟩
  · intro i
    fin_cases i
    · exact Or.inl rfl
    · exact Or.inr (Or.inr rfl)
    · exact Or.inr (Or.inl rfl)
  · let m := u.move d (hview .none ![y, flipR (flipR y a) e, y] y 1)
    have hD : u.move d (hview .none ![y, flipR (flipR y a) e, y] y 1) = m := rfl
    by_cases hm : m = some a ∨ m = some e
    · exact yazb_run hd u yazbCycle yazb_cycle_separated
        (yazb_cycle_step u y a b e hab hea heb hE hZ m hD hm)
        _ _ _ (Or.inl ⟨y, a, b, hab, rfl, rfl, rfl⟩)
    · have hf (f : Fin d) (h : m = some f) : f ≠ a ∧ f ≠ e := by
        constructor
        · intro he
          exact hm (Or.inl (by simpa only [he] using h))
        · intro he
          exact hm (Or.inr (by simpa only [he] using h))
      exact yazb_run hd u yazbAlive yazb_alive_separated
        (yazb_alive_step u y a b e hab hea heb hE m hD hf)
        _ _ _ (Or.inl (yazb_apart_flips y hab))

end MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeUPath3EndOutHighCStayYAZB

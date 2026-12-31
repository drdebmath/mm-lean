module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.HypercubeRr
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.DupYazbPermTwo

@[expose] public section

/-!
# Hypercubes, round robin: a three-node path, the endpoint leaves the square, dimension at least 4, the centre stays, the centre leaves the cube of a, b, e, then the other endpoint moves onto the centre

Source: [Cicerone2025Gathering] Theorem 3 p.7, Corollary 1 p.8, §5.2 p.9, §3 p.4 (an occupancy
is gatherable if one algorithm gathers all its placements).  Subtask of #1496
(`path3_bad_endOut_high_cStay_yOut`, `HypercubeUPath3EndOutHighCStayYF.lean`), split by the
answer `Z` of the rule at the endpoint `flipR y b` (frame `1`) in `Q1`: occupied
`flipR (flipR y a) e`, `y`, `flipR y b`.

| Source | Lean name | Status |
| --- | --- | --- |
| Corollary 1 p.8, dimension at least 4, centre stays, centre leaves the cube of a, b, e, then the other endpoint moves onto the centre | `path3_bad_endOut_high_cStay_yOut_zOnto` | PROVED |
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeUPath3EndOutHighCStayYFZB

open MobilityMatters.Formalization
open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs

/-- The word `p` with the coordinate `i` flipped. -/
def flipR {d : ℕ} (p : Fin d → Bool) (i : Fin d) : Fin d → Bool :=
  fun l => xor (p l) (decide (l = i))

/-- A node of the `d`-dimensional hypercube, written as a word of `d` bits, `Fin d → Bool`. -/
abbrev yfzbWord (d : ℕ) := Fin d → Bool

/-- Flipping any coordinate `i` of the word `p` gives a different word: `flipR p i ≠ p`. -/
private theorem yfzb_flip_ne {d : ℕ} (p : yfzbWord d) (i : Fin d) : flipR p i ≠ p := by
  intro h
  have hbit := congrFun h i
  cases hp : p i <;> simp [flipR, hp] at hbit

/-- Flipping the same coordinate `i` twice returns the word `p`: `flipR (flipR p i) i = p`. -/
private theorem yfzb_flip_twice {d : ℕ} (p : yfzbWord d) (i : Fin d) :
    flipR (flipR p i) i = p := by
  funext k
  simp only [flipR]
  cases p k <;> cases decide (k = i) <;> rfl

/-- Flips of the coordinates `i` and `j` of the word `p` commute: `flipR (flipR p i) j = flipR (flipR p j) i`. -/
private theorem yfzb_flip_comm {d : ℕ} (p : yfzbWord d) (i j : Fin d) :
    flipR (flipR p i) j = flipR (flipR p j) i := by
  funext k
  simp only [flipR]
  cases p k <;> cases decide (k = i) <;> cases decide (k = j) <;> rfl

/-- The words `p` and `q` are apart: they are different and not adjacent, so no single flip `flipR p i` gives `q`. -/
def yfzbApart {d : ℕ} (p q : yfzbWord d) : Prop :=
  p ≠ q ∧ ∀ i, flipR p i ≠ q

/-- `yfzbApart` is symmetric: if `p` and `q` are apart (`h`), then `q` and `p` are apart. -/
private theorem yfzb_apart_symm {d : ℕ} {p q : yfzbWord d} (h : yfzbApart p q) :
    yfzbApart q p := by
  refine ⟨h.1.symm, fun i hi => h.2 i ?_⟩
  rw [← hi, yfzb_flip_twice]

/-- If `p` and `q` are not apart (`h`), they are equal or adjacent: `p = q` or `flipR p i = q` for some coordinate `i`. -/
private theorem yfzb_close {d : ℕ} {p q : yfzbWord d} (h : ¬ yfzbApart p q) :
    p = q ∨ ∃ i, flipR p i = q := by
  classical
  by_cases he : p = q
  · exact Or.inl he
  · right
    by_contra hn
    exact h ⟨he, fun i hi => hn ⟨i, hi⟩⟩

/-- If `p` and `q` differ in two distinct coordinates `i ≠ j` (`hi`, `hj`), then they are apart. -/
private theorem yfzb_apart_bits {d : ℕ} {p q : yfzbWord d} {i j : Fin d}
    (hij : i ≠ j) (hi : p i ≠ q i) (hj : p j ≠ q j) : yfzbApart p q := by
  refine ⟨fun h => hi (congrFun h i), ?_⟩
  intro k h
  by_cases hik : i = k
  · have hjk : j ≠ k := fun hjk => hij (hik.trans hjk.symm)
    exact hj (by simpa [flipR, hjk] using congrFun h j)
  · exact hi (by simpa [flipR, hik] using congrFun h i)

/-- For distinct coordinates `i ≠ j`, the words `flipR p i` and `flipR p j` are apart. -/
private theorem yfzb_apart_flips {d : ℕ} (p : yfzbWord d) {i j : Fin d} (hij : i ≠ j) :
    yfzbApart (flipR p i) (flipR p j) := by
  apply yfzb_apart_bits hij
  · cases hp : p i <;> simp [flipR, hp, hij]
  · cases hp : p j <;> simp [flipR, hp, hij.symm]

/-- For distinct coordinates `i ≠ j`, the word `p` and `flipR (flipR p i) j` are apart. -/
private theorem yfzb_apart_double {d : ℕ} (p : yfzbWord d) {i j : Fin d} (hij : i ≠ j) :
    yfzbApart p (flipR (flipR p i) j) := by
  simpa only [yfzb_flip_twice] using yfzb_apart_flips (flipR p i) hij

/-- For pairwise distinct coordinates `i`, `j`, `l`, the word `flipR (flipR (flipR p i) j) l` and `p` are apart. -/
private theorem yfzb_apart_triple {d : ℕ} (p : yfzbWord d) {i j l : Fin d}
    (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) :
    yfzbApart (flipR (flipR (flipR p i) j) l) p := by
  apply yfzb_apart_bits hij
  · cases hp : p i <;> simp [flipR, hp, hij, hil]
  · cases hp : p j <;> simp [flipR, hp, hij.symm, hjl]

/-- For `a ≠ b` and `i ≠ j` there is a permutation `π` of the coordinates `Fin d` with `π a = i` and `π b = j`. -/
private theorem yfzb_perm_two {d : ℕ} {a b i j : Fin d} (hab : a ≠ b) (hij : i ≠ j) :
    ∃ π : Equiv.Perm (Fin d), π a = i ∧ π b = j :=
  MobilityMatters.Survey.GatheringObliviousGraphs.Shared.DupYazbPermTwo.perm_two hab hij

/-- For pairwise distinct source coordinates `a`, `b` and `e` and pairwise distinct target coordinates `i`, `j` and `l`, there is a permutation `π` of the coordinates `Fin d` sending `a` to `i`, `b` to `j` and `e` to `l`. -/
private theorem yfzb_perm_three {d : ℕ} {a b e i j l : Fin d}
    (hab : a ≠ b) (hea : e ≠ a) (heb : e ≠ b)
    (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) :
    ∃ π : Equiv.Perm (Fin d), π a = i ∧ π b = j ∧ π e = l :=
  MobilityMatters.Survey.GatheringObliviousGraphs.Shared.DupYazbPermTwo.perm_three hab hea heb hij hil hjl

/-- For a permutation `π` of `Fin d` and coordinates `i` and `j`, the decisions `π.symm i = j` and `i = π j` agree. -/
private theorem yfzb_perm_bit {d : ℕ} (π : Equiv.Perm (Fin d)) (i j : Fin d) :
    decide (π.symm i = j) = decide (i = π j) := by
  by_cases h : i = π j
  · have h' : π.symm i = j := by rw [h, π.symm_apply_apply]
    simp [h]
  · have h' : π.symm i ≠ j := fun he => h (by rw [← he, π.apply_symm_apply])
    simp [h, h']

/-- Moving from `p` in coordinate `j` under the frame `π` gives `hdest p π (some j) = flipR p (π j)`: the coordinate flipped in `p` is `π j`. -/
private theorem yfzb_dest_flip {d : ℕ} (p : yfzbWord d) (π : Equiv.Perm (Fin d))
    (j : Fin d) : hdest p π (some j) = flipR p (π j) := by
  funext i
  change xor (p i) (decide (π.symm i = j)) = xor (p i) (decide (i = π j))
  rw [yfzb_perm_bit]

/-- The word map `yfzbMap p q π` re-roots words from `p` to `q` along the coordinate permutation `π`: at coordinate `i` it takes `q i` xored with the `π.symm i` bits of `p` and of the input word `x`. It sends `p` to `q` and intertwines flips and frames. -/
def yfzbMap {d : ℕ} (p q : yfzbWord d) (π : Equiv.Perm (Fin d))
    (x : yfzbWord d) : yfzbWord d :=
  fun i => xor (q i) (xor (p (π.symm i)) (x (π.symm i)))

/-- The re-rooting map `yfzbMap p q π` sends its source root `p` to its target root `q`. -/
private theorem yfzb_map_root {d : ℕ} (p q : yfzbWord d) (π : Equiv.Perm (Fin d)) :
    yfzbMap p q π p = q := by
  funext i
  simp only [yfzbMap]
  cases q i <;> cases p (π.symm i) <;> rfl

/-- The re-rooting map `yfzbMap p q π` intertwines flips: flipping the input `x` at coordinate `j` gives the output `yfzbMap p q π x` flipped at coordinate `π j`. -/
private theorem yfzb_map_flip {d : ℕ} (p q : yfzbWord d) (π : Equiv.Perm (Fin d))
    (x : yfzbWord d) (j : Fin d) :
    yfzbMap p q π (flipR x j) = flipR (yfzbMap p q π x) (π j) := by
  funext i
  simp only [yfzbMap, flipR, yfzb_perm_bit]
  cases q i <;> cases p (π.symm i) <;> cases x (π.symm i) <;>
    cases decide (i = π j) <;> rfl

/-- The re-rooting map `yfzbMap p q π` sends the identity-frame view `hframe p 1 z` of `p` with respect to `z` to the `π`-frame view `hframe q π z` of `q` with respect to `z`. -/
private theorem yfzb_map_frame {d : ℕ} (p q : yfzbWord d) (π : Equiv.Perm (Fin d))
    (z : yfzbWord d) : yfzbMap p q π (hframe p 1 z) = hframe q π z := by
  funext i
  change xor (q i) (xor (p (π.symm i)) (xor (p (π.symm i)) (z (π.symm i)))) =
    xor (q i) (z (π.symm i))
  cases q i <;> cases p (π.symm i) <;> cases z (π.symm i) <;> rfl

/-- Cancellation for `xor`: if `xor q (xor p x) = xor q (xor p z)`, with the same `p` and `q` on both sides, then `x = z`. -/
private theorem yfzb_xor_cancel (p q x z : Bool)
    (h : xor q (xor p x) = xor q (xor p z)) : x = z := by
  cases p <;> cases q <;> cases x <;> cases z <;> first | rfl | cases h

/-- The re-rooting map `yfzbMap p q π` is injective: distinct input words have distinct images. -/
private theorem yfzb_map_injective {d : ℕ} (p q : yfzbWord d) (π : Equiv.Perm (Fin d)) :
    Function.Injective (yfzbMap p q π) := by
  intro x z h
  funext i
  apply yfzb_xor_cancel (p i) (q (π i))
  simpa only [yfzbMap, π.symm_apply_apply] using congrFun h (π i)

/-- With source root `flipR y a` and target root `flipR c (π a)`, the map `yfzbMap (flipR y a) (flipR c (π a)) π` sends `y` to `c`. -/
private theorem yfzb_map_unflip {d : ℕ} (y c : yfzbWord d) (π : Equiv.Perm (Fin d))
    (a : Fin d) : yfzbMap (flipR y a) (flipR c (π a)) π y = c := by
  calc
    _ = yfzbMap (flipR y a) (flipR c (π a)) π (flipR (flipR y a) a) := by
      rw [yfzb_flip_twice]
    _ = c := by rw [yfzb_map_flip, yfzb_map_root, yfzb_flip_twice]

/-- A no-detection view `hview .none c p π z` is `1` exactly when some entry `c r` of the configuration `c` equals the `π`-frame view `hframe p π z` of `p` with respect to `z`, and is `0` otherwise. -/
private theorem yfzb_view_none {d k : ℕ} (c : Fin k → yfzbWord d) (p : yfzbWord d)
    (π : Equiv.Perm (Fin d)) (z : yfzbWord d) :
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

/-- If, for every probe word `z`, some entry of `s` equals `hframe p π z` exactly when some entry of `t` equals `hframe q ρ z`, then the two no-detection views `hview .none s p π` and `hview .none t q ρ` are equal as functions of `z`. -/
private theorem yfzb_view_same {d k l : ℕ} {s : Fin k → yfzbWord d} {t : Fin l → yfzbWord d}
    {p q : yfzbWord d} {π ρ : Equiv.Perm (Fin d)}
    (h : ∀ z, (∃ i, s i = hframe p π z) ↔ (∃ i, t i = hframe q ρ z)) :
    hview .none s p π = hview .none t q ρ := by
  funext z
  simp only [yfzb_view_none, h z]

/-- Occupancy of the three-word configuration `![p, q, r] : Fin 3 → yfzbWord d`: some entry equals `z` if and only if `p = z`, `q = z` or `r = z`. The three cases are the indices `0`, `1` and `2` of the vector. -/
private theorem yfzb_occ {d : ℕ} (p q r z : yfzbWord d) :
    (∃ i : Fin 3, (![p, q, r] : Fin 3 → yfzbWord d) i = z) ↔ p = z ∨ q = z ∨ r = z := by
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

/-- Transport of a no-detection view along the re-rooting map `yfzbMap p q π`. If, for every probe word `z`, the words `s₁`, `s₂`, `s₃` are equal to `z` exactly when the images `yfzbMap p q π x₁`, `yfzbMap p q π x₂`, `yfzbMap p q π x₃` are equal to `z` (`h`), then the view of `![s₁, s₂, s₃]` at root `q` under frame `π` equals the view of `![x₁, x₂, x₃]` at root `p` under the identity frame. -/
private theorem yfzb_view_transport {d : ℕ} {p q x₁ x₂ x₃ s₁ s₂ s₃ : yfzbWord d}
    {π : Equiv.Perm (Fin d)}
    (h : ∀ z, (s₁ = z ∨ s₂ = z ∨ s₃ = z) ↔
      (yfzbMap p q π x₁ = z ∨ yfzbMap p q π x₂ = z ∨ yfzbMap p q π x₃ = z)) :
    hview .none ![s₁, s₂, s₃] q π = hview .none ![x₁, x₂, x₃] p 1 := by
  apply yfzb_view_same
  intro z
  have htest (x : yfzbWord d) :
      yfzbMap p q π x = yfzbMap p q π (hframe p 1 z) ↔ x = hframe p 1 z :=
    ⟨fun he => yfzb_map_injective p q π he, fun he => congrArg (yfzbMap p q π) he⟩
  rw [yfzb_occ, yfzb_occ, h, ← yfzb_map_frame p q π z]
  simp only [htest]

/-- The next position of the first robot in the configuration `![p, q, r]`, under the rule `u` and frame `π`: the destination `hdest p π (u.move d (hview .none ![p, q, r] p π))`, i.e. the rule's answer at the no-detection view of `p` in `![p, q, r]` is turned into a move from `p` along `π`. -/
def yfzbAfter {d : ℕ} (u : HRule) (p q r : yfzbWord d) (π : Equiv.Perm (Fin d)) :
    yfzbWord d :=
  hdest p π (u.move d (hview .none ![p, q, r] p π))

/-- The endpoint move, transported along `π`. From the reference configuration `![flipR y a, y, flipR y b]` at root `flipR y a` under the identity frame, `hE` says `u` answers `some e`. Then, for `c` and the pair `s`, `t` with `hst` saying `s` and `t` are `c` and `flipR c (π b)` in either order, the first robot of `![flipR c (π a), s, t]` moves under frame `π` to `flipR (flipR c (π a)) (π e)`: the endpoint flips coordinate `π e` of its own word. -/
private theorem yfzb_end_move {d : ℕ} (u : HRule) (y : yfzbWord d) (a b e : Fin d)
    (hE : u.move d (hview .none ![flipR y a, y, flipR y b] (flipR y a) 1) = some e)
    (c : yfzbWord d) (π : Equiv.Perm (Fin d)) (s t : yfzbWord d)
    (hst : (s = c ∧ t = flipR c (π b)) ∨ (s = flipR c (π b) ∧ t = c)) :
    yfzbAfter u (flipR c (π a)) s t π = flipR (flipR c (π a)) (π e) := by
  have hv : hview .none ![flipR c (π a), s, t] (flipR c (π a)) π =
      hview .none ![flipR y a, y, flipR y b] (flipR y a) 1 := by
    apply yfzb_view_transport
    intro z
    rcases hst with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp only [yfzb_map_root, yfzb_map_flip, yfzb_map_unflip] <;> tauto
  unfold yfzbAfter
  rw [hv, hE, yfzb_dest_flip]

/-- The onto move, transported along `π`. From the reference configuration `![flipR (flipR y a) e, y, flipR y b]` at root `flipR y b` under the identity frame, `hZ` says `u` answers `some b`. Then the first robot of `![flipR c (π b), c, flipR (flipR c (π a)) (π e)]` moves under frame `π` to `c`: it flips coordinate `π b` of its own word, landing on the centre `c`. -/
private theorem yfzb_onto_move {d : ℕ} (u : HRule) (y : yfzbWord d) (a b e : Fin d)
    (hZ : u.move d (hview .none ![flipR (flipR y a) e, y, flipR y b] (flipR y b) 1) = some b)
    (c : yfzbWord d) (π : Equiv.Perm (Fin d)) :
    yfzbAfter u (flipR c (π b)) c (flipR (flipR c (π a)) (π e)) π = c := by
  have hv : hview .none ![flipR c (π b), c, flipR (flipR c (π a)) (π e)] (flipR c (π b)) π =
      hview .none ![flipR (flipR y a) e, y, flipR y b] (flipR y b) 1 := by
    apply yfzb_view_transport
    intro z
    simp only [yfzb_map_root, yfzb_map_flip, yfzb_map_unflip]
    tauto
  unfold yfzbAfter
  rw [hv, hZ, yfzb_dest_flip, yfzb_flip_twice]

/-- The pair move, transported along `π`. From the reference configuration `![y, flipR (flipR y a) e, y]` at root `y` under the identity frame, `hD` says `u` answers `m`. Then, with `ht` saying `t` is `c` or `flipR (flipR c (π a)) (π e)`, the first robot of `![c, flipR (flipR c (π a)) (π e), t]` moves under frame `π` to `hdest c π m`, the destination of `m` from `c` along `π`. -/
private theorem yfzb_pair_move {d : ℕ} (u : HRule) (y : yfzbWord d) (a e : Fin d)
    (m : Option (Fin d))
    (hD : u.move d (hview .none ![y, flipR (flipR y a) e, y] y 1) = m)
    (c : yfzbWord d) (π : Equiv.Perm (Fin d)) (t : yfzbWord d)
    (ht : t = c ∨ t = flipR (flipR c (π a)) (π e)) :
    yfzbAfter u c (flipR (flipR c (π a)) (π e)) t π = hdest c π m := by
  have hv : hview .none ![c, flipR (flipR c (π a)) (π e), t] c π =
      hview .none ![y, flipR (flipR y a) e, y] y 1 := by
    apply yfzb_view_transport
    intro z
    rcases ht with rfl | rfl <;> simp only [yfzb_map_flip, yfzb_map_root] <;> tauto
  unfold yfzbAfter
  rw [hv, hD]

/-- The alive condition on a three-word configuration `p q r`: at least one pair among `p` and `q`, `p` and `r`, and `q` and `r` is `yfzbApart`, i.e. distinct and not adjacent. In particular the three words are not all equal. -/
def yfzbAlive {d : ℕ} (p q r : yfzbWord d) : Prop :=
  yfzbApart p q ∨ yfzbApart p r ∨ yfzbApart q r

/-- Rotating the triple preserves aliveness: if `h : yfzbAlive p q r`, then `yfzbAlive q r p`. The apart pair is carried to the corresponding pair of the rotated triple, using `yfzb_apart_symm` when the pair is reversed. -/
private theorem yfzb_alive_rotate {d : ℕ} {p q r : yfzbWord d} (h : yfzbAlive p q r) :
    yfzbAlive q r p := by
  rcases h with h | h | h
  · exact Or.inr (Or.inl (yfzb_apart_symm h))
  · exact Or.inr (Or.inr (yfzb_apart_symm h))
  · exact Or.inl h

/-- An alive triple is separated: if `h : yfzbAlive p q r`, then `¬ (p = q ∧ p = r)`. Some pair is apart, and apart words are distinct, so `p`, `q` and `r` cannot all be the same word. -/
private theorem yfzb_alive_separated {d : ℕ} (p q r : yfzbWord d) (h : yfzbAlive p q r) :
    ¬ (p = q ∧ p = r) := by
  rintro ⟨hq, hr⟩
  rcases h with h | h | h
  · exact h.1 hq
  · exact h.1 hr
  · exact h.1 (hq.symm.trans hr)

/-- One alive step, with a frame chosen from the data of the move. Given `hab : a ≠ b`, `hea : e ≠ a`, `_heb : e ≠ b`, the endpoint answer `hE` at `![flipR y a, y, flipR y b]`, the pair answer `hD` at `![y, flipR (flipR y a) e, y]`, and `hm` saying any coordinate `f` answered by `m` differs from both `a` and `e`, then for every alive triple `p q r` (`hp`) there is a frame `π` such that the rotated triple `q r (yfzbAfter u p q r π)` is alive. The identity frame is used when the step already preserves aliveness; otherwise `π` is chosen from the positions of `p`, `q`, `r` and the destination of `p` so that `yfzb_end_move` or `yfzb_pair_move` applies. -/
private theorem yfzb_alive_step {d : ℕ} (u : HRule) (y : yfzbWord d) (a b e : Fin d)
    (hab : a ≠ b) (hea : e ≠ a) (_heb : e ≠ b)
    (hE : u.move d (hview .none ![flipR y a, y, flipR y b] (flipR y a) 1) = some e)
    (m : Option (Fin d))
    (hD : u.move d (hview .none ![y, flipR (flipR y a) e, y] y 1) = m)
    (hm : ∀ f, m = some f → f ≠ a ∧ f ≠ e)
    (p q r : yfzbWord d) (hp : yfzbAlive p q r) :
    ∃ π, yfzbAlive q r (yfzbAfter u p q r π) := by
  classical
  let w := yfzbAfter u p q r 1
  by_cases hw : yfzbAlive q r w
  · exact ⟨1, hw⟩
  have hqr : ¬ yfzbApart q r := fun h => hw (Or.inl h)
  have hqw : ¬ yfzbApart q w := fun h => hw (Or.inr (Or.inl h))
  have hrw : ¬ yfzbApart r w := fun h => hw (Or.inr (Or.inr h))
  obtain ⟨j, hj⟩ : ∃ j, w = flipR p j := by
    cases ha : u.move d (hview .none ![p, q, r] p 1) with
    | none =>
      have he : w = p := by simp [w, yfzbAfter, ha, hdest]
      exact (hw (he.symm ▸ yfzb_alive_rotate hp)).elim
    | some j =>
      refine ⟨j, ?_⟩
      change hdest p 1 (u.move d (hview .none ![p, q, r] p 1)) = _
      (rw [ha, yfzb_dest_flip]; rfl)
  have hpw : p = flipR w j := by rw [hj, yfzb_flip_twice]
  rcases yfzb_close hqr with he | ⟨i, hi⟩
  · subst r
    have hpq : yfzbApart p q := by
      rcases hp with h | h | h
      · exact h
      · exact h
      · exact (h.1 rfl).elim
    rcases yfzb_close hqw with he | ⟨i, hi⟩
    · exact (hpq.2 j (hj.symm.trans he.symm)).elim
    have hp' : p = flipR (flipR q i) j := by rw [hpw, hi]
    have hij : i ≠ j := by
      intro he
      subst j
      exact hpq.1 (hp'.trans (yfzb_flip_twice q i))
    obtain ⟨π, ha, he⟩ := yfzb_perm_two hea.symm hij.symm
    have hfar : flipR (flipR p (π a)) (π e) = q := by
      rw [ha, he]
      simp only [hp', yfzb_flip_twice]
    have hd' := yfzb_pair_move u y a e m hD p π q (Or.inr hfar.symm)
    rw [hfar] at hd'
    refine ⟨π, Or.inr (Or.inl ?_)⟩
    cases m with
    | none =>
      rw [hd']
      exact yfzb_apart_symm hpq
    | some f =>
      have hf := hm f rfl
      have hif : i ≠ π f := fun h => hf.2 (π.injective (h.symm.trans he.symm))
      have hjf : j ≠ π f := fun h => hf.1 (π.injective (h.symm.trans ha.symm))
      rw [hd', yfzb_dest_flip, hp']
      exact yfzb_apart_symm (yfzb_apart_triple q hij hif hjf)
  · have hwedge : w = q ∨ w = r := by
      rcases yfzb_close hqw with h | ⟨l, hl⟩
      · exact Or.inl h.symm
      · by_cases hil : i = l
        · exact Or.inr (hl.symm.trans (by simpa only [hil] using hi))
        · have hh := yfzb_apart_flips q hil
          rw [hi, hl] at hh
          exact (hrw hh).elim
    have hpedge : p ≠ q ∧ p ≠ r := by
      constructor
      · intro he
        have hh : yfzbAlive q q r := by simpa only [he] using hp
        rcases hh with h | h | h
        · exact h.1 rfl
        · exact hqr h
        · exact hqr h
      · intro he
        have hh : yfzbAlive r q r := by simpa only [he] using hp
        rcases hh with h | h | h
        · exact hqr (yfzb_apart_symm h)
        · exact h.1 rfl
        · exact hqr h
    have hpair : (q = w ∧ r = flipR w i) ∨ (q = flipR w i ∧ r = w) := by
      rcases hwedge with h | h
      · exact Or.inl ⟨h.symm, hi.symm.trans (congrArg (fun x => flipR x i) h.symm)⟩
      · refine Or.inr ⟨?_, h.symm⟩
        calc
          q = flipR (flipR q i) i := (yfzb_flip_twice q i).symm
          _ = flipR r i := congrArg (fun x => flipR x i) hi
          _ = flipR w i := congrArg (fun x => flipR x i) h.symm
    have hji : j ≠ i := by
      intro h
      have hp' : p = flipR w i := hpw.trans (congrArg (flipR w) h)
      exact hpair.elim (fun h => hpedge.2 (hp'.trans h.2.symm))
        (fun h => hpedge.1 (hp'.trans h.1.symm))
    obtain ⟨π, ha, hb⟩ := yfzb_perm_two hab hji
    have hst : (q = w ∧ r = flipR w (π b)) ∨ (q = flipR w (π b) ∧ r = w) := by
      simpa only [hb] using hpair
    have hpa : p = flipR w (π a) := by simpa only [ha] using hpw
    have hmove : yfzbAfter u p q r π = flipR (flipR w (π a)) (π e) :=
      (congrArg (fun s => yfzbAfter u s q r π) hpa).trans
        (yfzb_end_move u y a b e hE w π q r hst)
    have hgood : yfzbApart w (yfzbAfter u p q r π) := by
      rw [hmove]
      exact yfzb_apart_double w (show π a ≠ π e from fun h => hea (π.injective h.symm))
    rcases hpair with h | h
    · refine ⟨π, Or.inr (Or.inl ?_)⟩
      exact Eq.mpr (congrArg (fun x => yfzbApart x (yfzbAfter u p q r π)) h.1) hgood
    · refine ⟨π, Or.inr (Or.inr ?_)⟩
      exact Eq.mpr (congrArg (fun x => yfzbApart x (yfzbAfter u p q r π)) h.2) hgood

/-- A three-word configuration `p q r` in one of three cycle shapes, relative to a centre word `c` and distinct coordinates. First, `p = flipR c i`, `q = flipR c j` and `r = c` with `i ≠ j`: two neighbours of `c` and `c` itself. Second, `p = flipR c j`, `q = c` and `r = flipR (flipR c i) l` with `i`, `j`, `l` pairwise distinct. Third, `p = c`, `q = flipR (flipR c i) l` and `r = c` with `i ≠ l`. -/
def yfzbCycle {d : ℕ} (p q r : yfzbWord d) : Prop :=
  (∃ c i j, i ≠ j ∧ p = flipR c i ∧ q = flipR c j ∧ r = c) ∨
  (∃ c i j l, i ≠ j ∧ i ≠ l ∧ j ≠ l ∧
    p = flipR c j ∧ q = c ∧ r = flipR (flipR c i) l) ∨
  (∃ c i l, i ≠ l ∧ p = c ∧ q = flipR (flipR c i) l ∧ r = c)

/-- A cycle configuration is separated: if `h : yfzbCycle p q r`, then `¬ (p = q ∧ p = r)`. In each of the three shapes of `yfzbCycle`, an equality `p = q ∧ p = r` would force a flipped word to equal an unflipped one, contradicting `yfzb_flip_ne` or `yfzb_apart_double`. -/
private theorem yfzb_cycle_separated {d : ℕ} (p q r : yfzbWord d) (h : yfzbCycle p q r) :
    ¬ (p = q ∧ p = r) := by
  intro hEq
  rcases h with ⟨c, i, j, _, hp, _, hr⟩ |
    ⟨c, i, j, l, _, _, _, hp, hq, _⟩ | ⟨c, i, l, hil, hp, hq, _⟩
  · exact yfzb_flip_ne c i (hp.symm.trans (hEq.2.trans hr))
  · exact yfzb_flip_ne c j (hp.symm.trans (hEq.1.trans hq))
  · exact (yfzb_apart_double c hil).1 (hp.symm.trans (hEq.1.trans hq))

private theorem yfzb_cycle_step {d : ℕ} (u : HRule) (y : yfzbWord d) (a b e : Fin d)
    (hab : a ≠ b) (hea : e ≠ a) (heb : e ≠ b)
    (hE : u.move d (hview .none ![flipR y a, y, flipR y b] (flipR y a) 1) = some e)
    (hZ : u.move d (hview .none ![flipR (flipR y a) e, y, flipR y b] (flipR y b) 1) = some b)
    (m : Option (Fin d))
    (hD : u.move d (hview .none ![y, flipR (flipR y a) e, y] y 1) = m)
    (hm : m = some a ∨ m = some e)
    (p q r : yfzbWord d) (hp : yfzbCycle p q r) :
    ∃ π, yfzbCycle q r (yfzbAfter u p q r π) := by
  rcases hp with ⟨c, i, j, hij, hp, hq, hr⟩ |
    ⟨c, i, j, l, hij, hil, hjl, hp, hq, hr⟩ | ⟨c, i, l, hil, hp, hq, hr⟩
  · subst p
    subst q
    subst r
    obtain ⟨π, ha, hb⟩ := yfzb_perm_two hab hij
    have hst : (flipR c j = c ∧ c = flipR c (π b)) ∨
        (flipR c j = flipR c (π b) ∧ c = c) :=
      Or.inr ⟨congrArg (flipR c) hb.symm, rfl⟩
    have hmove := yfzb_end_move u y a b e hE c π (flipR c j) c hst
    rw [ha] at hmove
    refine ⟨π, Or.inr (Or.inl ⟨c, i, j, π e, hij, ?_, ?_, rfl, rfl, hmove⟩)⟩
    · rw [← ha]
      exact fun h => hea (π.injective h.symm)
    · rw [← hb]
      exact fun h => heb (π.injective h.symm)
  · subst p
    subst q
    subst r
    obtain ⟨π, ha, hb, he⟩ := yfzb_perm_three hab hea heb hij hil hjl
    have hmove := yfzb_onto_move u y a b e hZ c π
    rw [ha, hb, he] at hmove
    exact ⟨π, Or.inr (Or.inr ⟨c, i, l, hil, rfl, rfl, hmove⟩)⟩
  · subst p
    subst q
    subst r
    obtain ⟨π, ha, he⟩ := yfzb_perm_two hea.symm hil
    have hmove := yfzb_pair_move u y a e m hD c π c (Or.inl rfl)
    rw [ha, he] at hmove
    rcases hm with h | h
    · rw [h, yfzb_dest_flip, ha] at hmove
      exact ⟨π, Or.inl ⟨flipR c i, l, i, hil.symm, rfl,
        (yfzb_flip_twice c i).symm, hmove⟩⟩
    · rw [h, yfzb_dest_flip, he] at hmove
      exact ⟨π, Or.inl ⟨flipR c l, i, l, hil, yfzb_flip_comm c i l,
        (yfzb_flip_twice c l).symm, hmove⟩⟩

def yfzbAct (k : ℕ) (hk : 1 ≤ k) (t : ℕ) : Fin k :=
  ⟨t % k, Nat.mod_lt _ hk⟩

open MobilityMatters.Schedule in
def yfzbSched (k : ℕ) (hk : 1 ≤ k) : RoundSchedule (Fin k) :=
  fun t => {yfzbAct k hk t}

open MobilityMatters.Schedule in
theorem yfzb_sched_ok (k : ℕ) (hk : 1 ≤ k) :
    Models.axes_hypercube_rr.scheduler.allows Models.axes_hypercube_rr.order (yfzbSched k hk) := by
  show IsSequential (yfzbSched k hk) ∧ RoundRobin (yfzbSched k hk)
  refine ⟨⟨fun t => ⟨yfzbAct k hk t, rfl⟩, fun a t => ?_⟩, ⟨1, fun t j hj => ?_⟩⟩
  · refine ⟨t * k + a.val, by nlinarith, ?_⟩
    show a ∈ ({yfzbAct k hk (t * k + a.val)} : Set (Fin k))
    rw [Set.mem_singleton_iff]
    ext
    simp [yfzbAct, Nat.add_comm (t * k), Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt a.isLt]
  · show ({yfzbAct k hk t} : Set (Fin k)) = {(1 : Equiv.Perm (Fin k)) j}
    congr 1
    ext
    simp [yfzbAct, hj]

def yfzbExec {d k : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k) (st : Fin k → yfzbWord d)
    (u : HRule) (pos : ℕ → Fin k → yfzbWord d) (F : ℕ → Equiv.Perm (Fin d))
    (h0 : pos 0 = st)
    (hstep : ∀ t, pos (t + 1) = Function.update (pos t) (yfzbAct k hk t)
      (hdest (pos t (yfzbAct k hk t)) (F t)
        (u.move d (hview .none (pos t) (pos t (yfzbAct k hk t)) (F t))))) :
    HExecution Models.axes_hypercube_rr ⟨d, hd, k, hk, st⟩ u where
  pos := pos
  active := yfzbSched k hk
  frame := fun t _ => F t
  start := h0
  sched := yfzb_sched_ok k hk
  step_active t j hj := by
    have hj' : j = yfzbAct k hk t := hj
    subst j
    (rw [hstep, Function.update_self]; rfl)
  step_idle t j hj := by
    have hj' : j ≠ yfzbAct k hk t := hj
    rw [hstep]
    exact Function.update_of_ne hj' _ _

def yfzbIndex (a i : Fin 3) : Fin 3 :=
  ⟨(i.val + 3 - a.val) % 3, by omega⟩

private theorem yfzb_index_zero (i : Fin 3) : yfzbIndex 0 i = i := by
  apply Fin.ext
  change (i.val + 3 - 0) % 3 = i.val
  omega

private theorem yfzb_index_self (a : Fin 3) : yfzbIndex a a = 0 := by
  fin_cases a <;> decide

private theorem yfzb_index_surj (a : Fin 3) : Function.Surjective (yfzbIndex a) := by
  intro i
  fin_cases a <;> fin_cases i <;> decide

private theorem yfzb_rotate {d : ℕ} (a : Fin 3) (p q r w : yfzbWord d) :
    (fun i => (![q, r, w] : Fin 3 → yfzbWord d) (yfzbIndex (a + 1) i)) =
      Function.update (fun i => (![p, q, r] : Fin 3 → yfzbWord d) (yfzbIndex a i)) a w := by
  funext i
  fin_cases a <;> fin_cases i <;> rfl

private theorem yfzb_run {d : ℕ} (hd : 1 ≤ d) (u : HRule)
    (P : yfzbWord d → yfzbWord d → yfzbWord d → Prop)
    (hsep : ∀ p q r, P p q r → ¬ (p = q ∧ p = r))
    (hstep : ∀ p q r, P p q r → ∃ π, P q r (yfzbAfter u p q r π))
    (p q r : yfzbWord d) (hinit : P p q r) :
    ¬ hSolves Models.axes_hypercube_rr u ⟨d, hd, 3, by decide, ![p, q, r]⟩ := by
  classical
  let T := {s : yfzbWord d × yfzbWord d × yfzbWord d // P s.1 s.2.1 s.2.2}
  let F (s : T) := Classical.choose (hstep s.val.1 s.val.2.1 s.val.2.2 s.property)
  let next (s : T) : T :=
    ⟨(s.val.2.1, s.val.2.2, yfzbAfter u s.val.1 s.val.2.1 s.val.2.2 (F s)),
      Classical.choose_spec (hstep s.val.1 s.val.2.1 s.val.2.2 s.property)⟩
  let seq : ℕ → T := Nat.rec ⟨(p, q, r), hinit⟩ (fun _ s => next s)
  let ac := yfzbAct 3 (by decide)
  let cfg (t : ℕ) : Fin 3 → yfzbWord d :=
    ![(seq t).val.1, (seq t).val.2.1, (seq t).val.2.2]
  let pos (t : ℕ) (i : Fin 3) := cfg t (yfzbIndex (ac t) i)
  have hac (t : ℕ) : ac (t + 1) = ac t + 1 := by
    apply Fin.ext
    exact (Nat.mod_add_mod t 3 1).symm
  have hp (t : ℕ) : pos t (ac t) = (seq t).val.1 := by
    change cfg t (yfzbIndex (ac t) (ac t)) = _
    (rw [yfzb_index_self]; rfl)
  have hv (t : ℕ) :
      hview .none (pos t) (seq t).val.1 (F (seq t)) =
        hview .none (cfg t) (seq t).val.1 (F (seq t)) := by
    apply yfzb_view_same
    intro z
    constructor
    · rintro ⟨i, hi⟩
      exact ⟨yfzbIndex (ac t) i, hi⟩
    · rintro ⟨i, hi⟩
      obtain ⟨j, hj⟩ := yfzb_index_surj (ac t) i
      exact ⟨j, by change cfg t (yfzbIndex (ac t) j) = _; rw [hj]; exact hi⟩
  have h0 : pos 0 = ![p, q, r] := by
    have hzero : ac 0 = 0 := by
      apply Fin.ext
      change 0 % 3 = 0
      decide
    have hcfg : cfg 0 = ![p, q, r] := rfl
    funext i
    change cfg 0 (yfzbIndex (ac 0) i) = _
    rw [hzero, yfzb_index_zero, hcfg]
  have hs (t : ℕ) : pos (t + 1) = Function.update (pos t) (ac t)
      (hdest (pos t (ac t)) (F (seq t))
        (u.move d (hview .none (pos t) (pos t (ac t)) (F (seq t))))) := by
    rw [hp t, hv t]
    change (fun i => cfg (t + 1) (yfzbIndex (ac (t + 1)) i)) =
      Function.update (fun i => cfg t (yfzbIndex (ac t) i)) (ac t)
        (yfzbAfter u (seq t).val.1 (seq t).val.2.1 (seq t).val.2.2 (F (seq t)))
    rw [hac t]
    exact yfzb_rotate (ac t) (seq t).val.1 (seq t).val.2.1 (seq t).val.2.2 _
  let ex := yfzbExec hd (by decide : 1 ≤ 3) ![p, q, r] u pos (fun t => F (seq t)) h0 hs
  intro hsolve
  refine not_gathers_of_forall (pos := pos) ?_ (hsolve.2 ex)
  intro t hg
  have heq (i : Fin 3) : (seq t).val.1 = cfg t i := by
    obtain ⟨j, hj⟩ := yfzb_index_surj (ac t) i
    have h := hg (ac t) j
    change pos t (ac t) = pos t j at h
    rw [hp t] at h
    change (seq t).val.1 = cfg t (yfzbIndex (ac t) j) at h
    rwa [hj] at h
  exact hsep _ _ _ (seq t).property ⟨heq 1, heq 2⟩

/-- After the endpoint leaves along `e`, the centre leaves along `g ∉ {a, b, e}`; in `Q1` the endpoint `flipR y b` moves along `b` onto `y`. -/
theorem path3_bad_endOut_high_cStay_yOut_zOnto (u : HRule) {d : ℕ} (hd : 1 ≤ d) (hd4 : 4 ≤ d) (y : Fin d → Bool)
    (a b e : Fin d) (hab : a ≠ b) (hea : e ≠ a) (heb : e ≠ b)
    (hA : u.move d (hview .none ![y, flipR y a] y 1) = some a)
    (hE : u.move d (hview .none ![flipR y a, y, flipR y b] (flipR y a) 1) = some e)
    (hC : u.move d (hview .none ![flipR y a, y, flipR y b] y 1) = none)
    (g : Fin d) (hga : g ≠ a) (hgb : g ≠ b) (hge : g ≠ e) (hY : u.move d (hview .none ![flipR (flipR y a) e, y, flipR y b] y 1) = some g)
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
    · exact yfzb_run hd u yfzbCycle yfzb_cycle_separated
        (yfzb_cycle_step u y a b e hab hea heb hE hZ m hD hm)
        _ _ _ (Or.inl ⟨y, a, b, hab, rfl, rfl, rfl⟩)
    · have hf (f : Fin d) (h : m = some f) : f ≠ a ∧ f ≠ e := by
        constructor
        · intro he
          exact hm (Or.inl (by simpa only [he] using h))
        · intro he
          exact hm (Or.inr (by simpa only [he] using h))
      exact yfzb_run hd u yfzbAlive yfzb_alive_separated
        (yfzb_alive_step u y a b e hab hea heb hE m hD hf)
        _ _ _ (Or.inl (yfzb_apart_flips y hab))


end MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeUPath3EndOutHighCStayYFZB

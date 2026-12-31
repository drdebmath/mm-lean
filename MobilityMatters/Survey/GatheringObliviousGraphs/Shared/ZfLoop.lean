module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.HypercubeRr
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Helpers06
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.ZfInvariant

@[expose] public section

/-!
# Shared periodic run for the three-node path on hypercubes (`zf_loop`)

Source: [Cicerone2025Gathering] Theorem 3 p.7, Corollary 1 p.8, §5.2 p.9.  Factored out of the five
siblings `HypercubeUPath3EndOutHighCOutTFQStayROutZ{Far,Side}` and
`HypercubeUPath3EndOutHighCOutTFQStayROutZOutW{In,Out,Stay}` (task #4924), which carried identical
private copies.  Three robots at `flipR y a`, `flipR y b`, `y` (round-robin order, frames chosen each
round) follow an explicit periodic run when the pair view `D` moves towards `a` or `e` and the view
`U` moves along `b`; the run never gathers.

| Source | Lean name | Status |
| --- | --- | --- |
| Corollary 1 p.8, the dangerous combination of the views `D` and `U` | `Shared.ZfLoop.loop` | PROVED |
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.Shared.ZfLoop

open MobilityMatters.Formalization
open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs
open MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Helpers06
open MobilityMatters.Survey.GatheringObliviousGraphs.Shared.ZfInvariant (Word Conf dest next)

/-- Flipping the coordinate `i` of `p` changes the value at `i`, so `flipR p i` is never `p` itself. -/
private theorem zl_flip_ne {d : ℕ} (p : Word d) (i : Fin d) : flipR p i ≠ p := by
  intro h
  exact bool_not_ne (p i) ((flipR_self p i).symm.trans (congrFun h i))

/-- Flipping the coordinates `i` and `j` of `p` is order-independent: flipping `i` first and then `j` gives the same word as flipping `j` first and then `i`. -/
private theorem zl_flip_comm {d : ℕ} (p : Word d) (i j : Fin d) :
    flipR (flipR p i) j = flipR (flipR p j) i := by
  funext k
  unfold flipR
  cases p k <;> cases decide (k = i) <;> cases decide (k = j) <;> rfl

/-- `zlTwo p q` says `q` is obtained from `p` by flipping two distinct coordinates: there are `i ≠ j` with `q = flipR (flipR p i) j`. -/
def zlTwo {d : ℕ} (p q : Word d) : Prop :=
  ∃ i j, i ≠ j ∧ q = flipR (flipR p i) j

/-- If `h : zlTwo p q`, then `q` differs from `p` at the first flipped coordinate `i` (the second flip, at `j ≠ i`, leaves that coordinate alone), so `q ≠ p`. -/
private theorem zl_two_ne {d : ℕ} {p q : Word d} (h : zlTwo p q) : q ≠ p := by
  obtain ⟨i, j, hn, rfl⟩ := h
  intro he
  have hh := congrFun he i
  rw [flipR_of_ne _ hn, flipR_self] at hh
  exact bool_not_ne (p i) hh

/-- In frame `π`, the move answer `some i` from `p` flips the coordinate `π i` of `p`: `hdest p π (some i) = flipR p (π i)`. No hypothesis on `p`, `π` or `i` is needed. -/
private theorem zl_some {d : ℕ} (p : Word d) (π : Equiv.Perm (Fin d)) (i : Fin d) :
    hdest p π (some i) = flipR p (π i) := by
  funext j
  have he : (π.symm j = i) ↔ j = π i := by
    constructor
    · intro h
      simpa only [Equiv.apply_symm_apply] using congrArg π h
    · rintro rfl
      exact π.symm_apply_apply i
  simp only [hdest, hframe, unitW, flipR, he]

/-- Special case of `zl_some` at the identity frame: the answer `some i` from `p` moves to `flipR p i`. -/
private theorem zl_one {d : ℕ} (p : Word d) (i : Fin d) :
    hdest p 1 (some i) = flipR p i :=
  zl_some p 1 i

/-- The map `zlMap q y π` sends a word `p` to the word whose `i`-th coordinate is `q i` xored with `y (π.symm i)` and `p (π.symm i)`: it sends the base word `y` to `q` (see `zl_map_base`) and relabels coordinates by `π.symm`. -/
def zlMap {d : ℕ} (q y : Word d) (π : Equiv.Perm (Fin d)) (p : Word d) :
    Word d :=
  fun i => xor (q i) (xor (y (π.symm i)) (p (π.symm i)))

/-- The base word `y` is mapped to `q` by `zlMap q y π`, since the two occurrences of `y (π.symm i)` cancel coordinatewise. -/
private theorem zl_map_base {d : ℕ} (q y : Word d) (π : Equiv.Perm (Fin d)) :
    zlMap q y π y = q := by
  funext i
  unfold zlMap
  cases q i <;> cases y (π.symm i) <;> rfl

/-- `zlMap y y 1` is the identity on words: with the same base and target `y` and the identity frame, the two occurrences of `y i` cancel, leaving `p` unchanged. -/
private theorem zl_map_id {d : ℕ} (y p : Word d) : zlMap y y 1 p = p := by
  funext i
  change xor (y i) (xor (y i) (p i)) = p i
  cases y i <;> cases p i <;> rfl

/-- `zlMap q y π` is injective: the fixed xoring by `q` and `y ∘ π.symm` and the relabelling by `π.symm` can be undone coordinatewise, so equal images imply equal preimages. -/
private theorem zl_map_inj {d : ℕ} (q y : Word d) (π : Equiv.Perm (Fin d)) :
    Function.Injective (zlMap q y π) := by
  intro p p' h
  funext i
  have hi := congrFun h (π i)
  simp only [zlMap, Equiv.symm_apply_apply] at hi
  cases q (π i) <;> cases y i <;> simpa using hi

/-- `zlMap q y π` commutes with frames: reading `z` in the identity frame from `p` and then mapping gives the same word as mapping `p` first and then reading `z` in frame `π`. -/
private theorem zl_map_frame {d : ℕ} (q y p z : Word d) (π : Equiv.Perm (Fin d)) :
    zlMap q y π (hframe p 1 z) = hframe (zlMap q y π p) π z := by
  funext i
  change xor (q i) (xor (y (π.symm i)) (xor (p (π.symm i)) (z (π.symm i)))) =
    xor (xor (q i) (xor (y (π.symm i)) (p (π.symm i)))) (z (π.symm i))
  cases q i <;> cases y (π.symm i) <;> cases p (π.symm i) <;> cases z (π.symm i) <;> rfl

/-- `zlMap q y π` commutes with moves: the destination of `m` from `p` in the identity frame, mapped, equals the destination of `zlMap q y π p` in frame `π`. For `m = none` both sides stay put; for `m = some i` this is `zl_map_frame` at the unit word. -/
private theorem zl_map_dest {d : ℕ} (q y p : Word d) (π : Equiv.Perm (Fin d))
    (m : Option (Fin d)) :
    zlMap q y π (hdest p 1 m) = hdest (zlMap q y π p) π m := by
  cases m with
  | none => rfl
  | some i => exact zl_map_frame q y p (unitW i) π

private theorem zl_map_flip {d : ℕ} (q y p : Word d) (π : Equiv.Perm (Fin d))
    (i : Fin d) : zlMap q y π (flipR p i) = flipR (zlMap q y π p) (π i) := by
  rw [← zl_one, ← zl_some]
  exact zl_map_dest q y p π (some i)

private theorem zl_map_comp {d : ℕ} (q p y z : Word d) (π σ : Equiv.Perm (Fin d)) :
    zlMap q y π (zlMap p y σ z) = zlMap (zlMap q y π p) y (σ.trans π) z := by
  funext i
  change
    xor (q i) (xor (y (π.symm i))
      (xor (p (π.symm i)) (xor (y (σ.symm (π.symm i))) (z (σ.symm (π.symm i)))))) =
    xor (xor (q i) (xor (y (π.symm i)) (p (π.symm i))))
      (xor (y (σ.symm (π.symm i))) (z (σ.symm (π.symm i))))
  cases q i <;> cases y (π.symm i) <;> cases p (π.symm i) <;>
    cases y (σ.symm (π.symm i)) <;> cases z (σ.symm (π.symm i)) <;> rfl

private theorem zl_dest_map {d k : ℕ} (u : HRule) (s : Conf d) (c : Fin k → Word d)
    (q y p : Word d) (π : Equiv.Perm (Fin d)) (m : Option (Fin d))
    (hp : s 0 = zlMap q y π p)
    (ho : ∀ x, (∃ i, s i = x) ↔ ∃ i, zlMap q y π (c i) = x)
    (hm : u.move d (hview .none c p 1) = m) :
    dest u s π = zlMap q y π (hdest p 1 m) := by
  have hv : hview .none s (s 0) π = hview .none c p 1 := by
    funext z
    rw [hp, ZfInvariant.view_none, ZfInvariant.view_none, ← zl_map_frame]
    refine if_congr ((ho _).trans ?_) rfl rfl
    have he : (∃ i, zlMap q y π (c i) = zlMap q y π (hframe p 1 z)) ↔
        ∃ i, c i = hframe p 1 z :=
      ⟨fun ⟨i, hi⟩ => ⟨i, zl_map_inj q y π hi⟩,
       fun ⟨i, hi⟩ => ⟨i, congrArg (zlMap q y π) hi⟩⟩
    exact he
  rw [ZfInvariant.dest, hv, hm, hp, zl_map_dest]

private theorem zl_next_map {d : ℕ} (u : HRule) (c : Conf d) (q y : Word d)
    (π : Equiv.Perm (Fin d)) :
    next u (fun i => zlMap q y π (c i)) π = fun i => zlMap q y π (next u c 1 i) := by
  have hh := zl_dest_map u (fun i => zlMap q y π (c i)) c q y (c 0) π
    (u.move d (hview .none c (c 0) 1)) rfl (fun _ => Iff.rfl) rfl
  funext i
  fin_cases i
  · rfl
  · rfl
  · exact hh

/-- The periodic run `A → B → C → A'` of the three robots at `flipR y a`, `flipR y b`, `y` never
gathers when the pair view `D` moves along `a` or `e` and the view `U` moves along `b`. -/
theorem loop {d : ℕ} (hd : 1 ≤ d) (u : HRule) (y : Word d) {a b e : Fin d}
    (hab : a ≠ b) (hea : e ≠ a)
    (hE : u.move d (hview .none ![flipR y a, y, flipR y b] (flipR y a) 1) = some e)
    (D : Option (Fin d))
    (hD : u.move d (hview .none ![y, flipR (flipR y a) e] y 1) = D)
    (hU : u.move d (hview .none ![flipR y b, y, flipR (flipR y a) e] (flipR y b) 1) = some b)
    (hT : D = some a ∨ D = some e) :
    ¬ hSolves Models.axes_hypercube_rr u ⟨d, hd, 3, by decide, ![flipR y a, flipR y b, y]⟩ := by
  let P := flipR (flipR y a) e
  let A : Conf d := ![flipR y a, flipR y b, y]
  let B : Conf d := ![flipR y b, y, P]
  let C : Conf d := ![y, P, y]
  let m := hdest y 1 D
  have hAB : next u A 1 = B := by
    have ho (x : Word d) :
        (∃ r, A r = x) ↔ ∃ r, (![flipR y a, y, flipR y b] : Conf d) r = x := by
      rw [exists_fin3_eq_iff, exists_fin3_eq_iff]
      change (flipR y a = x ∨ flipR y b = x ∨ y = x) ↔
        (flipR y a = x ∨ y = x ∨ flipR y b = x)
      tauto
    have he := ZfInvariant.view_occ A ![flipR y a, y, flipR y b] (flipR y a) 1 ho
    have hm : dest u A 1 = P := by
      change hdest (flipR y a) 1 (u.move d (hview .none A (flipR y a) 1)) = P
      rw [he, hE, zl_one]
    change (![flipR y b, y, dest u A 1] : Conf d) = B
    rw [hm]
  have hBC : next u B 1 = C := by
    have hm : dest u B 1 = y := by
      change hdest (flipR y b) 1 (u.move d (hview .none B (flipR y b) 1)) = y
      rw [show u.move d (hview .none B (flipR y b) 1) = some b from hU,
        zl_one, flipR_flipR]
    change (![y, P, dest u B 1] : Conf d) = C
    rw [hm]
  have hCA : ∃ σ : Equiv.Perm (Fin d), next u C 1 = fun r => zlMap m y σ (A r) := by
    have ho (x : Word d) :
        (∃ r, C r = x) ↔ ∃ r, (![y, P] : Fin 2 → Word d) r = x := by
      rw [exists_fin3_eq_iff, exists_fin2_eq_iff]
      change (y = x ∨ P = x ∨ y = x) ↔ (y = x ∨ P = x)
      tauto
    have he := ZfInvariant.view_occ C ![y, P] y 1 ho
    have hm : dest u C 1 = m := by
      change hdest y 1 (u.move d (hview .none C y 1)) = hdest y 1 D
      rw [he, hD]
    have hmid : ∃ i j, i ≠ j ∧ flipR m i = P ∧ flipR m j = y := by
      rcases hT with h | h
      · have hh : m = flipR y a := by dsimp only [m]; rw [h, zl_one]
        exact ⟨e, a, hea, by rw [hh], by rw [hh, flipR_flipR]⟩
      · have hh : m = flipR y e := by dsimp only [m]; rw [h, zl_one]
        exact ⟨a, e, hea.symm, by rw [hh, zl_flip_comm], by rw [hh, flipR_flipR]⟩
    obtain ⟨i, j, hij, hi, hj⟩ := hmid
    obtain ⟨σ, hσa, hσb⟩ := exists_perm_two hab hij
    refine ⟨σ, ?_⟩
    change (![P, y, dest u C 1] : Conf d) = _
    rw [hm]
    funext r
    fin_cases r
    · change P = zlMap m y σ (flipR y a)
      rw [zl_map_flip, zl_map_base, hσa, hi]
    · change y = zlMap m y σ (flipR y b)
      rw [zl_map_flip, zl_map_base, hσb, hj]
    · exact (zl_map_base m y σ).symm
  let good (c : Conf d) := ∃ q : Word d, ∃ π : Equiv.Perm (Fin d),
    c = (fun r => zlMap q y π (A r)) ∨
    c = (fun r => zlMap q y π (B r)) ∨
    c = (fun r => zlMap q y π (C r))
  have hgood : good A := ⟨y, 1, Or.inl (funext fun r => (zl_map_id y (A r)).symm)⟩
  refine ZfInvariant.invariant hd u A good hgood ?_ ?_
  · intro c hc
    obtain ⟨q, π, (rfl | rfl | rfl)⟩ := hc
    · exact ⟨π, q, π, Or.inr (Or.inl (by rw [zl_next_map, hAB]))⟩
    · exact ⟨π, q, π, Or.inr (Or.inr (by rw [zl_next_map, hBC]))⟩
    · obtain ⟨σ, hσ⟩ := hCA
      refine ⟨π, zlMap q y π m, σ.trans π, Or.inl ?_⟩
      rw [zl_next_map, hσ]
      exact funext (fun r => zl_map_comp q m y (A r) π σ)
  · intro c hc
    obtain ⟨q, π, (rfl | rfl | rfl)⟩ := hc
    · exact ⟨0, 2, fun h => zl_flip_ne y a (zl_map_inj q y π h)⟩
    · exact ⟨0, 1, fun h => zl_flip_ne y b (zl_map_inj q y π h)⟩
    · exact ⟨1, 0, fun h =>
        zl_two_ne (⟨a, e, hea.symm, rfl⟩ : zlTwo y P) (zl_map_inj q y π h)⟩

end MobilityMatters.Survey.GatheringObliviousGraphs.Shared.ZfLoop

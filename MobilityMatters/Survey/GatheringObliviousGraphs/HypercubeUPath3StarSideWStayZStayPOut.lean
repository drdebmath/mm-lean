module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.HypercubeRr
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Helpers06
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.QfFlipComm

@[expose] public section

/-!
# Hypercubes, round robin: a P3, star leaf beside a leaf, `w` stays in `Q1`; the robot at `z` stays and the robot at `p` moves along `l ∉ {{a, b, e}}` (`d ≥ 4`)

Source: [Cicerone2025Gathering] Theorem 3 p.7, Corollary 1 p.8, §5.2 p.9, §3 p.4.
Subtask of #1518 (`path3_bad_starSideWStay`, `HypercubeUPath3StarSideWStay.lean`).  Path
`x = flipR y a`, `y`, `z = flipR y b`; the endpoint stays (`hE`), the centre moves along
`e ∉ {a, b}` (`hC`), a leaf of the nice star `x, z, w = flipR y e` moves along `b` or `e` (`hL`),
which gives `Q1 = {p = flipR (flipR y a) b, z, w}` (`p, z` adjacent, `z, w` at distance 2, `p, w` at
distance 3); the robot at `w` in `Q1` stays (`hW`).  `hZ` (`hP`) is the rule's answer for the robot at
`z` (at `p`) in `Q1`, frame `1`: the robot at `z` stays and the robot at `p` moves along `l ∉ {{a, b, e}}` (`d ≥ 4`).

| Source | Lean name | Status |
| --- | --- | --- |
| Corollary 1 p.8, one case of the rule | `path3_bad_starSideWStayZStayPOut` | PROVED (conditional rule case) |
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeUPath3StarSideWStayZStayPOut

open MobilityMatters.Formalization
open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs
open MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Helpers06

/-- Flipping coordinate `i` and then `j` of `p` gives the same node as flipping `j` and then `i`: `flipR (flipR p i) j = flipR (flipR p j) i`. This is `QfFlipComm.flip_comm`. -/
private theorem out_flip_comm {d : ℕ} (p : Fin d → Bool) (i j : Fin d) :
    flipR (flipR p i) j = flipR (flipR p j) i :=
  MobilityMatters.Survey.GatheringObliviousGraphs.Shared.QfFlipComm.flip_comm p i j

/-- If `p` and `q` agree at coordinate `i` (`h : p i = q i`), then `flipR p i ≠ q`, since the flip changes that coordinate. -/
private theorem out_changed {d : ℕ} {p q : Fin d → Bool} {i : Fin d}
    (h : p i = q i) : flipR p i ≠ q := by
  intro he
  have hh := congrFun he i
  rw [← h] at hh
  cases hp : p i <;> simp [flipR, hp] at hh

/-- Flipping any coordinate `i` moves `p` to a different node: `flipR p i ≠ p`. -/
private theorem out_flip_ne {d : ℕ} (p : Fin d → Bool) (i : Fin d) :
    flipR p i ≠ p :=
  out_changed rfl

/-- Flipping two different coordinates `i ≠ j` (`h`) of `p` gives two different nodes: `flipR p i ≠ flipR p j`. -/
private theorem out_flip_diff {d : ℕ} (p : Fin d → Bool) {i j : Fin d}
    (h : i ≠ j) : flipR p i ≠ flipR p j :=
  out_changed (by cases hp : p i <;> simp [flipR, h, hp])

/-- For a permutation `π` of the coordinates, `π.symm t = i` holds exactly when `t = π i`. -/
private theorem out_coord_iff {d : ℕ} (π : Equiv.Perm (Fin d)) (t i : Fin d) :
    π.symm t = i ↔ t = π i := by
  constructor
  · intro h
    simpa using congrArg π h
  · rintro rfl
    simp

/-- With frame `π`, a move `some i` of a robot at `p` leads to the node `flipR p (π i)`: `hdest p π (some i) = flipR p (π i)`. -/
private theorem out_dest {d : ℕ} (p : Fin d → Bool) (π : Equiv.Perm (Fin d)) (i : Fin d) :
    hdest p π (some i) = flipR p (π i) := by
  funext t
  simp [hdest, hframe, unitW, flipR, out_coord_iff]

/-- The node map `out_map y x π` of `Fin d → Bool`: it sends `w` to the node whose coordinate `t` is `x t` xor-ed with the difference `y (π.symm t)` xor `w (π.symm t)`. It carries `y` to `x` (see `out_map_base`) and renames the coordinates by `π`. -/
def out_map {d : ℕ} (y x : Fin d → Bool) (π : Equiv.Perm (Fin d))
    (w : Fin d → Bool) : Fin d → Bool :=
  fun t => xor (x t) (xor (y (π.symm t)) (w (π.symm t)))

/-- The map `out_map y x π` sends the base node `y` to `x`. -/
private theorem out_map_base {d : ℕ} (y x : Fin d → Bool) (π : Equiv.Perm (Fin d)) :
    out_map y x π y = x := by
  funext t
  cases hy : y (π.symm t) <;> cases hx : x t <;> simp [out_map, hy, hx]

/-- The map `out_map y x π` is injective, for every `y`, `x` and `π`. -/
private theorem out_map_injective {d : ℕ} (y x : Fin d → Bool) (π : Equiv.Perm (Fin d)) :
    Function.Injective (out_map y x π) := by
  intro v w h
  funext i
  have hi := congrFun h (π i)
  simp only [out_map, Equiv.symm_apply_apply] at hi
  cases hx : x (π i) <;> cases hy : y i <;> cases hv : v i <;> cases hw : w i <;>
    simp_all

/-- The map `out_map y x π` turns a flip of coordinate `i` of `w` into a flip of coordinate `π i` of the image: `out_map y x π (flipR w i) = flipR (out_map y x π w) (π i)`. -/
private theorem out_map_flip {d : ℕ} (y x : Fin d → Bool) (π : Equiv.Perm (Fin d))
    (w : Fin d → Bool) (i : Fin d) :
    out_map y x π (flipR w i) = flipR (out_map y x π w) (π i) := by
  funext t
  by_cases ht : t = π i <;> cases hx : x t <;> cases hy : y (π.symm t) <;>
    cases hw : w (π.symm t) <;> simp [out_map, flipR, out_coord_iff, ht, hx, hy, hw]

/-- The map `out_map y x π` carries the frame `hframe o 1 v` (identity frame, origin `o`) to the frame `hframe (out_map y x π o) π v` (frame `π`, origin `out_map y x π o`), for the same `v`. -/
private theorem out_map_frame {d : ℕ} (y x o v : Fin d → Bool)
    (π : Equiv.Perm (Fin d)) :
    out_map y x π (hframe o 1 v) = hframe (out_map y x π o) π v := by
  funext t
  change xor (x t) (xor (y (π.symm t)) (xor (o (π.symm t)) (v (π.symm t)))) =
    xor (xor (x t) (xor (y (π.symm t)) (o (π.symm t)))) (v (π.symm t))
  cases x t <;> cases y (π.symm t) <;> cases o (π.symm t) <;> cases v (π.symm t) <;> rfl

/-- The view `hview .none s o π v` of robots at positions `s` (no multiplicity detection, origin `o`, frame `π`) is `1` at `v` if some robot `s j` sits at `hframe o π v`, and `0` otherwise. -/
private theorem out_view_occ {d k : ℕ} (s : Fin k → (Fin d → Bool))
    (o v : Fin d → Bool) (π : Equiv.Perm (Fin d)) :
    hview .none s o π v = if ∃ j, s j = hframe o π v then 1 else 0 := by
  classical
  have hpos : 0 < hcount s (hframe o π v) ↔ ∃ j, s j = hframe o π v := by
    unfold hcount
    rw [Finset.card_pos]
    constructor
    · rintro ⟨j, hj⟩
      exact ⟨j, (Finset.mem_filter.mp hj).2⟩
    · rintro ⟨j, hj⟩
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
  change min (hcount s (hframe o π v)) 1 = _
  split
  · rename_i h
    have hh := hpos.mpr h
    omega
  · rename_i h
    have hh : ¬ 0 < hcount s (hframe o π v) := fun h' => h (hpos.mp h')
    omega

/-- The three-entry array `![p, q, r]` contains `v` at some index `j : Fin 3` exactly when `v` is one of `p`, `q` or `r`. -/
private theorem out_array_occ {α : Type*} (p q r v : α) :
    (∃ j : Fin 3, ![p, q, r] j = v) ↔ v = p ∨ v = q ∨ v = r := by
  constructor
  · rintro ⟨j, hj⟩
    fin_cases j
    · exact Or.inl hj.symm
    · exact Or.inr (Or.inl hj.symm)
    · exact Or.inr (Or.inr hj.symm)
  · rintro (h | h | h)
    · exact ⟨0, h.symm⟩
    · exact ⟨1, h.symm⟩
    · exact ⟨2, h.symm⟩

/-- If the decidable propositions `P` and `Q` are equivalent (`h : P ↔ Q`), then the `1`-or-`0` indicators `if P then 1 else 0` and `if Q then 1 else 0` are equal. -/
private theorem out_if_occ {P Q : Prop} [Decidable P] [Decidable Q] (h : P ↔ Q) :
    (if P then (1 : ℕ) else 0) = (if Q then 1 else 0) := by
  by_cases hp : P
  · rw [ite_eq_left hp, ite_eq_left (h.mp hp)]
  · rw [ite_eq_right hp, ite_eq_right (fun hq => hp (h.mpr hq))]

/-- For three robots at `p`, `q` and `r`, the no-multiplicity-detection view `hview .none ![p, q, r] o π v` is `1` when the framed node `hframe o π v` is one of `p`, `q` or `r`, and `0` otherwise. -/
private theorem out_view_three {d : ℕ} (p q r o v : Fin d → Bool)
    (π : Equiv.Perm (Fin d)) :
    hview .none ![p, q, r] o π v =
      if hframe o π v = p ∨ hframe o π v = q ∨ hframe o π v = r then 1 else 0 := by
  classical
  rw [out_view_occ]
  exact out_if_occ (out_array_occ p q r (hframe o π v))

/-- Swapping the first two entries of the three-robot configuration does not change the view: `hview .none ![p, q, r] o π = hview .none ![q, p, r] o π` for every origin `o` and frame `π`. -/
private theorem out_view_swap_first {d : ℕ} (p q r o : Fin d → Bool)
    (π : Equiv.Perm (Fin d)) :
    hview .none ![p, q, r] o π = hview .none ![q, p, r] o π := by
  classical
  funext v
  simp only [out_view_three, or_left_comm]

/-- Swapping the last two entries of the three-robot configuration does not change the view: `hview .none ![p, q, r] o π = hview .none ![p, r, q] o π` for every origin `o` and frame `π`. -/
private theorem out_view_swap_last {d : ℕ} (p q r o : Fin d → Bool)
    (π : Equiv.Perm (Fin d)) :
    hview .none ![p, q, r] o π = hview .none ![p, r, q] o π := by
  classical
  funext v
  simp only [out_view_three, or_comm]

/-- Applying the coordinate-renaming map `out_map y x π` to all three robot positions and to the origin `o` turns the view in frame `π` into the view of the original configuration in the identity frame `1`. -/
private theorem out_view_map {d : ℕ} (y x p q r o : Fin d → Bool)
    (π : Equiv.Perm (Fin d)) :
    hview .none ![out_map y x π p, out_map y x π q, out_map y x π r] (out_map y x π o) π =
      hview .none ![p, q, r] o 1 := by
  classical
  funext v
  simp only [out_view_three]
  apply out_if_occ
  rw [← out_map_frame y x o v π]
  have hm (w : Fin d → Bool) :
      out_map y x π (hframe o 1 v) = out_map y x π w ↔ hframe o 1 v = w :=
    ⟨fun h => out_map_injective y x π h, congrArg (out_map y x π)⟩
  simp only [hm]

/-- The view from `q` of the configuration `![q, p, p]` in the identity frame equals the view from `p` of the configuration `![p, q, p]`: `hview .none ![q, p, p] q 1 = hview .none ![p, q, p] p 1`. -/
private theorem out_view_pair {d : ℕ} (p q : Fin d → Bool) :
    hview .none ![q, p, p] q 1 = hview .none ![p, q, p] p 1 := by
  classical
  have hs (x y v : Bool) : (xor x v = x) ↔ (xor y v = y) := by
    cases x <;> cases y <;> cases v <;> decide
  have hc (x y v : Bool) : (xor x v = y) ↔ (xor y v = x) := by
    cases x <;> cases y <;> cases v <;> decide
  funext v
  have hsame : hframe q 1 v = q ↔ hframe p 1 v = p := by
    constructor <;> intro h <;> funext t
    · exact (hs (q t) (p t) (v t)).mp (congrFun h t)
    · exact (hs (q t) (p t) (v t)).mpr (congrFun h t)
  have hcross : hframe q 1 v = p ↔ hframe p 1 v = q := by
    constructor <;> intro h <;> funext t
    · exact (hc (q t) (p t) (v t)).mp (congrFun h t)
    · exact (hc (q t) (p t) (v t)).mpr (congrFun h t)
  simp only [out_view_three]
  apply out_if_occ
  simp only [hsame, hcross]
  tauto

/-- `out_far p q` says that `q` is far from `p`: `q ≠ p` and `q` is not a one-coordinate flip `flipR p i` of `p` for any coordinate `i`. -/
def out_far {d : ℕ} (p q : Fin d → Bool) : Prop :=
  p ≠ q ∧ ∀ i, q ≠ flipR p i

/-- `out_near p q` says that `q` is within distance two of `p`: `q = p`, or `q` is a one-coordinate flip of `p`, or `q` is a two-coordinate flip `flipR (flipR p i) j` of `p`. -/
def out_near {d : ℕ} (p q : Fin d → Bool) : Prop :=
  p = q ∨ (∃ i, q = flipR p i) ∨ (∃ i j, q = flipR (flipR p i) j)

/-- Far is symmetric: if `out_far p q` holds, then `out_far q p` holds. -/
private theorem out_far_symm {d : ℕ} {p q : Fin d → Bool} (h : out_far p q) :
    out_far q p := by
  refine ⟨h.1.symm, ?_⟩
  intro i hi
  apply h.2 i
  calc
    q = flipR (flipR q i) i := (flipR_flipR q i).symm
    _ = flipR p i := congrArg (fun w => flipR w i) hi.symm

/-- Near is symmetric: if `out_near p q` holds, then `out_near q p` holds. -/
private theorem out_near_symm {d : ℕ} {p q : Fin d → Bool} (h : out_near p q) :
    out_near q p := by
  rcases h with h | ⟨i, h⟩ | ⟨i, j, h⟩
  · exact Or.inl h.symm
  · subst q
    exact Or.inr (Or.inl ⟨i, (flipR_flipR p i).symm⟩)
  · subst q
    exact Or.inr (Or.inr ⟨j, i, by simp only [flipR_flipR]⟩)

/-- If `q` is not near `p` (¬ `out_near p q`), then `q` is far from `p`: `out_far p q`. -/
private theorem out_far_of_not_near {d : ℕ} {p q : Fin d → Bool}
    (h : ¬ out_near p q) : out_far p q :=
  ⟨fun he => h (Or.inl he), fun i hi => h (Or.inr (Or.inl ⟨i, hi⟩))⟩

private theorem out_far_after_flip {d : ℕ} {p q : Fin d → Bool}
    (h : ¬ out_near p q) (i : Fin d) : out_far (flipR p i) q :=
  ⟨fun he => h (Or.inr (Or.inl ⟨i, he.symm⟩)), fun j hj => h (Or.inr (Or.inr ⟨i, j, hj⟩))⟩

def out_target (u : HRule) {d : ℕ} (p q r : Fin d → Bool)
    (π : Equiv.Perm (Fin d)) : Fin d → Bool :=
  hdest p π (u.move d (hview .none ![p, q, r] p π))

def out_escape (u : HRule) {d : ℕ} (p q r : Fin d → Bool) : Prop :=
  ∃ π, out_target u p q r π ≠ q ∧ out_target u p q r π ≠ r

private theorem out_escape_swap {u : HRule} {d : ℕ} {p q r : Fin d → Bool}
    (h : out_escape u p q r) : out_escape u p r q := by
  obtain ⟨π, hq, hr⟩ := h
  refine ⟨π, ?_⟩
  unfold out_target at hq hr ⊢
  rw [out_view_swap_last p r q p π]
  exact ⟨hr, hq⟩

private theorem out_avoid_collision (u : HRule) {d : ℕ} (y : Fin d → Bool)
    {a b e l : Fin d} (hab : a ≠ b) (hea : e ≠ a) (heb : e ≠ b)
    (hla : l ≠ a) (hlb : l ≠ b) (hle : l ≠ e)
    (hE : u.move d (hview .none ![flipR y a, y, flipR y b] (flipR y a) 1) = none)
    (hC : u.move d (hview .none ![flipR y a, y, flipR y b] y 1) = some e)
    (hP : u.move d
      (hview .none ![flipR (flipR y a) b, flipR y b, flipR y e] (flipR (flipR y a) b) 1) =
      some l)
    {p q r : Fin d → Bool} (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hn : out_near q r) (i : Fin d) (hq : q = flipR p i) :
    out_escape u p q r := by
  have hp : p = flipR q i := by rw [hq, flipR_flipR]
  have center (j : Fin d) (hij : i ≠ j) (hr : r = flipR p j) : out_escape u p q r := by
    obtain ⟨π, ha, hb⟩ := exists_perm_two hab hij
    have hv : hview .none ![p, q, r] p π = hview .none ![flipR y a, y, flipR y b] y 1 := by
      rw [out_view_swap_first p q r p π]
      simpa only [out_map_flip, out_map_base, ha, hb, ← hq, ← hr] using
        out_view_map y p (flipR y a) y (flipR y b) y π
    refine ⟨π, ?_⟩
    unfold out_target
    rw [hv, hC, out_dest, hq, hr]
    exact ⟨out_flip_diff p (fun h => hea (π.injective (h.trans ha.symm))),
      out_flip_diff p (fun h => heb (π.injective (h.trans hb.symm)))⟩
  rcases hn with h | ⟨j, hr⟩ | ⟨j, k, hr⟩
  · exact (hqr h).elim
  · have hij : i ≠ j := fun h => hpr (hp.trans (h ▸ hr.symm))
    obtain ⟨π, ha, hb⟩ := exists_perm_two hab hij
    have hv : hview .none ![p, q, r] p π =
        hview .none ![flipR y a, y, flipR y b] (flipR y a) 1 := by
      simpa only [out_map_flip, out_map_base, ha, hb, ← hp, ← hr] using
        out_view_map y q (flipR y a) y (flipR y b) (flipR y a) π
    refine ⟨π, ?_⟩
    unfold out_target
    rw [hv, hE]
    exact ⟨hpq, hpr⟩
  · have hjk : j ≠ k := by
      intro h
      subst k
      exact hqr (hr.trans (flipR_flipR q j)).symm
    by_cases hij : i = j
    · subst j
      exact center k hjk (hr.trans (congrArg (fun w => flipR w k) hp.symm))
    by_cases hik : i = k
    · subst k
      exact center j hij
        (hr.trans ((out_flip_comm q j i).trans (congrArg (fun w => flipR w j) hp.symm)))
    obtain ⟨π, ha, hb, he⟩ := exists_perm_three hab hea.symm heb.symm hij hik hjk
    have hp₀ : flipR (flipR y a) b = flipR (flipR y b) a := out_flip_comm y a b
    have hw₀ : flipR y e = flipR (flipR (flipR y b) b) e := by rw [flipR_flipR]
    have hv : hview .none ![p, q, r] p π =
        hview .none ![flipR (flipR y a) b, flipR y b, flipR y e] (flipR (flipR y a) b) 1 := by
      rw [hp₀, hw₀]
      simpa only [out_map_flip, out_map_base, ha, hb, he, ← hp, ← hr] using
        out_view_map (flipR y b) q (flipR (flipR y b) a) (flipR y b)
          (flipR (flipR (flipR y b) b) e) (flipR (flipR y b) a) π
    have hli : π l ≠ i := fun h => hla (π.injective (h.trans ha.symm))
    have hlj : π l ≠ j := fun h => hlb (π.injective (h.trans hb.symm))
    have hlk : π l ≠ k := fun h => hle (π.injective (h.trans he.symm))
    have hpv : p (π l) = q (π l) := by
      rw [hp]
      cases h : q (π l) <;> simp [flipR, hli, h]
    have hrv : r (π l) = q (π l) := by
      rw [hr]
      cases h : q (π l) <;> simp [flipR, hlj, hlk, h]
    refine ⟨π, ?_⟩
    unfold out_target
    rw [hv, hP, out_dest]
    exact ⟨out_changed hpv, out_changed (hpv.trans hrv.symm)⟩

/-- The arguments are the robots' positions in order of their next activation.
A two-node configuration has nonadjacent occupied nodes. If the next robot is alone
and can reach the other node in two moves, its rule must prescribe staying. -/
def out_good (u : HRule) {d : ℕ} (p q r : Fin d → Bool) : Prop :=
  (p ≠ q ∧ p ≠ r ∧ q ≠ r) ∨
  (p = q ∧ out_far p r) ∨
  (p = r ∧ out_far p q) ∨
  (q = r ∧ out_far p q ∧
    (¬ out_near p q ∨ u.move d (hview .none ![p, q, r] p 1) = none))

private theorem out_step (u : HRule) {d : ℕ}
    (avoid : ∀ p q r : Fin d → Bool, p ≠ q → p ≠ r → q ≠ r →
      out_near q r → ∀ i, q = flipR p i → out_escape u p q r)
    (p q r : Fin d → Bool) (h : out_good u p q r) :
    ∃ π, out_good u q r (out_target u p q r π) := by
  rcases h with ⟨hpq, hpr, hqr⟩ | ⟨he, hf⟩ | ⟨he, hf⟩ | ⟨he, hf, hh⟩
  · have distinct (π : Equiv.Perm (Fin d)) (hq : out_target u p q r π ≠ q)
        (hr : out_target u p q r π ≠ r) : out_good u q r (out_target u p q r π) :=
      Or.inl ⟨hqr, hq.symm, hr.symm⟩
    by_cases hn : out_near q r
    · have stayOrEscape : out_escape u p q r := by
        cases hm : u.move d (hview .none ![p, q, r] p 1) with
        | none =>
          refine ⟨1, ?_⟩
          unfold out_target
          rw [hm]
          exact ⟨hpq, hpr⟩
        | some i =>
          by_cases hq : q = flipR p i
          · exact avoid p q r hpq hpr hqr hn i hq
          by_cases hr : r = flipR p i
          · exact out_escape_swap (avoid p r q hpr hpq hqr.symm (out_near_symm hn) i hr)
          refine ⟨1, ?_⟩
          unfold out_target
          rw [hm, out_dest]
          exact ⟨fun h => hq h.symm, fun h => hr h.symm⟩
      obtain ⟨π, hq, hr⟩ := stayOrEscape
      exact ⟨π, distinct π hq hr⟩
    · refine ⟨1, ?_⟩
      by_cases hq : out_target u p q r 1 = q
      · rw [hq]
        exact Or.inr (Or.inr (Or.inl ⟨rfl, out_far_of_not_near hn⟩))
      by_cases hr : out_target u p q r 1 = r
      · rw [hr]
        exact Or.inr (Or.inr (Or.inr ⟨rfl, out_far_of_not_near hn, Or.inl hn⟩))
      exact distinct 1 hq hr
  · subst q
    refine ⟨1, ?_⟩
    cases hm : u.move d (hview .none ![p, p, r] p 1) with
    | none =>
      simp only [out_target, hm, hdest]
      exact Or.inr (Or.inr (Or.inl ⟨rfl, hf⟩))
    | some i =>
      simp only [out_target, hm, out_dest]
      exact Or.inl ⟨hf.1, (out_flip_ne p i).symm, hf.2 i⟩
  · subst r
    refine ⟨1, ?_⟩
    cases hm : u.move d (hview .none ![p, q, p] p 1) with
    | none =>
      simp only [out_target, hm, hdest]
      exact Or.inr (Or.inr (Or.inr ⟨rfl, out_far_symm hf,
        Or.inr ((congrArg (u.move d) (out_view_pair p q)).trans hm)⟩))
    | some i =>
      simp only [out_target, hm, out_dest]
      exact Or.inl ⟨hf.1.symm, hf.2 i, (out_flip_ne p i).symm⟩
  · subst r
    refine ⟨1, ?_⟩
    rcases hh with hn | hm
    · cases hm : u.move d (hview .none ![p, q, q] p 1) with
      | none =>
        simp only [out_target, hm, hdest]
        exact Or.inr (Or.inl ⟨rfl, out_far_symm hf⟩)
      | some i =>
        simp only [out_target, hm, out_dest]
        exact Or.inr (Or.inl ⟨rfl, out_far_symm (out_far_after_flip hn i)⟩)
    · simp only [out_target, hm, hdest]
      exact Or.inr (Or.inl ⟨rfl, out_far_symm hf⟩)

noncomputable def out_pick (u : HRule) {d : ℕ}
    (step : ∀ p q r : Fin d → Bool, out_good u p q r →
      ∃ π, out_good u q r (out_target u p q r π))
    (p q r : Fin d → Bool) : Equiv.Perm (Fin d) := by
  classical
  exact if h : out_good u p q r then Classical.choose (step p q r h) else 1

private theorem out_pick_spec (u : HRule) {d : ℕ}
    (step : ∀ p q r : Fin d → Bool, out_good u p q r →
      ∃ π, out_good u q r (out_target u p q r π))
    (p q r : Fin d → Bool) (h : out_good u p q r) :
    out_good u q r (out_target u p q r (out_pick u step p q r)) := by
  classical
  unfold out_pick
  rw [dite_eq_left h]
  exact Classical.choose_spec (step p q r h)

def out_act (t : ℕ) : Fin 3 :=
  ⟨t % 3, Nat.mod_lt _ (by decide)⟩

private theorem out_view_order {d : ℕ} (s : Fin 3 → (Fin d → Bool))
    (t : ℕ) (p : Fin d → Bool) (π : Equiv.Perm (Fin d)) :
    hview .none s p π =
      hview .none ![s (out_act t), s (out_act (t + 1)), s (out_act (t + 2))] p π := by
  classical
  funext v
  rw [out_view_occ s p v π, out_view_three]
  apply out_if_occ
  constructor
  · rintro ⟨i, hi⟩
    have h : i = out_act t ∨ i = out_act (t + 1) ∨ i = out_act (t + 2) := by
      simp only [Fin.ext_iff]
      change i.val = t % 3 ∨ i.val = (t + 1) % 3 ∨ i.val = (t + 2) % 3
      have := i.isLt
      omega
    rcases h with rfl | rfl | rfl
    · exact Or.inl hi.symm
    · exact Or.inr (Or.inl hi.symm)
    · exact Or.inr (Or.inr hi.symm)
  · rintro (h | h | h)
    · exact ⟨out_act t, h.symm⟩
    · exact ⟨out_act (t + 1), h.symm⟩
    · exact ⟨out_act (t + 2), h.symm⟩

def out_replace {α : Type*} (s : Fin 3 → α) (i : Fin 3) (v : α)
    (j : Fin 3) : α :=
  if j = i then v else s j

private theorem out_replace_same {α : Type*} (s : Fin 3 → α) (i : Fin 3) (v : α) :
    out_replace s i v i = v := by
  simp [out_replace]

private theorem out_replace_other {α : Type*} (s : Fin 3 → α) {i j : Fin 3} (v : α)
    (h : j ≠ i) : out_replace s i v j = s j := by
  simp [out_replace, h]

private theorem out_never (u : HRule) {d : ℕ} (hd : 1 ≤ d)
    (step : ∀ p q r : Fin d → Bool, out_good u p q r →
      ∃ π, out_good u q r (out_target u p q r π))
    (s : Fin 3 → (Fin d → Bool)) (hs : out_good u (s 0) (s 1) (s 2)) :
    ¬ hSolves Models.axes_hypercube_rr u ⟨d, hd, 3, by decide, s⟩ := by
  classical
  let pick (t : ℕ) (c : Fin 3 → (Fin d → Bool)) :=
    out_pick u step (c (out_act t)) (c (out_act (t + 1))) (c (out_act (t + 2)))
  let pos : ℕ → Fin 3 → (Fin d → Bool) := fun t =>
    Nat.rec s (fun n c =>
      out_replace c (out_act n) (hdest (c (out_act n)) (pick n c)
        (u.move d (hview .none c (c (out_act n)) (pick n c))))) t
  have next (t : ℕ) : pos (t + 1) =
      out_replace (pos t) (out_act t) (hdest (pos t (out_act t)) (pick t (pos t))
        (u.move d (hview .none (pos t) (pos t (out_act t)) (pick t (pos t))))) := rfl
  have inv (t : ℕ) :
      out_good u (pos t (out_act t)) (pos t (out_act (t + 1))) (pos t (out_act (t + 2))) := by
    induction t with
    | zero => exact hs
    | succ t ih =>
      have ha : out_act (t + 1) ≠ out_act t := by
        intro h
        have hh := congrArg Fin.val h
        change (t + 1) % 3 = t % 3 at hh
        omega
      have hb : out_act (t + 2) ≠ out_act t := by
        intro h
        have hh := congrArg Fin.val h
        change (t + 2) % 3 = t % 3 at hh
        omega
      have hc : out_act (t + 1 + 2) = out_act t := by
        apply Fin.ext
        change (t + 1 + 2) % 3 = t % 3
        omega
      change out_good u (pos (t + 1) (out_act (t + 1)))
        (pos (t + 1) (out_act (t + 1 + 1))) (pos (t + 1) (out_act (t + 1 + 2)))
      rw [show t + 1 + 1 = t + 2 by omega, hc, next t,
        out_replace_other _ _ ha, out_replace_other _ _ hb, out_replace_same]
      rw [out_view_order (pos t) t]
      exact out_pick_spec u step _ _ _ ih
  let ex : HExecution Models.axes_hypercube_rr ⟨d, hd, 3, by decide, s⟩ u :=
    { pos := pos
      active := fun t => {out_act t}
      frame := fun t _ => pick t (pos t)
      start := rfl
      step_active := by
        intro t j hj
        have hj' : j = out_act t := by simpa using hj
        subst j
        rw [next t, out_replace_same]
        rfl
      step_idle := by
        intro t j hj
        have hj' : j ≠ out_act t := by simpa using hj
        rw [next t, out_replace_other _ _ hj']
      sched := by
        change _ ∧ RoundRobin (fun t => {out_act t})
        constructor
        · refine ⟨fun t => ⟨out_act t, rfl⟩, ?_⟩
          intro j t
          refine ⟨3 * t + j.val, by omega, ?_⟩
          apply Set.mem_singleton_iff.mpr
          apply Fin.ext
          change j.val = (3 * t + j.val) % 3
          have hj : j.val < 3 := j.isLt
          omega
        · refine ⟨1, ?_⟩
          intro t j hj
          have he : out_act t = j := Fin.ext hj
          subst j
          rfl }
  intro hsol
  refine (not_gathers_of_forall (pos := ex.pos) ?_) (hsol.2 ex)
  intro t hg
  have eq (i j : Fin 3) : pos t i = pos t j := hg i j
  rcases inv t with h | h | h | h
  · exact h.1 (eq (out_act t) (out_act (t + 1)))
  · exact h.2.1 (eq (out_act t) (out_act (t + 2)))
  · exact h.2.1 (eq (out_act t) (out_act (t + 1)))
  · exact h.2.1.1 (eq (out_act t) (out_act (t + 1)))

/-- Case of `path3_bad_starSideWStay`: the robot at `z` stays and the robot at `p` moves along `l ∉ {{a, b, e}}` (`d ≥ 4`). -/
theorem path3_bad_starSideWStayZStayPOut (u : HRule) {d : ℕ} (hd : 1 ≤ d) (y : Fin d → Bool) (a b e : Fin d)
    (hab : a ≠ b) (hea : e ≠ a) (heb : e ≠ b)
    (hA : u.move d (hview .none ![y, flipR y a] y 1) = some a)
    (hE : u.move d (hview .none ![flipR y a, y, flipR y b] (flipR y a) 1) = none)
    (hC : u.move d (hview .none ![flipR y a, y, flipR y b] y 1) = some e)
    (j : Fin d) (hj : j = b ∨ j = e)
    (hL : u.move d (hview .none ![flipR y a, flipR y b, flipR y e] (flipR y a) 1) = some j)
    (hW : u.move d (hview .none ![flipR (flipR y a) b, flipR y b, flipR y e] (flipR y e) 1) = none)
    (hZ : u.move d (hview .none ![flipR (flipR y a) b, flipR y b, flipR y e] (flipR y b) 1) = none)
    (l : Fin d) (hla : l ≠ a) (hlb : l ≠ b) (hle : l ≠ e)
    (hP : u.move d (hview .none ![flipR (flipR y a) b, flipR y b, flipR y e] (flipR (flipR y a) b) 1) = some l) :
    ∃ k, ∃ hk : 1 ≤ k, ∃ c : Fin k → (Fin d → Bool),
      (∀ j, c j = flipR y a ∨ c j = y ∨ c j = flipR y b) ∧ (∃ j, c j = flipR y a) ∧
      (∃ j, c j = y) ∧ (∃ j, c j = flipR y b) ∧
      ¬ hSolves Models.axes_hypercube_rr u ⟨d, hd, k, hk, c⟩ := by
  -- The separation invariant uses only the endpoint, centre and outward Q1 answers.
  refine ⟨3, by decide, ![y, flipR y a, flipR y b], ?_, ⟨1, rfl⟩, ⟨0, rfl⟩, ⟨2, rfl⟩, ?_⟩
  · intro j
    fin_cases j
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl rfl
    · exact Or.inr (Or.inr rfl)
  · apply out_never u hd
      (out_step u (fun _ _ _ => out_avoid_collision u y hab hea heb hla hlb hle hE hC hP))
    exact Or.inl ⟨(out_flip_ne y a).symm, (out_flip_ne y b).symm, out_flip_diff y hab⟩

end MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeUPath3StarSideWStayZStayPOut

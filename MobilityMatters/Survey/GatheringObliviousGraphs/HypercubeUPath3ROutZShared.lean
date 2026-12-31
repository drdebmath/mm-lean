module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.HypercubeRr
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Helpers06
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.ZfInvariant
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.ZfLoop
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.ZfFlipNe
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.QfFlipComm
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.ZfSome
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.ZfMid
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.ZfMapInj
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.ZfMapBase
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.ZfNoCollision
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.ZfPathExit
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.ZfMapFlip
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.ZfMapDest

@[expose] public section

/-!
# Shared hypercube path helpers for the `ROutZ` cases

Helpers (`zf_` declarations) shared by the rows `..._rOut_zFar`, `..._zSide`, `..._zOut_wIn`,
`..._zOut_wOut`, `..._zOut_wStay`: three robots at x, z, y in round-robin order, the safety
invariant `zfSafe`, the step lemma `zf_safe_step` and the periodic run `zf_loop`.

| Source | Lean name | Status |
| --- | --- | --- |
| [Cicerone2025Gathering] Corollary 1 p.8 (helpers) | `zf_safe_step`, `zf_loop`, `zf_pair_choice` | PROVED |
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeUPath3ROutZShared

open MobilityMatters.Formalization
open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs
open MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Helpers06

/-- A node of the `d`-dimensional hypercube, written as its label: a bit word `Fin d → Bool`. -/
abbrev zfWord (d : ℕ) := Fin d → Bool

/-- A configuration of three robots in the `d`-dimensional hypercube: robot `r : Fin 3` sits at the node `c r : zfWord d`. Robots are listed in round-robin order, so robot `0` is the next to act. -/
abbrev zfConf (d : ℕ) := Fin 3 → zfWord d

/-- Moving along a dimension always changes the node: for every node `p : zfWord d` and every dimension `i : Fin d`, the neighbour `flipR p i` (the word `p` with bit `i` flipped) differs from `p`. -/
theorem zf_flip_ne {d : ℕ} (p : zfWord d) (i : Fin d) : flipR p i ≠ p :=
  Shared.ZfFlipNe.flipR_ne p i

/-- Distinct dimensions lead to distinct neighbours: if flipping bit `i` and flipping bit `j` of the node `p` give the same node (`h : flipR p i = flipR p j`), then `i = j`. -/
theorem zf_flip_index {d : ℕ} {p : zfWord d} {i j : Fin d}
    (h : flipR p i = flipR p j) : i = j := by
  by_contra hn
  have hh := congrFun h i
  rw [flipR_self, flipR_of_ne p hn] at hh
  exact bool_not_ne (p i) hh

/-- Flips along two dimensions commute: for every node `p` and dimensions `i`, `j`, flipping bit `i` and then bit `j` of `p` gives the same node as flipping bit `j` and then bit `i`. -/
theorem zf_flip_comm {d : ℕ} (p : zfWord d) (i j : Fin d) :
    flipR (flipR p i) j = flipR (flipR p j) i :=
  Shared.QfFlipComm.flip_comm p i j

/-- `zfAdj p q`: the node `q` is a neighbour of the node `p` in the hypercube, that is, `q = flipR p i` for some dimension `i`. -/
def zfAdj {d : ℕ} (p q : zfWord d) : Prop :=
  ∃ i, q = flipR p i

/-- `zfTwo p q`: the node `q` is at distance exactly two from the node `p`, that is, `q = flipR (flipR p i) j` for two different dimensions `i ≠ j`. -/
def zfTwo {d : ℕ} (p q : zfWord d) : Prop :=
  ∃ i j, i ≠ j ∧ q = flipR (flipR p i) j

/-- Adjacency is symmetric: if `q` is a neighbour of `p` (`h : zfAdj p q`), then `p` is a neighbour of `q` (`zfAdj q p`), along the same dimension. -/
theorem zf_adj_symm {d : ℕ} {p q : zfWord d} (h : zfAdj p q) : zfAdj q p := by
  obtain ⟨i, rfl⟩ := h
  exact ⟨i, (flipR_flipR p i).symm⟩

/-- Distance two is symmetric: if `q` is at distance two from `p` (`h : zfTwo p q`), then `p` is at distance two from `q` (`zfTwo q p`), flipping the two dimensions in the opposite order. -/
theorem zf_two_symm {d : ℕ} {p q : zfWord d} (h : zfTwo p q) : zfTwo q p := by
  obtain ⟨i, j, hn, rfl⟩ := h
  exact ⟨j, i, hn.symm, by rw [flipR_flipR, flipR_flipR]⟩

/-- A node at distance two is a different node: if `h : zfTwo p q`, then `q ≠ p`. -/
theorem zf_two_ne {d : ℕ} {p q : zfWord d} (h : zfTwo p q) : q ≠ p := by
  obtain ⟨i, j, hn, rfl⟩ := h
  intro he
  have hh := congrFun he i
  rw [flipR_of_ne _ hn, flipR_self] at hh
  exact bool_not_ne (p i) hh

/-- A node at distance two is not a neighbour: if `q` is at distance two from `p` (`h : zfTwo p q`), then `q` is not adjacent to `p` (`¬ zfAdj p q`). -/
theorem zf_two_not_adj {d : ℕ} {p q : zfWord d} (h : zfTwo p q) : ¬ zfAdj p q := by
  obtain ⟨i, j, hn, hq⟩ := h
  rintro ⟨k, hk⟩
  by_cases hki : k = i
  · subst k
    have hh := congrFun (hq.symm.trans hk) j
    rw [flipR_self, flipR_of_ne p hn.symm] at hh
    exact bool_not_ne (p j) hh
  · have hh := congrFun (hq.symm.trans hk) i
    rw [flipR_of_ne _ hn, flipR_self, flipR_of_ne p (Ne.symm hki)] at hh
    exact bool_not_ne (p i) hh

/-- Two steps to a new node give distance two: if `q` is a neighbour of `p` (`h₁ : zfAdj p q`), `r` is a neighbour of `q` (`h₂ : zfAdj q r`) and `r` is not back at `p` (`hn : p ≠ r`), then `r` is at distance two from `p` (`zfTwo p r`). -/
theorem zf_adj_adj {d : ℕ} {p q r : zfWord d}
    (h₁ : zfAdj p q) (h₂ : zfAdj q r) (hn : p ≠ r) : zfTwo p r := by
  obtain ⟨i, hi⟩ := h₁
  obtain ⟨j, hj⟩ := h₂
  rw [hi] at hj
  refine ⟨i, j, ?_, hj⟩
  intro he
  subst j
  rw [flipR_flipR] at hj
  exact hn hj.symm

/-- A neighbour of a node flipped once must be one of the two flips: if `hij : i ≠ j` and `h : zfAdj (flipR p k) (flipR (flipR p i) j)`, that is, the node obtained by flipping `k` from `p` is adjacent to the node obtained by flipping first `i` and then `j` from `p`, then `k = i ∨ k = j`. -/
theorem zf_mid {d : ℕ} (p : zfWord d) {i j k : Fin d} (hij : i ≠ j)
    (h : zfAdj (flipR p k) (flipR (flipR p i) j)) : k = i ∨ k = j :=
  Shared.ZfMid.zf_mid p hij h

/-- An answer `some i` in frame `π` moves to the neighbour along `π i`: for every node `p`, frame `π` and dimension `i`, `hdest p π (some i) = flipR p (π i)`. -/
theorem zf_some {d : ℕ} (p : zfWord d) (π : Equiv.Perm (Fin d)) (i : Fin d) :
    hdest p π (some i) = flipR p (π i) :=
  Shared.ZfSome.zf_some p π i

/-- The identity-frame case of `zf_some`: the answer `some i` read in frame `1` moves from `p` along `i` itself, `hdest p 1 (some i) = flipR p i`. -/
theorem zf_one {d : ℕ} (p : zfWord d) (i : Fin d) :
    hdest p 1 (some i) = flipR p i :=
  zf_some p 1 i

/-- The transport map sending the reference node `y` to `q` while permuting coordinates by `π`: at coordinate `i`, `zfMap q y π p i = xor (q i) (xor (y (π.symm i)) (p (π.symm i)))`. It is the hypercube automorphism fixing the framed origin at `y` and sending it to `q`. -/
def zfMap {d : ℕ} (q y : zfWord d) (π : Equiv.Perm (Fin d)) (p : zfWord d) :
    zfWord d :=
  fun i => xor (q i) (xor (y (π.symm i)) (p (π.symm i)))

/-- The base point of `zfMap` is sent to `q`: `zfMap q y π y = q` for every `q`, `y` and frame `π`. -/
theorem zf_map_base {d : ℕ} (q y : zfWord d) (π : Equiv.Perm (Fin d)) :
    zfMap q y π y = q :=
  Shared.ZfMapBase.map_base q y π

/-- `zfMap q y π` is injective in the node argument `p`: distinct nodes are sent to distinct nodes, for every `q`, `y` and frame `π`. -/
theorem zf_map_inj {d : ℕ} (q y : zfWord d) (π : Equiv.Perm (Fin d)) :
    Function.Injective (zfMap q y π) := by
  exact Shared.ZfMapInj.map_inj q y π

/-- `zfMap` commutes with framing: the image under `zfMap q y π` of the node `hframe p 1 z` (the word `z` read from `p` in the identity frame) is `hframe (zfMap q y π p) π z` (the word `z` read from the transported node `zfMap q y π p` in frame `π`). -/
theorem zf_map_frame {d : ℕ} (q y p z : zfWord d) (π : Equiv.Perm (Fin d)) :
    zfMap q y π (hframe p 1 z) = hframe (zfMap q y π p) π z := by
  exact Shared.ZfMapDest.map_frame q y p z π

/-- `zfMap` commutes with destinations: for every answer `m : Option (Fin d)`, the image under `zfMap q y π` of `hdest p 1 m` (the destination from `p` of the answer `m` in the identity frame) is `hdest (zfMap q y π p) π m` (the destination from the transported node of the same answer in frame `π`). -/
theorem zf_map_dest {d : ℕ} (q y p : zfWord d) (π : Equiv.Perm (Fin d))
    (m : Option (Fin d)) :
    zfMap q y π (hdest p 1 m) = hdest (zfMap q y π p) π m := by
  exact Shared.ZfMapDest.map_dest q y p π m

/-- `zfMap` commutes with flipping a coordinate: flipping `p` along dimension `i` and then transporting gives the same node as transporting first and flipping along `π i`, that is, `zfMap q y π (flipR p i) = flipR (zfMap q y π p) (π i)`. -/
theorem zf_map_flip {d : ℕ} (q y p : zfWord d) (π : Equiv.Perm (Fin d))
    (i : Fin d) : zfMap q y π (flipR p i) = flipR (zfMap q y π p) (π i) :=
  Shared.ZfMapFlip.map_flip q y p π i

/-- Adjacency reflects along `zfMap`: if the transported nodes `zfMap q y π p` and `zfMap q y π r` are adjacent (`h`), then `p` and `r` are adjacent (`zfAdj p r`). -/
theorem zf_map_adj {d : ℕ} (q y p r : zfWord d) (π : Equiv.Perm (Fin d))
    (h : zfAdj (zfMap q y π p) (zfMap q y π r)) : zfAdj p r := by
  obtain ⟨i, hi⟩ := h
  refine ⟨π.symm i, zf_map_inj q y π ?_⟩
  rw [zf_map_flip, Equiv.apply_symm_apply]
  exact hi

/-- With no multiplicity detection (`.none`), the view at the word `z` from `p` in frame `π` is `1` exactly when some robot of `c` stands at the framed node `hframe p π z`, and `0` otherwise: `hview .none c p π z = if ∃ r, c r = hframe p π z then 1 else 0`. -/
theorem zf_view_none {d k : ℕ} (c : Fin k → zfWord d) (p : zfWord d)
    (π : Equiv.Perm (Fin d)) (z : zfWord d) :
    hview .none c p π z = if ∃ r, c r = hframe p π z then 1 else 0 := by
  show min (hcount c (hframe p π z)) 1 = _
  unfold hcount
  split_ifs with h
  · obtain ⟨r, hr⟩ := h
    have : 0 < (Finset.univ.filter (fun j => c j = hframe p π z)).card :=
      Finset.card_pos.mpr ⟨r, by simp [hr]⟩
    omega
  · have he : Finset.univ.filter (fun j => c j = hframe p π z) = ∅ :=
      Finset.filter_eq_empty_iff.mpr (fun r _ hr => h ⟨r, hr⟩)
    simp [he]

/-- The destination of the robot at `c 0` under rule `u` and frame `π`: the view `hview .none c (c 0) π` (no multiplicity detection) is fed to `u.move d`, and the resulting answer is interpreted from `c 0` in frame `π` by `hdest`. -/
def zfDest {d : ℕ} (u : HRule) (c : zfConf d) (π : Equiv.Perm (Fin d)) : zfWord d :=
  hdest (c 0) π (u.move d (hview .none c (c 0) π))

def zfNext {d : ℕ} (u : HRule) (c : zfConf d) (π : Equiv.Perm (Fin d)) : zfConf d :=
  ![c 1, c 2, zfDest u c π]

theorem zf_dest_map {d k : ℕ} (u : HRule) (s : zfConf d) (c : Fin k → zfWord d)
    (q y p : zfWord d) (π : Equiv.Perm (Fin d)) (m : Option (Fin d))
    (hp : s 0 = zfMap q y π p)
    (ho : ∀ x, (∃ i, s i = x) ↔ ∃ i, zfMap q y π (c i) = x)
    (hm : u.move d (hview .none c p 1) = m) :
    zfDest u s π = zfMap q y π (hdest p 1 m) := by
  have hv : hview .none s (s 0) π = hview .none c p 1 := by
    funext z
    rw [hp, zf_view_none, zf_view_none, ← zf_map_frame]
    refine if_congr ((ho _).trans ?_) rfl rfl
    have he : (∃ i, zfMap q y π (c i) = zfMap q y π (hframe p 1 z)) ↔
        ∃ i, c i = hframe p 1 z :=
      ⟨fun ⟨i, hi⟩ => ⟨i, zf_map_inj q y π hi⟩,
       fun ⟨i, hi⟩ => ⟨i, congrArg (zfMap q y π) hi⟩⟩
    exact he
  rw [zfDest, hv, hm, hp, zf_map_dest]

theorem zf_motion {d : ℕ} (u : HRule) (c : zfConf d) (π : Equiv.Perm (Fin d)) :
    zfDest u c π = c 0 ∨ zfAdj (c 0) (zfDest u c π) := by
  unfold zfDest
  cases u.move d (hview .none c (c 0) π) with
  | none => exact Or.inl rfl
  | some i => exact Or.inr ⟨π i, zf_some _ _ _⟩

theorem zf_motion_ne {d : ℕ} (u : HRule) (c : zfConf d) (π : Equiv.Perm (Fin d))
    {q : zfWord d} (hn : c 0 ≠ q) (ha : ¬ zfAdj (c 0) q) : zfDest u c π ≠ q := by
  intro he
  rcases zf_motion u c π with h | h
  · exact hn (h.symm.trans he)
  · exact ha (he ▸ h)

theorem zf_invariant {d : ℕ} (hd : 1 ≤ d) (u : HRule) (c : zfConf d)
    (good : zfConf d → Prop) (hc : good c)
    (step : ∀ s, good s → ∃ π, good (zfNext u s π))
    (sep : ∀ s, good s → ∃ i j, s i ≠ s j) :
    ¬ hSolves Models.axes_hypercube_rr u ⟨d, hd, 3, by decide, c⟩ :=
  Shared.ZfInvariant.invariant hd u c good hc step sep

def zfPath {d : ℕ} (c : zfConf d) : Prop :=
  ∃ q : zfWord d, ∃ i j : Fin d, i ≠ j ∧
    ∀ x, (∃ r, c r = x) ↔ q = x ∨ flipR q i = x ∨ flipR q j = x

theorem zf_path_of {d : ℕ} {c : zfConf d} {p q r : zfWord d}
    (ho : ∀ x, (∃ i, c i = x) ↔ p = x ∨ q = x ∨ r = x)
    (hp : zfAdj q p) (hr : zfAdj q r) (hne : p ≠ r) : zfPath c := by
  obtain ⟨i, rfl⟩ := hp
  obtain ⟨j, rfl⟩ := hr
  refine ⟨q, i, j, fun he => hne (congrArg (flipR q) he), fun x => ?_⟩
  rw [ho]
  tauto

theorem zf_path_exit {d : ℕ} (u : HRule) (y : zfWord d) {a b e f : Fin d}
    (hab : a ≠ b) (hea : e ≠ a) (_heb : e ≠ b) (hfa : f ≠ a) (hfb : f ≠ b)
    (hE : u.move d (hview .none ![flipR y a, y, flipR y b] (flipR y a) 1) = some e)
    (hC : u.move d (hview .none ![flipR y a, y, flipR y b] y 1) = some f)
    {c : zfConf d} (hp : zfPath c) : ∃ π, ∀ r, zfDest u c π ≠ c r :=
  Shared.ZfPathExit.path_exit u y hab hea _heb hfa hfb hE hC hp

def zfTowards {d : ℕ} (m : Option (Fin d)) (a e : Fin d) : Prop :=
  m = some a ∨ m = some e

theorem zf_pair_choice {d : ℕ} (u : HRule) (y : zfWord d) {a e : Fin d}
    (hae : a ≠ e) (D : Option (Fin d))
    (hD : u.move d (hview .none ![y, flipR (flipR y a) e] y 1) = D)
    (c : zfConf d) (q : zfWord d)
    (ho : ∀ x, (∃ r, c r = x) ↔ c 0 = x ∨ q = x)
    (hn : c 0 ≠ q) (ha : ¬ zfAdj (c 0) q) :
    ∃ π, zfDest u c π ≠ q ∧
      (¬ (zfTowards D a e ∧ zfTwo (c 0) q) → ¬ zfAdj (zfDest u c π) q) ∧
      (zfTowards D a e ∧ zfTwo (c 0) q → zfDest u c π ≠ c 0) := by
  by_cases ht : zfTwo (c 0) q
  · obtain ⟨i, j, hij, hq⟩ := ht
    obtain ⟨π, hi, hj⟩ := exists_perm_two hae hij
    let P := flipR (flipR y a) e
    have hP : zfMap (c 0) y π P = q := by
      dsimp only [P]
      rw [zf_map_flip, zf_map_flip, zf_map_base, hi, hj, ← hq]
    have he := zf_dest_map u c (![y, P] : Fin 2 → zfWord d) (c 0) y y π D
      (zf_map_base _ _ _).symm (fun x => by
        rw [ho, exists_fin2_eq_iff (fun r => zfMap (c 0) y π (![y, P] r)) x]
        change _ ↔ zfMap (c 0) y π y = x ∨ zfMap (c 0) y π P = x
        rw [zf_map_base, hP]) hD
    refine ⟨π, zf_motion_ne u c π hn ha, ?_, ?_⟩
    · intro hbad hadj
      rw [he, ← hP] at hadj
      have hadj' := zf_map_adj _ _ _ _ _ hadj
      apply hbad
      refine ⟨?_, ⟨i, j, hij, hq⟩⟩
      cases h : D with
      | none =>
        rw [h] at hadj'
        exact (zf_two_not_adj (⟨a, e, hae, rfl⟩ : zfTwo y P) hadj').elim
      | some k =>
        rw [h, zf_one] at hadj'
        rcases zf_mid y hae hadj' with hk | hk
        · exact Or.inl (congrArg some hk)
        · exact Or.inr (congrArg some hk)
    · rintro ⟨hT, _⟩ hstay
      have hstay' : hdest y 1 D = y :=
        zf_map_inj (c 0) y π (he.symm.trans (hstay.trans (zf_map_base _ _ _).symm))
      rcases hT with h | h
      · rw [h, zf_one] at hstay'
        exact zf_flip_ne y a hstay'
      · rw [h, zf_one] at hstay'
        exact zf_flip_ne y e hstay'
  · refine ⟨1, zf_motion_ne u c 1 hn ha, ?_, fun h => (ht h.2).elim⟩
    intro _ hadj
    rcases zf_motion u c 1 with he | hm
    · rw [he] at hadj
      exact ha hadj
    · exact ht (zf_adj_adj hm hadj hn)

def zfSafe {d : ℕ} (T : Prop) (c : zfConf d) : Prop :=
  (c 0 = c 1 → c 0 ≠ c 2 ∧ ¬ zfAdj (c 0) (c 2)) ∧
  (c 0 = c 2 → c 0 ≠ c 1 ∧ ¬ zfAdj (c 0) (c 1)) ∧
  (c 1 = c 2 → c 0 ≠ c 1 ∧ ¬ zfAdj (c 0) (c 1) ∧ ¬ (T ∧ zfTwo (c 0) (c 1)))

theorem zf_safe_next {d : ℕ} (T : Prop) (u : HRule) (c : zfConf d)
    (π : Equiv.Perm (Fin d)) :
    zfSafe T (zfNext u c π) ↔
      let w := zfDest u c π
      (c 1 = c 2 → c 1 ≠ w ∧ ¬ zfAdj (c 1) w) ∧
      (c 1 = w → c 1 ≠ c 2 ∧ ¬ zfAdj (c 1) (c 2)) ∧
      (c 2 = w → c 1 ≠ c 2 ∧ ¬ zfAdj (c 1) (c 2) ∧ ¬ (T ∧ zfTwo (c 1) (c 2))) :=
  Iff.rfl

/-- Thin application of the shared `Shared.ZfNoCollision.no_collision`. -/
theorem zf_no_collision {d : ℕ} (u : HRule) (c : zfConf d)
    (π : Equiv.Perm (Fin d)) (h₁ : c 0 ≠ c 1) (h₂ : c 0 ≠ c 2) (h₃ : c 1 ≠ c 2)
    (hp : ¬ zfPath c) :
    ∀ T : Prop, (T → zfTwo (c 2) (c 1) → zfAdj (c 2) (c 0) → zfDest u c π ≠ c 2) →
      zfSafe T (zfNext u c π) :=
  Shared.ZfNoCollision.no_collision u c π h₁ h₂ h₃ hp

theorem zf_safe_step {d : ℕ} (u : HRule) (y : zfWord d) {a b e f : Fin d}
    (hab : a ≠ b) (hea : e ≠ a) (heb : e ≠ b) (hfa : f ≠ a) (hfb : f ≠ b)
    (hE : u.move d (hview .none ![flipR y a, y, flipR y b] (flipR y a) 1) = some e)
    (hC : u.move d (hview .none ![flipR y a, y, flipR y b] y 1) = some f)
    (D U : Option (Fin d))
    (hD : u.move d (hview .none ![y, flipR (flipR y a) e] y 1) = D)
    (hU : u.move d (hview .none ![flipR y b, y, flipR (flipR y a) e] (flipR y b) 1) = U)
    (hbad : ¬ (zfTowards D a e ∧ U = some b))
    (c : zfConf d) (hc : zfSafe (zfTowards D a e) c) :
    ∃ π, zfSafe (zfTowards D a e) (zfNext u c π) := by
  let T := zfTowards D a e
  by_cases h₃ : c 1 = c 2
  · obtain ⟨hn, ha, ht⟩ := hc.2.2 h₃
    obtain ⟨π, hw, hwa, _⟩ := zf_pair_choice u y hea.symm D hD c (c 1)
      (fun x => by rw [exists_fin3_eq_iff, ← h₃]; tauto) hn ha
    refine ⟨π, (zf_safe_next T u c π).2 ?_⟩
    change (c 1 = c 2 → c 1 ≠ zfDest u c π ∧ ¬ zfAdj (c 1) (zfDest u c π)) ∧
      (c 1 = zfDest u c π → c 1 ≠ c 2 ∧ ¬ zfAdj (c 1) (c 2)) ∧
      (c 2 = zfDest u c π → c 1 ≠ c 2 ∧ ¬ zfAdj (c 1) (c 2) ∧
        ¬ (T ∧ zfTwo (c 1) (c 2)))
    rw [← h₃]
    exact ⟨fun _ => ⟨hw.symm, fun h => hwa ht (zf_adj_symm h)⟩,
      fun h => (hw h.symm).elim, fun h => (hw h.symm).elim⟩
  by_cases h₁ : c 0 = c 1
  · obtain ⟨hn, ha⟩ := hc.1 h₁
    obtain ⟨π, hw, _, _⟩ := zf_pair_choice u y hea.symm D hD c (c 2)
      (fun x => by rw [exists_fin3_eq_iff, ← h₁]; tauto) hn ha
    refine ⟨π, (zf_safe_next T u c π).2 ?_⟩
    have ha' : ¬ zfAdj (c 1) (c 2) := by rwa [← h₁]
    exact ⟨fun h => (h₃ h).elim, fun _ => ⟨h₃, ha'⟩, fun h => (hw h.symm).elim⟩
  by_cases h₂ : c 0 = c 2
  · obtain ⟨hn, ha⟩ := hc.2.1 h₂
    obtain ⟨π, hw, _, hw'⟩ := zf_pair_choice u y hea.symm D hD c (c 1)
      (fun x => by rw [exists_fin3_eq_iff, ← h₂]; tauto) hn ha
    refine ⟨π, (zf_safe_next T u c π).2 ?_⟩
    refine ⟨fun h => (h₃ h).elim, fun h => (hw h.symm).elim, ?_⟩
    intro he
    refine ⟨h₃, fun h => ha (by rw [h₂]; exact zf_adj_symm h), ?_⟩
    rintro ⟨hT, ht⟩
    apply hw' ⟨hT, by rw [h₂]; exact zf_two_symm ht⟩
    exact he.symm.trans h₂.symm
  by_cases hp : zfPath c
  · obtain ⟨π, hw⟩ := zf_path_exit u y hab hea heb hfa hfb hE hC hp
    exact ⟨π, (zf_safe_next T u c π).2
      ⟨fun h => (h₃ h).elim, fun h => (hw 1 h.symm).elim, fun h => (hw 2 h.symm).elim⟩⟩
  by_cases hdanger : T ∧ zfTwo (c 2) (c 1) ∧ zfAdj (c 2) (c 0)
  · obtain ⟨hT, ⟨i, j, hij, hq⟩, ⟨k, hk⟩⟩ := hdanger
    have noAdj : ¬ zfAdj (c 0) (c 1) := by
      intro ha
      apply hp
      refine zf_path_of (p := c 2) (q := c 0) (r := c 1) (fun x => ?_)
        (zf_adj_symm ⟨k, hk⟩) ha (Ne.symm h₃)
      rw [exists_fin3_eq_iff]
      tauto
    have hik : i ≠ k := by
      intro he
      subst k
      exact noAdj ⟨j, by rw [hk, hq]⟩
    have hjk : j ≠ k := by
      intro he
      subst k
      exact noAdj ⟨i, by rw [hk, hq, zf_flip_comm]⟩
    obtain ⟨π, hi, hj, hb⟩ := exists_perm_three hea.symm hab heb hij hik hjk
    let P := flipR (flipR y a) e
    have hB : zfMap (c 2) y π (flipR y b) = c 0 := by
      rw [zf_map_flip, zf_map_base, hb, ← hk]
    have hP : zfMap (c 2) y π P = c 1 := by
      dsimp only [P]
      rw [zf_map_flip, zf_map_flip, zf_map_base, hi, hj, ← hq]
    have hm := zf_dest_map u c ![flipR y b, y, P] (c 2) y (flipR y b) π U hB.symm
      (fun x => by
        rw [exists_fin3_eq_iff c x, exists_fin3_eq_iff (fun r => zfMap (c 2) y π (![flipR y b, y, P] r)) x]
        change _ ↔ zfMap (c 2) y π (flipR y b) = x ∨ zfMap (c 2) y π y = x ∨
          zfMap (c 2) y π P = x
        rw [hB, zf_map_base, hP]
        tauto) hU
    refine ⟨π, zf_no_collision u c π h₁ h₂ h₃ hp T (fun _ _ _ hw => ?_)⟩
    have he : hdest (flipR y b) 1 U = y :=
      zf_map_inj (c 2) y π (hm.symm.trans (hw.trans (zf_map_base _ _ _).symm))
    apply hbad
    refine ⟨hT, ?_⟩
    cases h : U with
    | none =>
      rw [h] at he
      exact (zf_flip_ne y b he).elim
    | some l =>
      rw [h, zf_one] at he
      exact congrArg some (zf_flip_index (he.trans (flipR_flipR y b).symm))
  · exact ⟨1, zf_no_collision u c 1 h₁ h₂ h₃ hp T
      (fun hT ht ha => (hdanger ⟨hT, ht, ha⟩).elim)⟩

theorem zf_loop {d : ℕ} (hd : 1 ≤ d) (u : HRule) (y : zfWord d) {a b e : Fin d}
    (hab : a ≠ b) (hea : e ≠ a)
    (hE : u.move d (hview .none ![flipR y a, y, flipR y b] (flipR y a) 1) = some e)
    (D : Option (Fin d))
    (hD : u.move d (hview .none ![y, flipR (flipR y a) e] y 1) = D)
    (hU : u.move d (hview .none ![flipR y b, y, flipR (flipR y a) e] (flipR y b) 1) = some b)
    (hT : zfTowards D a e) :
    ¬ hSolves Models.axes_hypercube_rr u ⟨d, hd, 3, by decide, ![flipR y a, flipR y b, y]⟩ :=
  Shared.ZfLoop.loop hd u y hab hea hE D hD hU hT

end MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeUPath3ROutZShared

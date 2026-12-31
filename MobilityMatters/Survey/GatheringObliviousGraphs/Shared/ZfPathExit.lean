module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.HypercubeRr
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Helpers06
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.ZfInvariant
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.ZfSome
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.ZfFlipNe
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.ZfMapInj
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.ZfNoCollision

@[expose] public section

/-!
# Three robots on a hypercube, round robin: a robot of a three-node path can leave the occupied nodes

Shared proof of the helper `zf_path_exit` (task #5095), which was repeated verbatim in
`HypercubeUPath3EndOutHighCOutTFQStayROutZFar.lean`, `…ZOutWIn.lean`, `…ZOutWOut.lean`,
`…ZOutWStay.lean` and `…ZSide.lean`.  Those files keep `zf_path_exit` as a one-line application
of `path_exit`; their local `zfWord`, `zfConf`, `zfDest` and `zfPath` unfold to `Word`, `Conf`,
`ZfInvariant.dest` and `ZfNoCollision.zfPath`.  If the end robot moves along `e` and the centre
robot along `f` in the reference path `flipR y a, y, flipR y b` (frame `1`), then in any occupied
three-node path the robot at `c 0`, in a suitable frame, moves to an unoccupied node.

No survey claim.

| Source | Lean name | Status |
| --- | --- | --- |
| helper of [Cicerone2025Gathering] Corollary 1 p.8 (a path robot leaves the path) | `MobilityMatters.Survey.GatheringObliviousGraphs.Shared.ZfPathExit.path_exit` | PROVED |
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.Shared.ZfPathExit

open MobilityMatters.Formalization
open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs
open MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Helpers06
open MobilityMatters.Survey.GatheringObliviousGraphs.Shared.ZfInvariant (Word Conf)
open MobilityMatters.Survey.GatheringObliviousGraphs.Shared.ZfNoCollision (zfAdj zfTwo zfPath)

/-- Flipping `p` at coordinate `i` and at coordinate `j` gives the same word only when `i = j`. If `i ≠ j`, the two words differ at coordinate `i`: `flipR p i i` is the negation of `p i`, while `flipR p j i` leaves `p i` unchanged. -/
private theorem zf_flip_index {d : ℕ} {p : Word d} {i j : Fin d}
    (h : flipR p i = flipR p j) : i = j := by
  by_contra hn
  have hh := congrFun h i
  rw [flipR_self, flipR_of_ne p hn] at hh
  exact bool_not_ne (p i) hh

/-- A word obtained from `p` by flipping two distinct coordinates is different from `p`. The hypothesis `h : zfTwo p q` means `q = flipR (flipR p i) j` for some `i ≠ j`. -/
private theorem zf_two_ne {d : ℕ} {p q : Word d} (h : zfTwo p q) : q ≠ p := by
  obtain ⟨i, j, hn, rfl⟩ := h
  intro he
  have hh := congrFun he i
  rw [flipR_of_ne _ hn, flipR_self] at hh
  exact bool_not_ne (p i) hh

/-- Two words at distance two are not adjacent: if `h : zfTwo p q`, then there is no coordinate `k` with `q = flipR p k`. -/
private theorem zf_two_not_adj {d : ℕ} {p q : Word d} (h : zfTwo p q) : ¬ zfAdj p q := by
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

/-- The destination of a robot at `p` on the answer `some i`, read in frame `π`, is `flipR p (π i)`: the coordinate flipped in absolute terms is the image of `i` under `π`. -/
private theorem zf_some {d : ℕ} (p : Word d) (π : Equiv.Perm (Fin d)) (i : Fin d) :
    hdest p π (some i) = flipR p (π i) :=
  Shared.ZfSome.zf_some p π i

/-- In the identity frame, the destination on the answer `some i` is `flipR p i`: the answer names the coordinate to flip directly. -/
private theorem zf_one {d : ℕ} (p : Word d) (i : Fin d) :
    hdest p 1 (some i) = flipR p i :=
  zf_some p 1 i

/-- The change-of-base map sending the reference word `y` to `q` while permuting coordinates by `π`: at coordinate `i` it xors `q i` with the values of `y` and `p` at the preimage coordinate `π.symm i`. -/
def zfMap {d : ℕ} (q y : Word d) (π : Equiv.Perm (Fin d)) (p : Word d) :
    Word d :=
  fun i => xor (q i) (xor (y (π.symm i)) (p (π.symm i)))

/-- The base word `y` is sent to `q` by `zfMap q y π`, for any `q`, `y` and frame `π`. -/
private theorem zf_map_base {d : ℕ} (q y : Word d) (π : Equiv.Perm (Fin d)) :
    zfMap q y π y = q := by
  funext i
  unfold zfMap
  cases q i <;> cases y (π.symm i) <;> rfl

/-- The change-of-base map `zfMap q y π` is injective on words: distinct words have distinct images. -/
private theorem zf_map_inj {d : ℕ} (q y : Word d) (π : Equiv.Perm (Fin d)) :
    Function.Injective (zfMap q y π) := by
  exact Shared.ZfMapInj.map_inj q y π

/-- `zfMap q y π` commutes with framing: framing `p` by `z` in the identity frame and then applying `zfMap q y π` gives the same word as first applying `zfMap q y π` to `p` and then framing by `z` in frame `π`. -/
private theorem zf_map_frame {d : ℕ} (q y p z : Word d) (π : Equiv.Perm (Fin d)) :
    zfMap q y π (hframe p 1 z) = hframe (zfMap q y π p) π z := by
  funext i
  change xor (q i) (xor (y (π.symm i)) (xor (p (π.symm i)) (z (π.symm i)))) =
    xor (xor (q i) (xor (y (π.symm i)) (p (π.symm i)))) (z (π.symm i))
  cases q i <;> cases y (π.symm i) <;> cases p (π.symm i) <;> cases z (π.symm i) <;> rfl

/-- `zfMap q y π` commutes with destinations: the image of `hdest p 1 m` is `hdest (zfMap q y π p) π m`, for any answer `m : Option (Fin d)` (staying on `none`, flipping coordinate `π i` on `some i`). -/
private theorem zf_map_dest {d : ℕ} (q y p : Word d) (π : Equiv.Perm (Fin d))
    (m : Option (Fin d)) :
    zfMap q y π (hdest p 1 m) = hdest (zfMap q y π p) π m := by
  cases m with
  | none => rfl
  | some i => exact zf_map_frame q y p (unitW i) π

/-- `zfMap q y π` sends a single flip of `p` at coordinate `i` to a single flip of `zfMap q y π p` at coordinate `π i`. -/
private theorem zf_map_flip {d : ℕ} (q y p : Word d) (π : Equiv.Perm (Fin d))
    (i : Fin d) : zfMap q y π (flipR p i) = flipR (zfMap q y π p) (π i) := by
  rw [← zf_one, ← zf_some]
  exact zf_map_dest q y p π (some i)

/-- Transport of a destination along `zfMap q y π`. If robot `0` of `s` is at `zfMap q y π p`, the occupied nodes of `s` are exactly the images under `zfMap q y π` of the occupied nodes of `c`, and the rule `u` answers `m` to the view of `c` at `p` in frame `1`, then the destination of robot `0` in `s` in frame `π` is `zfMap q y π (hdest p 1 m)`. -/
private theorem zf_dest_map {d k : ℕ} (u : HRule) (s : Conf d) (c : Fin k → Word d)
    (q y p : Word d) (π : Equiv.Perm (Fin d)) (m : Option (Fin d))
    (hp : s 0 = zfMap q y π p)
    (ho : ∀ x, (∃ i, s i = x) ↔ ∃ i, zfMap q y π (c i) = x)
    (hm : u.move d (hview .none c p 1) = m) :
    ZfInvariant.dest u s π = zfMap q y π (hdest p 1 m) := by
  have hv : hview .none s (s 0) π = hview .none c p 1 := by
    funext z
    rw [hp, ZfInvariant.view_none, ZfInvariant.view_none, ← zf_map_frame]
    refine if_congr ((ho _).trans ?_) rfl rfl
    have he : (∃ i, zfMap q y π (c i) = zfMap q y π (hframe p 1 z)) ↔
        ∃ i, c i = hframe p 1 z :=
      ⟨fun ⟨i, hi⟩ => ⟨i, zf_map_inj q y π hi⟩,
       fun ⟨i, hi⟩ => ⟨i, congrArg (zfMap q y π) hi⟩⟩
    exact he
  rw [ZfInvariant.dest, hv, hm, hp, zf_map_dest]

/-- If, in the reference path `flipR y a, y, flipR y b` seen in frame `1`, the rule moves the end
robot along `e` and the centre robot along `f` (both off the path's own directions), then for any
occupied three-node path `c` some frame makes the robot at `c 0` move to a node no robot occupies. -/
theorem path_exit {d : ℕ} (u : HRule) (y : Word d) {a b e f : Fin d}
    (hab : a ≠ b) (hea : e ≠ a) (_heb : e ≠ b) (hfa : f ≠ a) (hfb : f ≠ b)
    (hE : u.move d (hview .none ![flipR y a, y, flipR y b] (flipR y a) 1) = some e)
    (hC : u.move d (hview .none ![flipR y a, y, flipR y b] y 1) = some f)
    {c : Conf d} (hp : zfPath c) : ∃ π, ∀ r, ZfInvariant.dest u c π ≠ c r := by
  obtain ⟨q, i, j, hij, ho⟩ := hp
  let ref : Conf d := ![flipR y a, y, flipR y b]
  have go (i j : Fin d) (hij : i ≠ j)
      (ho : ∀ x, (∃ r, c r = x) ↔ q = x ∨ flipR q i = x ∨ flipR q j = x)
      (hc : q = c 0 ∨ flipR q i = c 0) : ∃ π, ∀ r, ZfInvariant.dest u c π ≠ c r := by
    obtain ⟨π, ha, hb⟩ := exists_perm_two hab hij
    have h₀ : zfMap q y π (ref 0) = flipR q i := by
      change zfMap q y π (flipR y a) = _
      rw [zf_map_flip, zf_map_base, ha]
    have h₁ : zfMap q y π (ref 1) = q := zf_map_base q y π
    have h₂ : zfMap q y π (ref 2) = flipR q j := by
      change zfMap q y π (flipR y b) = _
      rw [zf_map_flip, zf_map_base, hb]
    have ho' (x : Word d) :
        (∃ r, c r = x) ↔ ∃ r, zfMap q y π (ref r) = x := by
      rw [ho, exists_fin3_eq_iff (fun r => zfMap q y π (ref r)) x]
      rw [h₀, h₁, h₂]
      tauto
    have out (p : Word d) (m : Option (Fin d)) (hn : c 0 = zfMap q y π p)
        (hm : u.move d (hview .none ref p 1) = m)
        (hd : ∀ r, hdest p 1 m ≠ ref r) : ∀ r, ZfInvariant.dest u c π ≠ c r := by
      have he := zf_dest_map u c ref q y p π m hn ho' hm
      intro r hr
      obtain ⟨s, hs⟩ := (ho' _).mp ⟨r, hr.symm⟩
      exact hd s (zf_map_inj q y π (he.symm.trans hs.symm))
    refine ⟨π, ?_⟩
    rcases hc with hc | hc
    · refine out y (some f) (hc.symm.trans h₁.symm) hC ?_
      rw [zf_one]
      intro r
      fin_cases r
      · exact fun he => hfa (zf_flip_index he)
      · exact Shared.ZfFlipNe.flipR_ne y f
      · exact fun he => hfb (zf_flip_index he)
    · refine out (flipR y a) (some e) (hc.symm.trans h₀.symm) hE ?_
      rw [zf_one]
      have ht : zfTwo y (flipR (flipR y a) e) := ⟨a, e, hea.symm, rfl⟩
      intro r
      fin_cases r
      · exact Shared.ZfFlipNe.flipR_ne (flipR y a) e
      · exact zf_two_ne ht
      · exact fun he => zf_two_not_adj ht ⟨b, he⟩
  rcases (ho (c 0)).mp ⟨0, rfl⟩ with hc | hc | hc
  · exact go i j hij ho (Or.inl hc)
  · exact go i j hij ho (Or.inr hc)
  · refine go j i hij.symm (fun x => ?_) (Or.inr hc)
    rw [ho]
    tauto

end MobilityMatters.Survey.GatheringObliviousGraphs.Shared.ZfPathExit

module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.HypercubeRr
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Helpers06
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Qndestsome
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Qnflipcomm
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Qnframeinj
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Qnpairview
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Qnvectorocc

@[expose] public section

/-!
# Shared round-2 step of the P3 opening on hypercubes (round robin)

Source: [Cicerone2025Gathering] Corollary 1 p.8, as used by the `HypercubeUPath3EndOutHighCOutTAQNbrR*`
files.  The bent-path robot at `flipR y b`, seen through a frame `π` with `π a = b`, `π b = f`,
`π e = a`, answers as the robot at `flipR y a` does with frame `1`.

| Source | Lean name | Status |
| --- | --- | --- |
| Corollary 1 p.8, opening round 2 | `qnStep2` | PROVED (CONDITIONAL on the stated rule answer `hE`) |

The proof is the one that was repeated in the three sibling files; it carries its own private
frame-transport helpers.
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Qnstep2

open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Helpers06

/-- A `hview .none` view depends only on the occupied nodes, not on the listing.
If `c` and `c'` list the same occupied nodes (`h`), then the view from `p` with
frame `π` is the same whether the configuration is listed as `c` or as `c'`. -/
private theorem viewOcc {d k k' : ℕ} (c : Fin k → Fin d → Bool) (c' : Fin k' → Fin d → Bool)
    (h : ∀ x, (∃ j, c j = x) ↔ (∃ j, c' j = x)) (p : Fin d → Bool) (π : Equiv.Perm (Fin d)) :
    hview .none c p π = hview .none c' p π := by
  funext z
  simp only [Shared.Qnpairview.viewNone, h]

/-- Transport a node `x` from the frame centred at `y` with permutation `1` to the
frame centred at `q` with permutation `π`: first express `x` relative to `y` under
`1`, then re-express that relative vector relative to `q` under `π`. -/
def transport {d : ℕ} (y q : Fin d → Bool) (π : Equiv.Perm (Fin d)) (x : Fin d → Bool) :
    Fin d → Bool := hframe q π (hframe y 1 x)

/-- The source origin is transported to the target origin: `transport y q π` sends
`y` to `q`. -/
private theorem transportOrigin {d : ℕ} (y q : Fin d → Bool) (π : Equiv.Perm (Fin d)) :
    transport y q π y = q := by
  funext l
  change xor (q l) (xor (y (π.symm l)) (y (π.symm l))) = q l
  cases q l <;> cases y (π.symm l) <;> rfl

/-- Transport commutes with flipping one coordinate: flipping coordinate `i` of `p`
before transporting gives the flip of coordinate `π i` of the transported `p`. -/
private theorem transportFlip {d : ℕ} (y q p : Fin d → Bool)
    (π : Equiv.Perm (Fin d)) (i : Fin d) :
    transport y q π (flipR p i) = flipR (transport y q π p) (π i) := by
  funext l
  change xor (q l) (xor (y (π.symm l))
      (xor (p (π.symm l)) (decide (π.symm l = i)))) =
    xor (xor (q l) (xor (y (π.symm l)) (p (π.symm l)))) (decide (l = π i))
  simp only [Equiv.symm_apply_eq]
  cases q l <;> cases y (π.symm l) <;> cases p (π.symm l) <;>
    cases decide (l = π i) <;> rfl

/-- Transport intertwines frame translations: translating `transport y q π p` by `z`
under `π` is the transport of `p` translated by `z` under `1`. -/
private theorem transportFrame {d : ℕ} (y q p : Fin d → Bool)
    (π : Equiv.Perm (Fin d)) (z : Fin d → Bool) :
    hframe (transport y q π p) π z = transport y q π (hframe p 1 z) := by
  funext l
  change xor (xor (q l) (xor (y (π.symm l)) (p (π.symm l)))) (z (π.symm l)) =
    xor (q l) (xor (y (π.symm l)) (xor (p (π.symm l)) (z (π.symm l))))
  cases q l <;> cases y (π.symm l) <;> cases p (π.symm l) <;>
    cases z (π.symm l) <;> rfl

/-- Transporting the three listed nodes `x₀`, `x₁`, `x₂` and the observer `p` by
`transport y q π` turns the view with frame `π` into the original view with
frame `1`. -/
private theorem transportView {d : ℕ} (y q x₀ x₁ x₂ p : Fin d → Bool)
    (π : Equiv.Perm (Fin d)) :
    hview .none ![transport y q π x₀, transport y q π x₁, transport y q π x₂]
      (transport y q π p) π = hview .none ![x₀, x₁, x₂] p 1 := by
  have hinj : Function.Injective (transport y q π) :=
    (Shared.Qnframeinj.qnFrameInj q π).comp (Shared.Qnframeinj.qnFrameInj y 1)
  funext z
  simp only [Shared.Qnpairview.viewNone, transportFrame, Shared.Qnvectorocc.qnVectorOcc,
    hinj.eq_iff]

/-- Round 2 of the P3 opening: the robot at `flipR y b` with frame `π`
(`π a = b`, `π b = f`, `π e = a`) moves to `flipR (flipR y a) b`, by the answer `hE`. -/
theorem qnStep2 {d : ℕ} (u : HRule) (y : Fin d → Bool) (a b e f : Fin d)
    (π : Equiv.Perm (Fin d)) (hπa : π a = b) (hπb : π b = f) (hπe : π e = a)
    (hE : u.move d (hview .none ![flipR y a, y, flipR y b] (flipR y a) 1) = some e) :
    flipR (flipR y a) b = hdest (flipR y b) π
      (u.move d (hview .none ![flipR y f, y, flipR y b] (flipR y b) π)) := by
  have hy : flipR (flipR y a) a = y := flipR_flipR y a
  have t₀ : transport (flipR y a) (flipR y b) π (flipR y a) = flipR y b :=
    transportOrigin _ _ _
  have t₁ : transport (flipR y a) (flipR y b) π y = y := by
    have h := transportFlip (flipR y a) (flipR y b) (flipR y a) π a
    rw [hy, t₀, hπa, flipR_flipR] at h
    exact h
  have t₂ : transport (flipR y a) (flipR y b) π (flipR y b) = flipR y f := by
    rw [transportFlip, t₁, hπb]
  have hv := transportView (flipR y a) (flipR y b) (flipR y a) y (flipR y b) (flipR y a) π
  rw [t₀, t₁, t₂] at hv
  have hv' : hview .none ![flipR y f, y, flipR y b] (flipR y b) π =
      hview .none ![flipR y b, y, flipR y f] (flipR y b) π :=
    viewOcc _ _ (fun x => by simp only [Shared.Qnvectorocc.qnVectorOcc]; tauto) _ _
  rw [hv', hv, hE, Shared.Qndestsome.qnDestSome, hπe, Shared.Qnflipcomm.qnFlipComm]

end MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Qnstep2

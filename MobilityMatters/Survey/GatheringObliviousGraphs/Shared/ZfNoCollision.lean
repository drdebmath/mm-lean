module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Helpers06
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.ZfInvariant
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.ZfSome

@[expose] public section

/-!
# Three robots on a hypercube, round robin: the no-collision step of the `zf` adversaries

Source: [Cicerone2025Gathering] Corollary 1 p.8 (shared helper of the `HypercubeUPath3EndOutHighCOutTFQStayROut…` rows).

| Source | Lean name | Status |
| --- | --- | --- |
| Corollary 1 p.8, safe-configuration step | `Shared.ZfNoCollision.no_collision` | PROVED (helper) |
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.Shared.ZfNoCollision

open MobilityMatters.Formalization
open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs
open MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Helpers06
open MobilityMatters.Survey.GatheringObliviousGraphs.Shared.ZfInvariant (Word Conf)

/-- Two nodes of the hypercube are adjacent. -/
def zfAdj {d : ℕ} (p q : Word d) : Prop :=
  ∃ i, q = flipR p i

/-- Two nodes of the hypercube are at distance two. -/
def zfTwo {d : ℕ} (p q : Word d) : Prop :=
  ∃ i j, i ≠ j ∧ q = flipR (flipR p i) j

/-- The occupied nodes form a three-node path. -/
def zfPath {d : ℕ} (c : Conf d) : Prop :=
  ∃ q : Word d, ∃ i j : Fin d, i ≠ j ∧
    ∀ x, (∃ r, c r = x) ↔ q = x ∨ flipR q i = x ∨ flipR q j = x

/-- The safety invariant of the adversary, relative to the proposition `T`. -/
def zfSafe {d : ℕ} (T : Prop) (c : Conf d) : Prop :=
  (c 0 = c 1 → c 0 ≠ c 2 ∧ ¬ zfAdj (c 0) (c 2)) ∧
  (c 0 = c 2 → c 0 ≠ c 1 ∧ ¬ zfAdj (c 0) (c 1)) ∧
  (c 1 = c 2 → c 0 ≠ c 1 ∧ ¬ zfAdj (c 0) (c 1) ∧ ¬ (T ∧ zfTwo (c 0) (c 1)))

/-- Adjacency is symmetric: if `h : zfAdj p q`, so `q = flipR p i` for some coordinate `i`, then `zfAdj q p`, using the same coordinate `i` in the other direction, since flipping coordinate `i` twice returns the original node. -/
theorem adj_symm {d : ℕ} {p q : Word d} (h : zfAdj p q) : zfAdj q p := by
  obtain ⟨i, rfl⟩ := h
  exact ⟨i, (flipR_flipR p i).symm⟩

/-- Distance two is symmetric: if `h : zfTwo p q`, so `q = flipR (flipR p i) j` for distinct coordinates `i` and `j`, then `zfTwo q p`, using the coordinates in the swapped order `j` then `i` and the symmetry of `i ≠ j`. -/
theorem two_symm {d : ℕ} {p q : Word d} (h : zfTwo p q) : zfTwo q p := by
  obtain ⟨i, j, hn, rfl⟩ := h
  exact ⟨j, i, hn.symm, by rw [flipR_flipR, flipR_flipR]⟩

/-- If the occupied nodes are exactly `p`, `q` and `r` (`ho`), with `p` and `r` both adjacent to `q` (`hp` and `hr`) and `p ≠ r` (`hne`), then `c` forms a three-node path (`zfPath c`) centred at `q`: the two adjacency witnesses give distinct coordinates, because equal coordinates would make `p` and `r` equal. -/
theorem path_of {d : ℕ} {c : Conf d} {p q r : Word d}
    (ho : ∀ x, (∃ i, c i = x) ↔ p = x ∨ q = x ∨ r = x)
    (hp : zfAdj q p) (hr : zfAdj q r) (hne : p ≠ r) : zfPath c := by
  obtain ⟨i, rfl⟩ := hp
  obtain ⟨j, rfl⟩ := hr
  refine ⟨q, i, j, fun he => hne (congrArg (flipR q) he), fun x => ?_⟩
  rw [ho]
  tauto

/-- A move by the rule `u` from configuration `c` under permutation `π` either leaves robot `0` at `c 0` or moves it to a node adjacent to `c 0`, i.e. `ZfInvariant.dest u c π = c 0 ∨ zfAdj (c 0) (ZfInvariant.dest u c π)`. -/
theorem motion {d : ℕ} (u : HRule) (c : Conf d) (π : Equiv.Perm (Fin d)) :
    ZfInvariant.dest u c π = c 0 ∨ zfAdj (c 0) (ZfInvariant.dest u c π) := by
  unfold ZfInvariant.dest
  cases u.move d (hview .none c (c 0) π) with
  | none => exact Or.inl rfl
  | some i =>
    exact Or.inr ⟨π i,
      MobilityMatters.Survey.GatheringObliviousGraphs.Shared.ZfSome.zf_some _ _ _⟩

/-- If the robot at `c 0` cannot reach the third node `c 2` when `T` and the dangerous
configuration hold, the next configuration stays safe (no collision, no three-node path). -/
theorem no_collision {d : ℕ} (u : HRule) (c : Conf d)
    (π : Equiv.Perm (Fin d)) (h₁ : c 0 ≠ c 1) (h₂ : c 0 ≠ c 2) (h₃ : c 1 ≠ c 2)
    (hp : ¬ zfPath c) :
    ∀ T : Prop, (T → zfTwo (c 2) (c 1) → zfAdj (c 2) (c 0) → ZfInvariant.dest u c π ≠ c 2) →
      zfSafe T (ZfInvariant.next u c π) := by
  intro T havoid
  show (c 1 = c 2 → c 1 ≠ ZfInvariant.dest u c π ∧ ¬ zfAdj (c 1) (ZfInvariant.dest u c π)) ∧
      (c 1 = ZfInvariant.dest u c π → c 1 ≠ c 2 ∧ ¬ zfAdj (c 1) (c 2)) ∧
      (c 2 = ZfInvariant.dest u c π → c 1 ≠ c 2 ∧ ¬ zfAdj (c 1) (c 2) ∧ ¬ (T ∧ zfTwo (c 1) (c 2)))
  have ha (i : Fin 3) (hn : c 0 ≠ c i) (he : c i = ZfInvariant.dest u c π) : zfAdj (c 0) (c i) := by
    rcases motion u c π with hs | hm
    · exact (hn (hs.symm.trans he.symm)).elim
    · exact he.symm ▸ hm
  refine ⟨fun hn => (h₃ hn).elim, ?_, ?_⟩
  · intro he
    refine ⟨h₃, fun hj => hp ?_⟩
    exact path_of (fun x => exists_fin3_eq_iff c x) (adj_symm (ha 1 h₁ he)) hj h₂
  · intro he
    have hh := adj_symm (ha 2 h₂ he)
    refine ⟨h₃, fun hj => hp ?_, ?_⟩
    · refine path_of (p := c 0) (q := c 2) (r := c 1) (fun x => ?_) hh
        (adj_symm hj) h₁
      rw [exists_fin3_eq_iff]
      tauto
    · rintro ⟨hT, ht⟩
      exact havoid hT (two_symm ht) hh he.symm

end MobilityMatters.Survey.GatheringObliviousGraphs.Shared.ZfNoCollision

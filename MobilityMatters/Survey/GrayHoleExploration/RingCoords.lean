module

public import MobilityMatters.Assemble.GrayHole
public import MobilityMatters.Papers.Dieudonne2014Mischief

@[expose] public section

/-!
# Coordinates on an oriented ring for the gray-hole engine (hub task #6258)

Lemmas shared by the ring rows of `gray-hole-exploration`; the rows files do not import each other.

| Content | Lean name | Status |
|---|---|---|
| the node `z` steps clockwise from `H`, and its arithmetic | `nd`, `nd_n`, `nd_inj`, `nd_surj` | DEFINED, PROVED |
| ports 0 and 1 in coordinates | `move_fwd`, `move_bwd` | PROVED |
| oriented rings exist, are loop-free and connected | `ring_oriented`, `oriented_noLoops`, `oriented_connected` | PROVED |
| an instance of every size with three agents at one home | `inst` | DEFINED |
| liveness in a run: `alive_of_up`, `up_of_alive_succ`, `alive_mono` | same | PROVED |
| on an oriented ring an agent stays or moves to a neighbour | `pos_step` | PROVED |

No survey row is stated here.
-/

namespace MobilityMatters.Survey.GrayHoleExploration.RingCoords

open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Assemble.GrayHole

section Ring

variable {n D : ℕ} [NeZero n]

/-- The node `z` steps clockwise from the node `H`. -/
def nd (H z : ℕ) : Fin n := ⟨(H + z) % n, Nat.mod_lt _ (NeZero.pos n)⟩

/-- If `a` and `b` have the same remainder modulo `m`, with `a ≤ b` and `b < a + m`, then `a = b`: the difference `b - a` is a multiple of `m` lying in `[0, m)`, hence it is `0`. -/
theorem eq_of_mod {m a b : ℕ} (h : a % m = b % m) (hab : a ≤ b) (hb : b < a + m) : a = b := by
  have h1 : m ∣ b - a := (Nat.modEq_iff_dvd' hab).1 h
  have h2 := Nat.eq_zero_of_dvd_of_lt h1 (by omega)
  omega

/-- Adding a full turn of `n` steps to the offset `z` does not change the coordinate: `nd H (z + n)` is `nd H z` (as a `Fin n`). This uses only the section hypothesis `[NeZero n]`. -/
theorem nd_add_n (H z : ℕ) : (nd H (z + n) : Fin n) = nd H z := by
  apply Fin.ext
  show (H + (z + n)) % n = (H + z) % n
  rw [← Nat.add_assoc, Nat.add_mod_right]

/-- The coordinate `nd H` is injective on a window of length `n`: if `nd H a = nd H b` (as `Fin n`), `a ≤ b` and `b < a + n`, then `a = b`. The bounds keep `a` and `b` within one turn, so equality of residues forces equality of the offsets. -/
theorem nd_inj {H a b : ℕ} (h : (nd H a : Fin n) = nd H b) (hab : a ≤ b) (hb : b < a + n) :
    a = b := by
  have h1 : (H + a) % n = (H + b) % n := congrArg Fin.val h
  have := eq_of_mod h1 (by omega) (by omega)
  omega

/-- Every target `x : Fin n` is reached by `nd H` from some offset `z` in the window starting at `lo`: there is a `z` with `lo ≤ z`, `z < lo + n` and `nd H z = x`. -/
theorem nd_surj (H lo : ℕ) (x : Fin n) : ∃ z, lo ≤ z ∧ z < lo + n ∧ nd H z = x := by
  have hpos := NeZero.pos n
  have hr := Nat.mod_lt (H + lo) hpos
  refine ⟨lo + (x.val + (n - (H + lo) % n)) % n, by omega, ?_, ?_⟩
  · have := Nat.mod_lt (x.val + (n - (H + lo) % n)) hpos
    omega
  · apply Fin.ext
    show (H + (lo + (x.val + (n - (H + lo) % n)) % n)) % n = x.val
    rw [← Nat.add_assoc, Nat.add_mod_mod, ← Nat.mod_add_mod,
      show (H + lo) % n + (x.val + (n - (H + lo) % n)) = x.val + n by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt x.isLt]

/-- On an oriented ring `G` (`hr : OrientedRing G`), taking port `some 0` from the coordinate `nd H z` moves one step clockwise, to `nd H (z + 1)`; only the destination `(moveTo G (nd H z) e (some 0)).1` is stated, so the entry port `e` is irrelevant. Port `0` is valid since `hr` gives degree `2` at every node. -/
theorem move_fwd {G : PortGraph (Fin n) D} (hr : OrientedRing G) (H z : ℕ) (e : Option ℕ) :
    (moveTo G (nd H z) e (some 0)).1 = nd H (z + 1) := by
  obtain ⟨hdeg, hports⟩ := hr.2 (nd H z)
  have hp : 0 < G.degree (nd H z) := by omega
  unfold moveTo; dsimp only
  rw [dite_eq_left hp]
  apply Fin.ext
  refine ((hports _).1 rfl).trans ?_
  show ((H + z) % n + 1) % n = (H + (z + 1)) % n
  rw [Nat.mod_add_mod, Nat.add_assoc]

/-- On an oriented ring `G` (`hr : OrientedRing G`), taking port `some 1` from the coordinate `nd H (z + 1)` moves one step counterclockwise, back to `nd H z`; only the destination `(moveTo G (nd H (z + 1)) e (some 1)).1` is stated, so the entry port `e` is irrelevant. Port `1` is valid since `hr` gives degree `2` at every node. -/
theorem move_bwd {G : PortGraph (Fin n) D} (hr : OrientedRing G) (H z : ℕ) (e : Option ℕ) :
    (moveTo G (nd H (z + 1)) e (some 1)).1 = nd H z := by
  have hn := hr.1
  obtain ⟨hdeg, hports⟩ := hr.2 (nd H (z + 1))
  have hp : 1 < G.degree (nd H (z + 1)) := by omega
  unfold moveTo; dsimp only
  rw [dite_eq_left hp]
  apply Fin.ext
  refine ((hports _).2 rfl).trans ?_
  show ((H + (z + 1)) % n + (n - 1)) % n = (H + z) % n
  rw [Nat.mod_add_mod, show H + (z + 1) + (n - 1) = H + z + n by omega, Nat.add_mod_right]

/-- One full turn from the base `H` returns to the base: `nd H n = nd H 0`. This is `nd_add_n` at offset `0`. -/
theorem nd_n (H : ℕ) : (nd H n : Fin n) = nd H 0 := by
  have := nd_add_n (n := n) H 0
  rwa [Nat.zero_add] at this

end Ring

section Env

variable {n D k : ℕ} {G : PortGraph (Fin n) D}

theorem alive_of_up {E : Env n D k} {t : ℕ} {c : Config n k} {a : Fin k}
    (h : E.up t c a = true) : c.alive a = true := by
  simp only [Env.up, Bool.and_eq_true] at h
  exact h.1

theorem up_of_alive_succ {E : Env n D k} {t : ℕ} {c : Config n k} {a : Fin k}
    (h : (E.round t c).alive a = true) : E.up t c a = true := by
  simp only [Env.round, Bool.and_eq_true] at h
  exact h.1

/-- A destroyed agent stays destroyed. -/
theorem alive_mono {E : Env n D k} {c0 : Config n k} {a : Fin k} {s t : ℕ} (hst : s ≤ t)
    (h : (E.run c0 t).alive a = true) : (E.run c0 s).alive a = true := by
  induction t, hst using Nat.le_induction with
  | base => exact h
  | succ t _ ih => exact ih (alive_of_up (up_of_alive_succ h))

/-- On an oriented ring an agent stays or moves to one of the two neighbours. -/
theorem pos_step (hG : OrientedRing G) (E : Env n D k) (hE : E.G = G) (t : ℕ) (c : Config n k)
    (a : Fin k) : (E.round t c).pos a = c.pos a ∨
      ((E.round t c).pos a).val = ((c.pos a).val + 1) % n ∨
      ((E.round t c).pos a).val = ((c.pos a).val + (n - 1)) % n := by
  subst hE
  have key : ∀ (x : Fin n) (e q : Option ℕ), (moveTo E.G x e q).1 = x ∨
      ((moveTo E.G x e q).1).val = (x.val + 1) % n ∨
      ((moveTo E.G x e q).1).val = (x.val + (n - 1)) % n := by
    intro x e q
    obtain ⟨hdeg, hports⟩ := hG.2 x
    cases q with
    | none => exact .inl rfl
    | some p =>
      unfold moveTo
      by_cases hp : p < E.G.degree x
      · simp only [hp, dite_eq_left]
        have hp2 : p = 0 ∨ p = 1 := by omega
        rcases hp2 with h0 | h1
        · exact .inr (.inl ((hports _).1 h0))
        · exact .inr (.inr ((hports _).2 h1))
      · simp only [hp, dite_eq_right, not_false_eq_true]
        exact .inl trivial
  simp only [Env.round]
  split_ifs
  · exact key _ _ _
  · exact .inl rfl

end Env

open MobilityMatters.Papers.Dieudonne2014Mischief in
/-- The oriented ring `ring n hn` of `Dieudonne2014Mischief` is an `OrientedRing`: for `hn : 3 ≤ n`, every node has degree `2`, port `0` leads to `x + 1` and port `1` leads to `x - 1` (modulo `n`). -/
theorem ring_oriented {n : ℕ} [NeZero n] (hn : 3 ≤ n) : OrientedRing (ring n hn) := by
  have h1 : (1 : Fin n).val = 1 := by
    rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
  refine ⟨hn, fun y => ⟨rfl, fun p => ⟨fun hp => ?_, fun hp => ?_⟩⟩⟩
  · have : p = 0 := Fin.ext hp
    subst this
    show (y + 1).val = _
    rw [Fin.val_add, h1]
  · have : p = 1 := Fin.ext hp
    subst this
    show (y - 1).val = _
    rw [Fin.sub_def, h1]
    show (n - 1 + y.val) % n = _
    rw [Nat.add_comm]

/-- An oriented ring has no loops. -/
theorem oriented_noLoops {n D : ℕ} {G : PortGraph (Fin n) D} (hr : OrientedRing G) :
    MobilityMatters.Papers.BlackHoleModel.NoLoops G := by
  intro y p hp h
  have hn := hr.1
  have hy := y.isLt
  obtain ⟨hd, hports⟩ := hr.2 y
  have hv := congrArg Fin.val h
  have h01 : p.val = 0 ∨ p.val = 1 := by omega
  rcases h01 with h0 | h1
  · rw [(hports p).1 h0] at hv
    rcases mod_cases_two (a := y.val + 1) (m := n) (by omega) with ⟨_, h2⟩ | ⟨_, h2⟩ <;> omega
  · rw [(hports p).2 h1] at hv
    rcases mod_cases_two (a := y.val + (n - 1)) (m := n) (by omega) with ⟨_, h2⟩ | ⟨_, h2⟩ <;>
      omega

/-- An oriented ring is connected. -/
theorem oriented_connected {n D : ℕ} {G : PortGraph (Fin n) D} (hr : OrientedRing G) :
    PConnected G := by
  intro a b
  have hn := hr.1
  obtain ⟨g, h1, h2⟩ : ∃ g : Fin n, a ≠ g ∧ b ≠ g := by
    by_contra hc
    push Not at hc
    have c0 := hc ⟨0, by omega⟩
    have c1 := hc ⟨1, by omega⟩
    have c2 := hc ⟨2, by omega⟩
    simp only [Fin.ext_iff, ne_eq] at c0 c1 c2
    omega
  exact Relation.ReflTransGen.mono
    (r := fun a b => a ≠ g ∧ b ≠ g ∧ MobilityMatters.Papers.BlackHoleModel.Adj G a b)
    (fun _ _ h => h.2.2) _ _ (ring_reach hr h1 h2)

/-- The instance of size `n` with three agents at the home `0` and the hole `1`. -/
def inst (n : ℕ) [NeZero n] (hn : 3 ≤ n) : GHInst where
  n := n
  D := 2
  G := MobilityMatters.Papers.Dieudonne2014Mischief.ring n hn
  noLoops := oriented_noLoops (ring_oriented hn)
  connected := oriented_connected (ring_oriented hn)
  h := ⟨0, by omega⟩
  g := ⟨1, by omega⟩
  hole_ne_home := by simp [Fin.ext_iff]
  k := 3
  f := 0
  start _ := ⟨0, by omega⟩
  start_safe _ := by simp [Fin.ext_iff]

end MobilityMatters.Survey.GrayHoleExploration.RingCoords

module

public import MobilityMatters.Formalization.Bound.LeaderElectionAmoebots.StationaryChirality
public import MobilityMatters.Survey.LeaderElectionAmoebots.Lemmas.Rotate60
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Stationary leader election with chirality in `O(n²)` rounds (hub task #6296)

The row is stated over `BazziStationaryRuntime.upperModel`: stationary contracted particles on a
finite connected support (holes allowed), private clockwise frames, separate atomic reads and
owner-only writes, every fair schedule, time in activation epochs, and the goal `Bazzi.Goal` (the
final leaders are one orbit of a free rotation of maximal order `k`, so there are `k` of them).

| Source | Lean | Status |
| --- | --- | --- |
| [Bazzi2019Stationary], abstract, Table 1, §§5-6: election of `k` leaders, `k` the symmetry of the shape, in `O(n²)` rounds | `obligation_Bazzi2019Stationary_stationary_chirality_0` | PROVED (the result, by a different protocol) |
| the explicit bound `84 n² + 16` epochs, for every start, frame tuple and fair schedule | `elect_goal` | PROVED |
| §§4-5: the paper's own protocol (trees, string comparison, stretches) and its running time | - | NOT STATED |

**Declared deviation.**  The row asks for the existence of a program.  The witness `electProgram` is
not the protocol of the paper, which gives its time bound without proof; nothing here is a statement
about the paper's protocol.  The outcomes settle, but particles do not detect it, as in `Bazzi.Goal`.

## The protocol

1. `prog`: a synchroniser.  A synchronous anonymous automaton (`Net`) runs on the read/write runtime
   with round counters modulo three, two epochs per round (`prog_settles`).
2. `comp`: sequential composition without termination detection.  The second automaton is restarted
   (session counter modulo three) whenever the output of the first changes (`comp_plain`,
   `comp_flood`).
3. `roots`: six layers run in parallel, one per lattice direction taken as first axis.  In each,
   gossip finds the particles of maximal first coordinate, a decay field and a second gossip the
   one of maximal second coordinate.  Neighbouring values differ by at most one, so residues modulo
   three suffice.  Each layer gets exactly one root (`roots_settles`).
4. `wal`: six depth-first walks (`walk`) run in lockstep from the roots and their moves are flooded.
   The directions of lexicographically minimal move word survive.  Equal words give a rotation of
   the start (`pres_of_moves`) and conversely (`walks_equiv`), so the surviving roots are one orbit.
   If two surviving walks meet, the meeting node is the occupied centre and is the only leader
   (`orbit_final`).
-/

namespace MobilityMatters.Survey.LeaderElectionAmoebots.Rows.StationaryChiralityBazzi

open MobilityMatters.Matter MobilityMatters.Formalization
open MobilityMatters.Assemble.Matter.BazziStationaryRuntime
open MobilityMatters.Survey.LeaderElectionAmoebots.VariantGoals
open MobilityMatters.Survey.LeaderElectionAmoebots.Lemmas.Rotate60
open Classical

/-! ## 1. The graph of a start -/

/-- The occupied neighbour in global direction `d`. -/
noncomputable def nb (w : World) (v : Particle w) (d : ZMod 6) : Option (Particle w) :=
  if h : v.val + dirVec d ∈ w.support then some ⟨_, h⟩ else none

/-- `nb w v d = some u` holds if and only if the underlying position of `u` is the position of `v` shifted by `dirVec d`, namely `u.val = v.val + dirVec d`. -/
theorem nb_eq_some {w : World} {v u : Particle w} {d : ZMod 6} :
    nb w v d = some u ↔ u.val = v.val + dirVec d := by
  unfold nb
  split_ifs with h
  · rw [Option.some.injEq]
    exact ⟨fun e => by rw [← e], fun e => Subtype.ext e.symm⟩
  · exact ⟨fun e => (by cases e),
      fun e => absurd (by rw [← e]; exact u.property) h⟩

/-- If hypothesis `h` says that `nb w v d = some u`, then `u`'s occupied neighbour in the opposite direction `d + 3` is `v`: `nb w u (d + 3) = some v`. -/
theorem nb_symm {w : World} {v u : Particle w} {d : ZMod 6} (h : nb w v d = some u) :
    nb w u (d + 3) = some v := by
  rw [nb_eq_some] at h ⊢
  rw [h, dirVec_add_three]; abel

/-- A property that spreads over edges and holds somewhere holds everywhere. -/
theorem spread {w : World} (p : Particle w → Prop) (h0 : ∃ v, p v)
    (h : ∀ v d u, nb w v d = some u → p v → p u) : ∀ v, p v := by
  obtain ⟨a, ha⟩ := h0
  intro v
  have hr := w.connected.preconnected a v
  rw [SimpleGraph.reachable_iff_reflTransGen] at hr
  induction hr with
  | refl => exact ha
  | tail _ hadj ih =>
    obtain ⟨d, hd⟩ := hadj
    exact h _ d _ (nb_eq_some.2 hd) ih

/-- If `p` holds at `a` (`ha : p a`) but not at `b` (`hb : ¬ p b`), then some occupied edge crosses the boundary of `p`: there exist `v`, `d` and `u` with `nb w v d = some u`, `p v` and `¬ p u`. -/
theorem exists_edge {w : World} (p : Particle w → Prop) {a b : Particle w} (ha : p a)
    (hb : ¬ p b) : ∃ v d u, nb w v d = some u ∧ p v ∧ ¬ p u := by
  by_contra hc
  push Not at hc
  exact hb (spread p ⟨a, ha⟩ hc b)

/-- The number of particles. -/
def num (w : World) : ℕ := w.support.card

/-- For a world `w`, the number of particles `Fintype.card (Particle w)` equals `num w`, the cardinality of `w.support`. -/
theorem card_particle (w : World) : Fintype.card (Particle w) = num w := Fintype.card_coe _

/-- For a world `w`, `0 < num w`: the support `w.support` is nonempty (`w.nonempty`), so its cardinality `num w` is positive. -/
theorem num_pos (w : World) : 0 < num w := Finset.card_pos.2 w.nonempty

/-- A field that changes by at most one along edges varies by at most `n`. -/
theorem lip {w : World} (f : Particle w → ℤ)
    (h : ∀ v d u, nb w v d = some u → f u ≤ f v + 1) (u v : Particle w) :
    f u ≤ f v + num w := by
  have key : ∀ k : ℕ, (∀ x, f x ≤ f v + k) ∨
      k + 1 ≤ (Finset.univ.filter (fun x => f x ≤ f v + k)).card := by
    intro k
    induction k with
    | zero =>
      right
      exact Finset.card_pos.2 ⟨v, by simp⟩
    | succ k ih =>
      by_cases hall : ∀ x, f x ≤ f v + k
      · left; intro x; have := hall x; push_cast; omega
      · right
        rcases ih with ih | ih
        · exact absurd ih hall
        push Not at hall
        obtain ⟨b, hb⟩ := hall
        obtain ⟨x, d, y, hxy, hx, hy⟩ := exists_edge (fun x => f x ≤ f v + k)
          (a := v) (b := b) (by simp) (by simpa using hb)
        have hlt : (Finset.univ.filter (fun x => f x ≤ f v + k)).card <
            (Finset.univ.filter (fun x => f x ≤ f v + (k + 1 : ℕ))).card := by
          apply Finset.card_lt_card
          refine ⟨fun z hz => ?_, fun hs => hy ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
            push_cast; omega
          · have : y ∈ Finset.univ.filter (fun x => f x ≤ f v + (k + 1 : ℕ)) := by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              have := h x d y hxy
              push_cast; omega
            simpa using hs this
        omega
  rcases key (num w) with hk | hk
  · exact hk u
  · have := Finset.card_filter_le (Finset.univ : Finset (Particle w))
      (fun x => f x ≤ f v + (num w : ℕ))
    rw [Finset.card_univ, card_particle] at this
    omega

/-- A bounded potential that grows until a persistent property holds. -/
theorem pot (Φ : ℕ → ℤ) (B : ℕ) (P : ℕ → Prop) (hP : ∀ t, P t → P (t + 1))
    (hi : ∀ t, ¬ P t → Φ t + 1 ≤ Φ (t + 1)) (hb : ∀ t, Φ t ≤ Φ 0 + B) :
    ∀ t, B + 1 ≤ t → P t := by
  intro t ht
  by_contra hn
  have hno : ∀ s, s ≤ t → ¬ P s := by
    intro s hs hp
    exact hn (Nat.le_induction hp (fun m _ hm => hP m hm) t hs)
  have hg : ∀ s, s ≤ t → Φ 0 + s ≤ Φ s := by
    intro s
    induction s with
    | zero => intro _; simp
    | succ s ih =>
      intro hs
      have h1 := ih (by omega)
      have h2 := hi s (hno s (by omega))
      push_cast; omega
  have h1 := hg t le_rfl
  have h2 := hb t
  omega

/-- **Max-gossip with unit steps.**  A field with unit differences along edges, in which a particle
increases by one when some neighbour is larger, becomes constant after `n² + 1` rounds. -/
theorem gossip {w : World} (G : ℕ → Particle w → ℤ)
    (h0 : ∀ v d u, nb w v d = some u → G 0 u ≤ G 0 v + 1)
    (hs : ∀ t v, G (t + 1) v =
      if ∃ d u, nb w v d = some u ∧ G t u = G t v + 1 then G t v + 1 else G t v)
    (M : ℤ) (hM : ∀ v, G 0 v ≤ M) (a : Particle w) (ha : G 0 a = M) :
    (∀ t v d u, nb w v d = some u → G t u ≤ G t v + 1) ∧ (∀ t v, G t v ≤ M) ∧
      (∀ t v, G t v ≤ G (t + 1) v) ∧ (∀ t, num w * num w + 1 ≤ t → ∀ v, G t v = M) := by
  have hmono : ∀ t v, G t v ≤ G (t + 1) v := by
    intro t v; rw [hs]; split_ifs <;> omega
  have hlip : ∀ t v d u, nb w v d = some u → G t u ≤ G t v + 1 := by
    intro t
    induction t with
    | zero => exact h0
    | succ t ih =>
      intro v d u huv
      have h1 := ih v d u huv
      have h2 := hmono t v
      have h3 : G (t + 1) u ≤ G t u + 1 := by rw [hs]; split_ifs <;> omega
      by_cases he : G t u = G t v + 1
      · have : G (t + 1) v = G t v + 1 := by rw [hs, ite_eq_left ⟨d, u, huv, he⟩]
        omega
      · omega
  have hle : ∀ t v, G t v ≤ M := by
    intro t
    induction t with
    | zero => exact hM
    | succ t ih =>
      intro v
      rw [hs]
      split_ifs with h
      · obtain ⟨d, u, -, hu⟩ := h
        have := ih u; omega
      · exact ih v
  have hmono0 : ∀ t v, G 0 v ≤ G t v := by
    intro t v
    induction t with
    | zero => exact le_rfl
    | succ t ih => exact ih.trans (hmono t v)
  refine ⟨hlip, hle, hmono, ?_⟩
  apply pot (fun t => ∑ v, G t v) (num w * num w) (fun t => ∀ v, G t v = M)
  · intro t h v
    exact le_antisymm (hle _ v) (by rw [← h v]; exact hmono t v)
  · intro t hn
    push Not at hn
    obtain ⟨b, hb⟩ := hn
    have haM : G t a = M := le_antisymm (hle t a) (by rw [← ha]; exact hmono0 t a)
    obtain ⟨x, d, y, hxy, hx, hy⟩ := exists_edge (fun x => G t x = M) haM hb
    have h1 := hlip t y (d + 3) x (nb_symm hxy)
    have h2 := hle t y
    have hyy : G (t + 1) y = G t y + 1 := by
      rw [hs, ite_eq_left ⟨d + 3, x, nb_symm hxy, by omega⟩]
    have : ∑ v, G t v < ∑ v, G (t + 1) v :=
      Finset.sum_lt_sum (fun v _ => hmono t v) ⟨y, Finset.mem_univ _, by omega⟩
    exact this
  · intro t
    have h1 : ∑ v, G t v ≤ ∑ v, (G 0 v + num w) :=
      Finset.sum_le_sum (fun v _ => by
        have := lip (G 0) h0 a v
        have := hle t v
        omega)
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, card_particle] at h1
    simpa using h1

/-- **Decay.**  Particles outside `Y` with no larger neighbour decrease by one; after `2 n² + 1`
rounds every particle outside `Y` has a larger neighbour. -/
theorem decay {w : World} (F : ℕ → Particle w → ℤ) (Y : Particle w → Prop)
    (y0 : Particle w) (hy0 : Y y0)
    (h0 : ∀ v d u, nb w v d = some u → F 0 u ≤ F 0 v + 1)
    (hs : ∀ t v, F (t + 1) v =
      if ¬ Y v ∧ ¬ ∃ d u, nb w v d = some u ∧ F t u = F t v + 1 then F t v - 1 else F t v) :
    (∀ t v d u, nb w v d = some u → F t u ≤ F t v + 1) ∧ (∀ t v, Y v → F t v = F 0 v) ∧
      (∀ t, 2 * (num w * num w) + 1 ≤ t →
        (∀ v, ¬ Y v → ∃ d u, nb w v d = some u ∧ F t u = F t v + 1)) := by
  have hmono : ∀ t v, F (t + 1) v ≤ F t v := by
    intro t v; rw [hs]; split_ifs <;> omega
  have hlip : ∀ t v d u, nb w v d = some u → F t u ≤ F t v + 1 := by
    intro t
    induction t with
    | zero => exact h0
    | succ t ih =>
      intro v d u huv
      have h1 := ih v d u huv
      have h2 := hmono t u
      by_cases he : F t u = F t v + 1
      · have : F (t + 1) v = F t v := by
          rw [hs, ite_eq_right]; rintro ⟨-, h⟩; exact h ⟨d, u, huv, he⟩
        omega
      · have : F t v - 1 ≤ F (t + 1) v := by rw [hs]; split_ifs <;> omega
        omega
  have hY : ∀ t v, Y v → F t v = F 0 v := by
    intro t v hv
    induction t with
    | zero => rfl
    | succ t ih => rw [hs, ite_eq_right (fun h => h.1 hv), ih]
  refine ⟨hlip, hY, ?_⟩
  have hfix : ∀ t, (∀ v, ¬ Y v → ∃ d u, nb w v d = some u ∧ F t u = F t v + 1) →
      F (t + 1) = F t := by
    intro t h
    funext v
    rw [hs, ite_eq_right]; rintro ⟨h1, h2⟩; exact h2 (h v h1)
  apply pot (fun t => - ∑ v, F t v) (2 * (num w * num w))
    (fun t => ∀ v, ¬ Y v → ∃ d u, nb w v d = some u ∧ F t u = F t v + 1)
  · intro t h
    rw [hfix t h]; exact h
  · intro t hn
    push Not at hn
    obtain ⟨b, hb, hb2⟩ := hn
    have hyy : F (t + 1) b = F t b - 1 := by
      rw [hs, ite_eq_left ⟨hb, fun ⟨d, u, h1, h2⟩ => hb2 d u h1 h2⟩]
    have : ∑ v, F (t + 1) v < ∑ v, F t v :=
      Finset.sum_lt_sum (fun v _ => hmono t v) ⟨b, Finset.mem_univ _, by omega⟩
    omega
  · intro t
    have h1 : ∑ v, F 0 v ≤ ∑ v, (F t v + 2 * num w) :=
      Finset.sum_le_sum (fun v _ => by
        have h1 := lip (F 0) h0 v y0
        have h2 := lip (F t) (hlip t) y0 v
        have := hY t y0 hy0
        omega)
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, card_particle] at h1
    have h2 : ∑ v, F 0 v ≤ ∑ v, F t v + 2 * (num w * num w) := by
      refine h1.trans (le_of_eq ?_); simp; ring
    push_cast; omega

/-! ## 2. Synchronous automata -/

/-- Rotation of a direction-indexed family. -/
def sh {X : Type} (r : ZMod 6) (f : ZMod 6 → X) : ZMod 6 → X := fun d => f (r + d)

/-- Rotating a direction-indexed family `f` by `b` and then by `a` is the same as rotating it once by `a + b`: `sh a (sh b f) = sh (a + b) f`. -/
theorem sh_sh {X : Type} (a b : ZMod 6) (f : ZMod 6 → X) : sh a (sh b f) = sh (a + b) f := by
  funext d; simp only [sh]; congr 1; ring

/-- An anonymous synchronous finite automaton on the particles, written in a common frame; `tw r`
rewrites a state for a frame rotated by `r`, and the automaton commutes with it. -/
structure Net (O : Type) where
  σ : Type
  fin : Finite σ
  tw : ZMod 6 → σ → σ
  init : σ
  step : σ → (ZMod 6 → Option σ) → σ
  out : σ → ZMod 6 → O
  tw_tw : ∀ a b s, tw a (tw b s) = tw (a + b) s
  init_tw : ∀ r, tw r init = init
  step_tw : ∀ r s N, step (tw r s) (fun d => (N (r + d)).map (tw r)) = tw r (step s N)
  out_tw : ∀ r s d, out (tw r s) d = out s (r + d)

/-- The synchronous run. -/
noncomputable def Net.run {O : Type} (A : Net O) (w : World) : ℕ → Particle w → A.σ
  | 0 => fun _ => A.init
  | t + 1 => fun v => A.step (Net.run A w t v) (fun d => (nb w v d).map (Net.run A w t))

/-- A synchronous automaton with six flooded channels.  The state is one `X` per direction; the
rule of each direction sees everything relative to that direction. -/
structure BNet (I O : Type) where
  X : Type
  Sym : Type
  finX : Finite X
  finS : Finite Sym
  q0 : Sym
  init : I → X
  emit : (ZMod 6 → X) → Option Sym
  step : (ZMod 6 → X) → (ZMod 6 → Option (ZMod 6 → X)) → (ZMod 6 → Sym) → X
  out : (ZMod 6 → X) → O

namespace BNet
variable {I O : Type} (B : BNet I O)

/-- The next direction-indexed state of `B` from current state `s`, neighbour states `N` and flooded symbols `y`: at each direction `δ`, it applies `B.step` to `sh δ s`, to the neighbour states reindexed by `δ + e` and rotated by `δ`, and to `sh δ y`. -/
def app (s : ZMod 6 → B.X) (N : ZMod 6 → Option (ZMod 6 → B.X)) (y : ZMod 6 → B.Sym) :
    ZMod 6 → B.X :=
  fun δ => B.step (sh δ s) (fun e => (N (δ + e)).map (sh δ)) (sh δ y)

/-- The initial direction-indexed state of `B` from input `i`: at each direction `δ`, it is `B.init (i δ)`. -/
def ini (i : ZMod 6 → I) : ZMod 6 → B.X := fun δ => B.init (i δ)
/-- The symbol emitted by `B` from direction-indexed state `s`: at each direction `δ`, it is `B.emit (sh δ s)`. -/
def em (s : ZMod 6 → B.X) : ZMod 6 → Option B.Sym := fun δ => B.emit (sh δ s)
/-- The output of `B` from direction-indexed state `s`: at each direction `δ`, it is `B.out (sh δ s)`. -/
def ou (s : ZMod 6 → B.X) : ZMod 6 → O := fun δ => B.out (sh δ s)

/-- `B.app` commutes with rotation by `r`: applying `B.app` to the state `sh r s`, the neighbour states reindexed by `r + d` and rotated by `r`, and the symbols `sh r y` gives `sh r (B.app s N y)`. -/
theorem app_sh (r : ZMod 6) (s : ZMod 6 → B.X) (N : ZMod 6 → Option (ZMod 6 → B.X))
    (y : ZMod 6 → B.Sym) :
    B.app (sh r s) (fun d => (N (r + d)).map (sh r)) (sh r y) = sh r (B.app s N y) := by
  funext δ
  have h : ∀ {X : Type} (f : ZMod 6 → X), sh δ (sh r f) = sh (r + δ) f := by
    intro X f; rw [sh_sh, add_comm]
  show B.step _ _ _ = B.step _ _ _
  rw [h, h]
  congr 1
  funext e
  rw [Option.map_map, ← add_assoc]
  congr 1
  funext f
  exact h f

/-- `B.ini` commutes with rotation by `r`: `B.ini (sh r i) = sh r (B.ini i)`. -/
theorem ini_sh (r : ZMod 6) (i : ZMod 6 → I) : B.ini (sh r i) = sh r (B.ini i) := rfl

/-- If hypothesis `h` is not present, the statement is unconditional: emitting from the state `sh r s` rotated by `r` gives the emission from `s` rotated by `r`, i.e. `B.em (sh r s) = sh r (B.em s)`. -/
theorem em_sh (r : ZMod 6) (s : ZMod 6 → B.X) : B.em (sh r s) = sh r (B.em s) := by
  funext δ; show B.emit _ = B.emit _; rw [sh_sh, add_comm]

/-- Output commutes with rotation: the output of the state `sh r s` rotated by `r` is the output of `s` rotated by `r`, i.e. `B.ou (sh r s) = sh r (B.ou s)`. -/
theorem ou_sh (r : ZMod 6) (s : ZMod 6 → B.X) : B.ou (sh r s) = sh r (B.ou s) := by
  funext δ; show B.out _ = B.out _; rw [sh_sh, add_comm]

/-- A run on the inputs `i` in which `y j` are the symbols flooded in round `j`. -/
structure Run (w : World) (i : Particle w → ZMod 6 → I)
    (s : ℕ → Particle w → ZMod 6 → B.X) (y : ℕ → ZMod 6 → B.Sym) : Prop where
  start : ∀ v, s 0 v = B.ini (i v)
  next : ∀ j v, s (j + 1) v = B.app (s j v) (fun d => (nb w v d).map (s j)) (y j)
  some : ∀ j δ, ∃ v, B.em (s j v) δ = some (y j δ)
  uniq : ∀ j δ v q, B.em (s j v) δ = Option.some q → q = y j δ

/-- Every particle emits on every channel: no waiting. -/
def Plain : Prop := ∀ s, (B.emit s).isSome

end BNet

/-- A choice that depends only on the predicate. -/
noncomputable def pickO {X : Type} (Q : X → Prop) : Option X :=
  if h : ∃ q, Q q then some h.choose else none

/-- If hypothesis `h` says `pickO Q = some q`, then the chosen value satisfies the predicate: `Q q`. -/
theorem pickO_some {X : Type} {Q : X → Prop} {q : X} (h : pickO Q = some q) : Q q := by
  unfold pickO at h
  split_ifs at h with h1
  rw [← Option.some.inj h]; exact h1.choose_spec

/-- If hypothesis `h` says some value satisfies `Q`, then `pickO Q` is `some` of a chosen such value: `(pickO Q).isSome`. -/
theorem pickO_isSome {X : Type} {Q : X → Prop} (h : ∃ q, Q q) : (pickO Q).isSome := by
  unfold pickO; rw [dite_eq_left h]; rfl

/-- If hypothesis `h` says `pickO Q = none`, then no value satisfies `Q`: `¬ ∃ q, Q q`. -/
theorem pickO_none {X : Type} {Q : X → Prop} (h : pickO Q = none) : ¬ ∃ q, Q q := by
  intro h1; have := pickO_isSome h1; rw [h] at this; cases this

/-! ## 3. Restartable sequential composition -/

section Comp
variable {I O : Type} (A : Net I) (B : BNet I O)

/-- State of the composition: the first automaton, the session (mod 3), the round of the second
automaton in the session (mod 3), its current and previous states and the symbols heard. -/
@[ext] structure CS where
  a : A.σ
  k : ZMod 3
  j : ZMod 3
  cur : ZMod 6 → B.X
  prev : ZMod 6 → B.X
  known : ZMod 6 → Option B.Sym

variable {A B}

namespace CS

/-- Rotate a composition state by `r`: the `A`-state `s.a` is rotated by `A.tw r`, the session `s.k` and round `s.j` are unchanged, and `s.cur`, `s.prev` and `s.known` are rotated by `sh r`. -/
def tw (r : ZMod 6) (s : CS A B) : CS A B :=
  ⟨A.tw r s.a, s.k, s.j, sh r s.cur, sh r s.prev, sh r s.known⟩

/-- Start a new session `k` of the second automaton from the `A`-state `a`: round `j` is `0`, the current and previous `B`-states are both `B.ini (A.out a)`, and the known symbols are `B.em (B.ini (A.out a))`. -/
def fresh (a : A.σ) (k : ZMod 3) : CS A B :=
  ⟨a, k, 0, B.ini (A.out a), B.ini (A.out a), B.em (B.ini (A.out a))⟩

/-- The next `A`-state from the current composition state `s` and neighbour view `N`: `A.step` applied to `s.a` and, in each direction `d`, the `a`-component of the neighbour state `N d` when present. -/
def nextA (s : CS A B) (N : ZMod 6 → Option (CS A B)) : A.σ :=
  A.step s.a (fun d => (N d).map CS.a)

/-- Restart: a neighbour is in the next session, or the input changed. -/
def Trig (s : CS A B) (N : ZMod 6 → Option (CS A B)) : Prop :=
  (∃ d u, N d = some u ∧ u.k = s.k + 1) ∨ A.out (s.nextA N) ≠ A.out s.a

/-- `Full s` means every channel of `s` has a known symbol: for all `δ`, `(s.known δ).isSome`. -/
def Full (s : CS A B) : Prop := ∀ δ, (s.known δ).isSome

/-- Advance: all symbols are known here and at all neighbours of the same round. -/
def Go (s : CS A B) (N : ZMod 6 → Option (CS A B)) : Prop :=
  s.Full ∧ ∀ d u, N d = some u → u.k = s.k ∧ (u.j = s.j + 1 ∨ (u.j = s.j ∧ u.Full))

/-- Hear symbols from neighbours in direction `δ`: keep `s.known δ` when it is already `some`; otherwise choose, with `pickO`, a symbol `q` known in direction `δ` by some neighbour `u` in direction `d` with the same session and round, `u.k = s.k` and `u.j = s.j`. -/
noncomputable def hear (s : CS A B) (N : ZMod 6 → Option (CS A B)) : ZMod 6 → Option B.Sym :=
  fun δ => if (s.known δ).isSome then s.known δ else
    pickO (fun q => ∃ d u, N d = some u ∧ (u.k = s.k ∧ u.j = s.j ∧ u.known δ = some q))

/-- Advance the second automaton one step: `B.app` applied to `s.cur`, to each neighbour's `cur` when its round `u.j` equals `s.j` and its `prev` otherwise, and to the known symbols, defaulting an unknown symbol to `B.q0`. -/
noncomputable def adv (s : CS A B) (N : ZMod 6 → Option (CS A B)) : ZMod 6 → B.X :=
  B.app s.cur (fun d => (N d).map (fun u => if u.j = s.j then u.cur else u.prev))
    (fun δ => (s.known δ).getD B.q0)

/-- One step of the composition from state `s` and neighbour view `N`. If `s.Trig N`, restart with `fresh (s.nextA N) (s.k + 1)`. Else, if `s.Go N`, advance: the `A`-state becomes `s.nextA N`, the session `s.k` is kept, the round becomes `s.j + 1`, the current `B`-state becomes `s.adv N`, the previous becomes `s.cur`, and the known symbols become `B.em (s.adv N)`. Otherwise keep `s.cur` and `s.prev`, advance the `A`-state to `s.nextA N`, and update the known symbols with `s.hear N`. -/
noncomputable def step (s : CS A B) (N : ZMod 6 → Option (CS A B)) : CS A B :=
  if s.Trig N then fresh (s.nextA N) (s.k + 1)
  else if s.Go N then ⟨s.nextA N, s.k, s.j + 1, s.adv N, s.cur, B.em (s.adv N)⟩
  else ⟨s.nextA N, s.k, s.j, s.cur, s.prev, s.hear N⟩

variable (r : ZMod 6) (s : CS A B) (N : ZMod 6 → Option (CS A B))

/-- The neighbour view in the frame rotated by `r`: in direction `d` it looks at `N (r + d)` and,
 when that neighbour state is present, rotates it by `tw r`. There are no hypotheses. -/
def viewTw : ZMod 6 → Option (CS A B) := fun d => (N (r + d)).map (tw r)

/-- Existence over the rotated view `viewTw r N` is existence over `N` with the state rotated by
 `tw r`: some direction `d` of the rotated view carries a state `u` satisfying `P` if and only if
 some direction `d` of `N` carries a state `u` with `P (tw r u)`. There are no hypotheses. -/
theorem ex_tw (P : CS A B → Prop) :
    (∃ d u, viewTw r N d = some u ∧ P u) ↔ ∃ d u, N d = some u ∧ P (tw r u) := by
  constructor
  · rintro ⟨d, u, h, hp⟩
    obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 h
    exact ⟨_, x, hx, hp⟩
  · rintro ⟨d, u, h, hp⟩
    refine ⟨d - r, tw r u, ?_, hp⟩
    show (N (r + (d - r))).map _ = _
    rw [add_sub_cancel, h]; rfl

/-- Universality over the rotated view `viewTw r N` is universality over `N` with the state rotated
 by `tw r`: every state `u` present in `viewTw r N` satisfies `P` if and only if every state `u`
 present in `N` satisfies `P (tw r u)`. There are no hypotheses. -/
theorem all_tw (P : CS A B → Prop) :
    (∀ d u, viewTw r N d = some u → P u) ↔ ∀ d u, N d = some u → P (tw r u) := by
  have := ex_tw r N (fun u => ¬ P u)
  constructor
  · intro h d u hu
    by_contra hc
    obtain ⟨d, u, h1, h2⟩ := this.2 ⟨d, u, hu, hc⟩
    exact h2 (h d u h1)
  · intro h d u hu
    by_contra hc
    obtain ⟨d, u, h1, h2⟩ := this.1 ⟨d, u, hu, hc⟩
    exact h2 (h d u h1)

/-- The output of the `A`-state rotated by `A.tw r` is the output of the original state `a`
 rotated by `sh r`, i.e. `A.out (A.tw r a) = sh r (A.out a)`. There are no hypotheses. -/
theorem out_tw' (a : A.σ) : A.out (A.tw r a) = sh r (A.out a) := funext (A.out_tw r a)

/-- Rotation by `sh r` is injective on direction-indexed families: for `f g : ZMod 6 → X`,
 `sh r f = sh r g` if and only if `f = g`. There are no hypotheses. -/
theorem sh_inj {X : Type} (r : ZMod 6) {f g : ZMod 6 → X} : sh r f = sh r g ↔ f = g := by
  constructor
  · intro h
    funext d
    have := congrFun h (d - r)
    simpa [sh] using this
  · rintro rfl; rfl

/-- The next `A`-state commutes with rotation: the `nextA` of the rotated state `tw r s` seen
 through the rotated view `viewTw r N` is `A.tw r` applied to `s.nextA N`. There are no hypotheses. -/
theorem nextA_tw : (tw r s).nextA (viewTw r N) = A.tw r (s.nextA N) := by
  unfold nextA
  rw [← A.step_tw]
  congr 1
  funext d
  simp only [viewTw, Option.map_map]
  rfl

/-- Restart is rotation-invariant: `tw r s` triggers on the rotated view `viewTw r N` if and only
 if `s` triggers on `N`, using `Trig`'s two clauses (a neighbour in the next session `s.k + 1`, or
 a change of `A.out` after `nextA`). There are no hypotheses. -/
theorem trig_tw : (tw r s).Trig (viewTw r N) ↔ s.Trig N := by
  unfold Trig
  rw [ex_tw r N (fun u => u.k = (tw r s).k + 1), nextA_tw]
  have h : (tw r s).a = A.tw r s.a := rfl
  rw [h, out_tw', out_tw', Ne, sh_inj]
  exact Iff.rfl

/-- Fullness is rotation-invariant: `tw r s` has every channel of its `known` family present
 (`Full`) if and only if `s` does. There are no hypotheses. -/
theorem full_tw : (tw r s).Full ↔ s.Full := by
  constructor
  · intro h δ
    have := h (δ - r)
    simpa [tw, sh] using this
  · intro h δ; exact h _

/-- Advancing is rotation-invariant: `tw r s` satisfies `Go` on the rotated view `viewTw r N`
 (it is `Full`, and every neighbour has the same session `s.k` with round `s.j + 1` or round `s.j`
 and `Full`) if and only if `s` satisfies `Go` on `N`. There are no hypotheses. -/
theorem go_tw : (tw r s).Go (viewTw r N) ↔ s.Go N := by
  unfold Go
  rw [all_tw r N (fun u => u.k = (tw r s).k ∧ (u.j = (tw r s).j + 1 ∨ (u.j = (tw r s).j ∧ u.Full))),
    full_tw]
  simp only [full_tw]
  exact Iff.rfl

/-- Hearing commutes with rotation: the symbols heard by the rotated state `tw r s` through the
 rotated view `viewTw r N` are the symbols heard by `s` from `N`, rotated by `sh r`. There are no
 hypotheses. -/
theorem hear_tw : (tw r s).hear (viewTw r N) = sh r (s.hear N) := by
  funext δ
  show (if _ then _ else _) = (if _ then _ else _)
  have : (fun q => ∃ d u, viewTw r N d = some u ∧
      (u.k = (tw r s).k ∧ u.j = (tw r s).j ∧ u.known δ = some q)) =
      (fun q => ∃ d u, N d = some u ∧ (u.k = s.k ∧ u.j = s.j ∧ u.known (r + δ) = some q)) := by
    funext q
    exact propext (ex_tw r N (fun u => u.k = (tw r s).k ∧ u.j = (tw r s).j ∧ u.known δ = some q))
  rw [this]
  rfl

/-- Advancing the second automaton commutes with rotation: `adv` of the rotated state `tw r s`
 through the rotated view `viewTw r N` is `sh r` applied to `s.adv N`. There are no hypotheses. -/
theorem adv_tw : (tw r s).adv (viewTw r N) = sh r (s.adv N) := by
  unfold adv
  rw [← B.app_sh]
  have : (fun d => (viewTw r N d).map (fun u => if u.j = (tw r s).j then u.cur else u.prev)) =
      (fun d => ((N (r + d)).map (fun u => if u.j = s.j then u.cur else u.prev)).map (sh r)) := by
    funext d
    simp only [viewTw, Option.map_map]
    congr 1
    funext u
    show (if u.j = s.j then sh r u.cur else sh r u.prev) =
      sh r (if u.j = s.j then u.cur else u.prev)
    split_ifs <;> rfl
  rw [this]
  rfl

/-- One step of the composition commutes with rotation: stepping the rotated state `tw r s`
 through the rotated view `viewTw r N` gives `tw r` applied to the step of `s` from `N`, in the
 restart (`Trig`), advance (`Go`) and otherwise cases of `step`. There are no hypotheses. -/
theorem step_tw : (tw r s).step (viewTw r N) = tw r (s.step N) := by
  unfold step
  by_cases h1 : s.Trig N
  · rw [ite_eq_left h1, ite_eq_left ((trig_tw r s N).2 h1), nextA_tw]
    unfold fresh tw
    simp only [out_tw', B.ini_sh, B.em_sh]
  · rw [ite_eq_right h1, ite_eq_right (fun h => h1 ((trig_tw r s N).1 h))]
    by_cases h2 : s.Go N
    · rw [ite_eq_left h2, ite_eq_left ((go_tw r s N).2 h2), nextA_tw, adv_tw, B.em_sh]
      rfl
    · rw [ite_eq_right h2, ite_eq_right (fun h => h2 ((go_tw r s N).1 h)), nextA_tw, hear_tw]
      rfl

end CS

/-- **The composition** `A ; B`: `B` is restarted whenever the output of `A` changes. -/
noncomputable def comp (A : Net I) (B : BNet I O) : Net O where
  σ := CS A B
  fin := by
    have := A.fin; have := B.finX; have := B.finS
    apply Finite.of_injective
      (fun s : CS A B => (s.a, s.k, s.j, s.cur, s.prev, s.known))
    intro s t h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
    exact CS.ext h1 h2 h3 h4 h5 h6
  tw := CS.tw
  init := CS.fresh A.init 0
  step := CS.step
  out s := B.ou s.cur
  tw_tw a b s := by unfold CS.tw; simp only [A.tw_tw, sh_sh]
  init_tw r := by
    unfold CS.tw CS.fresh
    simp only [← B.ini_sh, ← B.em_sh, ← CS.out_tw', A.init_tw]
  step_tw r s N := CS.step_tw r s N
  out_tw r s d := by
    show B.ou (sh r s.cur) d = _
    rw [B.ou_sh]; rfl

end Comp

/-- Counters modulo three separate neighbouring rounds. -/
theorem z3 {a b : ℕ} (h1 : a ≤ b + 1) (h2 : b ≤ a + 1) :
    ((a : ZMod 3) = (b : ZMod 3) + 1 ↔ a = b + 1) ∧ ((a : ZMod 3) = (b : ZMod 3) ↔ a = b) := by
  have d1 : ∀ x : ZMod 3, x ≠ x + 1 := by decide
  have d2 : ∀ x : ZMod 3, x ≠ x + 1 + 1 := by decide
  rcases (by omega : a = b ∨ a = b + 1 ∨ b = a + 1) with rfl | rfl | rfl
  · exact ⟨⟨fun h => absurd h (d1 _), fun h => by omega⟩, by simp⟩
  · push_cast
    exact ⟨by simp, ⟨fun h => absurd h.symm (d1 _), fun h => by omega⟩⟩
  · push_cast
    exact ⟨⟨fun h => absurd h (d2 _), fun h => by omega⟩,
      ⟨fun h => absurd h (d1 _), fun h => by omega⟩⟩

section CompRun
variable {I O : Type} (A : Net I) (B : BNet I O) (w : World)

/-- The synchronous run of the composition of `A` and `B` on the world `w`, as states `CS A B`. At time `0` every particle is in the state `CS.fresh A.init 0`; at time `t + 1` particle `v` applies `CS.step` to its state `crun t v` and to the states at time `t` of its occupied neighbours `nb w v d`. -/
noncomputable def crun : ℕ → Particle w → CS A B
  | 0 => fun _ => CS.fresh A.init 0
  | t + 1 => fun v => (crun t v).step (fun d => (nb w v d).map (crun t))

/-- The run of the automaton `comp A B` on `w` is `crun`: for every time `t`, `(comp A B).run w t = crun A B w t`. -/
theorem comp_run (t : ℕ) : (comp A B).run w t = crun A B w t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    funext v
    show (comp A B).step ((comp A B).run w t v) _ = _
    rw [ih]; rfl

/-- The neighbour view of particle `v` at time `t`: in direction `d` it is the state `crun A B w t u` of the occupied neighbour `u` given by `nb w v d`, and `none` if there is no such neighbour. -/
noncomputable def vw (t : ℕ) (v : Particle w) : ZMod 6 → Option (CS A B) :=
  fun d => (nb w v d).map (crun A B w t)

variable {A B w}

/-- Every state present in the view `vw A B w t v` satisfies `P` if and only if `P (crun A B w t x)` holds for every occupied neighbour `x` of `v`, that is, whenever `nb w v d = some x`. -/
theorem all_vw {t : ℕ} {v : Particle w} {P : CS A B → Prop} :
    (∀ d u, vw A B w t v d = some u → P u) ↔
      ∀ d x, nb w v d = some x → P (crun A B w t x) := by
  constructor
  · intro h d x hx
    exact h d _ (by unfold vw; rw [hx]; rfl)
  · intro h d u hu
    obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 hu
    exact h d x hx

/-- Some state present in the view `vw A B w t v` satisfies `P` if and only if `P (crun A B w t x)` holds for some occupied neighbour `x` of `v`, that is, for some `d` and `x` with `nb w v d = some x`. -/
theorem ex_vw {t : ℕ} {v : Particle w} {P : CS A B → Prop} :
    (∃ d u, vw A B w t v d = some u ∧ P u) ↔
      ∃ d x, nb w v d = some x ∧ P (crun A B w t x) := by
  constructor
  · rintro ⟨d, u, hu, hp⟩
    obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 hu
    exact ⟨d, x, hx, hp⟩
  · rintro ⟨d, x, hx, hp⟩
    exact ⟨d, _, by unfold vw; rw [hx]; rfl, hp⟩

variable (A B w)

/-- The session number. -/
noncomputable def sK : ℕ → Particle w → ℕ
  | 0 => fun _ => 0
  | t + 1 => fun v => if (crun A B w t v).Trig (vw A B w t v) then sK t v + 1 else sK t v

/-- The round inside the session. -/
noncomputable def sJ : ℕ → Particle w → ℕ
  | 0 => fun _ => 0
  | t + 1 => fun v => if (crun A B w t v).Trig (vw A B w t v) then 0
      else if (crun A B w t v).Go (vw A B w t v) then sJ t v + 1 else sJ t v

/-- The `a`-component of the composed run is the run of `A` alone: `(crun A B w t v).a = A.run w t v` for every time `t` and particle `v`. Restarts of `B` do not affect `A`. -/
theorem crun_a (t : ℕ) (v : Particle w) : (crun A B w t v).a = A.run w t v := by
  induction t generalizing v with
  | zero => rfl
  | succ t ih =>
    have h : (crun A B w (t + 1) v).a = (crun A B w t v).nextA (vw A B w t v) := by
      show (CS.step _ _).a = _
      unfold CS.step
      split_ifs <;> rfl
    rw [h]
    unfold CS.nextA
    show _ = A.step _ _
    rw [ih]
    congr 1
    funext d
    unfold vw
    rw [Option.map_map]
    congr 1
    funext x
    exact ih x

/-- The next `A`-state that particle `v` computes at time `t` from its state and its view `vw A B w t v` is the state of `A` alone at time `t + 1`, namely `A.run w (t + 1) v`. -/
theorem nextA_run (t : ℕ) (v : Particle w) :
    (crun A B w t v).nextA (vw A B w t v) = A.run w (t + 1) v := by
  rw [← crun_a A B w (t + 1) v]
  show _ = (CS.step _ _).a
  unfold CS.step
  split_ifs <;> rfl

/-- The three possible steps of particle `v` from time `t` to `t + 1`, with the new values of `sK`, `sJ` and `crun`. In each case the new `A`-state is `A.run w (t + 1) v`.

* Restart: `Trig` holds. The session number `sK` grows by one, the round `sJ` becomes `0`, and the new state is `CS.fresh` in the session `k + 1`.
* Advance: `Trig` fails and `Go` holds. `sK` is unchanged, `sJ` grows by one, the current `B`-state becomes the one given by `adv`, the old `cur` becomes `prev`, and the known symbols are those emitted by the new current state.
* Wait: `Trig` and `Go` both fail. `sK`, `sJ`, `k`, `j`, `cur` and `prev` are unchanged, and the known symbols are updated by `hear`. -/
theorem cases3 (t : ℕ) (v : Particle w) :
    ((crun A B w t v).Trig (vw A B w t v) ∧ sK A B w (t + 1) v = sK A B w t v + 1 ∧
      sJ A B w (t + 1) v = 0 ∧
      crun A B w (t + 1) v = CS.fresh (A.run w (t + 1) v) ((crun A B w t v).k + 1)) ∨
    (¬ (crun A B w t v).Trig (vw A B w t v) ∧ (crun A B w t v).Go (vw A B w t v) ∧
      sK A B w (t + 1) v = sK A B w t v ∧ sJ A B w (t + 1) v = sJ A B w t v + 1 ∧
      crun A B w (t + 1) v = ⟨A.run w (t + 1) v, (crun A B w t v).k, (crun A B w t v).j + 1,
        (crun A B w t v).adv (vw A B w t v), (crun A B w t v).cur,
        B.em ((crun A B w t v).adv (vw A B w t v))⟩) ∨
    (¬ (crun A B w t v).Trig (vw A B w t v) ∧ ¬ (crun A B w t v).Go (vw A B w t v) ∧
      sK A B w (t + 1) v = sK A B w t v ∧ sJ A B w (t + 1) v = sJ A B w t v ∧
      crun A B w (t + 1) v = ⟨A.run w (t + 1) v, (crun A B w t v).k, (crun A B w t v).j,
        (crun A B w t v).cur, (crun A B w t v).prev,
        (crun A B w t v).hear (vw A B w t v)⟩) := by
  have e : crun A B w (t + 1) v = (crun A B w t v).step (vw A B w t v) := rfl
  rw [← nextA_run A B w t v, e]
  unfold CS.step
  by_cases h1 : (crun A B w t v).Trig (vw A B w t v)
  · left
    refine ⟨h1, ?_, ?_, ?_⟩
    · show (if _ then _ else _) = _; rw [ite_eq_left h1]
    · show (if _ then _ else _) = _; rw [ite_eq_left h1]
    · rw [ite_eq_left h1]
  · right
    by_cases h2 : (crun A B w t v).Go (vw A B w t v)
    · left
      refine ⟨h1, h2, ?_, ?_, ?_⟩
      · show (if _ then _ else _) = _; rw [ite_eq_right h1]
      · show (if _ then _ else _) = _; rw [ite_eq_right h1, ite_eq_left h2]
      · rw [ite_eq_right h1, ite_eq_left h2]
    · right
      refine ⟨h1, h2, ?_, ?_, ?_⟩
      · show (if _ then _ else _) = _; rw [ite_eq_right h1]
      · show (if _ then _ else _) = _; rw [ite_eq_right h1, ite_eq_right h2]
      · rw [ite_eq_right h1, ite_eq_right h2]

/-- The counters stored in the state are the true counters modulo three: for particle `v` at time `t`, the component `k` is the session number `sK A B w t v` in `ZMod 3`, and the component `j` is the round `sJ A B w t v` in `ZMod 3`. -/
theorem crun_kj (t : ℕ) (v : Particle w) :
    (crun A B w t v).k = (sK A B w t v : ZMod 3) ∧
      (crun A B w t v).j = (sJ A B w t v : ZMod 3) := by
  induction t with
  | zero => exact ⟨by simp [crun, CS.fresh, sK], by simp [crun, CS.fresh, sJ]⟩
  | succ t ih =>
    rcases cases3 A B w t v with ⟨-, h1, h2, h3⟩ | ⟨-, -, h1, h2, h3⟩ | ⟨-, -, h1, h2, h3⟩ <;>
      rw [h1, h2, h3] <;> constructor <;> simp [CS.fresh, ih.1, ih.2]

/-- In one step the session number of a particle `v` does not decrease and grows by at most one: `sK A B w t v ≤ sK A B w (t + 1) v` and `sK A B w (t + 1) v ≤ sK A B w t v + 1`. -/
theorem sK_mono (t : ℕ) (v : Particle w) :
    sK A B w t v ≤ sK A B w (t + 1) v ∧ sK A B w (t + 1) v ≤ sK A B w t v + 1 := by
  rcases cases3 A B w t v with ⟨-, h1, -⟩ | ⟨-, -, h1, -⟩ | ⟨-, -, h1, -⟩ <;> omega

/-- The session number of a particle `v` is monotone in time: if `s ≤ t` (hypothesis `h`), then `sK A B w s v ≤ sK A B w t v`. -/
theorem sK_mono' {s t : ℕ} (h : s ≤ t) (v : Particle w) : sK A B w s v ≤ sK A B w t v := by
  induction t, h using Nat.le_induction with
  | base => exact le_rfl
  | succ t _ ih => exact ih.trans (sK_mono A B w t v).1

/-- At every time `t` the session numbers of neighbours differ by at most one: if `nb w v d = some u`, then `sK A B w t u ≤ sK A B w t v + 1`. The bound in the other direction follows by exchanging `u` and `v` with `nb_symm`. -/
theorem sK_lip (t : ℕ) : ∀ v d u, nb w v d = some u → sK A B w t u ≤ sK A B w t v + 1 := by
  induction t with
  | zero => intro v d u _; show 0 ≤ _; omega
  | succ t ih =>
    intro v d u h
    have h1 := ih v d u h
    have h2 := ih u _ v (nb_symm h)
    have h3 := sK_mono A B w t u
    have h4 := sK_mono A B w t v
    by_cases he : sK A B w t u = sK A B w t v + 1
    · have : (crun A B w t v).Trig (vw A B w t v) := by
        left
        refine ex_vw.2 ⟨d, u, h, ?_⟩
        rw [(crun_kj A B w t u).1, (crun_kj A B w t v).1, he]; push_cast; rfl
      rcases cases3 A B w t v with ⟨-, h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩
      · omega
      · exact absurd this h1
      · exact absurd this h1
    · omega

/-- Particle `v` restarts at time `t` if and only if either some occupied neighbour `u`, given by `nb w v d = some u`, is one session ahead, `sK A B w t u = sK A B w t v + 1`, or the output of `A` changes in the next step, `A.out (A.run w (t + 1) v) ≠ A.out (A.run w t v)`. -/
theorem trig_iff (t : ℕ) (v : Particle w) :
    (crun A B w t v).Trig (vw A B w t v) ↔
      (∃ d u, nb w v d = some u ∧ sK A B w t u = sK A B w t v + 1) ∨
        A.out (A.run w (t + 1) v) ≠ A.out (A.run w t v) := by
  unfold CS.Trig
  rw [ex_vw (P := fun u => u.k = (crun A B w t v).k + 1), nextA_run, crun_a]
  refine or_congr ?_ Iff.rfl
  refine exists_congr fun d => exists_congr fun u => and_congr_right fun h => ?_
  rw [(crun_kj A B w t u).1, (crun_kj A B w t v).1]
  exact (z3 (sK_lip A B w t v d u h) (sK_lip A B w t u _ v (nb_symm h))).1

/-- If the session number of `v` is unchanged from time `t` to time `t + s` (hypothesis `h`), then the output of `A` is unchanged too: `A.out (A.run w (t + s) v) = A.out (A.run w t v)`. -/
theorem out_const (t s : ℕ) (v : Particle w) (h : sK A B w (t + s) v = sK A B w t v) :
    A.out (A.run w (t + s) v) = A.out (A.run w t v) := by
  induction s with
  | zero => rfl
  | succ s ih =>
    have h1 := sK_mono' A B w (Nat.le_add_right t s) v
    have h2 := (sK_mono A B w (t + s) v).1
    have h3 : sK A B w (t + s) v = sK A B w t v := by
      rw [← add_assoc] at h; omega
    rw [← ih h3]
    by_contra hc
    have := (trig_iff A B w (t + s) v).2 (Or.inr hc)
    rcases cases3 A B w (t + s) v with ⟨-, h4, -⟩ | ⟨h4, -⟩ | ⟨h4, -⟩
    · rw [← add_assoc] at h; omega
    · exact h4 this
    · exact h4 this

/-- The invariant of the last session `Ks`. -/
structure Good (s : ℕ → Particle w → ZMod 6 → B.X) (y : ℕ → ZMod 6 → B.Sym) (Ks t : ℕ) :
    Prop where
  cur : ∀ v, sK A B w t v = Ks → (crun A B w t v).cur = s (sJ A B w t v) v
  prev : ∀ v, sK A B w t v = Ks → 0 < sJ A B w t v →
    (crun A B w t v).prev = s (sJ A B w t v - 1) v
  kn : ∀ v, sK A B w t v = Ks → ∀ δ q, (crun A B w t v).known δ = some q →
    q = y (sJ A B w t v) δ
  em : ∀ v, sK A B w t v = Ks → ∀ δ, (B.em (s (sJ A B w t v) v) δ).isSome →
    ((crun A B w t v).known δ).isSome
  nk : ∀ v, sK A B w t v = Ks → 0 < sJ A B w t v → ∀ d u, nb w v d = some u →
    sK A B w t u = Ks
  nj : ∀ v d u, nb w v d = some u → sK A B w t v = Ks → sK A B w t u = Ks →
    sJ A B w t u ≤ sJ A B w t v + 1
  nf : ∀ v d u, nb w v d = some u → sK A B w t v = Ks → sK A B w t u = Ks →
    sJ A B w t u = sJ A B w t v + 1 → (crun A B w t v).Full

variable {A B w}
variable {α : Particle w → ZMod 6 → I} {s : ℕ → Particle w → ZMod 6 → B.X}
  {y : ℕ → ZMod 6 → B.Sym} {Ks : ℕ}

/-- Under the invariant `hg : Good A B w s y Ks t`, if `v` is in the last session `Ks` (hypothesis `hv`) and can advance, `h : (crun A B w t v).Go (vw A B w t v)`, then every occupied neighbour `u` of `v` is also in session `Ks`, and its round `sJ A B w t u` is either one ahead of `v`'s round, `sJ A B w t v + 1`, or equal to it with `u` itself `Full`. -/
theorem go_facts {t : ℕ} (hg : Good A B w s y Ks t) {v : Particle w}
    (hv : sK A B w t v = Ks) (h : (crun A B w t v).Go (vw A B w t v)) :
    ∀ d u, nb w v d = some u → sK A B w t u = Ks ∧
      (sJ A B w t u = sJ A B w t v + 1 ∨
        (sJ A B w t u = sJ A B w t v ∧ (crun A B w t u).Full)) := by
  intro d u hu
  have h1 := all_vw.1 h.2 d u hu
  rw [(crun_kj A B w t u).1, (crun_kj A B w t v).1, (crun_kj A B w t u).2,
    (crun_kj A B w t v).2] at h1
  have hk : sK A B w t u = Ks := by
    rw [← hv]
    exact (z3 (sK_lip A B w t v d u hu) (sK_lip A B w t u _ v (nb_symm hu))).2.1 h1.1
  have hz := z3 (hg.nj v d u hu hv hk) (hg.nj u _ v (nb_symm hu) hk hv)
  refine ⟨hk, ?_⟩
  rcases h1.2 with h2 | ⟨h2, h3⟩
  · exact Or.inl (hz.1.1 h2)
  · exact Or.inr ⟨hz.2.1 h2, h3⟩

/-- When the run `R` of `B` is in the invariant `hg`, particle `v` is in the last session `Ks` (hypothesis `hv`) and can advance (hypothesis `h`), advancing computes exactly the next state of `R`: `(crun A B w t v).adv (vw A B w t v) = s (sJ A B w t v + 1) v`. -/
theorem adv_eq (R : B.Run w α s y) {t : ℕ} (hg : Good A B w s y Ks t) {v : Particle w}
    (hv : sK A B w t v = Ks) (h : (crun A B w t v).Go (vw A B w t v)) :
    (crun A B w t v).adv (vw A B w t v) = s (sJ A B w t v + 1) v := by
  rw [R.next]
  unfold CS.adv
  rw [hg.cur v hv]
  congr 1
  · funext d
    unfold vw
    cases hu : nb w v d with
    | none => rfl
    | some u =>
      obtain ⟨hk, hj⟩ := go_facts hg hv h d u hu
      show some _ = some _
      congr 1
      show (if (crun A B w t u).j = (crun A B w t v).j then _ else _) = _
      have hz := z3 (hg.nj v d u hu hv hk) (hg.nj u _ v (nb_symm hu) hk hv)
      rw [(crun_kj A B w t u).2, (crun_kj A B w t v).2]
      rcases hj with hj | ⟨hj, -⟩
      · rw [ite_eq_right (fun h => by have := hz.2.1 h; omega), hg.prev u hk (by omega), hj]
        rfl
      · rw [ite_eq_left (hz.2.2 hj), hg.cur u hk, hj]
  · funext δ
    have h1 := h.1 δ
    obtain ⟨q, hq⟩ := Option.isSome_iff_exists.1 h1
    rw [hq]
    exact hg.kn v hv δ q hq

/-- Hearing never loses a symbol already known: if `((crun A B w t v).known δ).isSome` (hypothesis `h`), then the symbol heard in direction `δ`, `((crun A B w t v).hear (vw A B w t v) δ).isSome`, is also present. -/
theorem hear_mono {t : ℕ} {v : Particle w} {δ : ZMod 6}
    (h : ((crun A B w t v).known δ).isSome) :
    ((crun A B w t v).hear (vw A B w t v) δ).isSome := by
  unfold CS.hear; rw [ite_eq_left h]; exact h

/-- Preservation of the last-session invariant. If every session number is at most `Ks` (hypothesis `hle`), the output of `A` agrees with `α` on every particle in session `Ks` (hypothesis `hα`), and `Good A B w s y Ks t` holds (hypothesis `hg`), then it also holds at time `t + 1`. -/
theorem good_step (R : B.Run w α s y) (hle : ∀ t v, sK A B w t v ≤ Ks)
    (hα : ∀ t v, sK A B w t v = Ks → A.out (A.run w t v) = α v) {t : ℕ}
    (hg : Good A B w s y Ks t) : Good A B w s y Ks (t + 1) := by
  have hback : ∀ v, sK A B w t v = Ks → sK A B w (t + 1) v = Ks := fun v hv =>
    le_antisymm (hle _ v) (by rw [← hv]; exact (sK_mono A B w t v).1)
  -- a particle next to one outside the last session is in round `0` and stays there
  have hzero : ∀ v d u, nb w v d = some u → sK A B w (t + 1) v = Ks → sK A B w t u ≠ Ks →
      sJ A B w (t + 1) v = 0 := by
    intro v d u hu hv hku
    rcases cases3 A B w t v with ⟨-, -, h2, -⟩ | ⟨-, hgo, h1, h2, -⟩ | ⟨-, -, h1, h2, -⟩
    · exact h2
    · exact absurd (go_facts hg (by omega) hgo d u hu).1 hku
    · rw [h2]
      by_contra hne
      exact hku (hg.nk v (by omega) (by omega) d u hu)
  -- the rounds of two neighbours that were both in the last session
  have hold : ∀ v, sK A B w t v = Ks →
      (¬ (crun A B w t v).Trig (vw A B w t v)) := by
    intro v hv ht
    rcases cases3 A B w t v with ⟨-, h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩
    · have := hle (t + 1) v; omega
    · exact h1 ht
    · exact h1 ht
  constructor
  · intro v hv
    rcases cases3 A B w t v with ⟨-, h1, h2, h3⟩ | ⟨-, hgo, h1, h2, h3⟩ | ⟨-, -, h1, h2, h3⟩
    · rw [h3, h2, R.start, ← hα _ v hv]; rfl
    · rw [h3, h2]; exact adv_eq R hg (by omega) hgo
    · rw [h3, h2]; exact hg.cur v (by omega)
  · intro v hv hpos
    rcases cases3 A B w t v with ⟨-, h1, h2, h3⟩ | ⟨-, hgo, h1, h2, h3⟩ | ⟨-, -, h1, h2, h3⟩
    · omega
    · rw [h3, h2]; exact hg.cur v (by omega)
    · rw [h3, h2]; exact hg.prev v (by omega) (by omega)
  · intro v hv δ q hq
    rcases cases3 A B w t v with ⟨-, h1, h2, h3⟩ | ⟨-, hgo, h1, h2, h3⟩ | ⟨-, -, h1, h2, h3⟩
    · rw [h3] at hq
      rw [h2]
      refine R.uniq 0 δ v q ?_
      rw [R.start, ← hα _ v hv]; exact hq
    · rw [h3] at hq
      rw [h2]
      refine R.uniq _ δ v q ?_
      rw [← adv_eq R hg (by omega) hgo]; exact hq
    · rw [h3] at hq
      rw [h2]
      change (crun A B w t v).hear (vw A B w t v) δ = some q at hq
      unfold CS.hear at hq
      split_ifs at hq with hk
      · exact hg.kn v (by omega) δ q hq
      · have hh := pickO_some hq
        obtain ⟨d, u, hu, hku, hju, hq'⟩ := (ex_vw (P := fun u => u.k = (crun A B w t v).k ∧
          u.j = (crun A B w t v).j ∧ u.known δ = some q)).1 hh
        rw [(crun_kj A B w t u).1, (crun_kj A B w t v).1] at hku
        rw [(crun_kj A B w t u).2, (crun_kj A B w t v).2] at hju
        have hvK : sK A B w t v = Ks := by omega
        have hk' : sK A B w t u = Ks := by
          rw [← hvK]
          exact (z3 (sK_lip A B w t v d u hu) (sK_lip A B w t u _ v (nb_symm hu))).2.1 hku
        have hj' := (z3 (hg.nj v d u hu hvK hk') (hg.nj u _ v (nb_symm hu) hk' hvK)).2.1 hju
        rw [← hj']
        exact hg.kn u hk' δ q hq'
  · intro v hv δ hδ
    rcases cases3 A B w t v with ⟨-, h1, h2, h3⟩ | ⟨-, hgo, h1, h2, h3⟩ | ⟨-, -, h1, h2, h3⟩
    · rw [h2, R.start, ← hα _ v hv] at hδ
      rw [h3]; exact hδ
    · rw [h2, ← adv_eq R hg (by omega) hgo] at hδ
      rw [h3]; exact hδ
    · rw [h2] at hδ
      rw [h3]
      exact hear_mono (hg.em v (by omega) δ hδ)
  · intro v hv hpos d u hu
    by_contra hne
    have := hzero v d u hu hv (fun h => hne (hback u h))
    omega
  · intro v d u hu hv hku
    by_cases h1 : sK A B w t v = Ks
    · by_cases h2 : sK A B w t u = Ks
      · have h3 := hg.nj v d u hu h1 h2
        rcases cases3 A B w t u with ⟨h, -⟩ | ⟨-, hgo, -, h4, -⟩ | ⟨-, -, -, h4, -⟩
        · exact absurd h (hold u h2)
        · have h5 := (go_facts hg h2 hgo _ v (nb_symm hu)).2
          rcases cases3 A B w t v with ⟨h, -⟩ | ⟨-, -, -, h6, -⟩ | ⟨-, -, -, h6, -⟩
          · exact absurd h (hold v h1)
          · omega
          · omega
        · rcases cases3 A B w t v with ⟨h, -⟩ | ⟨-, -, -, h6, -⟩ | ⟨-, -, -, h6, -⟩
          · exact absurd h (hold v h1)
          · omega
          · omega
      · have : sJ A B w (t + 1) u = 0 := by
          rcases cases3 A B w t u with ⟨-, -, h, -⟩ | ⟨-, -, h, -⟩ | ⟨-, -, h, -⟩
          · exact h
          · omega
          · omega
        omega
    · have := hzero u _ v (nb_symm hu) hku h1
      omega
  · intro v d u hu hv hku hj
    have h1 : sK A B w t v = Ks := by
      by_contra h1
      have := hzero u _ v (nb_symm hu) hku h1
      omega
    have h2 : sK A B w t u = Ks := by
      by_contra h2
      have : sJ A B w (t + 1) u = 0 := by
        rcases cases3 A B w t u with ⟨-, -, h, -⟩ | ⟨-, -, h, -⟩ | ⟨-, -, h, -⟩
        · exact h
        · omega
        · omega
      omega
    have hfull : (crun A B w t v).Full → sJ A B w (t + 1) v = sJ A B w t v →
        (crun A B w (t + 1) v).Full := by
      intro hf hjv δ
      rcases cases3 A B w t v with ⟨h, -⟩ | ⟨-, -, -, h6, -⟩ | ⟨-, -, -, -, h7⟩
      · exact absurd h (hold v h1)
      · omega
      · rw [h7]; exact hear_mono (hf δ)
    rcases cases3 A B w t u with ⟨h, -⟩ | ⟨-, hgo, -, h4, -⟩ | ⟨-, -, -, h4, -⟩
    · exact absurd h (hold u h2)
    · have h5 := (go_facts hg h2 hgo _ v (nb_symm hu)).2
      rcases cases3 A B w t v with ⟨h, -⟩ | ⟨-, -, -, h6, -⟩ | ⟨-, -, -, h6, -⟩
      · exact absurd h (hold v h1)
      · omega
      · rcases h5 with h5 | ⟨h5, h8⟩
        · omega
        · exact hfull h8 h6
    · rcases cases3 A B w t v with ⟨h, -⟩ | ⟨-, hgo, -, h6, -⟩ | ⟨-, -, -, h6, -⟩
      · exact absurd h (hold v h1)
      · have h5 := (go_facts hg h1 hgo d u hu).2
        omega
      · exact hfull (hg.nf v d u hu h1 h2 (by omega)) h6

/-- The base case of the last-session invariant: if the output of `A` agrees with `α` on every particle in session `Ks` (hypothesis `hα`), then `Good A B w s y Ks 0` holds. -/
theorem good_zero (R : B.Run w α s y)
    (hα : ∀ t v, sK A B w t v = Ks → A.out (A.run w t v) = α v) :
    Good A B w s y Ks 0 := by
  have hc : ∀ v, sK A B w 0 v = Ks → B.ini (A.out A.init) = s 0 v := by
    intro v hv
    rw [R.start, ← hα 0 v hv]; rfl
  constructor
  · intro v hv; exact hc v hv
  · intro v _ h; exact absurd h (lt_irrefl 0)
  · intro v hv δ q hq
    refine R.uniq 0 δ v q ?_
    rw [← hc v hv]; exact hq
  · intro v hv δ hδ
    change (B.em (s 0 v) δ).isSome at hδ
    rw [← hc v hv] at hδ
    exact hδ
  · intro v _ h; exact absurd h (lt_irrefl 0)
  · intro v d u _ _ _; exact Nat.zero_le _
  · intro v d u _ _ _ h; exact absurd h (by show (0:ℕ) ≠ 0 + 1; omega)

/-- **The last session.**  After the first automaton has settled at `TA`, all particles are in one
common session by `TA + n² + 1`, and its rounds are the true run of `B`. -/
theorem last_session (R : B.Run w α s y) (TA : ℕ)
    (hA : ∀ t, TA ≤ t → ∀ v, A.out (A.run w t v) = α v) :
    ∃ Ks, (∀ t, Good A B w s y Ks t) ∧
      ∀ t, TA + num w * num w + 1 ≤ t → ∀ v, sK A B w t v = Ks := by
  have : Nonempty (Particle w) := ⟨anyParticle w⟩
  obtain ⟨a, ha⟩ := Finite.exists_max (fun v => sK A B w TA v)
  obtain ⟨-, g2, -, g4⟩ := gossip (fun t v => (sK A B w (TA + t) v : ℤ))
    (fun v d u h => by have := sK_lip A B w TA v d u h; show ((sK A B w TA u : ℕ) : ℤ) ≤ (sK A B w TA v : ℕ) + 1; omega)
    (fun t v => by
      have hno : ¬ A.out (A.run w (TA + t + 1) v) ≠ A.out (A.run w (TA + t) v) := by
        rw [hA _ (by omega), hA _ (by omega)]; simp
      have ht := trig_iff A B w (TA + t) v
      show ((sK A B w (TA + t + 1) v : ℕ) : ℤ) = _
      by_cases h : ∃ d u, nb w v d = some u ∧ sK A B w (TA + t) u = sK A B w (TA + t) v + 1
      · rw [ite_eq_left (by obtain ⟨d, u, h1, h2⟩ := h; exact ⟨d, u, h1, by omega⟩)]
        rcases cases3 A B w (TA + t) v with ⟨-, h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩
        · omega
        · exact absurd (ht.2 (Or.inl h)) h1
        · exact absurd (ht.2 (Or.inl h)) h1
      · rw [ite_eq_right (by rintro ⟨d, u, h1, h2⟩; exact h ⟨d, u, h1, by omega⟩)]
        rcases cases3 A B w (TA + t) v with ⟨h1, -⟩ | ⟨-, -, h1, -⟩ | ⟨-, -, h1, -⟩
        · exact absurd (ht.1 h1) (by rintro (h2 | h2); exacts [h h2, hno h2])
        · omega
        · omega)
    (sK A B w TA a : ℤ) (fun v => by have := ha v; show ((sK A B w TA v : ℕ) : ℤ) ≤ _; omega) a rfl
  have hle : ∀ t v, sK A B w t v ≤ sK A B w TA a := by
    intro t v
    by_cases ht : t ≤ TA
    · exact (sK_mono' A B w ht v).trans (ha v)
    · have := g2 (t - TA) v
      rw [show TA + (t - TA) = t by omega] at this
      omega
  have hα : ∀ t v, sK A B w t v = sK A B w TA a → A.out (A.run w t v) = α v := by
    intro t v hv
    by_cases ht : t ≤ TA
    · have h1 := sK_mono' A B w ht v
      have h2 := ha v
      have h3 := out_const A B w t (TA - t) v (by
        rw [show t + (TA - t) = TA by omega]
        exact le_antisymm (by rw [hv]; exact h2) h1)
      rw [show t + (TA - t) = TA by omega] at h3
      rw [← h3]; exact hA TA le_rfl v
    · exact hA t (by omega) v
  refine ⟨sK A B w TA a, fun t => ?_, fun t ht v => ?_⟩
  · induction t with
    | zero => exact good_zero R hα
    | succ t ih => exact good_step R hle hα ih
  · have := g4 (t - TA) (by omega) v
    rw [show TA + (t - TA) = t by omega] at this
    omega

/-- Once all particles have settled in the common session `Ks` from time `T` on (hypothesis `hK`), no particle restarts again: for `T ≤ t` (hypothesis `ht`), `v` does not trigger at time `t`. -/
theorem no_trig {T : ℕ} (hK : ∀ t, T ≤ t → ∀ v, sK A B w t v = Ks) {t : ℕ} (ht : T ≤ t)
    (v : Particle w) : ¬ (crun A B w t v).Trig (vw A B w t v) := by
  intro h
  rcases cases3 A B w t v with ⟨-, h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩
  · rw [hK t ht, hK (t + 1) (by omega)] at h1; omega
  · exact h1 h
  · exact h1 h

/-- Build `Go` at time `t` for `v`: if every particle is in session `Ks` (hypothesis `hK`), `v` is `Full` (hypothesis `hf`), and every occupied neighbour `u` of `v` has round `sJ A B w t v + 1`, or the same round `sJ A B w t v` and is `Full` (hypothesis `hn`), then `(crun A B w t v).Go (vw A B w t v)` holds. -/
theorem go_of {t : ℕ} (hK : ∀ v, sK A B w t v = Ks) {v : Particle w}
    (hf : (crun A B w t v).Full)
    (hn : ∀ d u, nb w v d = some u → sJ A B w t u = sJ A B w t v + 1 ∨
      (sJ A B w t u = sJ A B w t v ∧ (crun A B w t u).Full)) :
    (crun A B w t v).Go (vw A B w t v) := by
  refine ⟨hf, all_vw.2 fun d u hu => ?_⟩
  rw [(crun_kj A B w t u).1, (crun_kj A B w t v).1, (crun_kj A B w t u).2,
    (crun_kj A B w t v).2, hK, hK]
  refine ⟨rfl, ?_⟩
  rcases hn d u hu with h | ⟨h, h2⟩
  · left; rw [h]; push_cast; rfl
  · right; exact ⟨by rw [h], h2⟩

/-- Rounds of a plain automaton advance once per round. -/
theorem rounds_plain (hB : B.Plain) (hg : ∀ t, Good A B w s y Ks t) {T : ℕ}
    (hK : ∀ t, T ≤ t → ∀ v, sK A B w t v = Ks) (m : ℕ) :
    ∀ v, m ≤ sJ A B w (T + m) v := by
  have hfull : ∀ t, T ≤ t → ∀ v, (crun A B w t v).Full := fun t ht v δ =>
    (hg t).em v (hK t ht v) δ (hB _)
  induction m with
  | zero => intro v; exact Nat.zero_le _
  | succ m ih =>
    intro v
    have ht : T ≤ T + m := by omega
    have h0 := ih v
    rcases cases3 A B w (T + m) v with ⟨h, -⟩ | ⟨-, -, -, h, -⟩ | ⟨-, h1, -, h, -⟩
    · exact absurd h (no_trig hK ht v)
    · rw [← add_assoc, h]; omega
    · rw [← add_assoc, h]
      by_contra hc
      apply h1
      apply go_of (hK _ ht) (hfull _ ht v)
      intro d u hu
      have h2 := ih u
      have h3 := (hg (T + m)).nj v d u hu (hK _ ht v) (hK _ ht u)
      have h4 := hfull _ ht u
      rcases (by omega : sJ A B w (T + m) u = sJ A B w (T + m) v + 1 ∨
        sJ A B w (T + m) u = sJ A B w (T + m) v) with h5 | h5
      · exact Or.inl h5
      · exact Or.inr ⟨h5, h4⟩

/-- The number of known symbols. -/
noncomputable def cnt (c : CS A B) : ℕ := (Finset.univ.filter (fun δ => (c.known δ).isSome)).card

/-- `cnt c` counts only directions `δ : ZMod 6` whose known symbol is present, so it is at most the six directions: `cnt c ≤ 6`. -/
theorem cnt_le (c : CS A B) : cnt c ≤ 6 := by
  refine (Finset.card_filter_le _ _).trans ?_
  rw [Finset.card_univ]; exact le_of_eq (ZMod.card 6)

/-- Rounds of a flooding automaton: `m` rounds take `O(n (m + n))` steps. -/
theorem rounds_flood (R : B.Run w α s y) (hg : ∀ t, Good A B w s y Ks t) {T : ℕ}
    (hK : ∀ t, T ≤ t → ∀ v, sK A B w t v = Ks) (m t : ℕ)
    (ht : T + num w * (7 * (m + num w) + 6) + 1 ≤ t) (v : Particle w) :
    m ≤ sJ A B w t v := by
  let Ψ : ℕ → Particle w → ℕ := fun t v => 7 * sJ A B w t v + cnt (crun A B w t v)
  have hmono : ∀ t, T ≤ t → ∀ v, Ψ t v ≤ Ψ (t + 1) v := by
    intro t ht v
    rcases cases3 A B w t v with ⟨h, -⟩ | ⟨-, -, -, h, -⟩ | ⟨-, -, -, h, h2⟩
    · exact absurd h (no_trig hK ht v)
    · have := cnt_le (crun A B w t v)
      show 7 * sJ A B w t v + _ ≤ 7 * sJ A B w (t + 1) v + _
      omega
    · show 7 * sJ A B w t v + _ ≤ 7 * sJ A B w (t + 1) v + _
      rw [h]
      have : cnt (crun A B w t v) ≤ cnt (crun A B w (t + 1) v) := by
        apply Finset.card_le_card
        intro δ hδ
        rw [Finset.mem_filter] at hδ ⊢
        refine ⟨hδ.1, ?_⟩
        rw [h2]; exact hear_mono hδ.2
      omega
  have hgoS : ∀ t, T ≤ t → ∀ v, (crun A B w t v).Go (vw A B w t v) → Ψ t v < Ψ (t + 1) v := by
    intro t ht v hgo
    rcases cases3 A B w t v with ⟨h, -⟩ | ⟨-, -, -, h, -⟩ | ⟨-, h, -⟩
    · exact absurd h (no_trig hK ht v)
    · have := cnt_le (crun A B w t v)
      show 7 * sJ A B w t v + _ < 7 * sJ A B w (t + 1) v + _
      omega
    · exact absurd hgo h
  have hstrict : ∀ t, T ≤ t → ∃ v, Ψ t v < Ψ (t + 1) v := by
    intro t ht
    have : Nonempty (Particle w) := ⟨anyParticle w⟩
    obtain ⟨v0, h0⟩ := Finite.exists_min (fun v => sJ A B w t v)
    by_cases hall : ∀ v, sJ A B w t v = sJ A B w t v0 → (crun A B w t v).Full
    · refine ⟨v0, hgoS t ht v0 (go_of (hK t ht) (hall v0 rfl) ?_)⟩
      intro d u hu
      have h1 := h0 u
      have h2 := (hg t).nj v0 d u hu (hK t ht _) (hK t ht _)
      rcases (by omega : sJ A B w t u = sJ A B w t v0 + 1 ∨ sJ A B w t u = sJ A B w t v0) with h | h
      · exact Or.inl h
      · exact Or.inr ⟨h, hall u h⟩
    · push Not at hall
      obtain ⟨v1, h1, h2⟩ := hall
      unfold CS.Full at h2
      push Not at h2
      obtain ⟨δ, hδ⟩ := h2
      obtain ⟨e, he⟩ := R.some (sJ A B w t v0) δ
      obtain ⟨a, d, b, hab, hQa, hQb⟩ := exists_edge
        (fun x => sJ A B w t v0 < sJ A B w t x ∨ ((crun A B w t x).known δ).isSome)
        (a := e) (b := v1) (by
          have h3 : sJ A B w t v0 ≤ sJ A B w t e := h0 e
          rcases Nat.lt_or_eq_of_le h3 with h | h
          · exact Or.inl h
          · right
            refine (hg t).em e (hK t ht e) δ ?_
            rw [← h, he]; rfl)
        (by
          rintro (h | h)
          · omega
          · exact hδ h)
      push Not at hQb
      obtain ⟨hb1, hb2⟩ := hQb
      have hb0 : sJ A B w t v0 ≤ sJ A B w t b := h0 b
      have hba := nb_symm hab
      have hnj := (hg t).nj b _ a hba (hK t ht _) (hK t ht _)
      have hnotfull : ¬ (crun A B w t b).Full := fun h => hb2 (h δ)
      have hja : sJ A B w t a = sJ A B w t b := by
        have h3 : sJ A B w t v0 ≤ sJ A B w t a := h0 a
        by_contra hne
        exact hnotfull ((hg t).nf b _ a hba (hK t ht _) (hK t ht _) (by omega))
      have hka : ((crun A B w t a).known δ).isSome := by
        rcases hQa with h | h
        · omega
        · exact h
      refine ⟨b, ?_⟩
      rcases cases3 A B w t b with ⟨h, -⟩ | ⟨-, h, -⟩ | ⟨-, -, -, h, h2⟩
      · exact absurd h (no_trig hK ht b)
      · exact absurd h.1 hnotfull
      · show 7 * sJ A B w t b + _ < 7 * sJ A B w (t + 1) b + _
        rw [h]
        have : cnt (crun A B w t b) < cnt (crun A B w (t + 1) b) := by
          apply Finset.card_lt_card
          refine ⟨fun δ hδ => ?_, fun hs => hb2 ?_⟩
          · rw [Finset.mem_filter] at hδ ⊢
            refine ⟨hδ.1, ?_⟩
            rw [h2]; exact hear_mono hδ.2
          · have : δ ∈ Finset.univ.filter
                (fun δ => ((crun A B w (t + 1) b).known δ).isSome) := by
              rw [Finset.mem_filter]
              refine ⟨Finset.mem_univ _, ?_⟩
              rw [h2]
              show ((crun A B w t b).hear (vw A B w t b) δ).isSome
              unfold CS.hear
              rw [ite_eq_right hb2]
              obtain ⟨q, hq⟩ := Option.isSome_iff_exists.1 hka
              refine pickO_isSome ⟨q, ex_vw.2 ⟨_, a, hba, ?_, ?_, hq⟩⟩
              · rw [(crun_kj A B w t a).1, (crun_kj A B w t b).1, hK t ht, hK t ht]
              · rw [(crun_kj A B w t a).2, (crun_kj A B w t b).2, hja]
            exact (Finset.mem_filter.1 (hs this)).2
        omega
  have hgrow : ∀ k, k ≤ ∑ v, Ψ (T + k) v := by
    intro k
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      obtain ⟨x, hx⟩ := hstrict (T + k) (by omega)
      have : ∑ v, Ψ (T + k) v < ∑ v, Ψ (T + k + 1) v :=
        Finset.sum_lt_sum (fun v _ => hmono (T + k) (by omega) v) ⟨x, Finset.mem_univ _, hx⟩
      rw [← add_assoc]; omega
  by_contra hc
  have h1 : ∀ x, Ψ t x ≤ 7 * (m + num w) + 6 := by
    intro x
    have h2 := lip (fun x => (sJ A B w t x : ℤ)) (fun v d u hu => by
      have := (hg t).nj v d u hu (hK t (by omega) _) (hK t (by omega) _)
      show ((sJ A B w t u : ℕ) : ℤ) ≤ (sJ A B w t v : ℕ) + 1
      omega) x v
    have h3 := cnt_le (crun A B w t x)
    show 7 * sJ A B w t x + _ ≤ _
    omega
  have h2 := Finset.sum_le_sum (fun x (_ : x ∈ Finset.univ) => h1 x)
  rw [Finset.sum_const, Finset.card_univ, card_particle, smul_eq_mul] at h2
  have h3 := hgrow (t - T)
  rw [show T + (t - T) = t by omega] at h3
  omega

/-- The composition settles: plain second stage. -/
theorem comp_plain (hB : B.Plain) (R : B.Run w α s y) {TA TB : ℕ}
    (hA : ∀ t, TA ≤ t → ∀ v, A.out (A.run w t v) = α v) {β : Particle w → ZMod 6 → O}
    (hβ : ∀ j, TB ≤ j → ∀ v, B.ou (s j v) = β v) :
    ∀ t, TA + num w * num w + 1 + TB ≤ t → ∀ v,
      (comp A B).out ((comp A B).run w t v) = β v := by
  obtain ⟨Ks, hg, hK⟩ := last_session R TA hA
  intro t ht v
  rw [comp_run]
  show B.ou (crun A B w t v).cur = β v
  rw [(hg t).cur v (hK t (by omega) v)]
  apply hβ
  have := rounds_plain hB hg hK (t - (TA + num w * num w + 1)) v
  rw [show TA + num w * num w + 1 + (t - (TA + num w * num w + 1)) = t by omega] at this
  omega

/-- The composition settles: flooding second stage. -/
theorem comp_flood (R : B.Run w α s y) {TA TB : ℕ}
    (hA : ∀ t, TA ≤ t → ∀ v, A.out (A.run w t v) = α v) {β : Particle w → ZMod 6 → O}
    (hβ : ∀ j, TB ≤ j → ∀ v, B.ou (s j v) = β v) :
    ∀ t, TA + num w * num w + 1 + num w * (7 * (TB + num w) + 6) + 1 ≤ t → ∀ v,
      (comp A B).out ((comp A B).run w t v) = β v := by
  obtain ⟨Ks, hg, hK⟩ := last_session R TA hA
  intro t ht v
  rw [comp_run]
  show B.ou (crun A B w t v).cur = β v
  rw [(hg t).cur v (hK t (by omega) v)]
  exact hβ _ (rounds_flood R hg hK TB t ht v) v

end CompRun

/-! ## 4. The asynchronous synchroniser -/

section Async
variable (A : Net Bool)

/-- The register: round modulo three, current and previous states, in the owner's frame. -/
abbrev Reg : Type := ZMod 3 × A.σ × A.σ

/-- The private state: the static ports, whether a computed round is still unpublished, and the
latest round computed. -/
@[ext] structure PS where
  port : ZMod 6 → Option (ZMod 6)
  pend : Bool
  dat : Reg A

variable {A}

instance : Finite (Reg A) := by have := A.fin; infer_instance

instance : Finite (PS A) := by
  apply Finite.of_injective (fun s : PS A => (s.port, s.pend, s.dat))
  intro s t h
  simp only [Prod.mk.injEq] at h
  exact PS.ext h.1 h.2.1 h.2.2

/-- Compute the next round when every neighbour has published the present one. -/
noncomputable def PS.read (s : PS A) (f : ZMod 6 → Option (Reg A)) : PS A :=
  if ∀ d r, f d = some r → r.1 = s.dat.1 ∨ r.1 = s.dat.1 + 1 then
    ⟨s.port, true, (s.dat.1 + 1,
      A.step s.dat.2.1 (fun d => (f d).map (fun r =>
        A.tw ((s.port d).getD 0 - d - 3) (if r.1 = s.dat.1 then r.2.1 else r.2.2))),
      s.dat.2.1)⟩
  else s

variable (A)

/-- The cardinality of the register type `Reg A`, chosen from `Finite.exists_equiv_fin (Reg A)`; `eR A` is the corresponding equivalence `Reg A ≃ Fin (nR A)`. -/
noncomputable def nR : ℕ := (Finite.exists_equiv_fin (Reg A)).choose
/-- The equivalence `Reg A ≃ Fin (nR A)` chosen from `Finite.exists_equiv_fin (Reg A)`, encoding a register value as a finite index in `Fin (nR A)` and back. -/
noncomputable def eR : Reg A ≃ Fin (nR A) := (Finite.exists_equiv_fin (Reg A)).choose_spec.some
noncomputable def nS : ℕ := (Finite.exists_equiv_fin (PS A)).choose
noncomputable def eS : PS A ≃ Fin (nS A) := (Finite.exists_equiv_fin (PS A)).choose_spec.some

/-- The runtime program that simulates the synchronous automaton `A`. -/
noncomputable def prog : Program where
  nReg := nR A
  nState := nS A
  initReg := eR A (0, A.init, A.init)
  init li := eS A ⟨li, false, (0, A.init, A.init)⟩
  next s := if ((eS A).symm s).pend then .write else .read Finset.univ
  onRead s f := eS A (((eS A).symm s).read (fun d => (f d).join.map (eR A).symm))
  publish s := (eR A ((eS A).symm s).dat,
    eS A ⟨((eS A).symm s).port, false, ((eS A).symm s).dat⟩)
  output s := some (A.out ((eS A).symm s).dat.2.1 0)

variable (w : World) (frame : Particle w → LocalOrientation) (actor : ℕ → Particle w)

noncomputable def rg (t : ℕ) (i : Particle w) : Reg A :=
  (eR A).symm ((runConf (prog A) w frame actor t).reg i)

noncomputable def ss (t : ℕ) (i : Particle w) : PS A :=
  (eS A).symm ((runConf (prog A) w frame actor t).st i)

theorem rs_ne (t : ℕ) {i : Particle w} (h : i ≠ actor t) :
    rg A w frame actor (t + 1) i = rg A w frame actor t i ∧
      ss A w frame actor (t + 1) i = ss A w frame actor t i := by
  have := stepConf_reg_ne (P := prog A) (frame := frame) (runConf (prog A) w frame actor t) h
  exact ⟨congrArg _ this.1, congrArg _ this.2⟩

theorem rs_act (t : ℕ) :
    (rg A w frame actor (t + 1) (actor t), ss A w frame actor (t + 1) (actor t)) =
      if (ss A w frame actor t (actor t)).pend then
        ((ss A w frame actor t (actor t)).dat,
          ⟨(ss A w frame actor t (actor t)).port, false, (ss A w frame actor t (actor t)).dat⟩)
      else (rg A w frame actor t (actor t), (ss A w frame actor t (actor t)).read
        (fun d => (neighbourAt w frame (actor t) d).map (rg A w frame actor t))) := by
  have e1 : (runConf (prog A) w frame actor (t + 1)).reg (actor t) =
      (outOf (prog A) w frame (runConf (prog A) w frame actor t) (actor t)).1 :=
    Function.update_self _ _ _
  have e2 : (runConf (prog A) w frame actor (t + 1)).st (actor t) =
      (outOf (prog A) w frame (runConf (prog A) w frame actor t) (actor t)).2 :=
    Function.update_self _ _ _
  unfold rg ss
  rw [e1, e2]
  unfold outOf Program.apply
  by_cases hp : ((eS A).symm ((runConf (prog A) w frame actor t).st (actor t))).pend
  · have hn : (prog A).next ((runConf (prog A) w frame actor t).st (actor t)) = .write := by
      show (if _ then _ else _) = _; rw [ite_eq_left hp]
    rw [hn, ite_eq_left hp]
    simp only [prog, Equiv.symm_apply_apply]
  · have hn : (prog A).next ((runConf (prog A) w frame actor t).st (actor t)) =
        .read Finset.univ := by
      show (if _ then _ else _) = _; rw [ite_eq_right hp]
    rw [hn, ite_eq_right hp]
    simp only [prog, Equiv.symm_apply_apply]
    congr 2
    funext d
    unfold readResult
    rw [ite_eq_left (Finset.mem_univ d)]
    cases neighbourAt w frame (actor t) d <;> rfl

/-- The published round. -/
noncomputable def sR : ℕ → Particle w → ℕ
  | 0 => fun _ => 0
  | t + 1 => fun i => if i = actor t ∧ (ss A w frame actor t i).pend then sR t i + 1 else sR t i

/-- Round `r` of particle `i` in its own frame. -/
noncomputable def enc (r : ℕ) (i : Particle w) : Reg A :=
  ((r : ZMod 3), A.tw (frame i).rot (A.run w r i), A.tw (frame i).rot (A.run w (r - 1) i))

variable {A w frame actor}

theorem nbA (hf : LegalFrames frame) (i : Particle w) (d : ZMod 6) :
    neighbourAt w frame i d = nb w i ((frame i).rot + d) := by
  unfold neighbourAt nb
  rw [toGlobal_of_flip (hf i)]

/-- Reading ready neighbours computes the next synchronous round. -/
theorem read_enc (hf : LegalFrames frame) {i : Particle w} {R : Particle w → ℕ}
    (h1 : ∀ d j, nb w i d = some j → R j ≤ R i + 1 ∧ R i ≤ R j + 1) :
    ((∀ d j, nb w i d = some j → R i ≤ R j) →
      (PS.mk (localInput w frame i) false (enc A w frame (R i) i)).read
        (fun d => (neighbourAt w frame i d).map (fun j => enc A w frame (R j) j)) =
        ⟨localInput w frame i, true, enc A w frame (R i + 1) i⟩) ∧
    ((¬ ∀ d j, nb w i d = some j → R i ≤ R j) →
      (PS.mk (localInput w frame i) false (enc A w frame (R i) i)).read
        (fun d => (neighbourAt w frame i d).map (fun j => enc A w frame (R j) j)) =
        ⟨localInput w frame i, false, enc A w frame (R i) i⟩) := by
  have hc : (∀ d r, (neighbourAt w frame i d).map (fun j => enc A w frame (R j) j) = some r →
      r.1 = (enc A w frame (R i) i).1 ∨ r.1 = (enc A w frame (R i) i).1 + 1) ↔
      ∀ d j, nb w i d = some j → R i ≤ R j := by
    constructor
    · intro h d j hj
      have h2 := h (d - (frame i).rot) (enc A w frame (R j) j) (by
        rw [nbA hf, add_sub_cancel, hj]; rfl)
      have hz := z3 (h1 d j hj).1 (h1 d j hj).2
      rcases h2 with h2 | h2
      · exact le_of_eq (hz.2.1 h2).symm
      · have := hz.1.1 h2; omega
    · intro h d r hr
      obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.1 hr
      rw [nbA hf] at hj
      have hz := z3 (h1 _ j hj).1 (h1 _ j hj).2
      have h3 := h _ j hj
      have h4 := (h1 _ j hj).1
      rcases (by omega : R j = R i ∨ R j = R i + 1) with h5 | h5
      · exact Or.inl (hz.2.2 h5)
      · exact Or.inr (hz.1.2 h5)
  constructor
  · intro h
    unfold PS.read
    rw [ite_eq_left (hc.2 h)]
    have hstep : A.step (enc A w frame (R i) i).2.1 (fun d =>
        ((neighbourAt w frame i d).map (fun j => enc A w frame (R j) j)).map (fun r =>
          A.tw ((localInput w frame i d).getD 0 - d - 3)
            (if r.1 = (enc A w frame (R i) i).1 then r.2.1 else r.2.2))) =
        A.tw (frame i).rot (A.run w (R i + 1) i) := by
      show _ = A.tw (frame i).rot (A.step (A.run w (R i) i)
        (fun d => (nb w i d).map (A.run w (R i))))
      rw [← A.step_tw]
      show A.step (A.tw (frame i).rot (A.run w (R i) i)) _ = _
      congr 1
      funext d
      unfold localInput
      rw [nbA hf]
      cases hj : nb w i ((frame i).rot + d) with
      | none => rfl
      | some j =>
        simp only [Option.map_some, Option.getD_some]
        congr 1
        have hz := z3 (h1 _ j hj).1 (h1 _ j hj).2
        have h3 := h _ j hj
        have h4 := (h1 _ j hj).1
        have ht : ∀ x, A.tw (reversePort (frame i) (frame j) d - d - 3)
            (A.tw (frame j).rot x) = A.tw (frame i).rot x := by
          intro x
          rw [A.tw_tw]; congr 1; unfold reversePort; ring
        rcases (by omega : R j = R i ∨ R j = R i + 1) with h5 | h5
        · have e1 : (enc A w frame (R j) j).1 = (enc A w frame (R i) i).1 := hz.2.2 h5
          rw [ite_eq_left e1]
          show A.tw _ (A.tw _ _) = _
          rw [ht, h5]
        · have e1 : ¬ (enc A w frame (R j) j).1 = (enc A w frame (R i) i).1 :=
            fun h => by have := hz.2.1 h; omega
          rw [ite_eq_right e1]
          show A.tw _ (A.tw _ _) = _
          rw [ht, h5]; rfl
    show PS.mk _ _ (_, _, _) = PS.mk _ _ _
    rw [hstep]
    unfold enc
    push_cast
    rfl
  · intro h
    unfold PS.read
    rw [ite_eq_right (fun h2 => h (hc.1 h2))]

/-- The synchroniser's invariant. -/
structure SInv (A : Net Bool) (w : World) (frame : Particle w → LocalOrientation)
    (actor : ℕ → Particle w) (t : ℕ) : Prop where
  reg : ∀ i, rg A w frame actor t i = enc A w frame (sR A w frame actor t i) i
  st : ∀ i, ss A w frame actor t i = ⟨localInput w frame i, (ss A w frame actor t i).pend,
    enc A w frame (sR A w frame actor t i + if (ss A w frame actor t i).pend then 1 else 0) i⟩
  wait : ∀ i, (ss A w frame actor t i).pend → ∀ d j, nb w i d = some j →
    sR A w frame actor t i ≤ sR A w frame actor t j
  near : ∀ i d j, nb w i d = some j → sR A w frame actor t j ≤ sR A w frame actor t i + 1

theorem act_cases (hf : LegalFrames frame) {t : ℕ} (h : SInv A w frame actor t) :
    let i := actor t
    ((ss A w frame actor t i).pend = true ∧ sR A w frame actor (t + 1) i =
        sR A w frame actor t i + 1 ∧
      rg A w frame actor (t + 1) i = enc A w frame (sR A w frame actor t i + 1) i ∧
      ss A w frame actor (t + 1) i =
        ⟨localInput w frame i, false, enc A w frame (sR A w frame actor t i + 1) i⟩) ∨
    ((ss A w frame actor t i).pend = false ∧ sR A w frame actor (t + 1) i =
        sR A w frame actor t i ∧
      rg A w frame actor (t + 1) i = enc A w frame (sR A w frame actor t i) i ∧
      (∀ d j, nb w i d = some j → sR A w frame actor t i ≤ sR A w frame actor t j) ∧
      ss A w frame actor (t + 1) i =
        ⟨localInput w frame i, true, enc A w frame (sR A w frame actor t i + 1) i⟩) ∨
    ((ss A w frame actor t i).pend = false ∧ sR A w frame actor (t + 1) i =
        sR A w frame actor t i ∧
      rg A w frame actor (t + 1) i = enc A w frame (sR A w frame actor t i) i ∧
      (¬ ∀ d j, nb w i d = some j → sR A w frame actor t i ≤ sR A w frame actor t j) ∧
      ss A w frame actor (t + 1) i =
        ⟨localInput w frame i, false, enc A w frame (sR A w frame actor t i) i⟩) := by
  intro i
  have ha := rs_act A w frame actor t
  change (rg A w frame actor (t + 1) i, ss A w frame actor (t + 1) i) = _ at ha
  have hst := h.st i
  cases hp : (ss A w frame actor t i).pend with
  | true =>
    left
    rw [show ss A w frame actor t (actor t) = ss A w frame actor t i from rfl,
      ite_eq_left hp] at ha
    rw [hp, ite_eq_left rfl] at hst
    obtain ⟨h1, h2⟩ := Prod.mk.inj ha
    refine ⟨rfl, ?_, ?_, ?_⟩
    · show (if _ then _ else _) = _; rw [ite_eq_left ⟨rfl, hp⟩]
    · rw [h1, hst]
    · rw [h2, hst]
  | false =>
    right
    rw [show ss A w frame actor t (actor t) = ss A w frame actor t i from rfl,
      ite_eq_right (by rw [hp]; simp)] at ha
    rw [hp, ite_eq_right (by simp), add_zero] at hst
    obtain ⟨h1, h2⟩ := Prod.mk.inj ha
    have hR : sR A w frame actor (t + 1) i = sR A w frame actor t i := by
      show (if _ then _ else _) = _
      rw [ite_eq_right (by rintro ⟨-, h⟩; rw [hp] at h; cases h)]
    have hreg : (fun d => (neighbourAt w frame (actor t) d).map (rg A w frame actor t)) =
        (fun d => (neighbourAt w frame i d).map
          (fun j => enc A w frame (sR A w frame actor t j) j)) := by
      funext d; congr 1; funext j; exact h.reg j
    rw [hreg, hst] at h2
    have hre := read_enc (A := A) hf (i := i) (R := sR A w frame actor t)
      (fun d j hj => ⟨h.near i d j hj, h.near j _ i (nb_symm hj)⟩)
    by_cases hall : ∀ d j, nb w i d = some j → sR A w frame actor t i ≤ sR A w frame actor t j
    · left
      exact ⟨rfl, hR, h1.trans (h.reg i), hall, h2.trans (hre.1 hall)⟩
    · right
      exact ⟨rfl, hR, h1.trans (h.reg i), hall, h2.trans (hre.2 hall)⟩

theorem sR_ne (t : ℕ) {i : Particle w} (h : i ≠ actor t) :
    sR A w frame actor (t + 1) i = sR A w frame actor t i := by
  show (if _ then _ else _) = _
  rw [ite_eq_right (fun h1 => h h1.1)]

theorem sR_mono (t : ℕ) (i : Particle w) :
    sR A w frame actor t i ≤ sR A w frame actor (t + 1) i := by
  show _ ≤ (if i = actor t ∧ (ss A w frame actor t i).pend then
    sR A w frame actor t i + 1 else sR A w frame actor t i)
  split_ifs
  · exact Nat.le_succ _
  · exact le_rfl

theorem sinv (hf : LegalFrames frame) (t : ℕ) : SInv A w frame actor t := by
  induction t with
  | zero =>
    have hs : ∀ i, ss A w frame actor 0 i =
        ⟨localInput w frame i, false, (0, A.init, A.init)⟩ := fun i =>
      (eS A).symm_apply_apply _
    have he : ∀ i, enc A w frame 0 i = (0, A.init, A.init) := by
      intro i
      show (((0 : ℕ) : ZMod 3), A.tw _ A.init, A.tw _ A.init) = _
      rw [A.init_tw]; simp
    constructor
    · intro i
      exact ((eR A).symm_apply_apply _).trans (he i).symm
    · intro i
      rw [hs]
      show _ = PS.mk _ false (enc A w frame (0 + if false = true then 1 else 0) i)
      rw [ite_eq_right (by simp), add_zero, he]
    · intro i h; rw [hs] at h; cases h
    · intro i d j _; exact Nat.zero_le _
  | succ t ih =>
    have hc := act_cases hf ih
    simp only at hc
    constructor
    · intro i
      by_cases hi : i = actor t
      · subst hi
        rcases hc with ⟨-, h1, h2, -⟩ | ⟨-, h1, h2, -⟩ | ⟨-, h1, h2, -⟩ <;> rw [h1, h2]
      · rw [(rs_ne A w frame actor t hi).1, sR_ne t hi]; exact ih.reg i
    · intro i
      by_cases hi : i = actor t
      · subst hi
        rcases hc with ⟨-, h1, -, h2⟩ | ⟨-, h1, -, -, h2⟩ | ⟨-, h1, -, -, h2⟩ <;>
          rw [h1, h2] <;> simp
      · rw [(rs_ne A w frame actor t hi).2, sR_ne t hi]; exact ih.st i
    · intro i hp d j hj
      have hm := sR_mono (A := A) (frame := frame) (actor := actor) t j
      by_cases hi : i = actor t
      · subst hi
        rcases hc with ⟨-, h1, -, h2⟩ | ⟨-, h1, -, h3, h2⟩ | ⟨-, h1, -, -, h2⟩
        · rw [h2] at hp; cases hp
        · rw [h1]; exact (h3 d j hj).trans hm
        · rw [h2] at hp; cases hp
      · rw [(rs_ne A w frame actor t hi).2] at hp
        rw [sR_ne t hi]
        exact (ih.wait i hp d j hj).trans hm
    · intro i d j hj
      have hm := sR_mono (A := A) (frame := frame) (actor := actor) t i
      have hn := ih.near i d j hj
      by_cases hi : j = actor t
      · subst hi
        rcases hc with ⟨hp, h1, -⟩ | ⟨-, h1, -⟩ | ⟨-, h1, -⟩
        · have := ih.wait _ hp _ i (nb_symm hj); omega
        · omega
        · omega
      · rw [sR_ne t hi]; omega

/-- Two epochs per synchronous round. -/
theorem epoch_round (h : Admitted w frame actor) (e : ℕ) :
    ∀ i, e ≤ sR A w frame actor (boundary h.fair (2 * e)) i := by
  have hmon : ∀ {a b : ℕ}, a ≤ b → ∀ i, sR A w frame actor a i ≤ sR A w frame actor b i := by
    intro a b hab i
    induction b, hab using Nat.le_induction with
    | base => exact le_rfl
    | succ b _ ih => exact ih.trans (sR_mono b i)
  induction e with
  | zero => intro i; exact Nat.zero_le _
  | succ e ih =>
    intro i
    obtain ⟨-, hs1⟩ := boundary_spec h.fair (2 * e)
    obtain ⟨-, hs2⟩ := boundary_spec h.fair (2 * e + 1)
    set b0 := boundary h.fair (2 * e)
    set b1 := boundary h.fair (2 * e + 1)
    have hge : ∀ t, b0 ≤ t → ∀ j, e ≤ sR A w frame actor t j := fun t ht j =>
      (ih j).trans (hmon ht j)
    have hserve : ∀ t, b0 ≤ t → actor t = i → e + 1 ≤ sR A w frame actor (t + 1) i ∨
        (ss A w frame actor (t + 1) i).pend = true := by
      intro t ht hi
      have hc := act_cases h.legal (sinv (A := A) h.legal t) (actor := actor)
      simp only [hi] at hc
      have h0 := hge t ht i
      rcases hc with ⟨-, h1, -⟩ | ⟨-, h1, -, -, h2⟩ | ⟨-, h1, -, h3, -⟩
      · left; omega
      · right; rw [h2]
      · left
        push Not at h3
        obtain ⟨d, j, -, hj⟩ := h3
        have := hge t ht j
        omega
    have hkeep : ∀ t, b0 ≤ t → (e + 1 ≤ sR A w frame actor t i ∨
        (ss A w frame actor t i).pend = true) → (e + 1 ≤ sR A w frame actor (t + 1) i ∨
        (ss A w frame actor (t + 1) i).pend = true) := by
      intro t ht hx
      by_cases hi : actor t = i
      · exact hserve t ht hi
      · rw [(rs_ne A w frame actor t (Ne.symm hi)).2, sR_ne t (Ne.symm hi)]; exact hx
    obtain ⟨t1, ht1, ht1', hi1⟩ := hs1 i
    obtain ⟨t2, ht2, ht2', hi2⟩ := hs2 i
    have hx : e + 1 ≤ sR A w frame actor t2 i ∨ (ss A w frame actor t2 i).pend = true := by
      have : t1 + 1 ≤ t2 := by omega
      induction t2, this using Nat.le_induction with
      | base => exact hserve t1 ht1 hi1
      | succ t ht iht => exact hkeep t (by omega) (by
          -- the statement at `t` by a separate induction
          have : ∀ s, t1 + 1 ≤ s → (e + 1 ≤ sR A w frame actor s i ∨
              (ss A w frame actor s i).pend = true) := by
            intro s hs
            induction s, hs using Nat.le_induction with
            | base => exact hserve t1 ht1 hi1
            | succ s hs ihs => exact hkeep s (by omega) ihs
          exact this t ht)
    have hfin : e + 1 ≤ sR A w frame actor (t2 + 1) i := by
      rcases hx with hx | hx
      · exact hx.trans (sR_mono t2 i)
      · have hc := act_cases h.legal (sinv (A := A) h.legal t2) (actor := actor)
        simp only [hi2] at hc
        have h0 := hge t2 (by omega) i
        rcases hc with ⟨-, h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩
        · omega
        · rw [hx] at h1; cases h1
        · rw [hx] at h1; cases h1
    exact hfin.trans (hmon (by show t2 + 1 ≤ boundary h.fair (2 * e + 1 + 1); omega) i)

/-- **The synchroniser theorem.**  If the outputs of `A` have settled to `L` after `T` rounds, the
outcomes of `prog A` have settled to `L` after `2 T` epochs, on every admitted run. -/
theorem prog_settles {T : ℕ} {L : Particle w → Bool}
    (hA : ∀ t, T ≤ t → ∀ v, A.out (A.run w t v) = fun _ => L v)
    (h : Admitted w frame actor) :
    ∀ t, boundary h.fair (2 * T) ≤ t → ∀ i,
      outcomeOf (prog A) w frame actor t i.val = some (L i) := by
  intro t ht i
  have hmon : sR A w frame actor (boundary h.fair (2 * T)) i ≤ sR A w frame actor t i := by
    induction t, ht using Nat.le_induction with
    | base => exact le_rfl
    | succ b _ ih => exact ih.trans (sR_mono b i)
  have hT := (epoch_round (A := A) h T i).trans hmon
  rw [outcomeOf_particle]
  show some (A.out (ss A w frame actor t i).dat.2.1 0) = _
  rw [(sinv h.legal t).st i]
  show some (A.out (A.tw _ (A.run w _ i)) 0) = _
  rw [A.out_tw, hA _ (by omega)]

end Async

/-! ## 5. The first three stages: one root per direction -/

theorem z3i {a b : ℤ} (h1 : a ≤ b + 1) (h2 : b ≤ a + 1) :
    ((a : ZMod 3) = (b : ZMod 3) + 1 ↔ a = b + 1) := by
  have d1 : ∀ x : ZMod 3, x ≠ x + 1 := by decide
  have d2 : ∀ x : ZMod 3, x ≠ x + 1 + 1 := by decide
  rcases (by omega : a = b ∨ a = b + 1 ∨ b = a + 1) with rfl | rfl | rfl
  · exact ⟨fun h => absurd h (d1 _), fun h => by omega⟩
  · push_cast; exact ⟨fun _ => rfl, fun _ => rfl⟩
  · push_cast; exact ⟨fun h => absurd h (d2 _), fun h => by omega⟩

/-- The outputs have settled to `α` from round `T` on. -/
def Settles {O : Type} (A : Net O) (w : World) (T : ℕ) (α : Particle w → ZMod 6 → O) : Prop :=
  ∀ t, T ≤ t → ∀ v, A.out (A.run w t v) = α v

/-- The run of an automaton whose channels are idle. -/
noncomputable def prun {I O : Type} (B : BNet I O) (w : World) (i : Particle w → ZMod 6 → I) :
    ℕ → Particle w → ZMod 6 → B.X
  | 0 => fun v => B.ini (i v)
  | t + 1 => fun v => B.app (prun B w i t v) (fun d => (nb w v d).map (prun B w i t))
      (fun _ => B.q0)

theorem prun_run {I O : Type} (B : BNet I O) (w : World) (i : Particle w → ZMod 6 → I)
    (h : ∀ s, B.emit s = some B.q0) : B.Run w i (prun B w i) (fun _ _ => B.q0) where
  start _ := rfl
  next _ _ := rfl
  some _ _ := ⟨anyParticle w, h _⟩
  uniq _ _ _ _ hq := (Option.some.inj ((h _).symm.trans hq)).symm

/-- The idle first automaton. -/
def idle : Net (ZMod 3) where
  σ := Unit
  fin := inferInstance
  tw _ s := s
  init := ()
  step _ _ := ()
  out _ _ := 0
  tw_tw _ _ _ := rfl
  init_tw _ := rfl
  step_tw _ _ _ := rfl
  out_tw _ _ _ := rfl

/-- Some neighbour is larger by one. -/
def Upp (c : ZMod 6 → ℤ) (a : ZMod 3 × Bool) (N : ZMod 6 → Option (ZMod 6 → ZMod 3 × Bool)) :
    Prop :=
  ∃ e u, N e = some u ∧ (u 0).1 + (c e : ZMod 3) = a.1 + 1

/-- Max-gossip along the height differences `c`, stored modulo three relative to the own height;
the flag tells whether the own value never increased. -/
noncomputable def gos (c : ZMod 6 → ℤ) : BNet (ZMod 3) Bool where
  X := ZMod 3 × Bool
  Sym := Unit
  finX := inferInstance
  finS := inferInstance
  q0 := ()
  init e := (e, true)
  emit _ := some ()
  step s N _ := if Upp c (s 0) N then
    ((s 0).1 + 1, false) else s 0
  out s := (s 0).2

/-- Decay: outside the marked set, a particle without a larger neighbour decreases by one. -/
noncomputable def dec (c : ZMod 6 → ℤ) : BNet Bool (ZMod 3) where
  X := ZMod 3 × Bool
  Sym := Unit
  finX := inferInstance
  finS := inferInstance
  q0 := ()
  init b := (0, b)
  emit _ := some ()
  step s N _ := if (s 0).2 = false ∧ ¬ Upp c (s 0) N then
    ((s 0).1 - 1, false) else s 0
  out s := (s 0).1

/-- `h δ` is a height whose differences in relative direction `e` are `c e`. -/
def Height (c : ZMod 6 → ℤ) (h : ZMod 6 → Node → ℤ) : Prop :=
  (∀ e, c e ≤ 1) ∧ ∀ δ x e, h δ (x + dirVec (δ + e)) = h δ x + c e

theorem Height.lip {c : ZMod 6 → ℤ} {h : ZMod 6 → Node → ℤ} (hh : Height c h) {w : World}
    (δ : ZMod 6) (v : Particle w) (d : ZMod 6) (u : Particle w) (hu : nb w v d = some u) :
    h δ u.val ≤ h δ v.val + 1 := by
  rw [nb_eq_some.1 hu, show d = δ + (d - δ) by ring, hh.2]
  have := hh.1 (d - δ)
  omega

/-- The local test for a larger neighbour, in the frame of direction `δ`. -/
def Up (c : ZMod 6 → ℤ) {w : World} (δ : ZMod 6) (s : Particle w → ZMod 6 → ZMod 3 × Bool)
    (v : Particle w) : Prop :=
  Upp c (sh δ (s v) 0) (fun e => ((nb w v (δ + e)).map s).map (sh δ))

/-- The local test for a larger neighbour is correct. -/
theorem test_iff {c : ZMod 6 → ℤ} {h : ZMod 6 → Node → ℤ} (hh : Height c h) {w : World}
    (δ : ZMod 6) (G : Particle w → ℤ)
    (hG : ∀ v d u, nb w v d = some u → G u ≤ G v + 1)
    (s : Particle w → ZMod 6 → ZMod 3 × Bool)
    (hs : ∀ v, (s v δ).1 = ((G v - h δ v.val : ℤ) : ZMod 3)) (v : Particle w) :
    Up c δ s v ↔ ∃ d u, nb w v d = some u ∧ G u = G v + 1 := by
  have key : ∀ e u, nb w v (δ + e) = some u →
      ((s u δ).1 + (c e : ZMod 3) = (s v δ).1 + 1 ↔ G u = G v + 1) := by
    intro e u hu
    rw [hs, hs, ← z3i (hG v _ u hu) (hG u _ v (nb_symm hu)), nb_eq_some.1 hu, hh.2]
    push_cast
    constructor
    · intro h1; linear_combination h1
    · intro h1; linear_combination h1
  constructor
  · rintro ⟨e, f, hf, h1⟩
    obtain ⟨g, hg, rfl⟩ := Option.map_eq_some_iff.1 hf
    obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.1 hg
    refine ⟨_, u, hu, (key e u hu).1 ?_⟩
    simpa [sh] using h1
  · rintro ⟨d, u, hu, h1⟩
    have hu' : nb w v (δ + (d - δ)) = some u := by rw [add_sub_cancel]; exact hu
    refine ⟨d - δ, sh δ (s u), by beta_reduce; rw [hu']; rfl, ?_⟩
    simpa [sh] using (key _ u hu').2 h1

/-- The run of the gossip automaton. -/
noncomputable def gR (c : ZMod 6 → ℤ) (w : World) (i : Particle w → ZMod 6 → ZMod 3) :
    ℕ → Particle w → ZMod 6 → ZMod 3 × Bool := prun (gos c) w i

/-- The run of the decay automaton. -/
noncomputable def eR' (c : ZMod 6 → ℤ) (w : World) (i : Particle w → ZMod 6 → Bool) :
    ℕ → Particle w → ZMod 6 → ZMod 3 × Bool := prun (dec c) w i

theorem gos_step (c : ZMod 6 → ℤ) (w : World) (i : Particle w → ZMod 6 → ZMod 3) (t : ℕ)
    (v : Particle w) (δ : ZMod 6) : gR c w i (t + 1) v δ =
      if Up c δ (gR c w i t) v then ((sh δ (gR c w i t v) 0).1 + 1, false)
      else sh δ (gR c w i t v) 0 := rfl

theorem dec_step (c : ZMod 6 → ℤ) (w : World) (i : Particle w → ZMod 6 → Bool) (t : ℕ)
    (v : Particle w) (δ : ZMod 6) : eR' c w i (t + 1) v δ =
      if (sh δ (eR' c w i t v) 0).2 = false ∧ ¬ Up c δ (eR' c w i t) v then
        ((sh δ (eR' c w i t v) 0).1 - 1, false)
      else sh δ (eR' c w i t v) 0 := rfl

theorem sh_zero {X : Type} (δ : ZMod 6) (f : ZMod 6 → X) : sh δ f 0 = f δ := by
  unfold sh; rw [add_zero]

noncomputable def gG {w : World} (G0 : Particle w → ℤ) : ℕ → Particle w → ℤ
  | 0 => G0
  | t + 1 => fun v => if ∃ d u, nb w v d = some u ∧ gG G0 t u = gG G0 t v + 1 then
      gG G0 t v + 1 else gG G0 t v

/-- **Gossip stage**: it settles on the particles of maximal value. -/
theorem gos_settles {c : ZMod 6 → ℤ} {h : ZMod 6 → Node → ℤ} (hh : Height c h) (w : World)
    (i : Particle w → ZMod 6 → ZMod 3) (G0 : ZMod 6 → Particle w → ℤ)
    (hi : ∀ v δ, i v δ = ((G0 δ v - h δ v.val : ℤ) : ZMod 3))
    (hG : ∀ δ v d u, nb w v d = some u → G0 δ u ≤ G0 δ v + 1) :
    ∀ j, num w * num w + 1 ≤ j → ∀ v, (gos c).ou (prun (gos c) w i j v) =
      fun δ => decide (∀ u, G0 δ u ≤ G0 δ v) := by
  have hne : Nonempty (Particle w) := ⟨anyParticle w⟩
  choose a ha using fun δ => Finite.exists_max (G0 δ)
  have hgos := fun δ => gossip (gG (G0 δ)) (hG δ) (fun t v => rfl) (G0 δ (a δ)) (ha δ) (a δ) rfl
  have hinv : ∀ t v δ, gR c w i t v δ =
      (((gG (G0 δ) t v - h δ v.val : ℤ) : ZMod 3), decide (gG (G0 δ) t v = G0 δ v)) := by
    intro t
    induction t with
    | zero =>
      intro v δ
      show (i v δ, true) = _
      rw [hi]; simp [gG]
    | succ t ih =>
      intro v δ
      obtain ⟨hl, -, hm, -⟩ := hgos δ
      have htest := test_iff hh δ (gG (G0 δ) t) (hl t) (gR c w i t)
        (fun v => by rw [ih]) v
      have hge : G0 δ v ≤ gG (G0 δ) t v := by
        clear htest ih
        induction t with
        | zero => exact le_rfl
        | succ t iht => exact iht.trans (hm t v)
      have hv0 := sh_zero δ (gR c w i t v)
      rw [gos_step]
      by_cases hc : ∃ d u, nb w v d = some u ∧ gG (G0 δ) t u = gG (G0 δ) t v + 1
      · have e1 : gG (G0 δ) (t + 1) v = gG (G0 δ) t v + 1 := ite_eq_left hc
        rw [ite_eq_left (htest.2 hc), hv0, ih, e1]
        refine Prod.ext ?_ ?_
        · push_cast; ring
        · symm; simp only [decide_eq_false_iff_not]; omega
      · have e1 : gG (G0 δ) (t + 1) v = gG (G0 δ) t v := ite_eq_right hc
        rw [ite_eq_right (fun h => hc (htest.1 h)), hv0, ih, e1]
  intro j hj v
  funext δ
  obtain ⟨-, -, -, hM⟩ := hgos δ
  show (sh δ (gR c w i j v) 0).2 = _
  rw [sh_zero, hinv, hM j hj v]
  simp only [decide_eq_decide]
  constructor
  · intro h1 u; rw [← h1]; exact ha δ u
  · intro h1; exact le_antisymm (h1 (a δ)) (ha δ v)

noncomputable def dF {w : World} (Y : Particle w → Prop) (F0 : Particle w → ℤ) :
    ℕ → Particle w → ℤ
  | 0 => F0
  | t + 1 => fun v => if ¬ Y v ∧ ¬ ∃ d u, nb w v d = some u ∧ dF Y F0 t u = dF Y F0 t v + 1 then
      dF Y F0 t v - 1 else dF Y F0 t v

/-- **Decay stage**: it settles on a field that equals the height on `Y` and has its maxima
in `Y`. -/
theorem dec_settles {c : ZMod 6 → ℤ} {h : ZMod 6 → Node → ℤ} (hh : Height c h) (w : World)
    (i : Particle w → ZMod 6 → Bool) (hY : ∀ δ, ∃ v, i v δ = true) :
    ∃ F : ZMod 6 → Particle w → ℤ,
      (∀ δ v d u, nb w v d = some u → F δ u ≤ F δ v + 1) ∧
      (∀ δ v, i v δ = true → F δ v = h δ v.val) ∧
      (∀ δ v, ¬ i v δ = true → ∃ u, F δ u = F δ v + 1) ∧
      ∀ j, 2 * (num w * num w) + 1 ≤ j → ∀ v, (dec c).ou (prun (dec c) w i j v) =
        fun δ => ((F δ v - h δ v.val : ℤ) : ZMod 3) := by
  let D : ZMod 6 → ℕ → Particle w → ℤ := fun δ => dF (fun v => i v δ = true) (fun v => h δ v.val)
  choose y0 hy0 using hY
  have hd := fun δ => decay (D δ) (fun v => i v δ = true) (y0 δ) (hy0 δ) (hh.lip δ)
    (fun t v => rfl)
  have hinv : ∀ t v δ, eR' c w i t v δ =
      (((D δ t v - h δ v.val : ℤ) : ZMod 3), i v δ) := by
    intro t
    induction t with
    | zero =>
      intro v δ
      show ((0 : ZMod 3), i v δ) = _
      have : D δ 0 v = h δ v.val := rfl
      rw [this]; simp
    | succ t ih =>
      intro v δ
      have htest := test_iff hh δ (D δ t) ((hd δ).1 t) (eR' c w i t)
        (fun v => by rw [ih]) v
      have hv0 := sh_zero δ (eR' c w i t v)
      rw [dec_step]
      by_cases hc : ¬ i v δ = true ∧ ¬ ∃ d u, nb w v d = some u ∧ D δ t u = D δ t v + 1
      · have e1 : D δ (t + 1) v = D δ t v - 1 := ite_eq_left hc
        have e2 : (sh δ (eR' c w i t v) 0).2 = false := by rw [hv0, ih]; simpa using hc.1
        · rw [ite_eq_left ⟨e2, fun h => hc.2 (htest.1 h)⟩, hv0, ih, e1]
          refine Prod.ext ?_ ?_
          · push_cast; ring
          · symm; simpa using hc.1
      · have e1 : D δ (t + 1) v = D δ t v := ite_eq_right hc
        have e2 : ¬ ((sh δ (eR' c w i t v) 0).2 = false ∧ ¬ Up c δ (eR' c w i t) v) := by
          rintro ⟨h3, h4⟩
          rw [hv0, ih] at h3
          exact hc ⟨by simpa using h3, fun h2 => h4 (htest.2 h2)⟩
        rw [ite_eq_right e2, hv0, ih, e1]
  let T := 2 * (num w * num w) + 1
  refine ⟨fun δ => D δ T, fun δ => (hd δ).1 T, fun δ v hv => (hd δ).2.1 T v hv, ?_, ?_⟩
  · intro δ v hv
    obtain ⟨-, u, -, hu⟩ := (hd δ).2.2 T le_rfl v hv
    exact ⟨u, hu⟩
  · intro j hj v
    funext δ
    have hcon : D δ j = D δ T := by
      induction j, hj using Nat.le_induction with
      | base => rfl
      | succ j hj ih =>
        rw [← ih]
        funext x
        exact ite_eq_right (fun hc => hc.2 ((hd δ).2.2 j hj x hc.1))
    show (sh δ (eR' c w i j v) 0).1 = _
    rw [sh_zero, hinv, hcon]

/-- Axial coordinates in the frame whose first axis is direction `δ` are `rot (-δ) x`
(the rotation `rot` is in `Lemmas/Rotate60.lean`). -/
theorem rot_neg_dir (δ e : ZMod 6) : rot (-δ) (dirVec (δ + e)) = dirVec e := by
  rw [rot_dir]; congr 1; ring

def h1 (δ : ZMod 6) (x : Node) : ℤ := (rot (-δ) x).1
def h2 (δ : ZMod 6) (x : Node) : ℤ := (rot (-δ) x).2
def c1 (e : ZMod 6) : ℤ := (dirVec e).1
def c2 (e : ZMod 6) : ℤ := (dirVec e).2

theorem height1 : Height c1 h1 :=
  ⟨by unfold c1; decide, fun δ x e => by unfold h1 c1; rw [rot_add, rot_neg_dir]; rfl⟩
theorem height2 : Height c2 h2 :=
  ⟨by unfold c2; decide, fun δ x e => by unfold h2 c2; rw [rot_add, rot_neg_dir]; rfl⟩

/-- `v` is lexicographically maximal in the frame of `δ`. -/
def Lex (w : World) (δ : ZMod 6) (v : Particle w) : Prop :=
  (∀ u : Particle w, h1 δ u.val ≤ h1 δ v.val) ∧
    ∀ u : Particle w, h1 δ u.val = h1 δ v.val → h2 δ u.val ≤ h2 δ v.val

/-- The automaton that elects one root per direction. -/
noncomputable def roots : Net Bool := comp (comp (comp idle (gos c1)) (dec c2)) (gos c2)

theorem roots_settles (w : World) :
    Settles roots w (7 * (num w * num w) + 6) (fun v δ => decide (Lex w δ v)) := by
  have hne : Nonempty (Particle w) := ⟨anyParticle w⟩
  have s1 : Settles (comp idle (gos c1)) w (2 * (num w * num w) + 2)
      (fun v δ => decide (∀ u : Particle w, h1 δ u.val ≤ h1 δ v.val)) := by
    intro t ht v
    exact comp_plain (A := idle) (B := gos c1) (w := w) (α := fun _ _ => 0) (TA := 0)
      (fun _ => rfl) (prun_run (gos c1) w _ (fun _ => rfl)) (fun _ _ _ => rfl)
      (gos_settles height1 w (fun _ _ => 0) (fun δ v => h1 δ v.val) (fun v δ => by simp)
        (fun δ => height1.lip δ)) t (by omega) v
  obtain ⟨F, hF1, hF2, hF3, hF4⟩ := dec_settles height2 w
    (fun v δ => decide (∀ u : Particle w, h1 δ u.val ≤ h1 δ v.val)) (fun δ => by
      obtain ⟨a, ha⟩ := Finite.exists_max (fun v : Particle w => h1 δ v.val)
      exact ⟨a, by simpa using ha⟩)
  have s2 : Settles (comp (comp idle (gos c1)) (dec c2)) w (5 * (num w * num w) + 4)
      (fun v δ => ((F δ v - h2 δ v.val : ℤ) : ZMod 3)) := by
    intro t ht v
    exact comp_plain (fun _ => rfl) (prun_run (dec c2) w _ (fun _ => rfl)) s1 hF4 t (by omega) v
  intro t ht v
  have := comp_plain (fun _ => rfl) (prun_run (gos c2) w _ (fun _ => rfl)) s2
    (gos_settles height2 w _ F (fun v δ => rfl) hF1) t (by omega) v
  refine this.trans ?_
  funext δ
  have hto : ∀ v, (∀ u, F δ u ≤ F δ v) → Lex w δ v := by
    intro v hv
    have hvY : ∀ u : Particle w, h1 δ u.val ≤ h1 δ v.val := by
      by_contra hc
      obtain ⟨u, hu⟩ := hF3 δ v (by simpa using hc)
      have := hv u; omega
    refine ⟨hvY, fun u hu => ?_⟩
    have e1 := hF2 δ v (by simpa using hvY)
    have e2 := hF2 δ u (by simpa [hu] using hvY)
    have := hv u; omega
  simp only [decide_eq_decide]
  refine ⟨hto v, fun hv => ?_⟩
  obtain ⟨a, ha⟩ := Finite.exists_max (F δ)
  have hl := hto a ha
  have e0 : h1 δ a.val = h1 δ v.val := le_antisymm (hv.1 a) (hl.1 v)
  have e1 := hF2 δ v (by simpa using hv.1)
  have e2 := hF2 δ a (by simpa using hl.1)
  have := hv.2 a e0
  intro u
  have := ha u; omega

/-! ## 6. The depth-first walk of one direction -/

/-- Per-direction walk state: visited, parent port, token with its next move. -/
@[ext] structure DL where
  vis : Bool
  par : Option (ZMod 6)
  tok : Option (Option (ZMod 6))

namespace DL

/-- A token arrives travelling in relative direction `e`. -/
def Arr (N : ZMod 6 → Option DL) (e : ZMod 6) : Prop :=
  ∃ u, N (e + 3) = some u ∧ u.tok = some (some e)

def Hold (s : DL) (N : ZMod 6 → Option DL) : Prop := s.tok = some none ∨ ∃ e, Arr N e

/-- The next move: an unvisited neighbour if there is one, the parent otherwise. -/
noncomputable def move (N : ZMod 6 → Option DL) (p : Option (ZMod 6)) : Option (ZMod 6) :=
  if (pickO (fun e => ∃ u, N e = some u ∧ u.vis = false)).isSome then
    pickO (fun e => ∃ u, N e = some u ∧ u.vis = false) else p

noncomputable def newPar (s : DL) (N : ZMod 6 → Option DL) : Option (ZMod 6) :=
  if s.vis = false ∧ s.Hold N then (pickO (Arr N)).map (· + 3) else s.par

noncomputable def step (s : DL) (N : ZMod 6 → Option DL) : DL :=
  ⟨s.vis || decide (s.Hold N), s.newPar N, if s.Hold N then some (move N (s.newPar N)) else none⟩

end DL

section Walk
variable (w : World) (δ : ZMod 6) (x : Particle w)

/-- The walk of direction `δ` from the root `x`. -/
noncomputable def dR : ℕ → Particle w → DL
  | 0 => fun v => if v = x then ⟨true, none, some none⟩ else ⟨false, none, none⟩
  | t + 1 => fun v => (dR t v).step (fun e => (nb w v (δ + e)).map (dR t))

variable {w δ x}

theorem nb_ne {v u : Particle w} {d : ZMod 6} (h : nb w v d = some u) : u ≠ v := by
  rintro rfl
  have := nb_eq_some.1 h
  exact dirVec_ne_zero d (by simpa using this)

/-- One step of the walk: the token moves from `p` to `q`. -/
theorem dR_next {j : ℕ} {p q : Particle w} {m : Option (ZMod 6)}
    (htok : ∀ v, (dR w δ x j v).tok = if v = p then some m else none)
    (hp : (dR w δ x j p).vis = true)
    (h0 : m = none → q = p) (h1 : ∀ e, m = some e → nb w p (δ + e) = some q) :
    (∀ v, v ≠ q → dR w δ x (j + 1) v = ⟨(dR w δ x j v).vis, (dR w δ x j v).par, none⟩) ∧
    ∃ P, dR w δ x (j + 1) q =
        ⟨true, P, some (DL.move (fun e => (nb w q (δ + e)).map (dR w δ x j)) P)⟩ ∧
      ((dR w δ x j q).vis = true → P = (dR w δ x j q).par) ∧
      ((dR w δ x j q).vis = false → ∃ e, m = some e ∧ P = some (e + 3)) := by
  have harr : ∀ v e, DL.Arr (fun e => (nb w v (δ + e)).map (dR w δ x j)) e ↔
      m = some e ∧ v = q := by
    intro v e
    constructor
    · rintro ⟨u, hu, ht⟩
      obtain ⟨u, hu', rfl⟩ := Option.map_eq_some_iff.1 hu
      rw [htok] at ht
      split_ifs at ht with hup
      subst hup
      have hm := Option.some.inj ht
      refine ⟨hm, ?_⟩
      have h3 := nb_symm hu'
      rw [show δ + (e + 3) + 3 = δ + e by
        rw [add_assoc, add_assoc, show (3 : ZMod 6) + 3 = 0 by decide, add_zero]] at h3
      rw [h1 e hm] at h3
      exact (Option.some.inj h3).symm
    · rintro ⟨hm, rfl⟩
      refine ⟨dR w δ x j p, ?_, ?_⟩
      · have := nb_symm (h1 e hm)
        rw [add_assoc] at this
        show (nb w v (δ + (e + 3))).map _ = _
        rw [this]; rfl
      · rw [htok, ite_eq_left rfl, hm]
  have hhold : ∀ v, (dR w δ x j v).Hold (fun e => (nb w v (δ + e)).map (dR w δ x j)) ↔ v = q := by
    intro v
    unfold DL.Hold
    simp only [harr, htok]
    constructor
    · rintro (h | ⟨e, -, h⟩)
      · split_ifs at h with hv
        rw [hv, h0 (Option.some.inj h)]
      · exact h
    · intro hv
      cases hm : m with
      | none => left; rw [ite_eq_left (by rw [hv, h0 hm])]
      | some e => right; exact ⟨e, rfl, hv⟩
  constructor
  · intro v hv
    have hn : ¬ _ := fun h => hv ((hhold v).1 h)
    show DL.step _ _ = _
    unfold DL.step DL.newPar
    rw [ite_eq_right hn, ite_eq_right (fun h => hn h.2), decide_eq_false hn, Bool.or_false]
  · have hy := (hhold q).2 rfl
    refine ⟨(dR w δ x j q).newPar (fun e => (nb w q (δ + e)).map (dR w δ x j)), ?_, ?_, ?_⟩
    · show DL.step _ _ = _
      unfold DL.step
      rw [ite_eq_left hy, decide_eq_true hy, Bool.or_true]
    · intro hv
      unfold DL.newPar
      rw [ite_eq_right (by rw [hv]; simp)]
    · intro hv
      cases hm : m with
      | none => rw [h0 hm, hp] at hv; cases hv
      | some e =>
        refine ⟨e, rfl, ?_⟩
        unfold DL.newPar
        rw [ite_eq_left ⟨hv, hy⟩]
        obtain ⟨e', he'⟩ := Option.isSome_iff_exists.1 (pickO_isSome ⟨e, (harr q e).2 ⟨hm, rfl⟩⟩)
        have := (harr q e').1 (pickO_some he')
        rw [hm] at this
        rw [he', Option.some.inj this.1]; rfl

/-- The stack of the walk, read off the parent ports. -/
def Chn (w : World) (δ : ZMod 6) (D : Particle w → DL) : Particle w → List (Particle w) → Prop
  | p, [] => (D p).par = none
  | p, q :: l => ∃ e, (D p).par = some e ∧ nb w p (δ + e) = some q ∧ Chn w δ D q l

theorem Chn_congr {D D' : Particle w → DL} : ∀ {l : List (Particle w)} {p : Particle w},
    (∀ v ∈ p :: l, (D' v).par = (D v).par) → Chn w δ D p l → Chn w δ D' p l
  | [], p, h, hc => by
    show _ = _; rw [h p (by simp)]; exact hc
  | q :: l, p, h, hc => by
    obtain ⟨e, h1, h2, h3⟩ := hc
    exact ⟨e, by rw [h p (by simp)]; exact h1, h2,
      Chn_congr (fun v hv => h v (List.mem_cons_of_mem _ hv)) h3⟩

noncomputable def nvis (D : Particle w → DL) : ℕ :=
  (Finset.univ.filter (fun v => (D v).vis = true)).card

theorem nvis_le (D : Particle w → DL) : nvis D ≤ num w := by
  rw [← card_particle]; exact Finset.card_le_univ _

/-- The invariant of the walk at time `j`. -/
structure DI (w : World) (δ : ZMod 6) (x : Particle w) (j : ℕ) (p : Particle w)
    (m : Option (ZMod 6)) (l : List (Particle w)) : Prop where
  tok : ∀ v, (dR w δ x j v).tok = if v = p then some m else none
  chain : Chn w δ (dR w δ x j) p l
  vis : ∀ v ∈ p :: l, (dR w δ x j v).vis = true
  closed : ∀ v, (dR w δ x j v).vis = true → v ∈ p :: l ∨
    ∀ d u, nb w v d = some u → (dR w δ x j u).vis = true
  valid : 1 ≤ j → (∃ e u, m = some e ∧ nb w p (δ + e) = some u ∧ (dR w δ x j u).vis = false) ∨
    ((∀ d u, nb w p d = some u → (dR w δ x j u).vis = true) ∧ m = (dR w δ x j p).par)
  start : j = 0 → m = none ∧ l = [] ∧ p = x ∧ nvis (dR w δ x j) = 1
  count : 1 ≤ j → m = none ∨ 2 * nvis (dR w δ x j) = j + l.length + 1

theorem DI_zero : DI w δ x 0 x none [] := by
  have hd : ∀ v, dR w δ x 0 v = if v = x then ⟨true, none, some none⟩ else ⟨false, none, none⟩ :=
    fun _ => rfl
  have hv : ∀ v, (dR w δ x 0 v).vis = true ↔ v = x := by
    intro v; rw [hd]; split_ifs with h <;> simp [h]
  constructor
  · intro v; rw [hd]; split_ifs <;> rfl
  · show (dR w δ x 0 x).par = none; rw [hd, ite_eq_left rfl]
  · intro v h; exact (hv v).2 (by simpa using h)
  · intro v h; left; simpa using (hv v).1 h
  · intro h; omega
  · intro _
    refine ⟨rfl, rfl, rfl, ?_⟩
    unfold nvis
    refine Finset.card_eq_one.2 ⟨x, ?_⟩
    ext v; simp [hv]
  · intro h; omega

/-- The new move is valid. -/
theorem valid_new {j : ℕ} {q : Particle w} {P : Option (ZMod 6)}
    (h1 : ∀ v, v ≠ q → dR w δ x (j + 1) v = ⟨(dR w δ x j v).vis, (dR w δ x j v).par, none⟩)
    (h2 : dR w δ x (j + 1) q =
      ⟨true, P, some (DL.move (fun e => (nb w q (δ + e)).map (dR w δ x j)) P)⟩) :
    (∃ e u, DL.move (fun e => (nb w q (δ + e)).map (dR w δ x j)) P = some e ∧
        nb w q (δ + e) = some u ∧ (dR w δ x (j + 1) u).vis = false) ∨
    ((∀ d u, nb w q d = some u → (dR w δ x (j + 1) u).vis = true) ∧
      DL.move (fun e => (nb w q (δ + e)).map (dR w δ x j)) P = (dR w δ x (j + 1) q).par) := by
  have hn : ∀ d u, nb w q d = some u → (dR w δ x (j + 1) u).vis = (dR w δ x j u).vis := by
    intro d u hu; rw [h1 u (nb_ne hu)]
  unfold DL.move
  cases hpk : pickO (fun e => ∃ u, (nb w q (δ + e)).map (dR w δ x j) = some u ∧ u.vis = false) with
  | some e =>
    left
    obtain ⟨u, hu, hv⟩ := pickO_some hpk
    obtain ⟨u, hu', rfl⟩ := Option.map_eq_some_iff.1 hu
    exact ⟨e, u, by simp, hu', by rw [hn _ u hu']; exact hv⟩
  | none =>
    right
    refine ⟨fun d u hu => ?_, by rw [h2]; simp⟩
    rw [hn d u hu]
    by_contra hc
    refine pickO_none hpk ⟨d - δ, dR w δ x j u, ?_, by simpa using hc⟩
    rw [add_sub_cancel, hu]; rfl

theorem nvis_same {j : ℕ} {q : Particle w} (hq : (dR w δ x j q).vis = true)
    (h1 : ∀ v, v ≠ q → dR w δ x (j + 1) v = ⟨(dR w δ x j v).vis, (dR w δ x j v).par, none⟩)
    (h2 : (dR w δ x (j + 1) q).vis = true) :
    ∀ v, (dR w δ x (j + 1) v).vis = (dR w δ x j v).vis := by
  intro v
  by_cases h : v = q
  · rw [h, h2, hq]
  · rw [h1 v h]

theorem DI_step {j : ℕ} {p : Particle w} {m : Option (ZMod 6)} {l : List (Particle w)}
    (h : DI w δ x j p m l) : ∃ q m' l', DI w δ x (j + 1) q m' l' ∧
      (m = none → q = p) ∧ (∀ e, m = some e → nb w p (δ + e) = some q) ∧
      (1 ≤ j → m = none → m' = none) := by
  have hpv := h.vis p (by simp)
  cases hm : m with
  | none =>
    subst hm
    have hl : l = [] := by
      rcases Nat.eq_zero_or_pos j with h0 | h0
      · exact (h.start h0).2.1
      · rcases h.valid h0 with ⟨e, u, he, -⟩ | ⟨-, hpar⟩
        · cases he
        · cases l with
          | nil => rfl
          | cons q l =>
            obtain ⟨e, he, -⟩ := h.chain
            rw [← hpar] at he; cases he
    subst hl
    obtain ⟨h1, P, h2, h3, -⟩ := dR_next h.tok hpv (q := p) (fun _ => rfl)
      (fun e he => (by cases he))
    have hP := h3 hpv
    have hsame := nvis_same hpv h1 (by rw [h2])
    have hval := valid_new h1 h2
    have hpn : P = none := hP.trans h.chain
    have hdone : 1 ≤ j → DL.move (fun e => (nb w p (δ + e)).map (dR w δ x j)) P = none := by
      intro h0
      rcases h.valid h0 with ⟨e, u, he, -⟩ | ⟨hall, -⟩
      · cases he
      · rcases hval with ⟨e, u, -, hu, hv⟩ | ⟨-, hv⟩
        · rw [hsame, hall _ u hu] at hv; cases hv
        · rw [hv, h2]; exact hpn
    refine ⟨p, _, [], ⟨?_, ?_, ?_, ?_, fun _ => hval, fun h => by omega, ?_⟩, fun _ => rfl,
      fun e he => (by cases he), fun h0 _ => hdone h0⟩
    · intro v
      by_cases hv : v = p
      · rw [hv, h2, ite_eq_left rfl]
      · rw [h1 v hv, ite_eq_right hv]
    · show (dR w δ x (j + 1) p).par = none; rw [h2]; exact hpn
    · intro v hv; rw [hsame]; exact h.vis v hv
    · intro v hv
      rw [hsame] at hv
      rcases h.closed v hv with hc | hc
      · exact Or.inl hc
      · exact Or.inr (fun d u hu => by rw [hsame]; exact hc d u hu)
    · intro _
      rcases Nat.eq_zero_or_pos j with h0 | h0
      · right
        have : nvis (dR w δ x (j + 1)) = nvis (dR w δ x j) := by
          unfold nvis; simp only [hsame]
        rw [this, (h.start h0).2.2.2, h0]; rfl
      · exact Or.inl (hdone h0)
  | some e =>
    subst hm
    have h0 : 1 ≤ j := by
      rcases Nat.eq_zero_or_pos j with h0 | h0
      · cases (h.start h0).1
      · exact h0
    have hcount : 2 * nvis (dR w δ x j) = j + l.length + 1 := by
      rcases h.count h0 with hc | hc
      · cases hc
      · exact hc
    rcases h.valid h0 with ⟨e', q, he, hq, hqv⟩ | ⟨hall, hpar⟩
    · -- push
      have he' : e' = e := (Option.some.inj he).symm
      subst he'
      obtain ⟨h1, P, h2, -, h4⟩ := dR_next h.tok hpv (q := q) (fun he => (by cases he))
        (fun e he => by rw [← Option.some.inj he]; exact hq)
      obtain ⟨e1, he1, hP⟩ := h4 hqv
      have : e1 = e' := (Option.some.inj he1).symm
      subst this
      have hmono : ∀ v, (dR w δ x j v).vis = true → (dR w δ x (j + 1) v).vis = true := by
        intro v hv
        by_cases hvq : v = q
        · rw [hvq, h2]
        · rw [h1 v hvq]; exact hv
      have hqn : ∀ v ∈ p :: l, v ≠ q := by
        rintro v hv rfl
        rw [h.vis v hv] at hqv; cases hqv
      refine ⟨q, _, p :: l, ⟨?_, ?_, ?_, ?_, fun _ => valid_new h1 h2, fun h => by omega, ?_⟩,
        fun he => (by cases he), fun e he => by rw [← Option.some.inj he]; exact hq,
        fun _ he => (by cases he)⟩
      · intro v
        by_cases hv : v = q
        · rw [hv, h2, ite_eq_left rfl]
        · rw [h1 v hv, ite_eq_right hv]
      · refine ⟨e1 + 3, by rw [h2]; exact hP, ?_, ?_⟩
        · rw [← add_assoc]; exact nb_symm hq
        · exact Chn_congr (fun v hv => by rw [h1 v (hqn v hv)]) h.chain
      · intro v hv
        rcases List.mem_cons.1 hv with rfl | hv
        · rw [h2]
        · exact hmono v (h.vis v hv)
      · intro v hv
        by_cases hvq : v = q
        · left; simp [hvq]
        · rw [h1 v hvq] at hv
          rcases h.closed v hv with hc | hc
          · exact Or.inl (List.mem_cons_of_mem _ hc)
          · exact Or.inr (fun d u hu => hmono u (hc d u hu))
      · intro _
        right
        have : nvis (dR w δ x (j + 1)) = nvis (dR w δ x j) + 1 := by
          unfold nvis
          rw [← Finset.card_insert_of_notMem (a := q) (by simp [hqv])]
          congr 1
          ext v
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
          by_cases hvq : v = q
          · simp [hvq, h2]
          · rw [h1 v hvq]; simp [hvq]
        rw [this, List.length_cons]; omega
    · -- pop
      cases l with
      | nil =>
        have : (dR w δ x j p).par = none := h.chain
        rw [this] at hpar; cases hpar
      | cons q l =>
        obtain ⟨e', he', hq, hch⟩ := h.chain
        rw [← hpar] at he'
        have : e' = e := (Option.some.inj he').symm
        subst this
        have hqv := h.vis q (by simp)
        obtain ⟨h1, P, h2, h3, -⟩ := dR_next h.tok hpv (q := q) (fun he => (by cases he))
          (fun e he => by rw [← Option.some.inj he]; exact hq)
        have hP := h3 hqv
        have hsame := nvis_same hqv h1 (by rw [h2])
        refine ⟨q, _, l, ⟨?_, ?_, ?_, ?_, fun _ => valid_new h1 h2, fun h => by omega, ?_⟩,
          fun he => (by cases he), fun e he => by rw [← Option.some.inj he]; exact hq,
          fun _ he => (by cases he)⟩
        · intro v
          by_cases hv : v = q
          · rw [hv, h2, ite_eq_left rfl]
          · rw [h1 v hv, ite_eq_right hv]
        · refine Chn_congr (fun v _ => ?_) hch
          by_cases hv : v = q
          · rw [hv, h2, hP]
          · rw [h1 v hv]
        · intro v hv; rw [hsame]; exact h.vis v (List.mem_cons_of_mem _ hv)
        · intro v hv
          rw [hsame] at hv
          rcases h.closed v hv with hc | hc
          · rcases List.mem_cons.1 hc with rfl | hc
            · exact Or.inr (fun d u hu => by rw [hsame]; exact hall d u hu)
            · exact Or.inl hc
          · exact Or.inr (fun d u hu => by rw [hsame]; exact hc d u hu)
        · intro _
          right
          have : nvis (dR w δ x (j + 1)) = nvis (dR w δ x j) := by
            unfold nvis; simp only [hsame]
          rw [this, hcount, List.length_cons]; omega

/-- **The walk.**  The token visits every node, one edge per step, and stops within `2 n` steps. -/
theorem walk (w : World) (δ : ZMod 6) (x : Particle w) :
    ∃ (pp : ℕ → Particle w) (mm : ℕ → Option (ZMod 6)),
      (∀ j v, (dR w δ x j v).tok = if v = pp j then some (mm j) else none) ∧ pp 0 = x ∧
      (∀ j, mm j = none → pp (j + 1) = pp j) ∧
      (∀ j e, mm j = some e → nb w (pp j) (δ + e) = some (pp (j + 1))) ∧
      (∀ j, 2 * num w ≤ j → mm j = none) ∧ ∀ v, ∃ j, pp j = v := by
  have hex : ∀ j, ∃ p m l, DI w δ x j p m l := by
    intro j
    induction j with
    | zero => exact ⟨x, none, [], DI_zero⟩
    | succ j ih =>
      obtain ⟨p, m, l, h⟩ := ih
      obtain ⟨q, m', l', h', -⟩ := DI_step h
      exact ⟨q, m', l', h'⟩
  choose pp mm ll hD using hex
  have huniq : ∀ {j p m l}, DI w δ x j p m l → p = pp j ∧ m = mm j := by
    intro j p m l h
    have h1 := h.tok p
    rw [ite_eq_left rfl, (hD j).tok p] at h1
    split_ifs at h1 with h2
    exact ⟨h2, (Option.some.inj h1).symm⟩
  have hnext : ∀ j, (mm j = none → pp (j + 1) = pp j) ∧
      (∀ e, mm j = some e → nb w (pp j) (δ + e) = some (pp (j + 1))) := by
    intro j
    obtain ⟨q, m', l', h', h1, h2, -⟩ := DI_step (hD j)
    obtain ⟨e1, -⟩ := huniq h'
    rw [← e1]; exact ⟨h1, h2⟩
  have hdone : ∀ j, 2 * num w ≤ j → mm j = none := by
    intro j hj
    have := num_pos w
    rcases (hD j).count (by omega) with h | h
    · exact h
    · have := nvis_le (dR w δ x j); omega
  have hvis : ∀ j v, (dR w δ x j v).vis = true → ∃ i, pp i = v := by
    intro j
    induction j with
    | zero =>
      intro v hv
      have h := (hD 0).closed v hv
      by_cases hvx : v = x
      · exact ⟨0, ((hD 0).start rfl).2.2.1.trans hvx.symm⟩
      · have : dR w δ x 0 v = ⟨false, none, none⟩ := ite_eq_right hvx
        rw [this] at hv; cases hv
    | succ j ih =>
      intro v hv
      by_cases hvp : v = pp (j + 1)
      · exact ⟨_, hvp.symm⟩
      · obtain ⟨h1, -⟩ := dR_next (hD j).tok ((hD j).vis _ (by simp)) (hnext j).1 (hnext j).2
        rw [h1 v hvp] at hv
        exact ih v hv
  refine ⟨pp, mm, fun j => (hD j).tok, ((hD 0).start rfl).2.2.1, fun j => (hnext j).1,
    fun j => (hnext j).2, hdone, ?_⟩
  intro v
  apply hvis (2 * num w) v
  have hpos := num_pos w
  have hm := hdone (2 * num w) le_rfl
  have hDj := hD (2 * num w)
  rcases hDj.valid (by omega) with ⟨e, u, he, -⟩ | ⟨hall, hpar⟩
  · rw [hm] at he; cases he
  · have hl : ll (2 * num w) = [] := by
      have hc := hDj.chain
      cases hll : ll (2 * num w) with
      | nil => rfl
      | cons q l =>
        rw [hll] at hc
        obtain ⟨e, he, -⟩ := hc
        rw [← hpar, hm] at he; cases he
    refine spread (fun v => (dR w δ x (2 * num w) v).vis = true)
      ⟨pp (2 * num w), hDj.vis _ (by simp)⟩ (fun a d u hu ha => ?_) v
    rcases hDj.closed a ha with hc | hc
    · rw [hl, List.mem_singleton] at hc
      rw [hc] at hu; exact hall d u hu
    · exact hc d u hu

end Walk

/-! ## 7. Six walks in lockstep -/

/-- State of the last stage, per direction: root flag, walk, still minimal, and for each relative
direction whether the two walks have met (anywhere; here). -/
@[ext] structure XS where
  ldr : Bool
  core : DL
  al : Bool
  cg : ZMod 6 → Bool
  cv : ZMod 6 → Bool

instance : Finite DL := by
  apply Finite.of_injective (fun s : DL => (s.vis, s.par, s.tok))
  intro s t h
  simp only [Prod.mk.injEq] at h
  exact DL.ext h.1 h.2.1 h.2.2

instance : Finite XS := by
  apply Finite.of_injective (fun s : XS => (s.ldr, s.core, s.al, s.cg, s.cv))
  intro s t h
  simp only [Prod.mk.injEq] at h
  exact XS.ext h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2

/-- Moves are compared by this key. -/
def key : Option (ZMod 6) → ℕ
  | none => 0
  | some e => e.val + 1

theorem key_inj {a b : Option (ZMod 6)} (h : key a = key b) : a = b := by
  cases a <;> cases b
  · rfl
  · simp [key] at h
  · simp [key] at h
  · simp only [key, Nat.add_right_cancel_iff] at h
    rw [ZMod.val_injective 6 h]

/-- The last stage: walk, flood the moves, keep the directions of minimal move word. -/
noncomputable def wal : BNet Bool Bool where
  X := XS
  Sym := Option (ZMod 6) × (ZMod 6 → Bool)
  finX := inferInstance
  finS := inferInstance
  q0 := (none, fun _ => false)
  init b := ⟨b, if b = true then ⟨true, none, some none⟩ else ⟨false, none, none⟩, true,
    fun _ => false, fun _ => false⟩
  emit s := (s 0).core.tok.map (fun m => (m, fun r => (s r).core.tok.isSome))
  step s N y := ⟨(s 0).ldr, (s 0).core.step (fun e => (N e).map (fun u => (u 0).core)),
    decide ((s 0).al = true ∧ ∀ r, (s r).al = true → key (y 0).1 ≤ key (y r).1),
    fun r => (s 0).cg r || (y 0).2 r,
    fun r => (s 0).cv r || ((s 0).core.tok.isSome && (s r).core.tok.isSome)⟩
  out s := decide (if ∃ δ r, r ≠ 0 ∧ (s δ).al = true ∧ (s (δ + r)).al = true ∧ (s δ).cg r = true
    then ∃ δ r, r ≠ 0 ∧ (s δ).al = true ∧ (s (δ + r)).al = true ∧ (s δ).cv r = true
    else ∃ δ, (s δ).al = true ∧ (s δ).ldr = true)

/-- The positions `pp` and moves `mm` of the six walks. -/
structure Walks (w : World) (x : ZMod 6 → Particle w) (pp : ZMod 6 → ℕ → Particle w)
    (mm : ZMod 6 → ℕ → Option (ZMod 6)) : Prop where
  tok : ∀ δ j v, (dR w δ (x δ) j v).tok = if v = pp δ j then some (mm δ j) else none
  zero : ∀ δ, pp δ 0 = x δ
  stay : ∀ δ j, mm δ j = none → pp δ (j + 1) = pp δ j
  go : ∀ δ j e, mm δ j = some e → nb w (pp δ j) (δ + e) = some (pp δ (j + 1))
  done : ∀ δ j, 2 * num w ≤ j → mm δ j = none
  cover : ∀ δ v, ∃ j, pp δ j = v

theorem exists_walks (w : World) (x : ZMod 6 → Particle w) : ∃ pp mm, Walks w x pp mm := by
  choose pp mm h using fun δ => walk w δ (x δ)
  exact ⟨pp, mm, fun δ => (h δ).1, fun δ => (h δ).2.1, fun δ => (h δ).2.2.1,
    fun δ => (h δ).2.2.2.1, fun δ => (h δ).2.2.2.2.1, fun δ => (h δ).2.2.2.2.2⟩

/-- Direction `δ` is still minimal after `j` steps. -/
def Al (mm : ZMod 6 → ℕ → Option (ZMod 6)) : ℕ → ZMod 6 → Prop
  | 0 => fun _ => True
  | j + 1 => fun δ => Al mm j δ ∧ ∀ r, Al mm j (δ + r) → key (mm δ j) ≤ key (mm (δ + r) j)

section Last
variable {w : World} {x : ZMod 6 → Particle w} {pp : ZMod 6 → ℕ → Particle w}
  {mm : ZMod 6 → ℕ → Option (ZMod 6)}

/-- The flooded symbols. -/
noncomputable def ys (pp : ZMod 6 → ℕ → Particle w) (mm : ZMod 6 → ℕ → Option (ZMod 6)) :
    ℕ → ZMod 6 → Option (ZMod 6) × (ZMod 6 → Bool) :=
  fun j δ => (mm δ j, fun r => decide (pp δ j = pp (δ + r) j))

/-- The run of the last stage. -/
noncomputable def xR (x : ZMod 6 → Particle w) (pp : ZMod 6 → ℕ → Particle w)
    (mm : ZMod 6 → ℕ → Option (ZMod 6)) : ℕ → Particle w → ZMod 6 → XS :=
  fun j v δ => ⟨decide (v = x δ), dR w δ (x δ) j v, decide (Al mm j δ),
    fun r => decide (∃ i, i < j ∧ pp δ i = pp (δ + r) i),
    fun r => decide (∃ i, i < j ∧ pp δ i = v ∧ pp (δ + r) i = v)⟩

theorem lt_succ_ex {P : ℕ → Prop} {j : ℕ} :
    (∃ i, i < j + 1 ∧ P i) ↔ (∃ i, i < j ∧ P i) ∨ P j := by
  constructor
  · rintro ⟨i, hi, hp⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | rfl
    · exact Or.inl ⟨i, h, hp⟩
    · exact Or.inr hp
  · rintro (⟨i, hi, hp⟩ | hp)
    · exact ⟨i, by omega, hp⟩
    · exact ⟨j, by omega, hp⟩

theorem tok_isSome (W : Walks w x pp mm) (δ : ZMod 6) (j : ℕ) (v : Particle w) :
    (dR w δ (x δ) j v).tok.isSome = decide (pp δ j = v) := by
  rw [W.tok]
  by_cases h : v = pp δ j
  · rw [ite_eq_left h]; simp [h]
  · rw [ite_eq_right h]
    symm; simpa using fun h' : pp δ j = v => h h'.symm

theorem emit_eq (W : Walks w x pp mm) (j : ℕ) (v : Particle w) (δ : ZMod 6) :
    wal.em (xR x pp mm j v) δ = if v = pp δ j then some (ys pp mm j δ) else none := by
  show ((sh δ (xR x pp mm j v) 0).core.tok).map _ = _
  rw [sh_zero]
  show ((dR w δ (x δ) j v).tok).map _ = _
  rw [W.tok]
  by_cases h : v = pp δ j
  · rw [ite_eq_left h, ite_eq_left h]
    show some (mm δ j, fun r => (dR w (δ + r) (x (δ + r)) j v).tok.isSome) = _
    unfold ys
    congr 2
    funext r
    rw [tok_isSome W, h]
    simp only [decide_eq_decide]
    exact eq_comm
  · rw [ite_eq_right h, ite_eq_right h]; rfl

theorem wal_run (W : Walks w x pp mm) :
    wal.Run w (fun v δ => decide (v = x δ)) (xR x pp mm) (ys pp mm) where
  start v := by
    funext δ
    show xR x pp mm 0 v δ = XS.mk _ _ _ _ _
    unfold xR
    refine XS.ext rfl ?_ ?_ ?_ ?_
    · show (if v = x δ then _ else _) = (if decide (v = x δ) = true then _ else _)
      by_cases h : v = x δ
      · rw [ite_eq_left h, ite_eq_left (decide_eq_true h)]
      · rw [ite_eq_right h, ite_eq_right (by simpa using h)]
    · exact decide_eq_true (show Al mm 0 δ from trivial)
    · funext r; simp
    · funext r; simp
  next j v := by
    funext δ
    show xR x pp mm (j + 1) v δ = XS.mk _ _ _ _ _
    have h0 : ∀ u, sh δ (xR x pp mm j u) 0 = xR x pp mm j u δ := fun u => sh_zero δ _
    have hy : sh δ (ys pp mm j) 0 = ys pp mm j δ := sh_zero δ _
    refine XS.ext ?_ ?_ ?_ ?_ ?_
    · show _ = (sh δ (xR x pp mm j v) 0).ldr
      rw [h0]; rfl
    · show dR w δ (x δ) (j + 1) v = (sh δ (xR x pp mm j v) 0).core.step _
      rw [h0]
      show DL.step (dR w δ (x δ) j v) _ = DL.step (dR w δ (x δ) j v) _
      congr 1
      funext e
      show (nb w v (δ + e)).map (dR w δ (x δ) j) =
        (((nb w v (δ + e)).map (xR x pp mm j)).map (sh δ)).map (fun u => (u 0).core)
      cases nb w v (δ + e) with
      | none => rfl
      | some u =>
        show some _ = some (sh δ (xR x pp mm j u) 0).core
        rw [h0]; rfl
    · show decide (Al mm (j + 1) δ) = decide ((sh δ (xR x pp mm j v) 0).al = true ∧
        ∀ r, (sh δ (xR x pp mm j v) r).al = true →
          key (sh δ (ys pp mm j) 0).1 ≤ key (sh δ (ys pp mm j) r).1)
      rw [h0, hy]
      simp only [decide_eq_decide]
      show Al mm (j + 1) δ ↔ (decide (Al mm j δ) = true ∧
        ∀ r, decide (Al mm j (δ + r)) = true → key (mm δ j) ≤ key (mm (δ + r) j))
      simp only [decide_eq_true_eq]
      exact Iff.rfl
    · funext r
      show _ = ((sh δ (xR x pp mm j v) 0).cg r || (sh δ (ys pp mm j) 0).2 r)
      rw [h0, hy]
      show decide (∃ i, i < j + 1 ∧ pp δ i = pp (δ + r) i) =
        (decide (∃ i, i < j ∧ pp δ i = pp (δ + r) i) || decide (pp δ j = pp (δ + r) j))
      rw [← Bool.decide_or]
      simp only [decide_eq_decide]
      exact lt_succ_ex
    · funext r
      show _ = ((sh δ (xR x pp mm j v) 0).cv r || ((sh δ (xR x pp mm j v) 0).core.tok.isSome &&
        (sh δ (xR x pp mm j v) r).core.tok.isSome))
      rw [h0]
      show decide (∃ i, i < j + 1 ∧ pp δ i = v ∧ pp (δ + r) i = v) =
        (decide (∃ i, i < j ∧ pp δ i = v ∧ pp (δ + r) i = v) ||
          ((dR w δ (x δ) j v).tok.isSome && (dR w (δ + r) (x (δ + r)) j v).tok.isSome))
      rw [tok_isSome W, tok_isSome W, ← Bool.decide_and, ← Bool.decide_or]
      simp only [decide_eq_decide]
      exact lt_succ_ex (P := fun i => pp δ i = v ∧ pp (δ + r) i = v)
  some j δ := ⟨pp δ j, (emit_eq W j _ δ).trans (ite_eq_left rfl)⟩
  uniq j δ v q hq := by
    rw [emit_eq W] at hq
    split_ifs at hq
    exact (Option.some.inj hq).symm

/-- The directions of minimal move word. -/
def AA (w : World) (mm : ZMod 6 → ℕ → Option (ZMod 6)) (δ : ZMod 6) : Prop := Al mm (2 * num w) δ

/-- The elected particles. -/
def Ldr (x : ZMod 6 → Particle w) (pp : ZMod 6 → ℕ → Particle w)
    (mm : ZMod 6 → ℕ → Option (ZMod 6)) (v : Particle w) : Prop :=
  if ∃ δ r, r ≠ 0 ∧ AA w mm δ ∧ AA w mm (δ + r) ∧ ∃ i, pp δ i = pp (δ + r) i then
    ∃ δ r, r ≠ 0 ∧ AA w mm δ ∧ AA w mm (δ + r) ∧ ∃ i, pp δ i = v ∧ pp (δ + r) i = v
  else ∃ δ, AA w mm δ ∧ v = x δ

theorem Al_anti {i j : ℕ} (h : i ≤ j) {δ : ZMod 6} (ha : Al mm j δ) : Al mm i δ := by
  induction j, h using Nat.le_induction with
  | base => exact ha
  | succ j _ ih => exact ih ha.1

theorem Al_late (W : Walks w x pp mm) {j : ℕ} (hj : 2 * num w ≤ j) (δ : ZMod 6) :
    Al mm j δ ↔ AA w mm δ := by
  refine ⟨Al_anti hj, fun h => ?_⟩
  induction j, hj using Nat.le_induction with
  | base => exact h
  | succ j hj ih => exact ⟨ih, fun r _ => by rw [W.done δ j hj]; exact Nat.zero_le _⟩

theorem pp_late (W : Walks w x pp mm) {j : ℕ} (hj : 2 * num w ≤ j) (δ : ZMod 6) :
    pp δ j = pp δ (2 * num w) := by
  induction j, hj using Nat.le_induction with
  | base => rfl
  | succ j hj ih => rw [W.stay δ j (W.done δ j hj), ih]

theorem wal_settles (W : Walks w x pp mm) : ∀ j, 2 * num w + 1 ≤ j → ∀ v,
    wal.ou (xR x pp mm j v) = fun _ => decide (Ldr x pp mm v) := by
  intro j hj v
  funext δ0
  have hshift : ∀ {P : ZMod 6 → Prop}, (∃ δ, P (δ0 + δ)) ↔ ∃ δ, P δ := by
    intro P
    exact ⟨fun ⟨δ, h⟩ => ⟨_, h⟩, fun ⟨δ, h⟩ => ⟨δ - δ0, by rw [add_sub_cancel]; exact h⟩⟩
  have hex : ∀ {P : ℕ → Prop}, (∀ i, 2 * num w ≤ i → (P i ↔ P (2 * num w))) →
      ((∃ i, i < j ∧ P i) ↔ ∃ i, P i) := by
    intro P hP
    refine ⟨fun ⟨i, _, h⟩ => ⟨i, h⟩, fun ⟨i, h⟩ => ?_⟩
    by_cases hi : 2 * num w ≤ i
    · exact ⟨2 * num w, by omega, (hP i hi).1 h⟩
    · exact ⟨i, by omega, h⟩
  have hal : ∀ δ, (xR x pp mm j v δ).al = true ↔ AA w mm δ := by
    intro δ
    show decide (Al mm j δ) = true ↔ _
    rw [decide_eq_true_eq]; exact Al_late W (by omega) δ
  have hcg : ∀ δ r, (xR x pp mm j v δ).cg r = true ↔ ∃ i, pp δ i = pp (δ + r) i := by
    intro δ r
    show decide (∃ i, i < j ∧ pp δ i = pp (δ + r) i) = true ↔ _
    rw [decide_eq_true_eq]
    exact hex (fun i hi => by rw [pp_late W hi, pp_late W hi])
  have hcv : ∀ δ r, (xR x pp mm j v δ).cv r = true ↔ ∃ i, pp δ i = v ∧ pp (δ + r) i = v := by
    intro δ r
    show decide (∃ i, i < j ∧ pp δ i = v ∧ pp (δ + r) i = v) = true ↔ _
    rw [decide_eq_true_eq]
    exact hex (P := fun i => pp δ i = v ∧ pp (δ + r) i = v)
      (fun i hi => by rw [pp_late W hi, pp_late W hi])
  have hld : ∀ δ, (xR x pp mm j v δ).ldr = true ↔ v = x δ := by
    intro δ
    show decide (v = x δ) = true ↔ _
    rw [decide_eq_true_eq]
  have e1 : (∃ δ r, r ≠ 0 ∧ (xR x pp mm j v (δ0 + δ)).al = true ∧
      (xR x pp mm j v (δ0 + (δ + r))).al = true ∧ (xR x pp mm j v (δ0 + δ)).cg r = true) ↔
      ∃ δ r, r ≠ 0 ∧ AA w mm δ ∧ AA w mm (δ + r) ∧ ∃ i, pp δ i = pp (δ + r) i := by
    simp only [← add_assoc, hal, hcg]
    exact hshift (P := fun δ => ∃ r, r ≠ 0 ∧ AA w mm δ ∧ AA w mm (δ + r) ∧
      ∃ i, pp δ i = pp (δ + r) i)
  have e2 : (∃ δ r, r ≠ 0 ∧ (xR x pp mm j v (δ0 + δ)).al = true ∧
      (xR x pp mm j v (δ0 + (δ + r))).al = true ∧ (xR x pp mm j v (δ0 + δ)).cv r = true) ↔
      ∃ δ r, r ≠ 0 ∧ AA w mm δ ∧ AA w mm (δ + r) ∧ ∃ i, pp δ i = v ∧ pp (δ + r) i = v := by
    simp only [← add_assoc, hal, hcv]
    exact hshift (P := fun δ => ∃ r, r ≠ 0 ∧ AA w mm δ ∧ AA w mm (δ + r) ∧
      ∃ i, pp δ i = v ∧ pp (δ + r) i = v)
  have e3 : (∃ δ, (xR x pp mm j v (δ0 + δ)).al = true ∧ (xR x pp mm j v (δ0 + δ)).ldr = true) ↔
      ∃ δ, AA w mm δ ∧ v = x δ := by
    simp only [hal, hld]
    exact hshift (P := fun δ => AA w mm δ ∧ v = x δ)
  refine decide_eq_decide.2 ?_
  unfold Ldr
  by_cases hc : ∃ δ r, r ≠ 0 ∧ AA w mm δ ∧ AA w mm (δ + r) ∧ ∃ i, pp δ i = pp (δ + r) i
  · rw [ite_eq_left hc]
    exact (iff_of_eq (ite_eq_left (e1.2 hc))).trans e2
  · rw [ite_eq_right hc]
    exact (iff_of_eq (ite_eq_right (fun h => hc (e1.1 h)))).trans e3

end Last

/-! ## 8. The rotations of a start and the elected orbit -/

/-- A nontrivial rotation fixes only the origin. -/
theorem rot_fix {r : ZMod 6} (hr : r ≠ 0) {z : Node} (h : rot r z = z) : z = 0 := by
  obtain ⟨a, b⟩ := z
  have hv : r.val = 1 ∨ r.val = 2 ∨ r.val = 3 ∨ r.val = 4 ∨ r.val = 5 := by
    clear h; revert r; decide
  unfold rot at h
  rcases hv with hv | hv | hv | hv | hv <;> rw [hv] at h <;>
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply, Bazzi.rotate60,
      Prod.mk.injEq] at h <;>
    refine Prod.ext ?_ ?_ <;> simp only [Prod.fst_zero, Prod.snd_zero] <;> omega

/-- `g` is an affine rotation by `r` turns that preserves the start. -/
def Pres (w : World) (r : ZMod 6) (g : Node → Node) : Prop :=
  (∃ off, ∀ x, g x = off + rot r x) ∧ ∀ x ∈ w.support, g x ∈ w.support

theorem Pres.comp {w : World} {a b : ZMod 6} {g g' : Node → Node} (h : Pres w a g)
    (h' : Pres w b g') : Pres w (a + b) (g ∘ g') := by
  obtain ⟨⟨o, ho⟩, hs⟩ := h
  obtain ⟨⟨o', ho'⟩, hs'⟩ := h'
  refine ⟨⟨o + rot a o', fun x => ?_⟩, fun x hx => hs _ (hs' x hx)⟩
  rw [Function.comp_apply, ho, ho', rot_add, rot_rot, add_assoc]

theorem Pres.id (w : World) : Pres w 0 (fun x => x) :=
  ⟨⟨0, fun x => by rw [rot_zero, zero_add]⟩, fun _ h => h⟩

theorem Pres.iter {w : World} {r : ZMod 6} {g : Node → Node} (h : Pres w r g) (i : ℕ) :
    Pres w ((i : ZMod 6) * r) (g^[i]) := by
  induction i with
  | zero => rw [Nat.cast_zero, zero_mul]; exact Pres.id w
  | succ i ih =>
    rw [Function.iterate_succ']
    have := h.comp ih
    rwa [show r + (i : ZMod 6) * r = ((i + 1 : ℕ) : ZMod 6) * r by push_cast; ring] at this

theorem Pres.inj {w : World} {r : ZMod 6} {g : Node → Node} (h : Pres w r g) {x y : Node}
    (hxy : g x = g y) : x = y := by
  obtain ⟨⟨o, ho⟩, -⟩ := h
  rw [ho, ho] at hxy
  exact rot_inj r (add_left_cancel hxy)

theorem Pres.surj {w : World} {r : ZMod 6} {g : Node → Node} (h : Pres w r g) {y : Node}
    (hy : y ∈ w.support) : ∃ x ∈ w.support, g x = y := by
  have h1 : w.support.image g = w.support := by
    apply Finset.eq_of_subset_of_card_le
    · intro z hz
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hz
      exact h.2 x hx
    · rw [Finset.card_image_of_injective _ (fun a b => h.inj)]
  rw [← h1] at hy
  exact Finset.mem_image.1 hy

/-- The action on particles. -/
def Pres.act {w : World} {r : ZMod 6} {g : Node → Node} (h : Pres w r g) (v : Particle w) :
    Particle w := ⟨g v.val, h.2 _ v.property⟩

theorem rot_neg_rot (δ r : ZMod 6) (v : Node) : rot (-(δ + r)) (rot r v) = rot (-δ) v := by
  rw [rot_rot]; congr 1; ring

theorem Lex_unique {w : World} {δ : ZMod 6} {u v : Particle w} (hu : Lex w δ u)
    (hv : Lex w δ v) : u = v := by
  have h3 : h1 δ u.val = h1 δ v.val := le_antisymm (hv.1 u) (hu.1 v)
  have h4 : h2 δ u.val = h2 δ v.val := le_antisymm (hv.2 u h3) (hu.2 v h3.symm)
  exact Subtype.ext (rot_inj (-δ) (Prod.ext h3 h4))

theorem Lex_exists (w : World) (δ : ZMod 6) : ∃ v, Lex w δ v := by
  have : Nonempty (Particle w) := ⟨anyParticle w⟩
  obtain ⟨a, ha⟩ := Finite.exists_max (fun v : Particle w => h1 δ v.val)
  have : Nonempty {v : Particle w // h1 δ v.val = h1 δ a.val} := ⟨⟨a, rfl⟩⟩
  obtain ⟨b, hb⟩ := Finite.exists_max
    (fun v : {v : Particle w // h1 δ v.val = h1 δ a.val} => h2 δ v.val.val)
  exact ⟨b.val, fun u => by rw [b.property]; exact ha u,
    fun u hu => hb ⟨u, hu.trans b.property⟩⟩

theorem Pres.lex {w : World} {r δ : ZMod 6} {g : Node → Node} (h : Pres w r g)
    {v : Particle w} (hv : Lex w δ v) : Lex w (δ + r) (h.act v) := by
  obtain ⟨o, ho⟩ := h.1
  have e1 : ∀ y, h1 (δ + r) (g y) = (rot (-(δ + r)) o).1 + h1 δ y := by
    intro y; unfold h1; rw [ho, rot_add, rot_neg_rot]; rfl
  have e2 : ∀ y, h2 (δ + r) (g y) = (rot (-(δ + r)) o).2 + h2 δ y := by
    intro y; unfold h2; rw [ho, rot_add, rot_neg_rot]; rfl
  constructor
  · intro u
    obtain ⟨y, hy, hyu⟩ := h.surj u.property
    rw [← hyu]
    show h1 (δ + r) (g y) ≤ h1 (δ + r) (g v.val)
    rw [e1, e1]
    have := hv.1 ⟨y, hy⟩
    exact add_le_add_right this _
  · intro u hu
    obtain ⟨y, hy, hyu⟩ := h.surj u.property
    rw [← hyu] at hu ⊢
    change h1 (δ + r) (g y) = h1 (δ + r) (g v.val) at hu
    show h2 (δ + r) (g y) ≤ h2 (δ + r) (g v.val)
    rw [e1, e1] at hu
    rw [e2, e2]
    have := hv.2 ⟨y, hy⟩ (add_left_cancel hu)
    exact add_le_add_right this _

theorem Pres.nb {w : World} {r : ZMod 6} {g : Node → Node} (h : Pres w r g) (v : Particle w)
    (d : ZMod 6) : StationaryChiralityBazzi.nb w (h.act v) (d + r) =
      (StationaryChiralityBazzi.nb w v d).map h.act := by
  obtain ⟨o, ho⟩ := h.1
  have hg : g (v.val + dirVec d) = g v.val + dirVec (d + r) := by
    rw [ho, ho, rot_add, rot_dir, add_assoc]
  cases hu : StationaryChiralityBazzi.nb w v d with
  | some u =>
    show _ = some (h.act u)
    rw [nb_eq_some] at hu ⊢
    show g u.val = g v.val + _
    rw [hu, hg]
  | none =>
    show _ = none
    cases hu' : StationaryChiralityBazzi.nb w (h.act v) (d + r) with
    | none => rfl
    | some u' =>
      rw [nb_eq_some] at hu'
      change u'.val = g v.val + dirVec (d + r) at hu'
      obtain ⟨y, hy, hyu⟩ := h.surj u'.property
      rw [hu', ← hg] at hyu
      have hy' := h.inj hyu
      rw [(nb_eq_some (u := ⟨y, hy⟩)).2 hy'] at hu
      cases hu

/-- Walks are equivariant under the rotations of the start. -/
theorem dR_equiv {w : World} {r : ZMod 6} {g : Node → Node} (h : Pres w r g) (δ : ZMod 6)
    (x : Particle w) (j : ℕ) (v : Particle w) :
    dR w (δ + r) (h.act x) j (h.act v) = dR w δ x j v := by
  have hinj : ∀ a b, h.act a = h.act b → a = b := fun a b hab =>
    Subtype.ext (h.inj (congrArg Subtype.val hab))
  induction j generalizing v with
  | zero =>
    show (if _ then _ else _) = (if _ then _ else _)
    by_cases hv : v = x
    · rw [ite_eq_left hv, ite_eq_left (by rw [hv])]
    · rw [ite_eq_right hv, ite_eq_right (fun e => hv (hinj _ _ e))]
  | succ j ih =>
    show DL.step _ _ = DL.step _ _
    rw [ih]
    congr 1
    funext e
    rw [show δ + r + e = δ + e + r by ring, h.nb, Option.map_map]
    congr 1
    funext u
    exact ih u

section Final
variable {w : World} {x : ZMod 6 → Particle w} {pp : ZMod 6 → ℕ → Particle w}
  {mm : ZMod 6 → ℕ → Option (ZMod 6)}

theorem act_root (hx : ∀ δ, Lex w δ (x δ)) {r : ZMod 6} {g : Node → Node} (h : Pres w r g)
    (δ : ZMod 6) : h.act (x δ) = x (δ + r) := Lex_unique (h.lex (hx δ)) (hx _)

theorem Pres.unique (hx : ∀ δ, Lex w δ (x δ)) {r : ZMod 6} {g g' : Node → Node}
    (h : Pres w r g) (h' : Pres w r g') : g = g' := by
  have e := congrArg Subtype.val ((act_root hx h 0).trans (act_root hx h' 0).symm)
  change g (x 0).val = g' (x 0).val at e
  obtain ⟨⟨o, ho⟩, -⟩ := h
  obtain ⟨⟨o', ho'⟩, -⟩ := h'
  rw [ho, ho'] at e
  funext y
  rw [ho, ho', add_right_cancel e]

theorem walks_equiv (W : Walks w x pp mm) (hx : ∀ δ, Lex w δ (x δ)) {r : ZMod 6}
    {g : Node → Node} (h : Pres w r g) (δ : ZMod 6) (j : ℕ) :
    pp (δ + r) j = h.act (pp δ j) ∧ mm (δ + r) j = mm δ j := by
  have h3 := dR_equiv h δ (x δ) j (pp δ j)
  rw [act_root hx h] at h3
  have h4 := W.tok (δ + r) j (h.act (pp δ j))
  rw [h3, W.tok, ite_eq_left rfl] at h4
  split_ifs at h4 with h5
  exact ⟨h5.symm, (Option.some.inj h4).symm⟩

/-- Equal move words give a rotation of the start that carries one walk to the other. -/
theorem pres_of_moves (W : Walks w x pp mm) {δ r : ZMod 6} (h : ∀ j, mm (δ + r) j = mm δ j) :
    ∃ g, Pres w r g ∧ ∀ j, (pp (δ + r) j).val = g (pp δ j).val := by
  let g : Node → Node := fun y => ((x (δ + r)).val - rot r (x δ).val) + rot r y
  have hp : ∀ j, (pp (δ + r) j).val = g (pp δ j).val := by
    intro j
    induction j with
    | zero => rw [W.zero, W.zero]; exact (sub_add_cancel _ _).symm
    | succ j ih =>
      cases hm : mm δ j with
      | none => rw [W.stay _ j hm, W.stay _ j ((h j).trans hm), ih]
      | some e =>
        rw [nb_eq_some.1 (W.go _ j e hm), nb_eq_some.1 (W.go _ j e ((h j).trans hm)), ih]
        show _ + rot r _ + _ = _ + rot r (_ + _)
        rw [rot_add, rot_dir, add_assoc, show δ + r + e = δ + e + r by ring]
  refine ⟨g, ⟨⟨_, fun _ => rfl⟩, fun y hy => ?_⟩, hp⟩
  obtain ⟨j, hj⟩ := W.cover δ ⟨y, hy⟩
  have := hp j
  rw [hj] at this
  rw [← this]; exact (pp (δ + r) j).property

theorem AA_moves (W : Walks w x pp mm) {δ r : ZMod 6} (h : AA w mm δ) (h' : AA w mm (δ + r))
    (j : ℕ) : mm (δ + r) j = mm δ j := by
  by_cases hj : 2 * num w ≤ j
  · rw [W.done _ j hj, W.done _ j hj]
  · have a1 : Al mm (j + 1) δ := Al_anti (by omega) h
    have a2 : Al mm (j + 1) (δ + r) := Al_anti (by omega) h'
    have a3 := a1.2 r a2.1
    have a4 := a2.2 (-r) (by rw [add_neg_cancel_right]; exact a1.1)
    rw [add_neg_cancel_right] at a4
    exact key_inj (le_antisymm a4 a3)

theorem AA_pres (W : Walks w x pp mm) (hx : ∀ δ, Lex w δ (x δ)) {r : ZMod 6} {g : Node → Node}
    (h : Pres w r g) {δ : ZMod 6} (ha : AA w mm δ) : AA w mm (δ + r) := by
  have key : ∀ j δ, Al mm j (δ + r) ↔ Al mm j δ := by
    intro j
    induction j with
    | zero => intro _; exact Iff.rfl
    | succ j ih =>
      intro δ
      show (Al mm j (δ + r) ∧ ∀ s, Al mm j (δ + r + s) → _ ≤ _) ↔ (Al mm j δ ∧ ∀ s, _ → _ ≤ _)
      refine and_congr (ih δ) (forall_congr' fun s => ?_)
      rw [show δ + r + s = δ + s + r by ring, ih (δ + s), (walks_equiv W hx h δ j).2,
        (walks_equiv W hx h (δ + s) j).2]
  exact (key _ _).2 ha

theorem AA_exists (w : World) (mm : ZMod 6 → ℕ → Option (ZMod 6)) : ∃ δ, AA w mm δ := by
  have : ∀ j, ∃ δ, Al mm j δ := by
    intro j
    induction j with
    | zero => exact ⟨0, trivial⟩
    | succ j ih =>
      obtain ⟨δ0, h0⟩ := ih
      obtain ⟨δ, hδ, hmin⟩ := Finset.exists_min_image
        (Finset.univ.filter (fun δ => Al mm j δ)) (fun δ => key (mm δ j)) ⟨δ0, by simpa using h0⟩
      refine ⟨δ, by simpa using hδ, fun r hr => hmin _ (by simpa using hr)⟩
  exact this _

/-- Two rotations of the start commute, so they share fixed points. -/
theorem comm_fix (hx : ∀ δ, Lex w δ (x δ)) {a b : ZMod 6} {g h : Node → Node}
    (hg : Pres w a g) (ha : a ≠ 0) (hh : Pres w b h) {z : Node} (hz : g z = z) : h z = z := by
  have hc : g ∘ h = h ∘ g := (hg.comp hh).unique hx (by rw [add_comm]; exact hh.comp hg)
  have h1 : g (h z) = h z := by
    have := congrFun hc z
    simpa [hz] using this
  obtain ⟨⟨o, ho⟩, -⟩ := hg
  have h2 : rot a (h z - z) = h z - z := by
    rw [rot_sub]
    rw [ho] at h1 hz
    calc rot a (h z) - rot a z = (o + rot a (h z)) - (o + rot a z) := by abel
      _ = h z - z := by rw [h1, hz]
  exact sub_eq_zero.1 (rot_fix ha h2)

/-- Subgroups of the six turns are cyclic, of order 1, 2, 3 or 6. -/
theorem turns : ∀ R : Finset (ZMod 6), 0 ∈ R → (∀ a ∈ R, ∀ b ∈ R, a + b ∈ R) →
    ∃ r0 ∈ R, (R.card = 1 ∨ R.card = 2 ∨ R.card = 3 ∨ R.card = 6) ∧
      (∀ a ∈ R, ∃ i ∈ Finset.range R.card, a = (i : ZMod 6) * r0) ∧
      (R.card : ZMod 6) * r0 = 0 ∧
      ∀ i ∈ Finset.range R.card, (i : ZMod 6) * r0 = 0 → i = 0 := by
  decide

theorem mem_orbit_iff {k : ℕ} {S : Finset Node} {g : Node → Node}
    (h : Bazzi.StartRotation k S g) (a : ↥S) (y : Node) :
    y ∈ h.orbit a ↔ ∃ i, i < k ∧ g^[i] a.val = y := by
  unfold Bazzi.StartRotation.orbit
  rw [Finset.mem_map]
  constructor
  · rintro ⟨i, -, hi⟩; exact ⟨i.val, i.isLt, hi⟩
  · rintro ⟨i, hi, hy⟩; exact ⟨⟨i, hi⟩, Finset.mem_univ _, hy⟩

theorem pres_of_start {k : ℕ} {g : Node → Node} (h : Bazzi.StartRotation k w.support g) :
    ∃ r, Pres w r g := by
  obtain ⟨turn, off, hg⟩ := h.affine
  refine ⟨((turn.val : ℕ) : ZMod 6), ⟨off, fun y => ?_⟩, h.preserves⟩
  rw [hg]
  unfold rot
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt turn.isLt]

/-- **The elected particles are one maximal free orbit.** -/
theorem orbit_final (W : Walks w x pp mm) (hx : ∀ δ, Lex w δ (x δ)) :
    ∃ k, Bazzi.Symmetricity k w.support ∧ ∃ (g : Node → Node)
      (h : Bazzi.StartRotation k w.support g) (a : ↥w.support),
      ∀ v : Particle w, Ldr x pp mm v ↔ v.val ∈ h.orbit a := by
  -- meeting walks give fixed points, and conversely
  have meet : ∀ {δ r i}, AA w mm δ → AA w mm (δ + r) → pp δ i = pp (δ + r) i →
      ∃ g, Pres w r g ∧ g (pp δ i).val = (pp δ i).val := by
    intro δ r i h1 h2 h3
    obtain ⟨g, hg, hp⟩ := pres_of_moves W (AA_moves W h1 h2)
    exact ⟨g, hg, by rw [← hp, ← h3]⟩
  obtain ⟨δ0, hδ0⟩ := AA_exists w mm
  have fixed : ∀ {r g} (y : Particle w), Pres w r g → g y.val = y.val →
      ∃ i, pp δ0 i = y ∧ pp (δ0 + r) i = y := by
    intro r g y hg hy
    obtain ⟨i, hi⟩ := W.cover δ0 y
    refine ⟨i, hi, ?_⟩
    rw [(walks_equiv W hx hg δ0 i).1, hi]
    exact Subtype.ext hy
  by_cases hc : ∃ δ r, r ≠ 0 ∧ AA w mm δ ∧ AA w mm (δ + r) ∧ ∃ i, pp δ i = pp (δ + r) i
  · -- an occupied centre
    obtain ⟨δ, r, hr, h1, h2, i, h3⟩ := hc
    obtain ⟨g, hg, hz⟩ := meet h1 h2 h3
    set z := pp δ i with hzdef
    have hone : Bazzi.StartRotation 1 w.support (fun y => y) :=
      { supportedOrder := Or.inl rfl
        nonempty := w.nonempty
        affine := ⟨0, 0, by funext y; simp⟩
        period := rfl
        preserves := fun _ h => h
        free := fun _ _ => Function.injective_of_subsingleton _ }
    refine ⟨1, ⟨⟨_, hone⟩, ?_⟩, _, hone, z, ?_⟩
    · rintro j ⟨g', hg'⟩
      by_contra hj
      obtain ⟨b, hb⟩ := pres_of_start hg'
      have hfix := comm_fix hx hg hr hb hz
      have := hg'.free z.val z.property (a₁ := ⟨0, by omega⟩) (a₂ := ⟨1, by omega⟩)
        (by show z.val = g' z.val; exact hfix.symm)
      simp at this
    · intro v
      have hL : Ldr x pp mm v ↔ ∃ δ r, r ≠ 0 ∧ AA w mm δ ∧ AA w mm (δ + r) ∧
          ∃ i, pp δ i = v ∧ pp (δ + r) i = v :=
        iff_of_eq (ite_eq_left ⟨δ, r, hr, h1, h2, i, h3⟩)
      rw [hL, mem_orbit_iff]
      constructor
      · rintro ⟨δ', r', hr', h1', h2', i', h3', h4'⟩
        obtain ⟨g', hg', hv⟩ := meet h1' h2' (h3'.trans h4'.symm)
        rw [h3'] at hv
        have hgv := comm_fix hx hg' hr' hg hv
        refine ⟨0, by omega, ?_⟩
        show z.val = v.val
        obtain ⟨⟨o, ho⟩, -⟩ := hg
        refine sub_eq_zero.1 (rot_fix hr ?_)
        rw [rot_sub]
        rw [ho] at hgv hz
        calc rot r z.val - rot r v.val = (o + rot r z.val) - (o + rot r v.val) := by abel
          _ = z.val - v.val := by rw [hgv, hz]
      · rintro ⟨i', hi', hv⟩
        have hi0 : i' = 0 := by omega
        subst hi0
        have hv : z = v := Subtype.ext hv
        obtain ⟨i2, h5, h6⟩ := fixed z hg hz
        exact ⟨δ0, r, hr, hδ0, AA_pres W hx hg hδ0, i2, by rw [← hv]; exact h5,
          by rw [← hv]; exact h6⟩
  · -- the rotations act freely
    let R : Finset (ZMod 6) := Finset.univ.filter (fun r => ∃ g, Pres w r g)
    have hR : ∀ r, r ∈ R ↔ ∃ g, Pres w r g := fun r => by simp [R]
    obtain ⟨r0, hr0, hcard, hgen, hper, hord⟩ := turns R ((hR 0).2 ⟨_, Pres.id w⟩)
      (fun a ha b hb => by
        obtain ⟨g, hg⟩ := (hR a).1 ha
        obtain ⟨g', hg'⟩ := (hR b).1 hb
        exact (hR _).2 ⟨_, hg.comp hg'⟩)
    obtain ⟨g, hg⟩ := (hR r0).1 hr0
    have nofix : ∀ {r h} (y : Particle w), Pres w r h → h y.val = y.val → r = 0 := by
      intro r h y hh hy
      by_contra hr
      obtain ⟨i, h5, h6⟩ := fixed y hh hy
      exact hc ⟨δ0, r, hr, hδ0, AA_pres W hx hh hδ0, i, h5.trans h6.symm⟩
    have hfree : ∀ y ∈ w.support, ∀ i j, i ≤ j → j < R.card → g^[i] y = g^[j] y → i = j := by
      intro y hy i j hij hj he
      have e1 : g^[j] y = g^[i] (g^[j - i] y) := by
        rw [← Function.iterate_add_apply]; congr 2; omega
      rw [e1] at he
      have e2 := (hg.iter i).inj he
      have e3 := nofix ⟨y, hy⟩ (hg.iter (j - i)) e2.symm
      have := hord (j - i) (Finset.mem_range.2 (by omega)) e3
      omega
    have hrot : Bazzi.StartRotation R.card w.support g :=
      { supportedOrder := hcard
        nonempty := w.nonempty
        affine := by
          obtain ⟨o, ho⟩ := hg.1
          exact ⟨⟨r0.val, ZMod.val_lt r0⟩, o, funext ho⟩
        period := by
          have h1 := hg.iter R.card
          rw [hper] at h1
          exact h1.unique hx (Pres.id w)
        preserves := hg.2
        free := by
          intro y hy i j he
          rcases le_total i.val j.val with h | h
          · exact Fin.ext (hfree y hy _ _ h j.isLt he)
          · exact Fin.ext (hfree y hy _ _ h i.isLt he.symm).symm }
    refine ⟨R.card, ⟨⟨g, hrot⟩, ?_⟩, g, hrot, x δ0, ?_⟩
    · rintro j ⟨g', hg'⟩
      obtain ⟨b, hb⟩ := pres_of_start hg'
      have := Finset.card_le_card_of_injOn (s := (Finset.univ : Finset (Fin j))) (t := R)
        (fun i => ((i.val : ℕ) : ZMod 6) * b) (fun i _ => (hR _).2 ⟨_, hb.iter i.val⟩)
        (fun i _ i' _ he => by
          have h1 := hb.iter i.val
          have h2 := hb.iter i'.val
          simp only at he
          rw [he] at h1
          exact hg'.free (x 0).val (x 0).property (congrFun (h1.unique hx h2) _))
      simpa using this
    · intro v
      have hL : Ldr x pp mm v ↔ ∃ δ, AA w mm δ ∧ v = x δ := iff_of_eq (ite_eq_right hc)
      rw [hL, mem_orbit_iff]
      constructor
      · rintro ⟨δ, hδ, rfl⟩
        have hmem : δ - δ0 ∈ R := by
          obtain ⟨g', hg', -⟩ := pres_of_moves W (δ := δ0) (r := δ - δ0)
            (AA_moves W hδ0 (by rw [add_sub_cancel]; exact hδ))
          exact (hR _).2 ⟨g', hg'⟩
        obtain ⟨i, hi, he⟩ := hgen _ hmem
        refine ⟨i, Finset.mem_range.1 hi, ?_⟩
        have h1 := congrArg Subtype.val (act_root hx (hg.iter i) δ0)
        have h2 : δ0 + (i : ZMod 6) * r0 = δ := by rw [← he, add_sub_cancel]
        exact h1.trans (by rw [h2])
      · rintro ⟨i, hi, hv⟩
        refine ⟨δ0 + (i : ZMod 6) * r0, AA_pres W hx (hg.iter i) hδ0, ?_⟩
        rw [← act_root hx (hg.iter i) δ0]
        exact Subtype.ext hv.symm

end Final

/-! ## 9. The row -/

/-- The whole protocol. -/
noncomputable def electProgram : Program := prog (comp roots wal)

/-- Every admitted run of the protocol reaches Bazzi's goal within `84 n² + 16` epochs. -/
theorem elect_goal (w : World) : EpochBound electProgram w (84 * (num w * num w) + 16) := by
  intro frame actor h
  choose x hx using Lex_exists w
  obtain ⟨pp, mm, W⟩ := exists_walks w x
  have hin : (fun (v : Particle w) δ => decide (Lex w δ v)) = fun v δ => decide (v = x δ) := by
    funext v δ
    rw [decide_eq_decide]
    exact ⟨fun hv => Lex_unique hv (hx δ), fun hv => by rw [hv]; exact hx δ⟩
  have hroots := roots_settles w
  rw [hin] at hroots
  have hall := comp_flood (wal_run W) hroots (wal_settles W)
  obtain ⟨k, hk, g, hg, a, horb⟩ := orbit_final W hx
  refine ⟨k, hk, g, hg, a, fun t ht y hy => ?_⟩
  have hn := num_pos w
  have hset := prog_settles (A := comp roots wal) (T := 42 * (num w * num w) + 8)
    (L := fun v => decide (Ldr x pp mm v)) (fun t ht v => hall t (by nlinarith) v) h t
    (by rw [show 2 * (42 * (num w * num w) + 8) = 84 * (num w * num w) + 16 by ring]; exact ht)
    ⟨y, hy⟩
  refine hset.trans ?_
  congr 1
  rw [decide_eq_decide]
  exact horb ⟨y, hy⟩

/-- **The row**: `k` leaders, `k` the symmetricity of the start, in `O(n²)` epochs. -/
theorem obligation_Bazzi2019Stationary_stationary_chirality_0 :
    Claims.leader_election_amoebots.obligation_Bazzi2019Stationary_stationary_chirality_0_at_model := by
  have hsolve : ∀ w, UpperSolves electProgram w := fun w frame actor h => ⟨_, elect_goal w frame actor h⟩
  refine ⟨electProgram, 0, ⟨soloWorld, trivial, trivial⟩, trivial, trivial, ⟨⟨84, ?_⟩, ?_⟩, ?_⟩
  · intro w _
    show epochTime electProgram w ≤ 84 * (w.support.card) ^ 2 + 84
    have hex : ∃ m, EpochBound electProgram w m := ⟨_, elect_goal w⟩
    unfold epochTime
    rw [dite_eq_left hex]
    refine (Nat.find_min' hex (elect_goal w)).trans ?_
    unfold num
    rw [pow_two]; omega
  · intro w _; exact ⟨_, elect_goal w⟩
  · intro w _; exact hsolve w

end MobilityMatters.Survey.LeaderElectionAmoebots.Rows.StationaryChiralityBazzi

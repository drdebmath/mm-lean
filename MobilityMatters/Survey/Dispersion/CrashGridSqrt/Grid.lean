module

public import MobilityMatters.Graphs.AgentsRound
public import MobilityMatters.Graphs.Topology
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.SplitIfs

@[expose] public section

/-!
# Crash-tolerant dispersion on unoriented square grids: the grid

Helper file of hub task 6075 (row `obligation_Banerjee2024UnorientedGrids_crash_grid_0` of the
variant `crash_grid`; the row and all declared deviations are in `Rows/CrashGrid.lean`).  The
algorithm is **not** that of the source ([Banerjee2024UnorientedGrids] Alg. 3, pp. 13-14):
it is an own algorithm with the bounds of its Theorem 12 (p. 17), for at most one crash.

| source | Lean name | status |
|---|---|---|
| [Banerjee2024UnorientedGrids] §2 p. 4: a square grid, ports without orientation | `GP`, `Ad`, `GP.dg_eq` | definitions, PROVED |
| the border is a cycle of `4 (s - 1)` nodes, walked with local information (no source, own) | `rs`, `rs_iter`, `rs_inj`, `rs_cover`, `rs_return`, `rs_corner` | PROVED |
| coordinates from a corner: row `0` is the first side of the border walk (own) | `Chart`, `exists_chart` | PROVED |
| the opposite port is determined by the squares at a node (own) | `square_perp`, `perp_square`, `exists_opp` | PROVED |

Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace MobilityMatters.Survey.Dispersion.CrashGridSqrt

open Classical
open MobilityMatters.Graphs
open MobilityMatters.Graphs.AgentsRound

/-- A port number of a grid node. -/
abbrev P4 := Fin 4

/-- The nodes of the square grid of side `s`. -/
abbrev V (s : ℕ) := Fin s × Fin s

/-- **A port labelling of the square grid** of side `s`: an arbitrary port graph with four port
names whose edges are the edges of the grid. -/
structure GP (s : ℕ) where
  G : PortGraph (V s) 4
  adj : ∀ u v, (gridGraph s s).Adj u v ↔ ∃ p : P4, p.val < G.degree u ∧ G.nbr u p = v
  inv : ∀ v p, ¬ p.val < G.degree v → G.nbr v p = v

/-- Grid adjacency in coordinates. -/
def Ad {s : ℕ} (u v : V s) : Prop :=
  (u.1.val = v.1.val ∧ (u.2.val + 1 = v.2.val ∨ v.2.val + 1 = u.2.val)) ∨
    (u.2.val = v.2.val ∧ (u.1.val + 1 = v.1.val ∨ v.1.val + 1 = u.1.val))

theorem vext {s : ℕ} {u v : V s} (h1 : u.1.val = v.1.val) (h2 : u.2.val = v.2.val) : u = v :=
  Prod.ext (Fin.ext h1) (Fin.ext h2)

theorem vne {s : ℕ} {u v : V s} (h : u ≠ v) : u.1.val ≠ v.1.val ∨ u.2.val ≠ v.2.val := by
  by_contra hc
  push Not at hc
  exact h (vext hc.1 hc.2)

namespace GP

variable {s : ℕ} (P : GP s)

/-- The degree of a node. -/
abbrev dg (v : V s) : ℕ := P.G.degree v
/-- The neighbour of a node behind a port. -/
abbrev nb (v : V s) (p : P4) : V s := P.G.nbr v p
/-- The reverse port. -/
abbrev rv (v : V s) (p : P4) : P4 := P.G.rev v p

theorem ad_iff (u v : V s) : Ad u v ↔ ∃ p : P4, p.val < P.dg u ∧ P.nb u p = v := by
  rw [← P.adj u v, gridGraph_adj_iff]; rfl

theorem ad_nb {v : V s} {p : P4} (h : p.val < P.dg v) : Ad v (P.nb v p) :=
  (P.ad_iff _ _).2 ⟨p, h, rfl⟩

theorem nb_rv {v : V s} {p : P4} (h : p.val < P.dg v) : P.nb (P.nb v p) (P.rv v p) = v :=
  P.G.rev_spec v p h

theorem rv_lt {v : V s} {p : P4} (h : p.val < P.dg v) : (P.rv v p).val < P.dg (P.nb v p) :=
  P.G.rev_valid v p h

theorem nb_inj {v : V s} {p q : P4} (hp : p.val < P.dg v) (hq : q.val < P.dg v)
    (h : P.nb v p = P.nb v q) : p = q := by
  by_contra hne
  exact P.G.nbr_inj v p q hp hq hne h

/-- The four direction tests of a node: is there a node in the direction `d`? -/
def okD (v : V s) : Fin 4 → Prop
  | 0 => v.1.val + 1 < s
  | 1 => 0 < v.1.val
  | 2 => v.2.val + 1 < s
  | 3 => 0 < v.2.val

/-- The direction of a neighbour. -/
noncomputable def dirD (v w : V s) : Fin 4 :=
  if v.1.val + 1 = w.1.val then 0 else if w.1.val + 1 = v.1.val then 1
  else if v.2.val + 1 = w.2.val then 2 else 3

/-- **The degree of a grid node** counts its directions. -/
theorem dg_eq (v : V s) : P.dg v =
    (if v.1.val + 1 < s then 1 else 0) + (if 0 < v.1.val then 1 else 0) +
      (if v.2.val + 1 < s then 1 else 0) + (if 0 < v.2.val then 1 else 0) := by
  have h1 : (Finset.univ.filter fun p : P4 => p.val < P.dg v).card = P.dg v := by
    have hle : P.dg v ≤ 4 := P.G.degree_le v
    generalize P.dg v = d at hle
    interval_cases d <;> decide
  have h2 : (Finset.univ.filter fun p : P4 => p.val < P.dg v).card =
      (Finset.univ.filter fun d : Fin 4 => okD v d).card := by
    refine Finset.card_bij (fun p _ => dirD v (P.nb v p)) ?_ ?_ ?_
    · intro p hp
      have ha := P.ad_nb (Finset.mem_filter.1 hp).2
      have b1 := (P.nb v p).1.isLt
      have b2 := (P.nb v p).2.isLt
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
      unfold Ad at ha; unfold dirD
      split_ifs <;> simp only [okD] <;> omega
    · intro p hp q hq h
      have hp' := (Finset.mem_filter.1 hp).2
      have hq' := (Finset.mem_filter.1 hq).2
      have ha := P.ad_nb hp'
      have hb := P.ad_nb hq'
      refine P.nb_inj hp' hq' ?_
      unfold Ad at ha hb; unfold dirD at h
      apply vext <;> split_ifs at h <;> omega
    · intro d hd
      have hd' := (Finset.mem_filter.1 hd).2
      have b1 := v.1.isLt
      have b2 := v.2.isLt
      have key : ∀ w : V s, Ad v w → dirD v w = d →
          ∃ p, ∃ _ : p ∈ Finset.univ.filter (fun p : P4 => p.val < P.dg v),
            dirD v (P.nb v p) = d := by
        intro w hw hd
        obtain ⟨p, hp, rfl⟩ := (P.ad_iff v w).1 hw
        exact ⟨p, Finset.mem_filter.2 ⟨Finset.mem_univ _, hp⟩, hd⟩
      fin_cases d <;> simp only [okD] at hd'
      · exact key (⟨v.1.val + 1, hd'⟩, v.2) (by unfold Ad; simp) (by simp [dirD])
      · exact key (⟨v.1.val - 1, by omega⟩, v.2) (by unfold Ad; simp; omega)
          (by simp only [dirD]; rw [ite_eq_right (by omega), ite_eq_left (by omega)]; rfl)
      · exact key (v.1, ⟨v.2.val + 1, hd'⟩) (by unfold Ad; simp) (by simp [dirD])
      · exact key (v.1, ⟨v.2.val - 1, by omega⟩) (by unfold Ad; simp; omega)
          (by simp only [dirD]
              rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]; rfl)
  rw [← h1, h2, Finset.card_filter, Fin.sum_univ_four]
  simp only [okD]
  have ite_cast : ∀ (c : Prop) (i j : Decidable c), @ite ℕ c i 1 0 = @ite ℕ c j 1 0 := by
    intro c i j; congr
  congr 1; congr 1; congr 1
  all_goals exact ite_cast _ _ _

/-- Interior nodes are the nodes of degree four. -/
theorem dg4 (v : V s) : P.dg v = 4 ↔
    0 < v.1.val ∧ v.1.val + 1 < s ∧ 0 < v.2.val ∧ v.2.val + 1 < s := by
  rw [P.dg_eq]; split_ifs <;> omega

theorem dg_le (v : V s) : P.dg v ≤ 4 := P.G.degree_le v

theorem dg_ge (hs : 2 ≤ s) (v : V s) : 2 ≤ P.dg v := by
  have := v.1.isLt; have := v.2.isLt
  rw [P.dg_eq]; split_ifs <;> omega

/-- Corners are the nodes of degree two. -/
theorem dg2 (hs : 2 ≤ s) (v : V s) : P.dg v = 2 ↔
    (v.1.val = 0 ∨ v.1.val + 1 = s) ∧ (v.2.val = 0 ∨ v.2.val + 1 = s) := by
  have := v.1.isLt; have := v.2.isLt
  rw [P.dg_eq]; split_ifs <;> omega

theorem dg3 (hs : 2 ≤ s) (v : V s) : P.dg v ≤ 3 ↔
    v.1.val = 0 ∨ v.1.val + 1 = s ∨ v.2.val = 0 ∨ v.2.val + 1 = s := by
  have := v.1.isLt; have := v.2.isLt
  have := P.dg4 v; have := P.dg_le v
  constructor <;> intro h <;> omega

/-! ## Unit squares: the opposite port -/

/-- **A closed walk of length four without a turn back closes a unit square**: the first and the
last edge at an interior node are perpendicular. -/
theorem square_perp {v w1 w2 w3 : V s} (_h1 : Ad v w1) (h2 : Ad w1 w2) (h3 : Ad w2 w3)
    (h4 : Ad w3 v) (h02 : w2 ≠ v) (h13 : w3 ≠ w1) :
    ¬ (w1.1.val + w3.1.val = 2 * v.1.val ∧ w1.2.val + w3.2.val = 2 * v.2.val) := by
  have a := vne h02
  have b := vne h13
  unfold Ad at *
  omega

/-- Two perpendicular neighbours of an interior node lie on a unit square. -/
theorem perp_square {v w1 w3 : V s} (h1 : Ad v w1) (h4 : Ad v w3) (h13 : w3 ≠ w1)
    (hp : ¬ (w1.1.val + w3.1.val = 2 * v.1.val ∧ w1.2.val + w3.2.val = 2 * v.2.val)) :
    ∃ w2, Ad w1 w2 ∧ Ad w2 w3 ∧ w2 ≠ v := by
  have b := vne h13
  have := w1.1.isLt; have := w1.2.isLt; have := w3.1.isLt; have := w3.2.isLt
  refine ⟨(⟨w1.1.val + w3.1.val - v.1.val, ?_⟩, ⟨w1.2.val + w3.2.val - v.2.val, ?_⟩), ?_, ?_, ?_⟩
  · unfold Ad at *; omega
  · unfold Ad at *; omega
  · unfold Ad at *; simp only; omega
  · unfold Ad at *; simp only; omega
  · intro h
    have h5 := congrArg (fun x : V s => x.1.val) h
    have h6 := congrArg (fun x : V s => x.2.val) h
    simp only at h5 h6
    unfold Ad at *; omega

/-- An interior node has a node opposite to each neighbour. -/
theorem exists_opp {v u : V s} (hv : P.dg v = 4) (h : Ad v u) :
    ∃ q : P4, q.val < P.dg v ∧ (P.nb v q).1.val + u.1.val = 2 * v.1.val ∧
      (P.nb v q).2.val + u.2.val = 2 * v.2.val := by
  have h4 := (P.dg4 v).1 hv
  have h' := h
  unfold Ad at h'
  obtain ⟨q, hq, he⟩ := (P.ad_iff v (⟨2 * v.1.val - u.1.val, by omega⟩,
    ⟨2 * v.2.val - u.2.val, by omega⟩)).1 (by unfold Ad; simp only; omega)
  refine ⟨q, hq, ?_, ?_⟩ <;> rw [he] <;> simp only <;> omega

end GP

/-! ## The border cycle -/

/-- The number of border nodes. -/
abbrev Nb (s : ℕ) : ℕ := 4 * (s - 1)

/-- First coordinate of the border node number `q`. -/
def cx (s q : ℕ) : ℕ :=
  if q < s - 1 then 0 else if q < 2 * (s - 1) then q - (s - 1)
  else if q < 3 * (s - 1) then s - 1 else 4 * (s - 1) - q
/-- Second coordinate of the border node number `q`. -/
def cy (s q : ℕ) : ℕ :=
  if q < s - 1 then q else if q < 2 * (s - 1) then s - 1
  else if q < 3 * (s - 1) then 3 * (s - 1) - q else 0

theorem cx_lt {s : ℕ} (hs : 2 ≤ s) (q : ℕ) : cx s q < s := by unfold cx; split_ifs <;> omega
theorem cy_lt {s : ℕ} (hs : 2 ≤ s) (q : ℕ) : cy s q < s := by unfold cy; split_ifs <;> omega

/-- **The border cycle**: border node number `p` modulo `4 (s - 1)`. -/
def cyc {s : ℕ} (hs : 2 ≤ s) (p : ℕ) : V s :=
  (⟨cx s (p % Nb s), cx_lt hs _⟩, ⟨cy s (p % Nb s), cy_lt hs _⟩)

theorem mod_succ' (p N : ℕ) (hN : 0 < N) :
    (p % N + 1 < N ∧ (p + 1) % N = p % N + 1) ∨ (p % N + 1 = N ∧ (p + 1) % N = 0) := by
  have h := Nat.mod_lt p hN
  rcases Nat.lt_or_ge (p % N + 1) N with h1 | h1
  · left; refine ⟨h1, ?_⟩
    rw [Nat.add_mod, Nat.mod_eq_of_lt (a := 1) (by omega), Nat.mod_eq_of_lt h1]
  · right
    have : p % N + 1 = N := by omega
    refine ⟨this, ?_⟩
    rw [← Nat.mod_add_mod, this, Nat.mod_self]

theorem cyc_mod {s : ℕ} (hs : 2 ≤ s) {p q : ℕ} (h : p % Nb s = q % Nb s) : cyc hs p = cyc hs q := by
  unfold cyc; simp only [h]

theorem cyc_inj {s : ℕ} (hs : 2 ≤ s) {p q : ℕ} (h : cyc hs p = cyc hs q) :
    p % Nb s = q % Nb s := by
  have hN : 0 < Nb s := by unfold Nb; omega
  have h1 := congrArg (fun x : V s => x.1.val) h
  have h2 := congrArg (fun x : V s => x.2.val) h
  have a := Nat.mod_lt p hN
  have b := Nat.mod_lt q hN
  simp only [cyc] at h1 h2
  unfold cx at h1; unfold cy at h2; unfold Nb at *
  split_ifs at h1 h2 <;> omega

variable {s : ℕ}

theorem cyc_ring (P : GP s) (hs : 2 ≤ s) (p : ℕ) : P.dg (cyc hs p) ≤ 3 := by
  have a := Nat.mod_lt p (show 0 < Nb s by unfold Nb; omega)
  rw [P.dg3 hs]; simp only [cyc]; unfold cx cy; unfold Nb at *
  split_ifs <;> omega

theorem cyc_corner (P : GP s) (hs : 2 ≤ s) (p : ℕ) : P.dg (cyc hs p) = 2 ↔
    (p % Nb s = 0 ∨ p % Nb s = s - 1 ∨ p % Nb s = 2 * (s - 1) ∨ p % Nb s = 3 * (s - 1)) := by
  have a := Nat.mod_lt p (show 0 < Nb s by unfold Nb; omega)
  rw [P.dg2 hs]; simp only [cyc]; unfold cx cy; unfold Nb at *
  split_ifs <;> omega

theorem ring_cyc (P : GP s) (hs : 2 ≤ s) {v : V s} (h : P.dg v ≤ 3) :
    ∃ p, p < Nb s ∧ v = cyc hs p := by
  rw [P.dg3 hs] at h
  have b1 := v.1.isLt; have b2 := v.2.isLt
  have key : ∀ q, q < Nb s → cx s q = v.1.val → cy s q = v.2.val →
      ∃ p, p < Nb s ∧ v = cyc hs p := by
    intro q hq h1 h2
    refine ⟨q, hq, vext ?_ ?_⟩
    · simp only [cyc, Nat.mod_eq_of_lt hq]; exact h1.symm
    · simp only [cyc, Nat.mod_eq_of_lt hq]; exact h2.symm
  by_cases h1 : v.1.val = 0 ∧ v.2.val + 1 < s
  · refine key v.2.val (by unfold Nb; omega) ?_ ?_ <;> simp only [cx, cy] <;>
      split_ifs <;> omega
  by_cases h2 : v.2.val + 1 = s ∧ v.1.val + 1 < s
  · refine key (v.1.val + (s - 1)) (by unfold Nb; omega) ?_ ?_ <;> simp only [cx, cy] <;>
      split_ifs <;> omega
  by_cases h3 : v.1.val + 1 = s ∧ 0 < v.2.val
  · refine key (3 * (s - 1) - v.2.val) (by unfold Nb; omega) ?_ ?_ <;> simp only [cx, cy] <;>
      split_ifs <;> omega
  · refine key (4 * (s - 1) - v.1.val) (by unfold Nb; omega) ?_ ?_ <;> simp only [cx, cy] <;>
      split_ifs <;> omega

theorem cyc_ad (hs : 2 ≤ s) (p : ℕ) : Ad (cyc hs p) (cyc hs (p + 1)) := by
  have hN : 0 < Nb s := by unfold Nb; omega
  have a := Nat.mod_lt p hN
  have b := mod_succ' p (Nb s) hN
  unfold Ad; simp only [cyc]
  generalize (p + 1) % Nb s = q' at *
  generalize p % Nb s = q at *
  unfold cx cy; unfold Nb at *
  rcases b with ⟨b1, rfl⟩ | ⟨b1, rfl⟩ <;> split_ifs <;> omega

theorem cyc_prev (hs : 2 ≤ s) (p : ℕ) : cyc hs (p + (Nb s - 1) + 1) = cyc hs p := by
  apply cyc_mod
  have hN : 0 < Nb s := by unfold Nb; omega
  rw [show p + (Nb s - 1) + 1 = p + Nb s by omega, Nat.add_mod_right]

theorem cyc_key (_hs : 2 ≤ s) {q r p' r' : ℕ} (_hq : q < Nb s) (_hr : r < Nb s)
    (b : (q + 1 < Nb s ∧ p' = q + 1) ∨ (q + 1 = Nb s ∧ p' = 0))
    (c : (r + 1 < Nb s ∧ r' = r + 1) ∨ (r + 1 = Nb s ∧ r' = 0))
    (h : (cx s q = cx s r ∧ (cy s q + 1 = cy s r ∨ cy s r + 1 = cy s q)) ∨
      (cy s q = cy s r ∧ (cx s q + 1 = cx s r ∨ cx s r + 1 = cx s q))) : p' = r ∨ r' = q := by
  unfold cx cy at h; unfold Nb at *
  by_contra hc
  rw [not_or] at hc
  obtain ⟨c1, c2⟩ := hc
  split_ifs at h <;> rcases b with ⟨b1, b2⟩ | ⟨b1, b2⟩ <;> rcases c with ⟨d1, d2⟩ | ⟨d1, d2⟩ <;>
    rcases h with ⟨h2, h3 | h3⟩ | ⟨h2, h3 | h3⟩ <;> omega

/-- The border neighbours of a border node are its two neighbours on the cycle. -/
theorem cyc_nbr (P : GP s) (hs : 2 ≤ s) (p : ℕ) {w : V s} (h : Ad (cyc hs p) w)
    (hw : P.dg w ≤ 3) : w = cyc hs (p + 1) ∨ w = cyc hs (p + (Nb s - 1)) := by
  have hN : 0 < Nb s := by unfold Nb; omega
  obtain ⟨r, hr, rfl⟩ := ring_cyc P hs hw
  have a := Nat.mod_lt p hN
  have b := mod_succ' p (Nb s) hN
  have c := mod_succ' r (Nb s) hN
  have hrr : r % Nb s = r := Nat.mod_eq_of_lt hr
  have key : (p + 1) % Nb s = r % Nb s ∨ (r + 1) % Nb s = p % Nb s := by
    rw [hrr] at c ⊢
    unfold Ad at h; simp only [cyc, hrr] at h
    exact cyc_key hs a hr b c h
  rcases key with h1 | h1
  · left; exact cyc_mod hs h1.symm
  · right
    apply cyc_mod
    have : (r + 1 + (Nb s - 1)) % Nb s = (p + (Nb s - 1)) % Nb s := by
      rw [Nat.add_mod, h1, ← Nat.add_mod]
    rw [← this, show r + 1 + (Nb s - 1) = r + Nb s by omega, Nat.add_mod_right]

/-! ## The solo walk on the border -/

/-- The port `p` of `v` is the next border port of an agent that came through `e`. -/
def IsNext (P : GP s) (v : V s) (e : Option P4) (p : P4) : Prop :=
  p.val < P.dg v ∧ e ≠ some p ∧ P.dg (P.nb v p) ≤ 3 ∧
    ∀ q : P4, q < p → ¬ (q.val < P.dg v ∧ e ≠ some q ∧ P.dg (P.nb v q) ≤ 3)

/-- One border step of an agent. -/
noncomputable def rs (P : GP s) (x : V s × Option P4) : V s × Option P4 :=
  if h : ∃ p, IsNext P x.1 x.2 p then
    (P.nb x.1 h.choose, some (P.rv x.1 h.choose)) else x

theorem IsNext.uniq {P : GP s} {v : V s} {e : Option P4} {p q : P4} (hp : IsNext P v e p)
    (hq : IsNext P v e q) : p = q := by
  rcases lt_trichotomy p q with h | h | h
  · exact absurd ⟨hp.1, hp.2.1, hp.2.2.1⟩ (hq.2.2.2 p h)
  · exact h
  · exact absurd ⟨hq.1, hq.2.1, hq.2.2.1⟩ (hp.2.2.2 q h)

theorem rs_of_next {P : GP s} {v : V s} {e : Option P4} {p : P4} (hp : IsNext P v e p) :
    rs P (v, e) = (P.nb v p, some (P.rv v p)) := by
  have h : ∃ p, IsNext P v e p := ⟨p, hp⟩
  unfold rs
  rw [dite_eq_left h, h.choose_spec.uniq hp]

theorem exists_next {P : GP s} {v : V s} {e : Option P4}
    (h : ∃ q : P4, q.val < P.dg v ∧ e ≠ some q ∧ P.dg (P.nb v q) ≤ 3) : ∃ p, IsNext P v e p := by
  let S := Finset.univ.filter fun q : P4 => q.val < P.dg v ∧ e ≠ some q ∧ P.dg (P.nb v q) ≤ 3
  have hS : S.Nonempty := by obtain ⟨q, hq⟩ := h; exact ⟨q, by
    simp only [S, Finset.mem_filter]; exact ⟨Finset.mem_univ _, hq⟩⟩
  have hm := (Finset.mem_filter.1 (S.min'_mem hS)).2
  refine ⟨S.min' hS, hm.1, hm.2.1, hm.2.2, fun q hq hc => ?_⟩
  have := S.min'_le q (by simp only [S, Finset.mem_filter]; exact ⟨Finset.mem_univ _, hc⟩)
  exact absurd hq (not_lt.2 this)

/-- A pair of opposite step sizes on the cycle. -/
def Opp2 (s a b : ℕ) : Prop := (a = 1 ∧ b = Nb s - 1) ∨ (a = Nb s - 1 ∧ b = 1)

theorem cyc_nbr' (P : GP s) (hs : 2 ≤ s) {a b : ℕ} (hab : Opp2 s a b) (p : ℕ) {w : V s}
    (h : Ad (cyc hs p) w) (hw : P.dg w ≤ 3) : w = cyc hs (p + a) ∨ w = cyc hs (p + b) := by
  rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact cyc_nbr P hs p h hw
  · exact (cyc_nbr P hs p h hw).symm

theorem cyc_ad' (hs : 2 ≤ s) {a b : ℕ} (hab : Opp2 s a b) (p : ℕ) :
    Ad (cyc hs p) (cyc hs (p + b)) := by
  rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have := cyc_ad hs (p + (Nb s - 1))
    rw [cyc_prev] at this
    unfold Ad at *; omega
  · exact cyc_ad hs p

theorem cyc_ab (hs : 2 ≤ s) {a b : ℕ} (hab : Opp2 s a b) (p : ℕ) :
    cyc hs (p + b + a) = cyc hs p := by
  apply cyc_mod
  have hN : 4 ≤ Nb s := by unfold Nb; omega
  have : p + b + a = p + Nb s := by rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  rw [this, Nat.add_mod_right]

theorem cyc_ab_ne (hs : 2 ≤ s) {a b : ℕ} (hab : Opp2 s a b) (p : ℕ) :
    cyc hs (p + a) ≠ cyc hs (p + b) := by
  intro h
  have h1 := cyc_inj hs h
  have hN : 4 ≤ Nb s := by unfold Nb; omega
  have h2 : a % Nb s = b % Nb s := Nat.ModEq.add_left_cancel' p h1
  rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h2 <;> omega

/-- One border step from a node entered from the cycle. -/
theorem rs_step (P : GP s) (hs : 2 ≤ s) {a b : ℕ} (hab : Opp2 s a b) (p : ℕ) {e : P4}
    (he : e.val < P.dg (cyc hs p)) (hn : P.nb (cyc hs p) e = cyc hs (p + a)) :
    ∃ e' : P4, rs P (cyc hs p, some e) = (cyc hs (p + b), some e') ∧
      e'.val < P.dg (cyc hs (p + b)) ∧ P.nb (cyc hs (p + b)) e' = cyc hs (p + b + a) := by
  obtain ⟨q, hq, hqn⟩ := (P.ad_iff _ _).1 (cyc_ad' hs hab p)
  have hne : e ≠ q := by rintro rfl; exact cyc_ab_ne hs hab p (hn.symm.trans hqn)
  obtain ⟨r, hr⟩ := exists_next (P := P) (v := cyc hs p) (e := some e)
    ⟨q, hq, by simpa using hne, by rw [hqn]; exact cyc_ring P hs _⟩
  have hrb : P.nb (cyc hs p) r = cyc hs (p + b) := by
    rcases cyc_nbr' P hs hab p (P.ad_nb hr.1) hr.2.2.1 with h | h
    · exact absurd (P.nb_inj he hr.1 (hn.trans h.symm)) (by simpa using hr.2.1)
    · exact h
  refine ⟨P.rv (cyc hs p) r, ?_, ?_, ?_⟩
  · rw [rs_of_next hr, hrb]
  · rw [← hrb]; exact P.rv_lt hr.1
  · rw [cyc_ab hs hab, ← hrb]; exact P.nb_rv hr.1

/-- A border state: the agent is on the border and its entry port, if any, leads to the border. -/
def RSt (P : GP s) (x : V s × Option P4) : Prop :=
  P.dg x.1 ≤ 3 ∧ ∀ p, x.2 = some p → p.val < P.dg x.1 ∧ P.dg (P.nb x.1 p) ≤ 3

/-- **The border walk goes round the cycle** in one direction. -/
theorem rs_iter (P : GP s) (hs : 2 ≤ s) {x : V s × Option P4} (hx : RSt P x) :
    ∃ p a b, Opp2 s a b ∧ x.1 = cyc hs p ∧ ∀ u, ((rs P)^[u] x).1 = cyc hs (p + b * u) ∧
      RSt P ((rs P)^[u] x) ∧ (0 < u → ∃ e : P4, ((rs P)^[u] x).2 = some e) := by
  obtain ⟨v, e⟩ := x
  obtain ⟨p, -, rfl⟩ := ring_cyc P hs hx.1
  have gen : ∀ (p a b : ℕ) (e : P4), Opp2 s a b → e.val < P.dg (cyc hs p) →
      P.nb (cyc hs p) e = cyc hs (p + a) → ∀ u, ∃ e' : P4,
        (rs P)^[u] (cyc hs p, some e) = (cyc hs (p + b * u), some e') ∧
        e'.val < P.dg (cyc hs (p + b * u)) ∧
        P.nb (cyc hs (p + b * u)) e' = cyc hs (p + b * u + a) := by
    intro p a b e hab he hn u
    induction u with
    | zero => exact ⟨e, rfl, he, hn⟩
    | succ u ih =>
      obtain ⟨e1, h1, h2, h3⟩ := ih
      obtain ⟨e2, g1, g2, g3⟩ := rs_step P hs hab (p + b * u) h2 h3
      refine ⟨e2, ?_, ?_, ?_⟩
      · rw [Function.iterate_succ_apply', h1, g1, Nat.mul_succ, Nat.add_assoc]
      · rw [Nat.mul_succ, ← Nat.add_assoc]; exact g2
      · rw [Nat.mul_succ, ← Nat.add_assoc]; exact g3
  have mkR : ∀ (q a : ℕ) (e' : P4), e'.val < P.dg (cyc hs q) → P.nb (cyc hs q) e' = cyc hs (q + a) →
      RSt P (cyc hs q, some e') := by
    intro q a e' h1 h2
    refine ⟨cyc_ring P hs _, fun r hr => ?_⟩
    obtain rfl : e' = r := by simpa using hr
    exact ⟨h1, by simp only [h2]; exact cyc_ring P hs _⟩
  cases e with
  | some e =>
    obtain ⟨he, hd⟩ := hx.2 e rfl
    have hc := cyc_nbr P hs p (P.ad_nb he) hd
    obtain ⟨a, b, hab, hn⟩ : ∃ a b, Opp2 s a b ∧ P.nb (cyc hs p) e = cyc hs (p + a) := by
      rcases hc with h | h
      · exact ⟨_, _, Or.inl ⟨rfl, rfl⟩, h⟩
      · exact ⟨_, _, Or.inr ⟨rfl, rfl⟩, h⟩
    refine ⟨p, a, b, hab, rfl, fun u => ?_⟩
    obtain ⟨e', h1, h2, h3⟩ := gen p a b e hab he hn u
    rw [h1]
    exact ⟨rfl, mkR _ _ _ h2 h3, fun _ => ⟨e', rfl⟩⟩
  | none =>
    obtain ⟨q0, hq0, hqn0⟩ := (P.ad_iff _ _).1 (cyc_ad hs p)
    obtain ⟨r, hr⟩ := exists_next (P := P) (v := cyc hs p) (e := none)
      ⟨q0, hq0, by simp, by rw [hqn0]; exact cyc_ring P hs _⟩
    obtain ⟨a, b, hab, hn⟩ : ∃ a b, Opp2 s a b ∧ P.nb (cyc hs p) r = cyc hs (p + b) := by
      rcases cyc_nbr P hs p (P.ad_nb hr.1) hr.2.2.1 with h | h
      · exact ⟨_, _, Or.inr ⟨rfl, rfl⟩, h⟩
      · exact ⟨_, _, Or.inl ⟨rfl, rfl⟩, h⟩
    refine ⟨p, a, b, hab, rfl, fun u => ?_⟩
    cases u with
    | zero => exact ⟨rfl, hx, fun h => absurd h (lt_irrefl _)⟩
    | succ u =>
      have h0 : rs P (cyc hs p, none) = (cyc hs (p + b), some (P.rv (cyc hs p) r)) := by
        rw [rs_of_next hr, hn]
      obtain ⟨e', h1, h2, h3⟩ := gen (p + b) a b (P.rv (cyc hs p) r) hab
        (by rw [← hn]; exact P.rv_lt hr.1)
        (by rw [cyc_ab hs hab, ← hn]; exact P.nb_rv hr.1) u
      rw [Function.iterate_succ_apply, h0, h1]
      have e1 : p + b + b * u = p + b * (u + 1) := by ring
      rw [e1] at h2 h3 ⊢
      exact ⟨rfl, mkR _ _ _ h2 h3, fun _ => ⟨e', rfl⟩⟩

theorem opp2_inj {a b : ℕ} (hs : 2 ≤ s) (hab : Opp2 s a b) {p u u' : ℕ} (hu : u < Nb s)
    (hu' : u' < Nb s) (h : (p + b * u) % Nb s = (p + b * u') % Nb s) : u = u' := by
  have hN : 4 ≤ Nb s := by unfold Nb; omega
  have h1 : b * u ≡ b * u' [MOD Nb s] := Nat.ModEq.add_left_cancel' p h
  have hc : Nat.gcd (Nb s) b = 1 := by
    rcases hab with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · have := (Nat.coprime_self_sub_right (n := Nb s) (m := 1) (by omega)).2
        (Nat.coprime_one_right _)
      exact this
    · simp
  have h2 := Nat.ModEq.cancel_left_of_coprime hc h1
  unfold Nat.ModEq at h2
  rwa [Nat.mod_eq_of_lt hu, Nat.mod_eq_of_lt hu'] at h2

/-- The nodes of the first `4 (s - 1)` border steps are distinct. -/
theorem rs_inj (P : GP s) (hs : 2 ≤ s) {x : V s × Option P4} (hx : RSt P x) {u u' : ℕ}
    (hu : u < Nb s) (hu' : u' < Nb s) (h : ((rs P)^[u] x).1 = ((rs P)^[u'] x).1) : u = u' := by
  obtain ⟨p, a, b, hab, -, hI⟩ := rs_iter P hs hx
  rw [(hI u).1, (hI u').1] at h
  exact opp2_inj hs hab hu hu' (cyc_inj hs h)

/-- The first `4 (s - 1)` border steps visit every border node. -/
theorem rs_cover (P : GP s) (hs : 2 ≤ s) {x : V s × Option P4} (hx : RSt P x) {w : V s}
    (hw : P.dg w ≤ 3) : ∃ u < Nb s, ((rs P)^[u] x).1 = w := by
  obtain ⟨p, a, b, hab, -, hI⟩ := rs_iter P hs hx
  obtain ⟨r, hr, rfl⟩ := ring_cyc P hs hw
  have hN : 0 < Nb s := by unfold Nb; omega
  let f : Fin (Nb s) → Fin (Nb s) := fun u => ⟨(p + b * u.val) % Nb s, Nat.mod_lt _ hN⟩
  have hf : Function.Injective f := fun u u' h =>
    Fin.ext (opp2_inj hs hab u.isLt u'.isLt (congrArg Fin.val h))
  obtain ⟨u, hu⟩ := (Finite.injective_iff_surjective.1 hf) ⟨r, hr⟩
  refine ⟨u.val, u.isLt, ?_⟩
  rw [(hI _).1]
  apply cyc_mod
  rw [Nat.mod_eq_of_lt hr]; exact congrArg Fin.val hu

/-- After `4 (s - 1)` border steps the agent is back. -/
theorem rs_return (P : GP s) (hs : 2 ≤ s) {x : V s × Option P4} (hx : RSt P x) :
    ((rs P)^[Nb s] x).1 = x.1 := by
  obtain ⟨p, a, b, hab, h0, hI⟩ := rs_iter P hs hx
  rw [(hI _).1, h0]
  exact cyc_mod hs (by rw [Nat.add_mul_mod_self_right])

theorem rs_state (P : GP s) (hs : 2 ≤ s) {x : V s × Option P4} (hx : RSt P x) (u : ℕ) :
    RSt P ((rs P)^[u] x) := by
  obtain ⟨p, a, b, hab, h0, hI⟩ := rs_iter P hs hx
  exact (hI u).2.1

theorem cyc_step_b (hs : 2 ≤ s) {a b : ℕ} (hab : Opp2 s a b) (p u : ℕ) :
    (b = 1 ∧ (p + b * u) % Nb s = (p + u) % Nb s) ∨
      (b = Nb s - 1 ∧ (p + b * u + u) % Nb s = p % Nb s) := by
  have hN : 4 ≤ Nb s := by unfold Nb; omega
  rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · right
    refine ⟨rfl, ?_⟩
    have : p + (Nb s - 1) * u + u = p + Nb s * u := by
      obtain ⟨m, hm⟩ : ∃ m, Nb s = m + 1 := ⟨Nb s - 1, by omega⟩
      rw [hm]; simp; ring
    rw [this, Nat.add_mul_mod_self_left]
  · left; exact ⟨rfl, by rw [one_mul]⟩

/-- Within `s - 1` border steps the agent meets a corner. -/
theorem rs_corner (P : GP s) (hs : 2 ≤ s) {x : V s × Option P4} (hx : RSt P x) :
    ∃ u ≤ s - 1, P.dg ((rs P)^[u] x).1 = 2 := by
  obtain ⟨p, a, b, hab, h0, hI⟩ := rs_iter P hs hx
  have hN : 0 < Nb s := by unfold Nb; omega
  have hq := Nat.mod_lt p hN
  have hNe : Nb s = 4 * (s - 1) := rfl
  rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · -- downwards
    obtain ⟨u, hu, hc⟩ : ∃ u ≤ s - 1, u ≤ p % Nb s ∧ (p % Nb s - u = 0 ∨ p % Nb s - u = s - 1 ∨
        p % Nb s - u = 2 * (s - 1) ∨ p % Nb s - u = 3 * (s - 1)) := by
      by_cases h1 : p % Nb s < s - 1
      · exact ⟨p % Nb s, by omega, by omega⟩
      by_cases h2 : p % Nb s < 2 * (s - 1)
      · exact ⟨p % Nb s - (s - 1), by omega, by omega⟩
      by_cases h3 : p % Nb s < 3 * (s - 1)
      · exact ⟨p % Nb s - 2 * (s - 1), by omega, by omega⟩
      · exact ⟨p % Nb s - 3 * (s - 1), by omega, by omega⟩
    refine ⟨u, hu, ?_⟩
    rw [(hI u).1]
    have : cyc hs (p + (Nb s - 1) * u) = cyc hs (p % Nb s - u) := by
      apply cyc_mod
      have e1 : (p + (Nb s - 1) * u) % Nb s = (p % Nb s + (Nb s - 1) * u) % Nb s := by
        rw [Nat.mod_add_mod]
      have e2 : p % Nb s + (Nb s - 1) * u = (p % Nb s - u) + Nb s * u := by
        obtain ⟨m, hm⟩ : ∃ m, Nb s = m + 1 := ⟨Nb s - 1, by omega⟩
        have : (Nb s - 1) * u + u = Nb s * u := by rw [hm]; simp; ring
        omega
      rw [e1, e2, Nat.add_mul_mod_self_left]
    rw [this, cyc_corner P hs, Nat.mod_eq_of_lt (by omega)]
    exact hc.2
  · obtain ⟨u, hu, hc⟩ : ∃ u ≤ s - 1, ((p % Nb s + u = s - 1 ∨
        p % Nb s + u = 2 * (s - 1) ∨ p % Nb s + u = 3 * (s - 1)) ∨ p % Nb s + u = Nb s) := by
      by_cases h1 : p % Nb s < s - 1
      · exact ⟨s - 1 - p % Nb s, by omega, by omega⟩
      by_cases h2 : p % Nb s < 2 * (s - 1)
      · exact ⟨2 * (s - 1) - p % Nb s, by omega, by omega⟩
      by_cases h3 : p % Nb s < 3 * (s - 1)
      · exact ⟨3 * (s - 1) - p % Nb s, by omega, by omega⟩
      · exact ⟨4 * (s - 1) - p % Nb s, by omega, by omega⟩
    refine ⟨u, hu, ?_⟩
    rw [(hI u).1, one_mul, cyc_corner P hs, ← Nat.mod_add_mod]
    rcases hc with hc | hc
    · rw [Nat.mod_eq_of_lt (by omega)]; right; exact hc
    · left; rw [hc, Nat.mod_self]

/-! ## Columns seen from a corner -/

/-- **A chart of the grid from a corner**: `L t j` is the node of the column `j` at depth `t`,
where the columns are numbered along the border walk of a state `x` standing at a corner. -/
structure Chart (P : GP s) (x : V s × Option P4) (L : ℕ → ℕ → V s) : Prop where
  top : ∀ j < s, ((rs P)^[j] x).1 = L 0 j
  inj : ∀ t j t' j', t < s → j < s → t' < s → j' < s → L t j = L t' j' → t = t' ∧ j = j'
  surj : ∀ w, ∃ t j, t < s ∧ j < s ∧ w = L t j
  ad : ∀ t j, t + 1 < s → j < s → Ad (L t j) (L (t + 1) j)
  deg : ∀ t j, t < s → j < s → (P.dg (L t j) = 4 ↔ 0 < t ∧ t + 1 < s ∧ 0 < j ∧ j + 1 < s)
  opp : ∀ t j w, t + 2 < s → j < s → w.1.val + (L t j).1.val = 2 * (L (t + 1) j).1.val →
    w.2.val + (L t j).2.val = 2 * (L (t + 1) j).2.val → w = L (t + 2) j
  inw : ∀ j w, 0 < j → j + 1 < s → Ad (L 0 j) w → P.dg w = 4 → w = L 1 j

/-- The coordinate change `i ↦ i` or `i ↦ s - 1 - i`. -/
def fl (s : ℕ) (f : Bool) (i : ℕ) : ℕ := if f then min i (s - 1) else s - 1 - i

theorem fl_lt (hs : 2 ≤ s) (f : Bool) (i : ℕ) : fl s f i < s := by
  unfold fl; split_ifs <;> omega

/-- The eight candidate charts. -/
def chL (hs : 2 ≤ s) (sw f g : Bool) (t j : ℕ) : V s :=
  if sw then (⟨fl s f t, fl_lt hs f t⟩, ⟨fl s g j, fl_lt hs g j⟩)
  else (⟨fl s f j, fl_lt hs f j⟩, ⟨fl s g t, fl_lt hs g t⟩)

theorem chart_of_top (P : GP s) (hs : 2 ≤ s) {x : V s × Option P4} (sw f g : Bool)
    (h : ∀ j < s, ((rs P)^[j] x).1 = chL hs sw f g 0 j) : Chart P x (chL hs sw f g) where
  top := h
  inj := by
    intro t j t' j' ht hj ht' hj' he
    have h1 := congrArg (fun x : V s => x.1.val) he
    have h2 := congrArg (fun x : V s => x.2.val) he
    cases sw <;> cases f <;> cases g <;> simp [chL, fl] at h1 h2 <;> omega
  surj := by
    intro w
    have b1 := w.1.isLt; have b2 := w.2.isLt
    cases sw
    · refine ⟨fl s g w.2.val, fl s f w.1.val, fl_lt hs _ _, fl_lt hs _ _, ?_⟩
      apply vext <;> cases f <;> cases g <;> simp [chL, fl] <;> omega
    · refine ⟨fl s f w.1.val, fl s g w.2.val, fl_lt hs _ _, fl_lt hs _ _, ?_⟩
      apply vext <;> cases f <;> cases g <;> simp [chL, fl] <;> omega
  ad := by
    intro t j ht hj
    unfold Ad
    cases sw <;> cases f <;> cases g <;> simp [chL, fl] <;> omega
  deg := by
    intro t j ht hj
    rw [P.dg4]
    cases sw <;> cases f <;> cases g <;> simp [chL, fl] <;> omega
  opp := by
    intro t j w ht hj h1 h2
    have b1 := w.1.isLt; have b2 := w.2.isLt
    apply vext <;> cases sw <;> cases f <;> cases g <;> simp [chL, fl] at h1 h2 ⊢ <;> omega
  inw := by
    intro j w hj hj' ha hd
    rw [P.dg4] at hd
    unfold Ad at ha
    apply vext <;> cases sw <;> cases f <;> cases g <;> simp [chL, fl] at ha ⊢ <;> omega

/-- **Every border walk that starts at a corner has a chart.** -/
theorem exists_chart (P : GP s) (hs : 2 ≤ s) {x : V s × Option P4} (hx : RSt P x)
    (hc : P.dg x.1 = 2) : ∃ L, Chart P x L := by
  obtain ⟨p, a, b, hab, h0, hI⟩ := rs_iter P hs hx
  have hN : 0 < Nb s := by unfold Nb; omega
  have hNe : Nb s = 4 * (s - 1) := rfl
  rw [h0, cyc_corner P hs] at hc
  have hq := Nat.mod_lt p hN
  have key : ∀ sw f g, (∀ j < s, ∀ q, ((b = 1 ∧ q = (p % Nb s + j) % Nb s) ∨
      (b = Nb s - 1 ∧ q < Nb s ∧ (q + j) % Nb s = p % Nb s)) →
      cx s q = (chL hs sw f g 0 j).1.val ∧ cy s q = (chL hs sw f g 0 j).2.val) →
      ∃ L, Chart P x L := by
    intro sw f g h
    refine ⟨_, chart_of_top P hs sw f g fun j hj => ?_⟩
    rw [(hI j).1]
    have hj' := h j hj ((p + b * j) % Nb s) (by
      rcases cyc_step_b hs hab p j with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left; exact ⟨h1, by rw [h2, Nat.mod_add_mod]⟩
      · right; exact ⟨h1, Nat.mod_lt _ hN, by rw [Nat.mod_add_mod]; exact h2⟩)
    exact vext hj'.1 hj'.2
  have m1 : ∀ x, x < Nb s → x % Nb s = x := fun x h => Nat.mod_eq_of_lt h
  have m2 : ∀ x, Nb s ≤ x → x < 2 * Nb s → x % Nb s = x - Nb s := fun x h h' => by
    rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)]
  have m3 : ∀ x, x < 2 * Nb s → (x < Nb s ∧ x % Nb s = x) ∨ (Nb s ≤ x ∧ x % Nb s = x - Nb s) := by
    intro x hx
    rcases Nat.lt_or_ge x (Nb s) with h | h
    · exact Or.inl ⟨h, m1 x h⟩
    · exact Or.inr ⟨h, m2 x h hx⟩
  generalize p % Nb s = q0 at *
  have hb : b = 1 ∨ b = Nb s - 1 := by rcases hab with ⟨-, h⟩ | ⟨-, h⟩ <;> [right; left] <;> exact h
  have hN4 : 4 ≤ Nb s := by omega
  rcases hb with rfl | hb <;> rcases hc with rfl | hc | hc | hc
  · refine key true true true fun j hj q hq => ?_
    have := m3 (0 + j) (by omega)
    simp only [chL, fl, cx, cy, ↓reduceIte]; split_ifs <;> omega
  · refine key false true false fun j hj q hq => ?_
    have := m3 (q0 + j) (by omega)
    simp only [chL, fl, cx, cy, Bool.false_eq_true, ↓reduceIte]; split_ifs <;> omega
  · refine key true false false fun j hj q hq => ?_
    have := m3 (q0 + j) (by omega)
    simp only [chL, fl, cx, cy, Bool.false_eq_true, ↓reduceIte]; split_ifs <;> omega
  · refine key false false true fun j hj q hq => ?_
    have := m3 (q0 + j) (by omega)
    simp only [chL, fl, cx, cy, Bool.false_eq_true, ↓reduceIte]; split_ifs <;> omega
  · refine key false true true fun j hj q hq => ?_
    have hq' : q < Nb s ∧ (q + j) % Nb s = 0 := by omega
    have := m3 (q + j) (by omega)
    simp only [chL, fl, cx, cy, Bool.false_eq_true, ↓reduceIte]; split_ifs <;> omega
  · refine key true true false fun j hj q hq => ?_
    have hq' : q < Nb s ∧ (q + j) % Nb s = q0 := by omega
    have := m3 (q + j) (by omega)
    simp only [chL, fl, cx, cy, Bool.false_eq_true, ↓reduceIte]; split_ifs <;> omega
  · refine key false false false fun j hj q hq => ?_
    have hq' : q < Nb s ∧ (q + j) % Nb s = q0 := by omega
    have := m3 (q + j) (by omega)
    simp only [chL, fl, cx, cy, Bool.false_eq_true, ↓reduceIte]; split_ifs <;> omega
  · refine key true false true fun j hj q hq => ?_
    have hq' : q < Nb s ∧ (q + j) % Nb s = q0 := by omega
    have := m3 (q + j) (by omega)
    simp only [chL, fl, cx, cy, Bool.false_eq_true, ↓reduceIte]; split_ifs <;> omega

end MobilityMatters.Survey.Dispersion.CrashGridSqrt

module

public import MobilityMatters.Survey.ConsensusAmoebots.BinaryLower
public import MobilityMatters.Theorems.SilbotLesc.Safety
public import MobilityMatters.Theorems.SilbotLesc.Exists

@[expose] public section

/-!
# Binary consensus by silent particles: algorithm QTBC, four colours and `Theta(n)` epochs

Hub task 6799.  Source: [DiLuna2026Consensus] (`DiLuna2026Consensus.pdf`), Theorem 10 (p. 13) with its
proof (pp. 13-15), Algorithm 2 = QTBC (p. 13), Algorithm 1 = LE (p. 11).  Model: `model_binary` of
`ConsensusModel.lean`, unchanged.

Theorem 10: "For any k >= 2, Algorithm QTBC optimally solves the Binary Consensus problem quiescently
terminating in Theta(k) epochs for particles under SILBOT, with the back-contraction, and FCOM, with
just 4 colors."

| Source | Lean name | Status |
|---|---|---|
| Algorithm 2, QTBC (p. 13), with Algorithm 1 (p. 11), small configuration (p. 12), elected leader (p. 11) | `qtbc`, `qtbcRule` | DEFINED |
| Theorem 10, correctness and quiescent termination, every `k >= 2` | `qtbc_solves` | PROVED (one step of the source's proof repaired, see below) |
| Theorem 10, `O(k)` epochs | `qtbc_bound`, `qtbc_time` (at most `2 n + 2`) | PROVED |
| Theorem 10, upper bound: 4 colours, no memory, any number of particles, time, at one algorithm | `qtbc_theorem10` | PROVED |
| Atomic commitment (p. 7): `c3` iff some particle starts with `c1`, else `c2` | `qtbc_commit` | PROVED |
| "Particles never change their positions" (p. 12) | `qtbc_positions`; at the end `shape = init`, `qtbc_commit` | PROVED |
| Row `DiLuna2026Consensus_binary_0` | `obligation_DiLuna2026Consensus_binary_0_at_model` | PROVED |
| Row `optimal_time_binary`, `Theta(n)` | `obligation_optimal_time_binary_at_model` | PROVED; the lower bound is the accepted one of `BinaryLower.lean`, on the split line and not on the source's instance |
| Optimality in the colours (Claim 8, Corollary 9) | row `lb_DiLuna2026Consensus_binary_0` | REFUTED in `BinaryThreeColours.lean` (hub task 7366): three colours suffice, so four are not optimal |

The row leaves the slots for the agents and the memory `finite`; `qtbc_theorem10` states the source's
values at the same algorithm.  The constant in `2 n + 2` is ours; the source gives `O(k)`.

## The repaired step

**The repair is ours, not the source's.**  With a `c1` at the start, the source shows that the set `E`
of the particles that never expanded stays connected (p. 14): "all the contracted neighbors of q belong
to E, and since G(N(q, C)) is connected and not empty, E remains connected after q expands".  This reads
the neighbours at the time of the expansion, but the rule was tested at the Look, and the model lets a
Move carry out an old decision (p. 6).  Two particles can even expand toward each other, when the first
has contracted back in between, so the argument for the leader election alone (`stale_safe`, whose trace
excludes this) does not apply.  `Qtbc.stale_connected` proves the step with stale decisions: if `p`
leaves toward `q` and `q` had left toward `p`, then at most one common neighbour is left, because two
would make each of the two degree tests (line 4 of Algorithm 1) refer to an earlier set than the other.
The only assumption is that the sets are nonempty; the neighbours of a `c1` particle never expand.

## Free choices of the source

"Toward one of its neighbors" (line 12) and "`p` expands along `(p, q)`" for two contracted neighbours
(Algorithm 1, line 2) are fixed by the rule in the particle's own frame, which is arbitrary.  LE is
the library's `lesc`, the rule of the paper that the source cites for it, on the view without colours.

## Proof

* `Qtbc.chosen_dec`: the rule on the view is the relation `Dec` on the configuration.
* A `c1` at the start: `Qtbc.no2`, nobody ever takes `c2`; every other particle that sees `c1` or `c3`
  takes `c3` at each activation (`Qtbc.three_inv`).
* All `c0`: up to the first decision for `c2` the run is one of the leader election, so `stale_safe` and
  `exists_target` apply (`Qtbc.good_before`), and each epoch expands a particle for good or `c2` appears
  (`Qtbc.epoch_erodes`), at the latest in epoch `n + 1`.  From that decision on, `Qtbc.Post` is
  invariant: every `c2` particle has a `c2` neighbour, or is the only one, a leader with an expanded
  neighbour.  So it takes `c2` again.
* `Qtbc.finish`: the decision spreads by one hop per epoch, and one more epoch declares it.

## Sanity facts

`qtbc_sanity`: an admitted instance, solved by QTBC, on which `constAlgo` fails.  Since QTBC solves every
admitted instance, the lower bound row of `BinaryLower.lean` is not vacuous.
-/

namespace MobilityMatters.Survey.ConsensusAmoebots

open MobilityMatters MobilityMatters.Matter Formalization
open MobilityMatters.Assemble.Matter MobilityMatters.Assemble.Matter.Silbot
open Survey.LeaderElectionAmoebots.SilbotLesc
open scoped Classical
noncomputable section

/-! ## The algorithm -/

/-- A visible node as the leader-election rule reads it: colours are dropped. -/
def cellOf {q : ℕ} : Option (Seen q) → Silbot.Cell
  | none => .empty
  | some s => if s.expanded then .expanded else .contracted

/-- The view of Algorithm LE.  The own node, which `ColView.far` leaves empty, is filled in: `p`
counts among the contracted neighbours of its neighbours. -/
def leView {q : ℕ} (v : ColView q) : Silbot.View where
  near d := cellOf (v.near d)
  far d e := if e = d + 3 then (if v.expanded then .expanded else .contracted)
    else cellOf (v.far d e)
  nearEdge _ := false
  farEdge _ _ := false

/-- `N2(p)`: the particles seen. -/
def Sees {q : ℕ} (v : ColView q) (s : Seen q) : Prop :=
  (∃ d, v.near d = some s) ∨ ∃ d e, v.far d e = some s

/-- The visible particles and `p` itself, in local coordinates, whatever their state. -/
def localOccupied {q : ℕ} (v : ColView q) : Set Node :=
  {x | x = 0 ∨ (∃ d, v.near d ≠ none ∧ x = dirVec d) ∨
    ∃ d e, v.far d e ≠ none ∧ x = dirVec d + dirVec e}

/-- Small configuration (p. 12): mutually adjacent, hence at most three. -/
def seesSmall {q : ℕ} (v : ColView q) : Prop :=
  ∀ x ∈ localOccupied v, ∀ y ∈ localOccupied v, x ≠ y → lattice.Adj x y

/-- `p` is an elected leader (p. 11). -/
def isLeader {q : ℕ} (v : ColView q) : Prop := v.expanded = false ∧ locFinal (leView v)

/-- Lines 6 and 11: all neighbours have colour `c` and are contracted. -/
def nbrsDone {q : ℕ} (v : ColView q) (c : Fin q) : Prop :=
  ∀ d s, v.near d = some s → s.colour = c ∧ s.expanded = false

/-- Lines 3-6 and 8-11: take colour `c`, back-contract if expanded, declare if `nbrsDone`. -/
def take {q : ℕ} (v : ColView q) (c : Fin q) : Act q (ZMod 6) :=
  ⟨some c, if v.expanded then .back else .stay, decide (nbrsDone v c)⟩

/-- Algorithm 2 (p. 13). -/
def qtbcRule (v : ColView 4) : Act 4 (ZMod 6) :=
  if ∃ s, Sees v s ∧ (s.colour = 1 ∨ s.colour = 3) then take v 3
  else if ((isLeader v ∨ seesSmall v) ∧ ∃ d s, v.near d = some s ∧ s.expanded = true) ∨
      ∃ d s, v.near d = some s ∧ s.colour = 2 then take v 2
  else if h : v.expanded = false ∧ seesSmall v ∧ (∀ s, Sees v s → s.expanded = false) ∧
      ∃ d, v.near d ≠ none then ⟨none, .expand h.2.2.2.choose, false⟩
  else if v.expanded then ⟨none, .stay, false⟩
  else match lesc (leView v) with
    | .stay => ⟨none, .stay, false⟩
    | .expand d => ⟨none, .expand d, false⟩

/-- **Algorithm QTBC**: `c0, c1, c2, c3` are `0, 1, 2, 3`. -/
def qtbc : Algo where
  q := 4
  c0 := 0
  c1 := 1
  ne := by decide
  dec c := if c = 1 ∨ c = 3 then .one else .zero
  rule := qtbcRule

namespace Qtbc

/-! ## Connectivity of the contracted nodes under stale decisions -/

theorem deg_mono {A B : Set Node} (h : A ⊆ B) (x : Node) : deg A x ≤ deg B x := by
  unfold deg
  refine Finset.card_le_card fun d hd => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd ⊢
  exact h hd

theorem triple_card : ∀ d : ZMod 6, ({d - 1, d, d + 1} : Finset (ZMod 6)).card = 3 := by decide

/-- If `p` may expand toward `q` and has two further contracted neighbours, then `p` has exactly three
and `q` at least four (the degree test of the leader election rule). -/
theorem targets_card {C : Set Node} {p q y1 y2 : Node} (hq : q ∈ targets C p) (h1 : y1 ∈ N1 C p)
    (h2 : y2 ∈ N1 C p) (h12 : y1 ≠ y2) (h1q : y1 ≠ q) (h2q : y2 ≠ q) :
    deg C p = 3 ∧ 3 < deg C q := by
  rcases hq with ⟨-, -, ⟨d, hN | hN, hqN⟩ | ⟨d, hN, rfl, -, h3, -⟩⟩
  · rw [hN] at h1 h2
    exact absurd (h1.trans h2.symm) h12
  · rw [hN] at h1 h2 hqN
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h1 h2 hqN
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases hqN with h | h <;>
      simp_all
  · refine ⟨?_, h3⟩
    have hT : vbT C p = {d - 1, d, d + 1} :=
      Finset.coe_inj.1 (Set.image_injective.2 (vb_shift_injective p)
        (by rw [← vb_N1_eq C p, hN]; simp [Set.image_insert_eq]))
    change (vbT C p).card = 3
    rw [hT, triple_card]

/-- **The contracted nodes stay connected, stale decisions included** (repair of [DiLuna2026Consensus],
proof of Theorem 10, p. 14).  Each step removes a node `p` that decided on an earlier set `C s` to
expand toward `q`; nothing is assumed about `q` at the time of the removal, but the sets are nonempty. -/
theorem stale_connected {C : ℕ → Set Node} (h0 : ConnectedShape (C 0))
    (hC : ∀ t, C (t + 1) = C t ∨ ∃ p q s, s ≤ t ∧ p ∈ C t ∧ C (t + 1) = C t \ {p} ∧
      q ∈ targets (C s) p) (hne : ∀ t, (C t).Nonempty) : ∀ t, ConnectedShape (C t) := by
  have anti : Antitone C := by
    apply antitone_nat_of_succ_le
    intro t
    rcases hC t with h | ⟨p, q, s, -, -, h, -⟩
    · exact h.le
    · rw [h]; exact Set.sdiff_subset
  have removed : ∀ (x : Node) (a n : ℕ), x ∈ C a → x ∉ C (a + n) →
      ∃ z s', s' ≤ a + n ∧ z ∈ targets (C s') x := by
    intro x a n hxa
    induction n with
    | zero => exact fun h => absurd hxa h
    | succ n ih =>
      intro hxb
      by_cases hxm : x ∈ C (a + n)
      · rcases hC (a + n) with h | ⟨p, q, s, hs, -, h, hq⟩
        · exact (hxb (show x ∈ C (a + n + 1) by rw [h]; exact hxm)).elim
        · have hxp : x = p := by
            by_contra hne
            exact hxb (show x ∈ C (a + n + 1) by rw [h]; exact ⟨hxm, hne⟩)
          subst hxp
          exact ⟨q, s, by omega, hq⟩
      · obtain ⟨z, s', h1, h2⟩ := ih hxm
        exact ⟨z, s', by omega, h2⟩
  intro t
  induction t with
  | zero => exact h0
  | succ t ih =>
    rcases hC t with h | ⟨p, q, s, hst, hpt, h, hq⟩
    · rw [h]; exact ih
    have hsub : C t ⊆ C s := anti hst
    obtain ⟨hqs, hpq⟩ := sf_target_mem hq
    have hex : ∃ y ∈ C t, lattice.Adj p y := by
      by_contra hN
      push Not at hN
      have h1 := sf_singleton ih hpt hN
      obtain ⟨x, hx⟩ := hne (t + 1)
      rw [h, h1] at hx
      exact hx.2 hx.1
    obtain ⟨r, hr, hrp, hN⟩ : ∃ r ∈ C t, r ≠ p ∧
        ∀ y ∈ C t, lattice.Adj p y → y = r ∨ lattice.Adj r y := by
      by_cases hqt : q ∈ C t
      · exact ⟨q, hqt, hpq.ne.symm,
          fun y hy hpy => sf_arc hq ((vb_mem_N1 _ _ _).2 ⟨hsub hy, hpy⟩)⟩
      obtain ⟨y1, hy1, hpy1⟩ := hex
      have hqadj : ∀ y ∈ C t, lattice.Adj p y → lattice.Adj q y := by
        intro y hy hpy
        rcases sf_arc hq ((vb_mem_N1 _ _ _).2 ⟨hsub hy, hpy⟩) with h' | h'
        · exact (hqt (by rw [← h']; exact hy)).elim
        · exact h'
      suffices hall : ∀ y ∈ C t, lattice.Adj p y → y = y1 from
        ⟨y1, hy1, hpy1.ne.symm, fun y hy hpy => Or.inl (hall y hy hpy)⟩
      obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hst
      obtain ⟨z, s', hs', hz⟩ := removed q s n hqs hqt
      have hsub' : C (s + n) ⊆ C s' := anti hs'
      by_cases hzp : z = p
      · subst hzp
        intro y hy hpy
        by_contra hne'
        have hyq : ∀ x ∈ C (s + n), x ≠ q := fun x hx hxq => hqt (hxq ▸ hx)
        have c1 := targets_card hq ((vb_mem_N1 _ _ _).2 ⟨hsub hy, hpy⟩)
          ((vb_mem_N1 _ _ _).2 ⟨hsub hy1, hpy1⟩) hne' (hyq _ hy) (hyq _ hy1)
        have c2 := targets_card hz ((vb_mem_N1 _ _ _).2 ⟨hsub' hy, hqadj y hy hpy⟩)
          ((vb_mem_N1 _ _ _).2 ⟨hsub' hy1, hqadj y1 hy1 hpy1⟩) hne' hpy.ne.symm hpy1.ne.symm
        rcases le_total s s' with hle | hle
        · have := deg_mono (anti hle) z
          omega
        · have := deg_mono (anti hle) q
          omega
      · obtain ⟨-, hqz⟩ := sf_target_mem hz
        have hzpadj : lattice.Adj z p := by
          rcases sf_arc hz ((vb_mem_N1 _ _ _).2 ⟨hsub' hpt, hpq.symm⟩) with h' | h'
          · exact absurd h'.symm hzp
          · exact h'
        have hall : ∀ y ∈ C (s + n), lattice.Adj p y → y = z := by
          intro y hy hpy
          have hqy := hqadj y hy hpy
          rcases sf_arc hz ((vb_mem_N1 _ _ _).2 ⟨hsub' hy, hqy⟩) with h' | h'
          · exact h'
          · exact (sf_no_k4 hpq hzpadj.symm hqz hpy hqy h').elim
        intro y hy hpy
        rw [hall y hy hpy, hall y1 hy1 hpy1]
    rw [h]
    exact sf_conn_remove ih hr hrp hN

/-- The leader election rule reads only the two-hop ball. -/
theorem targets_congr {C C' : Set Node} {p : Node} (h : ∀ x ∈ Ball2 p, (x ∈ C ↔ x ∈ C')) :
    targets C p = targets C' p := by
  have key : ∀ {A B : Set Node}, (∀ x ∈ Ball2 p, (x ∈ A ↔ x ∈ B)) → targets A p ⊆ targets B p := by
    intro A B h q hq
    have hp : p ∈ Ball2 p := Or.inl rfl
    have hN : N1 A p = N1 B p := by
      ext x
      exact and_congr_left fun hx => h x (Or.inr (Or.inl hx))
    have hD : ∀ e, deg A (p + dirVec e) = deg B (p + dirVec e) := by
      intro e
      unfold deg
      congr 1
      ext d
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact h _ (Or.inr (Or.inr ⟨p + dirVec e, ⟨e, rfl⟩, ⟨d, rfl⟩⟩))
    have hL : LocFinal B p → LocFinal A p := fun hB x hx y hy hxy =>
      hB x ⟨(h x hx.2).1 hx.1, hx.2⟩ y ⟨(h y hy.2).1 hy.1, hy.2⟩ hxy
    obtain ⟨a, b, c⟩ := hq
    refine ⟨(h p hp).1 a, fun hB => b (hL hB), ?_⟩
    rcases c with ⟨d, h1, h2⟩ | ⟨d, h1, rfl, h2, h3, h4⟩
    · left
      rw [hN] at h1 h2
      exact ⟨d, h1, h2⟩
    · right
      rw [hN] at h1
      rw [hD] at h2 h3 h4
      exact ⟨d, h1, rfl, h2, h3, h4⟩
  exact Set.Subset.antisymm (key h) (key fun x hx => (h x hx).symm)

/-! ## The decisions of QTBC in global terms -/

/-- The node of particle `i`; it never changes (`qtbc_positions`). -/
abbrev hd (w : MatterInstance) (i : Fin w.n) : Node := (w.init i).head

/-- Particle `i` is contracted. -/
def Cont {n : ℕ} (s : CState (Fin n) 4) (i : Fin n) : Prop := (s.shape i).tail = none

variable {w : MatterInstance}

/-- `j` is another particle within two hops of `i`. -/
def Vis (w : MatterInstance) (i j : Fin w.n) : Prop := j ≠ i ∧ hd w j ∈ Ball2 (hd w i)

/-- `j` is a neighbour of `i`. -/
def Nb (w : MatterInstance) (i j : Fin w.n) : Prop := lattice.Adj (hd w i) (hd w j)

theorem Nb.symm {i j : Fin w.n} (h : Nb w i j) : Nb w j i := SimpleGraph.Adj.symm h

theorem Nb.vis {i j : Fin w.n} (h : Nb w i j) : Vis w i j :=
  ⟨fun e => by subst e; exact h.ne rfl, Or.inr (Or.inl h)⟩

theorem Vis.symm {i j : Fin w.n} (h : Vis w i j) : Vis w j i := by
  refine ⟨h.1.symm, ?_⟩
  rcases h.2 with e | e | ⟨y, e1, e2⟩
  · exact Or.inl e.symm
  · exact Or.inr (Or.inl e.symm)
  · exact Or.inr (Or.inr ⟨y, e2.symm, e1.symm⟩)

/-- Line 2: a particle in the visibility range has colour `c1` or `c3`. -/
def Sees13 (w : MatterInstance) (s : CState (Fin w.n) 4) (i : Fin w.n) : Prop :=
  ∃ j, Vis w i j ∧ (s.colour j = 1 ∨ s.colour j = 3)

/-- `i` sees a small configuration. -/
def Small (w : MatterInstance) (i : Fin w.n) : Prop := LocFinal (contractedSet w.init) (hd w i)

/-- Line 7. -/
def Sees2 (w : MatterInstance) (s : CState (Fin w.n) 4) (i : Fin w.n) : Prop :=
  (((Cont s i ∧ LocFinal (contractedSet s.shape) (hd w i)) ∨ Small w i) ∧
    ∃ j, Nb w i j ∧ ¬ Cont s j) ∨ ∃ j, Nb w i j ∧ s.colour j = 2

/-- Line 12. -/
def Fresh (w : MatterInstance) (s : CState (Fin w.n) 4) (i : Fin w.n) : Prop :=
  Cont s i ∧ Small w i ∧ (∀ j, Vis w i j → Cont s j) ∧ ∃ j, Nb w i j

/-- The action `p` recolours to `c`, contracts back, and declares iff all neighbours are done. -/
def Takes (w : MatterInstance) (s : CState (Fin w.n) 4) (i : Fin w.n) (c : Fin 4)
    (p : Act 4 Node) : Prop :=
  p.recolour = some c ∧ (p.mv = .stay ∨ p.mv = .back) ∧ (¬ Cont s i → p.mv = .back) ∧
    (p.halt = true ↔ ∀ j, Nb w i j → s.colour j = c ∧ Cont s j)

/-- What particle `i` decides on the configuration `s`. -/
inductive Dec (w : MatterInstance) (s : CState (Fin w.n) 4) (i : Fin w.n) : Act 4 Node → Prop
  | three {p} : Sees13 w s i → Takes w s i 3 p → Dec w s i p
  | two {p} : ¬ Sees13 w s i → Sees2 w s i → Takes w s i 2 p → Dec w s i p
  | fresh (j) : ¬ Sees13 w s i → ¬ Sees2 w s i → Fresh w s i → Nb w i j →
      Dec w s i ⟨none, .expand (hd w j), false⟩
  | wait : ¬ Sees13 w s i → ¬ Sees2 w s i → ¬ Fresh w s i → ¬ Cont s i →
      Dec w s i ⟨none, .stay, false⟩
  | rest : ¬ Sees13 w s i → ¬ Sees2 w s i → ¬ Fresh w s i → Cont s i →
      targets (contractedSet s.shape) (hd w i) = ∅ → Dec w s i ⟨none, .stay, false⟩
  | elect (q) : ¬ Sees13 w s i → ¬ Sees2 w s i → ¬ Fresh w s i → Cont s i →
      q ∈ targets (contractedSet s.shape) (hd w i) → Dec w s i ⟨none, .expand q, false⟩

/-- The particles stand where they started. -/
def Heads (w : MatterInstance) (s : CState (Fin w.n) 4) : Prop := ∀ i, (s.shape i).head = hd w i

theorem hd_inj (hw : CAdmits w) {i j : Fin w.n} (h : hd w i = hd w j) : i = j := by
  by_contra hne
  exact (hw.2.1.2 i j hne).1 h

theorem exp_iff (a : Amp) : a.expanded ↔ a.tail ≠ none := by
  unfold Amp.expanded
  cases a.tail <;> simp

section Bridge
variable {s : CState (Fin w.n) 4} {i : Fin w.n} {o : LocalOrientation}

theorem seenAt_spec (hH : Heads w s) {x : Node} {σ : Seen 4} (h : seenAt s i o x = some σ) :
    ∃ j, j ≠ i ∧ hd w j = x ∧ σ.colour = s.colour j ∧ (σ.expanded = false ↔ Cont s j) := by
  unfold seenAt at h
  split at h
  · next hs =>
    injection h with h
    subst h
    refine ⟨hs.choose, hs.choose_spec.1, by rw [← hH]; exact hs.choose_spec.2, rfl, ?_⟩
    simp [exp_iff, Cont]
  · cases h

theorem seenAt_ex (hw : CAdmits w) (hH : Heads w s) {j : Fin w.n} (hj : j ≠ i) :
    ∃ σ, seenAt s i o (hd w j) = some σ ∧ σ.colour = s.colour j ∧
      (σ.expanded = false ↔ Cont s j) := by
  have hs : ∃ k, k ≠ i ∧ (s.shape k).head = hd w j := ⟨j, hj, hH j⟩
  obtain ⟨σ, hσ⟩ : ∃ σ, seenAt s i o (hd w j) = some σ := by
    unfold seenAt
    rw [dite_eq_left hs]
    exact ⟨_, rfl⟩
  obtain ⟨k, -, h2, h3, h4⟩ := seenAt_spec hH hσ
  have := hd_inj hw h2
  subst this
  exact ⟨σ, hσ, h3, h4⟩

theorem near_eq (hH : Heads w s) (d : ZMod 6) :
    (cview false s i o).near d = seenAt s i o (hd w i + dirVec (o.toGlobal d)) := by
  simp only [cview, Amp.neighbour, hH i]

theorem far_eq (hH : Heads w s) (d e : ZMod 6) :
    (cview false s i o).far d e =
      seenAt s i o (hd w i + dirVec (o.toGlobal d) + dirVec (o.toGlobal e)) := by
  simp only [cview, Amp.neighbour, hH i]

theorem near_spec (hH : Heads w s) {d : ZMod 6} {σ : Seen 4}
    (h : (cview false s i o).near d = some σ) :
    ∃ j, Nb w i j ∧ hd w j = hd w i + dirVec (o.toGlobal d) ∧ σ.colour = s.colour j ∧
      (σ.expanded = false ↔ Cont s j) := by
  rw [near_eq hH] at h
  obtain ⟨j, -, h2, h3⟩ := seenAt_spec hH h
  exact ⟨j, ⟨_, h2⟩, h2, h3⟩

theorem near_ex (hw : CAdmits w) (hH : Heads w s) (o : LocalOrientation) {j : Fin w.n}
    (h : Nb w i j) : ∃ d σ, (cview false s i o).near d = some σ ∧ σ.colour = s.colour j ∧
      (σ.expanded = false ↔ Cont s j) := by
  obtain ⟨e, he⟩ := id h
  obtain ⟨d, rfl⟩ := vb_toGlobal_surj o e
  obtain ⟨σ, h1, h2⟩ := seenAt_ex (o := o) hw hH h.vis.1
  exact ⟨d, σ, by rw [near_eq hH, ← he]; exact h1, h2⟩

theorem sees_spec (hH : Heads w s) {σ : Seen 4} (h : Sees (cview false s i o) σ) :
    ∃ j, Vis w i j ∧ σ.colour = s.colour j ∧ (σ.expanded = false ↔ Cont s j) := by
  rcases h with ⟨d, h⟩ | ⟨d, e, h⟩
  · obtain ⟨j, h1, -, h3⟩ := near_spec hH h
    exact ⟨j, h1.vis, h3⟩
  · rw [far_eq hH] at h
    obtain ⟨j, h1, h2, h3⟩ := seenAt_spec hH h
    exact ⟨j, ⟨h1, Or.inr (Or.inr ⟨_, ⟨_, rfl⟩, ⟨_, h2⟩⟩)⟩, h3⟩

theorem sees_ex (hw : CAdmits w) (hH : Heads w s) (o : LocalOrientation) {j : Fin w.n}
    (h : Vis w i j) : ∃ σ, Sees (cview false s i o) σ ∧ σ.colour = s.colour j ∧
      (σ.expanded = false ↔ Cont s j) := by
  rcases h.2 with e | e | ⟨y, ⟨e1, rfl⟩, ⟨e2, he⟩⟩
  · exact absurd (hd_inj hw e) h.1
  · obtain ⟨d, σ, h1, h2⟩ := near_ex hw hH o e
    exact ⟨σ, Or.inl ⟨d, h1⟩, h2⟩
  · obtain ⟨d1, rfl⟩ := vb_toGlobal_surj o e1
    obtain ⟨d2, rfl⟩ := vb_toGlobal_surj o e2
    obtain ⟨σ, h1, h2⟩ := seenAt_ex (o := o) hw hH h.1
    exact ⟨σ, Or.inr ⟨d1, d2, by rw [far_eq hH, ← he]; exact h1⟩, h2⟩

theorem opp_zero : ∀ (r : ZMod 6) (f : Bool) (d : ZMod 6),
    dirVec (LocalOrientation.toGlobal ⟨r, f⟩ d) +
      dirVec (LocalOrientation.toGlobal ⟨r, f⟩ (d + 3)) = 0 := by decide

theorem opp_only : ∀ (r : ZMod 6) (f : Bool) (d e : ZMod 6),
    dirVec (LocalOrientation.toGlobal ⟨r, f⟩ d) +
      dirVec (LocalOrientation.toGlobal ⟨r, f⟩ e) = 0 → e = d + 3 := by decide

theorem opp_local : ∀ (d : ZMod 6), dirVec d + dirVec (d + 3) = 0 := by decide

theorem cellOf_contracted {q : ℕ} (c : Option (Seen q)) :
    cellOf c = .contracted ↔ ∃ σ, c = some σ ∧ σ.expanded = false := by
  cases c with
  | none => simp [cellOf]
  | some σ => cases h : σ.expanded <;> simp [cellOf, h]

theorem cell_seenAt (hw : CAdmits w) (hH : Heads w s) {x : Node} (hx : x ≠ hd w i) :
    cellOf (seenAt s i o x) = .contracted ↔ x ∈ contractedSet s.shape := by
  rw [cellOf_contracted]
  constructor
  · rintro ⟨σ, h1, h2⟩
    obtain ⟨j, -, h3, -, h4⟩ := seenAt_spec hH h1
    exact ⟨j, (hH j).trans h3, h4.1 h2⟩
  · rintro ⟨j, h1, h2⟩
    have hj : hd w j = x := (hH j).symm.trans h1
    subst hj
    obtain ⟨σ, h3, -, h4⟩ := seenAt_ex (o := o) hw hH (i := i) (j := j) (fun e => hx (by rw [e]))
    exact ⟨σ, h3, h4.2 h2⟩

theorem view_expanded : (cview false s i o).expanded = false ↔ Cont s i := by
  simp [cview, exp_iff, Cont]

theorem adj_ne (p : Node) (d : ZMod 6) : p + dirVec d ≠ p :=
  (show lattice.Adj p (p + dirVec d) from ⟨d, rfl⟩).ne.symm

theorem le_near (hw : CAdmits w) (hH : Heads w s) (d : ZMod 6) :
    (leView (cview false s i o)).near d = .contracted ↔
      (Silbot.look Silbot.leaderReading.sensing s.shape i o).near d = .contracted := by
  rw [vb_near, hH i]
  change cellOf ((cview false s i o).near d) = .contracted ↔ _
  rw [near_eq hH, cell_seenAt hw hH (adj_ne _ _)]

theorem le_far (hw : CAdmits w) (hH : Heads w s) (hi : Cont s i) (d e : ZMod 6) :
    (leView (cview false s i o)).far d e = .contracted ↔
      (Silbot.look Silbot.leaderReading.sensing s.shape i o).far d e = .contracted := by
  rw [vb_far, hH i]
  simp only [leView]
  by_cases he : e = d + 3
  · subst he
    have h0 := opp_zero o.rot o.flip d
    rw [ite_eq_left rfl, view_expanded.2 hi, add_assoc, h0, add_zero]
    simp only [Bool.false_eq_true, ite_false, true_iff]
    exact ⟨i, hH i, hi⟩
  · rw [ite_eq_right he, far_eq hH, cell_seenAt hw hH]
    intro h
    rw [add_assoc] at h
    exact he (opp_only o.rot o.flip d e (add_eq_left.1 h))

theorem le_locFinal (hw : CAdmits w) (hH : Heads w s) (hi : Cont s i) :
    locFinal (leView (cview false s i o)) ↔ LocFinal (contractedSet s.shape) (hd w i) := by
  have h := vb_locFinal_iff s.shape i o hi
  rw [hH i] at h
  rw [← h]
  have : localContracted (leView (cview false s i o)) =
      localContracted (Silbot.look Silbot.leaderReading.sensing s.shape i o) := by
    ext x
    simp only [vb_mem_localContracted, le_near hw hH, le_far hw hH hi]
  unfold locFinal
  rw [this]

/-- The rule of the leader election on the coloured view is the global rule `targets`. -/
theorem le_decision (hw : CAdmits w) (hH : Heads w s) (hi : Cont s i) :
    (lesc (leView (cview false s i o)) = .stay ↔
        targets (contractedSet s.shape) (hd w i) = ∅) ∧
      ∀ d, lesc (leView (cview false s i o)) = .expand d →
        hd w i + dirVec (o.toGlobal d) ∈ targets (contractedSet s.shape) (hd w i) := by
  refine vb_decision_core _ _ _ o ⟨i, hH i, hi⟩ (le_locFinal hw hH hi) ?_ ?_
  · have h := vb_T_eq s.shape i o
    rw [hH i] at h
    rw [h]
    congr 1
    ext d
    simp only [n1, Finset.mem_filter, Finset.mem_univ, true_and, le_near hw hH]
  · intro d
    have h := vb_degAt_eq s.shape i o d
    rw [hH i] at h
    rw [← h]
    unfold degAt
    congr 1
    ext e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, le_far hw hH hi]

theorem init_cont (hw : CAdmits w) (j : Fin w.n) : (w.init j).contracted := hw.2.2.1 j

theorem small_iff (hw : CAdmits w) (hH : Heads w s) :
    seesSmall (cview false s i o) ↔ Small w i := by
  unfold Small
  rw [← vb_locFinal_iff w.init i o (init_cont hw i)]
  have hsome : ∀ x, x ≠ hd w i → (seenAt s i o x ≠ none ↔ x ∈ contractedSet w.init) := by
    intro x hx
    rw [Option.ne_none_iff_exists']
    constructor
    · rintro ⟨σ, h⟩
      obtain ⟨j, -, h2, -⟩ := seenAt_spec hH h
      exact ⟨j, h2, init_cont hw j⟩
    · rintro ⟨j, rfl, -⟩
      obtain ⟨σ, h, -⟩ := seenAt_ex (o := o) hw hH (i := i) (j := j) (fun e => hx (by rw [e]))
      exact ⟨σ, h⟩
  have hset : ∀ x, x ∈ localOccupied (cview false s i o) ↔
      x ∈ localContracted (Silbot.look Silbot.leaderReading.sensing w.init i o) := by
    intro x
    rw [vb_mem_localContracted]
    simp only [vb_near, vb_far]
    change (x = 0 ∨ (∃ d, _ ∧ _) ∨ ∃ d e, _ ∧ _) ↔ _
    constructor
    · rintro (h | ⟨d, h1, h2⟩ | ⟨d, e, h1, h2⟩)
      · exact Or.inl h
      · rw [near_eq hH, hsome _ (adj_ne _ _)] at h1
        exact Or.inr (Or.inl ⟨d, h1, h2.symm⟩)
      · by_cases he : hd w i + dirVec (o.toGlobal d) + dirVec (o.toGlobal e) = hd w i
        · rw [add_assoc] at he
          have := opp_only o.rot o.flip d e (add_eq_left.1 he)
          subst this
          exact Or.inl (h2.trans (opp_local d))
        · rw [far_eq hH, hsome _ he] at h1
          exact Or.inr (Or.inr ⟨d, e, h1, h2.symm⟩)
    · rintro (h | ⟨d, h1, h2⟩ | ⟨d, e, h1, h2⟩)
      · exact Or.inl h
      · exact Or.inr (Or.inl ⟨d, by rw [near_eq hH, hsome _ (adj_ne _ _)]; exact h1, h2.symm⟩)
      · by_cases he : hd w i + dirVec (o.toGlobal d) + dirVec (o.toGlobal e) = hd w i
        · rw [add_assoc] at he
          have := opp_only o.rot o.flip d e (add_eq_left.1 he)
          subst this
          exact Or.inl (h2.symm.trans (opp_local d))
        · exact Or.inr (Or.inr ⟨d, e, by rw [far_eq hH, hsome _ he]; exact h1, h2.symm⟩)
  unfold seesSmall locFinal
  simp only [hset]

theorem done_iff (hw : CAdmits w) (hH : Heads w s) (c : Fin 4) :
    nbrsDone (cview false s i o) c ↔ ∀ j, Nb w i j → s.colour j = c ∧ Cont s j := by
  constructor
  · intro h j hj
    obtain ⟨d, σ, h1, h2, h3⟩ := near_ex hw hH o hj
    obtain ⟨h4, h5⟩ := h d σ h1
    exact ⟨h2.symm.trans h4, h3.1 h5⟩
  · intro h d σ h1
    obtain ⟨j, h2, -, h3, h4⟩ := near_spec hH h1
    exact ⟨h3.trans (h j h2).1, h4.2 (h j h2).2⟩

theorem take_takes (hw : CAdmits w) (hH : Heads w s) (c : Fin 4) :
    Takes w s i c ⟨(take (cview false s i o) c).recolour,
      resolveMv (s.shape i) o (take (cview false s i o) c).mv,
      (take (cview false s i o) c).halt⟩ := by
  refine ⟨rfl, ?_, ?_, ?_⟩
  · simp only [take]
    split
    · exact Or.inr rfl
    · exact Or.inl rfl
  · intro h
    have : (cview false s i o).expanded = true := by
      rw [← Bool.not_eq_false, view_expanded]
      exact h
    simp only [take, this, ite_true, resolveMv]
  · simp only [take, decide_eq_true_eq]
    exact done_iff hw hH c

/-- **The rule in global terms.** -/
theorem chosen_dec (hw : CAdmits w) (hH : Heads w s) (O : Fin w.n → LocalOrientation) :
    Dec w s i (chosen qtbc false O s i) := by
  have hA : (∃ σ, Sees (cview false s i (O i)) σ ∧ (σ.colour = 1 ∨ σ.colour = 3)) ↔
      Sees13 w s i := by
    constructor
    · rintro ⟨σ, h1, h2⟩
      obtain ⟨j, h3, h4, -⟩ := sees_spec hH h1
      exact ⟨j, h3, by rw [← h4]; exact h2⟩
    · rintro ⟨j, h1, h2⟩
      obtain ⟨σ, h3, h4, -⟩ := sees_ex hw hH (O i) h1
      exact ⟨σ, h3, by rw [h4]; exact h2⟩
  have hL : isLeader (cview false s i (O i)) ↔
      Cont s i ∧ LocFinal (contractedSet s.shape) (hd w i) := by
    unfold isLeader
    rw [view_expanded]
    exact and_congr_right fun h => le_locFinal hw hH h
  have hE : (∃ d σ, (cview false s i (O i)).near d = some σ ∧ σ.expanded = true) ↔
      ∃ j, Nb w i j ∧ ¬ Cont s j := by
    constructor
    · rintro ⟨d, σ, h1, h2⟩
      obtain ⟨j, h3, -, -, h4⟩ := near_spec hH h1
      exact ⟨j, h3, fun h => by rw [h4.2 h] at h2; cases h2⟩
    · rintro ⟨j, h1, h2⟩
      obtain ⟨d, σ, h3, -, h4⟩ := near_ex hw hH (O i) h1
      exact ⟨d, σ, h3, by rw [← Bool.not_eq_false]; exact fun h => h2 (h4.1 h)⟩
  have h2 : (∃ d σ, (cview false s i (O i)).near d = some σ ∧ σ.colour = 2) ↔
      ∃ j, Nb w i j ∧ s.colour j = 2 := by
    constructor
    · rintro ⟨d, σ, h1, h2⟩
      obtain ⟨j, h3, -, h4, -⟩ := near_spec hH h1
      exact ⟨j, h3, h4.symm.trans h2⟩
    · rintro ⟨j, h1, h2⟩
      obtain ⟨d, σ, h3, h4, -⟩ := near_ex hw hH (O i) h1
      exact ⟨d, σ, h3, h4.trans h2⟩
  have hB : (((isLeader (cview false s i (O i)) ∨ seesSmall (cview false s i (O i))) ∧
      ∃ d σ, (cview false s i (O i)).near d = some σ ∧ σ.expanded = true) ∨
      ∃ d σ, (cview false s i (O i)).near d = some σ ∧ σ.colour = 2) ↔ Sees2 w s i := by
    rw [hL, small_iff hw hH, hE, h2]; rfl
  have hC : ((cview false s i (O i)).expanded = false ∧ seesSmall (cview false s i (O i)) ∧
      (∀ σ, Sees (cview false s i (O i)) σ → σ.expanded = false) ∧
      ∃ d, (cview false s i (O i)).near d ≠ none) ↔ Fresh w s i := by
    rw [view_expanded, small_iff hw hH]
    refine and_congr_right fun _ => and_congr_right fun _ => and_congr ?_ ?_
    · constructor
      · intro h j hj
        obtain ⟨σ, h1, -, h3⟩ := sees_ex hw hH (O i) hj
        exact h3.1 (h σ h1)
      · intro h σ h1
        obtain ⟨j, h3, -, h4⟩ := sees_spec hH h1
        exact h4.2 (h j h3)
    · constructor
      · rintro ⟨d, h⟩
        obtain ⟨σ, h⟩ := Option.ne_none_iff_exists'.1 h
        obtain ⟨j, h3, -⟩ := near_spec hH h
        exact ⟨j, h3⟩
      · rintro ⟨j, h⟩
        obtain ⟨d, σ, h1, -⟩ := near_ex hw hH (O i) h
        exact ⟨d, by rw [h1]; simp⟩
  change Dec w s i ⟨(qtbcRule (cview false s i (O i))).recolour,
    resolveMv (s.shape i) (O i) (qtbcRule (cview false s i (O i))).mv,
    (qtbcRule (cview false s i (O i))).halt⟩
  unfold qtbcRule
  by_cases cA : Sees13 w s i
  · rw [ite_eq_left (hA.2 cA)]
    exact .three cA (take_takes hw hH 3)
  rw [ite_eq_right (fun h => cA (hA.1 h))]
  by_cases cB : Sees2 w s i
  · rw [ite_eq_left (hB.2 cB)]
    exact .two cA cB (take_takes hw hH 2)
  rw [ite_eq_right (fun h => cB (hB.1 h))]
  by_cases cC : Fresh w s i
  · have hC' := hC.2 cC
    rw [dite_eq_left hC']
    obtain ⟨σ, h⟩ := Option.ne_none_iff_exists'.1 hC'.2.2.2.choose_spec
    obtain ⟨j, h3, h4, -⟩ := near_spec hH h
    have e : resolveMv (s.shape i) (O i) (.expand hC'.2.2.2.choose) = .expand (hd w j) := by
      simp only [resolveMv, Amp.neighbour, hH i, h4]
    dsimp only
    rw [e]
    exact .fresh j cA cB cC h3
  rw [dite_eq_right (fun h => cC (hC.1 h))]
  by_cases cD : Cont s i
  · rw [view_expanded.2 cD]
    simp only [Bool.false_eq_true, ite_false]
    obtain ⟨k1, k2⟩ := le_decision (o := O i) hw hH cD
    cases hl : lesc (leView (cview false s i (O i))) with
    | stay => exact .rest cA cB cC cD (k1.1 hl)
    | expand d =>
      have := k2 d hl
      simp only [resolveMv, Amp.neighbour, hH i]
      exact .elect _ cA cB cC cD this
  · have : (cview false s i (O i)).expanded = true := by
      rw [← Bool.not_eq_false, view_expanded]
      exact cD
    simp only [this, ite_true]
    exact .wait cA cB cC cD

end Bridge

/-! ## One event, seen by one particle -/

/-- The configurations of a run of QTBC. -/
abbrev St (w : MatterInstance) (r : Silbot.Run (Fin w.n)) (t : ℕ) : CState (Fin w.n) 4 :=
  crun qtbc false w r t

/-- The action that `i` would decide at time `t`. -/
abbrev ch (w : MatterInstance) (r : Silbot.Run (Fin w.n)) (t : ℕ) (i : Fin w.n) : Act 4 Node :=
  chosen qtbc false r.orient (St w r t) i

variable {r : Silbot.Run (Fin w.n)}

/-- Shape, colour and declaration of `i` do not change in the step from `t`. -/
def Kept (w : MatterInstance) (r : Silbot.Run (Fin w.n)) (t : ℕ) (i : Fin w.n) : Prop :=
  (St w r (t + 1)).shape i = (St w r t).shape i ∧
    (St w r (t + 1)).colour i = (St w r t).colour i ∧ (St w r (t + 1)).done i = (St w r t).done i

theorem step_cases (hr : Adm binaryKind qtbc w r) (t : ℕ) (i : Fin w.n) :
    (r.ev t ≠ .look i ∧ r.ev t ≠ .move i ∧ Kept w r t i ∧
      (St w r (t + 1)).pending i = (St w r t).pending i) ∨
    (r.ev t = .look i ∧ (St w r t).pending i = none ∧ Kept w r t i ∧
      (St w r (t + 1)).pending i = some (ch w r t i)) ∨
    (r.ev t = .move i ∧ ∃ p, (St w r t).pending i = some p ∧
      (St w r (t + 1)).pending i = none ∧
      ((nextShape (St w r t).shape i p.mv = none ∧ Kept w r t i) ∨
        ∃ x, nextShape (St w r t).shape i p.mv = some x ∧ (St w r (t + 1)).shape i = x ∧
          (St w r (t + 1)).colour i = p.recolour.getD ((St w r t).colour i) ∧
          (St w r (t + 1)).done i = ((St w r t).done i || p.halt))) := by
  have hs : St w r (t + 1) = (St w r t).step qtbc false r.orient (r.ev t) := rfl
  have hph := hr.2.2 t
  unfold Kept
  rw [hs]
  cases hev : r.ev t with
  | idle => exact Or.inl ⟨by simp, by simp, ⟨rfl, rfl, rfl⟩, rfl⟩
  | look k =>
    have hp : (St w r t).pending k = none := (hph k).1 hev
    have e : CState.step qtbc false r.orient (St w r t) (.look k) =
        ⟨(St w r t).shape, (St w r t).colour, Function.update (St w r t).pending k
          (some (chosen qtbc false r.orient (St w r t) k)), (St w r t).done⟩ := by
      simp only [CState.step]
      split
      · rfl
      · next h => exact absurd hp h
    rw [e]
    by_cases hk : i = k
    · subst hk
      exact Or.inr (Or.inl ⟨rfl, hp, ⟨rfl, rfl, rfl⟩, Function.update_self ..⟩)
    · exact Or.inl ⟨fun h => hk (by injection h with h; exact h.symm), by simp, ⟨rfl, rfl, rfl⟩,
        Function.update_of_ne hk ..⟩
  | move k =>
    have hp : (St w r t).pending k ≠ none := (hph k).2 hev
    obtain ⟨p, hp⟩ := Option.ne_none_iff_exists'.1 hp
    simp only [CState.step, hp]
    by_cases hk : i = k
    · subst hk
      refine Or.inr (Or.inr ⟨rfl, p, hp, ?_⟩)
      cases hn : nextShape (St w r t).shape i p.mv with
      | none => exact ⟨Function.update_self .., Or.inl ⟨rfl, rfl, rfl, rfl⟩⟩
      | some x =>
        exact ⟨Function.update_self .., Or.inr ⟨x, rfl, Function.update_self ..,
          Function.update_self .., Function.update_self ..⟩⟩
    · refine Or.inl ⟨by simp, fun h => hk (by injection h with h; exact h.symm), ?_⟩
      cases hn : nextShape (St w r t).shape k p.mv with
      | none => exact ⟨⟨rfl, rfl, rfl⟩, Function.update_of_ne hk ..⟩
      | some x => exact ⟨⟨Function.update_of_ne hk .., Function.update_of_ne hk ..,
          Function.update_of_ne hk ..⟩, Function.update_of_ne hk ..⟩

/-- Every expansion, done or decided, goes to the node of a neighbour. -/
def Base (w : MatterInstance) (s : CState (Fin w.n) 4) : Prop :=
  Heads w s ∧ (∀ i y, (s.shape i).tail = some y → ∃ j, hd w j = y ∧ Nb w i j) ∧
    ∀ i p y, s.pending i = some p → p.mv = .expand y → ∃ j, hd w j = y ∧ Nb w i j

theorem nextShape_some {s : CState (Fin w.n) 4} (hb : Base w s) {i : Fin w.n} {m : Mv Node}
    {x : Amp} (h : nextShape s.shape i m = some x) :
    (Cont s i ∧ (∃ y, m = .expand y ∧ x = ⟨hd w i, some y⟩ ∧
        ¬ edgeOccupied s.shape (hd w i) y)) ∨
      (Cont s i ∧ (m = .stay ∨ m = .back) ∧ x = s.shape i) ∨
      (¬ Cont s i ∧ m = .back ∧ x = ⟨hd w i, none⟩) ∨
      (¬ Cont s i ∧ m ≠ .back ∧ x = s.shape i) := by
  unfold nextShape at h
  unfold Cont
  cases ht : (s.shape i).tail with
  | none =>
    rw [ht] at h
    cases m with
    | stay => exact Or.inr (Or.inl ⟨rfl, Or.inl rfl, by simpa using h.symm⟩)
    | back => exact Or.inr (Or.inl ⟨rfl, Or.inr rfl, by simpa using h.symm⟩)
    | expand y =>
      simp only at h
      split at h
      · next hc =>
        rw [hb.1 i] at h hc
        exact Or.inl ⟨rfl, y, rfl, by simpa using h.symm, hc.2⟩
      · cases h
  | some y =>
    rw [ht] at h
    obtain ⟨j, hj, -⟩ := hb.2.1 i y ht
    have ho : occupiedAt s.shape y := ⟨j, (hb.1 j).trans hj⟩
    cases m with
    | back =>
      simp only [Option.some.injEq] at h
      exact Or.inr (Or.inr (Or.inl ⟨by simp, rfl, by rw [← h, hb.1 i]⟩))
    | stay =>
      simp only [ho, ite_true, Option.some.injEq] at h
      exact Or.inr (Or.inr (Or.inr ⟨by simp, by simp, h.symm⟩))
    | expand z =>
      simp only [ho, ite_true, Option.some.injEq] at h
      exact Or.inr (Or.inr (Or.inr ⟨by simp, by simp, h.symm⟩))

theorem nextShape_none {s : CState (Fin w.n) 4} (hb : Base w s) {i : Fin w.n} {m : Mv Node}
    (h : nextShape s.shape i m = none) :
    Cont s i ∧ ∃ y, m = .expand y ∧ (lattice.Adj (hd w i) y → edgeOccupied s.shape (hd w i) y) := by
  unfold nextShape at h
  unfold Cont
  cases ht : (s.shape i).tail with
  | none =>
    rw [ht] at h
    cases m with
    | stay => cases h
    | back => cases h
    | expand y =>
      simp only at h
      split at h
      · cases h
      · next hc =>
        rw [hb.1 i] at hc
        exact ⟨rfl, y, rfl, fun ha => by_contra fun hn => hc ⟨ha, hn⟩⟩
  | some y =>
    rw [ht] at h
    cases m <;> cases h

theorem Dec.expand_nbr {s : CState (Fin w.n) 4} (hH : Heads w s) {i : Fin w.n} {p : Act 4 Node}
    {y : Node} (h : Dec w s i p) (hy : p.mv = .expand y) : ∃ j, hd w j = y ∧ Nb w i j := by
  cases h with
  | three _ h => rcases h.2.1 with e | e <;> rw [e] at hy <;> cases hy
  | two _ _ h => rcases h.2.1 with e | e <;> rw [e] at hy <;> cases hy
  | fresh j _ _ _ hj => cases hy; exact ⟨j, rfl, hj⟩
  | wait => cases hy
  | rest => cases hy
  | elect q _ _ _ _ hq =>
    cases hy
    obtain ⟨⟨j, h1, -⟩, h2⟩ := sf_target_mem hq
    rw [hH j] at h1
    exact ⟨j, h1, by unfold Nb; rw [h1]; exact h2⟩

theorem base (hw : CAdmits w) (hr : Adm binaryKind qtbc w r) (t : ℕ) : Base w (St w r t) := by
  induction t with
  | zero =>
    refine ⟨fun i => rfl, fun i y h => ?_, fun i p y h => by cases h⟩
    have : (w.init i).tail = none := init_cont hw i
    change (w.init i).tail = some y at h
    rw [this] at h; cases h
  | succ t ih =>
    refine ⟨fun i => ?_, fun i y h => ?_, fun i p y h hy => ?_⟩
    · rcases step_cases hr t i with ⟨-, -, h, -⟩ | ⟨-, -, h, -⟩ | ⟨-, p, -, -, ⟨-, h⟩ | ⟨x, h1, h2, -⟩⟩
      · rw [h.1]; exact ih.1 i
      · rw [h.1]; exact ih.1 i
      · rw [h.1]; exact ih.1 i
      · rw [h2]
        rcases nextShape_some ih h1 with ⟨-, y, -, rfl, -⟩ | ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩
        · rfl
        · exact ih.1 i
        · rfl
        · exact ih.1 i
    · rcases step_cases hr t i with ⟨-, -, h', -⟩ | ⟨-, -, h', -⟩ |
        ⟨-, p, hp, -, ⟨-, h'⟩ | ⟨x, h1, h2, -⟩⟩
      · rw [h'.1] at h; exact ih.2.1 i y h
      · rw [h'.1] at h; exact ih.2.1 i y h
      · rw [h'.1] at h; exact ih.2.1 i y h
      · rw [h2] at h
        rcases nextShape_some ih h1 with ⟨-, z, hz, rfl, -⟩ | ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩
        · cases h
          exact ih.2.2 i p _ hp hz
        · exact ih.2.1 i y h
        · cases h
        · exact ih.2.1 i y h
    · rcases step_cases hr t i with ⟨-, -, -, h'⟩ | ⟨-, -, -, h'⟩ | ⟨-, _, -, h', -⟩
      · rw [h'] at h; exact ih.2.2 i p y h hy
      · rw [h'] at h
        cases h
        exact (chosen_dec hw ih.1 r.orient).expand_nbr ih.1 hy
      · rw [h'] at h; cases h

theorem ch_dec (hw : CAdmits w) (hr : Adm binaryKind qtbc w r) (t : ℕ) (i : Fin w.n) :
    Dec w (St w r t) i (ch w r t i) := chosen_dec hw (base hw hr t).1 r.orient

/-- A pending action was decided at an earlier Look; the particle itself has not changed since. -/
theorem pend_look (hr : Adm binaryKind qtbc w r) {t : ℕ} {i : Fin w.n} {p : Act 4 Node}
    (h : (St w r t).pending i = some p) :
    ∃ l < t, r.ev l = .look i ∧ p = ch w r l i ∧
      (St w r t).shape i = (St w r l).shape i ∧ (St w r t).colour i = (St w r l).colour i := by
  induction t with
  | zero => cases h
  | succ t ih =>
    rcases step_cases hr t i with ⟨-, -, hk, h'⟩ | ⟨hl, -, hk, h'⟩ | ⟨-, _, -, h', -⟩
    · rw [h'] at h
      obtain ⟨l, h1, h2, h3, h4, h5⟩ := ih h
      exact ⟨l, by omega, h2, h3, hk.1.trans h4, hk.2.1.trans h5⟩
    · rw [h'] at h
      cases h
      exact ⟨t, by omega, hl, rfl, hk.1, hk.2.1⟩
    · rw [h'] at h; cases h

theorem pend_dec (hw : CAdmits w) (hr : Adm binaryKind qtbc w r) {t : ℕ} {i : Fin w.n}
    {p : Act 4 Node} (h : (St w r t).pending i = some p) :
    ∃ l < t, Dec w (St w r l) i p ∧ (Cont (St w r t) i ↔ Cont (St w r l) i) ∧
      (St w r t).colour i = (St w r l).colour i := by
  obtain ⟨l, h1, -, h3, h4, h5⟩ := pend_look hr h
  refine ⟨l, h1, h3 ▸ ch_dec hw hr l i, ?_, h5⟩
  unfold Cont
  rw [h4]

/-- What one step can do to particle `i`. -/
theorem step_part (hw : CAdmits w) (hr : Adm binaryKind qtbc w r) (t : ℕ) (i : Fin w.n) :
    Kept w r t i ∨ ∃ p, r.ev t = .move i ∧ (St w r t).pending i = some p ∧
      (St w r (t + 1)).pending i = none ∧
      (St w r (t + 1)).colour i = p.recolour.getD ((St w r t).colour i) ∧
      (St w r (t + 1)).done i = ((St w r t).done i || p.halt) ∧
      ((Cont (St w r t) i ∧ ∃ y, p.mv = .expand y ∧ p.recolour = none ∧
          (St w r (t + 1)).shape i = ⟨hd w i, some y⟩ ∧
          ¬ edgeOccupied (St w r t).shape (hd w i) y) ∨
        (Cont (St w r t) i ∧ (St w r (t + 1)).shape i = (St w r t).shape i) ∨
        (¬ Cont (St w r t) i ∧ p.recolour ≠ none ∧ (St w r (t + 1)).shape i = ⟨hd w i, none⟩) ∨
        (¬ Cont (St w r t) i ∧ p.recolour = none ∧
          (St w r (t + 1)).shape i = (St w r t).shape i)) := by
  rcases step_cases hr t i with ⟨-, -, h, -⟩ | ⟨-, -, h, -⟩ | ⟨hm, p, hp, hp', ⟨-, h⟩ | ⟨x, h1, h2, h3, h4⟩⟩
  · exact Or.inl h
  · exact Or.inl h
  · exact Or.inl h
  · refine Or.inr ⟨p, hm, hp, hp', h3, h4, ?_⟩
    obtain ⟨l, -, hd', hc, -⟩ := pend_dec hw hr hp
    rcases nextShape_some (base hw hr t) h1 with
      ⟨c, y, hy, rfl, ho⟩ | ⟨c, -, rfl⟩ | ⟨c, hy, rfl⟩ | ⟨c, hy, rfl⟩
    · refine Or.inl ⟨c, y, hy, ?_, h2, ho⟩
      cases hd' with
      | three _ h => rcases h.2.1 with e | e <;> rw [e] at hy <;> cases hy
      | two _ _ h => rcases h.2.1 with e | e <;> rw [e] at hy <;> cases hy
      | fresh => rfl
      | wait => rfl
      | rest => rfl
      | elect => rfl
    · exact Or.inr (Or.inl ⟨c, h2⟩)
    · refine Or.inr (Or.inr (Or.inl ⟨c, ?_, h2⟩))
      cases hd' with
      | three _ h => rw [h.1]; simp
      | two _ _ h => rw [h.1]; simp
      | fresh => cases hy
      | wait => cases hy
      | rest => cases hy
      | elect => cases hy
    · refine Or.inr (Or.inr (Or.inr ⟨c, ?_, h2⟩))
      cases hd' with
      | three _ h => exact absurd (h.2.2.1 (fun e => c (hc.2 e))) hy
      | two _ _ h => exact absurd (h.2.2.1 (fun e => c (hc.2 e))) hy
      | fresh => rfl
      | wait => rfl
      | rest => rfl
      | elect => rfl

/-- A pending action with a new colour is carried out in full. -/
theorem move_takes (hw : CAdmits w) (hr : Adm binaryKind qtbc w r) {t : ℕ} {i : Fin w.n}
    {p : Act 4 Node} {c : Fin 4} (hm : r.ev t = .move i) (hp : (St w r t).pending i = some p)
    (hc : p.recolour = some c) :
    (St w r (t + 1)).colour i = c ∧ Cont (St w r (t + 1)) i ∧
      (St w r (t + 1)).done i = ((St w r t).done i || p.halt) := by
  have hmv : ∀ y, p.mv ≠ .expand y := by
    obtain ⟨l, -, hd', -⟩ := pend_dec hw hr hp
    intro y hy
    cases hd' with
    | three _ h => rcases h.2.1 with e | e <;> rw [e] at hy <;> cases hy
    | two _ _ h => rcases h.2.1 with e | e <;> rw [e] at hy <;> cases hy
    | fresh => cases hc
    | wait => cases hc
    | rest => cases hc
    | elect => cases hc
  rcases step_cases hr t i with ⟨-, h, -⟩ | ⟨h, -⟩ | ⟨-, q, hq, -, ⟨h1, -⟩ | ⟨x, h1, -⟩⟩
  · exact absurd hm h
  · rw [hm] at h; cases h
  · rw [hp] at hq; cases hq
    obtain ⟨-, y, hy, -⟩ := nextShape_none (base hw hr t) h1
    exact absurd hy (hmv y)
  · rcases step_part hw hr t i with hk | ⟨q', -, hq', -, h3, h4, h5⟩
    · rcases step_cases hr t i with ⟨-, h, -⟩ | ⟨h, -⟩ | ⟨-, q2, hq2, -, ⟨h1', -⟩ | ⟨x', h1', h2', h3', h4'⟩⟩
      · exact absurd hm h
      · rw [hm] at h; cases h
      · rw [hp] at hq2; cases hq2
        obtain ⟨-, y, hy, -⟩ := nextShape_none (base hw hr t) h1'
        exact absurd hy (hmv y)
      · rw [hp] at hq2; cases hq2
        refine ⟨by rw [h3', hc]; rfl, ?_, h4'⟩
        unfold Cont
        rw [h2']
        obtain ⟨l, -, hd', hcl, -⟩ := pend_dec hw hr hp
        rcases nextShape_some (base hw hr t) h1' with
          ⟨-, y, hy, -⟩ | ⟨c, -, rfl⟩ | ⟨-, -, rfl⟩ | ⟨c, hy, -⟩
        · exact absurd hy (hmv y)
        · exact c
        · rfl
        · exfalso
          cases hd' with
          | three _ h => exact hy (h.2.2.1 (fun e => c (hcl.2 e)))
          | two _ _ h => exact hy (h.2.2.1 (fun e => c (hcl.2 e)))
          | fresh => cases hc
          | wait => cases hc
          | rest => cases hc
          | elect => cases hc
    · rw [hp] at hq'; cases hq'
      refine ⟨by rw [h3, hc]; rfl, ?_, h4⟩
      rcases h5 with ⟨-, y, hy, -⟩ | ⟨c, h⟩ | ⟨-, -, h⟩ | ⟨-, h, -⟩
      · exact absurd hy (hmv y)
      · unfold Cont; rw [h]; exact c
      · unfold Cont; rw [h]
      · rw [hc] at h; cases h

/-! ## Activations inside an epoch -/

theorem pend_persist (hr : Adm binaryKind qtbc w r) {i : Fin w.n} {p : Act 4 Node} {u : ℕ}
    (h : (St w r u).pending i = some p) (n : ℕ) (hn : ∀ v, u ≤ v → v < u + n → r.ev v ≠ .move i) :
    (St w r (u + n)).pending i = some p ∧ (St w r (u + n)).shape i = (St w r u).shape i ∧
      (St w r (u + n)).colour i = (St w r u).colour i := by
  induction n with
  | zero => exact ⟨h, rfl, rfl⟩
  | succ n ih =>
    obtain ⟨h1, h2, h3⟩ := ih fun v hv hv' => hn v hv (by omega)
    rcases step_cases hr (u + n) i with ⟨-, -, hk, h'⟩ | ⟨-, h', -⟩ | ⟨h', -⟩
    · exact ⟨h'.trans h1, hk.1.trans h2, hk.2.1.trans h3⟩
    · rw [h1] at h'; cases h'
    · exact absurd h' (hn _ (by omega) (by omega))

/-- The first Move of `i` from `u` on carries out what is pending at `u`. -/
theorem first_move (hr : Adm binaryKind qtbc w r) {i : Fin w.n} {p : Act 4 Node} {u m : ℕ}
    (h : (St w r u).pending i = some p) (hum : u ≤ m) (hm : r.ev m = .move i) :
    ∃ m', u ≤ m' ∧ m' ≤ m ∧ r.ev m' = .move i ∧ (St w r m').pending i = some p ∧
      (St w r m').shape i = (St w r u).shape i ∧ (St w r m').colour i = (St w r u).colour i := by
  have hex : ∃ v, u ≤ v ∧ r.ev v = .move i := ⟨m, hum, hm⟩
  obtain ⟨h1, h2⟩ := Nat.find_spec hex
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le h1
  have := pend_persist hr h n fun v hv hv' hev => Nat.find_min hex (by omega) ⟨hv, hev⟩
  rw [← hn] at this
  exact ⟨_, h1, Nat.find_min' hex ⟨hum, hm⟩, h2, this⟩

/-- A complete activation of `i` inside an epoch. -/
theorem activation (hr : Adm binaryKind qtbc w r) {a b : ℕ} (he : Epoch r a b) (i : Fin w.n) :
    ∃ l m, a ≤ l ∧ l < m ∧ m < b ∧ r.ev m = .move i ∧
      (St w r m).pending i = some (ch w r l i) ∧
      (St w r m).shape i = (St w r l).shape i ∧ (St w r m).colour i = (St w r l).colour i := by
  obtain ⟨l, hl, m, hlm, hmb, h1, h2⟩ := he.2 i
  rcases step_cases hr l i with ⟨h, -⟩ | ⟨-, -, hk, hp⟩ | ⟨h, -⟩
  · exact absurd h1 h
  · obtain ⟨m', k1, k2, k3, k4, k5, k6⟩ := first_move hr hp hlm h2
    exact ⟨l, m', hl, k1, by omega, k3, k4, k5.trans hk.1, k6.trans hk.2.1⟩
  · rw [h1] at h; cases h

theorem exists_epoch (hf : Fair r) (a : ℕ) : ∃ b, Epoch r a b := by
  have h : ∀ i : Fin w.n, ∃ l ≥ a, ∃ m > l, r.ev l = .look i ∧ r.ev m = .move i := by
    intro i
    obtain ⟨l, hl, h1⟩ := (hf i a).1
    obtain ⟨m, hm, h2⟩ := (hf i (l + 1)).2
    exact ⟨l, hl, m, hm, h1, h2⟩
  choose l hl m hm h1 h2 using h
  refine ⟨Finset.univ.sup m + a + 1, by omega, fun i => ⟨l i, hl i, m i, hm i, ?_, h1 i, h2 i⟩⟩
  have := Finset.le_sup (f := m) (Finset.mem_univ i)
  omega

/-- The greedy epoch boundaries of a fair run. -/
theorem exists_bounds (hf : Fair r) :
    ∃ β : ℕ → ℕ, (∀ k, Epochs r k (β k)) ∧ ∀ k, Epoch r (β k) (β (k + 1)) := by
  let β : ℕ → ℕ := fun k => Nat.rec 0 (fun _ a => Nat.find (exists_epoch hf a)) k
  have hE : ∀ k, Epoch r (β k) (β (k + 1)) := fun k => Nat.find_spec (exists_epoch hf (β k))
  refine ⟨β, fun k => ?_, hE⟩
  induction k with
  | zero => exact .zero
  | succ k ih => exact .next ih (hE k) fun u hu => Nat.find_min (exists_epoch hf (β k)) hu

/-! ## The invariants up to the first decision for `c2` -/

section Dec
variable {s : CState (Fin w.n) 4} {i : Fin w.n} {p : Act 4 Node}

theorem Dec.of13 (h : Dec w s i p) (h1 : Sees13 w s i) : Takes w s i 3 p := by
  cases h with
  | three _ h => exact h
  | two h => exact absurd h1 h
  | fresh _ h => exact absurd h1 h
  | wait h => exact absurd h1 h
  | rest h => exact absurd h1 h
  | elect _ h => exact absurd h1 h

theorem Dec.of2 (h : Dec w s i p) (h1 : ¬ Sees13 w s i) (h2 : Sees2 w s i) : Takes w s i 2 p := by
  cases h with
  | three h => exact absurd h h1
  | two _ _ h => exact h
  | fresh _ _ h => exact absurd h2 h
  | wait _ h => exact absurd h2 h
  | rest _ h => exact absurd h2 h
  | elect _ _ h => exact absurd h2 h

theorem Dec.re3 (h : Dec w s i p) (hc : p.recolour = some 3) : Sees13 w s i := by
  cases h with
  | three h => exact h
  | two _ _ h => rw [h.1] at hc; exact absurd hc (by decide)
  | fresh => cases hc
  | wait => cases hc
  | rest => cases hc
  | elect => cases hc

theorem Dec.re2 (h : Dec w s i p) (hc : p.recolour = some 2) : ¬ Sees13 w s i ∧ Sees2 w s i := by
  cases h with
  | three _ h => rw [h.1] at hc; exact absurd hc (by decide)
  | two h1 h2 _ => exact ⟨h1, h2⟩
  | fresh => cases hc
  | wait => cases hc
  | rest => cases hc
  | elect => cases hc

theorem Dec.re (h : Dec w s i p) :
    p.recolour = none ∧ p.halt = false ∨ p.recolour = some 2 ∨ p.recolour = some 3 := by
  cases h with
  | three _ h => exact Or.inr (Or.inr h.1)
  | two _ _ h => exact Or.inr (Or.inl h.1)
  | fresh => exact Or.inl ⟨rfl, rfl⟩
  | wait => exact Or.inl ⟨rfl, rfl⟩
  | rest => exact Or.inl ⟨rfl, rfl⟩
  | elect => exact Or.inl ⟨rfl, rfl⟩

theorem Dec.exp (h : Dec w s i p) {y : Node} (hy : p.mv = .expand y) :
    ¬ Sees13 w s i ∧ (Small w i ∨ y ∈ targets (contractedSet s.shape) (hd w i)) := by
  cases h with
  | three _ h => rcases h.2.1 with e | e <;> rw [e] at hy <;> cases hy
  | two _ _ h => rcases h.2.1 with e | e <;> rw [e] at hy <;> cases hy
  | fresh j h _ h' => exact ⟨h, Or.inl h'.2.1⟩
  | wait => cases hy
  | rest => cases hy
  | elect q h _ _ _ hq => cases hy; exact ⟨h, Or.inr hq⟩

end Dec

theorem pend_step (hr : Adm binaryKind qtbc w r) {t : ℕ} {i : Fin w.n} {p : Act 4 Node}
    (h : (St w r (t + 1)).pending i = some p) :
    Kept w r t i ∧ ((St w r t).pending i = some p ∨ (r.ev t = .look i ∧ p = ch w r t i)) := by
  rcases step_cases hr t i with ⟨-, -, hk, h'⟩ | ⟨hl, -, hk, h'⟩ | ⟨-, _, -, h', -⟩
  · exact ⟨hk, Or.inl (h'.symm.trans h)⟩
  · rw [h'] at h
    cases h
    exact ⟨hk, Or.inr ⟨hl, rfl⟩⟩
  · rw [h'] at h; cases h

theorem pend_re (hw : CAdmits w) (hr : Adm binaryKind qtbc w r) {t : ℕ} {i : Fin w.n}
    {p : Act 4 Node} (h : (St w r t).pending i = some p) :
    p.recolour = none ∧ p.halt = false ∨ p.recolour = some 2 ∨ p.recolour = some 3 := by
  obtain ⟨l, -, h, -⟩ := pend_dec hw hr h
  exact h.re

/-- Up to time `t` nobody has colour `c2` and nobody has decided to take it. -/
def No2 (w : MatterInstance) (r : Silbot.Run (Fin w.n)) (t : ℕ) : Prop :=
  ∀ u ≤ t, ∀ j, (St w r u).colour j ≠ 2 ∧
    ∀ p, (St w r u).pending j = some p → p.recolour ≠ some 2

theorem No2.mono {t u : ℕ} (h : No2 w r t) (hu : u ≤ t) : No2 w r u :=
  fun v hv => h v (hv.trans hu)

theorem hue_step (hw : CAdmits w) (hr : Adm binaryKind qtbc w r) {t u : ℕ} (hN : No2 w r t)
    (hu : u < t) {k : Fin w.n} (h : (St w r u).colour k = 1 ∨ (St w r u).colour k = 3) :
    (St w r (u + 1)).colour k = 1 ∨ (St w r (u + 1)).colour k = 3 := by
  rcases step_part hw hr u k with hk | ⟨p, -, hp, -, hc, -⟩
  · rw [hk.2.1]; exact h
  · rw [hc]
    rcases pend_re hw hr hp with ⟨e, -⟩ | e | e
    · rw [e]; exact h
    · exact absurd e ((hN u hu.le k).2 p hp)
    · rw [e]; exact Or.inr rfl

theorem sees13_step (hw : CAdmits w) (hr : Adm binaryKind qtbc w r) {t u : ℕ} (hN : No2 w r t)
    (hu : u < t) {i : Fin w.n} (h : Sees13 w (St w r u) i) : Sees13 w (St w r (u + 1)) i := by
  obtain ⟨j, h1, h2⟩ := h
  exact ⟨j, h1, hue_step hw hr hN hu h2⟩

/-- A particle of colour `c3` keeps seeing `c1` or `c3`, is contracted, and only takes `c3` again. -/
theorem three_inv (hw : CAdmits w) (hr : Adm binaryKind qtbc w r) {t : ℕ} (hN : No2 w r t) (u : ℕ)
    (hu : u ≤ t) (j : Fin w.n) :
    ((St w r u).colour j = 3 ∨ (∃ p, (St w r u).pending j = some p ∧ p.recolour = some 3) →
      Sees13 w (St w r u) j) ∧
    ((St w r u).colour j = 3 → Cont (St w r u) j ∧
      ∀ p, (St w r u).pending j = some p → p.recolour = some 3) := by
  induction u with
  | zero =>
    have hc : (St w r 0).colour j ≠ 3 := by
      change (if w.colour j then (1 : Fin 4) else 0) ≠ 3
      split <;> decide
    exact ⟨fun h => h.elim (fun h => absurd h hc) (fun ⟨p, h, _⟩ => by cases h), fun h => absurd h hc⟩
  | succ u ih =>
    obtain ⟨i1, i2⟩ := ih (by omega)
    have key : ((St w r (u + 1)).colour j = 3 ∨
        ∃ p, (St w r (u + 1)).pending j = some p ∧ p.recolour = some 3) → Sees13 w (St w r u) j := by
      rintro (h | ⟨p, h, h'⟩)
      · rcases step_part hw hr u j with hk | ⟨p, -, hp, -, hc, -⟩
        · exact i1 (Or.inl (hk.2.1.symm.trans h))
        · rw [hc] at h
          rcases pend_re hw hr hp with ⟨e, -⟩ | e | e
          · rw [e] at h; exact i1 (Or.inl h)
          · exact absurd e ((hN u (by omega) j).2 p hp)
          · exact i1 (Or.inr ⟨p, hp, e⟩)
      · rcases (pend_step hr h).2 with hp | ⟨-, rfl⟩
        · exact i1 (Or.inr ⟨p, hp, h'⟩)
        · exact (ch_dec hw hr u j).re3 h'
    refine ⟨fun h => sees13_step hw hr hN hu (key h), fun h => ⟨?_, fun p hp => ?_⟩⟩
    · rcases step_part hw hr u j with hk | ⟨p, hm, hp, -, hc, -⟩
      · unfold Cont
        rw [hk.1]
        exact (i2 (hk.2.1.symm.trans h)).1
      · have hp3 : p.recolour = some 3 := by
          rcases pend_re hw hr hp with ⟨e, -⟩ | e | e
          · rw [hc, e] at h
            exact (i2 h).2 p hp
          · exact absurd e ((hN u (by omega) j).2 p hp)
          · exact e
        exact (move_takes hw hr hm hp hp3).2.1
    · obtain ⟨hk, hp | ⟨-, rfl⟩⟩ := pend_step hr hp
      · exact (i2 (hk.2.1.symm.trans h)).2 p hp
      · exact ((ch_dec hw hr u j).of13 (key (Or.inl h))).1

/-- A contracted particle that has not taken `c3` has never been expanded. -/
theorem never_expanded (hw : CAdmits w) (hr : Adm binaryKind qtbc w r) {t : ℕ} (hN : No2 w r t)
    (u : ℕ) (hu : u ≤ t) (i : Fin w.n) (hc : Cont (St w r u) i) (h3 : (St w r u).colour i ≠ 3) :
    ∀ v ≤ u, Cont (St w r v) i := by
  induction u with
  | zero => intro v hv; rw [Nat.le_zero.1 hv]; exact hc
  | succ u ih =>
    have hback : Cont (St w r u) i ∧ (St w r u).colour i ≠ 3 := by
      rcases step_part hw hr u i with hk | ⟨p, hm, hp, -, hcol, -, h⟩
      · refine ⟨?_, by rw [← hk.2.1]; exact h3⟩
        unfold Cont at hc ⊢
        rw [← hk.1]; exact hc
      · have hre : p.recolour = none := by
          rcases pend_re hw hr hp with ⟨e, -⟩ | e | e
          · exact e
          · exact absurd e ((hN u (by omega) i).2 p hp)
          · rw [hcol, e] at h3; exact absurd rfl h3
        rw [hcol, hre] at h3
        refine ⟨?_, h3⟩
        rcases h with ⟨c, -⟩ | ⟨c, -⟩ | ⟨-, e, -⟩ | ⟨c, -, e⟩
        · exact c
        · exact c
        · exact absurd hre e
        · unfold Cont at hc ⊢
          rw [← e]; exact hc
    intro v hv
    rcases Nat.lt_or_ge v (u + 1) with h | h
    · exact ih (by omega) hback.1 hback.2 v (by omega)
    · rw [le_antisymm hv h]; exact hc

/-- The nodes whose particle was contracted at every time up to `t` (the set `E` of the source). -/
def Ec (w : MatterInstance) (r : Silbot.Run (Fin w.n)) (t : ℕ) : Set Node :=
  {x | ∃ i, hd w i = x ∧ ∀ u ≤ t, Cont (St w r u) i}

theorem mem_Ec (hw : CAdmits w) {t : ℕ} {i : Fin w.n} :
    hd w i ∈ Ec w r t ↔ ∀ u ≤ t, Cont (St w r u) i := by
  constructor
  · rintro ⟨j, h1, h2⟩
    rw [← hd_inj hw h1]; exact h2
  · exact fun h => ⟨i, rfl, h⟩

theorem mem_cset (hw : CAdmits w) {s : CState (Fin w.n) 4} (hH : Heads w s) {i : Fin w.n} :
    hd w i ∈ contractedSet s.shape ↔ Cont s i := by
  constructor
  · rintro ⟨j, h1, h2⟩
    rw [hH j] at h1
    rw [← hd_inj hw h1]; exact h2
  · exact fun h => ⟨i, hH i, h⟩

/-- Outside small configurations the sets `Ec` form a trace of stale leader election decisions. -/
theorem Ec_step (hw : CAdmits w) (hr : Adm binaryKind qtbc w r) (hS : ∀ i, ¬ Small w i) {t u : ℕ}
    (hN : No2 w r t) (hu : u < t) : Ec w r (u + 1) = Ec w r u ∨
      ∃ i q l, l ≤ u ∧ hd w i ∈ Ec w r u ∧ Ec w r (u + 1) = Ec w r u \ {hd w i} ∧
        q ∈ targets (Ec w r l) (hd w i) ∧ (St w r (u + 1)).shape i = ⟨hd w i, some q⟩ ∧
        ¬ edgeOccupied (St w r u).shape (hd w i) q := by
  by_cases hall : ∀ i, Cont (St w r u) i → Cont (St w r (u + 1)) i
  · left
    ext x
    constructor
    · rintro ⟨i, h1, h2⟩
      exact ⟨i, h1, fun v hv => h2 v (by omega)⟩
    · rintro ⟨i, h1, h2⟩
      refine ⟨i, h1, fun v hv => ?_⟩
      rcases Nat.lt_or_ge v (u + 1) with h | h
      · exact h2 v (by omega)
      · rw [le_antisymm hv h]; exact hall i (h2 u le_rfl)
  · right
    push Not at hall
    obtain ⟨i, hc, hc'⟩ := hall
    rcases step_part hw hr u i with hk | ⟨p, hm, hp, -, -, -, h⟩
    · exact absurd (by unfold Cont at hc ⊢; rw [hk.1]; exact hc) hc'
    rcases h with ⟨-, q, hq, hre, hsh, hfree⟩ | ⟨-, e⟩ | ⟨c, -⟩ | ⟨c, -⟩
    · have h3 : (St w r u).colour i ≠ 3 := fun h => by
        have := ((three_inv hw hr hN u hu.le i).2 h).2 p hp
        rw [hre] at this; cases this
      obtain ⟨l, hl, hd', hcl, hcol⟩ := pend_dec hw hr hp
      obtain ⟨n13, htar⟩ := hd'.exp hq
      have htar := htar.resolve_left (hS i)
      have hEC : targets (contractedSet (St w r l).shape) (hd w i) =
          targets (Ec w r l) (hd w i) := by
        apply targets_congr
        intro x hx
        constructor
        · rintro ⟨j, rfl, h2⟩
          rw [(base hw hr l).1 j] at hx ⊢
          rw [mem_Ec hw]
          refine never_expanded hw hr hN l (by omega) j h2 ?_
          by_cases hji : j = i
          · rw [hji, ← hcol]; exact h3
          · exact fun h => n13 ⟨j, ⟨hji, hx⟩, Or.inr h⟩
        · rintro ⟨j, rfl, h2⟩
          exact (mem_cset hw (base hw hr l).1).2 (h2 l le_rfl)
      refine ⟨i, q, l, hl.le, (mem_Ec hw).2 (never_expanded hw hr hN u hu.le i hc h3), ?_,
        hEC ▸ htar, hsh, hfree⟩
      ext x
      constructor
      · rintro ⟨j, rfl, h2⟩
        refine ⟨⟨j, rfl, fun v hv => h2 v (by omega)⟩, fun h => ?_⟩
        rw [hd_inj hw h] at h2
        exact hc' (h2 _ le_rfl)
      · rintro ⟨⟨j, rfl, h2⟩, h⟩
        have hji : j ≠ i := fun e => h (by rw [e]; rfl)
        refine ⟨j, rfl, fun v hv => ?_⟩
        rcases Nat.lt_or_ge v (u + 1) with h' | h'
        · exact h2 v (by omega)
        · rw [le_antisymm hv h']
          rcases step_part hw hr u j with hk | ⟨p', hm', -⟩
          · have := h2 u le_rfl
            unfold Cont at this ⊢; rw [hk.1]; exact this
          · rw [hm] at hm'; injection hm' with e; exact absurd e.symm hji
    · exact absurd (by unfold Cont at hc ⊢; rw [e]; exact hc) hc'
    · exact absurd hc c
    · exact absurd hc c

/-! ## The initial configuration -/

theorem occ_eq (hw : CAdmits w) : contractedSet w.init = w.occupied := by
  ext x
  constructor
  · rintro ⟨i, rfl, -⟩
    exact ⟨i, Amp.mem_occupied_head _⟩
  · rintro ⟨i, hi⟩
    rw [Amp.occupied_of_contracted _ (init_cont hw i), Finset.mem_singleton] at hi
    exact ⟨i, hi.symm, init_cont hw i⟩

theorem occ_conn (hw : CAdmits w) : ConnectedShape (contractedSet w.init) := by
  rw [occ_eq hw]; exact hw.2.2.2.1

theorem Ec_zero (hw : CAdmits w) : Ec w r 0 = contractedSet w.init := by
  ext x
  constructor
  · rintro ⟨i, h, -⟩
    exact ⟨i, h, init_cont hw i⟩
  · rintro ⟨i, h, -⟩
    exact ⟨i, h, fun u hu => by rw [Nat.le_zero.1 hu]; exact init_cont hw i⟩

/-- A property that holds for some particles and not for all changes along an edge. -/
theorem crossing (hw : CAdmits w) {P : Fin w.n → Prop} {i j : Fin w.n} (hi : P i) (hj : ¬ P j) :
    ∃ a b, P a ∧ ¬ P b ∧ Nb w a b := by
  by_contra hno
  push Not at hno
  have := sf_closed (occ_conn hw) (K := {x | ∃ a, hd w a = x ∧ P a}) ⟨i, rfl, init_cont hw i⟩
    ⟨i, rfl, hi⟩ (by
      rintro x y - ⟨b, rfl, -⟩ ⟨a, rfl, ha⟩ hxy
      refine ⟨b, rfl, ?_⟩
      by_contra hb
      exact hno a b ha hb hxy)
  obtain ⟨a, h1, h2⟩ := this ⟨j, rfl, init_cont hw j⟩
  rw [hd_inj hw h1] at h2
  exact hj h2

theorem other (hw : CAdmits w) (i : Fin w.n) : ∃ j, j ≠ i := by
  have : Nontrivial (Fin w.n) := Fin.nontrivial_iff_two_le.2 hw.1
  exact exists_ne i

theorem exists_nbr (hw : CAdmits w) (i : Fin w.n) : ∃ j, Nb w i j := by
  obtain ⟨j, hj⟩ := other hw i
  obtain ⟨a, b, h1, -, h3⟩ := crossing hw (P := fun k => k = i) rfl hj
  exact ⟨b, h1 ▸ h3⟩

/-- Either every particle sees a small configuration and all are neighbours, or none does. -/
theorem small_or (hw : CAdmits w) :
    ((∀ i, Small w i) ∧ ∀ i j, i ≠ j → Nb w i j) ∨
      ((∀ i, ¬ Small w i) ∧ ¬ Final (contractedSet w.init)) := by
  by_cases hF : Final (contractedSet w.init)
  · refine Or.inl ⟨fun i x hx y hy => hF.2 x hx.1 y hy.1, fun i j hij => ?_⟩
    exact hF.2 _ ⟨i, rfl, init_cont hw i⟩ _ ⟨j, rfl, init_cont hw j⟩ fun h => hij (hd_inj hw h)
  · exact Or.inr ⟨fun i => ex_not_locFinal (occ_conn hw) hF ⟨i, rfl, init_cont hw i⟩, hF⟩

/-! ## A particle starts with `c1` -/

theorem always13 (hw : CAdmits w) (hr : Adm binaryKind qtbc w r) {t : ℕ} {y : Fin w.n}
    (h : ∀ u ≤ t, Sees13 w (St w r u) y) (u : ℕ) (hu : u ≤ t) : Cont (St w r u) y ∧
      ∀ p, (St w r u).pending y = some p → p.recolour = some 3 := by
  induction u with
  | zero => exact ⟨init_cont hw y, fun p hp => by cases hp⟩
  | succ u ih =>
    obtain ⟨i1, i2⟩ := ih (by omega)
    refine ⟨?_, fun p hp => ?_⟩
    · rcases step_part hw hr u y with hk | ⟨p, hm, hp, -⟩
      · unfold Cont at i1 ⊢; rw [hk.1]; exact i1
      · exact (move_takes hw hr hm hp (i2 p hp)).2.1
    · obtain ⟨-, hp | ⟨-, rfl⟩⟩ := pend_step hr hp
      · exact i2 p hp
      · exact ((ch_dec hw hr u y).of13 (h u (by omega))).1

/-- With a `c1` at the start, nobody ever sees a reason to take `c2`. -/
theorem no_reason2 (hw : CAdmits w) (hr : Adm binaryKind qtbc w r) {k : Fin w.n}
    (hk : w.colour k = true) {t : ℕ} (hN : No2 w r t) {i : Fin w.n}
    (h13 : ¬ Sees13 w (St w r t) i) : ¬ Sees2 w (St w r t) i := by
  have hue : ∀ u ≤ t, (St w r u).colour k = 1 ∨ (St w r u).colour k = 3 := by
    intro u hu
    induction u with
    | zero =>
      left
      change (if w.colour k then (1 : Fin 4) else 0) = 1
      rw [hk]; rfl
    | succ u ih => exact hue_step hw hr hN hu (ih (by omega))
  have hnk : ∀ y, Nb w k y → ∀ u ≤ t, Cont (St w r u) y := fun y hy u hu =>
    (always13 hw hr (fun v hv => ⟨k, hy.symm.vis, hue v hv⟩) u hu).1
  rintro (⟨hL, y, hy, hye⟩ | ⟨y, -, hy⟩)
  · have hik : i ≠ k := by
      rintro rfl
      exact hye (hnk y hy t le_rfl)
    rcases small_or hw with ⟨-, hall⟩ | ⟨hS, -⟩
    · exact h13 ⟨k, (hall i k hik).vis, hue t le_rfl⟩
    obtain ⟨hci, hL⟩ := hL.resolve_right (hS i)
    obtain ⟨z, hz⟩ := exists_nbr hw k
    have hconn : ConnectedShape (Ec w r (min t t)) := by
      refine stale_connected (C := fun a => Ec w r (min a t)) ?_ ?_ ?_ t
      · simp only [Nat.zero_min]
        rw [Ec_zero hw]; exact occ_conn hw
      · intro a
        rcases Nat.lt_or_ge a t with ha | ha
        · rw [Nat.min_eq_left (show a + 1 ≤ t from ha), Nat.min_eq_left ha.le]
          rcases Ec_step hw hr hS hN ha with h | ⟨j, q, l, h1, h2, h3, h4, -⟩
          · exact Or.inl h
          · exact Or.inr ⟨_, q, l, h1, h2, h3, by rw [Nat.min_eq_left (by omega)]; exact h4⟩
        · left
          rw [Nat.min_eq_right (by omega), Nat.min_eq_right ha]
      · exact fun a => ⟨_, (mem_Ec hw).2 fun u hu => hnk z hz u (by omega)⟩
    rw [Nat.min_self] at hconn
    have hE : ∀ j, Cont (St w r t) j → (j = i ∨ Vis w i j) → hd w j ∈ Ec w r t := by
      intro j hj hv
      refine (mem_Ec hw).2 (never_expanded hw hr hN t le_rfl j hj fun h3 => ?_)
      rcases hv with rfl | hv
      · exact h13 ((three_inv hw hr hN t le_rfl j).1 (Or.inl h3))
      · exact h13 ⟨j, hv, Or.inr h3⟩
    have hsubC : ∀ x ∈ Ec w r t, x ∈ contractedSet (St w r t).shape := by
      rintro x ⟨j, rfl, h⟩
      exact (mem_cset hw (base hw hr t).1).2 (h t le_rfl)
    have hiE := hE i hci (Or.inl rfl)
    have hF : Final (Ec w r t) := by
      by_contra hF
      exact ex_not_locFinal hconn hF hiE fun x hx y hy =>
        hL x ⟨hsubC x hx.1, hx.2⟩ y ⟨hsubC y hy.1, hy.2⟩
    have hzE : hd w z ∈ Ec w r t := (mem_Ec hw).2 (hnk z hz)
    refine h13 ⟨k, ⟨hik.symm, ?_⟩, hue t le_rfl⟩
    by_cases hzi : z = i
    · subst hzi; exact Or.inr (Or.inl hz.symm)
    · exact Or.inr (Or.inr ⟨_, hF.2 _ hiE _ hzE fun h => hzi (hd_inj hw h).symm, hz.symm⟩)
  · exact (hN t le_rfl y).1 hy

/-- **With a `c1` at the start, nobody ever takes `c2`.** -/
theorem no2 (hw : CAdmits w) (hr : Adm binaryKind qtbc w r) {k : Fin w.n}
    (hk : w.colour k = true) (t : ℕ) : No2 w r t := by
  induction t with
  | zero =>
    intro u hu j
    rw [Nat.le_zero.1 hu]
    refine ⟨?_, fun p hp => by cases hp⟩
    change (if w.colour j then (1 : Fin 4) else 0) ≠ 2
    split <;> decide
  | succ t ih =>
    intro u hu j
    rcases Nat.lt_or_ge u (t + 1) with h | h
    · exact ih u (by omega) j
    rw [le_antisymm hu h]
    obtain ⟨i1, i2⟩ := ih t le_rfl j
    refine ⟨?_, fun p hp => ?_⟩
    · rcases step_part hw hr t j with hk | ⟨p, -, hp, -, hc, -⟩
      · rw [hk.2.1]; exact i1
      · rw [hc]
        rcases pend_re hw hr hp with ⟨e, -⟩ | e | e
        · rw [e]; exact i1
        · exact absurd e (i2 p hp)
        · rw [e]; exact (by decide : (3 : Fin 4) ≠ 2)
    · obtain ⟨-, hp | ⟨-, rfl⟩⟩ := pend_step hr hp
      · exact i2 p hp
      · intro h2
        obtain ⟨n13, s2⟩ := (ch_dec hw hr t j).re2 h2
        exact no_reason2 hw hr hk ih n13 s2

/-! ## All particles start with `c0` -/

theorem no13 (hw : CAdmits w) (hr : Adm binaryKind qtbc w r) (h0 : ∀ i, w.colour i = false) (t : ℕ) :
    ∀ j, (St w r t).colour j ≠ 1 ∧ (St w r t).colour j ≠ 3 ∧
      ∀ p, (St w r t).pending j = some p → p.recolour ≠ some 3 := by
  induction t with
  | zero =>
    intro j
    have : (St w r 0).colour j = 0 := by
      change (if w.colour j then (1 : Fin 4) else 0) = 0
      rw [h0]; rfl
    rw [this]
    exact ⟨by decide, by decide, fun p hp => by cases hp⟩
  | succ t ih =>
    intro j
    obtain ⟨i1, i2, i3⟩ := ih j
    have hc : (St w r (t + 1)).colour j ≠ 1 ∧ (St w r (t + 1)).colour j ≠ 3 := by
      rcases step_part hw hr t j with hk | ⟨p, -, hp, -, hc, -⟩
      · rw [hk.2.1]; exact ⟨i1, i2⟩
      · rw [hc]
        rcases pend_re hw hr hp with ⟨e, -⟩ | e | e
        · rw [e]; exact ⟨i1, i2⟩
        · rw [e]; exact (by decide : (2 : Fin 4) ≠ 1 ∧ (2 : Fin 4) ≠ 3)
        · exact absurd e (i3 p hp)
    refine ⟨hc.1, hc.2, fun p hp => ?_⟩
    obtain ⟨-, hp | ⟨-, rfl⟩⟩ := pend_step hr hp
    · exact i3 p hp
    · intro h3
      obtain ⟨k, -, h | h⟩ := (ch_dec hw hr t j).re3 h3
      · exact (ih k).1 h
      · exact (ih k).2.1 h

theorem not13 (hw : CAdmits w) (hr : Adm binaryKind qtbc w r) (h0 : ∀ i, w.colour i = false)
    (t : ℕ) (i : Fin w.n) : ¬ Sees13 w (St w r t) i := by
  rintro ⟨k, -, h | h⟩
  · exact (no13 hw hr h0 t k).1 h
  · exact (no13 hw hr h0 t k).2.1 h

/-- The action pending for `i` recolours to `c2`. -/
def Pend2 (s : CState (Fin w.n) 4) (i : Fin w.n) : Prop :=
  ∃ p, s.pending i = some p ∧ p.recolour = some 2

section Zero
variable (hw : CAdmits w) (hr : Adm binaryKind qtbc w r) (h0 : ∀ i, w.colour i = false)
include hw hr h0

theorem two_step {t : ℕ} {i : Fin w.n} (h : (St w r t).colour i = 2) :
    (St w r (t + 1)).colour i = 2 := by
  rcases step_part hw hr t i with hk | ⟨p, -, hp, -, hc, -⟩
  · rw [hk.2.1]; exact h
  · rw [hc]
    rcases pend_re hw hr hp with ⟨e, -⟩ | e | e
    · rw [e]; exact h
    · rw [e]; rfl
    · exact absurd e ((no13 hw hr h0 t i).2.2 p hp)

theorem two_mono {t u : ℕ} (htu : t ≤ u) {i : Fin w.n} (h : (St w r t).colour i = 2) :
    (St w r u).colour i = 2 := by
  induction u, htu using Nat.le_induction with
  | base => exact h
  | succ u _ ih => exact two_step hw hr h0 ih

/-- An expanded particle stays as it is until it takes `c2`. -/
theorem exp_keep {t : ℕ} {i : Fin w.n} (h : ¬ Cont (St w r t) i)
    (hc : (St w r (t + 1)).colour i ≠ 2) :
    (St w r (t + 1)).shape i = (St w r t).shape i := by
  rcases step_part hw hr t i with hk | ⟨p, -, hp, -, hcol, -, h'⟩
  · exact hk.1
  · rcases h' with ⟨c, -⟩ | ⟨c, -⟩ | ⟨-, e, -⟩ | ⟨-, -, e⟩
    · exact absurd c h
    · exact absurd c h
    · rcases pend_re hw hr hp with ⟨e', -⟩ | e' | e'
      · exact absurd e' e
      · rw [hcol, e'] at hc; exact absurd rfl hc
      · exact absurd e' ((no13 hw hr h0 t i).2.2 p hp)
    · exact e

theorem mark_step {t : ℕ} {y : Fin w.n} (h : ¬ Cont (St w r t) y ∨ (St w r t).colour y = 2) :
    ¬ Cont (St w r (t + 1)) y ∨ (St w r (t + 1)).colour y = 2 := by
  by_cases hc : (St w r (t + 1)).colour y = 2
  · exact Or.inr hc
  · rcases h with h | h
    · left
      have := exp_keep hw hr h0 h hc
      unfold Cont at h ⊢
      rw [this]; exact h
    · exact absurd (two_step hw hr h0 h) hc

theorem new_colour {t : ℕ} {i : Fin w.n} (h : (St w r (t + 1)).colour i = 2) :
    (St w r t).colour i = 2 ∨ Pend2 (St w r t) i := by
  rcases step_part hw hr t i with hk | ⟨p, -, hp, -, hc, -⟩
  · exact Or.inl (hk.2.1.symm.trans h)
  · rw [hc] at h
    rcases pend_re hw hr hp with ⟨e, -⟩ | e | e
    · rw [e] at h; exact Or.inl h
    · exact Or.inr ⟨p, hp, e⟩
    · exact absurd e ((no13 hw hr h0 t i).2.2 p hp)

omit h0 in
theorem new_pend {t : ℕ} {i : Fin w.n} (h : Pend2 (St w r (t + 1)) i) :
    Kept w r t i ∧ (Pend2 (St w r t) i ∨ (r.ev t = .look i ∧ Sees2 w (St w r t) i)) := by
  obtain ⟨p, hp, h2⟩ := h
  obtain ⟨hk, hp | ⟨hl, rfl⟩⟩ := pend_step hr hp
  · exact ⟨hk, Or.inl ⟨p, hp, h2⟩⟩
  · exact ⟨hk, Or.inr ⟨hl, ((ch_dec hw hr t i).re2 h2).2⟩⟩

/-- Before the first decision for `c2` the contracted nodes are simply connected and nonempty. -/
theorem good_before (hS : ∀ i, ¬ Small w i) {t : ℕ} (hN : No2 w r t) :
    Good (contractedSet (St w r t).shape) := by
  have hback : ∀ u ≤ t, ∀ i, Cont (St w r u) i → ∀ v ≤ u, Cont (St w r v) i := fun u hu i hc =>
    never_expanded hw hr hN u hu i hc (no13 hw hr h0 u i).2.1
  have htail : ∀ i u n, u + n ≤ t → ¬ Cont (St w r u) i →
      (St w r (u + n)).shape i = (St w r u).shape i := by
    intro i u n
    induction n with
    | zero => exact fun _ _ => rfl
    | succ n ih =>
      intro hn hc
      have h1 := ih (by omega) hc
      refine (exp_keep hw hr h0 (t := u + n) ?_ (hN _ hn i).1).trans h1
      unfold Cont at hc ⊢; rw [h1]; exact hc
  have hE : contractedSet (St w r t).shape = Ec w r t := by
    ext x
    constructor
    · rintro ⟨i, rfl, h⟩
      rw [(base hw hr t).1 i]
      exact (mem_Ec hw).2 (hback t le_rfl i h)
    · rintro ⟨i, rfl, h⟩
      exact (mem_cset hw (base hw hr t).1).2 (h t le_rfl)
  have hG0 : Good (contractedSet w.init) := by
    refine ⟨(Set.finite_range (hd w)).subset ?_, ?_, by rw [occ_eq hw]; exact hw.2.2.2⟩
    · rintro x ⟨i, h, -⟩; exact ⟨i, h⟩
    · exact ⟨_, ⟨0, by have := hw.1; omega⟩, rfl, init_cont hw _⟩
  let T : Node → Option Node := fun x =>
    if h : ∃ i, hd w i = x then ((St w r t).shape h.choose).tail else none
  have hT : ∀ i, T (hd w i) = ((St w r t).shape i).tail := by
    intro i
    have h : ∃ j, hd w j = hd w i := ⟨i, rfl⟩
    change (if h : ∃ j, hd w j = hd w i then ((St w r t).shape h.choose).tail else none) = _
    rw [dite_eq_left h, hd_inj hw h.choose_spec]
  have key := stale_safe (C := fun a => Ec w r (min a t)) (T := T) ?_ ?_ t
  · simp only [Nat.min_self] at key
    rw [hE]; exact key
  · simp only [Nat.zero_min]
    rw [Ec_zero hw]; exact hG0
  · intro a
    beta_reduce
    rcases Nat.lt_or_ge a t with ha | ha
    · rw [Nat.min_eq_left (show a + 1 ≤ t from ha), Nat.min_eq_left ha.le]
      rcases Ec_step hw hr hS hN ha with h | ⟨i, q, l, h1, h2, h3, h4, h5, h6⟩
      · exact Or.inl h
      · refine Or.inr ⟨_, q, l, h1, h2, h3, ?_, by rw [Nat.min_eq_left (by omega)]; exact h4, ?_⟩
        · obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le (show a + 1 ≤ t from ha)
          rw [hT]
          have := htail i (a + 1) n (by omega) (by unfold Cont; rw [h5]; simp)
          rw [hn, this, h5]
        · rintro ⟨hqE, hTq⟩
          obtain ⟨⟨j, rfl, -⟩, -⟩ := sf_target_mem h4
          rw [hT] at hTq
          have hjc : ¬ Cont (St w r a) j := fun h => hqE ((mem_Ec hw).2 (hback a ha.le j h))
          obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le ha.le
          have := htail j a n (by omega) hjc
          rw [← hn] at this
          rw [this] at hTq
          exact h6 ⟨j, Or.inr ⟨(base hw hr a).1 j, hTq⟩⟩
    · left
      rw [Nat.min_eq_right (by omega), Nat.min_eq_right ha]

/-- The invariant from the first decision for `c2` on.  `F` is the set of the contracted particles at
that decision (all particles in a small configuration). -/
structure Post (w : MatterInstance) (F : Fin w.n → Prop) (s : CState (Fin w.n) 4) : Prop where
  pw : ∀ i j, F i → F j → i ≠ j → Nb w i j
  ns : (∀ i, ¬ Small w i) ∨ ((∀ i, F i) ∧ ∀ i, Small w i)
  p0 : ∃ i, s.colour i = 2 ∨ Pend2 s i
  p1 : ∀ i, Cont s i → s.colour i ≠ 2 → F i
  p2 : ∀ i, s.colour i = 2 ∨ Pend2 s i → ∃ y, Nb w i y ∧ (¬ Cont s y ∨ s.colour y = 2)
  p3 : ∀ i, Pend2 s i → F i ∨ ∃ y, Nb w i y ∧ s.colour y = 2
  p4 : ∀ i, s.colour i = 2 → Cont s i ∧ ∀ p, s.pending i = some p → p.recolour = some 2
  k2 : ∀ i, s.colour i = 2 → (∃ y, Nb w i y ∧ s.colour y = 2) ∨
    (F i ∧ ∀ j, s.colour j = 2 → j = i)
  m : ∀ i, s.colour i = 2 → ∃ j, F j ∧ s.colour j = 2

omit hw hr h0 in
/-- A particle of colour `c2` always sees a reason to take `c2` again. -/
theorem Post.sees2 {F : Fin w.n → Prop} {s : CState (Fin w.n) 4} (hH : Heads w s)
    (h : Post w F s) {i : Fin w.n} (hi : s.colour i = 2) : Sees2 w s i := by
  rcases h.k2 i hi with h1 | ⟨hF, hall⟩
  · exact Or.inr h1
  obtain ⟨y, h1, h2 | h2⟩ := h.p2 i (Or.inl hi)
  · refine Or.inl ⟨?_, y, h1, h2⟩
    rcases h.ns with hS | ⟨-, hS⟩
    · refine Or.inl ⟨(h.p4 i hi).1, ?_⟩
      rintro x ⟨⟨a, rfl, ha⟩, -⟩ y ⟨⟨b, rfl, hb⟩, -⟩ hxy
      have hf : ∀ c, Cont s c → F c := by
        intro c hc
        by_cases h2 : s.colour c = 2
        · rw [hall c h2]; exact hF
        · exact h.p1 c hc h2
      rw [hH a, hH b]
      exact h.pw a b (hf a ha) (hf b hb) fun e => hxy (by rw [e])
    · exact Or.inr (hS i)
  · exact Or.inr ⟨y, h1, h2⟩

theorem Post.step {F : Fin w.n → Prop} {t : ℕ} (h : Post w F (St w r t)) :
    Post w F (St w r (t + 1)) := by
  have nbr2 : ∀ {i}, (∃ y, Nb w i y ∧ (St w r t).colour y = 2) →
      ∃ y, Nb w i y ∧ (St w r (t + 1)).colour y = 2 :=
    fun ⟨y, h1, h2⟩ => ⟨y, h1, two_step hw hr h0 h2⟩
  have hmem : ∀ i, Sees2 w (St w r t) i → F i ∨ ∃ y, Nb w i y ∧ (St w r t).colour y = 2 := by
    rintro i (⟨⟨hc, -⟩ | hS, -⟩ | hy)
    · by_cases h2 : (St w r t).colour i = 2
      · exact (h.k2 i h2).symm.imp And.left id
      · exact Or.inl (h.p1 i hc h2)
    · rcases h.ns with hS' | ⟨hF, -⟩
      · exact absurd hS (hS' i)
      · exact Or.inl (hF i)
    · exact Or.inr hy
  refine ⟨h.pw, h.ns, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨i, hi | ⟨p, hp, h2⟩⟩ := h.p0
    · exact ⟨i, Or.inl (two_step hw hr h0 hi)⟩
    · refine ⟨i, ?_⟩
      rcases step_cases hr t i with ⟨-, -, -, h'⟩ | ⟨-, h', -⟩ | ⟨hm, -⟩
      · exact Or.inr ⟨p, h'.trans hp, h2⟩
      · rw [hp] at h'; cases h'
      · exact Or.inl (move_takes hw hr hm hp h2).1
  · intro i hc h2
    refine h.p1 i ?_ fun h' => h2 (two_step hw hr h0 h')
    by_contra hn
    have := exp_keep hw hr h0 hn h2
    unfold Cont at hc hn
    rw [this] at hc
    exact hn hc
  · intro i hi
    have key : ∃ y, Nb w i y ∧ (¬ Cont (St w r t) y ∨ (St w r t).colour y = 2) := by
      rcases hi with hi | hi
      · exact h.p2 i (new_colour hw hr h0 hi)
      · rcases (new_pend hw hr hi).2 with hi | ⟨-, ⟨-, y, h1, h2⟩ | ⟨y, h1, h2⟩⟩
        · exact h.p2 i (Or.inr hi)
        · exact ⟨y, h1, Or.inl h2⟩
        · exact ⟨y, h1, Or.inr h2⟩
    obtain ⟨y, h1, h2⟩ := key
    exact ⟨y, h1, mark_step hw hr h0 h2⟩
  · intro i hi
    rcases (new_pend hw hr hi).2 with hi | ⟨-, hi⟩
    · exact (h.p3 i hi).imp id nbr2
    · exact (hmem i hi).imp id nbr2
  · intro i hi
    have hsee : (St w r t).colour i = 2 → ∀ p, (St w r t).pending i = some p →
        p.recolour = some 2 := fun h' => (h.p4 i h').2
    rcases step_part hw hr t i with hk | ⟨p, hm, hp, hp', hc, -⟩
    · have h2 := hk.2.1.symm.trans hi
      refine ⟨?_, fun p hp => ?_⟩
      · have := (h.p4 i h2).1
        unfold Cont at this ⊢
        rw [hk.1]; exact this
      · rcases (pend_step hr hp).2 with hp | ⟨-, rfl⟩
        · exact hsee h2 p hp
        · exact ((ch_dec hw hr t i).of2 (not13 hw hr h0 t i) (h.sees2 (base hw hr t).1 h2)).1
    · refine ⟨?_, fun q hq => by rw [hp'] at hq; cases hq⟩
      have : p.recolour = some 2 := by
        rcases pend_re hw hr hp with ⟨e, -⟩ | e | e
        · rw [hc, e] at hi; exact hsee hi p hp
        · exact e
        · exact absurd e ((no13 hw hr h0 t i).2.2 p hp)
      exact (move_takes hw hr hm hp this).2.1
  · intro i hi
    by_cases hP : (St w r t).colour i = 2
    · rcases h.k2 i hP with h1 | ⟨hF, hall⟩
      · exact Or.inl (nbr2 h1)
      by_cases hj : ∀ j, (St w r (t + 1)).colour j = 2 → j = i
      · exact Or.inr ⟨hF, hj⟩
      push Not at hj
      obtain ⟨j, hj, hji⟩ := hj
      have hpj : Pend2 (St w r t) j :=
        (new_colour hw hr h0 hj).resolve_left fun h' => hji (hall j h')
      left
      refine ⟨j, ?_, hj⟩
      rcases h.p3 j hpj with hFj | ⟨y, h1, h2⟩
      · exact h.pw i j hF hFj hji.symm
      · rw [hall y h2] at h1; exact h1.symm
    · have hpi : Pend2 (St w r t) i := (new_colour hw hr h0 hi).resolve_left hP
      rcases h.p3 i hpi with hF | h1
      · by_cases hj : ∀ j, (St w r (t + 1)).colour j = 2 → j = i
        · exact Or.inr ⟨hF, hj⟩
        push Not at hj
        obtain ⟨j, hj, hji⟩ := hj
        left
        have hold : ∀ y, (St w r t).colour y = 2 →
            ∃ y, Nb w i y ∧ (St w r (t + 1)).colour y = 2 := by
          intro y hy
          obtain ⟨z, h1, h2⟩ := h.m y hy
          exact ⟨z, h.pw i z hF h1 fun e => hP (e ▸ h2), two_step hw hr h0 h2⟩
        rcases new_colour hw hr h0 hj with h2 | h2
        · exact hold j h2
        · rcases h.p3 j h2 with hFj | ⟨y, -, h3⟩
          · exact ⟨j, h.pw i j hF hFj hji.symm, hj⟩
          · exact hold y h3
      · exact Or.inl (nbr2 h1)
  · intro i hi
    have hold : ∀ y, (St w r t).colour y = 2 → ∃ j, F j ∧ (St w r (t + 1)).colour j = 2 := by
      intro y hy
      obtain ⟨z, h1, h2⟩ := h.m y hy
      exact ⟨z, h1, two_step hw hr h0 h2⟩
    rcases new_colour hw hr h0 hi with h2 | h2
    · exact hold i h2
    · rcases h.p3 i h2 with hF | ⟨y, -, h3⟩
      · exact ⟨i, hF, hi⟩
      · exact hold y h3

theorem phase (t : ℕ) : No2 w r t ∨ ∃ F, Post w F (St w r t) := by
  induction t with
  | zero =>
    left
    intro u hu j
    rw [Nat.le_zero.1 hu]
    refine ⟨?_, fun p hp => by cases hp⟩
    change (if w.colour j then (1 : Fin 4) else 0) ≠ 2
    split <;> decide
  | succ t ih =>
    rcases ih with hN | ⟨F, hF⟩
    swap
    · exact Or.inr ⟨F, hF.step hw hr h0⟩
    by_cases hN' : ∀ j, ¬ Pend2 (St w r (t + 1)) j
    · left
      intro u hu j
      rcases Nat.lt_or_ge u (t + 1) with h | h
      · exact hN u (by omega) j
      rw [le_antisymm hu h]
      refine ⟨fun h2 => ?_, fun p hp h2 => hN' j ⟨p, hp, h2⟩⟩
      rcases new_colour hw hr h0 h2 with h3 | ⟨p, hp, h3⟩
      · exact (hN t le_rfl j).1 h3
      · exact (hN t le_rfl j).2 p hp h3
    · right
      push Not at hN'
      obtain ⟨j, hj⟩ := hN'
      have hold : ∀ i, ¬ Pend2 (St w r t) i := fun i ⟨p, hp, h2⟩ => (hN t le_rfl i).2 p hp h2
      obtain ⟨hl, hsj⟩ := (new_pend hw hr hj).2.resolve_left (hold j)
      have hk : ∀ i, Kept w r t i := by
        intro i
        rcases step_cases hr t i with ⟨-, -, h, -⟩ | ⟨-, -, h, -⟩ | ⟨h, -⟩
        · exact h
        · exact h
        · rw [hl] at h; cases h
      have hno : ∀ i, (St w r (t + 1)).colour i ≠ 2 := fun i => by
        rw [(hk i).2.1]; exact (hN t le_rfl i).1
      have hct : ∀ i, Cont (St w r (t + 1)) i ↔ Cont (St w r t) i := fun i => by
        unfold Cont; rw [(hk i).1]
      have hse : ∀ i, Sees2 w (St w r t) i →
          ((Cont (St w r t) i ∧ LocFinal (contractedSet (St w r t).shape) (hd w i)) ∨ Small w i) ∧
            ∃ j, Nb w i j ∧ ¬ Cont (St w r t) j := by
        rintro i (h | ⟨y, -, h⟩)
        · exact h
        · exact absurd h (hN t le_rfl y).1
      have hs' : ∀ i, Pend2 (St w r (t + 1)) i → Sees2 w (St w r t) i := fun i hi =>
        ((new_pend hw hr hi).2.resolve_left (hold i)).2
      have p2 : ∀ i, (St w r (t + 1)).colour i = 2 ∨ Pend2 (St w r (t + 1)) i →
          ∃ y, Nb w i y ∧ (¬ Cont (St w r (t + 1)) y ∨ (St w r (t + 1)).colour y = 2) := by
        intro i hi
        obtain ⟨-, y, h1, h2⟩ := hse i (hs' i (hi.resolve_left (hno i)))
        exact ⟨y, h1, Or.inl fun h => h2 ((hct y).1 h)⟩
      rcases small_or hw with ⟨hS, hall⟩ | ⟨hS, -⟩
      · exact ⟨fun _ => True, fun i j _ _ => hall i j, Or.inr ⟨fun _ => trivial, hS⟩, ⟨j, Or.inr hj⟩,
          fun _ _ _ => trivial, p2, fun _ _ => Or.inl trivial, fun i h => absurd h (hno i),
          fun i h => absurd h (hno i), fun i h => absurd h (hno i)⟩
      · have hG := good_before hw hr h0 hS hN
        obtain ⟨hcj, hLj⟩ := (hse j hsj).1.resolve_right (hS j)
        have hF : Final (contractedSet (St w r t).shape) := by
          by_contra hF
          exact ex_not_locFinal hG.2.2.1 hF ((mem_cset hw (base hw hr t).1).2 hcj) hLj
        refine ⟨fun i => Cont (St w r t) i, fun a b ha hb hab => ?_, Or.inl hS, ⟨j, Or.inr hj⟩,
          fun i h _ => (hct i).1 h, p2, fun i hi => ?_, fun i h => absurd h (hno i),
          fun i h => absurd h (hno i), fun i h => absurd h (hno i)⟩
        · exact hF.2 _ ((mem_cset hw (base hw hr t).1).2 ha) _
            ((mem_cset hw (base hw hr t).1).2 hb) fun e => hab (hd_inj hw e)
        · exact Or.inl ((hse i (hs' i hi)).1.resolve_right (hS i)).1

theorem two_cont {t : ℕ} {i : Fin w.n} (h : (St w r t).colour i = 2) : Cont (St w r t) i := by
  rcases phase hw hr h0 t with hN | ⟨F, hF⟩
  · exact absurd h (hN t le_rfl i).1
  · exact (hF.p4 i h).1

omit h0 in
/-- An expansion decided and carried out while both ends are contracted succeeds. -/
theorem expands {m : ℕ} {i j : Fin w.n} {p : Act 4 Node} (hm : r.ev m = .move i)
    (hp : (St w r m).pending i = some p) (hy : p.mv = .expand (hd w j)) (hij : Nb w i j)
    (hi : Cont (St w r m) i) (hj : Cont (St w r m) j) : ¬ Cont (St w r (m + 1)) i := by
  have hb := base hw hr m
  rcases step_cases hr m i with ⟨-, h, -⟩ | ⟨h, -⟩ | ⟨-, q, hq, -, ⟨h1, -⟩ | ⟨x, h1, h2, -⟩⟩
  · exact absurd hm h
  · rw [hm] at h; cases h
  · rw [hp] at hq; cases hq
    obtain ⟨-, y, hy', ho⟩ := nextShape_none hb h1
    rw [hy] at hy'; cases hy'
    obtain ⟨k, ⟨h3, h4⟩ | ⟨h3, h4⟩⟩ := ho hij
    · rw [hb.1 k] at h3
      rw [hd_inj hw h3] at h4
      unfold Cont at hi; rw [hi] at h4; cases h4
    · rw [hb.1 k] at h3
      rw [hd_inj hw h3] at h4
      unfold Cont at hj; rw [hj] at h4; cases h4
  · rw [hp] at hq; cases hq
    rcases nextShape_some hb h1 with ⟨-, y, -, rfl, -⟩ | ⟨-, h, -⟩ | ⟨c, -⟩ | ⟨c, -⟩
    · unfold Cont; rw [h2]; simp
    · rw [hy] at h; rcases h with h | h <;> cases h
    · exact absurd hi c
    · exact absurd hi c

/-- The number of contracted particles. -/
def conts (w : MatterInstance) (s : CState (Fin w.n) 4) : ℕ :=
  (Finset.univ.filter fun i => Cont s i).card

/-- An epoch after which nobody has colour `c2` has expanded a particle for good. -/
theorem epoch_erodes {a b : ℕ} (he : Epoch r a b) (hb : ∀ i, (St w r b).colour i ≠ 2) :
    conts w (St w r b) < conts w (St w r a) := by
  have hno : ∀ u ≤ b, ∀ i, (St w r u).colour i ≠ 2 := fun u hu i h => hb i (two_mono hw hr h0 hu h)
  have hN : No2 w r a := by
    rcases phase hw hr h0 a with h | ⟨F, hF⟩
    · exact h
    obtain ⟨i, h | ⟨p, hp, h2⟩⟩ := hF.p0
    · exact absurd h (hno a he.1.le i)
    · obtain ⟨l, h1, m, h3, h4, -, h5⟩ := he.2 i
      obtain ⟨m', k1, k2, k3, k4, -⟩ := first_move hr hp (show a ≤ m by omega) h5
      exact absurd (move_takes hw hr k3 k4 h2).1 (hno _ (by omega) i)
  have anti1 : ∀ u < b, ∀ i, Cont (St w r (u + 1)) i → Cont (St w r u) i := by
    intro u hu i h
    by_contra hn
    have := exp_keep hw hr h0 hn (hno _ hu i)
    unfold Cont at h hn
    rw [this] at h; exact hn h
  have anti : ∀ u v, u ≤ v → v ≤ b → ∀ i, Cont (St w r v) i → Cont (St w r u) i := by
    intro u v huv
    induction v, huv using Nat.le_induction with
    | base => exact fun _ _ h => h
    | succ v _ ih => exact fun hv i h => ih (by omega) i (anti1 v hv i h)
  by_contra hlt
  have hsub : (Finset.univ.filter fun i => Cont (St w r b) i) ⊆
      Finset.univ.filter fun i => Cont (St w r a) i := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact anti a b he.1.le le_rfl i hi
  have heq := Finset.eq_of_subset_of_card_le hsub (Nat.not_lt.1 hlt)
  have hconst : ∀ u, a ≤ u → u ≤ b → ∀ i, Cont (St w r u) i ↔ Cont (St w r a) i := by
    intro u h1 h2 i
    refine ⟨anti a u h1 h2 i, fun h => anti u b h2 le_rfl i ?_⟩
    have : i ∈ Finset.univ.filter fun i => Cont (St w r b) i := by
      rw [heq]; simpa using h
    simpa using this
  have noTake : ∀ i l m, m < b → r.ev m = .move i → (St w r m).pending i = some (ch w r l i) →
      Sees2 w (St w r l) i → False := by
    intro i l m h1 h2 h3 h4
    exact hno (m + 1) h1 i (move_takes hw hr h2 h3
      ((ch_dec hw hr l i).of2 (not13 hw hr h0 l i) h4).1).1
  rcases small_or hw with ⟨hS, hall⟩ | ⟨hS, hnF⟩
  · by_cases hc : ∀ i, Cont (St w r a) i
    · have i : Fin w.n := ⟨0, by have := hw.1; omega⟩
      obtain ⟨l, m, h1, h2, h3, h4, h5, -⟩ := activation hr he i
      have hcl : ∀ k, Cont (St w r l) k := fun k => (hconst l h1 (by omega) k).2 (hc k)
      have hfr : Fresh w (St w r l) i := ⟨hcl i, hS i, fun k _ => hcl k, exists_nbr hw i⟩
      have hdec := ch_dec hw hr l i
      generalize hq : ch w r l i = q at hdec
      cases hdec with
      | three h => exact not13 hw hr h0 l i h
      | two _ h => exact noTake i l m h3 h4 h5 h
      | fresh j _ _ _ hj =>
        rw [hq] at h5
        exact expands hw hr h4 h5 rfl hj ((hconst m (by omega) (by omega) i).2 (hc i))
          ((hconst m (by omega) (by omega) j).2 (hc j))
          ((hconst (m + 1) (by omega) h3 i).2 (hc i))
      | wait _ _ h => exact h hfr
      | rest _ _ h => exact h hfr
      | elect _ _ _ h => exact h hfr
    · push Not at hc
      obtain ⟨y, hy⟩ := hc
      obtain ⟨i, hi⟩ := other hw y
      obtain ⟨l, m, h1, h2, h3, h4, h5, -⟩ := activation hr he i
      exact noTake i l m h3 h4 h5 (Or.inl ⟨Or.inr (hS i), y, hall i y hi,
        fun h => hy ((hconst l h1 (by omega) y).1 h)⟩)
  · have hG := good_before hw hr h0 hS hN
    have hX : ∀ l, a ≤ l → l ≤ b →
        contractedSet (St w r l).shape = contractedSet (St w r a).shape := by
      intro l h1 h2
      ext x
      constructor
      · rintro ⟨i, rfl, h⟩
        rw [(base hw hr l).1 i]
        exact (mem_cset hw (base hw hr a).1).2 ((hconst l h1 h2 i).1 h)
      · rintro ⟨i, rfl, h⟩
        rw [(base hw hr a).1 i]
        exact (mem_cset hw (base hw hr l).1).2 ((hconst l h1 h2 i).2 h)
    by_cases hF : Final (contractedSet (St w r a).shape)
    · obtain ⟨x, k, -, hk⟩ := hF.1
      have : ∃ y, ¬ Cont (St w r a) y := by
        by_contra hc
        push Not at hc
        refine hnF ⟨⟨_, k, rfl, init_cont hw k⟩, ?_⟩
        rintro x ⟨i, rfl, -⟩ y ⟨j, rfl, -⟩ hxy
        exact hF.2 _ ((mem_cset hw (base hw hr a).1).2 (hc i)) _
          ((mem_cset hw (base hw hr a).1).2 (hc j)) hxy
      obtain ⟨y, hy⟩ := this
      obtain ⟨i, j, hi, hj, hij⟩ := crossing hw (P := fun i => Cont (St w r a) i) hk hy
      obtain ⟨l, m, h1, h2, h3, h4, h5, -⟩ := activation hr he i
      refine noTake i l m h3 h4 h5 (Or.inl ⟨Or.inl ⟨(hconst l h1 (by omega) i).2 hi, ?_⟩, j, hij,
        fun h => hj ((hconst l h1 (by omega) j).1 h)⟩)
      rw [hX l h1 (by omega)]
      exact fun x hx y hy => hF.2 x hx.1 y hy.1
    · obtain ⟨p, q, hpq⟩ := exists_target hG hF
      obtain ⟨i, rfl, hi⟩ := hpq.1
      rw [(base hw hr a).1 i] at hpq
      obtain ⟨l, m, h1, h2, h3, h4, h5, -⟩ := activation hr he i
      have hdec := ch_dec hw hr l i
      generalize hq : ch w r l i = p at hdec
      cases hdec with
      | three h => exact not13 hw hr h0 l i h
      | two _ h => exact noTake i l m h3 h4 h5 h
      | fresh _ _ _ h => exact hS i h.2.1
      | wait _ _ _ h => exact h ((hconst l h1 (by omega) i).2 hi)
      | rest _ _ _ _ h =>
        rw [hX l h1 (by omega)] at h
        rw [h] at hpq; exact hpq
      | elect q' _ _ _ _ h =>
        rw [hX l h1 (by omega)] at h
        obtain ⟨⟨j, h6, h7⟩, h8⟩ := sf_target_mem h
        rw [(base hw hr a).1 j] at h6
        subst h6
        rw [hq] at h5
        exact expands hw hr h4 h5 rfl h8 ((hconst m (by omega) (by omega) i).2 hi)
          ((hconst m (by omega) (by omega) j).2 h7) ((hconst (m + 1) (by omega) h3 i).2 hi)

/-- Colour `c2` appears within `n + 1` epochs. -/
theorem two_appears {β : ℕ → ℕ} (hβ : ∀ k, Epoch r (β k) (β (k + 1))) :
    ∃ i, (St w r (β (w.n + 1))).colour i = 2 := by
  have key : ∀ k, (∃ i, (St w r (β k)).colour i = 2) ∨ conts w (St w r (β k)) + k ≤ w.n := by
    intro k
    induction k with
    | zero =>
      right
      have := Finset.card_le_univ (Finset.univ.filter fun i => Cont (St w r (β 0)) i)
      rw [Fintype.card_fin] at this
      exact this
    | succ k ih =>
      by_cases h : ∃ i, (St w r (β (k + 1))).colour i = 2
      · exact Or.inl h
      push Not at h
      have h1 := epoch_erodes hw hr h0 (hβ k) h
      rcases ih with ⟨i, hi⟩ | h2
      · exact absurd (two_mono hw hr h0 (hβ k).1.le hi) (h i)
      · right; omega
  exact (key (w.n + 1)).resolve_right (by omega)

end Zero

/-! ## The decision spreads and is declared -/

/-- **Spreading and quiescent termination**, for the final colour `f`.  `A` are the colours that make a
neighbour take `f`; `K` epochs suffice for one of them to appear. -/
theorem finish (hw : CAdmits w) (hr : Adm binaryKind qtbc w r) {f : Fin 4} {A : Fin 4 → Prop}
    (hfA : A f) (hcont : ∀ t i, (St w r t).colour i = f → Cont (St w r t) i)
    (hf : ∀ t i, (St w r t).colour i = f → (St w r (t + 1)).colour i = f)
    (hA : ∀ t i, A ((St w r t).colour i) → A ((St w r (t + 1)).colour i))
    (htake : ∀ t i p, Dec w (St w r t) i p → p.halt = true → Takes w (St w r t) i f p)
    (hsee : ∀ t i j p, Nb w i j → A ((St w r t).colour j) → Dec w (St w r t) i p →
      Takes w (St w r t) i f p)
    {β : ℕ → ℕ} (hβ : ∀ k, Epoch r (β k) (β (k + 1))) {K : ℕ}
    (hK : ∃ i, A ((St w r (β K)).colour i)) :
    QuietAfter (St w r) ∧ ∀ u ≥ β (K + w.n + 1), ∀ i, (St w r u).done i = true ∧
      (St w r u).colour i = f ∧ (St w r u).shape i = w.init i := by
  have hf' : ∀ {t u i}, t ≤ u → (St w r t).colour i = f → (St w r u).colour i = f := by
    intro t u i htu h
    induction u, htu using Nat.le_induction with
    | base => exact h
    | succ u _ ih => exact hf u i ih
  have hA' : ∀ {t u i}, t ≤ u → A ((St w r t).colour i) → A ((St w r u).colour i) := by
    intro t u i htu h
    induction u, htu using Nat.le_induction with
    | base => exact h
    | succ u _ ih => exact hA u i ih
  have hshape : ∀ t i, (St w r t).colour i = f → (St w r t).shape i = w.init i := by
    intro t i h
    have h1 := (base hw hr t).1 i
    have h2 : ((St w r t).shape i).tail = none := hcont t i h
    have h3 : (w.init i).tail = none := init_cont hw i
    calc (St w r t).shape i = ⟨((St w r t).shape i).head, ((St w r t).shape i).tail⟩ := rfl
      _ = ⟨(w.init i).head, (w.init i).tail⟩ := by rw [h1, h2, h3]
      _ = w.init i := rfl
  have hdone : ∀ t i, (St w r t).done i = true →
      (St w r t).colour i = f ∧ ∀ j, Nb w i j → (St w r t).colour j = f := by
    intro t
    induction t with
    | zero => intro i h; cases h
    | succ t ih =>
      intro i h
      rcases step_part hw hr t i with hk | ⟨p, hm, hp, -, -, hd', -⟩
      · obtain ⟨h1, h2⟩ := ih i (hk.2.2.symm.trans h)
        exact ⟨hf t i h1, fun j hj => hf t j (h2 j hj)⟩
      · rw [hd', Bool.or_eq_true] at h
        rcases h with h | h
        · obtain ⟨h1, h2⟩ := ih i h
          exact ⟨hf t i h1, fun j hj => hf t j (h2 j hj)⟩
        · obtain ⟨l, hl, hdec, -⟩ := pend_dec hw hr hp
          have ht := htake l i p hdec h
          exact ⟨(move_takes hw hr hm hp ht.1).1,
            fun j hj => hf' (by omega) ((ht.2.2.2.1 h) j hj).1⟩
  constructor
  · intro t i hd' j hj u hu
    have hcol : (St w r t).colour j = f := by
      obtain ⟨h1, h2⟩ := hdone t i hd'
      rcases hj with rfl | ⟨-, hj⟩
      · exact h1
      · change lattice.Adj ((St w r t).shape i).head ((St w r t).shape j).head at hj
        rw [(base hw hr t).1 i, (base hw hr t).1 j] at hj
        exact h2 j hj
    exact ⟨(hshape u j (hf' hu hcol)).trans (hshape t j hcol).symm, (hf' hu hcol).trans hcol.symm⟩
  · have hmono : ∀ k, β k ≤ β (k + 1) := fun k => (hβ k).1.le
    have hspread : ∀ k i j, Nb w i j → A ((St w r (β k)).colour j) →
        (St w r (β (k + 1))).colour i = f := by
      intro k i j hij hj
      obtain ⟨l, m, h1, h2, h3, h4, h5, -⟩ := activation hr (hβ k) i
      have ht := hsee l i j _ hij (hA' h1 hj) (ch_dec hw hr l i)
      exact hf' h3 (move_takes hw hr h4 h5 ht.1).1
    have hcard : ∀ k, (∀ i, A ((St w r (β (K + k))).colour i)) ∨
        k + 1 ≤ (Finset.univ.filter fun i => A ((St w r (β (K + k))).colour i)).card := by
      intro k
      induction k with
      | zero =>
        right
        obtain ⟨i, hi⟩ := hK
        exact Finset.card_pos.2 ⟨i, by simpa using hi⟩
      | succ k ih =>
        by_cases hall : ∀ i, A ((St w r (β (K + k))).colour i)
        · exact Or.inl fun i => hA' (hmono _) (hall i)
        have h1 := ih.resolve_left hall
        push Not at hall
        obtain ⟨y, hy⟩ := hall
        obtain ⟨x, hx⟩ := Finset.card_pos.1 (show 0 < _ from lt_of_lt_of_le (Nat.succ_pos k) h1)
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        obtain ⟨a, b, ha, hb, hab⟩ :=
          crossing hw (P := fun i => A ((St w r (β (K + k))).colour i)) hx hy
        right
        refine lt_of_le_of_lt h1 (Finset.card_lt_card ?_)
        refine (Finset.ssubset_iff_of_subset ?_).2 ⟨b, ?_, ?_⟩
        · intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
          exact hA' (hmono _) hi
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          have := hspread (K + k) b a hab.symm ha
          rw [show K + (k + 1) = K + k + 1 from rfl, this]
          exact hfA
        · simpa using hb
    obtain ⟨n', hn'⟩ : ∃ n', w.n = n' + 1 := ⟨w.n - 1, by have := hw.1; omega⟩
    have hall : ∀ i, A ((St w r (β (K + n'))).colour i) := by
      rcases hcard n' with h | h
      · exact h
      · have h2 := (Finset.card_eq_iff_eq_univ
          (Finset.univ.filter fun i => A ((St w r (β (K + n'))).colour i))).1
          (le_antisymm (Finset.card_le_univ _) (by rw [Fintype.card_fin]; omega))
        intro i
        have := Finset.mem_univ i
        rw [← h2] at this
        simpa using this
    have hallf : ∀ i, (St w r (β (K + n' + 1))).colour i = f := by
      intro i
      obtain ⟨j, hj⟩ := exists_nbr hw i
      exact hspread _ i j hj (hall j)
    intro u hu i
    have hu' : β (K + n' + 1 + 1) ≤ u := by
      rw [show K + n' + 1 + 1 = K + w.n + 1 by omega]; exact hu
    have hcol : (St w r u).colour i = f := hf' ((hmono _).trans hu') (hallf i)
    refine ⟨?_, hcol, hshape u i hcol⟩
    obtain ⟨l, m, h1, h2, h3, h4, h5, -⟩ := activation hr (hβ (K + n' + 1)) i
    have hl : ∀ j, (St w r l).colour j = f := fun j => hf' h1 (hallf j)
    obtain ⟨j, hj⟩ := exists_nbr hw i
    have ht := hsee l i j _ hj (by rw [hl j]; exact hfA) (ch_dec hw hr l i)
    have hh : (ch w r l i).halt = true := ht.2.2.2.2 fun j _ => ⟨hl j, hcont l j (hl j)⟩
    refine done_mono qtbc false w r i (show m + 1 ≤ u by omega) ?_
    have := (move_takes hw hr h4 h5 ht.1).2.2
    rw [hh, Bool.or_true] at this
    exact this

end Qtbc

open Qtbc

variable {w : MatterInstance} {r : Silbot.Run (Fin w.n)}

/-! ## Theorem 10 -/

/-- The colour that QTBC ends with: `c3` if some particle starts with `c1`, else `c2`. -/
def finalColour (w : MatterInstance) : Fin 4 := if ∃ j, w.colour j = true then 3 else 2

/-- **Every run of QTBC**: it is quiescent, and from the end of epoch `2 n + 2` on every particle has
declared, stands contracted on its initial node and has the final colour. -/
theorem qtbc_run (hw : CAdmits w) (hr : Adm binaryKind qtbc w r) :
    QuietAfter (St w r) ∧ ∃ t, (∃ u ≥ t, Epochs r (2 * w.n + 2) u) ∧
      ∀ u ≥ t, ∀ i, (St w r u).done i = true ∧ (St w r u).colour i = finalColour w ∧
        (St w r u).shape i = w.init i := by
  obtain ⟨β, hE, hβ⟩ := exists_bounds hr.2.1
  have hmono : Monotone β := monotone_nat_of_le_succ fun k => (hβ k).1.le
  unfold finalColour
  by_cases h1 : ∃ j, w.colour j = true
  · rw [ite_eq_left h1]
    obtain ⟨k, hk⟩ := h1
    have hN := no2 hw hr hk
    have hd3 : ∀ t i p, Dec w (St w r t) i p → p.halt = true ∨ Sees13 w (St w r t) i →
        Takes w (St w r t) i 3 p := by
      intro t i p hdec h
      by_cases h13 : Sees13 w (St w r t) i
      · exact hdec.of13 h13
      · rcases hdec.re with ⟨-, e⟩ | e | e
        · rw [e] at h; exact absurd h (by simp [h13])
        · exact absurd (hdec.re2 e).2 (no_reason2 hw hr hk (hN t) h13)
        · exact absurd (hdec.re3 e) h13
    obtain ⟨q1, q2⟩ := finish hw hr (f := 3) (A := fun c => c = 1 ∨ c = 3) (Or.inr rfl)
      (fun t i h => ((three_inv hw hr (hN t) t le_rfl i).2 h).1)
      (fun t i h => by
        rcases step_part hw hr t i with hk' | ⟨p, -, hp, -, hc, -⟩
        · rw [hk'.2.1]; exact h
        · rw [hc, ((three_inv hw hr (hN t) t le_rfl i).2 h).2 p hp]; rfl)
      (fun t i h => hue_step hw hr (hN (t + 1)) (Nat.lt_succ_self t) h)
      (fun t i p hdec h => hd3 t i p hdec (Or.inl h))
      (fun t i j p hij hj hdec => hd3 t i p hdec (Or.inr ⟨j, hij.vis, hj⟩))
      hβ (K := 0) ⟨k, Or.inl (by
        have hz : β 0 = 0 := by
          have h := hE 0
          generalize β 0 = z at h
          cases h; rfl
        rw [hz]
        change (if w.colour k then (1 : Fin 4) else 0) = 1
        rw [hk]; rfl)⟩
    exact ⟨q1, β (0 + w.n + 1), ⟨β (2 * w.n + 2), hmono (by omega), hE _⟩, q2⟩
  · rw [ite_eq_right h1]
    have h0 : ∀ i, w.colour i = false := fun i => by
      by_contra h
      exact h1 ⟨i, by simpa using h⟩
    have hd2 : ∀ t i p, Dec w (St w r t) i p → p.halt = true ∨ Sees2 w (St w r t) i →
        Takes w (St w r t) i 2 p := by
      intro t i p hdec h
      have h13 := not13 hw hr h0 t i
      by_cases h2 : Sees2 w (St w r t) i
      · exact hdec.of2 h13 h2
      · rcases hdec.re with ⟨-, e⟩ | e | e
        · rw [e] at h; exact absurd h (by simp [h2])
        · exact absurd (hdec.re2 e).2 h2
        · exact absurd (hdec.re3 e) h13
    obtain ⟨q1, q2⟩ := finish hw hr (f := 2) (A := fun c => c = 2) rfl
      (fun t i h => two_cont hw hr h0 h) (fun t i h => two_step hw hr h0 h)
      (fun t i h => two_step hw hr h0 h) (fun t i p hdec h => hd2 t i p hdec (Or.inl h))
      (fun t i j p hij hj hdec => hd2 t i p hdec (Or.inr (Or.inr ⟨j, hij, hj⟩)))
      hβ (two_appears hw hr h0 hβ)
    exact ⟨q1, β (w.n + 1 + w.n + 1), ⟨β (2 * w.n + 2), hmono (by omega), hE _⟩, q2⟩

/-- An admitted run exists on every admitted instance. -/
theorem exists_run (hw : CAdmits w) : ∃ r, Adm binaryKind qtbc w r := by
  have hn : 0 < w.n := by have := hw.1; omega
  refine ⟨atomicRun (fun j => ⟨j % w.n, Nat.mod_lt _ hn⟩), atomicRun_adm _ _ w _ trivial ?_⟩
  intro i t
  refine ⟨w.n * t + i.val, ?_, Fin.ext ?_⟩
  · have := Nat.le_mul_of_pos_left t hn
    omega
  · change (w.n * t + i.val) % w.n = i.val
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt i.isLt]

/-- **Positions never change**: at every time every particle has its head on its initial node. -/
theorem qtbc_positions (hw : CAdmits w) (hr : Adm binaryKind qtbc w r) (t : ℕ) (i : Fin w.n) :
    ((crun qtbc false w r t).shape i).head = (w.init i).head := (base hw hr t).1 i

/-- The verdict of the final colour is correct. -/
theorem final_ok (hw : CAdmits w) : binaryOk w (qtbc.dec (finalColour w)) := by
  have hn : 0 < w.n := by have := hw.1; omega
  by_cases h1 : ∃ j, w.colour j = true
  · have : qtbc.dec (finalColour w) = .one := by
      unfold finalColour; rw [ite_eq_left h1]; rfl
    rw [this]
    obtain ⟨j, hj⟩ := h1
    exact ⟨by simp, fun h => (by rw [h j] at hj; cases hj), fun _ => rfl⟩
  · have : qtbc.dec (finalColour w) = .zero := by
      unfold finalColour; rw [ite_eq_right h1]; rfl
    rw [this]
    exact ⟨by simp, fun _ => rfl, fun h => absurd ⟨⟨0, hn⟩, h _⟩ h1⟩

theorem decided_of (hw : CAdmits w) {t : ℕ} (h : ∀ i, (St w r t).done i = true ∧
    (St w r t).colour i = finalColour w ∧ (St w r t).shape i = w.init i) :
    DecidedAt binaryKind qtbc w (crun qtbc false w r t) :=
  ⟨fun i => ⟨(h i).1, by
    change ((St w r t).shape i).contracted
    rw [(h i).2.2]; exact init_cont hw i⟩, finalColour w, fun i => (h i).2.1, final_ok hw⟩

/-- **Theorem 10, correctness**: QTBC solves binary consensus with quiescent termination on every
admitted instance. -/
theorem qtbc_solves (hw : CAdmits w) : CSolves binaryKind qtbc w :=
  ⟨exists_run hw, fun r hr => by
    obtain ⟨h1, t, -, h2⟩ := qtbc_run hw hr
    exact ⟨h1, t, decided_of hw (h2 t le_rfl)⟩⟩

/-- **Theorem 10, time**: every admitted run is decided within `2 n + 2` epochs. -/
theorem qtbc_bound (hw : CAdmits w) : CBound binaryKind qtbc w (2 * w.n + 2) :=
  ⟨exists_run hw, fun r hr => by
    obtain ⟨-, t, ⟨u, h3, h4⟩, h2⟩ := qtbc_run hw hr
    exact ⟨t, decided_of hw (h2 t le_rfl), Or.inr ⟨_, le_rfl, u, h3, h4⟩⟩⟩

/-- **Atomic commitment** (p. 7), and the final configuration is an initial one: from some time on all
particles have declared, stand as at the start, and have colour `c3` iff some particle started with
`c1`, else `c2`. -/
theorem qtbc_commit (hw : CAdmits w) (hr : Adm binaryKind qtbc w r) :
    ∃ t, ∀ u ≥ t, DecidedAt binaryKind qtbc w (crun qtbc false w r u) ∧
      (crun qtbc false w r u).shape = w.init ∧
      ∀ i, (crun qtbc false w r u).colour i =
        if ∃ j, w.colour j = true then (3 : Fin 4) else (2 : Fin 4) := by
  obtain ⟨-, t, -, h2⟩ := qtbc_run hw hr
  exact ⟨t, fun u hu => ⟨decided_of hw (h2 u hu), funext fun i => (h2 u hu i).2.2,
    fun i => (h2 u hu i).2.1⟩⟩

theorem qtbc_timeBounded (hw : CAdmits w) : model_binary.timeBounded qtbc w := ⟨_, qtbc_bound hw⟩

theorem qtbc_time (hw : CAdmits w) : model_binary.time qtbc w ≤ 2 * w.n + 2 := by
  have h : ∃ b, CBound binaryKind qtbc w b := ⟨_, qtbc_bound hw⟩
  change (if h : ∃ b, CBound binaryKind qtbc w b then Nat.find h else 0) ≤ _
  rw [dite_eq_left h]
  exact Nat.find_min' h (qtbc_bound hw)

/-- **Theorem 10, upper bound, with the source's bounds at one algorithm**: on every admitted instance
(any number `n >= 2` of particles) QTBC solves the problem with four colours, no memory, and at most
`2 n + 2` epochs. -/
theorem qtbc_theorem10 : ∀ w, model_binary.admits qtbc w → model_binary.Solves qtbc w ∧
    model_binary.colours qtbc = 4 ∧ model_binary.bits qtbc w = 0 ∧
    model_binary.timeBounded qtbc w ∧ model_binary.time qtbc w ≤ 2 * model_binary.size w + 2 :=
  fun _ hw => ⟨qtbc_solves hw, rfl, rfl, qtbc_timeBounded hw, qtbc_time hw⟩

/-- One admitted instance; QTBC solves it and `constAlgo` fails on it. -/
theorem qtbc_sanity : model_binary.admits qtbc (lineWorld 2 0) ∧
    model_binary.Solves qtbc (lineWorld 2 0) ∧ ¬ model_binary.Solves constAlgo (lineWorld 2 0) :=
  ⟨lineWorld_admits 2 0 le_rfl, qtbc_solves (lineWorld_admits 2 0 le_rfl), constAlgo_fails 2⟩

/-- **Row `DiLuna2026Consensus_binary_0`** (Theorem 10, p. 13). -/
theorem obligation_DiLuna2026Consensus_binary_0_at_model :
    Claims.consensus_amoebots.obligation_DiLuna2026Consensus_binary_0
      model_binary model_binary_assumptions := by
  refine ⟨qtbc, 0, ⟨_, lineWorld_admits 2 0 le_rfl, trivial⟩, fun _ _ => le_refl 4, trivial,
    ⟨⟨2, fun w hw => ?_⟩, fun w hw => qtbc_timeBounded hw.1⟩, fun w hw => qtbc_solves hw.1⟩
  exact qtbc_time hw.1

/-- **Row `optimal_time_binary`**: `Theta(n)` epochs (Theorem 10, p. 13); the lower bound is
`obligation_lb_DiLuna2026Consensus_binary_1_at_model`. -/
theorem obligation_optimal_time_binary_at_model :
    Claims.consensus_amoebots.obligation_optimal_time_binary
      model_binary model_binary_assumptions :=
  ⟨obligation_DiLuna2026Consensus_binary_0_at_model, fun a hsol => by
    simpa using obligation_lb_DiLuna2026Consensus_binary_1_at_model a
      (fun w hw => hsol w hw trivial)⟩

end

end MobilityMatters.Survey.ConsensusAmoebots

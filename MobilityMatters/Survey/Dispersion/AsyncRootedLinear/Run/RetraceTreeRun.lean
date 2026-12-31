module

public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.Barrier
public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.RetraceTree
public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.RetraceTreeStart
public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.RetraceTreeNext

@[expose] public section

/-!
# Runs of `rootedRule`: the Retrace entries form one abstract Retrace walk (hub task 3615 split)

After the start phase, the settled agents' records `par`/`pAt`/`last`/`sib` are frozen once the
group is in Retrace mode (`stepSettled` reads mode-`0` groups only; `execute`, `withDec`,
`clearDec`, `clearScout`, `homeOnly` keep them). On the labels `S` of the homes (with the settling
order `τ`) they form an `RW.DfsTree`. The state `(owner label, mode, carry)` of the group at each
Retrace entry (a barrier entered with every member in mode `≠ 0`) starts at the last settled label
in mode `1`, and between consecutive Retrace entries the group executes exactly one `decideRet`
decision (kind `4` down or kind `5` up), i.e. one `RW.Next` step; a halt (kind `6`) is followed by
no barrier.

| source | Lean name | status |
|---|---|---|
| [Pattanayak2025OptimalAsync] Alg. 5/6, Thm 2 p. 19: the Retrace walk follows the DFS tree (hub task 3674) | `RW.retrace_tree` | PROVED here from subtasks `RT.start_tree` (Run/RetraceTreeStart.lean) and `RT.next_step` (Run/RetraceTreeNext.lean), both sorry-free at the 21 Dec build |
| (helper) least-label settled agent, records by label, group state | `RT.MinOwner`, `RT.minOwner_unique`, `RT.recL`, `RT.recL_lab`, `RT.gstate`, `RT.gstate_spec` | DEFINED / PROVED |

Proof (task 3674). No Retrace entry after `t0`: `S = ∅`. Otherwise let `u0` be the first one; `S` = the
labels of the agents of role `1`/`3` at `u0 + 1`, the records are theirs at `u0 + 1` (`RT.recL`), and
`st u` = (label of the least-label settled agent at the group's node at `u + 1`, mode, carry of a member)
(`RT.gstate`). A first entry is `u0` by minimality (`RT.start_tree`); consecutive entries have `u0 ≤ u`
(`RT.next_step`); the owner is unique as labels are injective.

Model: fair SSYNC atomic LCM (finding A1), co-located lights only.
-/

namespace MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run

open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.Dispersion.AsyncLinearTimeSpec
open MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Rule

/-- `o` is the settled agent of least label at the node of `i` at round `t` (helper). -/
def RT.MinOwner {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ)
    (i o : Fin k) : Prop :=
  (R.lt t o).mem.data.val = 1 ∧ R.pos t o = R.pos t i ∧
    ∀ j, (R.lt t j).mem.data.val = 1 → R.pos t j = R.pos t i → R.lab o ≤ R.lab j

theorem RT.minOwner_unique {n D k : ℕ} {R : ARun rootedDs rootedRule rootedInit n D k} {t : ℕ}
    {i o o' : Fin k} (h1 : RT.MinOwner R t i o) (h2 : RT.MinOwner R t i o') : o = o' :=
  R.hlab (le_antisymm (h1.2.2 o' h2.1 h2.2.1) (h2.2.2 o h1.1 h1.2.1))

open Classical in
/-- The register of the agent of label `ℓ` at round `t` (helper; `{}` for an unused label). -/
noncomputable def RT.recL {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t ℓ : ℕ) :
    Reg :=
  if h : ∃ i, R.lab i = ℓ then decode (R.lt t (Classical.choose h)).reg else {}

theorem RT.recL_lab {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ)
    (i : Fin k) : RT.recL R t (R.lab i) = decode (R.lt t i).reg := by
  have h : ∃ j, R.lab j = R.lab i := ⟨i, rfl⟩
  unfold RT.recL
  rw [dite_eq_left_of_eq_true (eq_true h), R.hlab (Classical.choose_spec h)]

open Classical in
/-- The state `(owner label, mode, carry)` of the group at the end of round `u` (helper). -/
noncomputable def RT.gstate {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (u : ℕ) :
    ℕ × ℕ × ℕ :=
  if h : ∃ io : Fin k × Fin k, IsMember R (u + 1) io.1 ∧ RT.MinOwner R (u + 1) io.1 io.2 then
    (R.lab (Classical.choose h).2, (decode (R.lt (u + 1) (Classical.choose h).1).reg).mode,
      (decode (R.lt (u + 1) (Classical.choose h).1).reg).carry)
  else (0, 0, 0)

theorem RT.gstate_spec {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (u : ℕ)
    (h : ∃ i o, IsMember R (u + 1) i ∧ RT.MinOwner R (u + 1) i o) :
    ∃ i o, IsMember R (u + 1) i ∧ RT.MinOwner R (u + 1) i o ∧
      RT.gstate R u = (R.lab o, (decode (R.lt (u + 1) i).reg).mode,
        (decode (R.lt (u + 1) i).reg).carry) := by
  obtain ⟨i, o, h1, h2⟩ := h
  have h' : ∃ io : Fin k × Fin k, IsMember R (u + 1) io.1 ∧ RT.MinOwner R (u + 1) io.1 io.2 :=
    ⟨(i, o), h1, h2⟩
  refine ⟨(Classical.choose h').1, (Classical.choose h').2, (Classical.choose_spec h').1,
    (Classical.choose_spec h').2, ?_⟩
  unfold RT.gstate
  rw [dite_eq_left_of_eq_true (eq_true h')]

/-- **The Retrace entries of `rootedRule` form one abstract Retrace walk** on a DFS tree of at
most `k` labels: the first Retrace entry after the start phase is at the label of largest visit
order in mode `1`, and consecutive Retrace entries are one `RW.Next` step apart. (A Retrace entry
at the end of round `u` is `¬ Barrier R u ∧ Barrier R (u + 1)` with every member in mode `≠ 0`,
written out because `RetraceEntry` lives in the importing file `Run/RetraceWalk.lean`.) -/
theorem RW.retrace_tree {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) {t0 : ℕ} (hinit : InitState R t0) :
    ∃ (S : Finset ℕ) (τ par pAt last sib : ℕ → ℕ) (st : ℕ → ℕ × ℕ × ℕ),
      S.card ≤ k ∧ RW.DfsTree S τ par pAt last sib ∧
      (∀ u, t0 ≤ u →
        (¬ Barrier R u ∧ Barrier R (u + 1) ∧
          ∀ i, IsMember R (u + 1) i → (decode (R.lt (u + 1) i).reg).mode ≠ 0) →
        (∀ w, t0 ≤ w → w < u → ¬ (¬ Barrier R w ∧ Barrier R (w + 1) ∧
          ∀ i, IsMember R (w + 1) i → (decode (R.lt (w + 1) i).reg).mode ≠ 0)) →
        (st u).1 ∈ S ∧ (∀ ℓ ∈ S, τ ℓ ≤ τ (st u).1) ∧ (st u).2.1 = 1) ∧
      ∀ u v, t0 ≤ u → u < v →
        (¬ Barrier R u ∧ Barrier R (u + 1) ∧
          ∀ i, IsMember R (u + 1) i → (decode (R.lt (u + 1) i).reg).mode ≠ 0) →
        (¬ Barrier R v ∧ Barrier R (v + 1) ∧
          ∀ i, IsMember R (v + 1) i → (decode (R.lt (v + 1) i).reg).mode ≠ 0) →
        (∀ w, u < w → w < v → ¬ (¬ Barrier R w ∧ Barrier R (w + 1) ∧
          ∀ i, IsMember R (w + 1) i → (decode (R.lt (w + 1) i).reg).mode ≠ 0)) →
        RW.Next S par pAt last sib (st u) (st v) := by
  classical
  by_cases hex : ∃ u, t0 ≤ u ∧ (¬ Barrier R u ∧ Barrier R (u + 1) ∧
      ∀ i, IsMember R (u + 1) i → (decode (R.lt (u + 1) i).reg).mode ≠ 0)
  · obtain ⟨u0, ⟨hu0, hE0⟩, hmin⟩ : ∃ u0, (t0 ≤ u0 ∧ (¬ Barrier R u0 ∧ Barrier R (u0 + 1) ∧
        ∀ i, IsMember R (u0 + 1) i → (decode (R.lt (u0 + 1) i).reg).mode ≠ 0)) ∧
        ∀ w, t0 ≤ w → (¬ Barrier R w ∧ Barrier R (w + 1) ∧
          ∀ i, IsMember R (w + 1) i → (decode (R.lt (w + 1) i).reg).mode ≠ 0) → u0 ≤ w :=
      ⟨Nat.find hex, Nat.find_spec hex, fun w h1 h2 => Nat.find_min' hex ⟨h1, h2⟩⟩
    have hfirst : ∀ w, t0 ≤ w → w < u0 → ¬ (¬ Barrier R w ∧ Barrier R (w + 1) ∧
        ∀ i, IsMember R (w + 1) i → (decode (R.lt (w + 1) i).reg).mode ≠ 0) :=
      fun w h1 h2 hE => absurd (hmin w h1 hE) (by omega)
    obtain ⟨τ, hT, hB⟩ := RT.start_tree R hroot hinit hu0 hE0 hfirst
      (fun ℓ => (RT.recL R (u0 + 1) ℓ).par) (fun ℓ => (RT.recL R (u0 + 1) ℓ).pAt)
      (fun ℓ => (RT.recL R (u0 + 1) ℓ).last) (fun ℓ => (RT.recL R (u0 + 1) ℓ).sib)
      (fun i => by rw [RT.recL_lab]) (fun i => by rw [RT.recL_lab])
      (fun i => by rw [RT.recL_lab]) (fun i => by rw [RT.recL_lab])
    refine ⟨_, τ, _, _, _, _, RT.gstate R, ?_, hT, ?_, ?_⟩
    · refine le_trans Finset.card_image_le (le_trans (Finset.card_filter_le _ _) ?_)
      rw [Finset.card_univ, Fintype.card_fin]
    · intro u hu hE hno
      obtain rfl : u = u0 := le_antisymm
        (by by_contra h; exact hno u0 hu0 (by omega) hE0) (hmin u hu hE)
      obtain ⟨i, hi⟩ := hE.2.1.1
      obtain ⟨-, o, ho, -⟩ := hB i hi
      obtain ⟨i', o', hi', ho', hst⟩ := RT.gstate_spec R u ⟨i, o, hi, ho⟩
      obtain ⟨hm, o'', ho'', hτ⟩ := hB i' hi'
      obtain rfl : o'' = o' := RT.minOwner_unique ho'' ho'
      rw [hst]
      dsimp only
      refine ⟨Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, Or.inl ho'.1⟩), fun ℓ hℓ => ?_, hm⟩
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hℓ
      exact hτ j (Finset.mem_filter.1 hj).2
    · intro u v hu huv hEu hEv hno
      have hu0u := hmin u hu hEu
      obtain ⟨i, hi⟩ := hEu.2.1.1
      obtain ⟨j, hj⟩ := hEv.2.1.1
      obtain ⟨o, o', ho, ho', -⟩ := RT.next_step R hroot hinit hu0 hE0 hfirst
        (fun ℓ => (RT.recL R (u0 + 1) ℓ).par) (fun ℓ => (RT.recL R (u0 + 1) ℓ).pAt)
        (fun ℓ => (RT.recL R (u0 + 1) ℓ).last) (fun ℓ => (RT.recL R (u0 + 1) ℓ).sib)
        (fun i => by rw [RT.recL_lab]) (fun i => by rw [RT.recL_lab])
        (fun i => by rw [RT.recL_lab]) (fun i => by rw [RT.recL_lab])
        hu0u huv hEu hEv hno i j hi hj
      obtain ⟨i1, o1, hi1, ho1, hst1⟩ := RT.gstate_spec R u ⟨i, o, hi, ho⟩
      obtain ⟨j1, o1', hj1, ho1', hst2⟩ := RT.gstate_spec R v ⟨j, o', hj, ho'⟩
      obtain ⟨p, p', hp, hp', hN⟩ := RT.next_step R hroot hinit hu0 hE0 hfirst
        (fun ℓ => (RT.recL R (u0 + 1) ℓ).par) (fun ℓ => (RT.recL R (u0 + 1) ℓ).pAt)
        (fun ℓ => (RT.recL R (u0 + 1) ℓ).last) (fun ℓ => (RT.recL R (u0 + 1) ℓ).sib)
        (fun i => by rw [RT.recL_lab]) (fun i => by rw [RT.recL_lab])
        (fun i => by rw [RT.recL_lab]) (fun i => by rw [RT.recL_lab])
        hu0u huv hEu hEv hno i1 j1 hi1 hj1
      obtain rfl : p = o1 := RT.minOwner_unique hp ho1
      obtain rfl : p' = o1' := RT.minOwner_unique hp' ho1'
      rw [hst1, hst2]
      exact hN
  · refine ⟨∅, id, id, id, id, id, fun _ => (0, 0, 0), by simp, ?_,
      fun u hu hE _ => (hex ⟨u, hu, hE⟩).elim, fun u v hu _ hEu _ _ => (hex ⟨u, hu, hEu⟩).elim⟩
    refine ⟨by simp, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp


end MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run

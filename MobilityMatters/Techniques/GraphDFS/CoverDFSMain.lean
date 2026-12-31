module

public import MobilityMatters.Techniques.GraphDFS.CoverDFSScan
public import MobilityMatters.Techniques.GraphDFS.CoverDFSTour

@[expose] public section

/-!
# The covering DFS: the abstract run ends dispersed within `12 k + 2` cycles (6 Nov 2026)

`main`: every abstract state of the run satisfies the structural invariant, and from some cycle
`J ≤ 12 k + 2` on, every agent is settled, every coverer has stopped, and the settled agents no
longer change (`Final`).  The scan takes at most `10 k + 1` cycles (`tour_start`), the tour at
most `2 k` more, and one more cycle stops the last coverers.
-/

namespace MobilityMatters.Survey.Dispersion.CoverAbs

open Classical

variable {n D k : ℕ} {C : Ctx n D k}

/-- The abstract run at cycle `0` is the initial state `init C`; it holds by definitional unfolding. -/
theorem run_zero : run C 0 = init C := rfl

/-- One more cycle of the abstract run applies `step C` to the state of the previous cycle: the run
at cycle `j + 1` is `step C (run C j)`.  `scan_run`, `tour_start` and `tinv_from` rewrite with it
to pass from one cycle to the next. -/
theorem run_succ (j : ℕ) : run C (j + 1) = step C (run C j) :=
  Function.iterate_succ_apply' _ _ _

/-- Running `i + j` cycles equals running `i` cycles and then iterating `step C` a further `j` times
from that state.  `main` rewrites with it to continue from the cycle where the tour starts. -/
theorem run_add (i j : ℕ) : run C (i + j) = (step C)^[j] (run C i) := by
  unfold run; rw [add_comm, Function.iterate_add_apply]

/-- **During the scan**, the DFS invariant holds and the number of cycles is the number of moves
plus the number of full batches. -/
theorem scan_run (hk : 2 ≤ k) :
    ∀ j, (∀ i ≤ j, (run C i).mode = .scan) → DInv C (run C j) ∧ (run C j).M + (run C j).fb = j := by
  intro j
  induction j with
  | zero => intro _; exact ⟨init_dinv hk, rfl⟩
  | succ j ih =>
    intro hall
    obtain ⟨hI, hc⟩ := ih (fun i hi => hall i (by omega))
    rcases hI.next with ⟨h1, h2⟩ | h1
    · rw [run_succ]; exact ⟨h1, by rw [h2, hc]⟩
    · exfalso
      have := hall (j + 1) le_rfl
      rw [run_succ] at this
      exact h1.mode this

/-- **The tour starts within `10 k + 1` cycles**, and the DFS invariant holds before. -/
theorem tour_start : ∃ i ≤ 10 * k + 1, TInv C (run C i) ∧ ∀ j < i, DInv C (run C j) := by
  by_cases hk : k = 1
  · exact ⟨0, Nat.zero_le _, init_tinv hk, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
  have hk2 : 2 ≤ k := by have := C.hk; omega
  have hex : ∃ i, (run C i).mode ≠ .scan := by
    by_contra hc
    push_neg at hc
    obtain ⟨hI, hcnt⟩ := scan_run hk2 (10 * k + 1) (fun i _ => hc i)
    have := hI.M_fb_le
    omega
  let i := Nat.find hex
  have hi : (run C i).mode ≠ .scan := Nat.find_spec hex
  have hbefore : ∀ j < i, (run C j).mode = .scan := fun j hj => by
    have := Nat.find_min hex hj
    push_neg at this
    exact this
  have hle : i ≤ 10 * k + 1 := by
    by_contra hc
    push_neg at hc
    obtain ⟨hI, hcnt⟩ := scan_run (C := C) hk2 (10 * k + 1) (fun j hj => hbefore j (by omega))
    have := hI.M_fb_le
    omega
  have hpos : 0 < i := by
    rcases Nat.eq_zero_or_pos i with h | h
    · exfalso
      apply hi
      rw [h, run_zero]
      show (if k = 1 then Mode.tdown else Mode.scan) = _
      rw [if_neg hk]
    · exact h
  have hD : ∀ j < i, DInv C (run C j) := fun j hj =>
    (scan_run hk2 j (fun i' hi' => hbefore i' (by omega))).1
  refine ⟨i, hle, ?_, hD⟩
  have hI := hD (i - 1) (by omega)
  have hrun : run C i = step C (run C (i - 1)) := by
    rw [← run_succ]; congr 1; omega
  rcases hI.next with ⟨h1, -⟩ | h1
  · exact absurd (hrun ▸ h1.mode) hi
  · rw [hrun]; exact h1

/-- The tour invariant, once it holds, holds forever. -/
theorem tinv_from {i : ℕ} (hT : TInv C (run C i)) : ∀ j, i ≤ j → TInv C (run C j) := by
  intro j hj
  induction j, hj using Nat.le_induction with
  | base => exact hT
  | succ j _ ih => rw [run_succ]; exact ih.step

/-- **The abstract run of the covering DFS**: every state satisfies the structural invariant,
and from some cycle `J ≤ 12 k + 2` on every state is final, with the same settled agents. -/
theorem main (C : Ctx n D k) :
    (∀ j, SInv C (run C j)) ∧
      ∃ J ≤ 12 * k + 2, ∀ j, J ≤ j → Final C (run C j) ∧ (run C j).home = (run C J).home := by
  obtain ⟨i, hi, hT, hD⟩ := tour_start (C := C)
  refine ⟨fun j => ?_, ?_⟩
  · rcases Nat.lt_or_ge j i with h | h
    · exact (hD j h).s
    · exact (tinv_from hT j h).s
  · have hti := hT.tiLe
    refine ⟨i + ((run C i).ti + 1), by omega, fun j hj => ?_⟩
    obtain ⟨m, rfl⟩ : ∃ m, j = i + m := ⟨j - i, by omega⟩
    have h1 := hT.reach m (by omega)
    rw [run_add, run_add]
    exact h1

end MobilityMatters.Survey.Dispersion.CoverAbs

module

public import MobilityMatters.Survey.Exploration.TreeLog.Tour

@[expose] public section

/-!
# Observation periods of the tour of a tree

The observation of a dart is (degree of its node, its port).  If shifting the tour by `h` keeps
every observation (`Per h`), then the shift commutes with reversing darts (`rev_shift`): the
true pairing of the shifted walk is the shifted true pairing, by `bal_return`.  Hence the shift
is a port-preserving automorphism (`Shift`), and (`per_cases`) either `h ≡ 0`, or `2h ≡ 0` and the
shift reverses the dart of some step.
-/

namespace MobilityMatters.Survey.Exploration.TreeLog

open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Survey.Exploration.ChooseNextTree
open MobilityMatters.Survey.Exploration.TreePolylog

variable {V : Type*} {D : ℕ} {G : PortGraph V D}

/-- The observation of a dart. -/
def obs (d : Dart G) : ℕ × ℕ := (G.degree d.1.1, d.1.2.val)

/-- The port entered by is read off the next observation. -/
theorem ar_val_eq (δ : Dart G) (i : ℕ) :
    (ar G δ (i + 1)).val = ((pd G δ (i + 1)).val + G.degree (nd G δ (i + 1)) - 1) %
      G.degree (nd G δ (i + 1)) := by
  have h1 := pd_succ δ i
  have h2 := ar_valid δ i
  set d := G.degree (nd G δ (i + 1))
  set a := (ar G δ (i + 1)).val
  rw [h1]
  by_cases ha : a + 1 < d
  · rw [Nat.mod_eq_of_lt ha, show a + 1 + d - 1 = a + d by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt h2]
  · have : a + 1 = d := by omega
    rw [this, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)]; omega

/-- Walking `i` steps from the dart reached after `h` steps is the same as walking `i + h` steps
from `δ`.  Used in `MobilityMatters.Survey.Exploration.TreeLog.Oracle`. -/
theorem wk_shift (δ : Dart G) (h i : ℕ) : wk G (wk G δ h) i = wk G δ (i + h) := by
  unfold wk; rw [Function.iterate_add_apply]

/-- The node after `i` steps from the `h`-shifted walk is the node after `i + h` steps from `δ`. -/
theorem nd_shift (δ : Dart G) (h i : ℕ) : nd G (wk G δ h) i = nd G δ (i + h) := by
  unfold nd; rw [wk_shift]

/-- The port taken at step `i` of the `h`-shifted walk is the port taken at step `i + h` from `δ`. -/
theorem pd_shift (δ : Dart G) (h i : ℕ) : pd G (wk G δ h) i = pd G δ (i + h) := by
  unfold pd; rw [wk_shift]

/-- The port entered by at step `k ≥ 1` of the `h`-shifted walk is that of step `k + h` from `δ`. -/
theorem ar_shift (δ : Dart G) (h k : ℕ) (hk : 1 ≤ k) : ar G (wk G δ h) k = ar G δ (k + h) := by
  unfold ar; rw [nd_shift, pd_shift, show k - 1 + h = k + h - 1 by omega]

section per

variable [Fintype V] [DecidableEq V] (s : V) (h0 : 0 < G.degree s)

/-- Shifting the tour by `h` keeps every observation. -/
def Per (h : ℕ) : Prop :=
  ∀ i, obs (wk G (dart0 s h0) i) = obs (wk G (dart0 s h0) (i + h))

variable {H : SimpleGraph V} (ht : H.IsTree)
  (compat : ∀ v w, H.Adj v w ↔ ∃ p : Fin D, p.val < G.degree v ∧ G.nbr v p = w)

/-- If shifting by `h` keeps every observation, the exit port at time `i + h` equals that at time `i`. -/
theorem per_pd {h : ℕ} (hP : Per s h0 h) (i : ℕ) :
    (pd G (dart0 s h0) (i + h)).val = (pd G (dart0 s h0) i).val :=
  (congrArg Prod.snd (hP i)).symm

/-- If shifting by `h` keeps every observation, the degree of the node at time `i + h` equals that at
time `i`. -/
theorem per_deg {h : ℕ} (hP : Per s h0 h) (i : ℕ) :
    G.degree (nd G (dart0 s h0) (i + h)) = G.degree (nd G (dart0 s h0) i) :=
  (congrArg Prod.fst (hP i)).symm

/-- If shifting by `h` keeps every observation, the port entered by at step `k + h` equals that at
step `k ≥ 1` (`ar_val_eq` with `per_pd` and `per_deg`). -/
theorem per_ar {h : ℕ} (hP : Per s h0 h) (k : ℕ) (hk : 1 ≤ k) :
    (ar G (dart0 s h0) (k + h)).val = (ar G (dart0 s h0) k).val := by
  obtain ⟨i, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
  have e1 := ar_val_eq (dart0 s h0) (i + h)
  have e2 := ar_val_eq (dart0 s h0) i
  rw [show i + h + 1 = i + 1 + h by omega] at e1
  rw [e1, e2, per_pd s h0 hP, per_deg s h0 hP]

include ht compat in
/-- **The shift commutes with reversal**, step by step. -/
theorem rev_shift {h : ℕ} (hP : Per s h0 h) (k : ℕ) (hk : 1 ≤ k) (hkL : k ≤ tourLen s h0) :
    revD (wk G (dart0 s h0) (k - 1 + h)) = wk G (dart0 s h0) (μT s h0 k - 1 + h) := by
  set δ := dart0 s h0
  set δ' := wk G δ h
  have hp := μT_pairing s h0 ht compat
  -- (V2) on the shifted walk
  have hv2 : ∀ k, 1 ≤ k → k < μT s h0 k →
      (pd G δ' (μT s h0 k - 1)).val = (ar G δ' k).val := by
    intro k hk _
    rw [pd_shift, ar_shift δ h k hk, per_pd s h0 hP, per_ar s h0 hP k hk]
    exact μT_v2 s h0 ht compat k hk
  -- for an opening step
  have hopen : ∀ k, 1 ≤ k → k ≤ tourLen s h0 → k < μT s h0 k →
      revD (wk G δ (k - 1 + h)) = wk G δ (μT s h0 k - 1 + h) := by
    intro k hk hkL hko
    have hbal := bal_inner s h0 ht compat k hk hkL hko
    have hret := bal_return δ' (μT s h0) hv2 (k + 1) (μT s h0 k) hbal (by omega)
    rw [Nat.add_sub_cancel] at hret
    have hvk := hv2 k hk hko
    rw [← wk_shift, ← wk_shift]
    apply Subtype.ext
    show (G.nbr (nd G δ' (k - 1)) (pd G δ' (k - 1)), G.rev (nd G δ' (k - 1)) (pd G δ' (k - 1))) =
      (nd G δ' (μT s h0 k - 1), pd G δ' (μT s h0 k - 1))
    have hk1 : k - 1 + 1 = k := by omega
    have hn := nd_succ δ' (k - 1)
    rw [hk1] at hn
    refine Prod.ext (by rw [hret, hn]) (Fin.ext ?_)
    rw [hvk]
    show (G.rev (nd G δ' (k - 1)) (pd G δ' (k - 1))).val = (ar G δ' k).val
    unfold ar; rfl
  rcases Nat.lt_or_gt_of_ne (hp.ne k hk hkL) with hlt | hgt
  · -- a closing step: reverse the opening one
    have hμ := μT_le s h0 ht compat k
    have hinv := hp.invol k hk hkL
    have := hopen (μT s h0 k) hμ.1 hμ.2 (by rw [hinv]; omega)
    rw [hinv] at this
    rw [← this, revD_revD]
  · exact hopen k hk hkL hgt

end per

end MobilityMatters.Survey.Exploration.TreeLog

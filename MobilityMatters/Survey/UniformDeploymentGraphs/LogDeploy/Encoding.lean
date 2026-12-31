module

public import MobilityMatters.Survey.UniformDeploymentGraphs.LogDeploy.Defs

@[expose] public section

/-!
# `LogDeploy`: the numbering of the states is faithful, and the memory is `O(log n)` bits

On bounded abstract states the numbering `ofA`/`toA` is a bijection onto its image, the initial
state, the halting test and the step of `logDeploy` are those of `astep`, and the number of
states is `84 (n+1)^8`, so the memory (states and messages) is at most `9 ⌊log₂ n⌋ + 25` bits.
-/

namespace MobilityMatters.Survey.UniformDeploymentGraphs.LogDeploy

open MobilityMatters.Assemble.UniformDeploymentAsync

theorem cap_val {n x : ℕ} (h : x ≤ n) : (cap n x).val = x := by
  simp [cap, Nat.min_eq_left h]

theorem toA_ofA {n : ℕ} {x : AS} (hx : Bounded n x) : toA (ofA n x) = x := by
  obtain ⟨ph, j, ⟨s, a, f, seg, ⟨o1, o2⟩, ⟨n1, n2⟩, i, m⟩⟩ := x
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hx
  simp only at h1 h2 h3 h4 h5 h6 h7 h8 h9
  simp [toA, ofA, cap, Nat.min_eq_left h1, Nat.min_eq_left h2, Nat.min_eq_left h3,
    Nat.min_eq_left h4, Nat.min_eq_left h5, Nat.min_eq_left h6, Nat.min_eq_left h7,
    Nat.min_eq_left h8, Nat.min_eq_left h9]

theorem bounded_init (n : ℕ) : Bounded n AS.init := by
  simp [Bounded, AS.init, LapRec.fresh]

theorem logDeploy_init_eq (n k : ℕ) :
    toA ((Fintype.equivFin (LS n)).symm (logDeploy.init n k)) = AS.init := by
  simp only [logDeploy, Equiv.symm_apply_apply]
  exact toA_ofA (bounded_init n)

theorem logDeploy_halted_eq (n k : ℕ) (x : AS) (hx : Bounded n x) :
    logDeploy.halted n k (Fintype.equivFin (LS n) (ofA n x)) = decide (x.ph = .halt) := by
  simp only [logDeploy, Equiv.symm_apply_apply]
  rw [toA_ofA hx]

theorem logDeploy_step_eq (n k : ℕ) (x : AS) (hx : Bounded n x)
    (v : AView (Fin (logDeploy.msgs n k))) :
    logDeploy.step n k (Fintype.equivFin (LS n) (ofA n x)) v =
      (Fintype.equivFin (LS n)
          (ofA n (astep n k x ⟨v.token, v.occupied, v.inbox.map Fin.val⟩).1),
        (astep n k x ⟨v.token, v.occupied, v.inbox.map Fin.val⟩).2.1.map (cap n),
        (astep n k x ⟨v.token, v.occupied, v.inbox.map Fin.val⟩).2.2) := by
  simp only [logDeploy, Equiv.symm_apply_apply]
  rw [toA_ofA hx]

theorem logDeploy_step_toA (n k : ℕ) (x : AS) (hx : Bounded n x)
    (v : AView (Fin (logDeploy.msgs n k)))
    (hout : Bounded n (astep n k x ⟨v.token, v.occupied, v.inbox.map Fin.val⟩).1) :
    toA ((Fintype.equivFin (LS n)).symm
        (logDeploy.step n k (Fintype.equivFin (LS n) (ofA n x)) v).1) =
      (astep n k x ⟨v.token, v.occupied, v.inbox.map Fin.val⟩).1 := by
  rw [logDeploy_step_eq n k x hx v]
  simp only [Equiv.symm_apply_apply]
  exact toA_ofA hout

theorem logDeploy_step_msg_val (n k : ℕ) (x : AS) (hx : Bounded n x)
    (v : AView (Fin (logDeploy.msgs n k))) (m : ℕ)
    (hm : (astep n k x ⟨v.token, v.occupied, v.inbox.map Fin.val⟩).2.1 = some m) (hmn : m ≤ n) :
    ∃ b : Fin (logDeploy.msgs n k),
      (logDeploy.step n k (Fintype.equivFin (LS n) (ofA n x)) v).2.1 = some b ∧
        b.val = m := by
  rw [logDeploy_step_eq n k x hx v]
  simp only [hm, Option.map_some]
  exact ⟨cap n m, rfl, cap_val hmn⟩

theorem card_phase : Fintype.card Phase = 7 := by decide

theorem card_LS (n : ℕ) : Fintype.card (LS n) = 84 * (n + 1) ^ 8 := by
  simp only [LS, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, card_phase]
  ring

theorem logDeploy_bits_le {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    Nat.clog 2 (logDeploy.states n k) + Nat.clog 2 (logDeploy.msgs n k) ≤
      9 * Nat.log2 n + 25 := by
  have hlt : n + 1 ≤ 2 ^ (Nat.log2 n + 1) := by
    have := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) n
    rw [← Nat.log2_eq_log_two] at this
    omega
  have h1 : Nat.clog 2 (n + 1) ≤ Nat.log2 n + 1 := Nat.clog_le_of_le_pow hlt
  have h2 : Nat.clog 2 (84 * (n + 1) ^ 8) ≤ 7 + 8 * (Nat.log2 n + 1) := by
    apply Nat.clog_le_of_le_pow
    calc 84 * (n + 1) ^ 8 ≤ 2 ^ 7 * (2 ^ (Nat.log2 n + 1)) ^ 8 :=
          Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_left hlt 8)
      _ = 2 ^ (7 + 8 * (Nat.log2 n + 1)) := by rw [← pow_mul, ← pow_add, Nat.mul_comm 8]
  have e1 : logDeploy.states n k = 84 * (n + 1) ^ 8 := card_LS n
  have e2 : logDeploy.msgs n k = n + 1 := rfl
  rw [e1, e2]
  omega

end MobilityMatters.Survey.UniformDeploymentGraphs.LogDeploy

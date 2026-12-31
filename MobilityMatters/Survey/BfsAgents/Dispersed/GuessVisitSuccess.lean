module

public import MobilityMatters.Survey.BfsAgents.Dispersed.GuessVisitDefs
public import MobilityMatters.Survey.BfsAgents.Dispersed.GuessVisitSuccessOk
public import MobilityMatters.Survey.BfsAgents.Dispersed.GuessVisitSuccessMeet
public import MobilityMatters.Survey.BfsAgents.Dispersed.GuessVisitSuccessCast
public import MobilityMatters.Survey.BfsAgents.Dispersed.GuessVisitSuccessAll
public import Mathlib.Data.Fintype.Card

@[expose] public section

/-!
# bfs-agents / dispersed: a success decision sees the whole graph (GuessVisitSuccess.lean, gv_success_of) (subtask of hub task 3073)

Proves `GvSuccess` from `GvStamp`: the convergecast of `gvProg` is sound, so a done, closed root below the caps has counted every agent exactly.

| source | Lean name | status |
|---|---|---|
| convergecast soundness (S2-S3) | `gv_success_of` | PROVED |

Assembled from the pieces of hub task 3175: `gvSucc_ok` (GuessVisitSuccessOk.lean, #3183),
`gvSucc_meet` (GuessVisitSuccessMeet.lean, #3184, Alg. 1 in `S2`), `gvSucc_cast`
(GuessVisitSuccessCast.lean, #3185, the convergecast of `S3`) and `gvSucc_all`
(GuessVisitSuccessAll.lean, #3186, connectivity and distinct labels); helpers `gvSucc_dm`
(the start of `S4` is offset `E3` of phase `ph`) and `gvSucc_sums` (the start is a bijection).
-/

namespace MobilityMatters.Survey.BfsAgents.DispersedAbs

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents

/-- The start of `S4` of phase `ph` reads phase `ph`, offset `E3`. -/
theorem gvSucc_dm {L B : ℕ} (hfit : gvFit L B) (ph : ℕ) :
    (ph * gvPhi B + gvE3 L B) / gvPhi B = ph ∧
      (ph * gvPhi B + gvE3 L B) % gvPhi B = gvE3 L B := by
  have h3 : gvE3 L B < gvPhi B := by
    have : gvE3 L B ≤ gvE5 L B := by unfold gvE5 gvE4; omega
    exact lt_of_le_of_lt this hfit
  have hΦ : 0 < gvPhi B := lt_of_le_of_lt (Nat.zero_le _) h3
  constructor
  · rw [Nat.add_comm, Nat.add_mul_div_right _ _ hΦ, Nat.div_eq_of_lt h3, Nat.zero_add]
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h3]

/-- On an admitted instance the start is a bijection: counts, degree sums and the largest degree
over agents are those over nodes. -/
theorem gvSucc_sums {w : GraphAgentInstance} (hw : Admitted w) :
    (Finset.univ : Finset (Fin w.team)).card = w.n ∧
      ∑ i : Fin w.team, w.G.degree (w.start i) = ∑ v : Fin w.n, w.G.degree v ∧
      Finset.univ.sup (fun i : Fin w.team => w.G.degree (w.start i)) = maxDeg w := by
  obtain ⟨⟨-, -, -, -, hinj, -, -⟩, hteam⟩ := hw
  have hb : Function.Bijective w.start :=
    (Fintype.bijective_iff_injective_and_card _).2 ⟨hinj, by simp [hteam]⟩
  refine ⟨by simp [hteam], hb.sum_comp (fun v => w.G.degree v), ?_⟩
  unfold maxDeg
  apply le_antisymm
  · exact Finset.sup_le fun i _ =>
      Finset.le_sup (f := fun v => w.G.degree v) (Finset.mem_univ (w.start i))
  · refine Finset.sup_le fun v _ => ?_
    obtain ⟨i, rfl⟩ := hb.2 v
    exact Finset.le_sup (f := fun i : Fin w.team => w.G.degree (w.start i)) (Finset.mem_univ i)

/-- The convergecast is sound: success sees every agent. -/
theorem gv_success_of (hS : GvStamp) : GvSuccess := by
  intro w hw L B hL hfit ph hph r _ _ hfst hpar hdone haopen hcnt hsdeg
  obtain ⟨hq, hm⟩ := gvSucc_dm hfit ph
  have hO : ∀ (k : ℕ) (i : Fin w.team), k % gvPhi B ≤ gvE3 L B →
      (gvSt w L B k i).fst = k / gvPhi B + 1 → (gvSt w L B k i).ok = false :=
    fun k i => gvSucc_ok w L B hL hfit k i
  have hE5 : (ph * gvPhi B + gvE3 L B) % gvPhi B ≤ gvE5 L B := by
    rw [hm]; unfold gvE5 gvE4; omega
  have hEP : (ph * gvPhi B + gvE3 L B) / gvPhi B < gvP B := by rw [hq]; exact hph
  obtain ⟨U, hrU, hUf, hcl, hc, hsd, hmd, hml, hop⟩ :=
    gvSucc_cast hS w hw L B hL hfit ph hph hO r hfst hdone
  have hlo := hop haopen
  have hUu : U = Finset.univ := by
    refine gvSucc_all hS w hw L B hL hfit ph hph r hfst hpar U hrU
      (fun i hi => ⟨(hUf i hi).1, (hUf i hi).2.1⟩) hcl ?_
    intro i hi p j hp hj
    have h := (gvSucc_meet hS w hw L B hL hfit ph hph hO i (hUf i hi).1 (hlo i hi)).2 p j hp hj
    exact ⟨h.2.1, h.2.2⟩
  subst hUu
  have hroot := hS w hw L B hL hfit (ph * gvPhi B + gvE3 L B) r hEP hE5 (by rw [hq]; exact hfst)
  have hfid : (gvSt w L B (ph * gvPhi B + gvE3 L B) r).fid = w.labels r ∧
      (gvSt w L B (ph * gvPhi B + gvE3 L B) r).dep = 0 := by
    rcases hroot.2 with ⟨-, h1, h2⟩ | ⟨p, j, hp, -⟩
    · exact ⟨h1, h2⟩
    · rw [hpar] at hp; cases hp
  clear hroot
  obtain ⟨hs1, hs2, hs3⟩ := gvSucc_sums hw
  refine ⟨fun i => ⟨?_, (hUf i (Finset.mem_univ i)).1, ?_, ?_, ?_⟩, ?_, ?_, ?_, hml⟩
  · exact (hS w hw L B hL hfit _ i hEP hE5 (by rw [hq]; exact (hUf i (Finset.mem_univ i)).1)).1
  · rw [(hUf i (Finset.mem_univ i)).2.1, hfid.1]
  · have h := (hUf i (Finset.mem_univ i)).2.2
    rw [hfid.2, Nat.zero_add] at h
    exact h
  · exact hO _ i (by rw [hm]) (by rw [hq]; exact (hUf i (Finset.mem_univ i)).1)
  · rw [hc, hs1] at hcnt ⊢
    omega
  · rw [hsd, hs2] at hsdeg ⊢
    generalize B * B = M at hsdeg ⊢
    omega
  · rw [hmd, hs3]

end MobilityMatters.Survey.BfsAgents.DispersedAbs

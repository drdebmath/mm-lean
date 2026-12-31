module

public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.Barrier
public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.RetraceFreeze

@[expose] public section

/-!
# Runs of `rootedRule`: home geometry of the frozen records after the first Retrace entry (piece of hub task 3704)

Every agent of role `1` or `3` at `u0 + 1` has a node `home a`: settled agents stand at it from
`u0 + 1` on, homes are distinct, and parent records connect homes by valid ports.

| source | Lean name | status |
|---|---|---|
| [Pattanayak2025OptimalAsync] Alg. 5/6, Thm 2 p. 19, for `rootedRule` | `RT.homes` | PROVED (hub task 4040): the homes of the traversal certificate `TC.Cert` at `u0 + 1` (`FZ.cert_from`); they are kept on role-`1`/`3` agents along the certificate chain `TC.cert_succ` / `TC.nextHome` (`TC.tree_keep`, roles kept by `RT.freeze`), so I1 of `TC.OwnTree` places settled agents; injectivity from `TC.HomesOk`; parents from I3 and `TC.ParPortOk` |
| (helpers) one move through a port below `D`; the certificate chain with kept homes | `RH.mvP_eq`, `RH.chain` | PROVED |

Model: fair SSYNC atomic LCM (finding A1), co-located lights only.
-/

namespace MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run

open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.Dispersion.AsyncLinearTimeSpec
open MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Rule

/-- One move through a port `q < D` is the neighbour through `q`. -/
theorem RH.mvP_eq {n D : ℕ} (G : MobilityMatters.Graphs.AgentsRound.PortGraph (Fin n) D)
    (v : Fin n) {q : ℕ} (h : q < D) : TC.mvP G v q = G.nbr v ⟨q, h⟩ := by
  simp only [TC.mvP, toAct, dite_eq_left h, stepTo]

/-- **The certificate chain keeps owner homes.** From a certificate at round `s ≥ t0`, if every agent
of role `1`/`3` at `s` keeps role `1`/`3` later, then at every round `s + m` there is a certificate
whose homes agree with those at `s` on these agents. -/
theorem RH.chain {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) {t0 : ℕ} (hinit : InitState R t0) {s : ℕ}
    (hs : t0 ≤ s) {H : Fin k → Fin n} {Dd : Fin k → ℕ} (hc : TC.Cert R s H Dd)
    (hall : ∀ x, s ≤ x → ∀ c, ((R.lt s c).mem.data.val = 1 ∨ (R.lt s c).mem.data.val = 3) →
      ((R.lt x c).mem.data.val = 1 ∨ (R.lt x c).mem.data.val = 3)) :
    ∀ m, ∃ H' : Fin k → Fin n, ∃ Dd' : Fin k → ℕ, TC.Cert R (s + m) H' Dd' ∧
      ∀ c, ((R.lt s c).mem.data.val = 1 ∨ (R.lt s c).mem.data.val = 3) → H' c = H c := by
  intro m
  induction m with
  | zero => exact ⟨H, Dd, hc, fun _ _ => rfl⟩
  | succ m ih =>
    obtain ⟨H', Dd', hc', hk⟩ := ih
    have hsm : s ≤ s + m := Nat.le_add_right s m
    have htm : t0 ≤ s + m := Nat.le_trans hs hsm
    refine ⟨TC.nextHome R (s + m + 1) H', TC.nextDisc R (s + m) Dd',
      TC.cert_succ R hroot hinit htm hc', fun c hc13 => ?_⟩
    have h13 := hall (s + m) hsm c hc13
    have hkeep := (TC.tree_keep R hroot hinit htm hc' c
      (TC.ts_tree_of_owner R (s + m) c h13)).2.2.2.2.2.2.1
    rw [hkeep, hk c hc13]

/-- **Home geometry of the frozen records.** After the first Retrace entry `u0`, every agent with a
home (role `1` or `3` at `u0 + 1`) has a node `home a`: a settled agent stands at its home on every
round from `u0 + 1` on, homes are distinct, and an agent with a parent record (`par > 0`) has a
parent `b` with a home, `R.lab b + 1 = par`, whose home leads to it through port `pAt` and which it
leads to through port `pPort`. -/
theorem RT.homes {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) {t0 : ℕ} (hinit : InitState R t0) {u0 : ℕ}
    (hu0 : t0 ≤ u0)
    (hE0 : ¬ Barrier R u0 ∧ Barrier R (u0 + 1) ∧
      ∀ i, IsMember R (u0 + 1) i → (decode (R.lt (u0 + 1) i).reg).mode ≠ 0) :
    ∃ home : Fin k → Fin n,
      (∀ x, u0 + 1 ≤ x → ∀ a, (R.lt x a).mem.data.val = 1 → R.pos x a = home a) ∧
      (∀ a b, ((R.lt (u0 + 1) a).mem.data.val = 1 ∨ (R.lt (u0 + 1) a).mem.data.val = 3) →
        ((R.lt (u0 + 1) b).mem.data.val = 1 ∨ (R.lt (u0 + 1) b).mem.data.val = 3) →
        home a = home b → a = b) ∧
      (∀ a, ((R.lt (u0 + 1) a).mem.data.val = 1 ∨ (R.lt (u0 + 1) a).mem.data.val = 3) →
        0 < (decode (R.lt (u0 + 1) a).reg).par →
        ∃ b, ((R.lt (u0 + 1) b).mem.data.val = 1 ∨ (R.lt (u0 + 1) b).mem.data.val = 3) ∧
          R.lab b + 1 = (decode (R.lt (u0 + 1) a).reg).par ∧
          (∃ h : (decode (R.lt (u0 + 1) a).reg).pAt < D,
            R.G.nbr (home b) ⟨(decode (R.lt (u0 + 1) a).reg).pAt, h⟩ = home a) ∧
          (∃ h : (decode (R.lt (u0 + 1) a).reg).pPort < D,
            R.G.nbr (home a) ⟨(decode (R.lt (u0 + 1) a).reg).pPort, h⟩ = home b)) := by
  obtain ⟨H, Dd, hc⟩ := FZ.cert_from R hroot hinit (u0 + 1) (by omega)
  have hfr := RT.freeze R hroot hinit hu0 hE0
  have hchain := RH.chain R hroot hinit (s := u0 + 1) (by omega) hc
    (fun x hx c h => ((hfr x hx c).2.2.2.2.2.1).mpr h)
  refine ⟨H, ?_, ?_, ?_⟩
  · intro x hx a ha
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hx
    have h13 := ((hfr _ hx a).2.2.2.2.2.1).mp (Or.inl ha)
    obtain ⟨H', Dd', hc', hk⟩ := hchain m
    exact (hc'.tree.1 a ha).trans (hk a h13)
  · intro a b ha hb hab
    exact hc.homes.1 a b (TC.ts_tree_of_owner R _ a ha) (TC.ts_tree_of_owner R _ b hb) hab
  · intro a ha hp
    have hTa := TC.ts_tree_of_owner R _ a ha
    obtain ⟨b, hlb, hrb, h1, h2⟩ := hc.tree.2.2.1 a hTa hp
    obtain ⟨hq, -, hpp⟩ := hc.port a b hTa hp hlb
    have hq2 : (decode (R.lt (u0 + 1) a).reg).pPort < D := by
      rw [hpp]; exact Fin.isLt _
    refine ⟨b, hrb, hlb, ⟨hq, ?_⟩, ⟨hq2, ?_⟩⟩
    · rw [h1]; exact (RH.mvP_eq R.G _ hq).symm
    · rw [h2]; exact (RH.mvP_eq R.G _ hq2).symm

end MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run

module

public import MobilityMatters.Survey.LeaderElectionAgents.Program.Linear.Flood

@[expose] public section

/-!
# A self-check as a stopping rule of the clock, not used (hub task 445)

Pure lemmas of hub task 445 for the rows of [Chand2026MDS] and
[Kshemkalyani2025NearLinear]; **our own algorithm, not the printed one of either source**.  The
clock of an agent has to stop, or its register grows for ever.  **This stopping rule is not the one of
`Linear.rule`**, which compares the clock with the largest label heard (`Defs.lean`); no file uses this
one, it is kept as an alternative.  In it, an agent stops after a block in which `m` rounds of checks
raised no alarm.  `U r v` stands for: the node `v` holds an agent that raised no
alarm in the first `r` rounds of checks; such an agent met an agent of the same kind (for `r - 1`) at
every neighbour, and has a label below `m`.  If the graph had more than `m` nodes, more than `m`
agents with distinct labels below `m` would be within distance `m`.  So nobody stops before `n ≤ m`.
No survey row is proved here.

| source | Lean name | status |
|---|---|---|
| a quiet agent has quiet agents within distance `m` | `quiet_ball` | PROVED |
| own algorithm (hub task 445): after a quiet check of radius `m`, the graph has at most `m` nodes | `card_le_of_quiet` | PROVED |
-/

namespace MobilityMatters.Survey.LeaderElectionAgents.Linear

variable {V : Type*}

/-- Quiet for `r` rounds of checks means quiet neighbours for `r - 1`, hence a quiet ball. -/
theorem quiet_ball {G : SimpleGraph V} (hc : G.Connected) (U : ℕ → V → Prop)
    (hnb : ∀ r v w, U (r + 1) v → G.Adj v w → U r w) (x : V) :
    ∀ (d r : ℕ) (v : V), G.dist x v = d → U (r + d) x → U r v := by
  intro d r v hd hx
  obtain ⟨u, hu1, hu2, hu3⟩ := exists_geodesic hc x d v hd
  have hz : u 0 = x := ((hc.dist_eq_zero_iff).1 (hu2 0 (Nat.zero_le _))).symm
  have key : ∀ i ≤ d, U (r + (d - i)) (u i) := by
    intro i
    induction i with
    | zero => exact fun _ => by rw [hz]; exact hx
    | succ i ih =>
      intro hi
      refine hnb _ _ _ ?_ (hu3 i (by omega))
      have := ih (by omega)
      rwa [show r + (d - i) = r + (d - (i + 1)) + 1 by omega] at this
  have h := key d le_rfl
  rwa [Nat.sub_self, Nat.add_zero, hu1] at h

/-- **After a quiet check of radius `m` the graph has at most `m` nodes**, if quiet nodes carry
distinct labels below `m`. -/
theorem card_le_of_quiet [Fintype V] {G : SimpleGraph V} (hc : G.Connected) (U : ℕ → V → Prop)
    (hmono : ∀ r v, U (r + 1) v → U r v) (hnb : ∀ r v w, U (r + 1) v → G.Adj v w → U r w)
    (lab : V → ℕ) (m : ℕ) (hlt : ∀ v, U 0 v → lab v < m)
    (hinj : ∀ v w, U 0 v → U 0 w → lab v = lab w → v = w) (x : V) (hx : U m x) :
    Fintype.card V ≤ m := by
  classical
  have hdown : ∀ d r, U (r + d) x → U r x := by
    intro d
    induction d with
    | zero => exact fun r h => h
    | succ d ih => exact fun r h => ih r (hmono _ _ h)
  have hball : ∀ v, G.dist x v ≤ m → U 0 v := by
    intro v hv
    refine quiet_ball hc U hnb x _ 0 v rfl (hdown (m - G.dist x v) _ ?_)
    rwa [show 0 + G.dist x v + (m - G.dist x v) = m by omega]
  by_cases hall : ∀ v, G.dist x v ≤ m
  · have h := Finset.card_le_card_of_injOn (s := (Finset.univ : Finset V)) (t := Finset.range m) lab
      (fun v _ => Finset.mem_coe.2 (Finset.mem_range.2 (hlt v (hball v (hall v)))))
      (fun v _ w _ e => hinj v w (hball v (hall v)) (hball w (hall w)) e)
    rwa [Finset.card_univ, Finset.card_range] at h
  · exfalso
    obtain ⟨v, hv⟩ := not_forall.1 hall
    obtain ⟨u, -, hu2, -⟩ := exists_geodesic hc x _ v rfl
    have hq : ∀ i ≤ m, U 0 (u i) := fun i hi => hball _ (by rw [hu2 i (by omega)]; exact hi)
    have h := Finset.card_le_card_of_injOn (s := Finset.range (m + 1)) (t := Finset.range m)
      (fun i => lab (u i))
      (fun i hi => Finset.mem_coe.2 (Finset.mem_range.2 (hlt _ (hq i (by
        have := Finset.mem_range.1 (Finset.mem_coe.1 hi); omega)))))
      (fun i hi j hj e => by
        have hi' := Finset.mem_range.1 (Finset.mem_coe.1 hi)
        have hj' := Finset.mem_range.1 (Finset.mem_coe.1 hj)
        have e' := hinj _ _ (hq i (by omega)) (hq j (by omega)) e
        rw [← hu2 i (by omega), ← hu2 j (by omega), e'])
    rw [Finset.card_range, Finset.card_range] at h
    omega

end MobilityMatters.Survey.LeaderElectionAgents.Linear

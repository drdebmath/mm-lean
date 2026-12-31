module

public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.Barrier
public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.RetraceTree
public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.TraversalCertificate
public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.ChildOrd

@[expose] public section

/-!
# Runs of `rootedRule`: the DFS tree at the first Retrace entry (hub task 3674 split)

The first Retrace entry follows a forward decision with `mode' = 1` (`decideDfs` kind `2`, at most
one unsettled member), which settles the last unsettled agent: the owner at the new node has the
largest visit order and `last = 0`. The records written at forward decisions (`par := o.lab + 1`,
`pAt := p`, `sib := o.r.last`, owner `last := p + 1`, ports distinct as `ptr` increases) form a DFS tree.

| source | Lean name | status |
|---|---|---|
| [Pattanayak2025OptimalAsync] Alg. 5/6, Thm 2 p. 19, for `rootedRule` | `RT.start_tree` | PROVED as a projection of `TC.first_ret` (`Run/ChildOrd.lean`, subtask #4004, done), with `τ := disc` |

Proof (task 3703, ruling of 16 Dec). `TC.first_ret` gives at `u0 + 1` the traversal certificate
`TC.Cert`, the child order `TC.ChildOrd`, mode `1` for every member and a settled agent at the group's
node with the largest stamp. At a barrier no member is in stage `DEC`, so the tree agents are exactly
the agents of role `1`/`3`. Parent earlier: `OwnTree` I3 and `DiscOk`; `(par, pAt)` unique:
I3 and `HomesOk` (homes injective); clauses 1, 4-7 of `RW.DfsTree`: `TC.ChildOrd`; the settled agent at
the node is unique (I1 and `HomesOk`), so it has the least label.

Model: fair SSYNC atomic LCM (finding A1), co-located lights only.
-/

namespace MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run

open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.Dispersion.AsyncLinearTimeSpec
open MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Rule

/-- **The DFS tree at the first Retrace entry.** At the first Retrace entry `u0` after the start
phase, the records `par`/`pAt`/`last`/`sib` (at `u0 + 1`) of the agents with a home (role `1` or
`3`) form an `RW.DfsTree` for some visit order `τ`; every member is in mode `1`, and the settled
agent of least label at the group's node exists and has the largest visit order. -/
theorem RT.start_tree {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) {t0 : ℕ} (hinit : InitState R t0) {u0 : ℕ}
    (hu0 : t0 ≤ u0)
    (hE0 : ¬ Barrier R u0 ∧ Barrier R (u0 + 1) ∧
      ∀ i, IsMember R (u0 + 1) i → (decode (R.lt (u0 + 1) i).reg).mode ≠ 0)
    (hfirst : ∀ w, t0 ≤ w → w < u0 → ¬ (¬ Barrier R w ∧ Barrier R (w + 1) ∧
      ∀ i, IsMember R (w + 1) i → (decode (R.lt (w + 1) i).reg).mode ≠ 0))
    (par pAt last sib : ℕ → ℕ)
    (hpar : ∀ i, par (R.lab i) = (decode (R.lt (u0 + 1) i).reg).par)
    (hpAt : ∀ i, pAt (R.lab i) = (decode (R.lt (u0 + 1) i).reg).pAt)
    (hlast : ∀ i, last (R.lab i) = (decode (R.lt (u0 + 1) i).reg).last)
    (hsib : ∀ i, sib (R.lab i) = (decode (R.lt (u0 + 1) i).reg).sib) :
    ∃ τ : ℕ → ℕ,
      RW.DfsTree ((Finset.univ.filter (fun i => (R.lt (u0 + 1) i).mem.data.val = 1 ∨
        (R.lt (u0 + 1) i).mem.data.val = 3)).image R.lab) τ par pAt last sib ∧
      ∀ i, IsMember R (u0 + 1) i → (decode (R.lt (u0 + 1) i).reg).mode = 1 ∧
        ∃ o, ((R.lt (u0 + 1) o).mem.data.val = 1 ∧ R.pos (u0 + 1) o = R.pos (u0 + 1) i ∧
          ∀ j, (R.lt (u0 + 1) j).mem.data.val = 1 → R.pos (u0 + 1) j = R.pos (u0 + 1) i →
            R.lab o ≤ R.lab j) ∧
        ∀ j, ((R.lt (u0 + 1) j).mem.data.val = 1 ∨ (R.lt (u0 + 1) j).mem.data.val = 3) →
          τ (R.lab j) ≤ τ (R.lab o) := by
  classical
  obtain ⟨home, disc, hC, hO, hF⟩ := TC.first_ret R hroot hinit hu0 hE0 hfirst
  obtain ⟨hO1, hO2, hO3, hO4, hO5, -⟩ := hO
  have hbar := hE0.2.1
  have hTA : ∀ c, TC.Own R (u0 + 1) c → TC.TreeAg R (u0 + 1) c := by
    intro c hc
    rcases hc with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  have hAT : ∀ c, TC.TreeAg R (u0 + 1) c → TC.Own R (u0 + 1) c := by
    intro c hc
    rcases hc with h | h | ⟨hm, hs, -⟩
    · exact Or.inl h
    · exact Or.inr h
    · have := (hbar.2 c c hm hm).2
      omega
  let τ : ℕ → ℕ := fun ℓ => if h : ∃ a, R.lab a = ℓ then disc h.choose else 0
  have hτ : ∀ a, τ (R.lab a) = disc a := by
    intro a
    have h : ∃ a', R.lab a' = R.lab a := ⟨a, rfl⟩
    simp only [τ]
    split
    · rename_i h'
      exact congrArg disc (R.hlab h'.choose_spec)
    · exact absurd h ‹_›
  have hS : ∀ ℓ, ℓ ∈ (Finset.univ.filter (fun i => (R.lt (u0 + 1) i).mem.data.val = 1 ∨
      (R.lt (u0 + 1) i).mem.data.val = 3)).image R.lab ↔ ∃ a, TC.Own R (u0 + 1) a ∧ R.lab a = ℓ := by
    intro ℓ
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, TC.Own]
  refine ⟨τ, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro x hx y hy hxy
    obtain ⟨a, ha, rfl⟩ := (hS x).1 hx
    obtain ⟨b, hb, rfl⟩ := (hS y).1 hy
    have hxy' : disc a = disc b := by rw [← hτ a, ← hτ b]; exact hxy
    rw [hO1 a b (hTA a ha) (hTA b hb) hxy']
  · intro ℓ hℓ hp
    obtain ⟨c, hc, rfl⟩ := (hS ℓ).1 hℓ
    rw [hpar c] at hp ⊢
    obtain ⟨a, hla, hra, -, -⟩ := hC.tree.2.2.1 c (hTA c hc) hp
    obtain ⟨a', hla', hd⟩ := hC.disc.2 c (hTA c hc) hp
    have e : a' = a := R.hlab (by omega)
    subst e
    have e2 : (decode (R.lt (u0 + 1) c).reg).par - 1 = R.lab a' := by omega
    rw [e2, hτ, hτ]
    exact ⟨(hS _).2 ⟨a', hra, rfl⟩, hd⟩
  · intro x hx y hy hpe hp hpa
    obtain ⟨a, ha, rfl⟩ := (hS x).1 hx
    obtain ⟨b, hb, rfl⟩ := (hS y).1 hy
    rw [hpar, hpar] at hpe
    rw [hpar] at hp
    rw [hpAt, hpAt] at hpa
    obtain ⟨p, hlp, -, hhp, -⟩ := hC.tree.2.2.1 a (hTA a ha) hp
    obtain ⟨q, hlq, -, hhq, -⟩ := hC.tree.2.2.1 b (hTA b hb) (by omega)
    have e : q = p := R.hlab (by omega)
    subst e
    have hh : home a = home b := by rw [hhp, hhq, hpa]
    rw [hC.homes.1 a b (hTA a ha) (hTA b hb) hh]
  · intro ℓ hℓ hl c hc
    obtain ⟨p, hp, rfl⟩ := (hS ℓ).1 hℓ
    obtain ⟨x, hx, rfl⟩ := (hS c).1 hc
    rw [hlast] at hl
    rw [hpar]
    exact hO2 p x hp hl hx
  · intro ℓ hℓ hl
    obtain ⟨p, hp, rfl⟩ := (hS ℓ).1 hℓ
    rw [hlast] at hl
    obtain ⟨c, hc, hpc, hpac, hmax⟩ := hO3 p hp hl
    refine ⟨R.lab c, (hS _).2 ⟨c, hAT c hc, rfl⟩, by rw [hpar]; exact hpc,
      by rw [hpAt, hlast]; omega, ?_⟩
    intro x hx hpx
    obtain ⟨c', hc', rfl⟩ := (hS x).1 hx
    rw [hpar] at hpx
    rw [hτ, hτ]
    exact hmax c' hc' hpx
  · intro ℓ hℓ hp hs x hx hpx
    obtain ⟨c, hc, rfl⟩ := (hS ℓ).1 hℓ
    obtain ⟨c', hc', rfl⟩ := (hS x).1 hx
    rw [hpar] at hp hpx
    rw [hpar] at hpx
    rw [hsib] at hs
    rw [hτ, hτ]
    exact hO4 c (hTA c hc) hp hs c' hc' hpx
  · intro ℓ hℓ hp hs
    obtain ⟨c, hc, rfl⟩ := (hS ℓ).1 hℓ
    rw [hpar] at hp
    rw [hsib] at hs
    obtain ⟨d, hd, hpd, hpad, hlt, hmax⟩ := hO5 c (hTA c hc) hp hs
    refine ⟨R.lab d, (hS _).2 ⟨d, hd, rfl⟩, by rw [hpar, hpar]; exact hpd,
      by rw [hpAt, hsib]; omega, by rw [hτ, hτ]; exact hlt, ?_⟩
    intro x hx hpx hlx
    obtain ⟨c', hc', rfl⟩ := (hS x).1 hx
    rw [hpar, hpar] at hpx
    rw [hτ, hτ] at hlx ⊢
    exact hmax c' hc' hpx hlx
  · intro i hi
    obtain ⟨hm1, m, hm, hpos, hmax⟩ := hF i hi
    refine ⟨hm1, m, ⟨hm, hpos, fun j hj hpj => ?_⟩, fun j hj => ?_⟩
    · have e : j = m := hC.homes.1 j m (Or.inl hj) (Or.inl hm)
        (by rw [← hC.tree.1 j hj, ← hC.tree.1 m hm, hpj, hpos])
      rw [e]
    · rw [hτ, hτ]
      exact hmax j (hTA j hj)

end MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run

module

public import MobilityMatters.Formalization.Bound.GrayHoleExploration.RingPebblesScattered
public import MobilityMatters.Survey.GrayHoleExploration.RingCoords

@[expose] public section

/-!
# Three scattered agents with one pebble each fail on large rings (hub task #6260)

For every ring size `n ≥ 60` and every protocol for at most three agents with one pebble each, the
adversary has starts, a hole position and an activation schedule against which some safe node is not
visited infinitely often.

## Table: source → Lean name → status

| Source | Lean name | Status |
|---|---|---|
| [Goswami2025Perpetual] Thm 5 p. 6 (proof App. 8 pp. 17-18) | `ring_pebbles_scattered_lb` | PROVED |
| three consecutive hole positions that leave the same pebbles | `track`, `three_candidates` | PROVED |
| the first destruction is the same for the other agents in the three copies | `world_facts` | PROVED |
| two agents fail with three consecutive candidates (Thm 2 p. 5, App. 7 p. 17) | `endgame` | PROVED |

## Proof

The starts are the nodes `10`, `30`, `50`.  Let `T` be the first round in which, with an inactive hole,
some agent `i` is five nodes away from its start.  Until then no agent meets another agent or finds
the pebble of another agent.  If the pebble of `i` has been moved at least three nodes away from the
start, then `i` was with its pebble at each of three consecutive nodes; the adversary destroys `i` at
one of them and removes the pebble.  Otherwise `i` has walked over three consecutive nodes while its
pebble was lying at one fixed node.  In both cases the three copies of the ring, with the hole at one of
the three nodes `v₁, v₂, v₃`, show the same pebbles and the same surviving agents after round `T`.

Let `a` be the first surviving agent that moves to `v₂` after round `T`, from `v ∈ {v₁, v₃}` in round
`r`.  In the copy with hole `v`, active from round `r` on, and in the copy with hole `v₂`, active in round
`r` only, `a` is destroyed and the last agent sees the same.  It never stands on `v` in the first
copy, so the safe node `v` is not visited after round `r` in the second.

## Declared deviations

* The row asks for some threshold on the size; the proof gives `60`.
* The source places the agents at equal distances and says "sufficiently large".  The starts here are at
  distance 20, 20 and `n - 40`, which is enough for the argument.
* The source claims that `a₁` cannot carry its pebble, by an appeal to Cor. 4.  The proof here
  treats an agent that carries its pebble directly.
* It uses the power of the hole to remove a pebble that lies on it ([Goswami2025Perpetual] § 2 p. 5).
* The memory of the agents is not restricted, which makes the lower bound stronger.
* The general facts on one round restate, for sets of agents and nodes, those of `Rows/RingTwoAgents.lean`,
  since a rows file does not import another one.
-/

namespace MobilityMatters.Survey.GrayHoleExploration.Rows.RingPebblesScatteredLower

open MobilityMatters.Formalization MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Assemble.GrayHole
open MobilityMatters.Survey.GrayHoleExploration.Models
open MobilityMatters.Survey.GrayHoleExploration.RingCoords

variable {n D k : ℕ}

/-- The environment with pebbles, honest agents only, hole `g` and hole adversary `ha`. -/
def mkE (G : PortGraph (Fin n) D) (P : Proto) (g : Fin n) (ha : HoleAdv) : Env n D k :=
  ⟨G, g, .byzantine, .tokens, P, ∅, advIdle, ha⟩

/-! ## One round -/

section Round

variable {G : PortGraph (Fin n) D} {P : Proto}

/-- The survival test in `mkE G P g ha`: agent `a` survives round `t` from configuration `c` exactly when it is alive in `c` and either the hole adversary is inactive at `t` or `a` is not on the hole `g`. The Byzantine set is empty, so no agent is excluded on that ground. -/
theorem up_mkE (g : Fin n) (ha : HoleAdv) (t : ℕ) (c : Config n k) (a : Fin k) :
    (mkE G P g ha).up t c a = (c.alive a && (!ha.act t || decide (c.pos a ≠ g))) := by
  have h : (mkE G P g ha).up t c a = (c.alive a &&
      (decide (a ∈ (∅ : Finset (Fin k))) || !ha.act t || decide (c.pos a ≠ g))) := rfl
  rw [h, decide_eq_false (Finset.notMem_empty a), Bool.false_or]

/-- A sufficient condition for survival in `mkE G P g ha`: if `a` is alive in `c` and either `ha` is inactive at `t` or `c.pos a ≠ g`, then the survival test `(mkE G P g ha).up t c a` is `true`. -/
theorem up_intro {g : Fin n} {ha : HoleAdv} {t : ℕ} {c : Config n k} {a : Fin k}
    (h : c.alive a = true) (h2 : ha.act t = false ∨ c.pos a ≠ g) :
    (mkE G P g ha).up t c a = true := by
  rw [up_mkE, h]
  rcases h2 with h2 | h2 <;> simp [h2]

/-- Death is persistent along a run: if agent `a` is dead in `(E.run c0) s` and `s ≤ t`, then it is dead in `(E.run c0) t`. -/
theorem dead_mono {E : Env n D k} {c0 : Config n k} {a : Fin k} {s t : ℕ} (hst : s ≤ t)
    (h : (E.run c0 s).alive a = false) : (E.run c0 t).alive a = false := by
  by_contra hc
  rw [Bool.not_eq_false] at hc
  rw [alive_mono hst hc] at h
  exact absurd h (by simp)

/-- A dead agent fails the survival test in every environment: if `c.alive a = false`, then `E.up t c a = false`. -/
theorem up_dead {E : Env n D k} {t : ℕ} {c : Config n k} {a : Fin k}
    (h : c.alive a = false) : E.up t c a = false := by
  simp [Env.up, h]

/-- In `mkE G P g ha` there are no Byzantine agents, so the honest-agent survival test `(mkE G P g ha).honestUp t c a` coincides with the ordinary survival test `(mkE G P g ha).up t c a`. -/
theorem honestUp_mkE (g : Fin n) (ha : HoleAdv) (t : ℕ) (c : Config n k) (a : Fin k) :
    (mkE G P g ha).honestUp t c a = (mkE G P g ha).up t c a := by
  simp [Env.honestUp, mkE]

/-- If `a` survives the test at `t` in `mkE G P g ha` and either `ha` is inactive at `t` or `a`'s position after the round is not the hole `g`, then `a` is alive after round `t`. -/
theorem alive_round {g : Fin n} {ha : HoleAdv} {t : ℕ} {c : Config n k} {a : Fin k}
    (hu : (mkE G P g ha).up t c a = true)
    (h : ha.act t = false ∨ ((mkE G P g ha).round t c).pos a ≠ g) :
    ((mkE G P g ha).round t c).alive a = true := by
  have e : ((mkE G P g ha).round t c).alive a = ((mkE G P g ha).up t c a &&
      (decide (a ∈ (∅ : Finset (Fin k))) || !ha.act t ||
        decide (((mkE G P g ha).dest t c a).1 ≠ g))) := rfl
  have e2 : ((mkE G P g ha).round t c).pos a = ((mkE G P g ha).dest t c a).1 := by
    simp only [Env.round, hu, ite_true]
  rw [e, hu]
  rw [e2] at h
  rcases h with h | h <;> simp [h]

/-- If the hole adversary is active at `t` and `a` ends round `t` on the hole `g`, then `a` is dead after round `t` in `mkE G P g ha`. -/
theorem dead_round {g : Fin n} {ha : HoleAdv} {t : ℕ} {c : Config n k} {a : Fin k}
    (hact : ha.act t = true)
    (h : ((mkE G P g ha).round t c).pos a = g) :
    ((mkE G P g ha).round t c).alive a = false := by
  have e : ((mkE G P g ha).round t c).alive a = ((mkE G P g ha).up t c a &&
      (decide (a ∈ (∅ : Finset (Fin k))) || !ha.act t ||
        decide (((mkE G P g ha).dest t c a).1 ≠ g))) := rfl
  rw [e]
  cases hu : (mkE G P g ha).up t c a with
  | false => rfl
  | true =>
    have e2 : ((mkE G P g ha).round t c).pos a = ((mkE G P g ha).dest t c a).1 := by
      simp only [Env.round, hu, ite_true]
    rw [e2] at h
    simp [h, hact]

/-- If the hole adversary is active at `t` and `a` starts round `t` on the hole `g`, then `a` is dead after round `t` in `mkE G P g ha`. -/
theorem dead_start {g : Fin n} {ha : HoleAdv} {t : ℕ} {c : Config n k} {a : Fin k}
    (hact : ha.act t = true) (h : c.pos a = g) :
    ((mkE G P g ha).round t c).alive a = false :=
  hole_kills (by simp [mkE]) hact h

/-- Away from the node `0` and the last node, a step changes the number of the node by at most one. -/
theorem val_step (hG : OrientedRing G) (g : Fin n) (ha : HoleAdv) (t : ℕ) (c : Config n k)
    (a : Fin k) (h1 : 1 ≤ (c.pos a).val) (h2 : (c.pos a).val + 1 < n) :
    (((mkE G P g ha).round t c).pos a).val = (c.pos a).val ∨
      (((mkE G P g ha).round t c).pos a).val = (c.pos a).val + 1 ∨
      (((mkE G P g ha).round t c).pos a).val + 1 = (c.pos a).val := by
  rcases pos_step hG (mkE G P g ha) rfl t c a with h | h | h
  · exact .inl (congrArg Fin.val h)
  · rw [Nat.mod_eq_of_lt h2] at h
    exact .inr (.inl h)
  · rw [show (c.pos a).val + (n - 1) = ((c.pos a).val - 1) + n by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)] at h
    exact .inr (.inr (by omega))

/-- Two configurations agree on the agents outside `I` and on the pebbles outside `V`. -/
structure Agree (I : Fin k → Prop) (V : Fin n → Prop) (c1 c2 : Config n k) : Prop where
  pos : ∀ a, ¬ I a → c1.pos a = c2.pos a
  entry : ∀ a, ¬ I a → c1.entry a = c2.entry a
  state : ∀ a, ¬ I a → c1.state a = c2.state a
  carry : ∀ a, ¬ I a → c1.carry a = c2.carry a
  pebbles : ∀ x, ¬ V x → c1.pebbles x = c2.pebbles x

/-- Agreement is reflexive: a configuration agrees with itself on the agents outside `I` and the pebbles outside `V`. -/
theorem agree_refl (I : Fin k → Prop) (V : Fin n → Prop) (c : Config n k) : Agree I V c c :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

/-- Agreement is monotone in the exceptional sets: if `c1` and `c2` agree outside `I` and `V`, and `I` is contained in `J` and `V` is contained in `W`, then they also agree outside the larger sets `J` and `W`. -/
theorem Agree.mono {I J : Fin k → Prop} {V W : Fin n → Prop} {c1 c2 : Config n k}
    (A : Agree I V c1 c2) (h : ∀ a, I a → J a) (h' : ∀ x, V x → W x) : Agree J W c1 c2 :=
  ⟨fun a ha => A.pos a fun q => ha (h a q), fun a ha => A.entry a fun q => ha (h a q),
    fun a ha => A.state a fun q => ha (h a q), fun a ha => A.carry a fun q => ha (h a q),
    fun x hx => A.pebbles x fun q => hx (h' x q)⟩

/-- Agreement is symmetric: if `c1` and `c2` agree outside `I` and `V`, then `c2` and `c1` agree outside the same sets. -/
theorem Agree.symm {I : Fin k → Prop} {V : Fin n → Prop} {c1 c2 : Config n k}
    (A : Agree I V c1 c2) : Agree I V c2 c1 :=
  ⟨fun a h => (A.pos a h).symm, fun a h => (A.entry a h).symm, fun a h => (A.state a h).symm,
    fun a h => (A.carry a h).symm, fun x h => (A.pebbles x h).symm⟩

/-- Agreement is transitive for fixed exceptional sets: if `c1` agrees with `c2` outside `I` and `V`, and `c2` agrees with `c3` outside the same sets, then `c1` agrees with `c3` outside `I` and `V`. -/
theorem Agree.trans {I : Fin k → Prop} {V : Fin n → Prop} {c1 c2 c3 : Config n k}
    (A : Agree I V c1 c2) (B : Agree I V c2 c3) : Agree I V c1 c3 :=
  ⟨fun a h => (A.pos a h).trans (B.pos a h), fun a h => (A.entry a h).trans (B.entry a h),
    fun a h => (A.state a h).trans (B.state a h), fun a h => (A.carry a h).trans (B.carry a h),
    fun x h => (A.pebbles x h).trans (B.pebbles x h)⟩

/-- **Indistinguishability, one round.**  The agents outside `I` survive in both worlds and act
outside `V`; the agents of `I` act only in `V`, and only pebbles in `V` are removed. -/
theorem agree_step {I : Fin k → Prop} {V : Fin n → Prop} {g1 g2 : Fin n} {ha1 ha2 : HoleAdv}
    {t : ℕ} {c1 c2 : Config n k} (A : Agree I V c1 c2)
    (u1 : ∀ a, ¬ I a → (mkE G P g1 ha1).up t c1 a = true)
    (u2 : ∀ a, ¬ I a → (mkE G P g2 ha2).up t c2 a = true)
    (i1 : ∀ a, I a → (mkE G P g1 ha1).up t c1 a = true → V (c1.pos a))
    (i2 : ∀ a, I a → (mkE G P g2 ha2).up t c2 a = true → V (c2.pos a))
    (pv : ∀ a, ¬ I a → ¬ V (c1.pos a))
    (e1 : ha1.act t = true → ha1.erase t = true → V g1)
    (e2 : ha2.act t = true → ha2.erase t = true → V g2) :
    Agree I V ((mkE G P g1 ha1).round t c1) ((mkE G P g2 ha2).round t c2) := by
  have pv2 : ∀ a, ¬ I a → ¬ V (c2.pos a) := fun a h => A.pos a h ▸ pv a h
  have hmates : ∀ a, ¬ I a → (mkE G P g1 ha1).mates t c1 a = (mkE G P g2 ha2).mates t c2 a := by
    intro a h
    unfold Env.mates
    refine congrArg (fun f => List.filterMap f (List.finRange k)) (funext fun b => ?_)
    by_cases hb : I b
    · have n1 : ¬ (b ≠ a ∧ (mkE G P g1 ha1).up t c1 b = true ∧ c1.pos b = c1.pos a) :=
        fun q => pv a h (q.2.2 ▸ i1 b hb q.2.1)
      have n2 : ¬ (b ≠ a ∧ (mkE G P g2 ha2).up t c2 b = true ∧ c2.pos b = c2.pos a) :=
        fun q => pv2 a h (q.2.2 ▸ i2 b hb q.2.1)
      simp only [n1, n2, ite_false]
    · have hs : (mkE G P g1 ha1).sayOf t c1 b a = (mkE G P g2 ha2).sayOf t c2 b a := by
        unfold Env.sayOf
        rw [A.state b hb]
        rfl
      rw [u1 b hb, u2 b hb, A.pos b hb, A.pos a h, hs]
  have hview : ∀ a, ¬ I a → (mkE G P g1 ha1).view t c1 a = (mkE G P g2 ha2).view t c2 a := by
    intro a h
    unfold Env.view
    rw [hmates a h, A.entry a h, A.carry a h, A.pebbles _ (pv a h), A.pos a h]
    rfl
  have hr : ∀ a, ¬ I a → (mkE G P g1 ha1).res t c1 a = (mkE G P g2 ha2).res t c2 a := by
    intro a h
    unfold Env.res
    rw [hview a h, A.state a h]
    rfl
  have hd : ∀ a, ¬ I a → (mkE G P g1 ha1).dest t c1 a = (mkE G P g2 ha2).dest t c2 a := by
    intro a h
    unfold Env.dest
    rw [hr a h, A.pos a h, A.entry a h]
    rfl
  have hh1 : ∀ a, ¬ I a → (mkE G P g1 ha1).honestUp t c1 a = true := fun a h => by
    rw [honestUp_mkE, u1 a h]
  have hh2 : ∀ a, ¬ I a → (mkE G P g2 ha2).honestUp t c2 a = true := fun a h => by
    rw [honestUp_mkE, u2 a h]
  have hdr : ∀ a, ¬ I a → (mkE G P g1 ha1).drops t c1 a = (mkE G P g2 ha2).drops t c2 a := by
    intro a h
    unfold Env.drops
    rw [hh1 a h, hh2 a h, hr a h, A.carry a h]
    rfl
  have hw : ∀ a, ¬ I a →
      (mkE G P g1 ha1).wantsPick t c1 a = (mkE G P g2 ha2).wantsPick t c2 a := by
    intro a h
    unfold Env.wantsPick
    rw [hh1 a h, hh2 a h, hr a h]
    rfl
  have w1 : ∀ a, I a → (mkE G P g1 ha1).wantsPick t c1 a = true → V (c1.pos a) := by
    intro a hI h
    simp only [Env.wantsPick, honestUp_mkE, Bool.and_eq_true] at h
    exact i1 a hI h.1.2
  have w2 : ∀ a, I a → (mkE G P g2 ha2).wantsPick t c2 a = true → V (c2.pos a) := by
    intro a hI h
    simp only [Env.wantsPick, honestUp_mkE, Bool.and_eq_true] at h
    exact i2 a hI h.1.2
  have d1 : ∀ a, I a → (mkE G P g1 ha1).drops t c1 a = true → V (c1.pos a) := by
    intro a hI h
    simp only [Env.drops, honestUp_mkE, Bool.and_eq_true] at h
    exact i1 a hI h.1.1.2
  have d2 : ∀ a, I a → (mkE G P g2 ha2).drops t c2 a = true → V (c2.pos a) := by
    intro a hI h
    simp only [Env.drops, honestUp_mkE, Bool.and_eq_true] at h
    exact i2 a hI h.1.1.2
  have hpk : ∀ a, ¬ I a → (mkE G P g1 ha1).picks t c1 a = (mkE G P g2 ha2).picks t c2 a := by
    intro a h
    have hf : (Finset.univ.filter fun j => j < a ∧ (mkE G P g1 ha1).wantsPick t c1 j = true ∧
          c1.pos j = c1.pos a) =
        (Finset.univ.filter fun j => j < a ∧ (mkE G P g2 ha2).wantsPick t c2 j = true ∧
          c2.pos j = c2.pos a) := by
      refine Finset.filter_congr fun j _ => ?_
      by_cases hj : I j
      · exact ⟨fun q => absurd (q.2.2 ▸ w1 j hj q.2.1) (pv a h),
          fun q => absurd (q.2.2 ▸ w2 j hj q.2.1) (pv2 a h)⟩
      · rw [hw j hj, A.pos j hj, A.pos a h]
    unfold Env.picks
    rw [hf, hw a h, A.pebbles _ (pv a h), A.pos a h]
  have p1 : ∀ a, I a → (mkE G P g1 ha1).picks t c1 a = true → V (c1.pos a) := by
    intro a hI h
    simp only [Env.picks, Bool.and_eq_true] at h
    exact w1 a hI h.1
  have p2 : ∀ a, I a → (mkE G P g2 ha2).picks t c2 a = true → V (c2.pos a) := by
    intro a hI h
    simp only [Env.picks, Bool.and_eq_true] at h
    exact w2 a hI h.1
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro a h
    simp only [Env.round, u1 a h, u2 a h, hd a h, ite_true]
  · intro a h
    simp only [Env.round, u1 a h, u2 a h, hd a h, ite_true]
  · intro a h
    simp only [Env.round, hh1 a h, hh2 a h, hr a h, ite_true]
  · intro a h
    simp only [Env.round, hdr a h, hpk a h, A.carry a h]
  · intro x hx
    have f1 : (Finset.univ.filter fun a => (mkE G P g1 ha1).drops t c1 a = true ∧ c1.pos a = x) =
        (Finset.univ.filter fun a => (mkE G P g2 ha2).drops t c2 a = true ∧ c2.pos a = x) := by
      refine Finset.filter_congr fun a _ => ?_
      by_cases h : I a
      · exact ⟨fun q => absurd (q.2 ▸ d1 a h q.1) hx, fun q => absurd (q.2 ▸ d2 a h q.1) hx⟩
      · rw [hdr a h, A.pos a h]
    have f2 : (Finset.univ.filter fun a => (mkE G P g1 ha1).picks t c1 a = true ∧ c1.pos a = x) =
        (Finset.univ.filter fun a => (mkE G P g2 ha2).picks t c2 a = true ∧ c2.pos a = x) := by
      refine Finset.filter_congr fun a _ => ?_
      by_cases h : I a
      · exact ⟨fun q => absurd (q.2 ▸ p1 a h q.1) hx, fun q => absurd (q.2 ▸ p2 a h q.1) hx⟩
      · rw [hpk a h, A.pos a h]
    have n1 : ¬ ((mkE (k := k) G P g1 ha1).erasing t = true ∧ x = (mkE (k := k) G P g1 ha1).g) := by
      rintro ⟨q, rfl⟩
      have q' : (ha1.act t && ha1.erase t) = true := q
      rw [Bool.and_eq_true] at q'
      exact hx (e1 q'.1 q'.2)
    have n2 : ¬ ((mkE (k := k) G P g2 ha2).erasing t = true ∧ x = (mkE (k := k) G P g2 ha2).g) := by
      rintro ⟨q, rfl⟩
      have q' : (ha2.act t && ha2.erase t) = true := q
      rw [Bool.and_eq_true] at q'
      exact hx (e2 q'.1 q'.2)
    simp only [Env.round, Env.newPebbles, n1, n2, ite_false, f1, f2, A.pebbles x hx]

end Round

/-! ## Two agents fail when three consecutive nodes can be the hole -/

section Endgame

variable {G : PortGraph (Fin n) D} {P : Proto}

/-- **Two agents and three consecutive candidates.**  Agent `i` is destroyed, and at time `T` the three
copies of the ring, with the hole at `v₁`, `v₂` or `v₃`, look the same to the other agents, of which
there are at most two.  Then the other agents fail in one of the copies. -/
theorem endgame (hG : OrientedRing G) {i : Fin k} (hk : k ≤ 3) {v1 v2 v3 : Fin n}
    (h12 : v2.val = v1.val + 1) (h23 : v3.val = v2.val + 1) (H : Fin n → (ℕ → Bool) → HoleAdv)
    (T : ℕ) (c0 : Config n k) (C : Fin n → Prop) (hC : ∀ g, C g ↔ g = v1 ∨ g = v2 ∨ g = v3)
    (hH : ∀ g σ t, T ≤ t → (H g σ).act t = σ t ∧ (H g σ).erase t = false)
    (hA : ∀ g g' σ σ', C g → C g' → Agree (· = i) (fun _ => False)
      ((mkE G P g (H g σ)).run c0 T) ((mkE G P g' (H g' σ')).run c0 T))
    (hdead : ∀ g σ, C g → ((mkE G P g (H g σ)).run c0 T).alive i = false)
    (hal : ∀ g σ, C g → ∀ a, a ≠ i → ((mkE G P g (H g σ)).run c0 T).alive a = true)
    (hpos : ∀ g σ, C g → ∀ a, a ≠ i → ((mkE G P g (H g σ)).run c0 T).pos a ≠ v2)
    (S : ∀ g σ, C g → ∀ u, u ≠ g →
      VisitedIO ((mkE G P g (H g σ)).run c0) (∅ : Finset (Fin k)) u) : False := by
  classical
  have C1 : C v1 := (hC _).2 (.inl rfl)
  have C2 : C v2 := (hC _).2 (.inr (.inl rfl))
  have n12 : v2 ≠ v1 := fun e => by rw [e] at h12; omega
  have n23 : v2 ≠ v3 := fun e => by rw [e] at h23; omega
  -- the reference run: hole `v1`, inactive from time `T` on
  obtain ⟨R, hR⟩ : ∃ R, R = (mkE G P v1 (H v1 fun _ => false)).run c0 := ⟨_, rfl⟩
  have hex : ∃ t, T ≤ t ∧ ∃ a, a ≠ i ∧ (R t).pos a = v2 := by
    obtain ⟨t, ht, a, -, hl, hp⟩ := S v1 (fun _ => false) C1 v2 n12 T
    refine ⟨t, ht, a, ?_, by rw [hR]; exact hp⟩
    rintro rfl
    rw [dead_mono ht (hdead v1 _ C1)] at hl
    exact absurd hl (by simp)
  obtain ⟨r, hr, a, hai, ha, hmin⟩ : ∃ r, T ≤ r ∧ ∃ a, a ≠ i ∧ (R (r + 1)).pos a = v2 ∧
      ∀ t, T ≤ t → t ≤ r → ∀ b, b ≠ i → (R t).pos b ≠ v2 := by
    have hs := Nat.find_spec hex
    have hm := fun m => Nat.find_min hex (m := m)
    generalize Nat.find hex = s at hs hm
    obtain ⟨hs1, a, hai, ha⟩ := hs
    have hne : s ≠ T := by
      rintro rfl
      rw [hR] at ha
      exact hpos v1 _ C1 a hai ha
    obtain ⟨r, rfl⟩ : ∃ r, s = r + 1 := ⟨s - 1, by omega⟩
    exact ⟨r, by omega, a, hai, ha, fun t h1 h2 b hb hp => hm t (by omega) ⟨h1, b, hb, hp⟩⟩
  -- while the hole is inactive every copy agrees with the reference run
  have pre : ∀ g σ, C g → (∀ t, t < r → σ t = false) → ∀ t, T ≤ t → t ≤ r →
      Agree (· = i) (fun _ => False) ((mkE G P g (H g σ)).run c0 t) (R t) ∧
      ∀ b, b ≠ i → ((mkE G P g (H g σ)).run c0 t).alive b = true := by
    intro g σ hg hσ t ht
    induction t, ht using Nat.le_induction with
    | base => exact fun _ => ⟨hR ▸ hA g v1 σ _ hg C1, hal g σ hg⟩
    | succ t ht ih =>
      intro htr
      obtain ⟨A, L⟩ := ih (by omega)
      have a1 : (H g σ).act t = false := by rw [(hH g σ t ht).1, hσ t (by omega)]
      have a2 : (H v1 fun _ => false).act t = false := (hH v1 _ t ht).1
      have u1 : ∀ b, b ≠ i → (mkE G P g (H g σ)).up t ((mkE G P g (H g σ)).run c0 t) b = true :=
        fun b hb => up_intro (L b hb) (.inl a1)
      have LR : ∀ b, b ≠ i → (R t).alive b = true := by
        have : ∀ t, T ≤ t → ∀ b, b ≠ i → (R t).alive b = true := by
          intro t ht
          induction t, ht using Nat.le_induction with
          | base => rw [hR]; exact hal v1 _ C1
          | succ t ht ih =>
            intro b hb
            rw [hR, Env.run_succ, ← hR]
            exact alive_round (up_intro (ih b hb) (.inl (hH v1 _ t ht).1)) (.inl (hH v1 _ t ht).1)
        exact this t ht
      refine ⟨?_, fun b hb => ?_⟩
      · rw [hR, Env.run_succ, Env.run_succ, ← hR]
        refine agree_step A u1 (fun b hb => up_intro (LR b hb) (.inl a2)) ?_ ?_ (fun _ _ h => h)
          (fun h => by rw [a1] at h; exact absurd h (by simp))
          (fun h => by rw [a2] at h; exact absurd h (by simp))
        · rintro b rfl q
          rw [up_dead (dead_mono ht (hdead g σ hg))] at q
          exact absurd q (by simp)
        · rintro b rfl q
          rw [up_dead (by rw [hR]; exact dead_mono ht (hdead v1 _ C1))] at q
          exact absurd q (by simp)
      · rw [Env.run_succ]
        exact alive_round (u1 b hb) (.inl a1)
  obtain ⟨v, hv, hCv, hvv⟩ : ∃ v, (R r).pos a = v ∧ C v ∧ v ≠ v2 := by
    refine ⟨_, rfl, ?_, hmin r hr le_rfl a hai⟩
    have hs := pos_step hG (mkE G P v1 (H v1 fun _ => false)) rfl r (R r) a
    have e : (mkE G P v1 (H v1 fun _ => false)).round r (R r) = R (r + 1) := by
      rw [hR, Env.run_succ]
    rw [e, ha] at hs
    have hx := ((R r).pos a).isLt
    have h3 := v3.isLt
    rcases hs with h | h | h
    · exact absurd h.symm (hmin r hr le_rfl a hai)
    · refine (hC _).2 (.inl (Fin.ext ?_))
      rcases mod_cases_two (a := ((R r).pos a).val + 1) (m := n) (by omega) with ⟨_, q⟩ | ⟨_, q⟩ <;>
        omega
    · refine (hC _).2 (.inr (.inr (Fin.ext ?_)))
      rcases mod_cases_two (a := ((R r).pos a).val + (n - 1)) (m := n) (by omega) with
        ⟨_, q⟩ | ⟨_, q⟩ <;> omega
  -- the two copies
  obtain ⟨sA, hsA⟩ : ∃ s : ℕ → Bool, s = fun t => decide (r ≤ t) := ⟨_, rfl⟩
  obtain ⟨sB, hsB⟩ : ∃ s : ℕ → Bool, s = fun t => decide (t = r) := ⟨_, rfl⟩
  obtain ⟨AA, LA⟩ := pre v sA hCv (fun t ht => by simp [hsA, ht]) r hr le_rfl
  obtain ⟨AB, LB⟩ := pre v2 sB C2 (fun t ht => by simp [hsB, ht.ne]) r hr le_rfl
  have actA : ∀ t, r ≤ t → (H v sA).act t = true := fun t ht => by
    rw [(hH v sA t (by omega)).1, hsA]; simp [ht]
  have actB : (H v2 sB).act r = true := by rw [(hH v2 sB r hr).1, hsB]; simp
  have dA : ((mkE G P v (H v sA)).run c0 (r + 1)).alive a = false := by
    rw [Env.run_succ]
    exact dead_start (actA r le_rfl) ((AA.pos a hai).trans hv)
  have upB : ∀ b, b ≠ i → (mkE G P v2 (H v2 sB)).up r ((mkE G P v2 (H v2 sB)).run c0 r) b = true :=
    fun b hb => up_intro (LB b hb) (.inr (by rw [AB.pos b hb]; exact hmin r hr le_rfl b hb))
  have dB : ((mkE G P v2 (H v2 sB)).run c0 (r + 1)).alive a = false := by
    rw [Env.run_succ]
    refine dead_round actB ?_
    have a2 : (H v1 fun _ => false).act r = false := (hH v1 _ r hr).1
    have LR := (pre v1 (fun _ => false) C1 (fun _ _ => rfl) r hr le_rfl).2
    rw [← hR] at LR
    have A' := agree_step AB upB (fun b hb => up_intro (g := v1) (LR b hb) (.inl a2)) ?_ ?_
      (fun _ _ h => h)
      (fun _ h => by rw [(hH v2 sB r hr).2] at h; exact absurd h (by simp))
      (fun h => by rw [a2] at h; exact absurd h (by simp))
    · have e : (mkE G P v1 (H v1 fun _ => false)).round r (R r) = R (r + 1) := by
        rw [hR, Env.run_succ]
      rw [A'.pos a hai, e, ha]
    · rintro b rfl q
      rw [up_dead (dead_mono hr (hdead v2 sB C2))] at q
      exact absurd q (by simp)
    · rintro b rfl q
      rw [up_dead (by rw [hR]; exact dead_mono hr (hdead v1 _ C1))] at q
      exact absurd q (by simp)
  have hk' : ∀ b c : Fin k, ¬ (b = i ∨ b = a) → ¬ (c = i ∨ c = a) → b = c := by
    intro b c hb hc
    have h1 : b.val ≠ i.val := fun e => hb (.inl (Fin.ext e))
    have h2 : b.val ≠ a.val := fun e => hb (.inr (Fin.ext e))
    have h3 : c.val ≠ i.val := fun e => hc (.inl (Fin.ext e))
    have h4 : c.val ≠ a.val := fun e => hc (.inr (Fin.ext e))
    have h5 : a.val ≠ i.val := fun e => hai (Fin.ext e)
    exact Fin.ext (by omega)
  have other : ∀ g σ u, C g → u ≠ g → ((mkE G P g (H g σ)).run c0 (r + 1)).alive a = false →
      ∀ t b, ¬ (b = i ∨ b = a) → ((mkE G P g (H g σ)).run c0 t).alive b = true := by
    intro g σ u hg hu hd t b hb
    obtain ⟨t', ht', c, -, hc, -⟩ := S g σ hg u hu (max t (r + 1))
    have hci : ¬ (c = i ∨ c = a) := by
      rintro (rfl | rfl)
      · rw [dead_mono (by omega) (hdead g σ hg)] at hc
        exact absurd hc (by simp)
      · rw [dead_mono (by omega) hd] at hc
        exact absurd hc (by simp)
    rw [hk' b c hb hci]
    exact alive_mono (by omega) hc
  have OA := other v sA v2 hCv hvv.symm dA
  have OB := other v2 sB v C2 hvv dB
  have pv : ∀ t, r ≤ t → ∀ b, ¬ (b = i ∨ b = a) →
      ((mkE G P v (H v sA)).run c0 t).pos b ≠ v := by
    intro t ht b hb hp
    have h1 := OA (t + 1) b hb
    rw [Env.run_succ, dead_start (actA t ht) hp] at h1
    exact absurd h1 (by simp)
  have uA : ∀ t b, ¬ (b = i ∨ b = a) →
      (mkE G P v (H v sA)).up t ((mkE G P v (H v sA)).run c0 t) b = true :=
    fun t b hb => up_of_alive_succ (OA (t + 1) b hb)
  have uB : ∀ t b, ¬ (b = i ∨ b = a) →
      (mkE G P v2 (H v2 sB)).up t ((mkE G P v2 (H v2 sB)).run c0 t) b = true :=
    fun t b hb => up_of_alive_succ (OB (t + 1) b hb)
  have eA : ∀ t, T ≤ t → (H v sA).act t = true → (H v sA).erase t = true → v = v := fun _ _ _ _ => rfl
  have eB : ∀ t, T ≤ t → (H v2 sB).act t = true → (H v2 sB).erase t = true → v2 = v :=
    fun t ht _ h => by rw [(hH v2 sB t ht).2] at h; exact absurd h (by simp)
  have ag : ∀ t, r + 1 ≤ t → Agree (fun b => b = i ∨ b = a) (· = v)
      ((mkE G P v (H v sA)).run c0 t) ((mkE G P v2 (H v2 sB)).run c0 t) := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base =>
      rw [Env.run_succ, Env.run_succ]
      refine agree_step ((AA.trans AB.symm).mono (fun _ h => .inl h) (fun _ h => h.elim)) (uA r)
        (uB r) ?_ ?_ (pv r le_rfl) (eA r hr) (eB r hr)
      · rintro b (rfl | rfl) q
        · rw [up_dead (dead_mono hr (hdead v sA hCv))] at q
          exact absurd q (by simp)
        · exact (AA.pos _ hai).trans hv
      · rintro b (rfl | rfl) q
        · rw [up_dead (dead_mono hr (hdead v2 sB C2))] at q
          exact absurd q (by simp)
        · exact (AB.pos _ hai).trans hv
    | succ t ht ih =>
      rw [Env.run_succ, Env.run_succ]
      refine agree_step ih (uA t) (uB t) ?_ ?_ (pv t (by omega)) (eA t (by omega)) (eB t (by omega))
      · rintro b (rfl | rfl) q
        · rw [up_dead (dead_mono (by omega) (hdead v sA hCv))] at q
          exact absurd q (by simp)
        · rw [up_dead (dead_mono ht dA)] at q
          exact absurd q (by simp)
      · rintro b (rfl | rfl) q
        · rw [up_dead (dead_mono (by omega) (hdead v2 sB C2))] at q
          exact absurd q (by simp)
        · rw [up_dead (dead_mono ht dB)] at q
          exact absurd q (by simp)
  obtain ⟨t, ht, b, -, hl, hp⟩ := S v2 sB C2 v hvv (r + 1)
  have hb : ¬ (b = i ∨ b = a) := by
    rintro (rfl | rfl)
    · rw [dead_mono (by omega) (hdead v2 sB C2)] at hl
      exact absurd hl (by simp)
    · rw [dead_mono ht dB] at hl
      exact absurd hl (by simp)
  exact pv t (by omega) b hb (((ag t ht).pos b hb).trans hp)

end Endgame

/-! ## One agent alone with its pebble -/

section Solo

variable {G : PortGraph (Fin n) D} {P : Proto}

/-- The nodes at distance at most seven from the start of agent `i`. -/
def Near (i : Fin k) (x : Fin n) : Prop :=
  10 + 20 * i.val ≤ x.val + 7 ∧ x.val ≤ 10 + 20 * i.val + 7

/-- The pebble of agent `i` is at the node `l`: carried by `i`, which stands there, or lying there. -/
def PebbleAt (c : Config n k) (i : Fin k) (l : ℕ) : Prop :=
  (c.carry i = 1 ∧ (c.pos i).val = l ∧ ∀ x, Near i x → c.pebbles x = 0) ∨
    (c.carry i = 0 ∧ ∀ x, Near i x → c.pebbles x = if x.val = l then 1 else 0)

theorem card_one {f : Fin k → Bool} {p : Fin k → Fin n} {i : Fin k} {x : Fin n}
    (h : ∀ a, a ≠ i → p a ≠ x) : (Finset.univ.filter fun a => f a = true ∧ p a = x).card =
      if f i = true ∧ p i = x then 1 else 0 := by
  split_ifs with hi
  · rw [Finset.card_eq_one]
    refine ⟨i, Finset.ext fun a => ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨_, h2⟩
      by_contra hne
      exact h a hne h2
    · rintro rfl
      exact hi
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro a - ⟨h1, h2⟩
    by_cases e : a = i
    · subst e
      exact hi ⟨h1, h2⟩
    · exact h a e h2

/-- The pebbles near the start of `i` change only by the actions of `i`. -/
theorem pebbles_near {g : Fin n} {ha : HoleAdv} {t : ℕ} {c : Config n k} {i : Fin k} {x : Fin n}
    (hfar : ∀ a, a ≠ i → ¬ Near i (c.pos a)) (hx : Near i x)
    (he : ¬ ((ha.act t && ha.erase t) = true ∧ x = g)) :
    ((mkE G P g ha).round t c).pebbles x = c.pebbles x +
      (if (mkE G P g ha).drops t c i = true ∧ c.pos i = x then 1 else 0) -
      (if (mkE G P g ha).picks t c i = true ∧ c.pos i = x then 1 else 0) := by
  have h : ∀ a, a ≠ i → c.pos a ≠ x := fun a hai e => hfar a hai (e ▸ hx)
  have he' : ¬ ((mkE (k := k) G P g ha).erasing t = true ∧ x = (mkE (k := k) G P g ha).g) := he
  simp only [Env.round, Env.newPebbles, he', ite_false]
  rw [card_one h, card_one h]

/-- The pebble of `i` stays, or it moves together with `i`. -/
theorem pebble_step {g : Fin n} {ha : HoleAdv} {t : ℕ} {c : Config n k} {i : Fin k} {l : ℕ}
    (hs : PebbleAt c i l) (hfar : ∀ a, a ≠ i → ¬ Near i (c.pos a)) (hi : Near i (c.pos i))
    (hna : ha.act t = false) :
    PebbleAt ((mkE G P g ha).round t c) i l ∨ ((c.pos i).val = l ∧
      PebbleAt ((mkE G P g ha).round t c) i (((mkE G P g ha).round t c).pos i).val) := by
  have hc' : ((mkE G P g ha).round t c).carry i = c.carry i +
      (if (mkE G P g ha).picks t c i = true then 1 else 0) -
      (if (mkE G P g ha).drops t c i = true then 1 else 0) := rfl
  have hpk : (mkE G P g ha).picks t c i = true → 0 < c.pebbles (c.pos i) := by
    intro h
    simp only [Env.picks, Bool.and_eq_true, decide_eq_true_eq] at h
    omega
  have hdr : (mkE G P g ha).drops t c i = true → 0 < c.carry i := by
    intro h
    simp only [Env.drops, Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.2
  have hp' := fun x hx => pebbles_near (G := G) (P := P) (g := g) (ha := ha) (t := t) hfar (x := x) hx
    (by simp [hna])
  rcases hs with ⟨hc, hl, hp⟩ | ⟨hc, hp⟩
  · have np : (mkE G P g ha).picks t c i = false := by
      by_contra h
      have := hpk (by simpa using h)
      rw [hp _ hi] at this
      omega
    cases hd : (mkE G P g ha).drops t c i with
    | true =>
      refine .inl (.inr ⟨by rw [hc', hc, np, hd]; rfl, fun x hx => ?_⟩)
      rw [hp' x hx, hp x hx, np, hd]
      have : (c.pos i = x) ↔ x.val = l := by
        rw [Fin.ext_iff, hl]
        exact eq_comm
      simp [this]
    | false =>
      refine .inr ⟨hl, .inl ⟨by rw [hc', hc, np, hd]; rfl, rfl, fun x hx => ?_⟩⟩
      rw [hp' x hx, hp x hx, np, hd]
      simp
  · have nd : (mkE G P g ha).drops t c i = false := by
      by_contra h
      have := hdr (by simpa using h)
      omega
    cases hq : (mkE G P g ha).picks t c i with
    | true =>
      have hl : (c.pos i).val = l := by
        have := hpk hq
        rw [hp _ hi] at this
        by_contra hne
        simp [hne] at this
      refine .inr ⟨hl, .inl ⟨by rw [hc', hc, nd, hq]; rfl, rfl, fun x hx => ?_⟩⟩
      rw [hp' x hx, hp x hx, nd, hq]
      have : (c.pos i = x) ↔ x.val = l := by
        rw [Fin.ext_iff, hl]
        exact eq_comm
      by_cases hxl : x.val = l <;> simp [this, hxl]
    | false =>
      refine .inl (.inr ⟨by rw [hc', hc, nd, hq]; rfl, fun x hx => ?_⟩)
      rw [hp' x hx, hp x hx, nd, hq]
      simp

/-- **The walk of an agent and its pebble.**  If the pebble is at `l` at time `t`, then `i` was with its
pebble at every node between its start and `l`, and it was at every node between `l` and its
position while the pebble was at `l`. -/
theorem track (hG : OrientedRing G) (hn : 60 ≤ n) (hk : k ≤ 3) {g : Fin n} {c0 : Config n k}
    {i : Fin k} {T : ℕ} (h0 : PebbleAt c0 i (10 + 20 * i.val))
    (hs : (c0.pos i).val = 10 + 20 * i.val)
    (hfar : ∀ t, t ≤ T → ∀ a, a ≠ i → ¬ Near i (((mkE G P g holeIdle).run c0 t).pos a))
    (hi : ∀ t, t ≤ T → Near i (((mkE G P g holeIdle).run c0 t).pos i)) :
    ∀ t, t ≤ T → ∃ l, PebbleAt ((mkE G P g holeIdle).run c0 t) i l ∧
      (∀ y, (10 + 20 * i.val ≤ y ∧ y ≤ l ∨ l ≤ y ∧ y ≤ 10 + 20 * i.val) → ∃ t', t' ≤ t ∧
        (((mkE G P g holeIdle).run c0 t').pos i).val = y ∧
        PebbleAt ((mkE G P g holeIdle).run c0 t') i y) ∧
      (∀ y, (l < y ∧ y ≤ (((mkE G P g holeIdle).run c0 t).pos i).val ∨
          (((mkE G P g holeIdle).run c0 t).pos i).val ≤ y ∧ y < l) → ∃ t', t' ≤ t ∧
        (((mkE G P g holeIdle).run c0 t').pos i).val = y ∧
        PebbleAt ((mkE G P g holeIdle).run c0 t') i l) := by
  intro t
  induction t with
  | zero =>
    intro _
    refine ⟨10 + 20 * i.val, h0, fun y hy => ⟨0, le_rfl, ?_, ?_⟩, fun y hy => ?_⟩
    · show (c0.pos i).val = y
      omega
    · obtain rfl : y = 10 + 20 * i.val := by omega
      exact h0
    · have e : (((mkE G P g holeIdle).run c0 0).pos i).val = 10 + 20 * i.val := hs
      omega
  | succ t ih =>
    intro ht
    obtain ⟨l, hl, A, B⟩ := ih (by omega)
    have hik := i.isLt
    have hNear := hi t (by omega)
    have hv := val_step (P := P) hG g holeIdle t ((mkE G P g holeIdle).run c0 t) i
      (by have := hNear.1; omega) (by have := hNear.2; omega)
    have hp := pebble_step (G := G) (P := P) (g := g) (ha := holeIdle) (t := t) hl (hfar t (by omega))
      hNear rfl
    rw [← Env.run_succ] at hv hp
    rcases hp with hp | ⟨hpl, hp⟩
    · refine ⟨l, hp, fun y hy => ?_, fun y hy => ?_⟩
      · obtain ⟨t', h1, h2⟩ := A y hy
        exact ⟨t', by omega, h2⟩
      · by_cases hy' : (((mkE G P g holeIdle).run c0 (t + 1)).pos i).val = y
        · exact ⟨t + 1, le_rfl, hy', hp⟩
        · obtain ⟨t', h1, h2⟩ := B y (by omega)
          exact ⟨t', by omega, h2⟩
    · refine ⟨_, hp, fun y hy => ?_, fun y hy => by omega⟩
      by_cases hy' : (((mkE G P g holeIdle).run c0 (t + 1)).pos i).val = y
      · exact ⟨t + 1, le_rfl, hy', hy' ▸ hp⟩
      · obtain ⟨t', h1, h2⟩ := A y (by omega)
        exact ⟨t', by omega, h2⟩

/-- **Three consecutive candidates.**  When `i` is five nodes away from its start, there are three
consecutive nodes, none of them the start, such that the destruction of `i` at any one of them, with
the pebbles on that node removed, leaves the same pebbles `f`. -/
theorem three_candidates (hG : OrientedRing G) (hn : 60 ≤ n) (hk : k ≤ 3) {g : Fin n}
    {c0 : Config n k} {i : Fin k} {T : ℕ} (h0 : PebbleAt c0 i (10 + 20 * i.val))
    (hs : (c0.pos i).val = 10 + 20 * i.val)
    (hfar : ∀ t, t ≤ T → ∀ a, a ≠ i → ¬ Near i (((mkE G P g holeIdle).run c0 t).pos a))
    (hi : ∀ t, t ≤ T → Near i (((mkE G P g holeIdle).run c0 t).pos i))
    (h5 : (((mkE G P g holeIdle).run c0 T).pos i).val = 10 + 20 * i.val + 5 ∨
      (((mkE G P g holeIdle).run c0 T).pos i).val + 5 = 10 + 20 * i.val) :
    ∃ (m : ℕ) (f : ℕ → ℕ), ∀ y, m ≤ y → y ≤ m + 2 → y ≠ 10 + 20 * i.val ∧
      10 + 20 * i.val ≤ y + 5 ∧ y ≤ 10 + 20 * i.val + 5 ∧ f y = 0 ∧ ∃ t, t ≤ T ∧
        (((mkE G P g holeIdle).run c0 t).pos i).val = y ∧
        ∀ x, Near i x → x.val ≠ y → ((mkE G P g holeIdle).run c0 t).pebbles x = f x.val := by
  obtain ⟨l, -, A, B⟩ := track hG hn hk h0 hs hfar hi T le_rfl
  have caseA : ∀ m, (∀ y, m ≤ y → y ≤ m + 2 → y ≠ 10 + 20 * i.val ∧
      10 + 20 * i.val ≤ y + 5 ∧ y ≤ 10 + 20 * i.val + 5 ∧
      (10 + 20 * i.val ≤ y ∧ y ≤ l ∨ l ≤ y ∧ y ≤ 10 + 20 * i.val)) →
      ∃ (m : ℕ) (f : ℕ → ℕ), ∀ y, m ≤ y → y ≤ m + 2 → y ≠ 10 + 20 * i.val ∧
      10 + 20 * i.val ≤ y + 5 ∧ y ≤ 10 + 20 * i.val + 5 ∧ f y = 0 ∧ ∃ t, t ≤ T ∧
        (((mkE G P g holeIdle).run c0 t).pos i).val = y ∧
        ∀ x, Near i x → x.val ≠ y → ((mkE G P g holeIdle).run c0 t).pebbles x = f x.val := by
    intro m hm
    refine ⟨m, fun _ => 0, fun y h1 h2 => ?_⟩
    obtain ⟨q1, q2, q3, q4⟩ := hm y h1 h2
    obtain ⟨t, ht, hp, hpe⟩ := A y q4
    refine ⟨q1, q2, q3, rfl, t, ht, hp, fun x hx hxy => ?_⟩
    rcases hpe with ⟨_, _, h⟩ | ⟨_, h⟩
    · exact h x hx
    · rw [h x hx]
      simp [hxy]
  have caseB : ∀ m, (∀ y, m ≤ y → y ≤ m + 2 → y ≠ 10 + 20 * i.val ∧
      10 + 20 * i.val ≤ y + 5 ∧ y ≤ 10 + 20 * i.val + 5 ∧
      (l < y ∧ y ≤ (((mkE G P g holeIdle).run c0 T).pos i).val ∨
        (((mkE G P g holeIdle).run c0 T).pos i).val ≤ y ∧ y < l)) →
      ∃ (m : ℕ) (f : ℕ → ℕ), ∀ y, m ≤ y → y ≤ m + 2 → y ≠ 10 + 20 * i.val ∧
      10 + 20 * i.val ≤ y + 5 ∧ y ≤ 10 + 20 * i.val + 5 ∧ f y = 0 ∧ ∃ t, t ≤ T ∧
        (((mkE G P g holeIdle).run c0 t).pos i).val = y ∧
        ∀ x, Near i x → x.val ≠ y → ((mkE G P g holeIdle).run c0 t).pebbles x = f x.val := by
    intro m hm
    refine ⟨m, fun x => if x = l then 1 else 0, fun y h1 h2 => ?_⟩
    obtain ⟨q1, q2, q3, q4⟩ := hm y h1 h2
    obtain ⟨t, ht, hp, hpe⟩ := B y q4
    have hyl : y ≠ l := by omega
    refine ⟨q1, q2, q3, by simp [hyl], t, ht, hp, fun x hx hxy => ?_⟩
    rcases hpe with ⟨_, h, _⟩ | ⟨_, h⟩
    · exact absurd (hp.symm.trans h) hyl
    · exact h x hx
  by_cases c1 : 10 + 20 * i.val + 3 ≤ l
  · exact caseA (10 + 20 * i.val + 1) fun y _ _ => by omega
  by_cases c2 : l + 3 ≤ 10 + 20 * i.val
  · exact caseA (10 + 20 * i.val - 3) fun y _ _ => by omega
  rcases h5 with h5 | h5
  · exact caseB (10 + 20 * i.val + 3) fun y _ _ => by omega
  · exact caseB (10 + 20 * i.val - 5) fun y _ _ => by omega

/-! ## The first destruction -/

/-- The hole is active in round `τ`, where it removes the pebbles, and from round `T` on as `σ` says. -/
def sched (τ T : ℕ) (σ : ℕ → Bool) : HoleAdv :=
  ⟨fun t => if t < T then decide (t = τ) else σ t, fun t => decide (t < T)⟩

/-- **The first destruction.**  The hole `g` destroys `i` in round `τ < T`.  Until time `T` the other
agents do what they do with an inactive hole, and the pebbles near the start of `i` are `f`. -/
theorem world_facts {g g0 : Fin n} {c0 : Config n k} {i : Fin k} {T τ : ℕ} (σ : ℕ → Bool)
    (f : ℕ → ℕ) (h0 : ∀ a, c0.alive a = true)
    (hfar : ∀ t, t ≤ T → ∀ a, a ≠ i → ¬ Near i (((mkE G P g0 holeIdle).run c0 t).pos a))
    (hi : ∀ t, t ≤ T → Near i (((mkE G P g0 holeIdle).run c0 t).pos i)) (hτ : τ < T)
    (hpos : ((mkE G P g0 holeIdle).run c0 τ).pos i = g) (hg : Near i g) (hf0 : f g.val = 0)
    (hf : ∀ x, Near i x → x ≠ g → ((mkE G P g0 holeIdle).run c0 τ).pebbles x = f x.val) :
    ∀ t, τ + 1 ≤ t → t ≤ T →
      Agree (· = i) (Near i) ((mkE G P g (sched τ T σ)).run c0 t) ((mkE G P g0 holeIdle).run c0 t) ∧
      ((mkE G P g (sched τ T σ)).run c0 t).alive i = false ∧
      (∀ a, a ≠ i → ((mkE G P g (sched τ T σ)).run c0 t).alive a = true) ∧
      ∀ x, Near i x → ((mkE G P g (sched τ T σ)).run c0 t).pebbles x = f x.val := by
  have idle : ∀ t a, ((mkE G P g0 holeIdle).run c0 t).alive a = true := by
    intro t
    induction t with
    | zero => exact h0
    | succ t ih => exact fun a => inactive_safe (ih a) rfl
  have uI : ∀ t a, (mkE G P g0 holeIdle).up t ((mkE G P g0 holeIdle).run c0 t) a = true :=
    fun t a => up_intro (idle t a) (.inl rfl)
  have actne : ∀ t, t < T → t ≠ τ → (sched τ T σ).act t = false := fun t h1 h2 => by
    simp [sched, h1, h2]
  have actτ : (sched τ T σ).act τ = true := by simp [sched, hτ]
  have erτ : (sched τ T σ).erase τ = true := by simp [sched, hτ]
  -- before round `τ`
  have pre : ∀ t, t ≤ τ → Agree (fun _ => False) (fun _ => False)
      ((mkE G P g (sched τ T σ)).run c0 t) ((mkE G P g0 holeIdle).run c0 t) ∧
      ∀ a, ((mkE G P g (sched τ T σ)).run c0 t).alive a = true := by
    intro t
    induction t with
    | zero => exact fun _ => ⟨agree_refl _ _ _, h0⟩
    | succ t ih =>
      intro ht
      obtain ⟨A, L⟩ := ih (by omega)
      have an := actne t (by omega) (by omega)
      refine ⟨?_, fun a => ?_⟩
      · rw [Env.run_succ, Env.run_succ]
        exact agree_step A (fun a _ => up_intro (L a) (.inl an)) (fun a _ => uI t a)
          (fun _ h => h.elim) (fun _ h => h.elim) (fun _ _ h => h)
          (fun h => by rw [an] at h; exact absurd h (by simp)) (fun h => absurd h (by simp [holeIdle]))
      · rw [Env.run_succ]
        exact alive_round (up_intro (L a) (.inl an)) (.inl an)
  -- a round in which `i` does not act leaves the pebbles near its start, except on an erasing hole
  have still : ∀ (t : ℕ) (c : Config n k), (∀ a, a ≠ i → ¬ Near i (c.pos a)) →
      (mkE G P g (sched τ T σ)).up t c i = false → ∀ x, Near i x →
      ¬ (((sched τ T σ).act t && (sched τ T σ).erase t) = true ∧ x = g) →
      ((mkE G P g (sched τ T σ)).round t c).pebbles x = c.pebbles x := by
    intro t c hc hu x hx he
    have h1 : (mkE G P g (sched τ T σ)).drops t c i = false := by
      simp [Env.drops, honestUp_mkE, hu]
    have h2 : (mkE G P g (sched τ T σ)).picks t c i = false := by
      simp [Env.picks, Env.wantsPick, honestUp_mkE, hu]
    rw [pebbles_near hc hx he, h1, h2]
    simp
  intro t ht
  induction t, ht using Nat.le_induction with
  | base =>
    intro hT
    obtain ⟨A, L⟩ := pre τ le_rfl
    have ps : ∀ a, ((mkE G P g (sched τ T σ)).run c0 τ).pos a =
        ((mkE G P g0 holeIdle).run c0 τ).pos a := fun a => A.pos a id
    have far' : ∀ a, a ≠ i → ¬ Near i (((mkE G P g (sched τ T σ)).run c0 τ).pos a) :=
      fun a ha => by rw [ps a]; exact hfar τ (by omega) a ha
    have uW : ∀ a, a ≠ i → (mkE G P g (sched τ T σ)).up τ
        ((mkE G P g (sched τ T σ)).run c0 τ) a = true :=
      fun a ha => up_intro (L a) (.inr fun e => far' a ha (by rw [e]; exact hg))
    have ui : (mkE G P g (sched τ T σ)).up τ ((mkE G P g (sched τ T σ)).run c0 τ) i = false := by
      rw [up_mkE, ps i, hpos, actτ]
      simp
    have A' : Agree (· = i) (Near i) ((mkE G P g (sched τ T σ)).run c0 (τ + 1))
        ((mkE G P g0 holeIdle).run c0 (τ + 1)) := by
      rw [Env.run_succ, Env.run_succ]
      refine agree_step (A.mono (fun _ h => h.elim) (fun _ h => h.elim)) uW (fun a _ => uI τ a)
        ?_ ?_ far' (fun _ _ => hg) (fun h => absurd h (by simp [holeIdle]))
      · rintro a rfl q
        rw [ui] at q
        exact absurd q (by simp)
      · rintro a rfl -
        exact hi τ (by omega)
    refine ⟨A', ?_, fun a ha => ?_, fun x hx => ?_⟩
    · rw [Env.run_succ]
      exact dead_start actτ ((ps i).trans hpos)
    · have hne : ((mkE G P g (sched τ T σ)).run c0 (τ + 1)).pos a ≠ g := fun e =>
        hfar (τ + 1) hT a ha (by rw [← A'.pos a ha, e]; exact hg)
      rw [Env.run_succ] at hne ⊢
      exact alive_round (uW a ha) (.inr hne)
    · by_cases hxg : x = g
      · subst hxg
        have he : (mkE (k := k) G P x (sched τ T σ)).erasing τ = true ∧
            x = (mkE (k := k) G P x (sched τ T σ)).g :=
          ⟨by show ((sched τ T σ).act τ && (sched τ T σ).erase τ) = true; rw [actτ, erτ]; rfl, rfl⟩
        rw [Env.run_succ, hf0]
        simp only [Env.round, Env.newPebbles, ite_eq_left he]
      · rw [Env.run_succ, still τ _ far' ui x hx (fun h => hxg h.2), A.pebbles x id, hf x hx hxg]
  | succ t ht ih =>
    intro hT
    obtain ⟨A, di, L, hp⟩ := ih (by omega)
    have an := actne t (by omega) (by omega)
    have far' : ∀ a, a ≠ i → ¬ Near i (((mkE G P g (sched τ T σ)).run c0 t).pos a) :=
      fun a ha => by rw [A.pos a ha]; exact hfar t (by omega) a ha
    have ui := up_dead (E := mkE G P g (sched τ T σ)) (t := t) di
    refine ⟨?_, dead_mono (Nat.le_succ t) di, fun a ha => ?_, fun x hx => ?_⟩
    · rw [Env.run_succ, Env.run_succ]
      refine agree_step A (fun a ha => up_intro (L a ha) (.inl an)) (fun a _ => uI t a) ?_ ?_ far'
        (fun _ _ => hg) (fun h => absurd h (by simp [holeIdle]))
      · rintro a rfl q
        rw [ui] at q
        exact absurd q (by simp)
      · rintro a rfl -
        exact hi t (by omega)
    · rw [Env.run_succ]
      exact alive_round (up_intro (L a ha) (.inl an)) (.inl an)
    · rw [Env.run_succ, still t _ far' ui x hx (by simp [an]), hp x hx]

/-- **At most three agents with one pebble each, started at the nodes `10`, `30`, `50`, do not explore an
oriented ring with `n ≥ 60` nodes.** -/
theorem scattered_core (hG : OrientedRing G) (hn : 60 ≤ n) (hk : k ≤ 3) (c0 : Config n k)
    (hal : ∀ a, c0.alive a = true) (hst : ∀ a, (c0.pos a).val = 10 + 20 * a.val)
    (hca : ∀ a, c0.carry a = 1) (hpe : ∀ x, c0.pebbles x = 0)
    (S : ∀ g : Fin n, g.val ≠ 10 → (∀ a, c0.pos a ≠ g) → ∀ ha u, u ≠ g →
      VisitedIO ((mkE G P g ha).run c0) (∅ : Finset (Fin k)) u) : False := by
  classical
  obtain ⟨g0, hg0⟩ : ∃ g : Fin n, g.val = 0 := ⟨⟨0, by omega⟩, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R, R = (mkE G P g0 holeIdle).run c0 := ⟨_, rfl⟩
  have hex : ∃ t, ∃ a, 10 + 20 * a.val + 5 ≤ ((R t).pos a).val ∨
      ((R t).pos a).val + 5 ≤ 10 + 20 * a.val := by
    obtain ⟨t, -, a, -, -, hp⟩ := S g0 (by omega)
      (fun a e => by have := hst a; rw [e] at this; omega) holeIdle ⟨1, by omega⟩
      (fun e => by rw [← e] at hg0; simp at hg0) 0
    refine ⟨t, a, .inr ?_⟩
    rw [hR, hp]
    show 1 + 5 ≤ _
    omega
  obtain ⟨T, ⟨i, hT⟩, hmin⟩ : ∃ T, (∃ a, 10 + 20 * a.val + 5 ≤ ((R T).pos a).val ∨
      ((R T).pos a).val + 5 ≤ 10 + 20 * a.val) ∧ ∀ t, t < T → ∀ a,
      ((R t).pos a).val < 10 + 20 * a.val + 5 ∧ 10 + 20 * a.val < ((R t).pos a).val + 5 := by
    refine ⟨Nat.find hex, Nat.find_spec hex, fun t ht a => ?_⟩
    have := Nat.find_min hex ht
    push Not at this
    exact this a
  have step : ∀ t a, 1 ≤ ((R t).pos a).val → ((R t).pos a).val + 1 < n →
      ((R (t + 1)).pos a).val = ((R t).pos a).val ∨
      ((R (t + 1)).pos a).val = ((R t).pos a).val + 1 ∨
      ((R (t + 1)).pos a).val + 1 = ((R t).pos a).val := by
    intro t a h1 h2
    rw [hR] at h1 h2 ⊢
    exact val_step hG g0 holeIdle t _ a h1 h2
  have near5 : ∀ t, t ≤ T → ∀ a, ((R t).pos a).val ≤ 10 + 20 * a.val + 5 ∧
      10 + 20 * a.val ≤ ((R t).pos a).val + 5 := by
    intro t ht a
    rcases Nat.lt_or_ge t T with h | h
    · have := hmin t h a
      omega
    · cases t with
      | zero =>
        have : ((R 0).pos a).val = 10 + 20 * a.val := by rw [hR]; exact hst a
        omega
      | succ t =>
        have h1 := hmin t (by omega) a
        have := step t a (by omega) (by omega)
        omega
  have near6 : ∀ t, t ≤ T + 1 → ∀ a, ((R t).pos a).val ≤ 10 + 20 * a.val + 6 ∧
      10 + 20 * a.val ≤ ((R t).pos a).val + 6 := by
    intro t ht a
    rcases Nat.lt_or_ge T t with h | h
    · obtain rfl : t = T + 1 := by omega
      have h1 := near5 T le_rfl a
      have := step T a (by omega) (by omega)
      omega
    · have := near5 t h a
      omega
  have hfar : ∀ t, t ≤ T + 1 → ∀ a, a ≠ i → ¬ Near i ((R t).pos a) := by
    intro t ht a hai hN
    have h1 := near6 t ht a
    have h2 : a.val ≠ i.val := fun e => hai (Fin.ext e)
    unfold Near at hN
    omega
  have hi : ∀ t, t ≤ T + 1 → Near i ((R t).pos i) := by
    intro t ht
    have h1 := near6 t ht i
    unfold Near
    omega
  have h5 := near5 T le_rfl i
  have hi3 := i.isLt
  rw [hR] at hT hfar hi h5
  obtain ⟨m, f, hm⟩ := three_candidates hG hn hk (T := T)
    (.inl ⟨hca i, hst i, fun x _ => hpe x⟩) (hst i) (fun t ht => hfar t (by omega))
    (fun t ht => hi t (by omega)) (by omega)
  have hm0 := hm m le_rfl (by omega)
  have hm2 := hm (m + 2) (by omega) le_rfl
  have hC : ∀ g : Fin n, m ≤ g.val ∧ g.val ≤ m + 2 → ∃ τ, τ < T + 1 ∧
      ((mkE G P g0 holeIdle).run c0 τ).pos i = g ∧ Near i g ∧ f g.val = 0 ∧
      ∀ x, Near i x → x ≠ g → ((mkE G P g0 holeIdle).run c0 τ).pebbles x = f x.val := by
    intro g hg
    obtain ⟨-, q1, q2, q3, τ, q4, q5, q6⟩ := hm g.val hg.1 hg.2
    exact ⟨τ, by omega, Fin.ext q5, ⟨by omega, by omega⟩, q3,
      fun x hx hxg => q6 x hx fun e => hxg (Fin.ext e)⟩
  choose! τ hτ using hC
  have W := fun (g : Fin n) (hg : m ≤ g.val ∧ g.val ≤ m + 2) (σ : ℕ → Bool) =>
    world_facts (G := G) (P := P) (g := g) σ f hal hfar hi (hτ g hg).1 (hτ g hg).2.1 (hτ g hg).2.2.1
      (hτ g hg).2.2.2.1 (hτ g hg).2.2.2.2 (T + 1) (hτ g hg).1 le_rfl
  refine endgame (P := P) hG (i := i) hk (v1 := ⟨m, by omega⟩) (v2 := ⟨m + 1, by omega⟩)
    (v3 := ⟨m + 2, by omega⟩) rfl rfl (fun g σ => sched (τ g) (T + 1) σ) (T + 1) c0
    (fun g => m ≤ g.val ∧ g.val ≤ m + 2) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro g
    simp only [Fin.ext_iff]
    omega
  · intro g σ t ht
    have : ¬ t < T + 1 := by omega
    exact ⟨ite_eq_right this, decide_eq_false this⟩
  · intro g g' σ σ' hg hg'
    obtain ⟨A, -, -, p⟩ := W g hg σ
    obtain ⟨A', -, -, p'⟩ := W g' hg' σ'
    refine ⟨fun a h => (A.pos a h).trans (A'.pos a h).symm,
      fun a h => (A.entry a h).trans (A'.entry a h).symm,
      fun a h => (A.state a h).trans (A'.state a h).symm,
      fun a h => (A.carry a h).trans (A'.carry a h).symm, fun x _ => ?_⟩
    by_cases hx : Near i x
    · rw [p x hx, p' x hx]
    · exact (A.pebbles x hx).trans (A'.pebbles x hx).symm
  · exact fun g σ hg => (W g hg σ).2.1
  · exact fun g σ hg => (W g hg σ).2.2.1
  · intro g σ hg a ha e
    refine hfar (T + 1) le_rfl a ha ?_
    rw [← (W g hg σ).1.pos a ha, e]
    unfold Near
    simp only
    omega
  · intro g σ hg u hu
    have q := hm g.val hg.1 hg.2
    refine S g ?_ (fun a e => ?_) _ u hu
    · omega
    · have h1 := hst a
      rw [e] at h1
      omega

end Solo

/-! ## The instances and the row -/

/-- The instance `w` with home `h`, hole `g`, the given starts and no Byzantine agents. -/
def place (w : GHInst) (h g : Fin w.n) (hg : g ≠ h) (st : Fin w.k → Fin w.n)
    (hs : ∀ a, st a ≠ g) : GHInst where
  n := w.n
  D := w.D
  G := w.G
  noLoops := w.noLoops
  connected := w.connected
  h := h
  g := g
  hole_ne_home := hg
  k := w.k
  f := 0
  start := st
  start_safe := hs

/-- **Three scattered agents with one pebble each fail**: on every ring size `n ≥ 60`, every protocol for
at most three agents fails for some starts and some position of the Byzantine black hole. -/
theorem three_agents_fail (P : Proto) (w : GHInst) (hG : OrientedRing w.G) (hn : 60 ≤ w.n)
    (hk : w.k ≤ 3) :
    ∃ h g, ∃ hg : g ≠ h, ∃ st, ∃ hs, ¬ SolvesW axes_ring_pebbles_scattered P (place w h g hg st hs) := by
  by_contra hcon
  push Not at hcon
  obtain ⟨h, hh⟩ : ∃ h : Fin w.n, h.val = 10 := ⟨⟨10, by omega⟩, rfl⟩
  obtain ⟨st, hst⟩ : ∃ st : Fin w.k → Fin w.n, ∀ a, (st a).val = 10 + 20 * a.val :=
    ⟨fun a => ⟨10 + 20 * a.val, by have := a.isLt; omega⟩, fun _ => rfl⟩
  refine scattered_core (G := w.G) (P := P) hG hn hk
    (initConfig .tokens (.perAgent 1) P h st) (fun _ => rfl) hst (fun _ => rfl) ?_ ?_
  · intro x
    simp [initConfig, PebbleSupply.home]
  · intro g hg hs ha u hu
    have hgh : g ≠ h := fun e => hg (by rw [e, hh])
    exact hcon h g hgh st hs ha ∅ advIdle (by simp) u (ring_reach hG hgh.symm hu)

/-- [Goswami2025Perpetual] Thm 5 p. 6: three scattered agents with one pebble each do not explore large
rings with a Byzantine black hole. -/
theorem ring_pebbles_scattered_lb :
    Claims.gray_hole_exploration.obligation_lb_Goswami2025Perpetual_ring_pebbles_scattered_0_at_model := by
  refine ⟨60, ?_⟩
  rintro ⟨alg, ha, -, -, -, ⟨w, hw, hn⟩, hall⟩
  have hadm := admits_iff.1 hw
  have hk : w.1.k ≤ 3 := by
    rw [hadm.1]
    exact ha w
  have hG : OrientedRing w.1.G := w.2.1
  obtain ⟨h, g, hg, st, hs, hno⟩ := three_agents_fail (alg : GHAlgo).P w.1 hG hn hk
  have hfit : Fits axes_ring_pebbles_scattered (place w.1 h g hg st hs) :=
    ⟨w.2.1, fun _ => rfl, fun q => absurd q (by decide)⟩
  exact hno (solves_iff.1 (hall ⟨place w.1 h g hg st hs, hfit⟩
    (admits_iff.2 ⟨hadm.1, hadm.2.1, fun q => absurd q (by decide)⟩) hn))

end MobilityMatters.Survey.GrayHoleExploration.Rows.RingPebblesScatteredLower

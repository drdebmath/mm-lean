module

public import MobilityMatters.Formalization.Bound.GrayHoleExploration.RingWhiteboards
public import MobilityMatters.Formalization.Bound.GrayHoleExploration.RingWhiteboardsScattered
public import MobilityMatters.Formalization.Bound.GrayHoleExploration.RingPebbles
public import MobilityMatters.Formalization.Bound.GrayHoleExploration.RingF2f
public import MobilityMatters.Survey.GrayHoleExploration.RingCoords

@[expose] public section

/-!
# Two agents fail on every ring with a gray hole (hub task #6256)

For every ring size `n ≥ 4` and every protocol for at most two agents, the adversary has a hole
position and an activation schedule against which some safe node is not visited infinitely often.
One theorem, `two_agents_fail`, covers whiteboards, pebbles and face-to-face communication.

## Table: source → Lean name → status

| Source | Lean name | Status |
|---|---|---|
| [Goswami2025Perpetual] Thm 2 p. 5 (proof App. 7 p. 17), Cor. 3 p. 6; whiteboards, co-located | `ring_whiteboards_lb` | PROVED |
| the same, scattered agents, start chosen by the adversary | `ring_whiteboards_scattered_lb` | PROVED |
| [Goswami2025Perpetual] Cor. 4 p. 6, two pebbles at the home in total | `ring_pebbles_lb` | PROVED |
| [Goswami2025Perpetual] Table 1 p. 4, from Thm 2; face-to-face | `ring_f2f_lb_goswami` | PROVED |
| [Bhattacharya2026GrayHole] Thm 4 (Thm 1 for whiteboards) with `f = 0`, face-to-face | `ring_f2f_lb_bhattacharya` | PROVED |
| the two executions, for every means of communication | `two_worlds`, `two_agents_fail` | PROVED |

## Proof

As in [Bhattacharya2026GrayHole] Thm 1.  Let `r` be the first round in which an agent `i` moves to
a node `w` that is neither the home nor a neighbour of the home; it comes from a neighbour `v` of
the home.  In the first execution the hole is `v`, active from round `r` on; in the second the hole
is `w`, active in round `r` only.  Agent `i` is destroyed in both.  If the other agent is destroyed
too, exploration fails.  Otherwise it never stands on `v` from round `r` on in the first
execution, and it sees the same in both executions (`agree_step`).  So in the second execution the
safe node `v` is not visited after round `r`.

## Declared deviations

* The rows are read over the class `n ≥ 4` (ruling of audit #2491, D2): every algorithm for at
  most two agents fails on some admitted instance.  For `n = 3` two agents suffice
  ([Bhattacharya2026GrayHole] Prop. 2 with `f = 0`).
* The scattered row uses the start in which both agents are at the home.
* The adversary never erases a board or a pebble, so the proof does not use that power.
* The board of the model is unbounded and the memory of the agents is not restricted, which makes the
  lower bounds stronger than those of the source.
* Cor. 4 of [Goswami2025Perpetual] allows `O(log n)` pebbles per agent; the variant's model has two
  pebbles at the home.  `two_agents_fail` holds for every pebble supply.
-/

namespace MobilityMatters.Survey.GrayHoleExploration.Rows.RingTwoAgents

open MobilityMatters.Formalization MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Assemble.GrayHole
open MobilityMatters.Survey.GrayHoleExploration.Models
open MobilityMatters.Survey.GrayHoleExploration.RingCoords

variable {n D k : ℕ}

/-- The environment with honest agents only, hole `g` and hole adversary `ha`. -/
def mkE (G : PortGraph (Fin n) D) (mk : MarkingKind) (P : Proto) (g : Fin n) (ha : HoleAdv) :
    Env n D k :=
  ⟨G, g, .byzantine, mk, P, ∅, advIdle, ha⟩

section Core

variable {G : PortGraph (Fin n) D} {mk : MarkingKind} {P : Proto}

/-- Survival in the `mkE` environment at round `t`.  Agent `a` is up in configuration `c` exactly when it is alive and either the hole adversary `ha` is inactive at `t` (`ha.act t = false`) or `a` is not at the hole node `g` (`c.pos a ≠ g`).  There are no Byzantine agents in `mkE`, so no membership condition intervenes. -/
theorem up_mkE (g : Fin n) (ha : HoleAdv) (t : ℕ) (c : Config n k) (a : Fin k) :
    (mkE G mk P g ha).up t c a = (c.alive a && (!ha.act t || decide (c.pos a ≠ g))) := by
  have h : (mkE G mk P g ha).up t c a = (c.alive a &&
      (decide (a ∈ (∅ : Finset (Fin k))) || !ha.act t || decide (c.pos a ≠ g))) := rfl
  rw [h, decide_eq_false (Finset.notMem_empty a), Bool.false_or]

/-- Honest survival coincides with survival in the `mkE` environment.  The Byzantine set of `mkE` is empty, so `honestUp` adds no condition to `up` at round `t` in configuration `c`, for every agent `a` and every hole `g` and hole adversary `ha`. -/
theorem honestUp_mkE (g : Fin n) (ha : HoleAdv) (t : ℕ) (c : Config n k) (a : Fin k) :
    (mkE G mk P g ha).honestUp t c a = (mkE G mk P g ha).up t c a := by
  simp [Env.honestUp, mkE]

/-- What an agent does depends on the hole only through the surviving agents. -/
theorem res_congr {g g' : Fin n} {ha ha' : HoleAdv} {t : ℕ} {c : Config n k}
    (hup : ∀ a, (mkE G mk P g ha).up t c a = (mkE G mk P g' ha').up t c a) (a : Fin k) :
    (mkE G mk P g ha).res t c a = (mkE G mk P g' ha').res t c a := by
  have hm : (mkE G mk P g ha).mates t c a = (mkE G mk P g' ha').mates t c a := by
    unfold Env.mates
    simp only [hup]
    rfl
  have hv : (mkE G mk P g ha).view t c a = (mkE G mk P g' ha').view t c a := by
    unfold Env.view
    rw [hm]
    rfl
  unfold Env.res
  rw [hv]
  rfl

/-- Destination congruence.  The destination of agent `a` at round `t` depends, through `Env.dest`, only on `a`'s position, its entry port and its result `res`.  Hence, given `hp` (`c.pos a = c'.pos a`), `he` (`c.entry a = c'.entry a`) and `hr` (the two `res` values agree), the destinations computed in the two `mkE` environments — with holes `g` and `g'` and hole adversaries `ha` and `ha'` — and in configurations `c` and `c'` are equal. -/
theorem dest_congr {g g' : Fin n} {ha ha' : HoleAdv} {t : ℕ} {c c' : Config n k} {a : Fin k}
    (hp : c.pos a = c'.pos a) (he : c.entry a = c'.entry a)
    (hr : (mkE G mk P g ha).res t c a = (mkE G mk P g' ha').res t c' a) :
    (mkE G mk P g ha).dest t c a = (mkE G mk P g' ha').dest t c' a := by
  unfold Env.dest
  rw [hr, hp, he]
  rfl

/-- A round in which the hole is inactive does not depend on the hole. -/
theorem round_idle {g g' : Fin n} {ha ha' : HoleAdv} {t : ℕ} (c : Config n k)
    (h : ha.act t = false) (h' : ha'.act t = false) :
    (mkE G mk P g ha).round t c = (mkE G mk P g' ha').round t c := by
  have hup : ∀ a, (mkE G mk P g ha).up t c a = (mkE G mk P g' ha').up t c a := by
    intro a
    simp [up_mkE, h, h']
  have hr := res_congr hup
  have hd := fun a => dest_congr (c := c) (c' := c) rfl rfl (hr a)
  have hh : ∀ a, (mkE G mk P g ha).honestUp t c a = (mkE G mk P g' ha').honestUp t c a := by
    intro a
    rw [honestUp_mkE, honestUp_mkE, hup]
  have hdr : ∀ a, (mkE G mk P g ha).drops t c a = (mkE G mk P g' ha').drops t c a := by
    intro a
    unfold Env.drops
    rw [hh, hr]
    rfl
  have hw : ∀ a, (mkE G mk P g ha).wantsPick t c a = (mkE G mk P g' ha').wantsPick t c a := by
    intro a
    unfold Env.wantsPick
    rw [hh, hr]
    rfl
  have hpk : ∀ a, (mkE G mk P g ha).picks t c a = (mkE G mk P g' ha').picks t c a := by
    intro a
    unfold Env.picks
    simp only [hw]
  have hwr : ∀ a, (mkE G mk P g ha).writeOf t c a = (mkE G mk P g' ha').writeOf t c a := by
    intro a
    unfold Env.writeOf
    rw [hr]
    rfl
  have hen : ∀ x, (mkE G mk P g ha).entries t c x = (mkE G mk P g' ha').entries t c x := by
    intro x
    unfold Env.entries
    simp only [hup, hwr]
  have e1 : (mkE (k := k) G mk P g ha).erasing t = false := by simp [Env.erasing, mkE, h]
  have e2 : (mkE (k := k) G mk P g' ha').erasing t = false := by simp [Env.erasing, mkE, h']
  have a1 : (mkE (k := k) G mk P g ha).active t = false := h
  have a2 : (mkE (k := k) G mk P g' ha').active t = false := h'
  have hb : (mkE G mk P g ha).newBoard t c = (mkE G mk P g' ha').newBoard t c := by
    funext x
    simp only [Env.newBoard, e1, e2, hen]
    rfl
  have hp : (mkE G mk P g ha).newPebbles t c = (mkE G mk P g' ha').newPebbles t c := by
    funext x
    simp only [Env.newPebbles, e1, e2, hdr, hpk]
    simp
  simp only [Env.round, hup, hd, hh, hr, hdr, hpk, hb, hp, a1, a2, Bool.not_false, Bool.or_true,
    Bool.true_or]

/-- Two configurations agree on the agents other than `i` and on the nodes other than `v`. -/
structure Agree (i : Fin k) (v : Fin n) (c1 c2 : Config n k) : Prop where
  pos : ∀ a, a ≠ i → c1.pos a = c2.pos a
  entry : ∀ a, a ≠ i → c1.entry a = c2.entry a
  state : ∀ a, a ≠ i → c1.state a = c2.state a
  carry : ∀ a, a ≠ i → c1.carry a = c2.carry a
  board : ∀ x, x ≠ v → c1.board x = c2.board x
  pebbles : ∀ x, x ≠ v → c1.pebbles x = c2.pebbles x

/-- Reflexivity of `Agree`.  A configuration agrees with itself, for every exceptional agent `i` and exceptional node `v`: every component of `Agree i v c c` holds by reflexivity of equality. -/
theorem agree_refl (i : Fin k) (v : Fin n) (c : Config n k) : Agree i v c c :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
    fun _ _ => rfl⟩

/-- An agent whose only possible mate is not at its node sees no other agent. -/
theorem mates_nil {E : Env n D k} {i : Fin k} {v : Fin n} {t : ℕ} {c : Config n k}
    (hk : ∀ a b : Fin k, a ≠ i → b ≠ i → a = b) (hi : E.up t c i = true → c.pos i = v)
    {a : Fin k} (ha : a ≠ i) (hv : c.pos a ≠ v) : E.mates t c a = [] := by
  unfold Env.mates
  rw [List.filterMap_eq_nil_iff]
  intro b _
  rw [ite_eq_right]
  rintro ⟨hba, hub, hp⟩
  have hb : b = i := by
    by_contra h
    exact hba (hk b a h ha)
  subst hb
  exact hv (hp.symm.trans (hi hub))

/-- **Indistinguishability, one round.**  The hole is `v` in the first world and does not erase in
the second.  If agent `i` can act only at `v` and the other agent acts outside `v`, the worlds
still agree after the round. -/
theorem agree_step {i : Fin k} {v w : Fin n} {ha1 ha2 : HoleAdv} {t : ℕ} {c1 c2 : Config n k}
    (hk : ∀ a b : Fin k, a ≠ i → b ≠ i → a = b) (A : Agree i v c1 c2)
    (u1 : ∀ a, a ≠ i → (mkE G mk P v ha1).up t c1 a = true)
    (u2 : ∀ a, a ≠ i → (mkE G mk P w ha2).up t c2 a = true)
    (i1 : (mkE G mk P v ha1).up t c1 i = true → c1.pos i = v)
    (i2 : (mkE G mk P w ha2).up t c2 i = true → c2.pos i = v)
    (pv : ∀ a, a ≠ i → c1.pos a ≠ v) (e2 : ha2.erase t = false) :
    Agree i v ((mkE G mk P v ha1).round t c1) ((mkE G mk P w ha2).round t c2) := by
  have pv2 : ∀ a, a ≠ i → c2.pos a ≠ v := fun a h => A.pos a h ▸ pv a h
  have hview : ∀ a, a ≠ i →
      (mkE G mk P v ha1).view t c1 a = (mkE G mk P w ha2).view t c2 a := by
    intro a h
    unfold Env.view
    rw [mates_nil hk i1 h (pv a h), mates_nil hk i2 h (pv2 a h), A.entry a h, A.carry a h,
      A.board _ (pv a h), A.pebbles _ (pv a h), A.pos a h]
    rfl
  have hr : ∀ a, a ≠ i → (mkE G mk P v ha1).res t c1 a = (mkE G mk P w ha2).res t c2 a := by
    intro a h
    unfold Env.res
    rw [hview a h, A.state a h]
    rfl
  have hd := fun a h => dest_congr (A.pos a h) (A.entry a h) (hr a h)
  have hh1 : ∀ a, a ≠ i → (mkE G mk P v ha1).honestUp t c1 a = true := fun a h => by
    rw [honestUp_mkE, u1 a h]
  have hh2 : ∀ a, a ≠ i → (mkE G mk P w ha2).honestUp t c2 a = true := fun a h => by
    rw [honestUp_mkE, u2 a h]
  have hdr : ∀ a, a ≠ i → (mkE G mk P v ha1).drops t c1 a = (mkE G mk P w ha2).drops t c2 a := by
    intro a h
    unfold Env.drops
    rw [hh1 a h, hh2 a h, hr a h, A.carry a h]
    rfl
  have hw : ∀ a, a ≠ i →
      (mkE G mk P v ha1).wantsPick t c1 a = (mkE G mk P w ha2).wantsPick t c2 a := by
    intro a h
    unfold Env.wantsPick
    rw [hh1 a h, hh2 a h, hr a h]
    rfl
  have w1 : (mkE G mk P v ha1).wantsPick t c1 i = true → c1.pos i = v := by
    intro h
    simp only [Env.wantsPick, honestUp_mkE, Bool.and_eq_true] at h
    exact i1 h.1.2
  have w2 : (mkE G mk P w ha2).wantsPick t c2 i = true → c2.pos i = v := by
    intro h
    simp only [Env.wantsPick, honestUp_mkE, Bool.and_eq_true] at h
    exact i2 h.1.2
  have d1 : (mkE G mk P v ha1).drops t c1 i = true → c1.pos i = v := by
    intro h
    simp only [Env.drops, honestUp_mkE, Bool.and_eq_true] at h
    exact i1 h.1.1.2
  have d2 : (mkE G mk P w ha2).drops t c2 i = true → c2.pos i = v := by
    intro h
    simp only [Env.drops, honestUp_mkE, Bool.and_eq_true] at h
    exact i2 h.1.1.2
  have hpk : ∀ a, a ≠ i → (mkE G mk P v ha1).picks t c1 a = (mkE G mk P w ha2).picks t c2 a := by
    intro a h
    have hf : (Finset.univ.filter fun j => j < a ∧ (mkE G mk P v ha1).wantsPick t c1 j = true ∧
          c1.pos j = c1.pos a) =
        (Finset.univ.filter fun j => j < a ∧ (mkE G mk P w ha2).wantsPick t c2 j = true ∧
          c2.pos j = c2.pos a) := by
      refine Finset.filter_congr fun j _ => ?_
      by_cases hj : j = i
      · subst hj
        constructor
        · rintro ⟨_, q, e⟩
          exact absurd (e.symm.trans (w1 q)) (pv a h)
        · rintro ⟨_, q, e⟩
          exact absurd (e.symm.trans (w2 q)) (pv2 a h)
      · rw [hw j hj, A.pos j hj, A.pos a h]
    unfold Env.picks
    rw [hf, hw a h, A.pebbles _ (pv a h), A.pos a h]
  have p1 : (mkE G mk P v ha1).picks t c1 i = true → c1.pos i = v := by
    intro h
    simp only [Env.picks, Bool.and_eq_true] at h
    exact w1 h.1
  have p2 : (mkE G mk P w ha2).picks t c2 i = true → c2.pos i = v := by
    intro h
    simp only [Env.picks, Bool.and_eq_true] at h
    exact w2 h.1
  have er2 : (mkE (k := k) G mk P w ha2).erasing t = false := by simp [Env.erasing, mkE, e2]
  have gv : (mkE (k := k) G mk P v ha1).g = v := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a h
    simp only [Env.round, u1 a h, u2 a h, hd a h, ite_true]
  · intro a h
    simp only [Env.round, u1 a h, u2 a h, hd a h, ite_true]
  · intro a h
    simp only [Env.round, hh1 a h, hh2 a h, hr a h, ite_true]
  · intro a h
    simp only [Env.round, hdr a h, hpk a h, A.carry a h]
  · intro x hx
    have hen : (mkE G mk P v ha1).entries t c1 x = (mkE G mk P w ha2).entries t c2 x := by
      unfold Env.entries
      refine congrArg (fun f => List.filterMap f (List.finRange k)) (funext fun a => ?_)
      by_cases h : a = i
      · subst h
        rw [ite_eq_right, ite_eq_right]
        · rintro ⟨q, e⟩
          exact hx (e.symm.trans (i2 q))
        · rintro ⟨q, e⟩
          exact hx (e.symm.trans (i1 q))
      · have hwr : (mkE G mk P v ha1).writeOf t c1 a = (mkE G mk P w ha2).writeOf t c2 a := by
          unfold Env.writeOf
          rw [hr a h]
          rfl
        rw [u1 a h, u2 a h, A.pos a h, hwr]
    simp only [Env.round, Env.newBoard, gv, er2, hx, and_false, ite_false, Bool.false_eq_true,
      false_and, hen, A.board x hx]
    rfl
  · intro x hx
    have f1 : (Finset.univ.filter fun a => (mkE G mk P v ha1).drops t c1 a = true ∧
          c1.pos a = x) =
        (Finset.univ.filter fun a => (mkE G mk P w ha2).drops t c2 a = true ∧ c2.pos a = x) := by
      refine Finset.filter_congr fun a _ => ?_
      by_cases h : a = i
      · subst h
        exact ⟨fun q => absurd (q.2.symm.trans (d1 q.1)) hx,
          fun q => absurd (q.2.symm.trans (d2 q.1)) hx⟩
      · rw [hdr a h, A.pos a h]
    have f2 : (Finset.univ.filter fun a => (mkE G mk P v ha1).picks t c1 a = true ∧
          c1.pos a = x) =
        (Finset.univ.filter fun a => (mkE G mk P w ha2).picks t c2 a = true ∧ c2.pos a = x) := by
      refine Finset.filter_congr fun a _ => ?_
      by_cases h : a = i
      · subst h
        exact ⟨fun q => absurd (q.2.symm.trans (p1 q.1)) hx,
          fun q => absurd (q.2.symm.trans (p2 q.1)) hx⟩
      · rw [hpk a h, A.pos a h]
    simp only [Env.round, Env.newPebbles, gv, er2, hx, and_false, ite_false, Bool.false_eq_true,
      false_and, f1, f2, A.pebbles x hx]

/-- The hole is active from round `r` on. -/
def holeFrom (r : ℕ) : HoleAdv := ⟨fun t => decide (r ≤ t), fun _ => false⟩

/-- The hole is active in round `r` only. -/
def holeAt (r : ℕ) : HoleAdv := ⟨fun t => decide (t = r), fun _ => false⟩

/-- Prefix agreement under an inactive hole.  If `ha` is inactive at every round `t < r`, then the executions starting from `c0` agree up to and including round `r`: for every `t ≤ r`, `(mkE G mk P g ha).run c0 t = (mkE G mk P g' holeIdle).run c0 t`.  The hole position `g'` of the idle-hole execution is arbitrary, since each round before `r` is hole-independent. -/
theorem run_prefix {g g' : Fin n} {ha : HoleAdv} {r : ℕ} (c0 : Config n k)
    (h : ∀ t, t < r → ha.act t = false) :
    ∀ t, t ≤ r → (mkE G mk P g ha).run c0 t = (mkE G mk P g' holeIdle).run c0 t
  | 0, _ => rfl
  | t + 1, ht => by
    rw [Env.run_succ, Env.run_succ, run_prefix c0 h t (by omega)]
    exact round_idle _ (h t (by omega)) rfl

/-- When agent `i` is destroyed and somebody is always alive, the other agent is always alive. -/
theorem other_alive {E : Env n D k} {c0 : Config n k} {i : Fin k} {s : ℕ} {u : Fin n}
    (hk : ∀ a b : Fin k, a ≠ i → b ≠ i → a = b) (hd : ∀ t, s ≤ t → (E.run c0 t).alive i = false)
    (hV : VisitedIO (E.run c0) ∅ u) (t : ℕ) (a : Fin k) (ha : a ≠ i) :
    (E.run c0 t).alive a = true := by
  obtain ⟨t', ht', b, -, hb, -⟩ := hV (max t s)
  have hbi : b ≠ i := by
    rintro rfl
    rw [hd t' (le_trans (le_max_right _ _) ht')] at hb
    exact absurd hb (by simp)
  rw [hk a b ha hbi]
  exact alive_mono (le_trans (le_max_left _ _) ht') hb

/-- **The two executions** ([Bhattacharya2026GrayHole] Thm 1 with `f = 0`).  If, with an inactive
hole, agent `i` moves in round `r` from `v` to a node `w` on which no agent stands, then two agents
do not explore perpetually both with the hole at `v` and with the hole at `w`. -/
theorem two_worlds {c0 : Config n k} {i : Fin k} {h v w : Fin n} {r : ℕ}
    (hk : ∀ a b : Fin k, a ≠ i → b ≠ i → a = b) (hhv : h ≠ v) (hvw : v ≠ w)
    (hv : ((mkE G mk P h holeIdle).run c0 r).pos i = v)
    (hw : ((mkE G mk P h holeIdle).run c0 (r + 1)).pos i = w)
    (hfree : ∀ a, ((mkE G mk P h holeIdle).run c0 r).pos a ≠ w)
    (S : ∀ g, g ≠ h → ∀ ha u, u ≠ g → VisitedIO ((mkE G mk P g ha).run c0) (∅ : Finset (Fin k)) u)
    (hwh : w ≠ h) : False := by
  have pre1 : (mkE G mk P v (holeFrom r)).run c0 r = (mkE G mk P h holeIdle).run c0 r :=
    run_prefix c0 (fun t ht => by simp [holeFrom, ht]) r le_rfl
  have pre2 : (mkE G mk P w (holeAt r)).run c0 r = (mkE G mk P h holeIdle).run c0 r :=
    run_prefix c0 (fun t ht => by simp [holeAt, ht.ne]) r le_rfl
  have act1 : ∀ t, r ≤ t → (mkE (k := k) G mk P v (holeFrom r)).active t = true :=
    fun t ht => by simp [Env.active, mkE, holeFrom, ht]
  -- agent `i` is destroyed in both worlds
  have k1 : ((mkE G mk P v (holeFrom r)).run c0 (r + 1)).alive i = false := by
    rw [Env.run_succ, pre1]
    exact hole_kills (by simp [mkE]) (act1 r le_rfl) hv
  have k2 : ((mkE G mk P w (holeAt r)).run c0 (r + 1)).alive i = false := by
    rw [Env.run_succ, pre2]
    refine hole_kills_entering (by simp [mkE]) (by simp [Env.active, mkE, holeAt]) ?_
    have hup : ∀ a, (mkE G mk P w (holeAt r)).up r ((mkE G mk P h holeIdle).run c0 r) a =
        (mkE G mk P h holeIdle).up r ((mkE G mk P h holeIdle).run c0 r) a := by
      intro a
      rw [up_mkE, up_mkE, decide_eq_true (hfree a), show holeIdle.act r = false from rfl]
      simp only [Bool.or_true, Bool.not_false, Bool.true_or]
    rw [dest_congr rfl rfl (res_congr hup i)]
    rw [Env.run_succ] at hw
    simp only [Env.round] at hw
    split_ifs at hw with hu
    · exact hw
    · exact absurd (hv.symm.trans hw) hvw
  have dead : ∀ {E : Env n D k}, (E.run c0 (r + 1)).alive i = false →
      ∀ t, r + 1 ≤ t → (E.run c0 t).alive i = false := by
    intro E h0 t ht
    by_contra hc
    rw [Bool.not_eq_false] at hc
    rw [alive_mono ht hc] at h0
    exact absurd h0 (by simp)
  have A1 := other_alive hk (dead k1) (S v hhv.symm (holeFrom r) h hhv)
  have A2 := other_alive hk (dead k2) (S w hwh (holeAt r) h hwh.symm)
  have pv : ∀ t, r ≤ t → ∀ a, a ≠ i → ((mkE G mk P v (holeFrom r)).run c0 t).pos a ≠ v := by
    intro t ht a ha hp
    have h1 := A1 (t + 1) a ha
    rw [Env.run_succ, hole_kills (by simp [mkE]) (act1 t ht) hp] at h1
    exact absurd h1 (by simp)
  have u1 : ∀ t a, a ≠ i → (mkE G mk P v (holeFrom r)).up t
      ((mkE G mk P v (holeFrom r)).run c0 t) a = true :=
    fun t a ha => up_of_alive_succ (A1 (t + 1) a ha)
  have u2 : ∀ t a, a ≠ i → (mkE G mk P w (holeAt r)).up t
      ((mkE G mk P w (holeAt r)).run c0 t) a = true :=
    fun t a ha => up_of_alive_succ (A2 (t + 1) a ha)
  have ag : ∀ t, r + 1 ≤ t → Agree i v ((mkE G mk P v (holeFrom r)).run c0 t)
      ((mkE G mk P w (holeAt r)).run c0 t) := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base =>
      refine agree_step hk ?_ (u1 r) (u2 r) (fun _ => ?_) (fun _ => ?_) (pv r le_rfl) rfl
      · rw [pre1, pre2]
        exact agree_refl _ _ _
      · rw [pre1]
        exact hv
      · rw [pre2]
        exact hv
    | succ t ht ih =>
      refine agree_step hk ih (u1 t) (u2 t) (fun q => ?_) (fun q => ?_) (pv t (by omega)) rfl
      · have := alive_of_up q
        rw [dead k1 t ht] at this
        exact absurd this (by simp)
      · have := alive_of_up q
        rw [dead k2 t ht] at this
        exact absurd this (by simp)
  obtain ⟨t, ht, a, -, hal, hpos⟩ := S w hwh (holeAt r) v hvw (r + 1)
  have hai : a ≠ i := by
    rintro rfl
    rw [dead k2 t ht] at hal
    exact absurd hal (by simp)
  exact pv t (by omega) a hai (((ag t ht).pos a hai).trans hpos)

/-- **At most two agents that start at one node do not explore an oriented ring with `n ≥ 4`
nodes**, for every marking, every protocol, and every start of the states, boards and pebbles. -/
theorem ring_core (hG : OrientedRing G) (h4 : 4 ≤ n) (hk2 : k ≤ 2) (c0 : Config n k) (h : Fin n)
    (h0 : h.val = 0) (hc : ∀ a, c0.pos a = h)
    (S : ∀ g, g ≠ h → ∀ ha u, u ≠ g →
      VisitedIO ((mkE G mk P g ha).run c0) (∅ : Finset (Fin k)) u) : False := by
  classical
  have ne : ∀ {x y : Fin n}, x.val ≠ y.val → x ≠ y := fun hxy e => hxy (congrArg Fin.val e)
  have hfar : ∃ t, ∃ a, 2 ≤ (((mkE G mk P h holeIdle).run c0 t).pos a).val ∧
      (((mkE G mk P h holeIdle).run c0 t).pos a).val + 2 ≤ n := by
    obtain ⟨t, -, a, -, -, hp⟩ := S ⟨1, by omega⟩ (ne (by simp [h0])) holeIdle ⟨2, by omega⟩
      (ne (by simp)) 0
    rw [run_prefix (g' := h) c0 (fun _ _ => rfl) t le_rfl] at hp
    exact ⟨t, a, by rw [hp], by rw [hp]; exact h4⟩
  obtain ⟨r, ⟨i, hi⟩, hmin⟩ : ∃ r, (∃ a, 2 ≤ (((mkE G mk P h holeIdle).run c0 (r + 1)).pos a).val ∧
      (((mkE G mk P h holeIdle).run c0 (r + 1)).pos a).val + 2 ≤ n) ∧
      ∀ a, ¬ (2 ≤ (((mkE G mk P h holeIdle).run c0 r).pos a).val ∧
        (((mkE G mk P h holeIdle).run c0 r).pos a).val + 2 ≤ n) := by
    have hs := Nat.find_spec hfar
    have hm := fun m => Nat.find_min hfar (m := m)
    generalize Nat.find hfar = s at hs hm
    cases s with
    | zero =>
      obtain ⟨a, ha, -⟩ := hs
      have : ((mkE G mk P h holeIdle).run c0 0).pos a = h := hc a
      rw [this, h0] at ha
      omega
    | succ r => exact ⟨r, hs, fun a ha => hm r (by omega) ⟨a, ha⟩⟩
  have hstep := pos_step hG (mkE G mk P h holeIdle) rfl r ((mkE G mk P h holeIdle).run c0 r) i
  rw [← Env.run_succ] at hstep
  have hmi := hmin i
  have hlt := (((mkE G mk P h holeIdle).run c0 r).pos i).isLt
  have hvh : (((mkE G mk P h holeIdle).run c0 r).pos i).val ≠ 0 := by
    intro hz
    rcases hstep with e | e | e
    · rw [e] at hi
      exact hmi hi
    · rw [hz, Nat.mod_eq_of_lt (by omega)] at e
      omega
    · rw [hz, Nat.mod_eq_of_lt (by omega)] at e
      omega
  refine two_worlds (i := i) (h := h) (r := r) (c0 := c0) ?_ (ne ?_) ?_ rfl rfl ?_ S (ne ?_)
  · intro a b ha hb
    have h1 : a.val ≠ i.val := fun e => ha (Fin.ext e)
    have h2 : b.val ≠ i.val := fun e => hb (Fin.ext e)
    exact Fin.ext (by omega)
  · rw [h0]
    exact fun e => hvh e.symm
  · intro e
    rw [← e] at hi
    exact hmi hi
  · intro a e
    rw [← e] at hi
    exact hmin a hi
  · rw [h0]
    omega

end Core

/-! ## The instances and the rows -/

/-- The instance `w` with home and start `h`, hole `g` and no Byzantine agents. -/
def replace (w : GHInst) (h g : Fin w.n) (hg : g ≠ h) : GHInst where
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
  start _ := h
  start_safe _ := hg.symm

/-- **Two agents fail**: on every ring size `n ≥ 4`, every protocol for at most two agents fails for
some position of the Byzantine black hole, with all agents starting at one node, for every marking and
every pebble supply. -/
theorem two_agents_fail {axes : GHAxes} (hh : axes.hole = .byzantine) (ht : axes.target = none)
    (P : Proto) (w : GHInst) (hG : OrientedRing w.G) (h4 : 4 ≤ w.n) (hk : w.k ≤ 2) :
    ∃ h g, ∃ hg : g ≠ h, ¬ SolvesW axes P (replace w h g hg) := by
  by_contra hcon
  push Not at hcon
  have hn : 0 < w.n := by omega
  refine ring_core (G := w.G) (mk := axes.marking) (P := P) hG h4 hk
    (initConfig axes.marking axes.pebbles P ⟨0, hn⟩ fun _ => ⟨0, hn⟩) ⟨0, hn⟩ rfl
    (fun _ => rfl) ?_
  intro g hg ha u hu
  have hS := hcon ⟨0, hn⟩ g hg ha ∅ advIdle (by simp)
  rw [ht] at hS
  have hV := hS u (ring_reach hG hg.symm hu)
  unfold runOf envOf at hV
  rw [hh] at hV
  exact hV

/-- The row shape, for every variant on rings with a Byzantine black hole and honest agents. -/
theorem question_ring {axes : GHAxes} (hT : axes.topology = .ring) (hh : axes.hole = .byzantine)
    (ht : axes.target = none) (hf : axes.faults = .none) (goal : GHGoal) :
    QuestionOn (assemble axes goal) (fun w => 4 ≤ (assemble axes goal).size w)
      (Bound.atMost (fun _ => 2)) Bound.finite Bound.finite Bound.finite := by
  rintro ⟨alg, ha, -, -, -, ⟨w, hw, h4⟩, hall⟩
  have hadm := admits_iff.1 hw
  have hk : w.1.k ≤ 2 := by
    rw [hadm.1]
    exact ha w
  have hG : OrientedRing w.1.G := by
    have := w.2.1
    rw [hT] at this
    exact this
  obtain ⟨h, g, hg, hno⟩ := two_agents_fail hh ht (alg : GHAlgo).P w.1 hG h4 hk
  have hfit : Fits axes (replace w.1 h g hg) := ⟨w.2.1, fun _ => rfl, fun _ _ => rfl⟩
  refine hno (solves_iff.1 (hall ⟨replace w.1 h g hg, hfit⟩ (admits_iff.2 ⟨hadm.1, hadm.2.1, ?_⟩) h4))
  intro hb
  rw [hf] at hb
  exact absurd hb (by decide)

/-- [Goswami2025Perpetual] Thm 2 p. 5, Cor. 3 p. 6: two co-located agents with whiteboards fail. -/
theorem ring_whiteboards_lb :
    Claims.gray_hole_exploration.obligation_lb_Goswami2025Perpetual_ring_whiteboards_0_at_model :=
  question_ring (axes := axes_ring_whiteboards) rfl rfl rfl rfl ghGoal

/-- [Goswami2025Perpetual] Thm 2 p. 5: two agents with whiteboards fail from a start chosen by the
adversary. -/
theorem ring_whiteboards_scattered_lb :
    Claims.gray_hole_exploration.obligation_lb_Goswami2025Perpetual_ring_whiteboards_scattered_0_at_model :=
  question_ring (axes := axes_ring_whiteboards_scattered) rfl rfl rfl rfl ghGoal

/-- [Goswami2025Perpetual] Cor. 4 p. 6: two co-located agents with pebbles fail. -/
theorem ring_pebbles_lb :
    Claims.gray_hole_exploration.obligation_lb_Goswami2025Perpetual_ring_pebbles_0_at_model :=
  question_ring (axes := axes_ring_pebbles) rfl rfl rfl rfl ghGoal

/-- [Goswami2025Perpetual] Table 1 p. 4, from Thm 2: two co-located agents with face-to-face
communication fail. -/
theorem ring_f2f_lb_goswami :
    Claims.gray_hole_exploration.obligation_lb_Goswami2025Perpetual_ring_f2f_0_at_model :=
  question_ring (axes := axes_ring_f2f) rfl rfl rfl rfl ghGoal

/-- [Bhattacharya2026GrayHole] Thm 4 with `f = 0`: two co-located agents with face-to-face
communication fail. -/
theorem ring_f2f_lb_bhattacharya :
    Claims.gray_hole_exploration.obligation_lb_Bhattacharya2026GrayHole_ring_f2f_1_at_model :=
  question_ring (axes := axes_ring_f2f) rfl rfl rfl rfl ghGoal

end MobilityMatters.Survey.GrayHoleExploration.Rows.RingTwoAgents

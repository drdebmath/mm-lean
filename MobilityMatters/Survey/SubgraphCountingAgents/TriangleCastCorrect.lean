module

public import MobilityMatters.Survey.SubgraphCountingAgents.TriangleVerifyParts

@[expose] public section

/-!
# Soundness and completeness of the verify forest verdict

[Chand2026Triangle] §IV (PDF page 7, Algorithm 2): the verdict of the two-round tree
communication pattern (convergecast of the flags by depth, root decision, broadcast) over the
forest given by the build data.  The statement is about the forest and the connected graph only.

* Soundness: from an accepted root, the accumulator is true at every agent with that leader
  (induction on depth along `EpInv`); raised flags (`ChkSound`) make the leader set closed under
  adjacency, so by connectivity and bijective homes it covers every agent; then the parent ports
  and child counts form a `SpanTree` and every verdict is true.  Otherwise every verdict is false.
* Completeness: with every flag raised, the leader is constant along edges, hence common; a root
  of that leader exists by descending along parents; the accumulator is true everywhere by downward
  induction on `N - depth`; hence every verdict is true.

| Source | Lean name | Status |
|---|---|---|
| [Chand2026Triangle] §IV | `cast_forest_correct` | PROVED |
-/

namespace MobilityMatters.Survey.SubgraphCountingAgents.TriangleCastCorrect

open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.SubgraphCountingAgents.TriangleSpec
open MobilityMatters.Survey.SubgraphCountingAgents.TrianglePhases
open MobilityMatters.Survey.SubgraphCountingAgents.TriangleSetupPhases
open MobilityMatters.Survey.SubgraphCountingAgents.TriangleEpochParts
open MobilityMatters.Survey.SubgraphCountingAgents.TriangleVerifyParts

theorem cast_forest_correct (w : GraphAgentInstance) {k N : ℕ} (home : Fin k → Fin w.n)
    (lab : Fin k → ℕ) (dat : Fin k → EpData w.D) (flag acc ok : Fin k → Bool)
    (cnt : Fin k → ℕ) (hn : 2 ≤ w.n) (hconn : w.H.Connected)
    (hbij : Function.Bijective home) (hlab : Function.Injective lab)
    (hinv : EpInv w home lab dat) (hchk : ChkSound w home N dat flag)
    (hflag : ∀ i, acc i = true → flag i = true)
    (hup : ∀ i L d p, dat i = some (L, d, p) → d < N →
      (acc i = true ↔ flag i = true ∧
        ∀ a q, (dat a).bind (fun x => x.2.2) = some q →
          w.G.nbr (home a) q = home i → acc a = true) ∧
      cnt i = (Finset.univ.filter fun a =>
        ∃ q, (dat a).bind (fun x => x.2.2) = some q ∧ w.G.nbr (home a) q = home i).card)
    (hdown : ∀ i, ok i = true ↔
      ∃ L d p r, dat i = some (L, d, p) ∧ d ≤ N ∧
        dat r = some (L, 0, none) ∧ acc r = true) :
    ((∀ i, ok i = false) ∨
      SpanTree w home (fun i => (dat i).bind (fun x => x.2.2)) cnt ∧ ∀ i, ok i = true) ∧
    ((∀ i, flag i = true) → ∀ i, ok i = true) := by
  classical
  have hinj := hbij.1
  -- a child of `i` has the leader of `i` and depth one more
  have child : ∀ a i L d p q, (dat a).bind (fun x => x.2.2) = some q →
      w.G.nbr (home a) q = home i → dat i = some (L, d, p) →
      ∃ p', dat a = some (L, d + 1, p') := by
    intro a i L d p q hq hnb hi
    rcases ha : dat a with _ | ⟨La, da, pa⟩
    · rw [ha] at hq; simp at hq
    · rw [ha] at hq
      have hq' : pa = some q := by simpa using hq
      obtain ⟨h1, -, h3⟩ := hinv a La da pa ha
      obtain ⟨-, i', hi', p', hd⟩ := h3 q hq'
      have hii : i' = i := hinj (hi'.trans hnb)
      subst hii
      rw [hi] at hd
      simp only [Option.some.injEq, Prod.mk.injEq] at hd
      obtain ⟨rfl, rfl, -⟩ := hd
      have hda : da ≠ 0 := fun h0 => by rw [h1.mpr h0] at hq'; simp at hq'
      have he : da - 1 + 1 = da := by omega
      exact ⟨pa, by rw [he]⟩
  -- a non-root has a parent of the same leader and depth one less
  have parent : ∀ a L d p, dat a = some (L, d + 1, p) →
      ∃ i' p', dat i' = some (L, d, p') ∧ ∃ q, (dat a).bind (fun x => x.2.2) = some q ∧
        w.G.nbr (home a) q = home i' := by
    intro a L d p ha
    obtain ⟨h1, -, h3⟩ := hinv a L (d + 1) p ha
    obtain ⟨q, rfl⟩ : ∃ q, p = some q := by
      cases p with
      | none => exact absurd (h1.mp rfl) (Nat.succ_ne_zero d)
      | some q => exact ⟨q, rfl⟩
    obtain ⟨-, i', hi', p', hd⟩ := h3 q rfl
    exact ⟨i', p', by simpa using hd, q, by simp [ha], hi'.symm⟩
  -- a predicate closed along ports covers every agent
  have spread : ∀ P : Fin k → Prop, (∃ a, P a) →
      (∀ a, P a → ∀ q : Fin w.D, q.val < w.G.degree (home a) →
        ∃ b, home b = w.G.nbr (home a) q ∧ P b) → ∀ a, P a := by
    intro P hP0 hstep a
    obtain ⟨a0, h0⟩ := hP0
    have key : ∀ u v (pw : w.H.Walk u v), (∃ b, home b = u ∧ P b) →
        ∃ b, home b = v ∧ P b := by
      intro u v pw
      induction pw with
      | nil => exact id
      | cons hadj _ ih =>
        rintro ⟨b, hbu, hb⟩
        rw [← hbu] at hadj
        obtain ⟨q, hq, hnb⟩ := (w.compat _ _).mp hadj
        obtain ⟨b', hb', hP⟩ := hstep b hb q hq
        exact ih ⟨b', hb'.trans hnb, hP⟩
    obtain ⟨pw⟩ := hconn.preconnected (home a0) (home a)
    obtain ⟨b, hb, hP⟩ := key _ _ pw ⟨a0, rfl, h0⟩
    rwa [← hinj hb]
  have dltN : ∀ i L d p, flag i = true → dat i = some (L, d, p) → d < N := by
    intro i L d p hf hd
    obtain ⟨L', d', p', hd', hlt, -⟩ := hchk i hf
    rw [hd] at hd'
    simp only [Option.some.injEq, Prod.mk.injEq] at hd'
    obtain ⟨-, rfl, -⟩ := hd'
    exact hlt
  have nbrL : ∀ i L d p, flag i = true → dat i = some (L, d, p) →
      ∀ q : Fin w.D, q.val < w.G.degree (home i) →
        ∃ b, home b = w.G.nbr (home i) q ∧ ∃ d' p', dat b = some (L, d', p') := by
    intro i L d p hf hd q hq
    obtain ⟨L', d', p', hd', -, hnb⟩ := hchk i hf
    rw [hd] at hd'
    simp only [Option.some.injEq, Prod.mk.injEq] at hd'
    obtain ⟨rfl, -, -⟩ := hd'
    exact hnb q hq
  have accChild : ∀ i L d p, dat i = some (L, d, p) → acc i = true →
      ∀ a q, (dat a).bind (fun x => x.2.2) = some q → w.G.nbr (home a) q = home i →
        acc a = true := by
    intro i L d p hd ha
    exact ((hup i L d p hd (dltN i L d p (hflag i ha) hd)).1.mp ha).2
  have okAll : ∀ L r, dat r = some (L, 0, none) → acc r = true →
      (∀ a, ∃ d p, dat a = some (L, d, p)) → (∀ a, flag a = true) → ∀ i, ok i = true := by
    intro L r hr hacc hall hf i
    obtain ⟨d, p, hd⟩ := hall i
    exact (hdown i).mpr ⟨L, d, p, r, hd, (dltN i L d p (hf i) hd).le, hr, hacc⟩
  have hpar : ∀ i L d p, dat i = some (L, d, p) → (dat i).bind (fun x => x.2.2) = p :=
    fun i L d p h => by simp [h]
  obtain ⟨depth, hdepth⟩ : ∃ depth : Fin k → ℕ,
      ∀ i L d p, dat i = some (L, d, p) → depth i = d :=
    ⟨fun i => ((dat i).map (fun x => x.2.1)).getD 0, fun i L d p h => by simp [h]⟩
  refine ⟨?_, fun hf => ?_⟩
  · by_cases hex : ∃ i, ok i = true
    · right
      obtain ⟨i0, hi0⟩ := hex
      obtain ⟨L, d0, p0, r, -, -, hr, hacc⟩ := (hdown i0).mp hi0
      have claimA : ∀ d a p, dat a = some (L, d, p) → acc a = true := by
        intro d
        induction d with
        | zero =>
          intro a p ha
          have h1 := (hinv a L 0 p ha).2.1 rfl
          have h2 := (hinv r L 0 none hr).2.1 rfl
          rw [hlab (h1.symm.trans h2)]
          exact hacc
        | succ d ih =>
          intro a p ha
          obtain ⟨i', p', hi', q, hq, hnb⟩ := parent a L d p ha
          exact accChild i' L d p' hi' (ih i' p' hi') a q hq hnb
      have hall : ∀ a, ∃ d p, dat a = some (L, d, p) := by
        refine spread (fun a => ∃ d p, dat a = some (L, d, p)) ⟨r, 0, none, hr⟩ ?_
        rintro a ⟨d, p, ha⟩ q hq
        exact nbrL a L d p (hflag a (claimA d a p ha)) ha q hq
      have hfl : ∀ a, flag a = true := fun a => by
        obtain ⟨d, p, ha⟩ := hall a
        exact hflag a (claimA d a p ha)
      refine ⟨⟨⟨depth, fun i => ?_⟩, ⟨r, ?_, fun j hj => ?_⟩, fun i => ?_⟩,
        okAll L r hr hacc hall hfl⟩
      · obtain ⟨d, p, hd⟩ := hall i
        obtain ⟨h1, -, h3⟩ := hinv i L d p hd
        try dsimp only
        rw [hpar i L d p hd, hdepth i L d p hd]
        refine ⟨h1, fun q hq => ⟨(h3 q hq).1, ?_⟩⟩
        obtain ⟨-, j, hj, p', hdj⟩ := h3 q hq
        have hd0 : d ≠ 0 := fun h0 => by rw [h1.mpr h0] at hq; simp at hq
        exact ⟨j, hj, by rw [hdepth j L (d - 1) p' hdj]; omega⟩
      · simp [hr]
      · obtain ⟨d, p, hd⟩ := hall j
        try dsimp only at hj
        rw [hpar j L d p hd] at hj
        have h0 := (hinv j L d p hd).1.mp hj
        subst h0
        exact hlab (((hinv j L 0 p hd).2.1 rfl).symm.trans ((hinv r L 0 none hr).2.1 rfl))
      · obtain ⟨d, p, hd⟩ := hall i
        exact (hup i L d p hd (dltN i L d p (hfl i) hd)).2
    · left
      intro i
      cases h : ok i with
      | false => rfl
      | true => exact absurd ⟨i, h⟩ hex
  · obtain ⟨a0, -⟩ := hbij.2 ⟨0, by omega⟩
    obtain ⟨L, d0, p0, h0, -, -⟩ := hchk a0 (hf a0)
    have hall : ∀ a, ∃ d p, dat a = some (L, d, p) := by
      refine spread (fun a => ∃ d p, dat a = some (L, d, p)) ⟨a0, d0, p0, h0⟩ ?_
      rintro a ⟨d, p, ha⟩ q hq
      exact nbrL a L d p (hf a) ha q hq
    have hroot : ∀ d a p, dat a = some (L, d, p) → ∃ r, dat r = some (L, 0, none) := by
      intro d
      induction d with
      | zero =>
        intro a p ha
        have hp := (hinv a L 0 p ha).1.mpr rfl
        subst hp
        exact ⟨a, ha⟩
      | succ d ih =>
        intro a p ha
        obtain ⟨i', p', hi', -⟩ := parent a L d p ha
        exact ih i' p' hi'
    obtain ⟨r, hr⟩ := hroot d0 a0 p0 h0
    have hacc : ∀ m a L d p, dat a = some (L, d, p) → N - d ≤ m → acc a = true := by
      intro m
      induction m with
      | zero =>
        intro a L d p ha hm
        have := dltN a L d p (hf a) ha
        omega
      | succ m ih =>
        intro a L d p ha hm
        have hlt := dltN a L d p (hf a) ha
        refine (hup a L d p ha hlt).1.mpr ⟨hf a, fun c q hq hnb => ?_⟩
        obtain ⟨p', hc⟩ := child c a L d p q hq hnb ha
        exact ih c L (d + 1) p' hc (by omega)
    exact okAll L r hr (hacc N r L 0 none hr (by omega)) hall hf

end MobilityMatters.Survey.SubgraphCountingAgents.TriangleCastCorrect

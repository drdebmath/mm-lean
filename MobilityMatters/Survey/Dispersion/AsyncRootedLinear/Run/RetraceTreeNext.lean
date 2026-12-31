module

public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.Barrier
public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.RetraceTree
public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.RetraceFreeze
public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.RetraceTreeStart
public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.RetraceTreeNextArrive
public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.RetraceTreeNextHomes

@[expose] public section

/-!
# Runs of `rootedRule`: one Retrace step is one abstract Retrace move (hub task 3674 split)

Between consecutive Retrace entries the members record one `decideRet` decision and execute it
(`RetraceStep.lean`, `RS.Ph`); the least-label settled agent at the new node is the child at port
`want - 1` (kind `4`) or the parent (kind `5`, carry `sib`), by the home geometry of the records.

| source | Lean name | status |
|---|---|---|
| [Pattanayak2025OptimalAsync] Alg. 5/6, Thm 2 p. 19, for `rootedRule` (task 3704), from `RT.arrive` (#4039) and `RT.homes` (#4040) via `RT.step_core` | `RT.next_step` | PROVED here (both subtasks sorry-free at the 21 Dec build) |

Model: fair SSYNC atomic LCM (finding A1), co-located lights only.
-/

namespace MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run

open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.Dispersion.AsyncLinearTimeSpec
open MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Rule

/-- The first Retrace entry predicate at round `w` (helper). -/
abbrev RT.Entry {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (w : ℕ) : Prop :=
  ¬ Barrier R w ∧ Barrier R (w + 1) ∧
    ∀ i, IsMember R (w + 1) i → (decode (R.lt (w + 1) i).reg).mode ≠ 0

/-- Agent `a` has a home at the first Retrace entry `u0` (role `1` or `3` at `u0 + 1`) (helper). -/
abbrev RT.Home {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (u0 : ℕ) (a : Fin k) :
    Prop :=
  (R.lt (u0 + 1) a).mem.data.val = 1 ∨ (R.lt (u0 + 1) a).mem.data.val = 3

/-- `o` is the settled agent of least label at the node of `i` at round `t` (helper). -/
abbrev RT.Least {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ) (i o : Fin k) :
    Prop :=
  (R.lt t o).mem.data.val = 1 ∧ R.pos t o = R.pos t i ∧
    ∀ a, (R.lt t a).mem.data.val = 1 → R.pos t a = R.pos t i → R.lab o ≤ R.lab a

/-- The mode invariant at a Retrace entry (helper): mode `1`, or mode `2` with the carried pointer
the sibling record of a child of the owner. -/
abbrev RT.ModeOk {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (u0 : ℕ)
    (par sib : ℕ → ℕ) (t : ℕ) (i o : Fin k) : Prop :=
  (decode (R.lt t i).reg).mode = 1 ∨
    ((decode (R.lt t i).reg).mode = 2 ∧
      ∃ c ∈ (Finset.univ.filter (fun a => (R.lt (u0 + 1) a).mem.data.val = 1 ∨
          (R.lt (u0 + 1) a).mem.data.val = 3)).image R.lab,
        par c = R.lab o + 1 ∧ (decode (R.lt t i).reg).carry = sib c)

theorem RT.mem_lbl {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (u0 : ℕ) {a : Fin k}
    (h : RT.Home R u0 a) :
    R.lab a ∈ (Finset.univ.filter (fun a => (R.lt (u0 + 1) a).mem.data.val = 1 ∨
      (R.lt (u0 + 1) a).mem.data.val = 3)).image R.lab :=
  Finset.mem_image.2 ⟨a, Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩, rfl⟩

theorem RT.of_lbl {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (u0 : ℕ) {l : ℕ}
    (h : l ∈ (Finset.univ.filter (fun a => (R.lt (u0 + 1) a).mem.data.val = 1 ∨
      (R.lt (u0 + 1) a).mem.data.val = 3)).image R.lab) :
    ∃ a, RT.Home R u0 a ∧ R.lab a = l := by
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 h
  exact ⟨a, (Finset.mem_filter.1 ha).2, rfl⟩

/-- One Retrace step on the abstract walk, given the tree, the homes and the mode invariant. -/
theorem RT.step_core {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) {t0 : ℕ} (hinit : InitState R t0) {u0 : ℕ}
    (hu0 : t0 ≤ u0) (hE0 : RT.Entry R u0)
    (par pAt last sib : ℕ → ℕ)
    (hpar : ∀ i, par (R.lab i) = (decode (R.lt (u0 + 1) i).reg).par)
    (hpAt : ∀ i, pAt (R.lab i) = (decode (R.lt (u0 + 1) i).reg).pAt)
    (hlast : ∀ i, last (R.lab i) = (decode (R.lt (u0 + 1) i).reg).last)
    (hsib : ∀ i, sib (R.lab i) = (decode (R.lt (u0 + 1) i).reg).sib)
    {τ : ℕ → ℕ}
    (hT : RW.DfsTree ((Finset.univ.filter (fun a => (R.lt (u0 + 1) a).mem.data.val = 1 ∨
        (R.lt (u0 + 1) a).mem.data.val = 3)).image R.lab) τ par pAt last sib)
    (home : Fin k → Fin n)
    (hh1 : ∀ x, u0 + 1 ≤ x → ∀ a, (R.lt x a).mem.data.val = 1 → R.pos x a = home a)
    (hh2 : ∀ a b, RT.Home R u0 a → RT.Home R u0 b → home a = home b → a = b)
    (hh3 : ∀ a, RT.Home R u0 a → 0 < (decode (R.lt (u0 + 1) a).reg).par →
        ∃ b, RT.Home R u0 b ∧ R.lab b + 1 = (decode (R.lt (u0 + 1) a).reg).par ∧
          (∃ h : (decode (R.lt (u0 + 1) a).reg).pAt < D,
            R.G.nbr (home b) ⟨(decode (R.lt (u0 + 1) a).reg).pAt, h⟩ = home a) ∧
          (∃ h : (decode (R.lt (u0 + 1) a).reg).pPort < D,
            R.G.nbr (home a) ⟨(decode (R.lt (u0 + 1) a).reg).pPort, h⟩ = home b))
    {u v : ℕ} (hu : u0 ≤ u) (huv : u < v) (hEu : RT.Entry R u) (hEv : RT.Entry R v)
    (hno : ∀ w, u < w → w < v → ¬ RT.Entry R w)
    (i o : Fin k) (hi : IsMember R (u + 1) i) (ho : RT.Least R (u + 1) i o)
    (hmi : RT.ModeOk R u0 par sib (u + 1) i o) :
    ∀ j, IsMember R (v + 1) j → ∃ o', RT.Least R (v + 1) j o' ∧
      RW.Next ((Finset.univ.filter (fun a => (R.lt (u0 + 1) a).mem.data.val = 1 ∨
          (R.lt (u0 + 1) a).mem.data.val = 3)).image R.lab) par pAt last sib
        (R.lab o, (decode (R.lt (u + 1) i).reg).mode, (decode (R.lt (u + 1) i).reg).carry)
        (R.lab o', (decode (R.lt (v + 1) j).reg).mode, (decode (R.lt (v + 1) j).reg).carry) ∧
      RT.ModeOk R u0 par sib (v + 1) j o' := by
  intro j hj
  have FR := RT.freeze R hroot hinit hu0 hE0
  obtain ⟨ho1, hox, homin⟩ := ho
  obtain ⟨hstay, hcase⟩ :=
    RT.arrive R hroot hinit hu0 hE0 hu huv hEu hEv hno i o hi ho1 hox homin
  have hu1 : u0 + 1 ≤ u + 1 := by omega
  have hHome : ∀ a, ((R.lt (u + 1) a).mem.data.val = 1 ∨ (R.lt (u + 1) a).mem.data.val = 3) →
      RT.Home R u0 a := fun a h => (FR (u + 1) hu1 a).2.2.2.2.2.1.1 h
  have hHome' : ∀ a, RT.Home R u0 a →
      ((R.lt (u + 1) a).mem.data.val = 1 ∨ (R.lt (u + 1) a).mem.data.val = 3) :=
    fun a h => (FR (u + 1) hu1 a).2.2.2.2.2.1.2 h
  have hFpar : ∀ a, (decode (R.lt (u + 1) a).reg).par = (decode (R.lt (u0 + 1) a).reg).par :=
    fun a => (FR (u + 1) hu1 a).1
  have hFpAt : ∀ a, (decode (R.lt (u + 1) a).reg).pAt = (decode (R.lt (u0 + 1) a).reg).pAt :=
    fun a => (FR (u + 1) hu1 a).2.1
  have hFpPort : ∀ a,
      (decode (R.lt (u + 1) a).reg).pPort = (decode (R.lt (u0 + 1) a).reg).pPort :=
    fun a => (FR (u + 1) hu1 a).2.2.1
  have hFlast : ∀ a, (decode (R.lt (u + 1) a).reg).last = (decode (R.lt (u0 + 1) a).reg).last :=
    fun a => (FR (u + 1) hu1 a).2.2.2.1
  have hFsib : ∀ a, (decode (R.lt (u + 1) a).reg).sib = (decode (R.lt (u0 + 1) a).reg).sib :=
    fun a => (FR (u + 1) hu1 a).2.2.2.2.1
  have hoH : RT.Home R u0 o := hHome o (Or.inl ho1)
  have hxo : home o = R.pos (u + 1) i := by rw [← hh1 (u + 1) hu1 o ho1, hox]
  have hwant : (if (decode (R.lt (u + 1) i).reg).mode = 1 then last (R.lab o)
      else (decode (R.lt (u + 1) i).reg).carry) = RT.want R u i o := by
    unfold RT.want
    rw [hlast o, hFlast o]
  rcases hcase with ⟨hwp, hP, hall⟩ | ⟨hw0, hpo, hP, hall⟩
  · -- a move down to the child at port `want - 1`
    obtain ⟨c, hcH, hcp, hca⟩ : ∃ c, RT.Home R u0 c ∧ par (R.lab c) = R.lab o + 1 ∧
        pAt (R.lab c) = RT.want R u i o - 1 := by
      by_cases hm1 : (decode (R.lt (u + 1) i).reg).mode = 1
      · have hl : RT.want R u i o = last (R.lab o) := by
          unfold RT.want
          rw [ite_eq_left hm1, hlast o, hFlast o]
        obtain ⟨l, hl', h1, h2, -⟩ := hT.2.2.2.2.1 (R.lab o) (RT.mem_lbl R u0 hoH) (by omega)
        obtain ⟨c, hcH, rfl⟩ := RT.of_lbl R u0 hl'
        exact ⟨c, hcH, h1, by rw [h2, hl]⟩
      · rcases hmi with h | ⟨-, c', hc', hc'p, hcar⟩
        · exact absurd h hm1
        have hl : RT.want R u i o = sib c' := by
          unfold RT.want
          rw [ite_eq_right hm1, hcar]
        obtain ⟨l, hl', h1, h2, -⟩ := hT.2.2.2.2.2.2 c' hc' (by omega) (by omega)
        obtain ⟨c, hcH, rfl⟩ := RT.of_lbl R u0 hl'
        exact ⟨c, hcH, by rw [h1, hc'p], by rw [h2, hl]⟩
    have hcpar0 : (decode (R.lt (u0 + 1) c).reg).par = R.lab o + 1 := by rw [← hpar c]; exact hcp
    have hcpa0 : (decode (R.lt (u0 + 1) c).reg).pAt = RT.want R u i o - 1 := by
      rw [← hpAt c]; exact hca
    obtain ⟨b, -, hbl, ⟨h1, hnb⟩, -⟩ := hh3 c hcH (by omega)
    have hbo : b = o := R.hlab (by omega)
    rw [hbo, hxo] at hnb
    have hyc : R.G.nbr (R.pos (u + 1) i) ⟨RT.want R u i o - 1, hP⟩ = home c := by
      have e : (⟨RT.want R u i o - 1, hP⟩ : Fin D) = ⟨(decode (R.lt (u0 + 1) c).reg).pAt, h1⟩ :=
        Fin.mk.inj_iff.mpr hcpa0.symm
      rw [e]; exact hnb
    obtain ⟨hpj, hmj, hset, hhelp⟩ := hall j hj
    have hy : R.pos (v + 1) j = home c := hpj.trans hyc
    have honly : ∀ a, (R.lt (v + 1) a).mem.data.val = 1 → R.pos (v + 1) a = R.pos (v + 1) j →
        a = c := by
      intro a ha1 hay
      rcases hset a ha1 hay with h1' | ⟨h3, hap, hapa⟩
      · have e : home a = home c := by
          rw [← hh1 (u + 1) hu1 a h1', ← (hstay a h1').2, hay, hy]
        exact hh2 a c (hHome a (Or.inl h1')) hcH e
      · have haH := hHome a (Or.inr h3)
        have e := hT.2.2.1 (R.lab a) (RT.mem_lbl R u0 haH) (R.lab c) (RT.mem_lbl R u0 hcH)
          (by rw [hpar a, hpar c, ← hFpar a, hap, hcpar0])
          (by rw [hpar a, ← hFpar a, hap]; omega)
          (by rw [hpAt a, hpAt c, ← hFpAt a, hapa, hcpa0])
        exact R.hlab e
    have hcset : (R.lt (v + 1) c).mem.data.val = 1 ∧ R.pos (v + 1) c = R.pos (v + 1) j := by
      rcases hHome' c hcH with h1' | h3
      · refine ⟨(hstay c h1').1, ?_⟩
        rw [(hstay c h1').2, hh1 (u + 1) hu1 c h1', hy]
      · obtain ⟨a, -, -, -, ha1, hay⟩ :=
          hhelp ⟨c, h3, by rw [hFpar c, hcpar0], by rw [hFpAt c, hcpa0]⟩
        have hac := honly a ha1 hay
        rw [hac] at ha1 hay
        exact ⟨ha1, hay⟩
    refine ⟨c, ⟨hcset.1, hcset.2, fun a ha1 hay =>
      le_of_eq (congrArg R.lab (honly a ha1 hay)).symm⟩, ?_, Or.inl hmj⟩
    unfold RW.Next
    dsimp only
    by_cases hm : (decode (R.lt (u + 1) i).reg).mode = 1
    · have e : RT.want R u i o = last (R.lab o) := by rw [← hwant, ite_eq_left hm]
      simp only [hm, ↓reduceIte]
      exact Or.inl ⟨by omega, RT.mem_lbl R u0 hcH, hcp, by rw [hca, e], hmj⟩
    · have e : RT.want R u i o = (decode (R.lt (u + 1) i).reg).carry := by
        rw [← hwant, ite_eq_right hm]
      simp only [hm, ↓reduceIte]
      exact Or.inl ⟨by omega, RT.mem_lbl R u0 hcH, hcp, by rw [hca, e], hmj⟩
  · -- a move up to the parent
    have hpo0 : 0 < (decode (R.lt (u0 + 1) o).reg).par := by rw [← hFpar o]; exact hpo
    obtain ⟨b, hbH, hbl, -, ⟨h2, hnb⟩⟩ := hh3 o hoH hpo0
    have hyb : R.G.nbr (R.pos (u + 1) i) ⟨(decode (R.lt (u + 1) o).reg).pPort, hP⟩ = home b := by
      have e : (⟨(decode (R.lt (u + 1) o).reg).pPort, hP⟩ : Fin D) =
          ⟨(decode (R.lt (u0 + 1) o).reg).pPort, h2⟩ := Fin.mk.inj_iff.mpr (hFpPort o)
      rw [e, ← hxo]; exact hnb
    obtain ⟨hpj, hmj, hcj, hset, hhelp⟩ := hall j hj
    have hy : R.pos (v + 1) j = home b := hpj.trans hyb
    have honly : ∀ a, (R.lt (v + 1) a).mem.data.val = 1 → R.pos (v + 1) a = R.pos (v + 1) j →
        a = b := by
      intro a ha1 hay
      rcases hset a ha1 hay with h1' | ⟨-, hal⟩
      · have e : home a = home b := by
          rw [← hh1 (u + 1) hu1 a h1', ← (hstay a h1').2, hay, hy]
        exact hh2 a b (hHome a (Or.inl h1')) hbH e
      · rw [hFpar o] at hal
        exact R.hlab (by omega)
    have hbset : (R.lt (v + 1) b).mem.data.val = 1 ∧ R.pos (v + 1) b = R.pos (v + 1) j := by
      rcases hHome' b hbH with h1' | h3
      · refine ⟨(hstay b h1').1, ?_⟩
        rw [(hstay b h1').2, hh1 (u + 1) hu1 b h1', hy]
      · obtain ⟨a, -, -, ha1, hay⟩ := hhelp ⟨b, h3, by rw [hFpar o]; exact hbl⟩
        have hab := honly a ha1 hay
        rw [hab] at ha1 hay
        exact ⟨ha1, hay⟩
    have hP' : 0 < par (R.lab o) := by rw [hpar o]; exact hpo0
    have hbl' : R.lab b + 1 = par (R.lab o) := by rw [hpar o]; exact hbl
    have hcar : (decode (R.lt (v + 1) j).reg).carry = sib (R.lab o) := by
      rw [hsib o, ← hFsib o]; exact hcj
    refine ⟨b, ⟨hbset.1, hbset.2, fun a ha1 hay =>
      le_of_eq (congrArg R.lab (honly a ha1 hay)).symm⟩, ?_,
      Or.inr ⟨hmj, R.lab o, RT.mem_lbl R u0 hoH, hbl'.symm, hcar⟩⟩
    unfold RW.Next
    dsimp only
    by_cases hm : (decode (R.lt (u + 1) i).reg).mode = 1
    · have e : RT.want R u i o = last (R.lab o) := by rw [← hwant, ite_eq_left hm]
      simp only [hm, ↓reduceIte]
      exact Or.inr ⟨by omega, hP', hbl', hmj, hcar⟩
    · have e : RT.want R u i o = (decode (R.lt (u + 1) i).reg).carry := by
        rw [← hwant, ite_eq_right hm]
      simp only [hm, ↓reduceIte]
      exact Or.inr ⟨by omega, hP', hbl', hmj, hcar⟩

/-- **One Retrace step.** Between consecutive Retrace entries `u < v` (`u0 ≤ u`, `u0` the first),
the state `(least-label settled agent at the group's node, mode, carry)` makes one `RW.Next` step on
the records frozen at `u0 + 1`: a `decideRet` move down (kind `4`) or up (kind `5`). -/
theorem RT.next_step {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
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
    (hsib : ∀ i, sib (R.lab i) = (decode (R.lt (u0 + 1) i).reg).sib)
    {u v : ℕ} (hu : u0 ≤ u) (huv : u < v)
    (hEu : ¬ Barrier R u ∧ Barrier R (u + 1) ∧
      ∀ i, IsMember R (u + 1) i → (decode (R.lt (u + 1) i).reg).mode ≠ 0)
    (hEv : ¬ Barrier R v ∧ Barrier R (v + 1) ∧
      ∀ i, IsMember R (v + 1) i → (decode (R.lt (v + 1) i).reg).mode ≠ 0)
    (hno : ∀ w, u < w → w < v → ¬ (¬ Barrier R w ∧ Barrier R (w + 1) ∧
      ∀ i, IsMember R (w + 1) i → (decode (R.lt (w + 1) i).reg).mode ≠ 0))
    (i j : Fin k) (hi : IsMember R (u + 1) i) (hj : IsMember R (v + 1) j) :
    ∃ o o',
      ((R.lt (u + 1) o).mem.data.val = 1 ∧ R.pos (u + 1) o = R.pos (u + 1) i ∧
        ∀ a, (R.lt (u + 1) a).mem.data.val = 1 → R.pos (u + 1) a = R.pos (u + 1) i →
          R.lab o ≤ R.lab a) ∧
      ((R.lt (v + 1) o').mem.data.val = 1 ∧ R.pos (v + 1) o' = R.pos (v + 1) j ∧
        ∀ a, (R.lt (v + 1) a).mem.data.val = 1 → R.pos (v + 1) a = R.pos (v + 1) j →
          R.lab o' ≤ R.lab a) ∧
      RW.Next ((Finset.univ.filter (fun a => (R.lt (u0 + 1) a).mem.data.val = 1 ∨
          (R.lt (u0 + 1) a).mem.data.val = 3)).image R.lab) par pAt last sib
        (R.lab o, (decode (R.lt (u + 1) i).reg).mode, (decode (R.lt (u + 1) i).reg).carry)
        (R.lab o', (decode (R.lt (v + 1) j).reg).mode, (decode (R.lt (v + 1) j).reg).carry) := by
  obtain ⟨τ, hT, hst⟩ :=
    RT.start_tree R hroot hinit hu0 hE0 hfirst par pAt last sib hpar hpAt hlast hsib
  obtain ⟨home, hh1, hh2, hh3⟩ := RT.homes R hroot hinit hu0 hE0
  -- the mode invariant at every Retrace entry, by induction over the rounds
  have hall : ∀ N, u0 ≤ N → ∃ w, u0 ≤ w ∧ w ≤ N ∧ RT.Entry R w ∧
      (∀ i, IsMember R (w + 1) i → ∃ o, RT.Least R (w + 1) i o ∧
        RT.ModeOk R u0 par sib (w + 1) i o) ∧
      ∀ w', w < w' → w' ≤ N → ¬ RT.Entry R w' := by
    intro N hN
    induction N, hN using Nat.le_induction with
    | base =>
      refine ⟨u0, le_rfl, le_rfl, hE0, fun i hi => ?_, fun w' h1 h2 => absurd h2 (by omega)⟩
      obtain ⟨hm1, o, ho, -⟩ := hst i hi
      exact ⟨o, ho, Or.inl hm1⟩
    | succ N hN ih =>
      obtain ⟨w, hw0, hwN, hEw, hinv, hnone⟩ := ih
      by_cases hE : RT.Entry R (N + 1)
      · refine ⟨N + 1, by omega, le_rfl, hE, fun j hj => ?_,
          fun w' h1 h2 => absurd h2 (by omega)⟩
        obtain ⟨i, hi⟩ := hEw.2.1.1
        obtain ⟨o, ho, hmo⟩ := hinv i hi
        obtain ⟨o', ho', -, hm'⟩ := RT.step_core R hroot hinit hu0 hE0 par pAt last sib hpar hpAt
          hlast hsib hT home hh1 hh2 hh3 hw0 (by omega) hEw hE
          (fun w' h1 h2 => hnone w' h1 (by omega)) i o hi ho hmo j hj
        exact ⟨o', ho', hm'⟩
      · refine ⟨w, hw0, by omega, hEw, hinv, fun w' h1 h2 => ?_⟩
        rcases Nat.lt_or_ge w' (N + 1) with h | h
        · exact hnone w' h1 (by omega)
        · rw [show w' = N + 1 by omega]; exact hE
  obtain ⟨w, -, hwu, -, hinv, hnone⟩ := hall u hu
  have hwu' : w = u := by
    by_contra hne
    exact hnone u (by omega) le_rfl hEu
  rw [hwu'] at hinv
  obtain ⟨o, ho, hmo⟩ := hinv i hi
  obtain ⟨o', ho', hnext, -⟩ := RT.step_core R hroot hinit hu0 hE0 par pAt last sib hpar hpAt
    hlast hsib hT home hh1 hh2 hh3 hu huv hEu hEv hno i o hi ho hmo j hj
  exact ⟨o, o', ho, ho', hnext⟩

end MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run

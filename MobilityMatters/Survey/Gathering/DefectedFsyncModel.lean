module

public import MobilityMatters.Survey.Gathering.DefectedAdversarialFsync
public import MobilityMatters.Formalization.Claims.Gathering.DefectedFsync
public import MobilityMatters.Plane.GoToCentre

@[expose] public section

/-!
# The variant `defected_fsync` of the family `gathering`: the model, and Algorithm 1 (hub task 7283)

**Model.** `model_defected_fsync` is the accepted leaf model of hub task 817
(`Survey/Gathering/DefectedAdversarialFsync.lean`) at the assumptions the survey records. It adds no
semantics: rigid FSYNC rounds of the adversarial `(n, n - 2)`-defected view with weak multiplicity
detection, arbitrary starts, frames re-chosen every round (engine finding D1, so an upper row says
more than the source, whose robots keep their frame).

**Algorithm.** `algorithm1` is Algorithm 1 of [Kim2023Gathering] (OPODIS 2022, LIPIcs 253:14),
p. 14:6. Its four lines are the four fields of `SecProgram`; the last field is asked only of a robot
that sees at least three points. Everything below is proved for every `SecProgram`, so that a program
which treats a view of two single robots in another way (Algorithm 2, for four robots) is covered for
teams of five or more, and `isRun_of_distance` carries the bound to the distance-based view.

| Source | Lean | Status |
|---|---|---|
| Def. 1, p. 14:4, adversarial `(N, N - 2)`-defected model | `Models.model_defected_fsync` | DEFINED (leaf model of task 817) |
| Algorithm 1, p. 14:6 | `algorithm1`, `secProgram_algorithm1` | DEFINED, PROVED to be a `SecProgram` |
| Prop. 3 (3, 4), p. 14:6, three points determine the SEC | `exists_support` | PROVED (three points or fewer, by Caratheodory) |
| Sec. 3, p. 14:6, an accompanied robot sees all robots | `DefectedAdversarialFsync.accompanied_sees_all` | PROVED (task 817) |
| Lemma 4, p. 14:6 | `tower_step`, `all_step` | PROVED |
| Lemma 5, p. 14:7 | `pair_step`, `two_point_step` | PROVED |
| Lemmas 4 and 5 together: two rounds | `two_rounds` | PROVED |
| Lemma 6, p. 14:7 | `exists_two_same`, `first_round_pair` | PROVED |
| Theorem 7, p. 14:7, three rounds | `three_rounds` | PROVED |
| p. 14:5, adversarial is not stronger than distance-based | `isRun_of_distance` | PROVED for `K = n - 2` |
| p. 14:8, Algorithm 1 fails for `N = 4` | none | NOT STATED |

Lemma 4 is applied when, after leaving out any one robot, two robots still share a point (three
accompanied robots or more); Lemma 5 is applied to the other configurations with an accompanied robot.
-/

namespace MobilityMatters.Survey.Gathering.Models

open MobilityMatters.Formalization

/-- The **model** of the variant `defected_fsync`: the accepted leaf model of the adversarial
`(n, n - 2)`-defected view in rigid FSYNC rounds, at the assumptions of the survey. -/
noncomputable def model_defected_fsync : Model :=
  DefectedAdversarialFsync.model Claims.gathering.assumptions_defected_fsync

/-- The **assumptions** of the model of the variant `defected_fsync` are the ones the survey
records. -/
theorem model_defected_fsync_assumptions :
    model_defected_fsync.assumptions = Claims.gathering.assumptions_defected_fsync := rfl

end MobilityMatters.Survey.Gathering.Models

namespace MobilityMatters.Survey.Gathering.DefectedAlgorithm1

open MobilityMatters.Plane (P Frame)
open DefectedView (Config Obs Program offRobots observe toGlobal_zero Gathered
  observe_accompanied_true observe_accompanied_false observe_seen_fst)
open DefectedAdversarialFsync (AdversarialView RoundStep IsRun GathersWithin accompanied_sees_all
  single_view_card)
open MobilityMatters.Survey.UniformCircleFormation.AsyncCircle (IsSED center isSED_center
  isSED_nonempty isSED_unique center_frame)
open MobilityMatters.Survey.NearGathering.Contracting (center_mem_contact_hull)

noncomputable section
open Classical

/-! ## Three points determine the smallest enclosing circle -/

/-- A circle through all points of `T` whose centre is in their convex hull is the smallest
enclosing circle of `T`. -/
theorem isSED_of_contact {T : Finset P} {c : P} {ρ : ℝ} (h1 : ∀ x ∈ T, dist x c = ρ)
    (h2 : c ∈ convexHull ℝ (T : Set P)) : IsSED T c ρ := by
  refine ⟨fun x hx => (h1 x hx).le, fun c' ρ' h => ?_⟩
  obtain ⟨t, ht, hi⟩ : ∃ t ∈ T, inner ℝ (c' - c) (t - c) ≤ 0 := by
    by_contra hcon
    push Not at hcon
    have hc : _root_.Convex ℝ {t : P | inner ℝ (c' - c) c < innerSL ℝ (c' - c) t} :=
      convex_halfSpace_gt (innerSL ℝ (c' - c)).toLinearMap.isLinear _
    have hs : (T : Set P) ⊆ {t : P | inner ℝ (c' - c) c < innerSL ℝ (c' - c) t} := by
      intro t ht
      have := hcon t ht
      rw [inner_sub_right] at this
      simp only [Set.mem_ofPred_eq, innerSL_apply_apply]
      linarith
    have := convexHull_min hs hc h2
    simp only [Set.mem_ofPred_eq, innerSL_apply_apply] at this
    exact lt_irrefl _ this
  have e : t - c' = (t - c) - (c' - c) := by abel
  have e1 : dist t c' ^ 2 = dist t c ^ 2 - 2 * inner ℝ (t - c) (c' - c) + ‖c' - c‖ ^ 2 := by
    rw [dist_eq_norm, dist_eq_norm, e, norm_sub_sq_real]
  rw [h1 t ht, real_inner_comm] at e1
  have h4 := h t ht
  have h5 : 0 ≤ dist t c' := dist_nonneg
  by_contra hlt
  push Not at hlt
  have h6 : 0 < (ρ - dist t c') * (ρ + dist t c') := mul_pos (by linarith) (by linarith)
  nlinarith [sq_nonneg ‖c' - c‖]

/-- **[Kim2023Gathering] Proposition 3 (3, 4)**: at most three points of `S` have the same smallest
enclosing circle as `S`. -/
theorem exists_support {S : Finset P} {c : P} {ρ : ℝ} (h : IsSED S c ρ) :
    ∃ T ⊆ S, T.card ≤ 3 ∧ IsSED T c ρ := by
  have hc := center_mem_contact_hull h
  rw [convexHull_eq_union] at hc
  simp only [Set.mem_iUnion] at hc
  obtain ⟨t, hts, hai, ht⟩ := hc
  refine ⟨t, fun x hx => (hts (Finset.mem_coe.2 hx)).1, ?_,
    isSED_of_contact (fun x hx => (hts (Finset.mem_coe.2 hx)).2) ht⟩
  have h1 := hai.card_le_finrank_succ
  have h2 := Submodule.finrank_le (vectorSpan ℝ (Set.range ((↑) : t → P)))
  have h3 : Module.finrank ℝ P = 2 := by simp
  rw [Fintype.card_coe] at h1
  omega

/-- A set between `T` and `S` with the same smallest enclosing circle has it too. -/
theorem isSED_between {T U S : Finset P} {c : P} {ρ : ℝ} (h1 : T ⊆ U) (h2 : U ⊆ S)
    (hT : IsSED T c ρ) (hS : IsSED S c ρ) : IsSED U c ρ :=
  ⟨fun x hx => hS.1 x (h2 hx), fun c' ρ' h => hT.2 c' ρ' fun x hx => h x (h1 hx)⟩

theorem center_eq_of_isSED {S : Finset P} {c : P} {ρ : ℝ} (h : IsSED S c ρ) : center S = c :=
  (isSED_unique (isSED_center (isSED_nonempty h)) h).1

theorem center_single (x : P) : center {x} = x :=
  center_eq_of_isSED (ρ := 0)
    ⟨by simp, fun _ _ h => dist_nonneg.trans (h x (Finset.mem_singleton_self x))⟩

/-- **The geometric step of Lemma 6** (p. 14:7): among five or more robots at distinct points there
are two whose removal leaves the same centre. -/
theorem exists_two_same {n : ℕ} (hn : 5 ≤ n) {c : Config n} (hc : Function.Injective c) :
    ∃ u v, u ≠ v ∧ center ((Finset.univ.erase u).image c) =
      center ((Finset.univ.erase v).image c) := by
  have hne : (Finset.univ.image c).Nonempty :=
    ⟨c ⟨0, by omega⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  have hS := isSED_center hne
  obtain ⟨T, hT, h3, hTS⟩ := exists_support hS
  have hI : (Finset.univ.filter fun i => c i ∈ T).card ≤ 3 :=
    (Finset.card_le_card_of_injOn c (fun i hi => by simpa using hi) hc.injOn).trans h3
  have h2 : 1 < (Finset.univ.filter fun i => c i ∈ T)ᶜ.card := by
    rw [Finset.card_compl, Fintype.card_fin]
    omega
  have key : ∀ u ∈ (Finset.univ.filter fun i => c i ∈ T)ᶜ,
      center ((Finset.univ.erase u).image c) = center (Finset.univ.image c) := by
    intro u hu
    refine center_eq_of_isSED (isSED_between ?_
      (Finset.image_subset_image (Finset.erase_subset _ _)) hTS hS)
    intro x hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (hT hx)
    refine Finset.mem_image_of_mem c (Finset.mem_erase.2 ⟨?_, Finset.mem_univ _⟩)
    rintro rfl
    exact Finset.mem_compl.1 hu (Finset.mem_filter.2 ⟨Finset.mem_univ _, hx⟩)
  obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.1 h2
  exact ⟨u, v, huv, (key u hu).trans (key v hv).symm⟩

/-! ## The algorithm -/

/-- `OPSET()` of the source, in local coordinates: the robot's own point (the origin) and the points
it sees. -/
def opset (o : Obs) : Finset P := insert 0 (o.seen.image Prod.fst)

/-- The lines of Algorithm 1 (p. 14:6), as properties of a program. Line numbers are the source's. -/
structure SecProgram (alg : Program) : Prop where
  /-- no action (line 7): accompanied, and some point seen holds a single robot -/
  stay : ∀ o : Obs, o.accompanied = true → (∃ p, (p, false) ∈ o.seen) → alg o = 0
  /-- lines 1 and 2: accompanied, and every point seen holds several robots -/
  all : ∀ o : Obs, o.accompanied = true → (¬ ∃ p, (p, false) ∈ o.seen) → alg o = center (opset o)
  /-- lines 3 and 4: single, and some point seen holds several robots -/
  join : ∀ o : Obs, o.accompanied = false → (∃ p, (p, true) ∈ o.seen) → (alg o, true) ∈ o.seen
  /-- lines 5 and 6: single, and every point seen holds one robot; asked for three points or more -/
  sec : ∀ o : Obs, o.accompanied = false → (¬ ∃ p, (p, true) ∈ o.seen) → 3 ≤ o.seen.card →
    alg o = center (opset o)

/-- **Algorithm 1 of [Kim2023Gathering]** (p. 14:6). "An arbitrary point" of line 4 is a fixed
choice from the observation. -/
def algorithm1 : Program := fun o =>
  if h : o.accompanied = false ∧ ∃ p, (p, true) ∈ o.seen then Classical.choose h.2
  else if o.accompanied = true ∧ ∃ p, (p, false) ∈ o.seen then 0
  else center (opset o)

theorem secProgram_algorithm1 : SecProgram algorithm1 where
  stay o h1 h2 := by simp [algorithm1, h1, h2]
  all o h1 h2 := by simp only [algorithm1, h1, h2]; simp
  join o h1 h2 := by
    have h : o.accompanied = false ∧ ∃ p, (p, true) ∈ o.seen := ⟨h1, h2⟩
    have e : algorithm1 o = Classical.choose h.2 := by
      unfold algorithm1
      exact dite_eq_left h
    rw [e]
    exact Classical.choose_spec h.2
  sec o h1 h2 _ := by simp only [algorithm1, h1, h2]; simp

/-! ## What a robot reads -/

section Read

variable {n : ℕ} {F : Frame} {c : Config n} {i : Fin n} {S : Finset (Fin n)}

theorem mark_true {p : P} : (p, true) ∈ (observe F c i S).seen ↔
    ∃ j ∈ S, ∃ l ∈ S, j ≠ l ∧ c j = c l ∧ p = F.toLocal (c j) := by
  constructor
  · intro h
    obtain ⟨j, hj, he⟩ := Finset.mem_image.1 h
    have h1 : 1 < (S.filter fun l => c l = c j).card := by simpa using congrArg Prod.snd he
    obtain ⟨l, hl, hne⟩ := Finset.exists_mem_ne h1 j
    exact ⟨j, hj, l, (Finset.mem_filter.1 hl).1, hne.symm, (Finset.mem_filter.1 hl).2.symm,
      (congrArg Prod.fst he).symm⟩
  · rintro ⟨j, hj, l, hl, hne, hc, rfl⟩
    refine Finset.mem_image.2 ⟨j, hj, ?_⟩
    have h1 : 1 < (S.filter fun l => c l = c j).card :=
      Finset.one_lt_card.2 ⟨j, Finset.mem_filter.2 ⟨hj, rfl⟩, l,
        Finset.mem_filter.2 ⟨hl, hc.symm⟩, hne⟩
    exact Prod.ext rfl (decide_eq_true h1)

theorem mark_false {p : P} : (p, false) ∈ (observe F c i S).seen ↔
    ∃ j ∈ S, (∀ l ∈ S, c l = c j → l = j) ∧ p = F.toLocal (c j) := by
  constructor
  · intro h
    obtain ⟨j, hj, he⟩ := Finset.mem_image.1 h
    have h1 : (S.filter fun l => c l = c j).card ≤ 1 := by simpa using congrArg Prod.snd he
    exact ⟨j, hj, fun l hl hc => Finset.card_le_one.1 h1 l (Finset.mem_filter.2 ⟨hl, hc⟩) j
      (Finset.mem_filter.2 ⟨hj, rfl⟩), (congrArg Prod.fst he).symm⟩
  · rintro ⟨j, hj, hu, rfl⟩
    refine Finset.mem_image.2 ⟨j, hj, ?_⟩
    have h1 : (S.filter fun l => c l = c j).card ≤ 1 :=
      Finset.card_le_one.2 fun a ha b hb =>
        (hu a (Finset.mem_filter.1 ha).1 (Finset.mem_filter.1 ha).2).trans
          (hu b (Finset.mem_filter.1 hb).1 (Finset.mem_filter.1 hb).2).symm
    exact Prod.ext rfl (decide_eq_false (not_lt.2 h1))

theorem toLocal_origin_eq (F : Frame) : F.toLocal F.origin = 0 := by
  have h := F.toLocal_toGlobal 0
  rwa [toGlobal_zero] at h

/-- **The centre does not depend on the frame**: the local centre of `OPSET()` denotes the centre of
the robot's point and the points shown. -/
theorem toGlobal_center (hF : F.origin = c i) :
    F.toGlobal (center (opset (observe F c i S))) = center (insert (c i) (S.image c)) := by
  have h : opset (observe F c i S) = (insert (c i) (S.image c)).image F.toLocal := by
    unfold opset
    rw [observe_seen_fst, Finset.image_insert, ← hF, toLocal_origin_eq, Finset.image_image]
    rfl
  rw [h, center_frame F (Finset.insert_nonempty _ _), Frame.toGlobal_toLocal]

end Read

/-- Robot `i` is **accompanied**: another robot is at its point. -/
def Accompanied {n : ℕ} (c : Config n) (i : Fin n) : Prop := ∃ j, j ≠ i ∧ c j = c i

/-- A single robot sees every other robot except exactly one, `m`. -/
theorem single_misses_one {n : ℕ} (hn : 2 ≤ n) {c : Config n} {i : Fin n} {S : Finset (Fin n)}
    (h : AdversarialView c i S) (hi : ¬ Accompanied c i) :
    ∃ m, m ≠ i ∧ S = (Finset.univ.erase i).erase m := by
  have hcard := single_view_card h hi
  have hsub : S ⊆ Finset.univ.erase i := fun j hj => Finset.mem_erase.2
    ⟨fun e => (Finset.mem_filter.1 (h.sub hj)).2 (congrArg c e), Finset.mem_univ _⟩
  have h1 : (Finset.univ.erase i \ S).card = 1 := by
    rw [Finset.card_sdiff_of_subset hsub, Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_univ, Fintype.card_fin, hcard]
    omega
  obtain ⟨m, hm⟩ := Finset.card_eq_one.1 h1
  have hm' : m ∈ Finset.univ.erase i \ S := by rw [hm]; exact Finset.mem_singleton_self m
  refine ⟨m, (Finset.mem_erase.1 (Finset.mem_sdiff.1 hm').1).1, ?_⟩
  rw [← Finset.sdiff_singleton_eq_erase m, ← hm, Finset.sdiff_sdiff_eq_self hsub]

theorem insert_off_image {n : ℕ} (c : Config n) (i : Fin n) :
    insert (c i) ((offRobots c i).image c) = Finset.univ.image c := by
  ext p
  constructor
  · intro h
    rcases Finset.mem_insert.1 h with rfl | h
    · exact Finset.mem_image_of_mem c (Finset.mem_univ i)
    · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 h
      exact Finset.mem_image_of_mem c (Finset.mem_univ j)
  · intro h
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 h
    by_cases e : c j = c i
    · exact Finset.mem_insert.2 (Or.inl e)
    · exact Finset.mem_insert.2 (Or.inr (Finset.mem_image_of_mem c
        (Finset.mem_filter.2 ⟨Finset.mem_univ j, e⟩)))

/-! ## One round -/

section Round

variable {n : ℕ} {alg : Program} {c c' : Config n}

/-- While a single robot exists, accompanied robots stay. -/
theorem step_stay (A : SecProgram alg) (h : RoundStep alg c c') {i j : Fin n}
    (hi : Accompanied c i) (hj : ¬ Accompanied c j) : c' i = c i := by
  obtain ⟨F, S, hF, hS, hstep⟩ := h
  have hji : c j ≠ c i := by
    intro e
    by_cases hne : i = j
    · exact hj (hne ▸ hi)
    · exact hj ⟨i, hne, e.symm⟩
  have hs := accompanied_sees_all (hS i) hi
  have hjS : j ∈ S i := by
    rw [hs]
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hji⟩
  rw [hstep i, A.stay _ (observe_accompanied_true hi) ⟨_, mark_false.2 ⟨j, hjS,
    fun l _ hl => by_contra fun hne => hj ⟨l, hne, hl⟩, rfl⟩⟩, toGlobal_zero, hF]

/-- If every robot is accompanied, every robot moves to the centre of all occupied points. -/
theorem step_all (A : SecProgram alg) (h : RoundStep alg c c') (ha : ∀ i, Accompanied c i)
    (i : Fin n) : c' i = center (Finset.univ.image c) := by
  obtain ⟨F, S, hF, hS, hstep⟩ := h
  have hs := accompanied_sees_all (hS i) (ha i)
  have hno : ¬ ∃ p, (p, false) ∈ (observe (F i) c i (S i)).seen := by
    rintro ⟨p, hp⟩
    obtain ⟨j, hj, hu, -⟩ := mark_false.1 hp
    obtain ⟨l, hl, he⟩ := ha j
    rw [hs] at hj hu
    refine hl (hu l (Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩) he)
    rw [he]
    exact (Finset.mem_filter.1 hj).2
  rw [hstep i, A.all _ (observe_accompanied_true (ha i)) hno, toGlobal_center (hF i), hs,
    insert_off_image]

/-- **The move of a single robot**, which misses one robot `m`: it joins a point where it sees two
robots, or it sees distinct points only and moves to the centre of all points but `m`'s. -/
theorem step_single (A : SecProgram alg) (hn : 5 ≤ n) (h : RoundStep alg c c') {i : Fin n}
    (hi : ¬ Accompanied c i) : ∃ m, m ≠ i ∧
      ((∃ j l, j ≠ l ∧ j ≠ i ∧ c j = c l ∧ c' i = c j) ∨
       ((∀ j l, j ≠ m → l ≠ m → c j = c l → j = l) ∧
        c' i = center ((Finset.univ.erase m).image c))) := by
  obtain ⟨F, S, hF, hS, hstep⟩ := h
  obtain ⟨m, hm, hSm⟩ := single_misses_one (by omega) (hS i) hi
  have hmem : ∀ j, j ∈ S i ↔ j ≠ m ∧ j ≠ i := by
    intro j
    rw [hSm, Finset.mem_erase, Finset.mem_erase]
    simp
  have hf := observe_accompanied_false (F := F i) (S := S i) hi
  refine ⟨m, hm, ?_⟩
  by_cases hp : ∃ p, (p, true) ∈ (observe (F i) c i (S i)).seen
  · left
    obtain ⟨j, hj, l, hl, hne, hc, he⟩ := mark_true.1 (A.join _ hf hp)
    exact ⟨j, l, hne, ((hmem j).1 hj).2, hc, by rw [hstep i, he, Frame.toGlobal_toLocal]⟩
  · right
    have hinj : ∀ j ∈ S i, ∀ l ∈ S i, c j = c l → j = l := fun j hj l hl e =>
      by_contra fun hne => hp ⟨_, mark_true.2 ⟨j, hj, l, hl, hne, e, rfl⟩⟩
    have hcard : 3 ≤ (observe (F i) c i (S i)).seen.card := by
      have h1 : (S i).card = n - 2 := single_view_card (hS i) hi
      have h2 : ((S i).image fun j => (F i).toLocal (c j)).card = (S i).card := by
        refine Finset.card_image_of_injOn fun j hj l hl e => ?_
        refine hinj j hj l hl ?_
        have e' := congrArg (F i).toGlobal e
        simpa only [Frame.toGlobal_toLocal] using e'
      have h3 := Finset.card_image_le (s := (observe (F i) c i (S i)).seen) (f := Prod.fst)
      rw [observe_seen_fst, h2, h1] at h3
      omega
    refine ⟨fun j l hj hl e => ?_, ?_⟩
    · by_contra hne
      by_cases hji : j = i
      · exact hi ⟨l, fun h => hne (hji.trans h.symm), by rw [← hji]; exact e.symm⟩
      · by_cases hli : l = i
        · exact hi ⟨j, hji, by rw [← hli]; exact e⟩
        · exact hne (hinj j ((hmem j).2 ⟨hj, hji⟩) l ((hmem l).2 ⟨hl, hli⟩) e)
    · rw [hstep i, A.sec _ hf hp hcard, toGlobal_center (hF i), hSm, ← Finset.image_insert,
        Finset.erase_right_comm,
        Finset.insert_erase (Finset.mem_erase.2 ⟨hm.symm, Finset.mem_univ i⟩)]

/-- If every robot is accompanied, the next round gathers. -/
theorem all_step (A : SecProgram alg) (h : RoundStep alg c c') (ha : ∀ i, Accompanied c i) :
    Gathered c' := fun i j => (step_all A h ha i).trans (step_all A h ha j).symm

/-- Gathered robots do not move. -/
theorem gathered_step (A : SecProgram alg) (hn : 2 ≤ n) (h : RoundStep alg c c')
    (hg : Gathered c) : c' = c := by
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 hn
  have ha : ∀ i, Accompanied c i := fun i => by
    obtain ⟨j, hj⟩ := exists_ne i
    exact ⟨j, hj, hg j i⟩
  funext i
  have e : Finset.univ.image c = {c i} := by
    refine Finset.eq_singleton_iff_unique_mem.2
      ⟨Finset.mem_image_of_mem c (Finset.mem_univ i), fun p hp => ?_⟩
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hp
    exact hg j i
  rw [step_all A h ha i, e, center_single]

/-- **[Kim2023Gathering] Lemma 4** (p. 14:6), first round: if two robots share a point whichever
robot is left out, then the next configuration is gathered or has no single robot. -/
theorem tower_step (A : SecProgram alg) (hn : 5 ≤ n) (h : RoundStep alg c c')
    (T : ∀ m, ∃ j l, j ≠ l ∧ j ≠ m ∧ l ≠ m ∧ c j = c l) :
    Gathered c' ∨ ∀ i, Accompanied c' i := by
  by_cases ha : ∀ i, Accompanied c i
  · exact Or.inl (all_step A h ha)
  obtain ⟨s, hs⟩ := not_forall.1 ha
  refine Or.inr fun i => ?_
  have stay : ∀ k, Accompanied c k → c' k = c k := fun k hk => step_stay A h hk hs
  by_cases hi : Accompanied c i
  · obtain ⟨j, hj, e⟩ := hi
    exact ⟨j, hj, by rw [stay j ⟨i, hj.symm, e.symm⟩, stay i ⟨j, hj, e⟩, e]⟩
  · obtain ⟨m, -, ⟨j, l, hjl, hji, e, he⟩ | ⟨hu, -⟩⟩ := step_single A hn h hi
    · exact ⟨j, hji, by rw [he, stay j ⟨l, hjl.symm, e.symm⟩]⟩
    · obtain ⟨j, l, hne, hj, hl, e⟩ := T m
      exact (hne (hu j l hj hl e)).elim

/-- **[Kim2023Gathering] Lemma 5** (p. 14:7), first round: from exactly two accompanied robots, all
robots are at their point `c r₁` or at one other point `b`, and the two robots stay. -/
theorem pair_step (A : SecProgram alg) (hn : 5 ≤ n) (h : RoundStep alg c c') {r₁ r₂ m₀ : Fin n}
    (hr : r₁ ≠ r₂) (hc : c r₁ = c r₂) (hm₀ : ∀ j l, j ≠ m₀ → l ≠ m₀ → c j = c l → j = l) :
    ∃ b, c' r₁ = c r₁ ∧ c' r₂ = c r₁ ∧ ∀ i, c' i = c r₁ ∨ c' i = b := by
  have hm : c m₀ = c r₁ := by
    by_cases h1 : r₁ = m₀
    · rw [h1]
    · by_cases h2 : r₂ = m₀
      · rw [← h2, hc]
      · exact (hr (hm₀ r₁ r₂ h1 h2 hc)).elim
  have uniq : ∀ j l, j ≠ l → c j = c l → c j = c r₁ := by
    intro j l hne e
    by_cases h1 : j = m₀
    · rw [h1, hm]
    · by_cases h2 : l = m₀
      · rw [e, h2, hm]
      · exact (hne (hm₀ j l h1 h2 e)).elim
  obtain ⟨s, hs⟩ : ∃ s, s ∈ ({r₁, r₂} : Finset (Fin n))ᶜ := by
    refine Finset.card_pos.1 ?_
    have := Finset.card_le_two (a := r₁) (b := r₂)
    rw [Finset.card_compl, Fintype.card_fin]
    omega
  simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or] at hs
  have hsingle : ¬ Accompanied c s := by
    rintro ⟨j, hj, e⟩
    have e1 : c s = c r₁ := uniq s j hj.symm e.symm
    by_cases h1 : r₁ = m₀
    · exact hs.2 (hm₀ s r₂ (h1 ▸ hs.1) (h1 ▸ hr.symm) (e1.trans hc))
    · by_cases h2 : s = m₀
      · exact hr (hm₀ r₁ r₂ h1 (h2 ▸ Ne.symm hs.2) hc)
      · exact hs.1 (hm₀ s r₁ h2 h1 e1)
  have stay : ∀ k, Accompanied c k → c' k = c k := fun k hk => step_stay A h hk hsingle
  refine ⟨center (Finset.univ.image c), stay r₁ ⟨r₂, hr.symm, hc.symm⟩,
    (stay r₂ ⟨r₁, hr, hc⟩).trans hc.symm, fun i => ?_⟩
  by_cases hi : Accompanied c i
  · obtain ⟨j, hj, e⟩ := hi
    exact Or.inl ((stay i ⟨j, hj, e⟩).trans (uniq i j hj.symm e.symm))
  · obtain ⟨m, -, ⟨j, l, hjl, -, e, he⟩ | ⟨hu, he⟩⟩ := step_single A hn h hi
    · exact Or.inl (he.trans (uniq j l hjl e))
    · refine Or.inr (he.trans (congrArg center ?_))
      refine Finset.Subset.antisymm (Finset.image_subset_image (Finset.erase_subset _ _)) ?_
      intro p hp
      obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hp
      have mem : ∀ q, q ≠ m → c q = c k → c k ∈ (Finset.univ.erase m).image c := fun q hq e =>
        e ▸ Finset.mem_image_of_mem c (Finset.mem_erase.2 ⟨hq, Finset.mem_univ q⟩)
      by_cases hk : k = m
      · by_cases h1 : r₁ = m
        · exact mem r₂ (h1 ▸ hr.symm) (by rw [← hc, h1, hk])
        · have h2 : r₂ = m := by_contra fun h2 => hr (hu r₁ r₂ h1 h2 hc)
          exact mem r₁ h1 (by rw [hc, h2, hk])
      · exact mem k hk rfl

/-- **[Kim2023Gathering] Lemma 5** (p. 14:7), second round: if all robots are at two points, and two
of them are at `a`, the next round gathers. -/
theorem two_point_step (A : SecProgram alg) (hn : 5 ≤ n) (h : RoundStep alg c c')
    {r₁ r₂ : Fin n} {a b : P} (hr : r₁ ≠ r₂) (h1 : c r₁ = a) (h2 : c r₂ = a)
    (hab : ∀ i, c i = a ∨ c i = b) : Gathered c' := by
  by_cases ha : ∀ i, Accompanied c i
  · exact all_step A h ha
  obtain ⟨s, hs⟩ := not_forall.1 ha
  have hsa : c s ≠ a := by
    intro e
    by_cases hs1 : r₁ = s
    · exact hs ⟨r₂, hs1 ▸ hr.symm, h2.trans e.symm⟩
    · exact hs ⟨r₁, hs1, h1.trans e.symm⟩
  have hsb : c s = b := (hab s).resolve_left hsa
  have oth : ∀ i, i ≠ s → c i = a := fun i hi =>
    (hab i).resolve_right fun e => hs ⟨i, hi, e.trans hsb.symm⟩
  have key : ∀ i, c' i = a := by
    intro i
    by_cases hi : i = s
    · rw [hi]
      obtain ⟨m, -, ⟨j, l, -, hjs, -, he⟩ | ⟨hu, -⟩⟩ := step_single A hn h hs
      · exact he.trans (oth j hjs)
      · have hc2 : 1 < ({s, m} : Finset (Fin n))ᶜ.card := by
          have := Finset.card_le_two (a := s) (b := m)
          rw [Finset.card_compl, Fintype.card_fin]
          omega
        obtain ⟨u, hu', v, hv', huv⟩ := Finset.one_lt_card.1 hc2
        simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or] at hu' hv'
        exact (huv (hu u v hu'.2 hv'.2 ((oth u hu'.1).trans (oth v hv'.1).symm))).elim
    · have hacc : Accompanied c i := by
        by_cases hi1 : r₁ = i
        · exact ⟨r₂, hi1 ▸ hr.symm, h2.trans (oth i hi).symm⟩
        · exact ⟨r₁, hi1, h1.trans (oth i hi).symm⟩
      exact (step_stay A h hacc hs).trans (oth i hi)
  exact fun i j => (key i).trans (key j).symm

/-- **Lemmas 4 and 5 together**: from a configuration with an accompanied robot, two rounds
gather. -/
theorem two_rounds (A : SecProgram alg) (hn : 5 ≤ n) {c'' : Config n} (h : RoundStep alg c c')
    (h' : RoundStep alg c' c'') {r₁ r₂ : Fin n} (hr : r₁ ≠ r₂) (hc : c r₁ = c r₂) :
    Gathered c'' := by
  by_cases T : ∀ m, ∃ j l, j ≠ l ∧ j ≠ m ∧ l ≠ m ∧ c j = c l
  · rcases tower_step A hn h T with g | g
    · rw [gathered_step A (by omega) h' g]
      exact g
    · exact all_step A h' g
  · obtain ⟨m₀, hm⟩ := not_forall.1 T
    obtain ⟨b, h1, h2, hab⟩ := pair_step (m₀ := m₀) A hn h hr hc
      fun j l hj hl e => by_contra fun hne => hm ⟨j, l, hne, hj, hl, e⟩
    exact two_point_step A hn h' hr h1 h2 hab

/-- **[Kim2023Gathering] Lemma 6** (p. 14:7), first round: from distinct points, two robots move to
the same point. -/
theorem first_round_pair (A : SecProgram alg) (hn : 5 ≤ n) (h : RoundStep alg c c')
    (hc : Function.Injective c) : ∃ r₁ r₂, r₁ ≠ r₂ ∧ c' r₁ = c' r₂ := by
  have hm : ∀ i, ∃ m, c' i = center ((Finset.univ.erase m).image c) := by
    intro i
    have hi : ¬ Accompanied c i := fun ⟨j, hj, e⟩ => hj (hc e)
    obtain ⟨m, -, ⟨j, l, hjl, -, e, -⟩ | ⟨-, he⟩⟩ := step_single A hn h hi
    · exact (hjl (hc e)).elim
    · exact ⟨m, he⟩
  choose m hm using hm
  by_cases hmi : Function.Injective m
  · obtain ⟨u, v, huv, e⟩ := exists_two_same hn hc
    obtain ⟨i, rfl⟩ := Finite.surjective_of_injective hmi u
    obtain ⟨j, rfl⟩ := Finite.surjective_of_injective hmi v
    exact ⟨i, j, fun hij => huv (congrArg m hij), by rw [hm i, hm j, e]⟩
  · obtain ⟨i, j, e, hne⟩ := Function.not_injective_iff.1 hmi
    exact ⟨i, j, hne, by rw [hm i, hm j, e]⟩

end Round

/-- **[Kim2023Gathering] Theorem 7** (p. 14:7): in the adversarial `(n, n - 2)`-defected view with
`n ≥ 5`, every run of the algorithm is gathered and still from round three on, from every start. -/
theorem three_rounds {alg : Program} (A : SecProgram alg) {n : ℕ} (hn : 5 ≤ n) (start : Config n) :
    GathersWithin alg start 3 := by
  intro pos hrun
  have h3 : Gathered (pos 3) := by
    by_cases hi : Function.Injective (pos 0)
    · obtain ⟨r₁, r₂, hr, hc⟩ := first_round_pair A hn (hrun.2 0) hi
      exact two_rounds A hn (hrun.2 1) (hrun.2 2) hr hc
    · obtain ⟨r₁, r₂, hc, hr⟩ := Function.not_injective_iff.1 hi
      have h2 := two_rounds A hn (hrun.2 0) (hrun.2 1) hr hc
      rw [gathered_step A (by omega) (hrun.2 2) h2]
      exact h2
  refine ⟨h3, fun t ht => ?_⟩
  induction t, ht using Nat.le_induction with
  | base => rfl
  | succ t ht ih =>
    rw [gathered_step A (by omega) (hrun.2 t) (by rw [ih]; exact h3), ih]

/-- A run in the distance-based `(n, n - 2)`-defected view is a run in the adversarial one
(p. 14:5), so `three_rounds` bounds it too. -/
theorem isRun_of_distance {alg : Program} {n : ℕ} {start : Config n} {pos : ℕ → Config n}
    (h : DefectedView.IsRun (n - 2) alg start pos) : IsRun alg start pos := by
  refine ⟨h.1, fun t => ?_⟩
  obtain ⟨F, S, hF, hS, hstep⟩ := h.2 t
  exact ⟨F, S, hF, fun i => ⟨(hS i).sub, (hS i).card⟩, hstep⟩

end

end MobilityMatters.Survey.Gathering.DefectedAlgorithm1

module

public import MobilityMatters.Survey.Gathering.DefectedView

@[expose] public section

/-!
# Adversarial defected views in rigid FSYNC rounds

Kim2023Gathering, Defs. 1–2 (pp. 14:4–5), as specified by audit #856. Each Look selects
`min (n - 2) m` of the `m` robots off the observer's point. Selections are independent across
robots and rounds. The observer knows its own weak multiplicity, and remote weak multiplicity
counts only selected robots. The local origin is the observer's point.

One oblivious program serves every team. Starts are arbitrary (co-location is allowed).
All robots compute from the same configuration and reach their destinations in one FSYNC
round. Frames may be re-chosen each round, with reflections allowed (engine finding D1).
Time is the earliest uniform bound on the number of rounds to permanent gathering.

| Source | Lean | Status |
|---|---|---|
| Defs. 1–2, pp. 14:4–5 | `AdversarialView`, `model` | DEFINED |
| Sec. 3, p. 14:6, full off-point view of an accompanied robot | `accompanied_sees_all` | PROVED |
| Sec. 3, p. 14:6, one three-robot tower and two single robots | `witness_gathers`, `idle_fails` | PROVED on the displayed five-robot world |
| Thm. 7, p. 14:7, uniform three-round algorithm | survey result and time upper row | STATED ONLY, full SEC argument pending |
| Thm. 7, p. 14:7, zero colours | survey colour optimality | STATED ONLY, depends on the uniform solver |
| Sec. 6, p. 14:16, least K | survey open question | Text only, K is fixed to n−2 here |
-/

namespace MobilityMatters.Survey.Gathering.DefectedAdversarialFsync

open MobilityMatters.Plane (P Frame)
open MobilityMatters.Formalization
open DefectedView (Config World Obs Program offRobots observe frameAt toGlobal_zero
  Gathered GatheredFrom observe_accompanied_true observe_accompanied_false)

noncomputable section
open Classical

/-- Legal selections count robot identities off the observer's point. -/
structure AdversarialView {n : ℕ} (c : Config n) (i : Fin n) (S : Finset (Fin n)) : Prop where
  sub : S ⊆ offRobots c i
  card : S.card = min (n - 2) (offRobots c i).card

theorem exists_view {n : ℕ} (c : Config n) (i : Fin n) :
    ∃ S, AdversarialView c i S := by
  obtain ⟨S, hS⟩ := Finset.powersetCard_nonempty.2
    (min_le_right (n - 2) (offRobots c i).card)
  exact ⟨S, (Finset.mem_powersetCard.mp hS).1, (Finset.mem_powersetCard.mp hS).2⟩

/-- The key counting fact of §3: an accompanied robot sees all robots at other points. -/
theorem accompanied_sees_all {n : ℕ} {c : Config n} {i : Fin n} {S : Finset (Fin n)}
    (h : AdversarialView c i S) (ha : ∃ j, j ≠ i ∧ c j = c i) :
    S = offRobots c i := by
  obtain ⟨j, hji, hj⟩ := ha
  have hsub : offRobots c i ⊆ (Finset.univ.erase i).erase j := by
    intro l hl
    have hne := (Finset.mem_filter.mp hl).2
    exact Finset.mem_erase.mpr ⟨(fun e => hne ((congrArg c e).trans hj)),
      Finset.mem_erase.mpr ⟨(fun e => hne (congrArg c e)), Finset.mem_univ l⟩⟩
  have hjmem : j ∈ Finset.univ.erase i := by simp [hji]
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem hjmem, Finset.card_erase_of_mem (Finset.mem_univ i),
    Finset.card_univ, Fintype.card_fin] at hcard
  rw [Nat.sub_sub] at hcard
  exact Finset.eq_of_subset_of_card_le h.sub (by rw [h.card, min_eq_right hcard])

/-- An unaccompanied robot sees all robots except itself and one other robot. -/
theorem single_view_card {n : ℕ} {c : Config n} {i : Fin n} {S : Finset (Fin n)}
    (h : AdversarialView c i S) (ha : ¬ ∃ j, j ≠ i ∧ c j = c i) :
    S.card = n - 2 := by
  have hoff : offRobots c i = Finset.univ.erase i := by
    ext j
    simp only [offRobots, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · exact fun hn => Finset.mem_erase.mpr ⟨fun e => hn (congrArg c e), Finset.mem_univ _⟩
    · exact fun hj he => ha ⟨j, (Finset.mem_erase.mp hj).1, he⟩
  rw [h.card, hoff, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
    Fintype.card_fin, min_eq_left (by omega)]

/-- All robots use the pre-round configuration, with one view and frame per robot. -/
def RoundStep {n : ℕ} (alg : Program) (c c' : Config n) : Prop :=
  ∃ (F : Fin n → Frame) (S : Fin n → Finset (Fin n)),
    (∀ i, (F i).origin = c i) ∧ (∀ i, AdversarialView c i (S i)) ∧
    ∀ i, c' i = (F i).toGlobal (alg (observe (F i) c i (S i)))

def IsRun {n : ℕ} (alg : Program) (start : Config n) (pos : ℕ → Config n) : Prop :=
  pos 0 = start ∧ ∀ t, RoundStep alg (pos t) (pos (t + 1))

def GathersWithin {n : ℕ} (alg : Program) (start : Config n) (T : ℕ) : Prop :=
  ∀ pos, IsRun alg start pos → GatheredFrom pos T

def Gathers {n : ℕ} (alg : Program) (start : Config n) : Prop :=
  ∀ pos, IsRun alg start pos → ∃ T, GatheredFrom pos T

/-- The variant admits teams of three or more; Theorem 7 covers teams of five or more. -/
def model (assumptions : Assumptions) : Model where
  assumptions := assumptions
  World := World
  Algo := Program
  goal alg w := Gathers alg w.start
  Solves alg w := Gathers alg w.start
  team w := w.n
  size w := w.n
  edges _ := 0
  degree _ := 0
  agents _ := 0
  colours _ := 0
  bits _ _ := 0
  time alg w := sInf {T | GathersWithin alg w.start T}
  timeBounded alg w := ∃ T, GathersWithin alg w.start T
  admits _ w := 3 ≤ w.n
  teamAt _ w := w.n

theorem exists_roundStep {n : ℕ} (alg : Program) (c : Config n) : ∃ c', RoundStep alg c c' := by
  choose S hS using fun i => exists_view c i
  exact ⟨fun i => (frameAt (c i)).toGlobal (alg (observe (frameAt (c i)) c i (S i))),
    fun i => frameAt (c i), S, fun _ => rfl, hS, fun _ => rfl⟩

def someRun {n : ℕ} (alg : Program) (start : Config n) : ℕ → Config n
  | 0 => start
  | t + 1 => Classical.choose (exists_roundStep alg (someRun alg start t))

theorem someRun_isRun {n : ℕ} (alg : Program) (start : Config n) :
    IsRun alg start (someRun alg start) :=
  ⟨rfl, fun t => Classical.choose_spec (exists_roundStep alg (someRun alg start t))⟩

theorem time_le_iff {assumptions : Assumptions} {alg : Program} {w : World} {T : ℕ}
    (h : (model assumptions).timeBounded alg w) :
    (model assumptions).time alg w ≤ T ↔ GathersWithin alg w.start T := by
  change sInf {U | GathersWithin alg w.start U} ≤ T ↔ _
  constructor
  · intro hle pos hrun
    have hmin := (Nat.sInf_mem (show {U | GathersWithin alg w.start U}.Nonempty from h)) pos hrun
    refine ⟨?_, fun t ht => (hmin.2 t (hle.trans ht)).trans (hmin.2 T hle).symm⟩
    rw [hmin.2 T hle]
    exact hmin.1
  · exact fun hT => Nat.sInf_le hT

/-- The lightless join rule uses the paper's move for a single robot seeing a tower.
    The other cases stay. This rule is used to test the model on a concrete start. -/
def joinRule (o : Obs) : P :=
  if h : o.accompanied = false ∧ ∃ p : P, (p, true) ∈ o.seen then
    Classical.choose h.2
  else 0

def idle : Program := fun _ => 0

def pointA : P := EuclideanSpace.single 0 1

def pointB : P := EuclideanSpace.single 1 1

private theorem pointA_ne_zero : pointA ≠ 0 := by
  intro h
  have h₀ := congrArg (fun v : P => v 0) h
  simp [pointA] at h₀

private theorem pointB_ne_zero : pointB ≠ 0 := by
  intro h
  have h₁ := congrArg (fun v : P => v 1) h
  simp [pointB] at h₁

private theorem pointA_ne_pointB : pointA ≠ pointB := by
  intro h
  have h₀ := congrArg (fun v : P => v 0) h
  simp [pointA, pointB] at h₀

def start : Config 5 := ![0, 0, 0, pointA, pointB]

/-- A three-robot tower and two single robots at distinct points. -/
def witness : World := ⟨5, start⟩

private theorem start_not_gathered : ¬ Gathered start :=
  fun h => pointA_ne_zero (h 3 0)

private theorem start_eq_of_shared {i j : Fin 5} (h : start j = start i) (hne : j ≠ i) :
    start i = 0 := by
  fin_cases i <;> fin_cases j <;>
    first | rfl | exact (hne rfl).elim |
      exact (pointA_ne_zero h).elim | exact (pointB_ne_zero h).elim |
      exact (pointA_ne_zero h.symm).elim | exact (pointB_ne_zero h.symm).elim |
      exact (pointA_ne_pointB h).elim | exact (pointA_ne_pointB h.symm).elim

private theorem tower_accompanied (i : Fin 5) (hi : start i = 0) :
    ∃ j, j ≠ i ∧ start j = start i := by
  by_cases h : i = 0
  · exact ⟨1, by rw [h]; decide, by rw [hi]; rfl⟩
  · exact ⟨0, Ne.symm h, by rw [hi]; rfl⟩

private theorem unique_remote_outside_tower {i : Fin 5} (hi : start i ≠ 0)
    {j l : Fin 5} (hj : j ∈ offRobots start i) (hl : l ∈ offRobots start i)
    (hj₀ : start j ≠ 0) (hl₀ : start l ≠ 0) : j = l := by
  have h3 : ∀ k : Fin 5, start k ≠ 0 → k = 3 ∨ k = 4 := by
    intro k hk
    fin_cases k <;> first | exact (hk rfl).elim | exact Or.inl rfl | exact Or.inr rfl
  have hji : j ≠ i := fun e => (Finset.mem_filter.mp hj).2 (congrArg start e)
  have hli : l ≠ i := fun e => (Finset.mem_filter.mp hl).2 (congrArg start e)
  rcases h3 i hi with he | he <;> rcases h3 j hj₀ with hf | hf <;>
    rcases h3 l hl₀ with hg | hg <;> omega

private theorem start_has_visible_tower {i : Fin 5} {S : Finset (Fin 5)}
    (hi : start i ≠ 0) (hv : AdversarialView start i S) :
    1 < (S.filter fun j => start j = 0).card := by
  have hs : S.card = 3 := single_view_card hv (fun ⟨j, hj, h⟩ => hi (start_eq_of_shared h hj))
  have hout : (S.filter fun j => ¬start j = 0).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro j hj l hl
    obtain ⟨hj, hj₀⟩ := Finset.mem_filter.mp hj
    obtain ⟨hl, hl₀⟩ := Finset.mem_filter.mp hl
    exact unique_remote_outside_tower hi (hv.sub hj) (hv.sub hl) hj₀ hl₀
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := S) (p := fun j => start j = 0)
  omega

private theorem visible_multi_iff {F : Frame} {i : Fin 5} {S : Finset (Fin 5)}
    (hi : start i ≠ 0) (hv : AdversarialView start i S) (p : P) :
    (p, true) ∈ (observe F start i S).seen ↔ p = F.toLocal 0 := by
  have hcard := start_has_visible_tower hi hv
  change (p, true) ∈ S.image _ ↔ _
  constructor
  · intro hp
    obtain ⟨j, hj, he⟩ := Finset.mem_image.mp hp
    have hc : 1 < (S.filter fun l => start l = start j).card := by
      simpa using congrArg Prod.snd he
    have hzero : start j = 0 := by
      by_contra hne
      have hle : (S.filter fun l => start l = start j).card ≤ 1 := by
        apply Finset.card_le_one.mpr
        intro l hl m hm
        obtain ⟨hl, hlj⟩ := Finset.mem_filter.mp hl
        obtain ⟨hm, hmj⟩ := Finset.mem_filter.mp hm
        exact unique_remote_outside_tower hi (hv.sub hl) (hv.sub hm)
          (fun hz => hne (hlj.symm.trans hz)) (fun hz => hne (hmj.symm.trans hz))
      omega
    exact (congrArg Prod.fst he).symm.trans (congrArg F.toLocal hzero)
  · rintro rfl
    obtain ⟨j, hj⟩ := Finset.card_pos.mp (by omega : 0 < (S.filter fun j => start j = 0).card)
    obtain ⟨hj, hzero⟩ := Finset.mem_filter.mp hj
    exact Finset.mem_image.mpr ⟨j, hj, by simp [hzero, hcard]⟩

private theorem joinRule_accompanied {o : Obs} (h : o.accompanied = true) : joinRule o = 0 := by
  simp [joinRule, h]

private theorem first_round {c' : Config 5} (hr : RoundStep joinRule start c') :
    c' = fun _ => 0 := by
  obtain ⟨F, S, hF, hS, hnext⟩ := hr
  funext i
  by_cases hi : start i = 0
  · rw [hnext, joinRule_accompanied (observe_accompanied_true (tower_accompanied i hi)),
      toGlobal_zero, hF, hi]
  · have hsingle := observe_accompanied_false (F := F i) (c := start) (i := i) (S := S i)
      (fun ⟨j, hj, he⟩ => hi (start_eq_of_shared he hj))
    have hmulti := visible_multi_iff (F := F i) hi (hS i)
    have hp : ∃ p, (p, true) ∈ (observe (F i) start i (S i)).seen :=
      ⟨_, (hmulti _).2 rfl⟩
    have hjoin : joinRule (observe (F i) start i (S i)) = (F i).toLocal 0 := by
      unfold joinRule
      rw [dite_eq_left ⟨hsingle, hp⟩]
      exact (hmulti _).1 (Classical.choose_spec hp)
    rw [hnext, hjoin, Frame.toGlobal_toLocal]

private theorem gathered_stays {c' : Config 5} (hr : RoundStep joinRule (fun _ => 0) c') :
    c' = fun _ => 0 := by
  obtain ⟨F, S, hF, -, hnext⟩ := hr
  funext i
  have ha : ∃ j : Fin 5, j ≠ i ∧ (0 : P) = 0 := by
    by_cases hi : i = 0
    · exact ⟨1, by rw [hi]; decide, rfl⟩
    · exact ⟨0, Ne.symm hi, rfl⟩
  rw [hnext, joinRule_accompanied (observe_accompanied_true ha), toGlobal_zero, hF]

/-- There is a legal Look that hides the other singleton, and one that shows it. -/
theorem witness_distinct_views :
    AdversarialView (n := 5) witness.start 3 {0, 1, 2} ∧
    AdversarialView (n := 5) witness.start 3 {0, 1, 4} := by
  change AdversarialView start 3 {0, 1, 2} ∧ AdversarialView start 3 {0, 1, 4}
  have hoff : offRobots start 3 = {0, 1, 2, 4} := by
    ext i
    fin_cases i <;>
      simp [start, offRobots, pointA_ne_zero, pointA_ne_pointB, ne_comm]
  constructor <;> constructor <;> rw [hoff] <;> decide

theorem witness_admitted (assumptions : Assumptions) (alg : Program) :
    (model assumptions).admits alg witness := by
  change 3 ≤ 5
  decide

theorem witness_gathers : GathersWithin joinRule witness.start 1 := by
  intro pos h
  have hn : ∀ t, pos (t + 1) = fun _ => 0 := by
    intro t
    induction t with
    | zero =>
      have hs := h.2 0
      rw [h.1] at hs
      exact first_round hs
    | succ t ih =>
      have hs := h.2 (t + 1)
      rw [ih] at hs
      exact gathered_stays hs
  have h1 : pos 1 = fun _ => 0 := hn 0
  refine ⟨by rw [h1]; exact fun _ _ => rfl, fun t ht => ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht
  rw [Nat.add_comm 1 k, hn, h1]

theorem witness_solves (assumptions : Assumptions) : (model assumptions).Solves joinRule witness :=
  fun pos hp => ⟨1, witness_gathers pos hp⟩

/-- The uniform round measure detects the non-gathered start. -/
theorem witness_time (assumptions : Assumptions) : (model assumptions).time joinRule witness = 1 := by
  have hb : (model assumptions).timeBounded joinRule witness := ⟨1, witness_gathers⟩
  have hle := (time_le_iff hb).2 witness_gathers
  apply le_antisymm hle
  by_contra h
  have hz : (model assumptions).time joinRule witness ≤ 0 := by omega
  have hr := someRun_isRun joinRule witness.start
  have hg := ((time_le_iff hb).1 hz _ hr).1
  rw [hr.1] at hg
  exact start_not_gathered hg

theorem idle_fails (assumptions : Assumptions) : ¬ (model assumptions).Solves idle witness := by
  intro h
  have hr := someRun_isRun idle witness.start
  obtain ⟨T, hT, -⟩ := h _ hr
  have hs : ∀ t, someRun idle witness.start t = witness.start := by
    intro t
    induction t with
    | zero => exact hr.1
    | succ t ih =>
      obtain ⟨F, S, hF, -, hnext⟩ := hr.2 t
      funext i
      rw [hnext i, idle, toGlobal_zero, hF, ih]
  rw [hs T] at hT
  exact start_not_gathered hT

/-- The team class of Theorem 7 has an instance admitted by a program. -/
theorem source_team_inhabited (assumptions : Assumptions) :
    ∃ alg w, (model assumptions).admits alg w ∧ 5 ≤ (model assumptions).team w :=
  ⟨joinRule, witness, witness_admitted assumptions joinRule, Nat.le_refl 5⟩

end

end MobilityMatters.Survey.Gathering.DefectedAdversarialFsync

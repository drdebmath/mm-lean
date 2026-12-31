module

public import MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeAHRun
public import MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeAHBigEquiv
public import MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeAHFullStages
public import MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeAHFullRecover

@[expose] public section

/-!
# Algorithm `A_H`: from Task T5 (`L1 ≠ ∅`, `L2 = ∅`) `b` drops within `O(1)` epochs

Source: [Cicerone2025Gathering] §5.2 Tasks T5.i–T5.iii, Lemmas 6–8 (T5.i → T5.i/T5.ii, T5.ii →
T2/T5.iii, T5.iii → T2/T5.iii), and the proof of Theorem 4 p.18-19: after T5 the run re-enters
T2 with a single occupied node on the `S`-side, whose robots cross and empty it ("in at most
three epochs the value of b is reduced by one"). Subtask of #1189
(`HypercubeAHDescent.descent_nonfull`).

| Source | Lean name | Status |
| --- | --- | --- |
| Lemmas 6–8, the cycle argument and epoch count of Thm 4 | `descent_T5` | PROVED |
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeAH

open MobilityMatters.Assemble.ObliviousGraphGathering in
/-- Flipping `x` at coordinate `i` changes the value at `i`: `(flip x i) i` is the negation of `x i`, hence differs from `x i`. No hypothesis is needed. -/
private theorem t5_flip_at {d : ℕ} (x : W d) (i : Fin d) : flip x i i ≠ x i := by
  rw [flip_apply_self]
  cases x i <;> decide

open MobilityMatters.Assemble.ObliviousGraphGathering in
/-- If `x` and `y` both lie in `S` and coordinate `i` is not free in `S` (no two nodes of `S` differ at `i`), then `x` and `y` agree at `i`. -/
private theorem t5_agree {d : ℕ} {S : Finset (W d)} {x y : W d} {i : Fin d}
    (hx : x ∈ S) (hy : y ∈ S) (hi : i ∉ free S) : x i = y i := by
  by_contra h
  apply hi
  simp only [free, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨x, hx, y, hy, h⟩

open MobilityMatters.Assemble.ObliviousGraphGathering in
/-- The face of `F` through `x`: all words `z` agreeing with `x` at every coordinate `j ∉ F`. Coordinates in `F` are unrestricted, so the face is the sub-cube spanned by `F` anchored at `x`. -/
def t5Face {d : ℕ} (F : Finset (Fin d)) (x : W d) : Finset (W d) :=
  Finset.univ.filter (fun z => ∀ j, j ∉ F → z j = x j)

open MobilityMatters.Assemble.ObliviousGraphGathering in
/-- Membership in `t5Face F x` is exactly agreement with `x` at every coordinate `j ∉ F`; coordinates in `F` are unrestricted. -/
private theorem t5_mem_face {d : ℕ} {F : Finset (Fin d)} {x z : W d} :
    z ∈ t5Face F x ↔ ∀ j, j ∉ F → z j = x j := by
  simp [t5Face]

open MobilityMatters.Assemble.ObliviousGraphGathering in
/-- A face with free coordinates `F` through `x` contains `2 ^ F.card` words (each coordinate in `F` free, the rest fixed by `x`), and its free coordinates are exactly `F`. -/
private theorem t5_face_data {d : ℕ} (F : Finset (Fin d)) (x : W d) :
    (t5Face F x).card = 2 ^ F.card ∧ free (t5Face F x) = F := by
  classical
  let f : (↥F → Bool) → W d :=
    fun a j => if hj : j ∈ F then a ⟨j, hj⟩ else x j
  have hf : Function.Injective f := by
    intro a b hab
    funext j
    simpa [f, j.property] using congrFun hab j.val
  have hImage : t5Face F x = Finset.univ.image f := by
    ext z
    rw [t5_mem_face, Finset.mem_image]
    constructor
    · intro hz
      refine ⟨fun j => z j.val, Finset.mem_univ _, ?_⟩
      funext j
      by_cases hj : j ∈ F
      · simp [f, hj]
      · simp [f, hj, hz j hj]
    · rintro ⟨a, _, rfl⟩ j hj
      simp [f, hj]
  refine ⟨?_, ?_⟩
  · rw [hImage, Finset.card_image_of_injective _ hf, Finset.card_univ]
    simp [Fintype.card_fun]
  · ext j
    simp only [free, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨u, hu, v, hv, huv⟩
      by_contra hj
      exact huv (((t5_mem_face.1 hu) j hj).trans (((t5_mem_face.1 hv) j hj).symm))
    · intro hj
      refine ⟨x, t5_mem_face.2 (fun _ _ => rfl), flip x j, t5_mem_face.2 ?_,
        (t5_flip_at x j).symm⟩
      intro l hl
      exact flip_apply_ne _ (fun e => hl (e.symm ▸ hj))

open MobilityMatters.Assemble.ObliviousGraphGathering in
/-- Data for a descent face `R` with distinguished coordinate `i`, witness `w` and bound `b`: `free R` has at least 3 coordinates, `R` is full (`R.card = 2 ^ (free R).card`), `i ∉ free R`, `flip w i ∈ R`, flipping any `x ∈ R` at any free coordinate of `R` stays in `R`, `(free R).card < b`, and `4 ≤ b`. -/
structure T5DescentFace {d : ℕ} (R : Finset (W d)) (i : Fin d) (w : W d)
    (b : ℕ) : Prop where
  large : 3 ≤ (free R).card
  full : R.card = 2 ^ (free R).card
  fixed : i ∉ free R
  neighbor : flip w i ∈ R
  flip_mem : ∀ x ∈ R, ∀ j ∈ free R, flip x j ∈ R
  smaller : (free R).card < b
  initial : 4 ≤ b

open MobilityMatters.Assemble.ObliviousGraphGathering in
/-- From `w ∈ S` with `w i = s`, `i ∈ free S` and `4 ≤ (free S).card`, the face `R = t5Face ((free S).erase i) (flip w i)` is a `T5DescentFace` with bound `(free S).card`, has `free R = (free S).erase i`, has `R.card = half S`, and consists exactly of the words in the bounding sub-cube `inQb S` with value at `i` different from `s`. -/
private theorem t5_initial_face {d : ℕ} {S : Finset (W d)} {i : Fin d} {s : Bool}
    {w : W d} (hw : w ∈ S) (hws : w i = s) (hi : i ∈ free S)
    (hb : 4 ≤ (free S).card) :
    let R := t5Face ((free S).erase i) (flip w i)
    T5DescentFace R i w (free S).card ∧ free R = (free S).erase i ∧ R.card = half S ∧
      (∀ z, z ∈ R ↔ inQb S z ∧ z i ≠ s) := by
  let R := t5Face ((free S).erase i) (flip w i)
  change T5DescentFace R i w (free S).card ∧ free R = (free S).erase i ∧
    R.card = half S ∧ (∀ z, z ∈ R ↔ inQb S z ∧ z i ≠ s)
  obtain ⟨hcard, hfree⟩ := t5_face_data ((free S).erase i) (flip w i)
  change R.card = 2 ^ ((free S).erase i).card at hcard
  change free R = (free S).erase i at hfree
  have hsize : ((free S).erase i).card + 1 = (free S).card := by
    rw [Finset.card_erase_of_mem hi]
    omega
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, hb⟩, hfree, ?_, ?_⟩
  · rw [hfree]
    omega
  · rw [hfree, hcard]
  · rw [hfree]
    exact fun h => (Finset.mem_erase.1 h).1 rfl
  · exact t5_mem_face.2 (fun _ _ => rfl)
  · intro x hx j hj
    rw [hfree] at hj
    apply t5_mem_face.2
    intro l hl
    rw [flip_apply_ne x (show l ≠ j from fun e => hl (e.symm ▸ hj))]
    exact t5_mem_face.1 hx l hl
  · rw [hfree]
    omega
  · rw [hcard, half, ← hsize, pow_succ]
    omega
  · intro z
    change z ∈ t5Face ((free S).erase i) (flip w i) ↔ inQb S z ∧ z i ≠ s
    rw [t5_mem_face]
    constructor
    · intro hz
      refine ⟨?_, ?_⟩
      · intro j hj v hv
        have hji : j ≠ i := fun e => hj (e.symm ▸ hi)
        rw [hz j (fun h => hj (Finset.mem_erase.1 h).2), flip_apply_ne _ hji]
        exact t5_agree hw hv hj
      · intro e
        exact t5_flip_at w i ((hz i (by simp)).symm.trans (e.trans hws.symm))
    · rintro ⟨hz, hzi⟩ j hj
      by_cases hji : j = i
      · subst j
        have hn : z i ≠ w i := by simpa only [hws] using hzi
        rw [flip_apply_self]
        cases hwi : w i <;> cases hzi' : z i <;> simp_all
      · rw [flip_apply_ne _ hji]
        exact hz j (fun h => hj (Finset.mem_erase.2 ⟨hji, h⟩)) w hw

open MobilityMatters.Assemble.ObliviousGraphGathering in
/-- If `oS S (i, s) = 1`, i.e. exactly one node of `S` has value `s` at coordinate `i`, then some `w ∈ S` has `w i = s` (the unique such node). -/
private theorem t5_side_exists {d : ℕ} {S : Finset (W d)} {i : Fin d} {s : Bool}
    (h : oS S (i, s) = 1) : ∃ w ∈ S, w i = s := by
  obtain ⟨w, hw⟩ : (S.filter (fun z => z i = s)).Nonempty := Finset.card_pos.1 (by
    change 0 < oS S (i, s)
    omega)
  exact ⟨w, (Finset.mem_filter.1 hw).1, (Finset.mem_filter.1 hw).2⟩

open MobilityMatters.Assemble.ObliviousGraphGathering in
/-- If `w ∈ S`, `w i = s` and `oS S (i, s) = 1` (exactly one node of `S` has value `s` at `i`), then `{w}` is exactly the set of nodes of `S` with value `s` at `i`. -/
private theorem t5_single_side {d : ℕ} {S : Finset (W d)} {i : Fin d} {s : Bool}
    {w : W d} (hw : w ∈ S) (hws : w i = s) (h : oS S (i, s) = 1) :
    ∀ z, z ∈ ({w} : Finset (W d)) ↔ z ∈ S ∧ z i = s := by
  have hle : (S.filter (fun z => z i = s)).card ≤ 1 := by
    change oS S (i, s) ≤ 1
    omega
  intro z
  rw [Finset.mem_singleton]
  constructor
  · rintro rfl
    exact ⟨hw, hws⟩
  · intro hz
    exact Finset.card_le_one.1 hle _ (Finset.mem_filter.2 hz) _
      (Finset.mem_filter.2 ⟨hw, hws⟩)

open MobilityMatters.Assemble.ObliviousGraphGathering in
/-- If `oS S (i, s) = 2` (two nodes of `S` have value `s` at `i`), then there is a node `v ∈ S` with `v i = s` and `v ≠ w`: a second such node besides `w`. -/
private theorem t5_other_side {d : ℕ} {S : Finset (W d)} {i : Fin d} {s : Bool}
    {w : W d} (h : oS S (i, s) = 2) :
    ∃ v ∈ S, v i = s ∧ v ≠ w := by
  classical
  by_contra hn
  have hsub : S.filter (fun z => z i = s) ⊆ {w} := by
    intro z hz
    obtain ⟨hzS, hzs⟩ := Finset.mem_filter.1 hz
    by_cases e : z = w
    · exact Finset.mem_singleton.2 e
    · exact (hn ⟨z, hzS, hzs, e⟩).elim
  have hle := Finset.card_le_card hsub
  change oS S (i, s) ≤ ({w} : Finset (W d)).card at hle
  rw [Finset.card_singleton] at hle
  omega

open MobilityMatters.Assemble.ObliviousGraphGathering in
/-- If `v` and `w` are distinct nodes of `S` with value `s` at `i`, and `oS S (i, s) = 2` (exactly two such nodes), then `{v, w}` is exactly the set of nodes of `S` with value `s` at `i`. -/
private theorem t5_pair_side {d : ℕ} {S : Finset (W d)} {i : Fin d} {s : Bool}
    {v w : W d} (hv : v ∈ S) (hvs : v i = s) (hw : w ∈ S) (hws : w i = s)
    (hvw : v ≠ w) (h : oS S (i, s) = 2) :
    ∀ z, z ∈ ({v, w} : Finset (W d)) ↔ z ∈ S ∧ z i = s := by
  have he : ({v, w} : Finset (W d)) = S.filter (fun z => z i = s) := by
    apply Finset.eq_of_subset_of_card_le
    · intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact Finset.mem_filter.2 ⟨hv, hvs⟩
      · exact Finset.mem_filter.2 ⟨hw, hws⟩
    · change oS S (i, s) ≤ ({v, w} : Finset (W d)).card
      rw [h, Finset.card_pair hvw]
  intro z
  rw [he, Finset.mem_filter]

open MobilityMatters.Assemble.ObliviousGraphGathering in
/-- If `R` agrees with `inQb S` on the side opposite `s` at `i` (every `z ∈ R` lies in the bounding sub-cube of `S` with `z i ≠ s`, and conversely) and `R.card = oD S (i, s)` (the number of nodes of `S` with value different from `s` at `i`), then `R` is exactly the set of nodes of `S` with value different from `s` at `i`. -/
private theorem t5_full_side {d : ℕ} {S R : Finset (W d)} {i : Fin d} {s : Bool}
    (hm : ∀ z, z ∈ R ↔ inQb S z ∧ z i ≠ s) (hc : R.card = oD S (i, s)) :
    ∀ z, z ∈ R ↔ z ∈ S ∧ z i ≠ s := by
  have he : S.filter (fun z => z i ≠ s) = R := by
    apply Finset.eq_of_subset_of_card_le
    · intro z hz
      obtain ⟨hzS, hzs⟩ := Finset.mem_filter.1 hz
      exact (hm z).2 ⟨fun _ hj v hv => t5_agree hzS hv hj, hzs⟩
    · exact hc.le
  intro z
  rw [← he, Finset.mem_filter]

open MobilityMatters.Assemble.ObliviousGraphGathering in
private theorem t5_side_with_hole {d : ℕ} {S R : Finset (W d)} {i : Fin d} {s : Bool}
    {x : W d} (hm : ∀ z, z ∈ R ↔ inQb S z ∧ z i ≠ s)
    (hc : (dEmpty S (i, s)).card = 1) (hx : x ∈ dEmpty S (i, s)) :
    ∀ z, z ∈ R.erase x ↔ z ∈ S ∧ z i ≠ s := by
  have hle : (dEmpty S (i, s)).card ≤ 1 := by omega
  have hh (z : W d) : z ∈ dEmpty S (i, s) ↔ inQb S z ∧ z i ≠ s ∧ z ∉ S := by
    simp only [dEmpty, Finset.mem_filter, Finset.mem_univ, true_and]
  intro z
  rw [Finset.mem_erase, hm z]
  constructor
  · rintro ⟨hne, hin, hzs⟩
    refine ⟨?_, hzs⟩
    by_contra hz
    exact hne (Finset.card_le_one.1 hle _ ((hh z).2 ⟨hin, hzs, hz⟩) _ hx)
  · rintro ⟨hz, hzs⟩
    exact ⟨fun e => (hh x).1 hx |>.2.2 (e ▸ hz),
      fun _ hj v hv => t5_agree hz hv hj, hzs⟩

open MobilityMatters.Assemble.ObliviousGraphGathering in
private theorem t5_split_mem {d : ℕ} {S P R : Finset (W d)} {i : Fin d} {s : Bool}
    (hp : ∀ z, z ∈ P ↔ z ∈ S ∧ z i = s)
    (hr : ∀ z, z ∈ R ↔ z ∈ S ∧ z i ≠ s) (z : W d) :
    z ∈ S ↔ z ∈ P ∨ z ∈ R := by
  rw [hp z, hr z]
  by_cases hz : z i = s <;> simp [hz]

private theorem t5_erase_source {α : Type*} [DecidableEq α] {x : α} {V : Finset α}
    (hx : x ∉ V) : (insert x V).erase x = V := by
  ext z
  simp only [Finset.mem_erase, Finset.mem_insert]
  exact ⟨fun ⟨hne, hz⟩ => hz.resolve_left hne,
    fun hz => ⟨fun e => hx (e ▸ hz), Or.inr hz⟩⟩

private theorem t5_erase_other {α : Type*} [DecidableEq α] {x y : α} {V : Finset α}
    (h : y ≠ x) : (insert y V).erase x = insert y (V.erase x) := by
  ext z
  simp only [Finset.mem_erase, Finset.mem_insert]
  constructor
  · rintro ⟨hne, rfl | hz⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨hne, hz⟩
  · rintro (rfl | ⟨hne, hz⟩)
    · exact ⟨h, Or.inl rfl⟩
    · exact ⟨hne, Or.inr hz⟩

open MobilityMatters.Assemble.ObliviousGraphGathering in
def t5Drops {d k : ℕ} (pos : ℕ → Fin k → W d) (t b n : ℕ) : Prop :=
  ∃ m, m ≤ n * k ∧ (free (occ (pos (t + m)))).card < b

open MobilityMatters.Assemble.ObliviousGraphGathering in
private theorem t5_later {d k : ℕ} {pos : ℕ → Fin k → W d} {t m b a c : ℕ}
    (hm : m ≤ a * k) (h : t5Drops pos (t + m) b c) : t5Drops pos t b (a + c) := by
  obtain ⟨n, hn, hdrop⟩ := h
  exact ⟨m + n, by rw [Nat.add_mul]; omega, by simpa only [Nat.add_assoc] using hdrop⟩

open MobilityMatters.Assemble.ObliviousGraphGathering in
private theorem t5_widen {d k : ℕ} {pos : ℕ → Fin k → W d} {t b a c : ℕ}
    (h : t5Drops pos t b a) (hac : a ≤ c) : t5Drops pos t b c := by
  obtain ⟨m, hm, hdrop⟩ := h
  exact ⟨m, hm.trans (Nat.mul_le_mul_right k hac), hdrop⟩

open MobilityMatters.Assemble.ObliviousGraphGathering in
private theorem t5_drop_now {d k : ℕ} {pos : ℕ → Fin k → W d} {u b n : ℕ}
    {S : Finset (W d)} (hocc : occ (pos u) = S) (hb : 4 ≤ b)
    (h4 : ¬ 4 ≤ (free S).card) : t5Drops pos u b n := by
  refine ⟨0, Nat.zero_le _, ?_⟩
  rw [Nat.add_zero, hocc]
  omega

open MobilityMatters.Assemble.ObliviousGraphGathering in
private theorem t5_finish_d {d k : ℕ} {σ : Equiv.Perm (Fin k)} {hk : 0 < k}
    {pos : ℕ → Fin k → W d} (h : IsRun pos (rrAct σ hk))
    {R : Finset (W d)} {i c : Fin d} {w : W d} {b u : ℕ}
    (G : T5DescentFace R i w b) (hc : c ∈ free R)
    (hocc : occ (pos u) = insert (flip w c) (R.erase (flip w i))) :
    t5Drops pos u b 1 := by
  let x := flip w c
  let y := flip x i
  let S := insert x (R.erase (flip w i))
  change occ (pos u) = S at hocc
  by_cases h4 : 4 ≤ (free S).card
  · have hx : x ∈ S := Finset.mem_insert_self _ _
    have hy : y ∈ R.erase (flip w i) := by
      change flip (flip w c) i ∈ R.erase (flip w i)
      rw [flip_comm w c i]
      exact Finset.mem_erase.2 ⟨flip_ne _ _, G.flip_mem _ G.neighbor _ hc⟩
    have hmoves (q : W d) (hq : q ∈ S) :
        ahFlips S q = if q = x then {i} else ∅ := by
      rw [ahFlips_eq_coreBig h4]
      exact coreBig_stageD G.large G.full G.fixed G.neighbor hc hq
    have hnext : ahNext S x = {y} := by
      simp [ahNext, hmoves x hx, y]
    obtain ⟨m, hm, hS⟩ := fr_drain h hocc hx (Finset.mem_insert_of_mem hy)
      (flip_ne x i).symm (fun q hq hn => (hmoves q hq).trans (if_neg hn)) hnext
    have hsub : S.erase x ⊆ R := by
      intro z hz
      obtain ⟨hne, hzS⟩ := Finset.mem_erase.1 hz
      exact (Finset.mem_erase.1 ((Finset.mem_insert.1 hzS).resolve_left hne)).2
    refine ⟨m, by simpa only [one_mul] using hm, ?_⟩
    rw [hS]
    exact lt_of_le_of_lt (Finset.card_le_card (free_mono hsub)) G.smaller
  · exact t5_drop_now hocc G.initial h4

open MobilityMatters.Assemble.ObliviousGraphGathering in
private theorem t5_finish_c {d k : ℕ} {σ : Equiv.Perm (Fin k)} {hk : 0 < k}
    {pos : ℕ → Fin k → W d} (h : IsRun pos (rrAct σ hk))
    {R : Finset (W d)} {i c : Fin d} {w : W d} {b u : ℕ}
    (G : T5DescentFace R i w b) (hc : c ∈ free R)
    (hocc : occ (pos u) = insert (flip w c) (insert w (R.erase (flip w i)))) :
    t5Drops pos u b 2 := by
  let x := flip w c
  let V := R.erase (flip w i)
  let S := insert x (insert w V)
  change occ (pos u) = S at hocc
  by_cases h4 : 4 ≤ (free S).card
  · have hx : x ∈ S := Finset.mem_insert_self _ _
    have hw : w ∈ S := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    have hwV : w ∉ V := fun hw =>
      t5_flip_at w i (t5_agree G.neighbor (Finset.mem_erase.1 hw).2 G.fixed)
    have hmoves (q : W d) (hq : q ∈ S) :
        ahFlips S q = if q = w then {c} else ∅ := by
      rw [ahFlips_eq_coreBig h4]
      exact coreBig_stageC G.large G.full G.fixed G.neighbor hc hq
    have hnext : ahNext S w = {x} := by simp [ahNext, hmoves w hw, x]
    obtain ⟨m, hm, hS⟩ := fr_drain h hocc hw hx (flip_ne w c).symm
      (fun q hq hn => (hmoves q hq).trans (if_neg hn)) hnext
    have he : S.erase w = insert x V := by
      change (insert x (insert w V)).erase w = insert x V
      rw [t5_erase_other (flip_ne w c), t5_erase_source hwV]
    exact t5_later (a := 1) (c := 1) (by simpa only [one_mul] using hm)
      (t5_finish_d h G hc (hS.trans he))
  · exact t5_drop_now hocc G.initial h4

open MobilityMatters.Assemble.ObliviousGraphGathering in
private theorem t5_finish_b {d k : ℕ} {σ : Equiv.Perm (Fin k)} {hk : 0 < k}
    {pos : ℕ → Fin k → W d} (h : IsRun pos (rrAct σ hk))
    {R : Finset (W d)} {i : Fin d} {w : W d} {b u : ℕ}
    (G : T5DescentFace R i w b) (hocc : occ (pos u) = insert w (R.erase (flip w i))) :
    t5Drops pos u b 3 := by
  let V := R.erase (flip w i)
  let S := insert w V
  change occ (pos u) = S at hocc
  by_cases h4 : 4 ≤ (free S).card
  · have hw : w ∈ S := Finset.mem_insert_self _ _
    have hmoves (q : W d) (hq : q ∈ S) :
        ahFlips S q = if q = w then free R else ∅ := by
      rw [ahFlips_eq_coreBig h4]
      exact coreBig_stageB G.large G.full G.fixed G.neighbor hq
    have hfw : ahFlips S w = free R := by simpa using hmoves w hw
    obtain ⟨m, hm, hp, ha⟩ := fr_first_mover h hocc hw
      (fun q hq hn => (hmoves q hq).trans (if_neg hn))
    have hnow : occ (pos (u + m)) = S := by rw [hp, hocc]
    have hsrc : pos (u + m) (rrAct σ hk (u + m)) = w := by rw [hp, ha]
    have hl := h.lands (u + m)
    rw [hnow, hsrc] at hl
    obtain ⟨c, hc, hq⟩ :
        ∃ c ∈ free R, pos (u + m + 1) (rrAct σ hk (u + m)) = flip w c := by
      rcases mem_ahNext hl with ⟨he, _⟩ | he
      · have hEmpty := hfw.symm.trans he
        have hh := G.large
        rw [hEmpty, Finset.card_empty] at hh
        omega
      · simpa only [hfw] using he
    have hstep := h.occ_step (u + m)
    rw [hnow, hsrc, hq] at hstep
    have hbound : m + 1 ≤ 1 * k := by
      simpa only [one_mul] using Nat.succ_le_of_lt hm
    rcases hstep with hs | hs
    · have hs' : occ (pos (u + (m + 1))) = insert (flip w c) (insert w V) := by
        simpa only [Nat.add_assoc] using hs
      exact t5_later (a := 1) (c := 2) hbound (t5_finish_c h G hc hs')
    · have hwV : w ∉ V := fun hw =>
        t5_flip_at w i (t5_agree G.neighbor (Finset.mem_erase.1 hw).2 G.fixed)
      have he : S.erase w = V := t5_erase_source hwV
      have hs' : occ (pos (u + (m + 1))) = insert (flip w c) V := by
        simpa only [he, Nat.add_assoc] using hs
      exact t5_later (a := 1) (c := 2) hbound
        (t5_widen (t5_finish_d h G hc hs') (by decide))
  · exact t5_drop_now hocc G.initial h4

open MobilityMatters.Assemble.ObliviousGraphGathering in
private theorem t5_finish_a {d k : ℕ} {σ : Equiv.Perm (Fin k)} {hk : 0 < k}
    {pos : ℕ → Fin k → W d} (h : IsRun pos (rrAct σ hk))
    {R : Finset (W d)} {i : Fin d} {w : W d} {b u : ℕ}
    (G : T5DescentFace R i w b) (hocc : occ (pos u) = insert w R) :
    t5Drops pos u b 4 := by
  let x := flip w i
  let S := insert w R
  change occ (pos u) = S at hocc
  by_cases h4 : 4 ≤ (free S).card
  · have hx : x ∈ S := Finset.mem_insert_of_mem G.neighbor
    have hw : w ∈ S := Finset.mem_insert_self _ _
    have hmoves (q : W d) (hq : q ∈ S) :
        ahFlips S q = if q = x then {i} else ∅ := by
      rw [ahFlips_eq_coreBig h4]
      exact coreBig_stageA G.large G.full G.fixed G.neighbor hq
    have hnext : ahNext S x = {w} := by
      simp [ahNext, hmoves x hx, x, flip_flip]
    obtain ⟨m, hm, hS⟩ := fr_drain h hocc hx hw (flip_ne w i)
      (fun q hq hn => (hmoves q hq).trans (if_neg hn)) hnext
    have he : S.erase x = insert w (R.erase x) := t5_erase_other (flip_ne w i).symm
    exact t5_later (a := 1) (c := 3) (by simpa only [one_mul] using hm)
      (t5_finish_b h G (hS.trans he))
  · exact t5_drop_now hocc G.initial h4

open MobilityMatters.Assemble.ObliviousGraphGathering in
private theorem t5_descent_aux {d k : ℕ} {σ : Equiv.Perm (Fin k)} {hk : 0 < k}
    {pos : ℕ → Fin k → W d} (h : IsRun pos (rrAct σ hk)) {t : ℕ} {S : Finset (W d)}
    (hocc : occ (pos t) = S) (hb : 4 ≤ (free S).card)
    (hL1 : (L1 S).Nonempty) (hL2 : L2 S = ∅) : t5Drops pos t (free S).card 4 := by
  classical
  obtain ⟨⟨i, s⟩, hcut⟩ := hL1
  have hi : i ∈ free S := by
    have hp : (i, s) ∈ pairs S := (Finset.mem_filter.1 (Finset.mem_filter.1 hcut).1).1
    unfold pairs at hp
    exact (Finset.mem_product.1 hp).1
  have hfailure : failA S (i, s) ∨ failB S (i, s) ∨ failC S (i, s) := by
    by_contra hn
    have hm : (i, s) ∈ L2 S := Finset.mem_filter.2 ⟨hcut, hn⟩
    rw [hL2] at hm
    simp at hm
  rcases hfailure with hA | hB | hC
  · obtain ⟨w, hw, hws⟩ := t5_side_exists hA.1
    obtain ⟨G, _, hhalf, hmem⟩ := t5_initial_face hw hws hi hb
    have hD := t5_full_side hmem (hhalf.trans hA.2.symm)
    have he : S = insert w (t5Face ((free S).erase i) (flip w i)) := by
      ext z
      simpa only [Finset.mem_insert, Finset.mem_singleton] using
        t5_split_mem (t5_single_side hw hws hA.1) hD z
    exact t5_finish_a h G (hocc.trans he)
  · obtain ⟨w, hw, hws⟩ := t5_side_exists hB.1
    obtain ⟨G, _, _, hmem⟩ := t5_initial_face hw hws hi hb
    have hD := t5_side_with_hole hmem hB.2.1 (hB.2.2 w hw hws)
    have he : S = insert w ((t5Face ((free S).erase i) (flip w i)).erase (flip w i)) := by
      ext z
      simpa only [Finset.mem_insert, Finset.mem_singleton] using
        t5_split_mem (t5_single_side hw hws hB.1) hD z
    exact t5_widen (t5_finish_b h G (hocc.trans he)) (by decide)
  · obtain ⟨w, hw, hws, hhole⟩ := hC.2.2.2
    obtain ⟨v, hv, hvs, hvw⟩ := t5_other_side (w := w) hC.1
    obtain ⟨c, hvc⟩ := hC.2.1 w hw v hv hws hvs hvw.symm
    obtain ⟨G, hfree, _, hmem⟩ := t5_initial_face hw hws hi hb
    have hci : c ≠ i := by
      intro e
      subst c
      exact t5_flip_at w i (by rw [← hvc, hvs, hws])
    have hcS : c ∈ free S := by
      simp only [free, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨v, hv, w, hw, by rw [hvc]; exact t5_flip_at w c⟩
    have hc : c ∈ free (t5Face ((free S).erase i) (flip w i)) := by
      rw [hfree]
      exact Finset.mem_erase.2 ⟨hci, hcS⟩
    have hD := t5_side_with_hole hmem hC.2.2.1 hhole
    have he : S = insert (flip w c)
        (insert w ((t5Face ((free S).erase i) (flip w i)).erase (flip w i))) := by
      ext z
      simpa only [Finset.mem_insert, Finset.mem_singleton, or_assoc, hvc] using
        t5_split_mem (t5_pair_side hv hvs hw hws hvw hC.1) hD z
    exact t5_widen (t5_finish_c h G hc (hocc.trans he)) (by decide)

/-- **From T5, `b` drops within `C` epochs**: from `b ≥ 4`, `Q_b` not full, `L1 ≠ ∅` and
`L2 = ∅`, some round `t + s`, `s ≤ C k`, has a smaller `b`. -/
theorem descent_T5 : ∃ C : ℕ, ∀ {d k : ℕ} (σ : Equiv.Perm (Fin k)) (hk : 0 < k)
    (pos : ℕ → Fin k → W d), IsRun pos (rrAct σ hk) → ∀ t : ℕ,
    4 ≤ (free (occ (pos t))).card → (occ (pos t)).card < 2 ^ (free (occ (pos t))).card →
    (L1 (occ (pos t))).Nonempty → L2 (occ (pos t)) = ∅ →
    ∃ s, s ≤ C * k ∧ (free (occ (pos (t + s)))).card < (free (occ (pos t))).card := by
  refine ⟨4, ?_⟩
  intro d k σ hk pos h t hb _hsmall hL1 hL2
  exact t5_descent_aux h rfl hb hL1 hL2

end MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeAH

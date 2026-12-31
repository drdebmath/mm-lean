module

public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.FiveTowerHoleRun
public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.Shared.Helpers12
public import Mathlib.Data.Fin.Tuple.Sort

@[expose] public section

/-!
# five-ring tower prefix with a tower on node 1

| Source | Lean declaration | Status |
| --- | --- | --- |
| Navarra2025Oblivious, Theorem III.3, p. 5, omitted tower placement | `manyPrefix` | PROVED |

The order is the rank sort (`Tuple.sort`) of the key: one robot `C₁` of node 3, the robots of
node 0 but one, the last robot `A` of node 0, the robots of node 1 but one, the last robot `B` of
node 1, the other robots of node 3.  `C₁` moves 3 → 2 and the first robot of node 0 moves 0 → 4:
the ring is full (the prefix stops there when the full view stays).  Otherwise the other robots
of node 0 move 0 → 4, `A` moves 0 → 1, the robots of node 1 move 1 → 2, `B` moves 1 → 0 and the
other robots of node 3 move 3 → 4 (hole 3).  In the next traversal `C₁` moves 2 → 3, the first
robots of node 0 move 4 → 3, `A` moves 1 → 2 (hole 1) and the robots of node 1 but `B` move
2 → 1.  The ring is full just before `B` activates, with next blocks 0, 4, 3, 2, 1.
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.TowerHole

open MobilityMatters.Assemble.ObliviousGraphGathering

/-- If two robots `i` and `j` of configuration `c` are on different nodes (`h : c i ≠ c j`), then `c` is not gathered: a gathered configuration would give `c i = c j`. -/
private theorem not_gathered_of {alg : RingProgram} (c : Config alg) (i j : Fin alg.robots)
    (h : c i ≠ c j) : ¬ Gathered c := fun hg => h (hg i j)

/-- From a monotone key `f` bounded by `4` (`hf`) that attains every value `q ≤ 4` at some index below `k` (`hs`), build a rank `r : Fin k → Fin 5` that is monotone, surjective, and satisfies `(r i).val = f i.val` for every `i`. -/
private theorem mkRank {k : ℕ} (f : ℕ → ℕ) (hf : ∀ i, f i ≤ 4)
    (hm : ∀ i j, i ≤ j → f i ≤ f j) (hs : ∀ q ≤ 4, ∃ i < k, f i = q) :
    ∃ r : Fin k → Fin 5, Monotone r ∧ Function.Surjective r ∧ ∀ i, (r i).val = f i.val :=
  ⟨fun i => ⟨f i, by have := hf i; omega⟩, fun _ _ h => Fin.mk_le_mk.2 (hm _ _ h),
    fun q => by
      obtain ⟨i, hi, he⟩ := hs q.val (by omega)
      exact ⟨⟨i, hi⟩, Fin.ext he⟩, fun _ => rfl⟩

/-- Position at time `t` of the robot of rank `r` (`k` robots, last `A` at rank `MA`,
last `B` at rank `MB`). -/
def F (k MA MB r t : ℕ) : ZMod 5 :=
  if r = 0 then (if t = 0 then 3 else if t ≤ k then 2 else 3)
  else if r < MA then (if t ≤ r then 0 else if t ≤ k + r then 4 else 3)
  else if r = MA then (if t ≤ MA then 0 else if t ≤ k + MA then 1 else 2)
  else if r < MB then (if t ≤ r then 1 else if t ≤ k + r then 2 else 1)
  else if r = MB then (if t ≤ MB then 1 else 0)
  else (if t ≤ r then 3 else 4)

/-- Away from the two activation boundaries `t = r` and `t = r + k` (`h1`, `h2`), the robot of rank `r` stays on the same node from time `t` to time `t + 1` in `F k MA MB`. -/
private theorem F_still {k MA MB : ℕ} {r t : ℕ} (h1 : r ≠ t) (h2 : r + k ≠ t) :
    F k MA MB r (t + 1) = F k MA MB r t := by
  unfold F; split_ifs <;> first | rfl | contradiction | omega

/-- At an activation boundary `t = r` or `t = r + k` (`h1`), with `r < k` and `t < k + MB` (`h2`, `h3`), the robot of rank `r` moves one step around the 5-ring from time `t` to `t + 1`: its `F k MA MB` position increases or decreases by `1` in `ZMod 5`. -/
private theorem F_adj {k MA MB : ℕ} {r t : ℕ}
    (h1 : r = t ∨ r + k = t) (h2 : r < k) (h3 : t < k + MB) :
    F k MA MB r (t + 1) = F k MA MB r t + 1 ∨ F k MA MB r (t + 1) = F k MA MB r t - 1 := by
  unfold F; split_ifs <;> first | contradiction | omega | decide

/-- At time `0`, under `2 ≤ MA` (`hA`) and `MA + 2 ≤ MB` (`hB`), the ranks start as: rank `0` on node `3`; ranks `0 < r ≤ MA` on node `0`; ranks `MA < r ≤ MB` on node `1`; and ranks `MB < r` on node `3`, in `F k MA MB`. -/
private theorem F_init {k MA MB : ℕ} (r : ℕ) (hA : 2 ≤ MA) (hB : MA + 2 ≤ MB) :
    (r = 0 → F k MA MB r 0 = 3) ∧ (0 < r → r ≤ MA → F k MA MB r 0 = 0) ∧
      (MA < r → r ≤ MB → F k MA MB r 0 = 1) ∧ (MB < r → F k MA MB r 0 = 3) := by
  refine ⟨fun _ => ?_, fun _ _ => ?_, fun _ _ => ?_, fun _ => ?_⟩ <;> unfold F <;>
    split_ifs <;> first | rfl | contradiction | omega

/-- Under `2 ≤ MA` (`hA`) and `MA + 2 ≤ MB` (`hB`), rank `0` and rank `MB` are never on the same node at any time `t`: rank `0` is on node `2` or `3`, while rank `MB` is on node `0` or `1`, in `F k MA MB`. -/
private theorem F_safe {k MA MB : ℕ} (t : ℕ) (hA : 2 ≤ MA) (hB : MA + 2 ≤ MB) :
    F k MA MB 0 t ≠ F k MA MB MB t := by
  have h0 : F k MA MB 0 t = 2 ∨ F k MA MB 0 t = 3 := by
    unfold F; split_ifs <;> first | contradiction | (right; rfl) | (left; rfl)
  have h1 : F k MA MB MB t = 0 ∨ F k MA MB MB t = 1 := by
    unfold F; split_ifs <;> first | contradiction | (right; rfl) | (left; rfl) | omega
  rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rw [h0, h1] <;> decide

/-- For `2 ≤ t ≤ MA` (`h1`, `h2`), under `2 ≤ MA` (`hA`), `MA + 2 ≤ MB` (`hB`) and `MB + 2 ≤ k` (`hC`), the ranks `MA`, `MA + 1`, `0`, `k - 1` and `1` occupy nodes `0`, `1`, `2`, `3` and `4` respectively, so every node is occupied in `F k MA MB` at time `t`. -/
private theorem F_fullA {k MA MB : ℕ} (hA : 2 ≤ MA) (hB : MA + 2 ≤ MB) (hC : MB + 2 ≤ k)
    {t : ℕ} (h1 : 2 ≤ t) (h2 : t ≤ MA) :
    F k MA MB MA t = 0 ∧ F k MA MB (MA + 1) t = 1 ∧ F k MA MB 0 t = 2 ∧
      F k MA MB (k - 1) t = 3 ∧ F k MA MB 1 t = 4 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> unfold F <;> split_ifs <;> first | rfl | contradiction | omega

/-- For `MB < t < k` (`h1`, `h2`), under `2 ≤ MA` (`hA`) and `MA + 2 ≤ MB` (`hB`), the ranks `MB`, `MA`, `0`, `t` and `1` occupy nodes `0`, `1`, `2`, `3` and `4` respectively, so every node is occupied in `F k MA MB` at time `t`. -/
private theorem F_fullB {k MA MB : ℕ} (hA : 2 ≤ MA) (hB : MA + 2 ≤ MB)
    {t : ℕ} (h1 : MB < t) (h2 : t < k) :
    F k MA MB MB t = 0 ∧ F k MA MB MA t = 1 ∧ F k MA MB 0 t = 2 ∧
      F k MA MB t t = 3 ∧ F k MA MB 1 t = 4 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> unfold F <;> split_ifs <;> first | rfl | contradiction | omega

/-- For `k < t ≤ k + MA` (`h1`, `h2`), under `2 ≤ MA` (`hA`), `MA + 2 ≤ MB` (`hB`) and `MB + 2 ≤ k` (`hC`), the ranks `MB`, `MA`, `MA + 1`, `0` and `k - 1` occupy nodes `0`, `1`, `2`, `3` and `4` respectively, so every node is occupied in `F k MA MB` at time `t`. -/
private theorem F_fullC {k MA MB : ℕ} (hA : 2 ≤ MA) (hB : MA + 2 ≤ MB) (hC : MB + 2 ≤ k)
    {t : ℕ} (h1 : k < t) (h2 : t ≤ k + MA) :
    F k MA MB MB t = 0 ∧ F k MA MB MA t = 1 ∧ F k MA MB (MA + 1) t = 2 ∧
      F k MA MB 0 t = 3 ∧ F k MA MB (k - 1) t = 4 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> unfold F <;> split_ifs <;> first | rfl | contradiction | omega

/-- For `k + MA + 2 ≤ t ≤ k + MB` (`h1`, `h2`), under `2 ≤ MA` (`hA`), `MA + 2 ≤ MB` (`hB`) and `MB + 2 ≤ k` (`hC`), the ranks `MB`, `MA + 1`, `MA`, `0` and `k - 1` occupy nodes `0`, `1`, `2`, `3` and `4` respectively, so every node is occupied in `F k MA MB` at time `t`. -/
private theorem F_fullD {k MA MB : ℕ} (hA : 2 ≤ MA) (hB : MA + 2 ≤ MB) (hC : MB + 2 ≤ k)
    {t : ℕ} (h1 : k + MA + 2 ≤ t) (h2 : t ≤ k + MB) :
    F k MA MB MB t = 0 ∧ F k MA MB (MA + 1) t = 1 ∧ F k MA MB MA t = 2 ∧
      F k MA MB 0 t = 3 ∧ F k MA MB (k - 1) t = 4 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> unfold F <;> split_ifs <;> first | rfl | contradiction | omega

/-- At time `1`, under `2 ≤ MA` (`hA`), `MA + 2 ≤ MB` (`hB`) and `MB + 2 ≤ k` (`hC`), ranks `1`, `MB`, `0` and `k - 1` occupy nodes `0`, `1`, `2` and `3` respectively, and no rank `r < k` is on node `4`: node `4` is the hole in `F k MA MB` at time `1`. -/
private theorem F_hole4 {k MA MB : ℕ} (hA : 2 ≤ MA) (hB : MA + 2 ≤ MB) (hC : MB + 2 ≤ k) :
    F k MA MB 1 1 = 0 ∧ F k MA MB MB 1 = 1 ∧ F k MA MB 0 1 = 2 ∧ F k MA MB (k - 1) 1 = 3 ∧
      ∀ r, r < k → F k MA MB r 1 ≠ 4 := by
  refine ⟨?_, ?_, ?_, ?_, fun r hr => ?_⟩ <;> unfold F <;>
    split_ifs <;> first | rfl | contradiction | omega | decide

/-- For `MA < t ≤ MB` (`h1`, `h2`), under `2 ≤ MA` (`hA`), `MA + 2 ≤ MB` (`hB`) and `MB + 2 ≤ k` (`hC`), ranks `t` and `MA` are on node `1`, rank `0` on node `2`, rank `k - 1` on node `3` and rank `1` on node `4`, and no rank `r < k` is on node `0`: node `0` is the hole in `F k MA MB` at time `t`. -/
private theorem F_hole0 {k MA MB : ℕ} (hA : 2 ≤ MA) (hB : MA + 2 ≤ MB) (hC : MB + 2 ≤ k)
    {t : ℕ} (h1 : MA < t) (h2 : t ≤ MB) :
    F k MA MB t t = 1 ∧ F k MA MB MA t = 1 ∧ F k MA MB 0 t = 2 ∧ F k MA MB (k - 1) t = 3 ∧
      F k MA MB 1 t = 4 ∧ ∀ r, r < k → F k MA MB r t ≠ 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, fun r hr => ?_⟩ <;> unfold F <;>
    split_ifs <;> first | rfl | contradiction | omega | decide

private theorem F_hole3 {k MA MB : ℕ} (hA : 2 ≤ MA) (hB : MA + 2 ≤ MB) (hC : MB + 2 ≤ k) :
    F k MA MB MB k = 0 ∧ F k MA MB MA k = 1 ∧ F k MA MB 0 k = 2 ∧ F k MA MB 1 k = 4 ∧
      ∀ r, r < k → F k MA MB r k ≠ 3 := by
  refine ⟨?_, ?_, ?_, ?_, fun r hr => ?_⟩ <;> unfold F <;>
    split_ifs <;> first | rfl | contradiction | omega | decide

private theorem F_hole1 {k MA MB : ℕ} (hA : 2 ≤ MA) (hB : MA + 2 ≤ MB) (hC : MB + 2 ≤ k) :
    F k MA MB MB (k + MA + 1) = 0 ∧ F k MA MB (MA + 1) (k + MA + 1) = 2 ∧
      F k MA MB MA (k + MA + 1) = 2 ∧ F k MA MB 0 (k + MA + 1) = 3 ∧
      F k MA MB (k - 1) (k + MA + 1) = 4 ∧ ∀ r, r < k → F k MA MB r (k + MA + 1) ≠ 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, fun r hr => ?_⟩ <;> unfold F <;>
    split_ifs <;> first | rfl | contradiction | omega | decide

private theorem F_ready {k MA MB : ℕ} (hA : 2 ≤ MA) (hB : MA + 2 ≤ MB) (hC : MB + 2 ≤ k)
    (i : ℕ) (hi : i < k) :
    F k MA MB (if MB + i < k then MB + i else MB + i - k) (k + MB) =
      0 - (((if i = 0 then 0 else if i < k - MB then 1 else if i < k - MB + MA then 2
        else if i = k - MB + MA then 3 else 4 : ℕ)) : ZMod 5) := by
  unfold F; split_ifs <;> first | contradiction | omega | decide


theorem manyPrefix (alg : RingProgram) (moving : Prop) (moves : Moves alg moving)
    (hk : 0 < alg.robots) (c : Config alg) (hc : Start (alg := alg) c)
    (many : ∃ i j, i ≠ j ∧ c i = 1 ∧ c j = 1) :
    Nonempty (Prefix alg moving hk c) := by
  classical
  obtain ⟨hthree, ⟨a₁, a₂, ha, ha₁, ha₂⟩, ⟨C₁, D, hCD, hC₁, hD⟩⟩ := hc
  obtain ⟨b₁, b₂, hb, hb₁, hb₂⟩ := many
  have hval : ∀ j, c j = 0 ∨ c j = 1 ∨ c j = 3 := fun j => (hthree (c j)).1 ⟨j, rfl⟩
  have ne : ∀ i j : Fin alg.robots, c i ≠ c j → i ≠ j := fun i j h e => h (e ▸ rfl)
  have a₁C : a₁ ≠ C₁ := ne _ _ (by rw [ha₁, hC₁]; decide)
  have a₂C : a₂ ≠ C₁ := ne _ _ (by rw [ha₂, hC₁]; decide)
  have b₁C : b₁ ≠ C₁ := ne _ _ (by rw [hb₁, hC₁]; decide)
  have b₂C : b₂ ≠ C₁ := ne _ _ (by rw [hb₂, hC₁]; decide)
  have b₁a : b₁ ≠ a₂ := ne _ _ (by rw [hb₁, ha₂]; decide)
  have b₂a : b₂ ≠ a₂ := ne _ _ (by rw [hb₂, ha₂]; decide)
  have Da : D ≠ a₂ := ne _ _ (by rw [hD, ha₂]; decide)
  have Db : D ≠ b₂ := ne _ _ (by rw [hD, hb₂]; decide)
  -- the rank key
  obtain ⟨key, hkey⟩ : ∃ key : Fin alg.robots → ℕ, key = fun j =>
      if j = C₁ then 0 else if j = a₂ then 2 else if c j = 0 then 1
      else if j = b₂ then 4 else if c j = 1 then 3 else 5 := ⟨_, rfl⟩
  have hkc : ∀ j, (key j = 0 ∧ j = C₁) ∨ (key j = 1 ∧ c j = 0) ∨ (key j = 2 ∧ j = a₂) ∨
      (key j = 3 ∧ c j = 1) ∨ (key j = 4 ∧ j = b₂) ∨ (key j = 5 ∧ c j = 3) := by
    intro j
    simp only [hkey]
    split_ifs with h1 h2 h3 h4 h5
    · exact Or.inl ⟨rfl, h1⟩
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, h2⟩))
    · exact Or.inr (Or.inl ⟨rfl, h3⟩)
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, h4⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, h5⟩)))
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, ?_⟩))))
      rcases hval j with h | h | h
      · exact absurd h h3
      · exact absurd h h5
      · exact h
  have DC : D ≠ C₁ := fun h => hCD h.symm
  have n10 : (1 : ZMod 5) ≠ 0 := by decide
  have n30 : (3 : ZMod 5) ≠ 0 := by decide
  have n31 : (3 : ZMod 5) ≠ 1 := by decide
  have kC : key C₁ = 0 := by simp only [hkey, ↓reduceIte]
  have ka₂ : key a₂ = 2 := by simp only [hkey, a₂C, ↓reduceIte]
  have ka₁ : key a₁ = 1 := by simp only [hkey, a₁C, ha, ha₁, ↓reduceIte]
  have kb₂ : key b₂ = 4 := by simp only [hkey, b₂C, b₂a, hb₂, n10, ↓reduceIte]
  have kb₁ : key b₁ = 3 := by simp only [hkey, b₁C, b₁a, hb, hb₁, n10, ↓reduceIte]
  have kD : key D = 5 := by simp only [hkey, DC, Da, Db, hD, n30, n31, ↓reduceIte]
  have k0 : ∀ j, key j = 0 → j = C₁ := fun j h => by
    rcases hkc j with ⟨_, h'⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩
    · exact h'
    all_goals omega
  obtain ⟨σ, hσ⟩ : ∃ σ : Equiv.Perm (Fin alg.robots), Monotone (key ∘ σ) :=
    ⟨_, Tuple.monotone_sort key⟩
  obtain ⟨τ, hτ⟩ : ∃ τ : Fin alg.robots → ℕ, τ = fun j => (σ.symm j).val := ⟨_, rfl⟩
  have τσ : ∀ i, τ (σ i) = i.val := fun i => by simp [hτ]
  have τlt : ∀ j, τ j < alg.robots := fun j => by simp [hτ]
  have τinj : ∀ i j, τ i = τ j → i = j := fun i j h => by
    simp only [hτ] at h; exact σ.symm.injective (Fin.ext h)
  have hlt : ∀ i j, key i < key j → τ i < τ j := by
    intro i j h
    by_contra h'
    have := hσ (show σ.symm j ≤ σ.symm i from Fin.le_def.2 (by simp only [hτ] at h'; omega))
    simp only [Function.comp_apply, Equiv.apply_symm_apply] at this
    omega
  have τC : τ C₁ = 0 := by
    have := hσ (show (⟨0, hk⟩ : Fin alg.robots) ≤ σ.symm C₁ from Fin.le_def.2 (Nat.zero_le _))
    simp only [Function.comp_apply, Equiv.apply_symm_apply, kC] at this
    have := k0 _ (Nat.le_zero.1 this)
    rw [← this, τσ]
  obtain ⟨MA, hMA⟩ : ∃ MA, MA = τ a₂ := ⟨_, rfl⟩
  obtain ⟨MB, hMB⟩ : ∃ MB, MB = τ b₂ := ⟨_, rfl⟩
  have rng : ∀ j, (τ j = 0 ∧ c j = 3) ∨ (0 < τ j ∧ τ j < MA ∧ c j = 0) ∨
      (τ j = MA ∧ c j = 0) ∨ (MA < τ j ∧ τ j < MB ∧ c j = 1) ∨ (τ j = MB ∧ c j = 1) ∨
      (MB < τ j ∧ c j = 3) := by
    intro j
    rcases hkc j with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h2]; exact Or.inl ⟨τC, hC₁⟩
    · have := hlt C₁ j (by rw [kC]; omega); have := hlt j a₂ (by rw [ka₂]; omega)
      exact Or.inr (Or.inl ⟨by omega, by omega, h2⟩)
    · rw [h2]; exact Or.inr (Or.inr (Or.inl ⟨hMA.symm, ha₂⟩))
    · have := hlt a₂ j (by rw [ka₂]; omega); have := hlt j b₂ (by rw [kb₂]; omega)
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, h2⟩)))
    · rw [h2]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hMB.symm, hb₂⟩))))
    · have := hlt b₂ j (by rw [kb₂]; omega)
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, h2⟩))))
  have hMA2 : 2 ≤ MA := by
    have := hlt C₁ a₁ (by rw [kC, ka₁]; omega); have := hlt a₁ a₂ (by rw [ka₁, ka₂]; omega)
    omega
  have hMB2 : MA + 2 ≤ MB := by
    have := hlt a₂ b₁ (by rw [ka₂, kb₁]; omega); have := hlt b₁ b₂ (by rw [kb₁, kb₂]; omega)
    omega
  have hMBk : MB + 2 ≤ alg.robots := by
    have := hlt b₂ D (by rw [kb₂, kD]; omega); have := τlt D
    omega
  -- the positions, by rank and time
  obtain ⟨pos, hpos⟩ : ∃ pos : ℕ → Config alg, pos = fun t j => F alg.robots MA MB (τ j) t :=
    ⟨_, rfl⟩
  have hpos' : ∀ t j, pos t j = F alg.robots MA MB (τ j) t := fun t j => by rw [hpos]
  have five : ∀ p : ZMod 5, p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4 := by decide
  have hact : ∀ t, τ (active hk σ t) = t % alg.robots := fun t => by simp [active, τσ]
  have hτact : ∀ t, t < 2 * alg.robots →
      τ (active hk σ t) = if t < alg.robots then t else t - alg.robots :=
    fun t ht => by rw [hact, mod_eq_ite_of_lt_two_mul ht]
  have hP0 : pos 0 = c := by
    funext j
    rw [hpos']
    have hI := F_init (k := alg.robots) (τ j) hMA2 hMB2
    rcases rng j with ⟨h1, h2⟩ | ⟨h1, h1', h2⟩ | ⟨h1, h2⟩ | ⟨h1, h1', h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h2, hI.1 h1]
    · rw [h2, hI.2.1 h1 h1'.le]
    · rw [h2, hI.2.1 (by omega) h1.le]
    · rw [h2, hI.2.2.1 h1 h1'.le]
    · rw [h2, hI.2.2.1 (by omega) h1.le]
    · rw [h2, hI.2.2.2 h1]
  have hstep : ∀ t, t < alg.robots + MB →
      pos (t + 1) = Function.update (pos t) (active hk σ t) (pos (t + 1) (active hk σ t)) := by
    intro t ht
    funext j
    by_cases hj : j = active hk σ t
    · subst hj; simp
    · rw [Function.update_of_ne hj, hpos', hpos']
      have hτa := hτact t (by omega)
      have hne : τ j ≠ τ (active hk σ t) := fun h => hj (τinj _ _ h)
      have := τlt j
      exact F_still (by split_ifs at hτa <;> omega) (by split_ifs at hτa <;> omega)
  have wit : ∀ t i (hi : i < alg.robots) (v : ZMod 5), F alg.robots MA MB i t = v →
      ∃ j, pos t j = v :=
    fun t i hi v h => ⟨σ ⟨i, hi⟩, by rw [hpos', τσ]; exact h⟩
  have mkHole : ∀ t (h : ZMod 5), (∀ r, r < alg.robots → F alg.robots MA MB r t ≠ h) →
      (∀ p, p ≠ h → ∃ j, pos t j = p) → Hole (pos t) h :=
    fun t h h1 h2 p => ⟨fun ⟨j, hj⟩ => by rw [← hj, hpos']; exact h1 _ (τlt j), h2 p⟩
  have k1 : alg.robots - 1 < alg.robots := by omega
  -- full configurations
  have fullA : ∀ t, 2 ≤ t → t ≤ MA → Function.Surjective (pos t) := by
    intro t h1 h2 p
    obtain ⟨e0, e1, e2, e3, e4⟩ := F_fullA hMA2 hMB2 hMBk h1 h2
    rcases five p with rfl | rfl | rfl | rfl | rfl
    · exact wit t _ (by omega) _ e0
    · exact wit t _ (by omega) _ e1
    · exact wit t _ hk _ e2
    · exact wit t _ k1 _ e3
    · exact wit t _ (by omega) _ e4
  have fullB : ∀ t, MB < t → t < alg.robots → Function.Surjective (pos t) := by
    intro t h1 h2 p
    obtain ⟨e0, e1, e2, e3, e4⟩ := F_fullB hMA2 hMB2 h1 h2
    rcases five p with rfl | rfl | rfl | rfl | rfl
    · exact wit t _ (by omega) _ e0
    · exact wit t _ (by omega) _ e1
    · exact wit t _ hk _ e2
    · exact wit t _ h2 _ e3
    · exact wit t _ (by omega) _ e4
  have fullC : ∀ t, alg.robots < t → t ≤ alg.robots + MA → Function.Surjective (pos t) := by
    intro t h1 h2 p
    obtain ⟨e0, e1, e2, e3, e4⟩ := F_fullC hMA2 hMB2 hMBk h1 h2
    rcases five p with rfl | rfl | rfl | rfl | rfl
    · exact wit t _ (by omega) _ e0
    · exact wit t _ (by omega) _ e1
    · exact wit t _ (by omega) _ e2
    · exact wit t _ hk _ e3
    · exact wit t _ k1 _ e4
  have fullD : ∀ t, alg.robots + MA + 2 ≤ t → t ≤ alg.robots + MB →
      Function.Surjective (pos t) := by
    intro t h1 h2 p
    obtain ⟨e0, e1, e2, e3, e4⟩ := F_fullD hMA2 hMB2 hMBk h1 h2
    rcases five p with rfl | rfl | rfl | rfl | rfl
    · exact wit t _ (by omega) _ e0
    · exact wit t _ (by omega) _ e1
    · exact wit t _ (by omega) _ e2
    · exact wit t _ hk _ e3
    · exact wit t _ k1 _ e4
  -- configurations with one hole
  obtain ⟨g4a, g4b, g4c, g4d, g4e⟩ := F_hole4 hMA2 hMB2 hMBk
  have hole4 : Hole (pos 1) 4 := by
    refine mkHole 1 4 g4e (fun p hp => ?_)
    rcases five p with rfl | rfl | rfl | rfl | rfl
    · exact wit 1 _ (by omega) _ g4a
    · exact wit 1 _ (by omega) _ g4b
    · exact wit 1 _ hk _ g4c
    · exact wit 1 _ k1 _ g4d
    · exact absurd rfl hp
  have hole0 : ∀ t, MA < t → t ≤ MB → Hole (pos t) 0 := by
    intro t h1 h2
    obtain ⟨_, e1, e2, e3, e4, e5⟩ := F_hole0 hMA2 hMB2 hMBk h1 h2
    refine mkHole t 0 e5 (fun p hp => ?_)
    rcases five p with rfl | rfl | rfl | rfl | rfl
    · exact absurd rfl hp
    · exact wit t _ (by omega) _ e1
    · exact wit t _ hk _ e2
    · exact wit t _ k1 _ e3
    · exact wit t _ (by omega) _ e4
  obtain ⟨g3a, g3b, g3c, g3d, g3e⟩ := F_hole3 hMA2 hMB2 hMBk
  have hole3 : Hole (pos alg.robots) 3 := by
    refine mkHole _ 3 g3e (fun p hp => ?_)
    rcases five p with rfl | rfl | rfl | rfl | rfl
    · exact wit _ _ (by omega) _ g3a
    · exact wit _ _ (by omega) _ g3b
    · exact wit _ _ hk _ g3c
    · exact absurd rfl hp
    · exact wit _ _ (by omega) _ g3d
  obtain ⟨g1a, g1b, g1c, g1d, g1e, g1f⟩ := F_hole1 hMA2 hMB2 hMBk
  have hole1 : Hole (pos (alg.robots + MA + 1)) 1 := by
    refine mkHole _ 1 g1f (fun p hp => ?_)
    rcases five p with rfl | rfl | rfl | rfl | rfl
    · exact wit _ _ (by omega) _ g1a
    · exact absurd rfl hp
    · exact wit _ _ (by omega) _ g1c
    · exact wit _ _ hk _ g1d
    · exact wit _ _ k1 _ g1e
  -- every step is a legal move
  have hLeg : ∀ t, t < alg.robots + MB → (t < 2 ∨ moving) →
      Legal alg (pos t) (active hk σ t) (pos (t + 1) (active hk σ t)) := by
    intro t ht hmv
    have hτa := hτact t (by omega)
    generalize active hk σ t = a at hτa ⊢
    have hr : (t < alg.robots ∧ τ a = t) ∨ (alg.robots ≤ t ∧ τ a + alg.robots = t) := by
      split_ifs at hτa <;> omega
    have hadj : pos (t + 1) a = pos t a + 1 ∨ pos (t + 1) a = pos t a - 1 := by
      rw [hpos', hpos']; exact F_adj (by omega) (τlt a) ht
    rcases (show t = 0 ∨ t = 1 ∨ (2 ≤ t ∧ t ≤ MA) ∨ (MA < t ∧ t ≤ MB) ∨
        (MB < t ∧ t < alg.robots) ∨ t = alg.robots ∨
        (alg.robots < t ∧ t ≤ alg.robots + MA) ∨ t = alg.robots + MA + 1 ∨
        (alg.robots + MA + 2 ≤ t ∧ t < alg.robots + MB) by omega)
      with h | h | h | h | h | h | h | h | h
    · subst h
      have haC : a = C₁ := τinj _ _ (by rw [τC]; omega)
      rw [haC]
      have h1 : pos (0 + 1) C₁ = 2 := by rw [hpos', τC]; exact g4c
      rw [h1, hP0]
      exact moves.first c C₁ hthree hC₁
    · subst h
      have hv : pos 1 a = 0 := by rw [hpos', show τ a = 1 by omega]; exact g4a
      exact moves.endNode _ a 4 hole4 (by rw [hv]; decide) _ hadj
    · exact moves.full (hmv.resolve_left (by omega)) _ (fullA t h.1 h.2) a _ hadj
    · have hv : pos t a = 1 := by
        rw [hpos', show τ a = t by omega]; exact (F_hole0 hMA2 hMB2 hMBk h.1 h.2).1
      exact moves.endNode _ a 0 (hole0 t h.1 h.2) (by rw [hv]; decide) _ hadj
    · exact moves.full (hmv.resolve_left (by omega)) _ (fullB t h.1 h.2) a _ hadj
    · subst h
      have hv : pos alg.robots a = 2 := by rw [hpos', show τ a = 0 by omega]; exact g3c
      exact moves.endNode _ a 3 hole3 (by rw [hv]; decide) _ hadj
    · exact moves.full (hmv.resolve_left (by omega)) _ (fullC t h.1 h.2) a _ hadj
    · subst h
      have hv : pos (alg.robots + MA + 1) a = 2 := by
        rw [hpos', show τ a = MA + 1 by omega]; exact g1b
      exact moves.endNode _ a 1 hole1 (by rw [hv]; decide) _ hadj
    · exact moves.full (hmv.resolve_left (by omega)) _ (fullD t h.1 h.2.le) a _ hadj
  have safe : ∀ t, ¬ Gathered (pos t) := fun t =>
    not_gathered_of _ C₁ b₂ (by rw [hpos', hpos', τC, ← hMB]; exact F_safe t hMA2 hMB2)
  by_cases hm : moving
  · have hready : Ready (alg := alg) hk σ (alg.robots + MB) (pos (alg.robots + MB)) := by
      obtain ⟨r, hr1, hr2, hr3⟩ := mkRank (k := alg.robots)
        (fun i => if i = 0 then 0 else if i < alg.robots - MB then 1
          else if i < alg.robots - MB + MA then 2
          else if i = alg.robots - MB + MA then 3 else 4)
        (fun i => by split_ifs <;> omega)
        (fun i j h => by split_ifs <;> omega)
        (fun q hq => by
          interval_cases q
          · exact ⟨0, by omega, by split_ifs <;> omega⟩
          · exact ⟨1, by omega, by split_ifs <;> omega⟩
          · exact ⟨alg.robots - MB, by omega, by split_ifs <;> omega⟩
          · exact ⟨alg.robots - MB + MA, by omega, by split_ifs <;> omega⟩
          · exact ⟨alg.robots - 1, by omega, by split_ifs <;> omega⟩)
      refine ⟨0, r, hr1, hr2, fun i => ?_⟩
      rw [hr3 i]
      have hi := i.2
      have hτj : τ (active hk σ (alg.robots + MB + i.val)) =
          if MB + i.val < alg.robots then MB + i.val else MB + i.val - alg.robots := by
        rw [hact, show alg.robots + MB + i.val = alg.robots + (MB + i.val) by omega,
          Nat.add_mod_left, mod_eq_ite_of_lt_two_mul (by omega)]
      rw [hpos', hτj]
      exact F_ready hMA2 hMB2 hMBk i.val hi
    exact ⟨⟨σ, alg.robots + MB, pos, hP0,
      fun t ht => ⟨_, hLeg t ht (Or.inr hm), hstep t ht⟩,
      fun t _ => safe t, fullD _ (by omega) le_rfl, fun _ => hready⟩⟩
  · exact ⟨⟨σ, 2, pos, hP0,
      fun t ht => ⟨_, hLeg t (by omega) (Or.inl ht), hstep t (by omega)⟩,
      fun t _ => safe t, fullA 2 le_rfl hMA2, fun h => absurd h hm⟩⟩

end MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.TowerHole

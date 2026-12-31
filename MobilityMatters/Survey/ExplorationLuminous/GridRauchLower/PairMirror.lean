module

public import MobilityMatters.Survey.ExplorationLuminous.GridRauchLower.CornerBoxes

@[expose] public section

/-!
# Reflections and translations of the adversary's runs (subtask of hub task 157)

The robots of `model_grid_fsync_perpetual` see only their neighbourhood, through a frame the
adversary chooses ([Rauch2021Chirality] p. 98).  So if a configuration `c'` is the image of `c`
under an isometry `isoV fx fy b0` of `ℤ²` (reflect the first and/or second coordinate, then
translate), and the isometry maps the grid neighbourhood of every robot onto the grid neighbourhood
of its image, then the run from `c'` with the transformed frames `isoF` is the image of the run
from `c`: same lights, same states, positions mapped by the isometry.  This is the tool behind the
mirror lookahead of [Rauch2021Chirality] Lemma 6 (p. 102: the adversary chooses the side of a
symmetric configuration) and behind translation invariance far from the walls.

| source | Lean name | status |
|---|---|---|
| frames compose with axis reflections | `isoF_fwd` | PROVED |
| image of a run under a local isometry of the grid (helpers `egoView_iso`, `emove_iso`, `step_iso`) | `polConf_iso` | PROVED |
-/

namespace MobilityMatters.Survey.ExplorationLuminous.GridRauchLower

open MobilityMatters.Assemble.GridEgo

/-- The isometry `v ↦ (±v.1, ±v.2) + b` of `ℤ²`: reflect the first coordinate if `fx`, the second
if `fy`, then translate by `b`. -/
def isoV (fx fy : Bool) (b : ℤ × ℤ) (v : ℤ × ℤ) : ℤ × ℤ :=
  ((if fx then -v.1 else v.1) + b.1, (if fy then -v.2 else v.2) + b.2)

/-- The frame that names the `isoV`-image of a displacement as `f` names the displacement. -/
def isoF (fx fy : Bool) (f : GFrame) : GFrame :=
  (if fx then flipFirst else id) ((if fy then flipSecond else id) f)

/-- `v` is the `gAx` of a node of the `a × b` grid. -/
def InGrid (a b : ℕ) (v : ℤ × ℤ) : Prop :=
  0 ≤ v.1 ∧ v.1 < a ∧ 0 ≤ v.2 ∧ v.2 < b

/-- The image policy: in round `s`, the frames that `π` plays in round `s` of its run from `c`,
transformed by `isoF` (whatever the configuration). -/
noncomputable def isoPol {col K : ℕ} (p : EgoProgram col K) (a b : ℕ) (fx fy : Bool)
    (π : ℕ → Cfg p a b → Fin p.robots → GFrame) (c : Cfg p a b) :
    ℕ → Cfg p a b → Fin p.robots → GFrame :=
  fun s _ j => isoF fx fy (π s (polConf p a b π c s) j)

/-- `isoV` with translation `0` maps differences: the isometry is affine. -/
theorem isoV_sub (fx fy : Bool) (b0 v u : ℤ × ℤ) :
    isoV fx fy b0 v - isoV fx fy b0 u = isoV fx fy 0 (v - u) := by
  obtain ⟨v1, v2⟩ := v
  obtain ⟨u1, u2⟩ := u
  cases fx <;> cases fy <;> simp only [isoV, Prod.mk_sub_mk, Prod.fst_zero, Prod.snd_zero,
    Bool.false_eq_true, ite_true, ite_false, Prod.mk.injEq] <;> constructor <;> ring

/-- The inverse of `isoV fx fy b0` is `x ↦ isoV fx fy 0 (x - b0)`. -/
theorem isoV_inv (fx fy : Bool) (b0 x : ℤ × ℤ) :
    isoV fx fy b0 (isoV fx fy 0 (x - b0)) = x := by
  obtain ⟨x1, x2⟩ := x
  obtain ⟨b1, b2⟩ := b0
  cases fx <;> cases fy <;> simp only [isoV, Prod.mk_sub_mk, Prod.fst_zero, Prod.snd_zero,
    Bool.false_eq_true, ite_true, ite_false, Prod.mk.injEq] <;> constructor <;> ring

/-- The linear part of `isoV` preserves the Manhattan norm. -/
theorem mNorm_isoV0 (fx fy : Bool) (d : ℤ × ℤ) : mNorm (isoV fx fy 0 d) = mNorm d := by
  obtain ⟨d1, d2⟩ := d
  cases fx <;> cases fy <;> simp [isoV, mNorm]

/-- The integer coordinates `gAx w` of every node `w` of the `a × b` grid satisfy the bounds
`InGrid a b`.  Together with the converse `exists_gAx_of_inGrid` it is used in `egoView_iso` and
`emove_iso`. -/
theorem inGrid_gAx {a b : ℕ} (w : Fin a × Fin b) : InGrid a b (gAx w) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [gAx] <;> omega

/-- Converse of `inGrid_gAx`: if the integer point `v` satisfies the bounds `InGrid a b`, then `v`
is `gAx w` for some node `w` of the `a × b` grid.  `egoView_iso` and `emove_iso` use it to turn a
point known only by its coordinates into a node. -/
theorem exists_gAx_of_inGrid {a b : ℕ} {v : ℤ × ℤ} (h : InGrid a b v) :
    ∃ w : Fin a × Fin b, gAx w = v := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨(⟨v.1.toNat, by omega⟩, ⟨v.2.toNat, by omega⟩), ?_⟩
  apply Prod.ext
  · show ((v.1.toNat : ℕ) : ℤ) = v.1
    omega
  · show ((v.2.toNat : ℕ) : ℤ) = v.2
    omega

/-- The transformed frame reads the image of a displacement as the frame reads the displacement. -/
theorem isoF_fwd (fx fy : Bool) (f : GFrame) (u : ℤ × ℤ) :
    (isoF fx fy f).fwd (isoV fx fy 0 u) = f.fwd u := by
  obtain ⟨u1, u2⟩ := u
  cases fx <;> cases fy
  · show f.fwd _ = f.fwd _
    congr 1
    simp [isoV]
  · show (flipSecond f).fwd _ = f.fwd _
    rw [fwd_flipSecond]
    congr 1
    simp [isoV, qMirror]
  · show (flipFirst f).fwd _ = f.fwd _
    rw [fwd_flipFirst]
    congr 1
    simp [isoV, xMirror]
  · show (flipFirst (flipSecond f)).fwd _ = f.fwd _
    rw [fwd_flipFirst, fwd_flipSecond]
    congr 1
    simp [isoV, xMirror, qMirror]

/-- **The view through the transformed frame at the image** equals the view at the original. -/
theorem egoView_iso {C : Type*} {k a b : ℕ} (fx fy : Bool) (b0 : ℤ × ℤ) (cp cp' : Fin k → (Fin a × Fin b) × C)
    (F : Fin k → GFrame) (i : Fin k)
    (h0 : ∀ j, gAx (cp' j).1 = isoV fx fy b0 (gAx (cp j).1) ∧ (cp' j).2 = (cp j).2)
    (hv : ∀ v : ℤ × ℤ, mNorm (v - gAx (cp i).1) ≤ 1 →
      (InGrid a b v ↔ InGrid a b (isoV fx fy b0 v))) :
    egoView a b 1 (fun j => isoF fx fy (F j)) cp' i = egoView a b 1 F cp i := by
  have hd : ∀ j, gAx (cp' j).1 - gAx (cp' i).1 = isoV fx fy 0 (gAx (cp j).1 - gAx (cp i).1) := by
    intro j
    rw [(h0 j).1, (h0 i).1, isoV_sub]
  unfold egoView
  dsimp only
  congr 1
  · ext δ
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨w', hw', hδ⟩
      set v := isoV fx fy 0 (gAx w' - b0) with hvdef
      have himg : isoV fx fy b0 v = gAx w' := isoV_inv fx fy b0 (gAx w')
      have hdiff : gAx w' - gAx (cp' i).1 = isoV fx fy 0 (v - gAx (cp i).1) := by
        rw [← himg, (h0 i).1, isoV_sub]
      have hvn : mNorm (v - gAx (cp i).1) ≤ 1 := by
        rw [← mNorm_isoV0 fx fy, ← hdiff]
        exact hw'
      obtain ⟨w, hw⟩ := exists_gAx_of_inGrid ((hv v hvn).mpr (himg ▸ inGrid_gAx w'))
      refine ⟨w, hw ▸ hvn, ?_⟩
      rw [← hδ, hdiff, isoF_fwd, hw]
    · rintro ⟨w, hw, hδ⟩
      obtain ⟨w', hw'⟩ := exists_gAx_of_inGrid ((hv (gAx w) hw).mp (inGrid_gAx w))
      have hdiff : gAx w' - gAx (cp' i).1 = isoV fx fy 0 (gAx w - gAx (cp i).1) := by
        rw [hw', (h0 i).1, isoV_sub]
      refine ⟨w', ?_, ?_⟩
      · rw [hdiff, mNorm_isoV0]
        exact hw
      · rw [hdiff, isoF_fwd, hδ]
  · funext δ
    have hfil : Finset.univ.filter (fun j => mNorm (gAx (cp' j).1 - gAx (cp' i).1) ≤ 1 ∧
          (isoF fx fy (F i)).fwd (gAx (cp' j).1 - gAx (cp' i).1) = δ) =
        Finset.univ.filter (fun j => mNorm (gAx (cp j).1 - gAx (cp i).1) ≤ 1 ∧
          (F i).fwd (gAx (cp j).1 - gAx (cp i).1) = δ) := by
      apply Finset.filter_congr
      intro j _
      rw [hd j, mNorm_isoV0, isoF_fwd]
    rw [hfil]
    apply Multiset.map_congr rfl
    intro j _
    exact (h0 j).2

/-- **The move at the image** is the image of the move. -/
theorem emove_iso {C : Type*} {k a b : ℕ} (fx fy : Bool) (b0 : ℤ × ℤ) (cp cp' : Fin k → (Fin a × Fin b) × C)
    (f : GFrame) (i : Fin k) (act : MobilityMatters.Graphs.RobotAct (ℤ × ℤ))
    (hi : gAx (cp' i).1 = isoV fx fy b0 (gAx (cp i).1))
    (hv : ∀ v : ℤ × ℤ, mNorm (v - gAx (cp i).1) ≤ 1 →
      (InGrid a b v ↔ InGrid a b (isoV fx fy b0 v))) :
    gAx (emove (isoF fx fy f) cp' i act) = isoV fx fy b0 (gAx (emove f cp i act)) := by
  rcases emove_cases f cp i act with hf | ⟨hf1, δ, hact, hfδ⟩
  · rw [hf, ← hi]
    rcases emove_cases (isoF fx fy f) cp' i act with hg | ⟨hg1, δ', hact', hgδ⟩
    · rw [hg]
    · exfalso
      set w' := emove (isoF fx fy f) cp' i act
      set v := isoV fx fy 0 (gAx w' - b0) with hvdef
      have himg : isoV fx fy b0 v = gAx w' := isoV_inv fx fy b0 (gAx w')
      have hdiff : gAx w' - gAx (cp' i).1 = isoV fx fy 0 (v - gAx (cp i).1) := by
        rw [← himg, hi, isoV_sub]
      have hvn : mNorm (v - gAx (cp i).1) = 1 := by
        rw [← mNorm_isoV0 fx fy, ← hdiff]
        exact hg1
      obtain ⟨w, hw⟩ := exists_gAx_of_inGrid ((hv v (le_of_eq hvn)).mpr (himg ▸ inGrid_gAx w'))
      have hw1 : mNorm (gAx w - gAx (cp i).1) = 1 := hw ▸ hvn
      have hfw : f.fwd (gAx w - gAx (cp i).1) = δ' := by
        rw [← hgδ, hdiff, isoF_fwd, hw]
      have h1 := emove_step_eq f cp i δ' w hw1 hfw
      rw [← hact', hf] at h1
      rw [← h1, sub_self, mNorm_zero] at hw1
      exact absurd hw1 (by decide)
  · set w := emove f cp i act
    obtain ⟨w', hw'⟩ := exists_gAx_of_inGrid ((hv (gAx w) (le_of_eq hf1)).mp (inGrid_gAx w))
    have hdiff : gAx w' - gAx (cp' i).1 = isoV fx fy 0 (gAx w - gAx (cp i).1) := by
      rw [hw', hi, isoV_sub]
    have hw'1 : mNorm (gAx w' - gAx (cp' i).1) = 1 := by
      rw [hdiff, mNorm_isoV0]
      exact hf1
    have hgδ : (isoF fx fy f).fwd (gAx w' - gAx (cp' i).1) = δ := by
      rw [hdiff, isoF_fwd, hfδ]
    have h1 := emove_step_eq (isoF fx fy f) cp' i δ w' hw'1 hgδ
    rw [hact, h1, hw']

/-- **One round at the image**: the round with the transformed frames from the image of `c` is
the image of the round from `c`. -/
theorem step_iso {col K : ℕ} (p : EgoProgram col K) (a b : ℕ) (fx fy : Bool) (b0 : ℤ × ℤ)
    (F : Fin p.robots → GFrame) (c c' : Cfg p a b)
    (h0 : ∀ i, gAx (pos p a b c' i) = isoV fx fy b0 (gAx (pos p a b c i)) ∧
      (c' i).1.2 = (c i).1.2 ∧ (c' i).2 = (c i).2)
    (hvalid : ∀ i (v : ℤ × ℤ), mNorm (v - gAx (pos p a b c i)) ≤ 1 →
      (InGrid a b v ↔ InGrid a b (isoV fx fy b0 v))) (i : Fin p.robots) :
    gAx (pos p a b (Common.step (egoSystem a b 1 (Fin col) p.robots) (p.toAlgorithm a b 1)
        Set.univ (fun j => isoF fx fy (F j)) c') i) =
        isoV fx fy b0 (gAx (pos p a b (Common.step (egoSystem a b 1 (Fin col) p.robots)
          (p.toAlgorithm a b 1) Set.univ F c) i)) ∧
      (Common.step (egoSystem a b 1 (Fin col) p.robots) (p.toAlgorithm a b 1)
        Set.univ (fun j => isoF fx fy (F j)) c' i).1.2 =
        (Common.step (egoSystem a b 1 (Fin col) p.robots) (p.toAlgorithm a b 1) Set.univ F c i).1.2 ∧
      (Common.step (egoSystem a b 1 (Fin col) p.robots) (p.toAlgorithm a b 1)
        Set.univ (fun j => isoF fx fy (F j)) c' i).2 =
        (Common.step (egoSystem a b 1 (Fin col) p.robots) (p.toAlgorithm a b 1) Set.univ F c i).2 := by
  have hcp : ∀ j, gAx (cpos p a b c' j).1 = isoV fx fy b0 (gAx (cpos p a b c j).1) ∧
      (cpos p a b c' j).2 = (cpos p a b c j).2 := fun j => ⟨(h0 j).1, (h0 j).2.1⟩
  have hview : egoView a b 1 (fun j => isoF fx fy (F j)) (cpos p a b c') i =
      egoView a b 1 F (cpos p a b c) i :=
    egoView_iso fx fy b0 (cpos p a b c) (cpos p a b c') F i hcp (hvalid i)
  have hstate : (c' i).2 = (c i).2 := (h0 i).2.2
  have e1 := Common.step_active (egoSystem a b 1 (Fin col) p.robots) (p.toAlgorithm a b 1)
    Set.univ (fun j => isoF fx fy (F j)) c' (Set.mem_univ i)
  have e2 := Common.step_active_light (egoSystem a b 1 (Fin col) p.robots) (p.toAlgorithm a b 1)
    Set.univ (fun j => isoF fx fy (F j)) c' (Set.mem_univ i)
  have e3 := Common.step_active_position (egoSystem a b 1 (Fin col) p.robots)
    (p.toAlgorithm a b 1) Set.univ (fun j => isoF fx fy (F j)) c' (Set.mem_univ i)
  have f1 := Common.step_active (egoSystem a b 1 (Fin col) p.robots) (p.toAlgorithm a b 1)
    Set.univ F c (Set.mem_univ i)
  have f2 := Common.step_active_light (egoSystem a b 1 (Fin col) p.robots) (p.toAlgorithm a b 1)
    Set.univ F c (Set.mem_univ i)
  have f3 := Common.step_active_position (egoSystem a b 1 (Fin col) p.robots)
    (p.toAlgorithm a b 1) Set.univ F c (Set.mem_univ i)
  have hl1 : (egoSystem a b 1 (Fin col) p.robots).look (fun j => isoF fx fy (F j))
      (fun j => (c' j).1) i = egoView a b 1 F (cpos p a b c) i := hview
  have hl2 : (egoSystem a b 1 (Fin col) p.robots).look F (fun j => (c j).1) i =
      egoView a b 1 F (cpos p a b c) i := rfl
  rw [hl1] at e1 e2 e3
  rw [hl2] at f1 f2 f3
  have e3' := e3.trans (egoSystem_move _ _ _ _)
  have f3' := f3.trans (egoSystem_move _ _ _ _)
  refine ⟨?_, ?_, ?_⟩
  · show gAx (Common.step (egoSystem a b 1 (Fin col) p.robots) (p.toAlgorithm a b 1)
        Set.univ (fun j => isoF fx fy (F j)) c' i).1.1 = isoV fx fy b0
        (gAx (Common.step (egoSystem a b 1 (Fin col) p.robots) (p.toAlgorithm a b 1)
          Set.univ F c i).1.1)
    rw [e3', f3', hstate]
    exact emove_iso fx fy b0 (cpos p a b c) (cpos p a b c') (F i) i _ (h0 i).1 (hvalid i)
  · rw [e2, f2, hstate]
  · rw [e1, f1, hstate]

/-- **The image of a run.**  If `c'` is the image of `c` under `isoV fx fy b0` (same lights and
states) and, in every round before `T`, the isometry maps the grid nodes around every robot of the
run of `π` from `c` exactly onto grid nodes, then up to round `T` the run of the image policy from
`c'` is the image of the run of `π` from `c`. -/
theorem polConf_iso {col K : ℕ} (p : EgoProgram col K) (a b : ℕ)
    (π : ℕ → Cfg p a b → Fin p.robots → GFrame) (c c' : Cfg p a b) (fx fy : Bool)
    (b0 : ℤ × ℤ) (T : ℕ)
    (h0 : ∀ i, gAx (pos p a b c' i) = isoV fx fy b0 (gAx (pos p a b c i)) ∧
      (c' i).1.2 = (c i).1.2 ∧ (c' i).2 = (c i).2)
    (hvalid : ∀ t, t < T → ∀ i (v : ℤ × ℤ),
      mNorm (v - gAx (pos p a b (polConf p a b π c t) i)) ≤ 1 →
        (InGrid a b v ↔ InGrid a b (isoV fx fy b0 v))) :
    ∀ t, t ≤ T → ∀ i,
      gAx (pos p a b (polConf p a b (isoPol p a b fx fy π c) c' t) i) =
          isoV fx fy b0 (gAx (pos p a b (polConf p a b π c t) i)) ∧
        (polConf p a b (isoPol p a b fx fy π c) c' t i).1.2 = (polConf p a b π c t i).1.2 ∧
        (polConf p a b (isoPol p a b fx fy π c) c' t i).2 = (polConf p a b π c t i).2 := by
  intro t
  induction t with
  | zero => intro _ i; exact h0 i
  | succ t ih =>
    intro ht i
    exact step_iso p a b fx fy b0 (π t (polConf p a b π c t)) (polConf p a b π c t)
      (polConf p a b (isoPol p a b fx fy π c) c' t) (ih (by omega)) (hvalid t (by omega)) i

end MobilityMatters.Survey.ExplorationLuminous.GridRauchLower

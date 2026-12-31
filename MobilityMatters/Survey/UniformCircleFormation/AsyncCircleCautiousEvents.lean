module

public import MobilityMatters.Survey.UniformCircleFormation.Shared.CevRadialDist
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleCautiousSegments
public import MobilityMatters.Survey.UniformCircleFormation.Shared.Helpers03

@[expose] public section

/-!
# Cautious-move arrival and the annulus

Source: [Flocchini2017Uniform] (arXiv version), Algorithm UCF pp. 33–34 (Cautious Move),
Lemmas 5.3.3, 5.3.8–5.3.9 pp. 57–64.

The proof inducts on the actual event states of the run (not on an abstract path record).
`cevPend` is the end of the pending *Move* of a robot (its position if it waits, the end of the
*Move* computed from its snapshot if it holds one, its target if it moves); it is a local copy of
the pending destination of `AsyncCirclePhaseLook`, which imports the parent and cannot be
imported here. Over the prefix, every robot stays on its initial radial track and its pending
end lies between its position and the track's endpoint, so the remaining distance never increases.
If a mover stays at its starting point on the opposite boundary, every nontrivial command issued
in the prefix comes from a Look at maximal remaining distance, hence from the opposite boundary,
and `CritOk.annulus_stop` puts it strictly inside the open annulus: no robot is ever commanded to
its endpoint, so no robot reaches it.

| Source | Lean name | Status |
| --- | --- | --- |
| model: the destination of a *Look* is in `genDest` | `cev_look` | PROVED |
| model: other events keep the pending end and move along the pending segment | `cev_other` | PROVED |
| Flocchini2017Uniform, Lemmas 5.3.3, 5.3.8–5.3.9 | `cautious_arrival_or_annulus` | PROVED |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

noncomputable section

/-- The states of the event runs of `localAlgo n tg`. -/
abbrev CevState (n : ℕ) (tg : View .none → P) :=
  MobilityMatters.Assemble.PlaneEvents.EState (PlaneAlgo.system axes_async (localAlgo n tg))
    (planeState axes_async.memory)

/-- The end of the pending *Move* of robot `i` in a state. -/
def cevPendS {n : ℕ} {tg : View .none → P} (s : CevState n tg) (i : Fin n) : P :=
  match s.phase i with
  | .idle => (s.conf i).1.1
  | .looked a cf =>
      (PlaneAlgo.system axes_async (localAlgo n tg)).move a cf i
        ((PlaneAlgo.algorithm axes_async (localAlgo n tg)).compute (s.conf i).2
          ((PlaneAlgo.system axes_async (localAlgo n tg)).look a cf i)).2.2
  | .moving y => y

/-- The end of the pending *Move* of robot `i` after `t` events. -/
def cevPend {n : ℕ} {tg : View .none → P} (r : PlaneEventRun axes_async (localAlgo n tg))
    (t : ℕ) (i : Fin n) : P :=
  cevPendS (r.state t) i

/-- `FrozenAt r t` holds exactly when every robot's pending end `cevPend r t i` equals its
current position `r.posAt t i`: a waiting robot trivially has this property, while a robot
holding a snapshot or moving must have its computed or target end at its position. -/
theorem cev_frozen_iff {n : ℕ} {tg : View .none → P}
    (r : PlaneEventRun axes_async (localAlgo n tg)) (t : ℕ) :
    FrozenAt r t ↔ ∀ i, cevPend r t i = r.posAt t i := by
  unfold FrozenAt
  apply forall_congr'
  intro i
  unfold cevPend cevPendS
  cases (r.state t).phase i
  · exact iff_of_true trivial rfl
  · rfl
  · rfl

/-- A robot whose phase is `.idle` at time `t` has no pending *Move*: its pending end
`cevPend r t i` is its current position `r.posAt t i`. -/
theorem cev_pend_idle {n : ℕ} {tg : View .none → P}
    (r : PlaneEventRun axes_async (localAlgo n tg)) (t : ℕ) (i : Fin n)
    (h : (r.state t).phase i = .idle) : cevPend r t i = r.posAt t i := by
  unfold cevPend cevPendS
  rw [h]
  rfl

/-- The *Look* of a waiting robot keeps its position; the end of the *Move* it will make lies on
the segment to a destination that Algorithm UCF allows in the current configuration. -/
theorem cev_look {n : ℕ} {W : WalkerRule} {Fs : FinishRule} {Cr : CritRule}
    {target : View .none → P} (hT : GenSpec target W Fs Cr)
    (r : PlaneEventRun axes_async (localAlgo n target)) (t : ℕ) (i : Fin n)
    (hi : (r.state t).phase i = .idle) (hev : r.ev t = .look i) :
    r.posAt (t + 1) i = r.posAt t i ∧
      ∃ D ∈ genDest W Fs Cr (cfgAt r t) (r.posAt t i),
        cevPend r (t + 1) i ∈ segment ℝ (r.posAt t i) D := by
  have hs : r.state (t + 1) = ⟨(r.state t).conf, Function.update (r.state t).phase i
      (MobilityMatters.Assemble.PlaneEvents.Phase.looked (r.adv t) (r.state t).seen)⟩ := by
    show (r.state t).run _ _ (r.adv t) (r.ev t) = _
    rw [hev]
    simp only [MobilityMatters.Assemble.PlaneEvents.EState.run, hi]
  have hp : ∀ v, Function.update (r.state t).phase i v i = v := fun v => Function.update_self _ _ _
  refine ⟨by simp only [PlaneEventRun.posAt, MobilityMatters.Assemble.PlaneEvents.ERun.pos, hs]; rfl, ?_⟩
  set F := (r.adv t).frames i
  refine ⟨F.toGlobal (target ⟨F.toLocal (r.posAt t i), (cfgAt r t).image F.toLocal⟩), ?_, ?_⟩
  · exact hT F _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  · show cevPendS (r.state (t + 1)) i ∈ _
    rw [hs]
    simp only [cevPendS, hp]
    have := stopPoint_mem_segment (r.posAt t i) (F.toGlobal (target ⟨F.toLocal (r.posAt t i),
      (cfgAt r t).image F.toLocal⟩)) ((r.adv t).travel i) 1
    have e : ∀ {a b : P} {A : Set P}, a = b → b ∈ A → a ∈ A := fun h hb => h ▸ hb
    refine e ?_ this
    show stopPoint _ (((r.adv t).frames i).toGlobal (target ⟨_, (visiblePositions .unlimited
      ((r.adv t).frames i) (fun j => ((r.state t).seen j).1) i).toFinset⟩)) _ _ = _
    erw [ucf_visible_all]
    rfl

/-- Every event other than the *Look* of a waiting robot keeps the end of its pending *Move*,
and moves the robot along its pending segment. -/
theorem cev_other {n : ℕ} {tg : View .none → P}
    (r : PlaneEventRun axes_async (localAlgo n tg)) (t : ℕ) (k : Fin n)
    (hk : ¬ (r.ev t = .look k ∧ (r.state t).phase k = .idle)) :
    cevPend r (t + 1) k = cevPend r t k ∧
      r.posAt (t + 1) k ∈ segment ℝ (r.posAt t k) (cevPend r t k) := by
  show cevPendS (r.state (t + 1)) k = cevPendS (r.state t) k ∧
    ((r.state (t + 1)).conf k).1.1 ∈ segment (E := P) ℝ ((r.state t).conf k).1.1
      (cevPendS (r.state t) k)
  have hst : r.state (t + 1) = (r.state t).run (PlaneAlgo.algorithm axes_async (localAlgo n tg))
      (MobilityMatters.Assemble.PlaneEvents.planePaths axes_async (localAlgo n tg))
      (r.adv t) (r.ev t) := rfl
  rw [hst]
  generalize r.state t = s at hk ⊢
  generalize r.ev t = e at hk ⊢
  generalize r.adv t = adv
  have conf_self (v : _) : Function.update s.conf k v k = v := Function.update_self _ _ _
  have conf_other (i : Fin n) (hki : k ≠ i) (v : _) :
      Function.update s.conf i v k = s.conf k := Function.update_of_ne hki _ _
  cases e with
  | idle => exact ⟨rfl, left_mem_segment ℝ _ _⟩
  | look i =>
    by_cases hki : k = i
    · subst i
      cases hphase : s.phase k with
      | idle => exact (hk ⟨rfl, hphase⟩).elim
      | looked a cf =>
        simp only [MobilityMatters.Assemble.PlaneEvents.EState.run, hphase]
        first | exact ⟨rfl, left_mem_segment ℝ _ _⟩ | exact ⟨trivial, left_mem_segment ℝ _ _⟩ | exact left_mem_segment ℝ _ _ | exact ⟨rfl, right_mem_segment ℝ _ _⟩ | exact right_mem_segment ℝ _ _
      | moving y =>
        simp only [MobilityMatters.Assemble.PlaneEvents.EState.run, hphase]
        first | exact ⟨rfl, left_mem_segment ℝ _ _⟩ | exact ⟨trivial, left_mem_segment ℝ _ _⟩ | exact left_mem_segment ℝ _ _ | exact ⟨rfl, right_mem_segment ℝ _ _⟩ | exact right_mem_segment ℝ _ _
    · simp only [MobilityMatters.Assemble.PlaneEvents.EState.run]
      split <;> simp [cevPendS, Function.update_of_ne hki] <;> first | exact ⟨rfl, left_mem_segment ℝ _ _⟩ | exact ⟨trivial, left_mem_segment ℝ _ _⟩ | exact left_mem_segment ℝ _ _ | exact ⟨rfl, right_mem_segment ℝ _ _⟩ | exact right_mem_segment ℝ _ _
  | compute i =>
    simp only [MobilityMatters.Assemble.PlaneEvents.EState.run]
    split
    · rename_i a cf ha
      by_cases hki : k = i
      · subst i
        simp [cevPendS, ha, conf_self]
        first | exact ⟨rfl, left_mem_segment ℝ _ _⟩ | exact ⟨trivial, left_mem_segment ℝ _ _⟩ | exact left_mem_segment ℝ _ _ | exact ⟨rfl, right_mem_segment ℝ _ _⟩ | exact right_mem_segment ℝ _ _
      · simp [cevPendS, conf_other i hki, Function.update_of_ne hki]
        first | exact ⟨rfl, left_mem_segment ℝ _ _⟩ | exact ⟨trivial, left_mem_segment ℝ _ _⟩ | exact left_mem_segment ℝ _ _ | exact ⟨rfl, right_mem_segment ℝ _ _⟩ | exact right_mem_segment ℝ _ _
    · exact ⟨rfl, left_mem_segment ℝ _ _⟩
  | progress i q =>
    simp only [MobilityMatters.Assemble.PlaneEvents.EState.run]
    split
    · rename_i y hm
      split
      · rename_i hq
        by_cases hki : k = i
        · subst i
          change (q : P) ∈ segment (E := P) ℝ (s.conf k).1.1 y at hq
          simp [cevPendS, hm, conf_self]
          exact ⟨rfl, hq⟩
        · simp [cevPendS, conf_other i hki]
          first | exact ⟨rfl, left_mem_segment ℝ _ _⟩ | exact ⟨trivial, left_mem_segment ℝ _ _⟩ | exact left_mem_segment ℝ _ _ | exact ⟨rfl, right_mem_segment ℝ _ _⟩ | exact right_mem_segment ℝ _ _
      · exact ⟨rfl, left_mem_segment ℝ _ _⟩
    · exact ⟨rfl, left_mem_segment ℝ _ _⟩
  | arrive i =>
    simp only [MobilityMatters.Assemble.PlaneEvents.EState.run]
    split
    · rename_i y hm
      by_cases hki : k = i
      · subst i
        simp [cevPendS, hm, conf_self, Function.update_self]
        first | exact ⟨rfl, left_mem_segment ℝ _ _⟩ | exact ⟨trivial, left_mem_segment ℝ _ _⟩ | exact left_mem_segment ℝ _ _ | exact ⟨rfl, right_mem_segment ℝ _ _⟩ | exact right_mem_segment ℝ _ _
      · simp [cevPendS, conf_other i hki, Function.update_of_ne hki]
        first | exact ⟨rfl, left_mem_segment ℝ _ _⟩ | exact ⟨trivial, left_mem_segment ℝ _ _⟩ | exact left_mem_segment ℝ _ _ | exact ⟨rfl, right_mem_segment ℝ _ _⟩ | exact right_mem_segment ℝ _ _
    · exact ⟨rfl, left_mem_segment ℝ _ _⟩

/-! ## Radial geometry of a track -/

theorem cev_endpoint_eq (S : Finset P) (dir : Bool) (x : P) :
    cautiousEndpoint S dir x = center S +
      ((if dir then radius S else radius S / 3) / dist x (center S)) • (x - center S) := by
  cases dir <;> simp [cautiousEndpoint, foot, antiFoot]

/-- Scaling the ray vector `x - c` by `ρ / dist x c` and adding it to `c` places a point at
distance exactly `ρ` from `c`, provided `x ≠ c` (`hd`) and `ρ` is nonnegative (`hρ`). -/
theorem cev_radial_dist {c x : P} {ρ : ℝ} (hd : 0 < dist x c) (hρ : 0 ≤ ρ) :
    dist (c + (ρ / dist x c) • (x - c)) c = ρ :=
  MobilityMatters.Survey.UniformCircleFormation.Shared.radial_dist_shared hd hρ

/-- A point `p` on the segment from `x` to the radial point at distance `ρ` from `c` stays
inside the closed annulus `R / 3 ≤ dist p c ≤ R`, where `x` itself lies in that annulus
(`hx3`, `hxR`) and `ρ` is one of its two boundary radii (`hρ`: `ρ = R` or `ρ = R / 3`).
Moreover `p` is either an endpoint, `x` or the radial point, or lies strictly inside the
annulus. -/
theorem cev_radial {c x p : P} {ρ R : ℝ} (hd : 0 < dist x c) (hρ : ρ = R ∨ ρ = R / 3)
    (hR : 0 < R) (hx3 : R / 3 ≤ dist x c) (hxR : dist x c ≤ R)
    (hp : p ∈ segment ℝ x (c + (ρ / dist x c) • (x - c))) :
    R / 3 ≤ dist p c ∧ dist p c ≤ R ∧
      (p = x ∨ p = c + (ρ / dist x c) • (x - c) ∨ (R / 3 < dist p c ∧ dist p c < R)) := by
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hp
  have hρ1 : R / 3 ≤ ρ := by rcases hρ with h | h <;> rw [h] <;> linarith
  have hρ2 : ρ ≤ R := by rcases hρ with h | h <;> rw [h] <;> linarith
  have hρ0 : 0 ≤ ρ := by linarith
  have hrepr : a • x + b • (c + (ρ / dist x c) • (x - c)) =
      c + (a + b * (ρ / dist x c)) • (x - c) := by
    rw [show a = 1 - b by linarith]; module
  have hco : 0 ≤ a + b * (ρ / dist x c) := by
    have : 0 ≤ ρ / dist x c := div_nonneg hρ0 hd.le
    positivity
  have hdist : dist (a • x + b • (c + (ρ / dist x c) • (x - c))) c = a * dist x c + b * ρ := by
    rw [hrepr, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg hco,
      ← dist_eq_norm, add_mul, mul_assoc, div_mul_cancel₀ _ hd.ne']
  rw [hdist]
  refine ⟨by nlinarith, by nlinarith, ?_⟩
  rcases hb.lt_or_eq with hb' | hb'
  · rcases ha.lt_or_eq with ha' | ha'
    · by_cases hdρ : dist x c = ρ
      · left
        rw [← hdρ, div_self hd.ne', one_smul, add_sub_cancel, ← add_smul, hab, one_smul]
      · right; right
        rcases hρ with h | h
        · subst h
          have hlt : dist x c < ρ := lt_of_le_of_ne hxR hdρ
          constructor
          · nlinarith [mul_pos hb' (sub_pos.mpr hlt)]
          · nlinarith [mul_pos ha' (sub_pos.mpr hlt)]
        · subst h
          have hlt : R / 3 < dist x c := lt_of_le_of_ne hx3 (Ne.symm hdρ)
          constructor
          · nlinarith [mul_pos ha' (sub_pos.mpr hlt)]
          · nlinarith [mul_pos hb' hR]
    · right; left
      rw [← ha', zero_smul, zero_add, show b = 1 by linarith, one_smul]
  · left
    rw [← hb', zero_smul, add_zero, show a = 1 by linarith, one_smul]

/-- A point `p` on the cautious track, the segment from `x` to `cautiousEndpoint S dir x`,
stays in the closed annulus between `radius S / 3` and `radius S` around `center S`, provided
`x` itself is in that annulus (`hx3`, `hxR`) and `radius S` is positive (`hr`). Moreover `p`
is either `x`, the cautious endpoint, or strictly inside the annulus. -/
theorem cev_track {S : Finset P} {dir : Bool} {x p : P} (hr : 0 < radius S)
    (hx3 : radius S / 3 ≤ dist x (center S)) (hxR : dist x (center S) ≤ radius S)
    (hp : p ∈ segment ℝ x (cautiousEndpoint S dir x)) :
    radius S / 3 ≤ dist p (center S) ∧ dist p (center S) ≤ radius S ∧
      (p = x ∨ p = cautiousEndpoint S dir x ∨
        (radius S / 3 < dist p (center S) ∧ dist p (center S) < radius S)) := by
  rw [cev_endpoint_eq] at hp ⊢
  exact cev_radial (lt_of_lt_of_le (by positivity) hx3) (by cases dir <;> simp) hr hx3 hxR hp

/-- The cautious endpoint of `x` lies at distance `radius S` from `center S` when `dir` is
true (the foot) and at distance `radius S / 3` when `dir` is false (the anti-foot), provided
`radius S` is positive (`hr`) and `x ≠ center S` (`hd`). -/
theorem cev_endpoint_dist {S : Finset P} {dir : Bool} {x : P} (hr : 0 < radius S)
    (hd : 0 < dist x (center S)) :
    dist (cautiousEndpoint S dir x) (center S) = if dir then radius S else radius S / 3 := by
  rw [cev_endpoint_eq]
  exact cev_radial_dist hd (by cases dir <;> simp <;> linarith)

/-- If `x` already lies at the cautious endpoint's distance from `center S` — `radius S` when
`dir` is true, `radius S / 3` when `dir` is false (`h`) — and `x ≠ center S` (`hd`), then
`x` is its own cautious endpoint. -/
theorem cev_endpoint_self {S : Finset P} {dir : Bool} {x : P} (hd : 0 < dist x (center S))
    (h : dist x (center S) = if dir then radius S else radius S / 3) :
    cautiousEndpoint S dir x = x := by
  rw [cev_endpoint_eq, ← h, div_self hd.ne', one_smul, add_sub_cancel]

/-- Every command in the prefix is directed along its initial radial track. After the next
event, either all movers have arrived and the run is frozen, or the configuration has yet
to change or contains a robot in the initial open annulus. -/
theorem cautious_arrival_or_annulus {n : ℕ} {W : WalkerRule} {Fs : FinishRule}
    {Cr : CritRule} (hC : CritOk W Fs Cr n) {tg : View .none → P} (hT : GenSpec tg W Fs Cr)
    (r : PlaneEventRun axes_async (localAlgo n tg))
    {u s : ℕ} {dir : Bool} {movers : Finset (Fin n)}
    (hfrozen : FrozenAt r u) (hp : CautiousPrefix W Fs r u s dir movers)
    (hI : ∀ v ≤ s, Function.Injective (r.posAt v))
    (hr : 0 < radius (cfgAt r u))
    (hbound : ∀ x ∈ cfgAt r u, radius (cfgAt r u) / 3 ≤ dist x (center (cfgAt r u))) :
    let I := cfgAt r u
    let arrived := ∀ i ∈ movers, r.posAt (s + 1) i = cautiousEndpoint I dir (r.posAt u i)
    (arrived → FrozenAt r (s + 1)) ∧
      (¬ arrived → r.posAt (s + 1) = r.posAt u ∨
        ∃ i, radius I / 3 < dist (r.posAt (s + 1) i) (center I) ∧
          dist (r.posAt (s + 1) i) (center I) < radius I) := by
  dsimp only
  obtain ⟨E, hE⟩ : ∃ E : Fin n → P, E = fun i =>
      if i ∈ movers then cautiousEndpoint (cfgAt r u) dir (r.posAt u i) else r.posAt u i :=
    ⟨_, rfl⟩
  have hEm : ∀ i ∈ movers, E i = cautiousEndpoint (cfgAt r u) dir (r.posAt u i) := by
    intro i hi; rw [hE]; exact ite_eq_left hi
  have hEn : ∀ i ∉ movers, E i = r.posAt u i := by
    intro i hi; rw [hE]; exact ite_eq_right hi
  have hx0in : ∀ i, r.posAt u i ∈ cfgAt r u := fun i =>
    Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have hxR : ∀ i, dist (r.posAt u i) (center (cfgAt r u)) ≤ radius (cfgAt r u) := fun i =>
    (isSED_center ⟨_, hx0in i⟩).1 _ (hx0in i)
  have hx3 : ∀ i, radius (cfgAt r u) / 3 ≤ dist (r.posAt u i) (center (cfgAt r u)) := fun i =>
    hbound _ (hx0in i)
  have hd : ∀ i, 0 < dist (r.posAt u i) (center (cfgAt r u)) := fun i =>
    lt_of_lt_of_le (by positivity) (hx3 i)
  have hcard : ∀ t, t ≤ s → (cfgAt r t).card = n := by
    intro t ht
    simp [cfgAt, Finset.card_image_of_injective _ (hI t ht)]
  -- the commands issued in the prefix
  have F1 : ∀ t, u ≤ t → t ≤ s → ∀ i D, D ∈ genDest W Fs Cr (cfgAt r t) (r.posAt t i) →
      D ∈ segment ℝ (r.posAt t i) (E i) ∧ (D ≠ r.posAt t i → i ∈ movers ∧
        r.posAt t i ∈ movers.image (r.posAt t) ∧
        D ∈ cautiousDest (cfgAt r t) (movers.image (r.posAt t)) (Cr (cfgAt r t)) dir
          (r.posAt t i) ∧
        (if dir then ∀ y ∈ movers.image (r.posAt t),
            dist (r.posAt t i) (center (cfgAt r t)) ≤ dist y (center (cfgAt r t))
          else ∀ y ∈ movers.image (r.posAt t),
            dist y (center (cfgAt r t)) ≤ dist (r.posAt t i) (center (cfgAt r t)))) := by
    intro t h1 h2 i D hD
    obtain ⟨hjob, -, -, hfeet, -⟩ := hp.2 t h1 h2
    rw [genDest_eq_cautiousDest hjob] at hD
    obtain ⟨hseg, hsel⟩ := cautiousDest_segment_spec hD
    by_cases hDx : D = r.posAt t i
    · subst hDx
      exact ⟨left_mem_segment ℝ _ _, fun h => (h rfl).elim⟩
    obtain ⟨hxM, hfar⟩ := hsel hDx
    have hi : i ∈ movers := by
      obtain ⟨j, hj, hji⟩ := Finset.mem_image.mp hxM
      exact hI t h2 hji ▸ hj
    have hEi : cautiousEndpoint (cfgAt r t) dir (r.posAt t i) = E i := by
      rw [hEm i hi]
      obtain ⟨hf, ha⟩ := hfeet i hi
      cases dir
      · simp only [cautiousEndpoint, Bool.false_eq_true, ite_false]; exact ha
      · simp only [cautiousEndpoint, ite_true]; exact hf
    rw [hEi] at hseg
    exact ⟨hseg, fun _ => ⟨hi, hxM, hD, hfar⟩⟩
  -- one event of the prefix
  have hstep : ∀ t, u ≤ t → t ≤ s → ∀ i,
      cevPend r t i ∈ segment ℝ (r.posAt t i) (E i) →
      r.posAt (t + 1) i ∈ segment ℝ (r.posAt t i) (E i) ∧
        cevPend r (t + 1) i ∈ segment ℝ (r.posAt (t + 1) i) (E i) := by
    intro t h1 h2 i h
    by_cases hL : r.ev t = .look i ∧ (r.state t).phase i = .idle
    · obtain ⟨hx, D, hD, hpend⟩ := cev_look hT r t i hL.2 hL.1
      have hDseg := (F1 t h1 h2 i D hD).1
      rw [hx]
      exact ⟨left_mem_segment ℝ _ _,
        (convex_segment _ _).segment_subset (left_mem_segment ℝ _ _) hDseg hpend⟩
    · obtain ⟨hpe, hpos⟩ := cev_other r t i hL
      rw [hpe]
      refine ⟨(convex_segment _ _).segment_subset (left_mem_segment ℝ _ _) h hpos, ?_⟩
      exact mem_segment_iff_wbtw.mpr
        ((mem_segment_iff_wbtw.mp h).trans_left_right (mem_segment_iff_wbtw.mp hpos))
  -- the track invariant
  have hinvk : ∀ k, u + k ≤ s + 1 → ∀ i,
      r.posAt (u + k) i ∈ segment ℝ (r.posAt u i) (E i) ∧
        cevPend r (u + k) i ∈ segment ℝ (r.posAt (u + k) i) (E i) := by
    intro k
    induction k with
    | zero =>
      intro _ i
      rw [Nat.add_zero, (cev_frozen_iff r u).1 hfrozen i]
      exact ⟨left_mem_segment ℝ _ _, left_mem_segment ℝ _ _⟩
    | succ k ih =>
      intro hk i
      obtain ⟨h1, h2⟩ := ih (by omega) i
      obtain ⟨h3, h4⟩ := hstep (u + k) (Nat.le_add_right _ _) (by omega) i h2
      exact ⟨(convex_segment _ _).segment_subset h1 (right_mem_segment ℝ _ _) h3, h4⟩
  have hinv : ∀ t, u ≤ t → t ≤ s + 1 → ∀ i,
      r.posAt t i ∈ segment ℝ (r.posAt u i) (E i) ∧
        cevPend r t i ∈ segment ℝ (r.posAt t i) (E i) := by
    intro t h1 h2
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h1
    exact hinvk k h2
  refine ⟨fun harr => ?_, fun hna => ?_⟩
  · -- all movers arrived: every pending end is the robot's position
    apply (cev_frozen_iff r (s + 1)).2
    intro i
    obtain ⟨h1, h2⟩ := hinv (s + 1) (by have := hp.1; omega) le_rfl i
    have hpE : r.posAt (s + 1) i = E i := by
      by_cases hi : i ∈ movers
      · rw [hEm i hi]; exact harr i hi
      · rw [hEn i hi, segment_same] at h1
        rw [hEn i hi]; exact h1
    rw [hpE, segment_same] at h2
    rw [hpE]; exact h2
  by_cases hann : ∃ i, radius (cfgAt r u) / 3 < dist (r.posAt (s + 1) i) (center (cfgAt r u)) ∧
      dist (r.posAt (s + 1) i) (center (cfgAt r u)) < radius (cfgAt r u)
  · exact Or.inr hann
  left
  push_neg at hna hann
  obtain ⟨j, hj, hjne⟩ := hna
  -- after the prefix every robot is at its start or at its endpoint
  have htri : ∀ i, r.posAt (s + 1) i = r.posAt u i ∨ r.posAt (s + 1) i = E i := by
    intro i
    obtain ⟨h1, -⟩ := hinv (s + 1) (by have := hp.1; omega) le_rfl i
    by_cases hi : i ∈ movers
    · rw [hEm i hi] at h1 ⊢
      obtain ⟨-, -, h | h | h⟩ := cev_track hr (hx3 i) (hxR i) h1
      · exact Or.inl h
      · exact Or.inr h
      · exact absurd (hann i h.1) (not_le.mpr h.2)
    · left; rw [hEn i hi, segment_same] at h1; exact h1
  have hj0 : r.posAt (s + 1) j = r.posAt u j :=
    (htri j).resolve_right (by rw [hEm j hj]; exact hjne)
  have hjE : cautiousEndpoint (cfgAt r u) dir (r.posAt u j) ≠ r.posAt u j :=
    fun h => hjne (hj0.trans h.symm)
  -- `j` stays on the opposite boundary
  have hjb : dist (r.posAt u j) (center (cfgAt r u)) =
      if dir then radius (cfgAt r u) / 3 else radius (cfgAt r u) := by
    have hnot := hann j
    rw [hj0] at hnot
    have h3 := hx3 j
    have hR := hxR j
    cases dir
    · simp only [Bool.false_eq_true, ite_false]
      by_cases h : dist (r.posAt u j) (center (cfgAt r u)) = radius (cfgAt r u) / 3
      · exact absurd (cev_endpoint_self (hd j) (by simpa using h)) hjE
      · exact le_antisymm hR (hnot (lt_of_le_of_ne h3 (Ne.symm h)))
    · simp only [ite_true]
      by_cases h : dist (r.posAt u j) (center (cfgAt r u)) = radius (cfgAt r u)
      · exact absurd (cev_endpoint_self (hd j) (by simpa using h)) hjE
      · by_contra h'
        have hlt : radius (cfgAt r u) / 3 < dist (r.posAt u j) (center (cfgAt r u)) :=
          lt_of_le_of_ne h3 (Ne.symm h')
        exact h (le_antisymm hR (hnot hlt))
  -- the remaining distance never increases
  have hmono : ∀ k, ∀ t, u ≤ t → t + k = s + 1 → ∀ i,
      r.posAt (s + 1) i ∈ segment ℝ (r.posAt t i) (E i) := by
    intro k
    induction k with
    | zero =>
      intro t _ htk i
      rw [Nat.add_zero] at htk
      subst htk
      exact left_mem_segment ℝ _ _
    | succ k ih =>
      intro t h1 htk i
      have hnext := ih (t + 1) (by omega) (by omega) i
      have hst := (hstep t h1 (by omega) i (hinv t h1 (by omega) i).2).1
      exact mem_segment_iff_wbtw.mpr
        ((mem_segment_iff_wbtw.mp hst).trans_right (mem_segment_iff_wbtw.mp hnext))
  have hjt : ∀ t, u ≤ t → t ≤ s + 1 → r.posAt t j = r.posAt u j := by
    intro t h1 h2
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le h2
    have hm := hmono k t h1 hk.symm j
    rw [hj0] at hm
    have hp1 := (hinv t h1 h2 j).1
    exact ((mem_segment_iff_wbtw.mp hp1).swap_left_iff.mp (mem_segment_iff_wbtw.mp hm)).symm
  -- no robot is ever commanded to its endpoint
  have hinv2k : ∀ k, u + k ≤ s + 1 → ∀ i ∈ movers, r.posAt u i ≠ E i →
      cevPend r (u + k) i ≠ E i := by
    intro k
    induction k with
    | zero =>
      intro _ i _ hne
      rw [Nat.add_zero, (cev_frozen_iff r u).1 hfrozen i]
      exact hne
    | succ k ih =>
      intro hk i hi hne
      have h1 : u ≤ u + k := Nat.le_add_right _ _
      have h2 : u + k ≤ s := by omega
      show cevPend r (u + k + 1) i ≠ E i
      by_cases hL : r.ev (u + k) = .look i ∧ (r.state (u + k)).phase i = .idle
      · obtain ⟨hx, D, hD, hpend⟩ := cev_look hT r (u + k) i hL.2 hL.1
        have hp_ne : r.posAt (u + k) i ≠ E i := by
          rw [← cev_pend_idle r (u + k) i hL.2]; exact ih (by omega) i hi hne
        obtain ⟨hDseg, hDsel⟩ := F1 (u + k) h1 h2 i D hD
        by_cases hDx : D = r.posAt (u + k) i
        · rw [hDx, segment_same, Set.mem_singleton_iff] at hpend
          rw [hpend]; exact hp_ne
        obtain ⟨-, hxM, hDc, hfar⟩ := hDsel hDx
        have hpi := (hinv (u + k) h1 (by omega) i).1
        rw [hEm i hi] at hpi
        obtain ⟨hp3, hpR, -⟩ := cev_track hr (hx3 i) (hxR i) hpi
        have hjM : r.posAt u j ∈ movers.image (r.posAt (u + k)) := by
          rw [← hjt (u + k) h1 (by omega)]; exact Finset.mem_image_of_mem _ hj
        obtain ⟨hjob, hcen, hrad, -, -⟩ := hp.2 (u + k) h1 h2
        have hbd : if dir then OnSEC3 (cfgAt r (u + k)) (r.posAt (u + k) i)
            else OnSEC (cfgAt r (u + k)) (r.posAt (u + k) i) := by
          unfold OnSEC3 OnSEC
          rw [hcen, hrad]
          have hfj := hjb
          cases dir
          · simp only [Bool.false_eq_true, ite_false] at hfar hfj ⊢
            have := hfar _ hjM
            rw [hcen, hfj] at this
            exact le_antisymm hpR this
          · simp only [ite_true] at hfar hfj ⊢
            have := hfar _ hjM
            rw [hcen, hfj] at this
            exact le_antisymm this hp3
        obtain ⟨hDlo, hDhi⟩ := hC.annulus_stop (hcard (u + k) h2) hjob _ hxM hbd D hDc hDx
        rw [hcen, hrad] at hDlo hDhi
        intro hpe
        rw [hpe] at hpend
        have hDE : D = E i :=
          (mem_segment_iff_wbtw.mp hDseg).swap_right_iff.mp (mem_segment_iff_wbtw.mp hpend)
        have hEd := cev_endpoint_dist (dir := dir) hr (hd i)
        rw [← hEm i hi, ← hDE] at hEd
        cases dir
        · simp only [Bool.false_eq_true, ite_false] at hEd; linarith
        · simp only [ite_true] at hEd; linarith
      · obtain ⟨hpe, -⟩ := cev_other r (u + k) i hL
        rw [hpe]; exact ih (by omega) i hi hne
  have hinv2 : ∀ i ∈ movers, r.posAt u i ≠ E i → cevPend r (s + 1) i ≠ E i := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show u ≤ s + 1 by have := hp.1; omega)
    rw [hk]; exact hinv2k k hk.symm.le
  funext i
  rcases htri i with h | h
  · exact h
  by_contra hne
  have hi : i ∈ movers := by
    by_contra hi
    rw [hEn i hi] at h
    exact hne h
  have h2 := (hinv (s + 1) (by have := hp.1; omega) le_rfl i).2
  rw [h, segment_same, Set.mem_singleton_iff] at h2
  exact hinv2 i hi (fun h' => hne (h.trans h'.symm)) h2

end

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

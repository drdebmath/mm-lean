module

public import MobilityMatters.Survey.MutualVisibility.Rows.LightsAsyncTime.DiLuna2017Mutual.Program

@[expose] public section

/-!
# Mutual visibility, Lights ASYNC rigid ([DiLuna2017Mutual]): convexity with stale targets

Hub task #1862, the claims G and S of `Program.lean`.  A robot in the vertex phase has not looked
for its default move (`st = 0`, at `x0`), has looked (`st = 1`, anywhere between `x0` and its
target `x1`), or has arrived (`st = 2`, at `x1`).  The proof is not the case analysis over *Look*
times sketched there, but an invariant with one more clause (`Core.nL`, `Core.nR`): while `y` is
pending and its neighbour `x` has not looked, every other robot is strictly on the inner side of
the line through `x1 y` and the midpoint of `x0 x`, `x0 y`.  This is what a stale *Look* of `x`
needs, and it survives every other *Look*.

| source | Lean name | status |
|---|---|---|
| the cyclic order of the robots | `cyc`, `nx`, `pv` | DEFINED |
| [DiLuna2017Mutual] Lemma 4.8 pp. 38-39, with stale targets: the invariant | `Core` | DEFINED |
| it holds at the start, after a *Look*, after an arrival | `Core.init`, `Core.look`, `Core.arrive` | PROVED |
| robots anywhere between start and target stay in convex position; one that has left its start is a strict corner | `Core.nonneg_pos`, `Core.pos_pos` | PROVED |
-/

namespace MobilityMatters.Survey.MutualVisibility.LightsAsyncTime.DiLuna2017Mutual.VertexGeom

open MobilityMatters MobilityMatters.Plane
open MobilityMatters.Survey.MutualVisibility.LightsAsyncTime.DiLuna2017Mutual.Program

variable {k : ℕ} {ρ : Fin k ≃ Fin k}

/-! ## The cyclic order -/

/-- `a`, `b`, `c` are distinct and in this cyclic order. -/
def cyc (ρ : Fin k ≃ Fin k) (a b c : Fin k) : Prop :=
  ((ρ a).val < (ρ b).val ∧ (ρ b).val < (ρ c).val) ∨ ((ρ b).val < (ρ c).val ∧ (ρ c).val < (ρ a).val) ∨
    ((ρ c).val < (ρ a).val ∧ (ρ a).val < (ρ b).val)

/-- The next robot. -/
def nx (ρ : Fin k ≃ Fin k) (a : Fin k) : Fin k :=
  ρ.symm ⟨if (ρ a).val + 1 < k then (ρ a).val + 1 else 0, by have := (ρ a).isLt; split_ifs <;> omega⟩

/-- The previous robot. -/
def pv (ρ : Fin k ≃ Fin k) (a : Fin k) : Fin k :=
  ρ.symm ⟨if (ρ a).val = 0 then k - 1 else (ρ a).val - 1, by have := (ρ a).isLt; split_ifs <;> omega⟩

theorem nx_val (a : Fin k) : (ρ (nx ρ a)).val = if (ρ a).val + 1 < k then (ρ a).val + 1 else 0 := by
  simp [nx]

theorem pv_val (a : Fin k) : (ρ (pv ρ a)).val = if (ρ a).val = 0 then k - 1 else (ρ a).val - 1 := by
  simp [pv]

theorem val_ne {a b : Fin k} (h : a ≠ b) : (ρ a).val ≠ (ρ b).val :=
  fun h1 => h (ρ.injective (Fin.ext h1))

theorem eq_of_val {a b : Fin k} (h : (ρ a).val = (ρ b).val) : a = b := ρ.injective (Fin.ext h)

theorem nx_pv (a : Fin k) : nx ρ (pv ρ a) = a := by
  apply eq_of_val (ρ := ρ)
  have h1 := pv_val (ρ := ρ) a; have h2 := (ρ a).isLt
  rw [nx_val]; split_ifs at h1 ⊢ <;> omega

theorem pv_nx (a : Fin k) : pv ρ (nx ρ a) = a := by
  apply eq_of_val (ρ := ρ)
  have h1 := nx_val (ρ := ρ) a; have h2 := (ρ a).isLt
  rw [pv_val]; split_ifs at h1 ⊢ <;> omega

theorem cyc_rot {a b c : Fin k} (h : cyc ρ a b c) : cyc ρ b c a := by
  unfold cyc at *; omega

theorem cyc_ne {a b c : Fin k} (h : cyc ρ a b c) : a ≠ b ∧ b ≠ c ∧ a ≠ c := by
  refine ⟨?_, ?_, ?_⟩ <;> rintro rfl <;> unfold cyc at h <;> omega

theorem cyc_total {a b c : Fin k} (h1 : a ≠ b) (h2 : b ≠ c) (h3 : a ≠ c) :
    cyc ρ a b c ∨ cyc ρ a c b := by
  have := val_ne (ρ := ρ) h1; have := val_ne (ρ := ρ) h2; have := val_ne (ρ := ρ) h3
  unfold cyc; omega

theorem cyc_asymm {a b c : Fin k} (h : cyc ρ a b c) : ¬ cyc ρ a c b := by
  unfold cyc at *; omega

theorem cyc_trans {a b c d : Fin k} (h : cyc ρ a b c) (h' : cyc ρ a c d) : cyc ρ b c d := by
  unfold cyc at *; omega

theorem nx_cyc {x z : Fin k} (h1 : z ≠ x) (h2 : z ≠ nx ρ x) : cyc ρ x (nx ρ x) z := by
  have e := nx_val (ρ := ρ) x; have := val_ne (ρ := ρ) h1; have := val_ne (ρ := ρ) h2
  have := (ρ z).isLt; have := (ρ x).isLt
  unfold cyc; split_ifs at e <;> omega

theorem pv_cyc {x z : Fin k} (h1 : z ≠ x) (h2 : z ≠ pv ρ x) : cyc ρ (pv ρ x) x z := by
  have e := pv_val (ρ := ρ) x; have := val_ne (ρ := ρ) h1; have := val_ne (ρ := ρ) h2
  have := (ρ z).isLt; have := (ρ x).isLt
  unfold cyc; split_ifs at e <;> omega

theorem nx_ne (hk : 3 ≤ k) (x : Fin k) : nx ρ x ≠ x ∧ pv ρ x ≠ x ∧ nx ρ x ≠ pv ρ x := by
  have e := nx_val (ρ := ρ) x; have e' := pv_val (ρ := ρ) x; have := (ρ x).isLt
  refine ⟨?_, ?_, ?_⟩ <;> intro h
  · rw [h] at e; split_ifs at e <;> omega
  · rw [h] at e'; split_ifs at e' <;> omega
  · rw [h, e'] at e; split_ifs at e <;> omega

/-- A property that passes to the next robot holds for all robots. -/
theorem all_of_nx {Q : Fin k → Prop} {i : Fin k} (hi : Q i) (hs : ∀ y, Q y → Q (nx ρ y)) :
    ∀ z, Q z := by
  have up : ∀ n, ∀ y, Q y → ∀ z, (ρ z).val = (ρ y).val + n → Q z := by
    intro n
    induction n with
    | zero => intro y hy z hz; rwa [eq_of_val (ρ := ρ) (a := z) (b := y) (by omega)]
    | succ n ih =>
      intro y hy z hz
      refine ih (nx ρ y) (hs y hy) z ?_
      have := (ρ z).isLt
      rw [nx_val, ite_eq_left (by omega)]; omega
  have hk : 0 < k := i.pos
  have hlast : Q (ρ.symm ⟨k - 1, by omega⟩) :=
    up (k - 1 - (ρ i).val) i hi _ (by have := (ρ i).isLt; simp; omega)
  have h0 := hs _ hlast
  intro z
  refine up (ρ z).val _ h0 z ?_
  rw [nx_val]; simp; omega

/-! ## Orientation -/

theorem tri_rot (x y z : P) : tri y z x = tri x y z := by unfold tri; ring
theorem tri_swap (x y z : P) : tri y x z = -tri x y z := by unfold tri; ring
theorem tri_l (x z : P) : tri x x z = 0 := by unfold tri; ring
theorem tri_m (x y : P) : tri x y y = 0 := by unfold tri; ring
theorem tri_o (x y : P) : tri x y x = 0 := by unfold tri; ring

/-- `tri` is affine in each argument. -/
theorem tri_comb (p q y z : P) (a b : ℝ) (h : a + b = 1) :
    tri (a • p + b • q) y z = a * tri p y z + b * tri q y z := by
  obtain rfl : b = 1 - a := by linarith
  simp only [tri, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- Three points on a line through two distinct points are on a line. -/
theorem tri_line {p q r y z : P} (hyz : y ≠ z) (hp : tri p y z = 0) (hq : tri q y z = 0)
    (hr : tri r y z = 0) : tri p q r = 0 := by
  have hd : y 0 - z 0 ≠ 0 ∨ y 1 - z 1 ≠ 0 := by
    by_contra h
    push Not at h
    exact hyz (by ext i; fin_cases i; exacts [sub_eq_zero.1 h.1, sub_eq_zero.1 h.2])
  unfold tri at *
  rcases hd with h | h
  · apply mul_left_cancel₀ h
    linear_combination (q 0 - r 0) * hp + (r 0 - p 0) * hq + (p 0 - q 0) * hr
  · apply mul_left_cancel₀ h
    linear_combination (q 1 - r 1) * hp + (r 1 - p 1) * hq + (p 1 - q 1) * hr

/-! ## The invariant -/

/-- The point of robot `i` before (`false`) or after (`true`) its move. -/
def pt (x0 x1 : Fin k → P) (v : Bool) (i : Fin k) : P := if v then x1 i else x0 i

/-- The versions a robot of status `s` may have. -/
def Ok (s : Fin 3) (v : Bool) : Prop := (s = 0 → v = false) ∧ (s = 2 → v = true)

/-- **The invariant of the vertex phase.** -/
structure Core (ρ : Fin k ≃ Fin k) (x0 x1 : Fin k → P) (st : Fin k → Fin 3) : Prop where
  inj : Function.Injective x0
  /-- weakly convex position, for all versions -/
  nn : ∀ a b c va vb vc, cyc ρ a b c → Ok (st a) va → Ok (st b) vb → Ok (st c) vc →
    0 ≤ tri (pt x0 x1 va a) (pt x0 x1 vb b) (pt x0 x1 vc c)
  /-- a robot at its target is a strict corner -/
  sp : ∀ a b c vb vc, cyc ρ a b c → st a ≠ 0 → Ok (st b) vb → Ok (st c) vc →
    0 < tri (x1 a) (pt x0 x1 vb b) (pt x0 x1 vc c)
  /-- the target, and what is known of the points it was computed from -/
  rec' : ∀ y, st y ≠ 0 → ∃ p q, x1 y = mid (x0 y) p q ∧ 0 < tri p (x0 y) q ∧
    (st (pv ρ y) = 0 → p = x0 (pv ρ y)) ∧ (st (nx ρ y) = 0 → q = x0 (nx ρ y))
  nL : ∀ y, st y = 1 → st (pv ρ y) = 0 → ∀ z vz, z ≠ y → Ok (st z) vz →
    0 < tri (x0 (pv ρ y)) (x1 y) (pt x0 x1 vz z) + tri (x0 y) (x1 y) (pt x0 x1 vz z)
  nR : ∀ y, st y = 1 → st (nx ρ y) = 0 → ∀ z vz, z ≠ y → Ok (st z) vz →
    0 < tri (pt x0 x1 vz z) (x1 y) (x0 (nx ρ y)) + tri (pt x0 x1 vz z) (x1 y) (x0 y)

variable {x0 x1 : Fin k → P} {st : Fin k → Fin 3}

/-- The invariant holds before any *Look*. -/
theorem Core.init (hinj : Function.Injective x0)
    (h : ∀ a b c, cyc ρ a b c → 0 ≤ tri (x0 a) (x0 b) (x0 c)) :
    Core ρ x0 x1 (fun _ => 0) where
  inj := hinj
  nn a b c va vb vc hc ha hb hd := by
    rw [ha.1 rfl, hb.1 rfl, hd.1 rfl]; exact h a b c hc
  sp _ _ _ _ _ _ h1 := absurd rfl h1
  rec' _ h1 := absurd rfl h1
  nL _ h1 := absurd h1 (by decide)
  nR _ h1 := absurd h1 (by decide)

/-- Two robots at allowed versions are at different points. -/
theorem Core.ne (hC : Core ρ x0 x1 st) (hk : 3 ≤ k) {a b : Fin k} {va vb : Bool} (hab : a ≠ b)
    (ha : Ok (st a) va) (hb : Ok (st b) vb) : pt x0 x1 va a ≠ pt x0 x1 vb b := by
  obtain ⟨c, hca, hcb⟩ : ∃ c, c ≠ a ∧ c ≠ b := by
    obtain ⟨c, hc⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := {a, b}) (t := Finset.univ)
      (lt_of_le_of_lt Finset.card_le_two (by rw [Finset.card_univ, Fintype.card_fin]; omega))
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc
    exact ⟨c, hc.2⟩
  obtain ⟨vc, hvc⟩ : ∃ vc, Ok (st c) vc := by
    by_cases h : st c = 0
    · exact ⟨false, fun _ => rfl, fun h' => absurd (h.symm.trans h') (by decide)⟩
    · exact ⟨true, fun h' => absurd h' h, fun _ => rfl⟩
  have key : ∀ a b : Fin k, ∀ vb, a ≠ b → c ≠ a → c ≠ b → st a ≠ 0 → Ok (st b) vb →
      x1 a ≠ pt x0 x1 vb b := by
    intro a b vb hab hca hcb ha hb he
    rcases cyc_total (ρ := ρ) hab hcb.symm hca.symm with h | h
    · have := hC.sp a b c vb vc h ha hb hvc
      rw [he, tri_l] at this; exact lt_irrefl _ this
    · have := hC.sp a c b vc vb h ha hvc hb
      rw [he, tri_o] at this; exact lt_irrefl _ this
  cases va with
  | true =>
    exact key a b vb hab hca hcb (fun h => absurd (ha.1 h) (by decide)) hb
  | false =>
    cases vb with
    | true =>
      exact (key b a false hab.symm hcb hca (fun h => absurd (hb.1 h) (by decide)) ha).symm
    | false => exact fun h => hab (hC.inj h)

theorem ok_of_ne {s : Fin 3} (h : s ≠ 0) : Ok s true := ⟨fun h' => absurd h' h, fun _ => rfl⟩

theorem ok_actual (s : Fin 3) : Ok s (decide (s = 2)) := by
  refine ⟨fun h => ?_, fun h => ?_⟩ <;> subst h <;> decide

/-- **A *Look* keeps the invariant**: robot `x` sees every robot at its start or, if it has arrived,
at its target, and is a strict corner. -/
theorem Core.look (hC : Core ρ x0 x1 st) (hk : 3 ≤ k) {x : Fin k} (hx : st x = 0) {pa pb : P}
    (hpa : pa = pt x0 x1 (decide (st (pv ρ x) = 2)) (pv ρ x))
    (hpb : pb = pt x0 x1 (decide (st (nx ρ x) = 2)) (nx ρ x))
    (hD : 0 < tri pa (x0 x) pb) :
    Core ρ x0 (Function.update x1 x (mid (x0 x) pa pb)) (Function.update st x 1) := by
  obtain ⟨hbx, hax, hba⟩ := nx_ne (ρ := ρ) hk x
  set a := pv ρ x with ha
  set b := nx ρ x with hb
  set m := mid (x0 x) pa pb with hm
  have hoka : Ok (st a) (decide (st a = 2)) := ok_actual _
  have hokb : Ok (st b) (decide (st b = 2)) := ok_actual _
  -- the new versions
  have hpt : ∀ z v, z ≠ x → pt x0 (Function.update x1 x m) v z = pt x0 x1 v z := by
    intro z v hz; unfold pt; rw [Function.update_of_ne hz]
  have hst : ∀ z, z ≠ x → Function.update st x 1 z = st z := fun z hz => Function.update_of_ne hz _ _
  have hstx : Function.update st x 1 x = 1 := Function.update_self _ _ _
  have hokx : Ok (st x) false := by rw [hx]; exact ⟨fun _ => rfl, fun h => absurd h (by decide)⟩
  -- the versions of a pending neighbour
  have hv : ∀ z v, Ok (st z) v → v ≠ decide (st z = 2) → st z = 1 ∧ v = true := by
    intro z v h1 h2
    generalize st z = s at h1 h2
    fin_cases s
    · exact absurd (h1.1 rfl) (by simpa using h2)
    · cases v
      · exact absurd rfl h2
      · exact ⟨rfl, rfl⟩
    · exact absurd (h1.2 rfl) (by simpa using h2)
  -- the term of the next robot
  have hB : ∀ y z vy vz, cyc ρ x y z → Ok (st y) vy → Ok (st z) vz →
      (0 ≤ tri pb (pt x0 x1 vy y) (pt x0 x1 vz z)) ∨
      0 < tri (x0 x) (pt x0 x1 vy y) (pt x0 x1 vz z) + tri pb (pt x0 x1 vy y) (pt x0 x1 vz z) := by
    intro y z vy vz hc hy hz
    obtain ⟨hxy, hyz, hxz⟩ := cyc_ne hc
    by_cases hyb : y = b
    · by_cases hvy : vy = decide (st b = 2)
      · left; rw [hyb, hvy, ← hpb, tri_l]
      · right
        rw [hyb] at hy
        obtain ⟨h1, h2⟩ := hv b vy hy hvy
        have h3 := hC.nL b h1 (by rw [hb, pv_nx]; exact hx) z vz (by rw [← hyb]; exact hyz.symm) hz
        rw [hb, pv_nx, ← hb] at h3
        have h4 : pb = x0 b := by rw [hpb, h1]; rfl
        rw [hyb, h2, h4]; exact h3
    · left
      have h1 : cyc ρ x b y := nx_cyc hxy.symm hyb
      rw [hpb]
      exact hC.nn b y z _ _ _ (cyc_trans h1 hc) hokb hy hz
  have hA : ∀ y z vy vz, cyc ρ x y z → Ok (st y) vy → Ok (st z) vz →
      (0 ≤ tri pa (pt x0 x1 vy y) (pt x0 x1 vz z)) ∨
      0 < tri (x0 x) (pt x0 x1 vy y) (pt x0 x1 vz z) + tri pa (pt x0 x1 vy y) (pt x0 x1 vz z) := by
    intro y z vy vz hc hy hz
    obtain ⟨hxy, hyz, hxz⟩ := cyc_ne hc
    by_cases hza : z = a
    · by_cases hvz : vz = decide (st a = 2)
      · left; rw [hza, hvz, ← hpa, tri_o]
      · right
        rw [hza] at hz
        obtain ⟨h1, h2⟩ := hv a vz hz hvz
        have h3 := hC.nR a h1 (by rw [ha, nx_pv]; exact hx) y vy (by rw [← hza]; exact hyz) hy
        rw [ha, nx_pv, ← ha] at h3
        have h4 : pa = x0 a := by rw [hpa, h1]; rfl
        rw [hza, h2, h4, ← tri_rot (x0 x), ← tri_rot (x0 a)]; exact h3
    · left
      have h1 : cyc ρ a x z := pv_cyc hxz.symm hza
      have h2 : cyc ρ y z a := cyc_trans hc (cyc_rot h1)
      rw [hpa]
      exact hC.nn a y z _ _ _ (cyc_rot (cyc_rot h2)) hoka hy hz
  -- the new robot is a strict corner
  have hS : ∀ y z vy vz, cyc ρ x y z → Ok (st y) vy → Ok (st z) vz →
      0 < tri m (pt x0 x1 vy y) (pt x0 x1 vz z) := by
    intro y z vy vz hc hy hz
    obtain ⟨hxy, hyz, hxz⟩ := cyc_ne hc
    have h0 : 0 ≤ tri (x0 x) (pt x0 x1 vy y) (pt x0 x1 vz z) :=
      hC.nn x y z false vy vz hc hokx hy hz
    rw [hm, tri_target]
    rcases hB y z vy vz hc hy hz with h1 | h1 <;> rcases hA y z vy vz hc hy hz with h2 | h2
    · by_contra hno
      have e0 : tri (x0 x) (pt x0 x1 vy y) (pt x0 x1 vz z) = 0 := by linarith
      have e1 : tri pb (pt x0 x1 vy y) (pt x0 x1 vz z) = 0 := by linarith
      have e2 : tri pa (pt x0 x1 vy y) (pt x0 x1 vz z) = 0 := by linarith
      have := tri_line (hC.ne hk hyz hy hz) e2 e0 e1
      linarith
    · linarith
    · linarith
    · linarith
  -- another strict corner keeps its strictness against the new point
  have hS2 : ∀ y z vz, cyc ρ x y z → st y ≠ 0 → Ok (st z) vz →
      0 < tri m (x1 y) (pt x0 x1 vz z) := fun y z vz hc hy hz =>
    hS y z true vz hc (ok_of_ne hy) hz
  have hmpt : pt x0 (Function.update x1 x m) true x = m := by
    unfold pt; rw [Function.update_self]; rfl
  have hfpt : pt x0 (Function.update x1 x m) false x = x0 x := rfl
  have hok : ∀ z v, z ≠ x → Ok (Function.update st x 1 z) v → Ok (st z) v := by
    intro z v hz h; rwa [hst z hz] at h
  have hnew : ∀ y z vy vz, cyc ρ x y z → Ok (Function.update st x 1 y) vy →
      Ok (Function.update st x 1 z) vz →
      0 < tri m (pt x0 (Function.update x1 x m) vy y) (pt x0 (Function.update x1 x m) vz z) := by
    intro y z vy vz hc hy hz
    obtain ⟨hxy, hyz, hxz⟩ := cyc_ne hc
    rw [hpt y _ hxy.symm, hpt z _ hxz.symm]
    exact hS y z vy vz hc (hok y _ hxy.symm hy) (hok z _ hxz.symm hz)
  refine ⟨hC.inj, ?_, ?_, ?_, ?_, ?_⟩
  · -- nn
    have gen : ∀ y z vx vy vz, cyc ρ x y z → Ok (Function.update st x 1 y) vy →
        Ok (Function.update st x 1 z) vz → 0 ≤ tri (pt x0 (Function.update x1 x m) vx x)
          (pt x0 (Function.update x1 x m) vy y) (pt x0 (Function.update x1 x m) vz z) := by
      intro y z vx vy vz hc hy hz
      cases vx with
      | true => rw [hmpt]; exact (hnew y z vy vz hc hy hz).le
      | false =>
        obtain ⟨hxy, hyz, hxz⟩ := cyc_ne hc
        rw [hfpt, hpt y _ hxy.symm, hpt z _ hxz.symm]
        exact hC.nn x y z false vy vz hc hokx (hok y _ hxy.symm hy) (hok z _ hxz.symm hz)
    intro u v w vu vv vw hc hu hv' hw
    by_cases h1 : u = x
    · subst h1; exact gen v w vu vv vw hc hv' hw
    by_cases h2 : v = x
    · subst h2; rw [← tri_rot]; exact gen w u vv vw vu (cyc_rot hc) hw hu
    by_cases h3 : w = x
    · subst h3; rw [← tri_rot, ← tri_rot]; exact gen u v vw vu vv (cyc_rot (cyc_rot hc)) hu hv'
    rw [hpt u _ h1, hpt v _ h2, hpt w _ h3]
    exact hC.nn u v w _ _ _ hc (hok u _ h1 hu) (hok v _ h2 hv') (hok w _ h3 hw)
  · -- sp
    intro u v w vv vw hc hu hv' hw
    obtain ⟨huv, hvw, huw⟩ := cyc_ne hc
    by_cases h1 : u = x
    · subst h1; rw [Function.update_self]; exact hnew v w vv vw hc hv' hw
    rw [hst u h1] at hu
    rw [Function.update_of_ne h1]
    by_cases h2 : v = x
    · subst h2
      cases vv with
      | true =>
        rw [hmpt, hpt w _ hvw.symm, ← tri_rot]
        exact hS w u vw true (cyc_rot hc) (hok w _ hvw.symm hw) (ok_of_ne hu)
      | false =>
        rw [hfpt, hpt w _ hvw.symm]
        exact hC.sp u v w false vw hc hu hokx (hok w _ hvw.symm hw)
    by_cases h3 : w = x
    · subst h3
      cases vw with
      | true =>
        rw [hmpt, hpt v _ h2, ← tri_rot, ← tri_rot]
        exact hS u v true vv (cyc_rot (cyc_rot hc)) (ok_of_ne hu) (hok v _ h2 hv')
      | false =>
        rw [hfpt, hpt v _ h2]
        exact hC.sp u v w vv false hc hu (hok v _ h2 hv') hokx
    rw [hpt v _ h2, hpt w _ h3]
    exact hC.sp u v w _ _ hc hu (hok v _ h2 hv') (hok w _ h3 hw)
  · -- rec'
    intro y hy
    by_cases h1 : y = x
    · subst h1
      refine ⟨pa, pb, by rw [Function.update_self], hD, fun h => ?_, fun h => ?_⟩
      · rw [hst _ hax] at h; rw [hpa, h]; rfl
      · rw [hst _ hbx] at h; rw [hpb, h]; rfl
    · rw [hst y h1] at hy
      obtain ⟨p, q, e, hpq, hp, hq⟩ := hC.rec' y hy
      refine ⟨p, q, by rw [Function.update_of_ne h1, e], hpq, fun h => hp ?_, fun h => hq ?_⟩
      · by_cases h2 : pv ρ y = x
        · rw [h2, hstx] at h; exact absurd h (by decide)
        · rwa [hst _ h2] at h
      · by_cases h2 : nx ρ y = x
        · rw [h2, hstx] at h; exact absurd h (by decide)
        · rwa [hst _ h2] at h
  · -- nL
    intro y hy1 hp0 z vz hzy hz
    by_cases hyx : y = x
    · subst hyx
      rw [hst _ hax] at hp0
      rw [Function.update_self, hpt z _ hzy]
      have hz' := hok z vz hzy hz
      have hpa' : pa = x0 a := by rw [hpa, hp0]; rfl
      have e : ∀ w, tri (x0 a) m w + tri (x0 y) m w =
          1 / 4 * (tri (x0 a) (x0 y) w + tri (x0 a) pb w + tri (x0 y) pb w) := by
        intro w; rw [hm, hpa']; simp only [tri, mid_apply]; ring
      rw [← ha, e]
      rw [hpa'] at hD
      by_cases hza : z = a
      · have hvz : vz = false := by rw [hza] at hz'; exact hz'.1 hp0
        have : pt x0 x1 vz z = x0 a := by rw [hza, hvz]; rfl
        rw [this, tri_o, tri_o, tri_rot]; linarith
      by_cases hzb : z = b
      · by_cases hvz : vz = decide (st b = 2)
        · have : pt x0 x1 vz z = pb := by rw [hzb, hvz, hpb]
          rw [this, tri_m, tri_m]; linarith
        · rw [hzb] at hz'
          obtain ⟨h1, h2⟩ := hv b vz hz' hvz
          have h3 := hC.nL b h1 (by rw [hb, pv_nx]; exact hx) a false hba.symm
            ⟨fun _ => rfl, fun h => absurd (hp0.symm.trans h) (by decide)⟩
          rw [hb, pv_nx, ← hb] at h3
          have h4 : pb = x0 b := by rw [hpb, h1]; rfl
          obtain ⟨p, q, e1, hpq, hp, -⟩ := hC.rec' b (by rw [h1]; decide)
          have hp' : p = x0 y := by rw [hp (by rw [hb, pv_nx]; exact hx), hb, pv_nx]
          have h5 : pt x0 x1 vz z = x1 b := by rw [hzb, h2]; rfl
          have h6 : tri (x0 y) (x0 b) (x1 b) = 1 / 4 * tri p (x0 b) q := by
            rw [e1, hp']; simp only [tri, mid_apply]; ring
          have h7 : tri (x0 y) (x1 b) (pt x0 x1 false a) = tri (x0 a) (x0 y) (x1 b) := by
            show tri (x0 y) (x1 b) (x0 a) = _
            unfold tri; ring
          have h8 : tri (x0 b) (x1 b) (pt x0 x1 false a) = tri (x0 a) (x0 b) (x1 b) := by
            show tri (x0 b) (x1 b) (x0 a) = _
            unfold tri; ring
          rw [h7, h8] at h3
          rw [h5, h4, h6]; linarith
      · have hoka0 : Ok (st a) false :=
          ⟨fun _ => rfl, fun h => absurd (hp0.symm.trans h) (by decide)⟩
        have c1 : cyc ρ a y z := pv_cyc hzy hza
        have c2 : cyc ρ y b z := nx_cyc hzy hzb
        have c3 : cyc ρ a b z := cyc_rot (cyc_rot (cyc_trans c2 (cyc_rot c1)))
        have h1 := hC.nn a y z false false vz c1 hoka0 hokx hz'
        have h2 := hC.nn y b z false _ vz c2 hokx hokb hz'
        have h3 := hC.nn a b z false _ vz c3 hoka0 hokb hz'
        rw [← hpb] at h2 h3
        have h4 : tri (x0 a) (x0 y) pb = tri (x0 a) (x0 y) (pt x0 x1 vz z) +
            tri (x0 y) pb (pt x0 x1 vz z) - tri (x0 a) pb (pt x0 x1 vz z) := by
          unfold tri; ring
        have h1' : 0 ≤ tri (x0 a) (x0 y) (pt x0 x1 vz z) := h1
        have h2' : 0 ≤ tri (x0 y) pb (pt x0 x1 vz z) := h2
        have h3' : 0 ≤ tri (x0 a) pb (pt x0 x1 vz z) := h3
        linarith
    · rw [hst y hyx] at hy1
      have hwx : pv ρ y ≠ x := fun h => by rw [h, hstx] at hp0; exact absurd hp0 (by decide)
      rw [hst _ hwx] at hp0
      rw [Function.update_of_ne hyx]
      have H := hC.nL y hy1 hp0
      by_cases hzx : z = x
      · subst hzx
        have h0 : 0 < tri (x0 (pv ρ y)) (x1 y) (x0 z) + tri (x0 y) (x1 y) (x0 z) :=
          H z false hzy hokx
        cases vz with
        | false => exact h0
        | true =>
          rw [hmpt]
          have hby : b ≠ y := fun h => hwx (by rw [← h, hb, pv_nx])
          have h2 := H b _ hby hokb
          rw [← hpb] at h2
          have e : ∀ u, tri u (x1 y) m = 1 / 2 * tri u (x1 y) (x0 z) + 1 / 4 * tri u (x1 y) pa +
              1 / 4 * tri u (x1 y) pb := by
            intro u; rw [hm]; simp only [tri, mid_apply]; ring
          rw [e, e]
          by_cases hay : a = y
          · have hpa' : pa = x0 y := by rw [hpa, hay, hy1]; rfl
            obtain ⟨p, q, e1, hpq, hp, hq⟩ := hC.rec' y (by rw [hy1]; decide)
            have hyz : nx ρ y = z := by rw [← hay, ha, nx_pv]
            have hq' : q = x0 z := by rw [hq (by rw [hyz]; exact hx), hyz]
            have hp' := hp hp0
            have e2 : tri (x0 (pv ρ y)) (x1 y) (x0 z) + tri (x0 y) (x1 y) (x0 z) =
                1 / 4 * tri p (x0 y) q := by
              rw [e1, ← hp', ← hq']; simp only [tri, mid_apply]; ring
            have e3 : tri (x0 (pv ρ y)) (x1 y) pa + tri (x0 y) (x1 y) pa =
                -(1 / 4 * tri p (x0 y) q) := by
              rw [e1, hpa', ← hp']; simp only [tri, mid_apply]; ring
            linarith
          · have h1 := H a _ hay hoka
            rw [← hpa] at h1
            linarith
      · rw [hpt z _ hzx]
        exact H z vz hzy (hok z _ hzx hz)
  · -- nR
    intro y hy1 hp0 z vz hzy hz
    by_cases hyx : y = x
    · subst hyx
      rw [hst _ hbx] at hp0
      rw [Function.update_self, hpt z _ hzy]
      have hz' := hok z vz hzy hz
      have hpb' : pb = x0 b := by rw [hpb, hp0]; rfl
      have e : ∀ w, tri w m (x0 b) + tri w m (x0 y) =
          1 / 4 * (tri w (x0 y) (x0 b) + tri w pa (x0 b) + tri w pa (x0 y)) := by
        intro w; rw [hm, hpb']; simp only [tri, mid_apply]; ring
      rw [← hb, e]
      rw [hpb'] at hD
      by_cases hzb : z = b
      · have hvz : vz = false := by rw [hzb] at hz'; exact hz'.1 hp0
        have : pt x0 x1 vz z = x0 b := by rw [hzb, hvz]; rfl
        rw [this, tri_o, tri_o, ← tri_rot]; linarith
      by_cases hza : z = a
      · by_cases hvz : vz = decide (st a = 2)
        · have : pt x0 x1 vz z = pa := by rw [hza, hvz, hpa]
          rw [this, tri_l, tri_l]; linarith
        · rw [hza] at hz'
          obtain ⟨h1, h2⟩ := hv a vz hz' hvz
          have h3 := hC.nR a h1 (by rw [ha, nx_pv]; exact hx) b false hba
            ⟨fun _ => rfl, fun h => absurd (hp0.symm.trans h) (by decide)⟩
          rw [ha, nx_pv, ← ha] at h3
          have h4 : pa = x0 a := by rw [hpa, h1]; rfl
          obtain ⟨p, q, e1, hpq, -, hq⟩ := hC.rec' a (by rw [h1]; decide)
          have hq' : q = x0 y := by rw [hq (by rw [ha, nx_pv]; exact hx), ha, nx_pv]
          have h5 : pt x0 x1 vz z = x1 a := by rw [hza, h2]; rfl
          have h6 : tri (x1 a) (x0 a) (x0 y) = 1 / 4 * tri p (x0 a) q := by
            rw [e1, hq']; simp only [tri, mid_apply]; ring
          have h7 : tri (pt x0 x1 false b) (x1 a) (x0 y) = tri (x1 a) (x0 y) (x0 b) := by
            show tri (x0 b) (x1 a) (x0 y) = _
            unfold tri; ring
          have h8 : tri (pt x0 x1 false b) (x1 a) (x0 a) = tri (x1 a) (x0 a) (x0 b) := by
            show tri (x0 b) (x1 a) (x0 a) = _
            unfold tri; ring
          rw [h7, h8] at h3
          rw [h5, h4, h6]; linarith
      · have hokb0 : Ok (st b) false :=
          ⟨fun _ => rfl, fun h => absurd (hp0.symm.trans h) (by decide)⟩
        have c1 : cyc ρ a y z := pv_cyc hzy hza
        have c2 : cyc ρ y b z := nx_cyc hzy hzb
        have c3 : cyc ρ a b z := cyc_rot (cyc_rot (cyc_trans c2 (cyc_rot c1)))
        have h1 := hC.nn a y z _ false vz c1 hoka hokx hz'
        have h2 := hC.nn y b z false false vz c2 hokx hokb0 hz'
        have h3 := hC.nn a b z _ false vz c3 hoka hokb0 hz'
        rw [← hpa] at h1 h3
        have h4 : tri pa (x0 y) (x0 b) = tri pa (x0 y) (pt x0 x1 vz z) +
            tri (x0 y) (x0 b) (pt x0 x1 vz z) - tri pa (x0 b) (pt x0 x1 vz z) := by
          unfold tri; ring
        have h1' : 0 ≤ tri pa (x0 y) (pt x0 x1 vz z) := h1
        have h2' : 0 ≤ tri (x0 y) (x0 b) (pt x0 x1 vz z) := h2
        have h3' : 0 ≤ tri pa (x0 b) (pt x0 x1 vz z) := h3
        have r1 := tri_rot (pt x0 x1 vz z) pa (x0 y)
        have r2 := tri_rot (pt x0 x1 vz z) (x0 y) (x0 b)
        have r3 := tri_rot (pt x0 x1 vz z) pa (x0 b)
        linarith
    · rw [hst y hyx] at hy1
      have hwx : nx ρ y ≠ x := fun h => by rw [h, hstx] at hp0; exact absurd hp0 (by decide)
      rw [hst _ hwx] at hp0
      rw [Function.update_of_ne hyx]
      have H := hC.nR y hy1 hp0
      by_cases hzx : z = x
      · subst hzx
        have h0 : 0 < tri (x0 z) (x1 y) (x0 (nx ρ y)) + tri (x0 z) (x1 y) (x0 y) :=
          H z false hzy hokx
        cases vz with
        | false => exact h0
        | true =>
          rw [hmpt]
          have hay : a ≠ y := fun h => hwx (by rw [← h, ha, nx_pv])
          have h2 := H a _ hay hoka
          rw [← hpa] at h2
          rw [hm, tri_target, tri_target]
          by_cases hby : b = y
          · have hpb' : pb = x0 y := by rw [hpb, hby, hy1]; rfl
            obtain ⟨p, q, e1, hpq, hp, hq⟩ := hC.rec' y (by rw [hy1]; decide)
            have hyz : pv ρ y = z := by rw [← hby, hb, pv_nx]
            have hp' : p = x0 z := by rw [hp (by rw [hyz]; exact hx), hyz]
            have hq' := hq hp0
            have e2 : tri (x0 z) (x1 y) (x0 (nx ρ y)) + tri (x0 z) (x1 y) (x0 y) =
                1 / 4 * tri p (x0 y) q := by
              rw [e1, ← hp', ← hq']; simp only [tri, mid_apply]; ring
            have e3 : tri pb (x1 y) (x0 (nx ρ y)) + tri pb (x1 y) (x0 y) =
                -(1 / 4 * tri p (x0 y) q) := by
              rw [e1, hpb', ← hq']; simp only [tri, mid_apply]; ring
            linarith
          · have h1 := H b _ hby hokb
            rw [← hpb] at h1
            linarith
      · rw [hpt z _ hzx]
        exact H z vz hzy (hok z _ hzx hz)

/-- **An arrival keeps the invariant.** -/
theorem Core.arrive (hC : Core ρ x0 x1 st) {x : Fin k} (hx : st x = 1) :
    Core ρ x0 x1 (Function.update st x 2) := by
  have hst : ∀ z, z ≠ x → Function.update st x 2 z = st z := fun z hz => Function.update_of_ne hz _ _
  have hstx : Function.update st x 2 x = 2 := Function.update_self _ _ _
  have hok : ∀ z v, Ok (Function.update st x 2 z) v → Ok (st z) v := by
    intro z v h
    by_cases hz : z = x
    · rw [hz, hx]; exact ⟨fun h' => absurd h' (by decide), fun h' => absurd h' (by decide)⟩
    · rwa [hst z hz] at h
  have h0 : ∀ z, Function.update st x 2 z = 0 → st z = 0 := by
    intro z h
    by_cases hz : z = x
    · rw [hz, hstx] at h; exact absurd h (by decide)
    · rwa [hst z hz] at h
  have h1 : ∀ z, Function.update st x 2 z = 1 → st z = 1 := by
    intro z h
    by_cases hz : z = x
    · rw [hz, hstx] at h; exact absurd h (by decide)
    · rwa [hst z hz] at h
  have hn : ∀ z, Function.update st x 2 z ≠ 0 → st z ≠ 0 := by
    intro z h
    by_cases hz : z = x
    · rw [hz, hx]; decide
    · rwa [hst z hz] at h
  exact ⟨hC.inj, fun a b c va vb vc hc ha hb hd => hC.nn a b c va vb vc hc (hok _ _ ha) (hok _ _ hb)
      (hok _ _ hd),
    fun a b c vb vc hc ha hb hd => hC.sp a b c vb vc hc (hn a ha) (hok _ _ hb) (hok _ _ hd),
    fun y hy => by
      obtain ⟨p, q, e, hpq, hp, hq⟩ := hC.rec' y (hn y hy)
      exact ⟨p, q, e, hpq, fun h => hp (h0 _ h), fun h => hq (h0 _ h)⟩,
    fun y hy hp z vz hz hv => hC.nL y (h1 y hy) (h0 _ hp) z vz hz (hok _ _ hv),
    fun y hy hp z vz hz hv => hC.nR y (h1 y hy) (h0 _ hp) z vz hz (hok _ _ hv)⟩

/-! ## Robots between start and target -/

/-- Where a robot of status `st i` may stand: its start, the segment to its target, its target. -/
def At (x0 x1 : Fin k → P) (st : Fin k → Fin 3) (c : Config k) (i : Fin k) : Prop :=
  (st i = 0 ∧ c i = x0 i) ∨ (st i = 1 ∧ c i ∈ segment ℝ (x0 i) (x1 i)) ∨ (st i = 2 ∧ c i = x1 i)

/-- A point where a robot may stand is a mean of its allowed versions. -/
theorem At.mean {c : Config k} {i : Fin k} (h : At x0 x1 st c i) : ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧
    a + b = 1 ∧ c i = a • x0 i + b • x1 i ∧ (0 < a → Ok (st i) false) ∧ (0 < b → Ok (st i) true) ∧
    (c i ≠ x0 i → 0 < b) := by
  rcases h with ⟨h, e⟩ | ⟨h, a, b, ha, hb, hab, e⟩ | ⟨h, e⟩
  · refine ⟨1, 0, by norm_num, le_rfl, by norm_num, by rw [e]; simp, fun _ => ?_, fun h' => absurd h' (lt_irrefl _),
      fun h' => absurd e h'⟩
    rw [h]; exact ⟨fun _ => rfl, fun h' => absurd h' (by decide)⟩
  · have hok : ∀ v, Ok (st i) v := by
      intro v; rw [h]; exact ⟨fun h' => absurd h' (by decide), fun h' => absurd h' (by decide)⟩
    refine ⟨a, b, ha, hb, hab, e.symm, fun _ => hok _, fun _ => hok _, fun hne => ?_⟩
    rcases hb.lt_or_eq with h1 | h1
    · exact h1
    · refine absurd ?_ hne
      rw [← e, ← h1, show a = 1 by linarith]; simp
  · refine ⟨0, 1, le_rfl, by norm_num, by norm_num, by rw [e]; simp, fun h' => absurd h' (lt_irrefl _),
      fun _ => ?_, fun _ => by norm_num⟩
    rw [h]; exact ⟨fun h' => absurd h' (by decide), fun _ => rfl⟩

theorem mean_nonneg {a b u v : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hu : 0 < a → 0 ≤ u)
    (hv : 0 < b → 0 ≤ v) : 0 ≤ a * u + b * v := by
  have h1 : 0 ≤ a * u := by
    rcases ha.lt_or_eq with h | h
    · exact mul_nonneg ha (hu h)
    · rw [← h, zero_mul]
  have h2 : 0 ≤ b * v := by
    rcases hb.lt_or_eq with h | h
    · exact mul_nonneg hb (hv h)
    · rw [← h, zero_mul]
  linarith

theorem mean_pos {a b u v : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (hu : 0 < a → 0 < u)
    (hv : 0 < b → 0 < v) : 0 < a * u + b * v := by
  rcases ha.lt_or_eq with h | h
  · have := mul_pos h (hu h)
    have : 0 ≤ b * v := by
      rcases hb.lt_or_eq with h' | h'
      · exact mul_nonneg hb (hv h').le
      · rw [← h', zero_mul]
    linarith
  · have hb1 : b = 1 := by linarith
    rw [← h, hb1, zero_mul, one_mul, zero_add]; exact hv (by rw [hb1]; norm_num)

/-- **Weakly convex position**, with robots anywhere on their way. -/
theorem Core.nonneg_pos (hC : Core ρ x0 x1 st) {c : Config k} (hc : ∀ i, At x0 x1 st c i)
    {i j l : Fin k} (h : cyc ρ i j l) : 0 ≤ tri (c i) (c j) (c l) := by
  obtain ⟨a, b, ha, hb, hab, e, h0, h1, -⟩ := (hc i).mean
  obtain ⟨a', b', ha', hb', hab', e', h0', h1', -⟩ := (hc j).mean
  obtain ⟨a'', b'', ha'', hb'', hab'', e'', h0'', h1'', -⟩ := (hc l).mean
  have key : ∀ va vb vc, Ok (st i) va → Ok (st j) vb → Ok (st l) vc → _ :=
    fun va vb vc => hC.nn i j l va vb vc h
  have s1 : ∀ va vb, Ok (st i) va → Ok (st j) vb →
      0 ≤ tri (pt x0 x1 va i) (pt x0 x1 vb j) (c l) := by
    intro va vb hva hvb
    rw [← tri_rot, ← tri_rot, e'', tri_comb _ _ _ _ _ _ hab'']
    refine mean_nonneg ha'' hb'' (fun hp => ?_) (fun hp => ?_)
    · rw [tri_rot, tri_rot]; exact key va vb false hva hvb (h0'' hp)
    · rw [tri_rot, tri_rot]; exact key va vb true hva hvb (h1'' hp)
  have s2 : ∀ va, Ok (st i) va → 0 ≤ tri (pt x0 x1 va i) (c j) (c l) := by
    intro va hva
    rw [← tri_rot, e', tri_comb _ _ _ _ _ _ hab']
    refine mean_nonneg ha' hb' (fun hp => ?_) (fun hp => ?_)
    · rw [tri_rot]; exact s1 va false hva (h0' hp)
    · rw [tri_rot]; exact s1 va true hva (h1' hp)
  rw [e, tri_comb _ _ _ _ _ _ hab]
  exact mean_nonneg ha hb (fun hp => s2 false (h0 hp)) (fun hp => s2 true (h1 hp))

/-- **A robot that has left its start is a strict corner.** -/
theorem Core.pos_pos (hC : Core ρ x0 x1 st) {c : Config k} (hc : ∀ i, At x0 x1 st c i)
    {i j l : Fin k} (h : cyc ρ i j l) (hm : c i ≠ x0 i) : 0 < tri (c i) (c j) (c l) := by
  obtain ⟨a, b, ha, hb, hab, e, h0, h1, hb0⟩ := (hc i).mean
  obtain ⟨a', b', ha', hb', hab', e', h0', h1', -⟩ := (hc j).mean
  obtain ⟨a'', b'', ha'', hb'', hab'', e'', h0'', h1'', -⟩ := (hc l).mean
  have hbp := hb0 hm
  have hst : st i ≠ 0 := fun h' => absurd ((h1 hbp).1 h') (by decide)
  have s1 : ∀ vb, Ok (st j) vb → 0 < tri (x1 i) (pt x0 x1 vb j) (c l) := by
    intro vb hvb
    rw [← tri_rot, ← tri_rot, e'', tri_comb _ _ _ _ _ _ hab'']
    refine mean_pos ha'' hb'' hab'' (fun hp => ?_) (fun hp => ?_)
    · rw [tri_rot, tri_rot]; exact hC.sp i j l vb false h hst hvb (h0'' hp)
    · rw [tri_rot, tri_rot]; exact hC.sp i j l vb true h hst hvb (h1'' hp)
  have s2 : 0 < tri (x1 i) (c j) (c l) := by
    rw [← tri_rot, e', tri_comb _ _ _ _ _ _ hab']
    refine mean_pos ha' hb' hab' (fun hp => ?_) (fun hp => ?_)
    · rw [tri_rot]; exact s1 false (h0' hp)
    · rw [tri_rot]; exact s1 true (h1' hp)
  have s3 : 0 < a → 0 ≤ tri (x0 i) (c j) (c l) := by
    intro hp
    let c' : Config k := Function.update c i (x0 i)
    have hij := (cyc_ne h).1
    have hil := (cyc_ne h).2.2
    have := hC.nonneg_pos (c := c') (fun m => ?_) h
    · simpa [c', Function.update_of_ne hij.symm, Function.update_of_ne hil.symm] using this
    · by_cases hmi : m = i
      · subst hmi
        have hok := h0 hp
        rcases hc m with ⟨h', -⟩ | ⟨h', -⟩ | ⟨h', -⟩
        · exact Or.inl ⟨h', by simp [c']⟩
        · exact Or.inr (Or.inl ⟨h', by simp [c', left_mem_segment]⟩)
        · exact absurd (hok.2 h') (by decide)
      · have h2 := hc m
        unfold At at h2 ⊢
        simpa [c', Function.update_of_ne hmi] using h2
  rw [e, tri_comb _ _ _ _ _ _ hab]
  have h3 := mul_pos hbp s2
  have h4 : 0 ≤ a * tri (x0 i) (c j) (c l) := by
    rcases ha.lt_or_eq with h' | h'
    · exact mul_nonneg ha (s3 h')
    · rw [← h', zero_mul]
  linarith

end MobilityMatters.Survey.MutualVisibility.LightsAsyncTime.DiLuna2017Mutual.VertexGeom

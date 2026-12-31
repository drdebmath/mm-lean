module

public import MobilityMatters.Survey.ExplorationLuminous.GridRauchLower.ArrivalDefs
public import MobilityMatters.Survey.ExplorationLuminous.Shared.DupShiftOffGrid
public import MobilityMatters.Survey.ExplorationLuminous.GridRauchLower.PairInterior
public import MobilityMatters.Survey.ExplorationLuminous.GridRauchLower.PairMirror

@[expose] public section

/-!
# The run of the adversary from a wall (subtask of hub task 163)

[Rauch2021Chirality] Lemmas 3-5 (pp. 101-102, stated there without proof) made rigorous for
`model_grid_fsync_perpetual`: from a configuration in the band of a wall (orientation `b`: the
walls are horizontal if `b`) and outside the corner boxes, the adversary wins (`Good`), or plays a
run that reaches a corner box with the robots near the wall throughout, or reaches a symmetric
arrival (`SymArr`) on one line `lc b = xf` perpendicular to the wall, the robots staying within `D`
(along the wall) of their start and, in rounds `1, …, t`, near the wall or on that line.
`ArrivalWall.lean` (hub task 163) uses this for the wall step, with the mirror lookahead.

| source | Lean name | status |
|---|---|---|
| orientation helpers | `NearW`, `lc` | definitions |
| [Rauch2021Chirality] Lemmas 3-5, pp. 101-102 (band dynamics, exits as gliders) | `wallRun` | PROVED |
| band phase under the constant frame: shape periodicity, translation along the wall (`polConf_iso`) | `wr_band` | PROVED |
| exit from the band: `interior_glider`'s glider reaches a corner box or a symmetric arrival | `wr_exit` | PROVED |
| helpers (distance to a wall, one step per round) | `wrA`, `wrDist`, `wrPol`, `wr_lc_step`, `wr_lc_near`, `wrb_*`, `wre_*` | PROVED / definitions |

**Proof.**  Constant policy (`wrPol`) while the robots are near each other, one within `R` of a
wall of orientation `b`, outside the corner boxes.  The shape (distance code to the wall, offset
along it, lights, states) takes at most `S` values (`S` depends on `R` and the program only); a
repeated shape makes the run a translate of itself along the wall (`polConf_iso`), so the band is
left within `S + 1` rounds, or a corner box is reached, or the run is periodic in place (an
unvisited node: `Good`).  On leaving the band: robots apart are frozen (`good_far`); otherwise
`interior_glider` gives `Good` or a glider, which reaches a corner box (parallel to the wall) or a
symmetric arrival on its line (perpendicular).  Constants: `R0 = M` (`interior_glider`),
`D = R + S + M + 20`, `N0 = 2 Cs + 2 S + 2 R + 40`.
-/

namespace MobilityMatters.Survey.ExplorationLuminous.GridRauchLower

open MobilityMatters.Assemble.GridEgo
open MobilityMatters.Survey.ExplorationLuminous.Models

/-- The node `u` is within distance `r` of a wall of the orientation `b`: a horizontal wall
(second coordinate `0` or `N - 1`) if `b`, a vertical wall otherwise. -/
def NearW (N r : ℕ) (b : Bool) (u : Fin N × Fin N) : Prop :=
  if b then NearY N r u else NearX N r u

/-- The coordinate of `u` along the walls of orientation `b`: the first coordinate along the
horizontal walls (`b`), the second along the vertical walls. -/
def lc {N : ℕ} (b : Bool) (u : Fin N × Fin N) : ℕ := if b then u.1.val else u.2.val

/-! ### Helpers (hub task 165) -/

/-- The coordinate of `u` across the walls of orientation `b`. -/
def wrA {N : ℕ} (b : Bool) (u : Fin N × Fin N) : ℕ := if b then u.2.val else u.1.val

/-- The distance of `u` to the nearer wall of orientation `b`. -/
def wrDist (N : ℕ) (b : Bool) (u : Fin N × Fin N) : ℕ := min (wrA b u) (N - 1 - wrA b u)

/-- The constant policy: the frame `⟨0, false⟩` for every robot in every round. -/
def wrPol {col K : ℕ} (p : EgoProgram col K) (N : ℕ) :
    ℕ → Cfg p N N → Fin p.robots → GFrame := fun _ _ _ => ⟨0, false⟩

theorem wrA_lt {N : ℕ} (b : Bool) (u : Fin N × Fin N) : wrA b u < N := by
  cases b
  · exact u.1.isLt
  · exact u.2.isLt

theorem lc_eq_wrA {N : ℕ} (b : Bool) (u : Fin N × Fin N) : lc b u = wrA (!b) u := by
  cases b <;> rfl

theorem nearW_iff_wrDist (N r : ℕ) (b : Bool) (u : Fin N × Fin N) :
    NearW N r b u ↔ wrDist N b u ≤ r := by
  have := wrA_lt b u
  cases b <;> simp only [NearW, NearX, NearY, wrDist, wrA, Bool.false_eq_true, ite_true,
    ite_false] at this ⊢ <;> omega

theorem wr_mNorm {N : ℕ} (b : Bool) (u v : Fin N × Fin N) :
    mNorm (gAx v - gAx u) =
      ((wrA b v : ℤ) - wrA b u).natAbs + ((wrA (!b) v : ℤ) - wrA (!b) u).natAbs := by
  cases b
  · simp [mNorm, gAx, wrA]
  · simp [mNorm, gAx, wrA, add_comm]

theorem wrb_shift {col K : ℕ} (p : EgoProgram col K) (N : ℕ) (d : Cfg p N N) (t s : ℕ) :
    polConf p N N (wrPol p N) d (t + s) =
      polConf p N N (wrPol p N) (polConf p N N (wrPol p N) d t) s := by
  induction s with
  | zero => rfl
  | succ s ih =>
    rw [← Nat.add_assoc]
    simp only [polConf]
    rw [ih]
    rfl

theorem wrb_isoPol {col K : ℕ} (p : EgoProgram col K) (N : ℕ) (c : Cfg p N N) :
    isoPol p N N false false (wrPol p N) c = wrPol p N := rfl

theorem wrb_step {col K : ℕ} (p : EgoProgram col K) (N : ℕ) (d : Cfg p N N) (b : Bool) (s : ℕ)
    (i : Fin p.robots) :
    ((wrA b (pos p N N (polConf p N N (wrPol p N) d (s + 1)) i) : ℤ) -
      wrA b (pos p N N (polConf p N N (wrPol p N) d s) i)).natAbs ≤ 1 := by
  rw [polConf_succ_pos]
  rcases dest_cases p N N (polConf p N N (wrPol p N) d s) i
    (wrPol p N s (polConf p N N (wrPol p N) d s) i) with h | h
  · rw [h]; simp
  · have := wr_mNorm b (pos p N N (polConf p N N (wrPol p N) d s) i)
      (dest p N N (polConf p N N (wrPol p N) d s) i (wrPol p N s (polConf p N N (wrPol p N) d s) i))
    omega

theorem wrb_pair {col K : ℕ} (p : EgoProgram col K) (hr : p.robots = 2) (N : ℕ) (e : Cfg p N N)
    (h : NearPair p N e) (b : Bool) (k l : Fin p.robots) :
    ((wrA b (pos p N N e k) : ℤ) - wrA b (pos p N N e l)).natAbs ≤ 5 := by
  obtain ⟨i, j, hij, hm⟩ := h
  have key : ∀ x : Fin p.robots, x = i ∨ x = j := by
    intro x
    have hx := x.isLt
    have hi := i.isLt
    have hj := j.isLt
    have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
    rcases Nat.lt_or_ge x.val 1 with h1 | h1
    · rcases Nat.lt_or_ge i.val 1 with h2 | h2
      · left; exact Fin.ext (by omega)
      · right; exact Fin.ext (by omega)
    · rcases Nat.lt_or_ge i.val 1 with h2 | h2
      · right; exact Fin.ext (by omega)
      · left; exact Fin.ext (by omega)
  rw [wr_mNorm b] at hm
  rcases key k with rfl | rfl <;> rcases key l with rfl | rfl <;> omega

theorem wrb_cross {col K : ℕ} (p : EgoProgram col K) (N Cs : ℕ) (e : Cfg p N N) (b : Bool)
    (hn : NearPair p N e) (hc : ¬ InCorner p N Cs e)
    (hb : ∀ i, wrDist N b (pos p N N e i) ≤ Cs) :
    ∀ i, Cs < wrDist N (!b) (pos p N N e i) := by
  intro i
  by_contra h
  push Not at h
  apply hc
  refine ⟨hn, i, ?_⟩
  have h1 := (nearW_iff_wrDist N Cs b _).2 (hb i)
  have h2 := (nearW_iff_wrDist N Cs (!b) _).2 h
  cases b
  · exact ⟨h1, h2⟩
  · exact ⟨h2, h1⟩

theorem wrb_facts {col K : ℕ} (p : EgoProgram col K) (hr : p.robots = 2) (R Cs N : ℕ)
    (hCs : R + 6 ≤ Cs) (e : Cfg p N N) (b : Bool) (hn : NearPair p N e)
    (hw : ∃ i, wrDist N b (pos p N N e i) ≤ R) (hc : ¬ InCorner p N Cs e) :
    ∀ i, wrDist N b (pos p N N e i) ≤ R + 5 ∧ Cs < wrDist N (!b) (pos p N N e i) := by
  obtain ⟨i1, h1⟩ := hw
  have hb : ∀ i, wrDist N b (pos p N N e i) ≤ R + 5 := by
    intro i
    have := wrb_pair p hr N e hn b i i1
    have := wrA_lt b (pos p N N e i)
    have := wrA_lt b (pos p N N e i1)
    unfold wrDist at h1 ⊢
    omega
  exact fun i => ⟨hb i, wrb_cross p N Cs e b hn hc (fun j => (hb j).trans (by omega)) i⟩

def wrb_code (N R : ℕ) (b : Bool) (u : Fin N × Fin N) : ℕ :=
  if wrA b u ≤ R + 5 then wrA b u else R + 6 + (N - 1 - wrA b u)

def wrb_shp {col K : ℕ} (p : EgoProgram col K) (N R : ℕ) (b : Bool) (i0 : Fin p.robots)
    (e : Cfg p N N) : Fin p.robots → ℕ × ℤ × Fin col × Fin K :=
  fun i => (wrb_code N R b (pos p N N e i), (lc b (pos p N N e i) : ℤ) - lc b (pos p N N e i0),
    (e i).1.2, (e i).2)

def wrb_A (col K R : ℕ) : Finset (ℕ × ℤ × Fin col × Fin K) :=
  Finset.range (2 * R + 12) ×ˢ (Finset.Icc (-5 : ℤ) 5 ×ˢ (Finset.univ ×ˢ Finset.univ))

def wrb_T {col K : ℕ} (p : EgoProgram col K) (R : ℕ) :
    Finset (Fin p.robots → ℕ × ℤ × Fin col × Fin K) :=
  Fintype.piFinset fun _ => wrb_A col K R

theorem wrb_mem {col K : ℕ} (p : EgoProgram col K) (N R : ℕ) (b : Bool) (i0 : Fin p.robots)
    (e : Cfg p N N) (hb : ∀ i, wrDist N b (pos p N N e i) ≤ R + 5)
    (hl : ∀ i, ((lc b (pos p N N e i) : ℤ) - lc b (pos p N N e i0)).natAbs ≤ 5) :
    wrb_shp p N R b i0 e ∈ wrb_T p R := by
  refine Fintype.mem_piFinset.2 fun i => ?_
  have h1 := hb i
  have h2 := hl i
  have h3 := wrA_lt b (pos p N N e i)
  simp only [wrb_A, wrb_shp, wrb_code, Finset.mem_product, Finset.mem_range, Finset.mem_Icc,
    Finset.mem_univ, and_true]
  unfold wrDist at h1
  constructor
  · by_cases hh : wrA b (pos p N N e i) ≤ R + 5
    · simp only [hh, ↓reduceIte]; omega
    · simp only [hh, ↓reduceIte]; omega
  · exact ⟨by omega, Finset.mem_univ _⟩

def wrb_bv (b : Bool) (v : ℤ) : ℤ × ℤ := if b then (v, 0) else (0, v)

theorem wrb_coords {N : ℕ} (b : Bool) (v : ℤ) (u u' : Fin N × Fin N)
    (h : gAx u' = isoV false false (wrb_bv b v) (gAx u)) :
    (lc b u' : ℤ) = lc b u + v ∧ wrA b u' = wrA b u := by
  cases b <;> simp [isoV, wrb_bv, gAx, Prod.ext_iff, lc, wrA] at h ⊢ <;> omega

theorem wrb_rel_of_shp {col K : ℕ} (p : EgoProgram col K) (N R : ℕ)
    (b : Bool) (i0 : Fin p.robots) (e e' : Cfg p N N)
    (hb : ∀ i, wrDist N b (pos p N N e i) ≤ R + 5) (hb' : ∀ i, wrDist N b (pos p N N e' i) ≤ R + 5)
    (hs : wrb_shp p N R b i0 e = wrb_shp p N R b i0 e') :
    ∀ i, gAx (pos p N N e' i) = isoV false false
        (wrb_bv b ((lc b (pos p N N e' i0) : ℤ) - lc b (pos p N N e i0))) (gAx (pos p N N e i)) ∧
      (e' i).1.2 = (e i).1.2 ∧ (e' i).2 = (e i).2 := by
  intro i
  have h := congrFun hs i
  have hc : wrb_code N R b (pos p N N e i) = wrb_code N R b (pos p N N e' i) := congrArg Prod.fst h
  have hl : (lc b (pos p N N e i) : ℤ) - lc b (pos p N N e i0) =
      (lc b (pos p N N e' i) : ℤ) - lc b (pos p N N e' i0) := congrArg (fun x => x.2.1) h
  have hcol : (e i).1.2 = (e' i).1.2 := congrArg (fun x => x.2.2.1) h
  have hst : (e i).2 = (e' i).2 := congrArg (fun x => x.2.2.2) h
  refine ⟨?_, hcol.symm, hst.symm⟩
  have h1 := hb i
  have h2 := hb' i
  have h3 := wrA_lt b (pos p N N e i)
  have h4 := wrA_lt b (pos p N N e' i)
  have hw : wrA b (pos p N N e' i) = wrA b (pos p N N e i) := by
    unfold wrDist at h1 h2
    unfold wrb_code at hc
    split_ifs at hc <;> omega
  clear hs hc h1 h2 hb hb' hcol hst h
  revert hw hl
  cases b <;> simp [isoV, wrb_bv, gAx, Prod.ext_iff, lc, wrA] <;> intros <;> omega

theorem wrb_valid {N : ℕ} (b : Bool) (v : ℤ) (u u' : Fin N × Fin N)
    (h : gAx u' = isoV false false (wrb_bv b v) (gAx u))
    (h1 : 1 ≤ lc b u) (h2 : lc b u + 2 ≤ N) (h3 : 1 ≤ lc b u') (h4 : lc b u' + 2 ≤ N)
    (w : ℤ × ℤ) (hw : mNorm (w - gAx u) ≤ 1) :
    InGrid N N w ↔ InGrid N N (isoV false false (wrb_bv b v) w) := by
  obtain ⟨w1, w2⟩ := w
  have a1 := u.1.isLt
  have a2 := u.2.isLt
  cases b <;> simp [isoV, wrb_bv, gAx, Prod.ext_iff, lc, InGrid, mNorm] at h h1 h2 h3 h4 hw ⊢ <;>
    omega

theorem wrb_trans {col K : ℕ} (p : EgoProgram col K) (N : ℕ) (b : Bool) (v : ℤ)
    (e e' : Cfg p N N)
    (h0 : ∀ i, gAx (pos p N N e' i) = isoV false false (wrb_bv b v) (gAx (pos p N N e i)) ∧
      (e' i).1.2 = (e i).1.2 ∧ (e' i).2 = (e i).2) (T : ℕ)
    (hb : ∀ s, s < T → ∀ i,
      1 ≤ lc b (pos p N N (polConf p N N (wrPol p N) e s) i) ∧
      lc b (pos p N N (polConf p N N (wrPol p N) e s) i) + 2 ≤ N ∧
      1 ≤ lc b (pos p N N (polConf p N N (wrPol p N) e' s) i) ∧
      lc b (pos p N N (polConf p N N (wrPol p N) e' s) i) + 2 ≤ N) :
    ∀ s, s ≤ T → ∀ i,
      gAx (pos p N N (polConf p N N (wrPol p N) e' s) i) =
          isoV false false (wrb_bv b v) (gAx (pos p N N (polConf p N N (wrPol p N) e s) i)) ∧
        (polConf p N N (wrPol p N) e' s i).1.2 = (polConf p N N (wrPol p N) e s i).1.2 ∧
        (polConf p N N (wrPol p N) e' s i).2 = (polConf p N N (wrPol p N) e s i).2 := by
  induction T with
  | zero =>
    intro s hs i
    obtain rfl : s = 0 := by omega
    exact h0 i
  | succ T ih =>
    have ih' := ih (fun s hs => hb s (by omega))
    have := polConf_iso p N N (wrPol p N) e e' false false (wrb_bv b v) (T + 1) h0
      (fun t ht i w hw => by
        obtain ⟨r, -, -⟩ := ih' t (by omega) i
        obtain ⟨b1, b2, b3, b4⟩ := hb t ht i
        exact wrb_valid b v _ _ r b1 b2 b3 b4 w hw)
    rw [wrb_isoPol] at this
    exact this

/-- **(A) The band phase** under the constant policy. -/
theorem wr_band {col K : ℕ} (p : EgoProgram col K) (hr : p.robots = 2) (R : ℕ) :
    ∃ S : ℕ, ∀ Cs N, R + 6 ≤ Cs → 2 * Cs + 2 * S + 20 ≤ N →
      ∀ (b : Bool) (d : Cfg p N N),
        NearPair p N d → (∃ i, wrDist N b (pos p N N d i) ≤ R) → ¬ InCorner p N Cs d →
        Good p N N d ∨
          ∃ t, 0 < t ∧
            (∀ s, 0 < s → s ≤ t → ∀ i,
              wrDist N b (pos p N N (polConf p N N (wrPol p N) d s) i) ≤ R + 6) ∧
            (InCorner p N Cs (polConf p N N (wrPol p N) d t) ∨
              (t ≤ S + 1 ∧ NearPair p N (polConf p N N (wrPol p N) d t) ∧
                (∀ i, R < wrDist N b (pos p N N (polConf p N N (wrPol p N) d t) i)) ∧
                ∀ i, Cs < wrDist N (!b) (pos p N N (polConf p N N (wrPol p N) d t) i))) := by
  classical
  refine ⟨(wrb_T p R).card, ?_⟩
  intro Cs N hCs hN b d hd0 hw0 hc0
  have i0 : Fin p.robots := ⟨0, by omega⟩
  obtain ⟨c, hc⟩ : ∃ c, c = polConf p N N (wrPol p N) d := ⟨_, rfl⟩
  rw [← hc]
  have hsh : ∀ t s, c (t + s) = polConf p N N (wrPol p N) (c t) s := by
    subst hc; exact wrb_shift p N d
  let Band : ℕ → Prop := fun s => NearPair p N (c s) ∧
    (∃ i, wrDist N b (pos p N N (c s) i) ≤ R) ∧ ¬ InCorner p N Cs (c s)
  have hB0 : Band 0 := by
    refine ⟨?_, ?_, ?_⟩ <;> rw [hc] <;> assumption
  have facts : ∀ s, Band s → ∀ i, wrDist N b (pos p N N (c s) i) ≤ R + 5 ∧
      Cs < wrDist N (!b) (pos p N N (c s) i) :=
    fun s h => wrb_facts p hr R Cs N hCs (c s) b h.1 h.2.1 h.2.2
  have lcb : ∀ s, Band s → ∀ i, 1 ≤ lc b (pos p N N (c s) i) ∧
      lc b (pos p N N (c s) i) + 2 ≤ N := by
    intro s h i
    have h1 := (facts s h i).2
    have h2 := wrA_lt (!b) (pos p N N (c s) i)
    rw [lc_eq_wrA]
    unfold wrDist at h1
    omega
  have step : ∀ s i, wrDist N b (pos p N N (c (s + 1)) i) ≤ wrDist N b (pos p N N (c s) i) + 1 := by
    intro s i
    have h1 := wrb_step p N d b s i
    rw [← hc] at h1
    have := wrA_lt b (pos p N N (c s) i)
    have := wrA_lt b (pos p N N (c (s + 1)) i)
    unfold wrDist
    omega
  -- the periodicity
  have per : (∀ s, s ≤ (wrb_T p R).card → Band s) → ∃ t0 t1 : ℕ, ∃ v : ℤ, t0 < t1 ∧
      t1 ≤ (wrb_T p R).card ∧
      ∀ T, (∀ s, s < T → Band (t0 + s) ∧ Band (t1 + s)) → ∀ s, s ≤ T → ∀ i,
        gAx (pos p N N (c (t1 + s)) i) =
          isoV false false (wrb_bv b v) (gAx (pos p N N (c (t0 + s)) i)) ∧
        (c (t1 + s) i).1.2 = (c (t0 + s) i).1.2 ∧ (c (t1 + s) i).2 = (c (t0 + s) i).2 := by
    intro hall
    have hmaps : Set.MapsTo (fun s => wrb_shp p N R b i0 (c s)) ↑(Finset.range ((wrb_T p R).card + 1))
        ↑(wrb_T p R) := by
      intro s hs
      have hs' : s ≤ (wrb_T p R).card := by
        have := Finset.mem_range.1 hs; omega
      have hB := hall s hs'
      refine wrb_mem p N R b i0 (c s) (fun i => (facts s hB i).1) (fun i => ?_)
      rw [lc_eq_wrA, lc_eq_wrA]
      exact wrb_pair p hr N (c s) hB.1 (!b) i i0
    obtain ⟨x, hx, y, hy, hxy, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
      (by simp) hmaps
    have hx' := Finset.mem_range.1 hx
    have hy' := Finset.mem_range.1 hy
    obtain ⟨t0, t1, h01, h1S, hst⟩ : ∃ t0 t1, t0 < t1 ∧ t1 ≤ (wrb_T p R).card ∧
        wrb_shp p N R b i0 (c t0) = wrb_shp p N R b i0 (c t1) := by
      rcases lt_or_gt_of_ne hxy with h | h
      · exact ⟨x, y, h, by omega, heq⟩
      · exact ⟨y, x, h, by omega, heq.symm⟩
    refine ⟨t0, t1, (lc b (pos p N N (c t1) i0) : ℤ) - lc b (pos p N N (c t0) i0), h01, h1S,
      fun T hT => ?_⟩
    have h0 := wrb_rel_of_shp p N R b i0 (c t0) (c t1)
      (fun i => (facts t0 (hall t0 (by omega)) i).1) (fun i => (facts t1 (hall t1 h1S) i).1) hst
    have key := wrb_trans p N b _ (c t0) (c t1) h0 T (fun s hs i => by
      rw [← hsh, ← hsh]
      exact ⟨(lcb _ (hT s hs).1 i).1, (lcb _ (hT s hs).1 i).2, (lcb _ (hT s hs).2 i).1,
        (lcb _ (hT s hs).2 i).2⟩)
    intro s hs i
    have := key s hs i
    rwa [← hsh, ← hsh] at this
  by_cases hA : ∀ s, Band s
  · -- band forever
    obtain ⟨t0, t1, v, h01, h1S, hrel⟩ := per (fun s _ => hA s)
    have hrel' := fun s => hrel s (fun s' _ => ⟨hA _, hA _⟩) s le_rfl
    by_cases hv : v = 0
    · left
      have hpos : ∀ s i, pos p N N (c (t1 + s)) i = pos p N N (c (t0 + s)) i := by
        intro s i
        have h := (hrel' s i).1
        subst hv
        simp [isoV, wrb_bv, gAx, Prod.ext_iff] at h
        exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
      have hcov : ∀ t, t0 ≤ t → ∃ r, r < t1 - t0 ∧ ∀ i,
          pos p N N (c t) i = pos p N N (c (t0 + r)) i := by
        intro t
        induction t using Nat.strong_induction_on with
        | _ t ih =>
          intro ht
          by_cases h : t < t1
          · exact ⟨t - t0, by omega, fun i => by rw [show t0 + (t - t0) = t by omega]⟩
          · obtain ⟨r, hr, hr'⟩ := ih (t0 + (t - t1)) (by omega) (by omega)
            refine ⟨r, hr, fun i => ?_⟩
            rw [← hr' i, ← hpos, show t1 + (t - t1) = t by omega]
      let V : Finset (Fin N × Fin N) := ((Finset.range (t1 - t0)) ×ˢ Finset.univ).image
        (fun x : ℕ × Fin p.robots => pos p N N (c (t0 + x.1)) x.2)
      have hV : V.card < (Finset.univ : Finset (Fin N × Fin N)).card := by
        calc V.card ≤ ((Finset.range (t1 - t0)) ×ˢ (Finset.univ : Finset (Fin p.robots))).card :=
              Finset.card_image_le
          _ = (t1 - t0) * 2 := by simp [hr]
          _ < N := by omega
          _ ≤ N * N := Nat.le_mul_self N
          _ = _ := by simp
      obtain ⟨u, -, hu⟩ : ∃ u ∈ (Finset.univ : Finset (Fin N × Fin N)), u ∉ V := by
        by_contra hne
        push Not at hne
        have := Finset.card_le_card (fun u _ => hne u (Finset.mem_univ u) :
          (Finset.univ : Finset (Fin N × Fin N)) ⊆ V)
        omega
      refine ⟨wrPol p N, Or.inr ⟨u, t0, fun t ht i heq => hu ?_⟩⟩
      rw [← hc] at heq
      obtain ⟨r, hr, hr'⟩ := hcov t ht
      exact Finset.mem_image.2 ⟨(r, i), Finset.mem_product.2 ⟨Finset.mem_range.2 hr,
        Finset.mem_univ _⟩, by rw [← heq, hr' i]⟩
    · exfalso
      have hlin : ∀ n : ℕ, (lc b (pos p N N (c (t0 + n * (t1 - t0))) i0) : ℤ) =
          lc b (pos p N N (c t0) i0) + n * v := by
        intro n
        induction n with
        | zero => simp
        | succ n ih =>
          have h := (wrb_coords b v _ _ (hrel' (n * (t1 - t0)) i0).1).1
          rw [show t1 + n * (t1 - t0) = t0 + (n + 1) * (t1 - t0) by
            rw [Nat.add_mul]; omega] at h
          rw [h, ih]; push_cast; ring
      have h1 := hlin N
      have h2 := wrA_lt (!b) (pos p N N (c (t0 + N * (t1 - t0))) i0)
      have h3 := wrA_lt (!b) (pos p N N (c t0) i0)
      rw [← lc_eq_wrA] at h2 h3
      rcases lt_or_gt_of_ne hv with h | h <;> nlinarith
  · -- the band is left at round τ
    have hex : ∃ s, ¬ Band s := by push Not at hA; exact hA
    obtain ⟨τ, hτ0, hbef, hnb⟩ : ∃ τ, τ ≠ 0 ∧ (∀ s, s < τ → Band s) ∧ ¬ Band τ :=
      ⟨Nat.find hex, fun h => Nat.find_spec hex (h ▸ hB0), fun s hs => by
        have := Nat.find_min hex hs; push Not at this; exact this, Nat.find_spec hex⟩
    have hw6 : ∀ s, 0 < s → s ≤ τ → ∀ i, wrDist N b (pos p N N (c s) i) ≤ R + 6 := by
      intro s hs hsτ i
      obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
      have := (facts s' (hbef s' (by omega)) i).1
      have := step s' i
      omega
    have key : τ ≤ (wrb_T p R).card + 1 ∨
        (NearPair p N (c (τ)) ∧ ∃ i, wrDist N b (pos p N N (c (τ)) i) ≤ R) := by
      by_cases hle : τ ≤ (wrb_T p R).card + 1
      · exact Or.inl hle
      right
      obtain ⟨t0, t1, v, h01, h1S, hrel⟩ := per (fun s hs => hbef s (by omega))
      have hr := hrel (τ - t1) (fun s hs => ⟨hbef _ (by omega), hbef _ (by omega)⟩)
        (τ - t1) le_rfl
      rw [show t1 + (τ - t1) = τ by omega] at hr
      have hB := hbef (t0 + (τ - t1)) (by omega)
      obtain ⟨⟨i, j, hij, hm⟩, ⟨k, hk⟩, -⟩ := hB
      refine ⟨⟨i, j, hij, ?_⟩, k, ?_⟩
      · rw [(hr j).1, (hr i).1, isoV_sub, mNorm_isoV0]; exact hm
      · have := (wrb_coords b v _ _ (hr k).1).2
        unfold wrDist at hk ⊢
        omega
    by_cases hnp : NearPair p N (c (τ))
    · by_cases hic : InCorner p N Cs (c (τ))
      · exact Or.inr ⟨τ, by omega, hw6, Or.inl hic⟩
      · have hnw : ¬ ∃ i, wrDist N b (pos p N N (c (τ)) i) ≤ R :=
          fun h => hnb ⟨hnp, h, hic⟩
        rcases key with hτ | ⟨-, h⟩
        · refine Or.inr ⟨τ, by omega, hw6, Or.inr ⟨hτ, hnp, ?_, ?_⟩⟩
          · intro i; by_contra h; push Not at h; exact hnw ⟨i, h⟩
          · exact wrb_cross p N Cs _ b hnp hic
              (fun i => (hw6 _ (by omega) le_rfl i).trans (by omega))
        · exact absurd h hnw
    · left
      refine good_of_reach p N N d (wrPol p N) (τ) ?_
      rw [← hc]
      refine good_far p N N _ (by omega) (by omega) (by omega) (fun i j hij => ?_)
      by_contra h
      push Not at h
      exact hnp ⟨i, j, hij, by omega⟩

theorem wre_shift_off_grid {N : ℕ} (u v : Fin N × Fin N) (e : ℤ × ℤ) (he : mNorm e = 1) (k : ℤ)
    (hk : k ≠ 0) (h : gAx v = gAx u + ((N : ℤ) * k) • e) : False :=
  shift_off_grid_shared u v e he k hk h

theorem wre_step {col K : ℕ} (p : EgoProgram col K) (N : ℕ)
    (π : ℕ → Cfg p N N → Fin p.robots → GFrame) (c : Cfg p N N) (b' : Bool) (i : Fin p.robots)
    (s : ℕ) :
    wrA b' (pos p N N (polConf p N N π c (s + 1)) i) ≤
        wrA b' (pos p N N (polConf p N N π c s) i) + 1 ∧
      wrA b' (pos p N N (polConf p N N π c s) i) ≤
        wrA b' (pos p N N (polConf p N N π c (s + 1)) i) + 1 := by
  rw [polConf_succ_pos]
  rcases dest_cases p N N (polConf p N N π c s) i (π s (polConf p N N π c s) i) with h | h
  · rw [h]; omega
  · rw [wr_mNorm b'] at h
    omega

theorem wre_drift {col K : ℕ} (p : EgoProgram col K) (N : ℕ)
    (π : ℕ → Cfg p N N → Fin p.robots → GFrame) (c : Cfg p N N) (b' : Bool) (i : Fin p.robots)
    (s : ℕ) :
    wrA b' (pos p N N (polConf p N N π c s) i) ≤ wrA b' (pos p N N c i) + s ∧
      wrA b' (pos p N N c i) ≤ wrA b' (pos p N N (polConf p N N π c s) i) + s := by
  induction s with
  | zero => exact ⟨Nat.le_add_right _ _, Nat.le_add_right _ _⟩
  | succ s ih => have := wre_step p N π c b' i s; omega

theorem wre_lip (N : ℕ) (b : Bool) (u v : Fin N × Fin N) (d : ℕ) (h1 : wrA b u ≤ wrA b v + d)
    (h2 : wrA b v ≤ wrA b u + d) :
    wrDist N b u ≤ wrDist N b v + d ∧ wrDist N b v ≤ wrDist N b u + d := by
  have := wrA_lt b u; have := wrA_lt b v
  unfold wrDist; omega

theorem wre_deep_iff (N M : ℕ) (b : Bool) (u : Fin N × Fin N) :
    DeepIn N M u ↔ M ≤ wrDist N b u ∧ M ≤ wrDist N (!b) u := by
  have := u.1.isLt; have := u.2.isLt
  cases b <;> simp only [DeepIn, wrDist, wrA, Bool.not_false, Bool.not_true, Bool.false_eq_true,
    ite_true, ite_false] <;> omega

theorem wre_shift {N : ℕ} (b' : Bool) (u v : Fin N × Fin N) (z : ℤ) (e' : ℤ × ℤ)
    (h : gAx v - gAx u = z • e') :
    (wrA b' v : ℤ) - wrA b' u = z * (if b' then e'.2 else e'.1) := by
  cases b'
  · have := congrArg Prod.fst h; simpa [gAx, wrA] using this
  · have := congrArg Prod.snd h; simpa [gAx, wrA] using this

theorem wre_comp (e' : ℤ × ℤ) (he : mNorm e' = 1) (b : Bool) :
    (if b then e'.2 else e'.1) = 0 ∨ (if (!b) then e'.2 else e'.1) = 0 := by
  unfold mNorm at he
  cases b <;> simp <;> omega

theorem wre_wall (N R : ℕ) (b : Bool) (u v : Fin N × Fin N) (hu : wrDist N b u ≤ R)
    (hv : wrDist N b v ≤ R) (h1 : wrA b u ≤ wrA b v + 1) (h2 : wrA b v ≤ wrA b u + 1)
    (hN : 2 * R + 3 ≤ N) :
    (wrA b u ≤ R ∧ wrA b v ≤ R) ∨ (N ≤ wrA b u + R + 1 ∧ N ≤ wrA b v + R + 1) := by
  have := wrA_lt b u; have := wrA_lt b v
  unfold wrDist at hu hv; omega

theorem wre_corner {N : ℕ} (Cs : ℕ) (b : Bool) (u : Fin N × Fin N) (h1 : wrDist N b u ≤ Cs)
    (h2 : wrDist N (!b) u ≤ Cs) : NearX N Cs u ∧ NearY N Cs u := by
  have := u.1.isLt; have := u.2.isLt
  cases b <;> simp only [wrDist, wrA, NearX, NearY, Bool.not_false, Bool.not_true,
    Bool.false_eq_true, ite_true, ite_false] at h1 h2 ⊢ <;> omega

theorem wre_main {col K : ℕ} (p : EgoProgram col K) (hr : p.robots = 2) (M R Cs N : ℕ)
    (hMR : M ≤ R) (hCs : R + M + 7 ≤ Cs) (hN : 2 * Cs + 2 * R + 20 ≤ N) (b : Bool)
    (e : Cfg p N N) (hnear : NearPair p N e)
    (hband : ∀ i, R < wrDist N b (pos p N N e i) ∧ wrDist N b (pos p N N e i) ≤ R + 6)
    (hfar : ∀ i, Cs < wrDist N (!b) (pos p N N e i))
    (π : ℕ → Cfg p N N → Fin p.robots → GFrame) (t0 q : ℕ) (e' : ℤ × ℤ) (k : ℤ)
    (hq : 0 < q) (htq : t0 + q ≤ M) (he' : mNorm e' = 1) (hk : k ≠ 0)
    (hadj : ∀ r, r ≤ q → ∀ i j, i ≠ j →
      mNorm (gAx (pos p N N (polConf p N N π e (t0 + r)) j) -
        gAx (pos p N N (polConf p N N π e (t0 + r)) i)) = 1)
    (hline : ∀ r, r ≤ q → ∀ i j, ∃ z : ℤ,
      gAx (pos p N N (polConf p N N π e (t0 + r)) i) -
        gAx (pos p N N (polConf p N N π e t0) j) = z • e')
    (hper : ∀ n r, r < q →
      (∀ s, t0 ≤ s → s < t0 + n * q + r →
        ∀ i, DeepIn N 1 (pos p N N (polConf p N N π e s) i)) →
      ∀ i,
        gAx (pos p N N (polConf p N N π e (t0 + n * q + r)) i) =
          gAx (pos p N N (polConf p N N π e (t0 + r)) i) + ((n : ℤ) * k) • e') :
    ∃ t : ℕ,
      (InCorner p N Cs (polConf p N N π e t) ∧
          ∀ s, s ≤ t → ∀ i, wrDist N b (pos p N N (polConf p N N π e s) i) ≤ R + M + 6) ∨
        ∃ xf : ℕ, SymArr p N R (polConf p N N π e t) ∧
          (∀ i, lc b (pos p N N (polConf p N N π e t) i) = xf ∧
            wrDist N b (pos p N N (polConf p N N π e t) i) ≤ R) ∧
          (∀ s, s ≤ t → ∀ i j,
            lc b (pos p N N (polConf p N N π e s) i) ≤ lc b (pos p N N e j) + (M + 5) ∧
              lc b (pos p N N e j) ≤ lc b (pos p N N (polConf p N N π e s) i) + (M + 5)) ∧
          ∀ s, s ≤ t → ∀ i,
            wrDist N b (pos p N N (polConf p N N π e s) i) ≤ R + M + 6 ∨
              lc b (pos p N N (polConf p N N π e s) i) = xf := by
  classical
  let i0 : Fin p.robots := ⟨0, by omega⟩
  let j0 : Fin p.robots := ⟨1, by omega⟩
  have hij : i0 ≠ j0 := by
    intro h; have := congrArg Fin.val h; simp [i0, j0] at this
  have hall : ∀ i : Fin p.robots, i = i0 ∨ i = j0 := by
    intro i; obtain ⟨i, hi⟩ := i
    have : i = 0 ∨ i = 1 := by omega
    rcases this with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hlc5 : ∀ i j, wrA (!b) (pos p N N e i) ≤ wrA (!b) (pos p N N e j) + 5 := by
    obtain ⟨i', j', hne, h5⟩ := hnear
    rw [wr_mNorm b] at h5
    intro i j
    rcases hall i with rfl | rfl <;> rcases hall j with rfl | rfl <;>
      rcases hall i' with rfl | rfl <;> rcases hall j' with rfl | rfl <;>
      omega
  have hearly : ∀ s, s ≤ M → ∀ i,
      R + 1 ≤ wrDist N b (pos p N N (polConf p N N π e s) i) + M ∧
        wrDist N b (pos p N N (polConf p N N π e s) i) ≤ R + M + 6 ∧
        Cs + 1 ≤ wrDist N (!b) (pos p N N (polConf p N N π e s) i) + M := by
    intro s hs i
    have h1 := wre_drift p N π e b i s
    have h2 := wre_drift p N π e (!b) i s
    have l1 := wre_lip N b _ _ s h1.1 h1.2
    have l2 := wre_lip N (!b) _ _ s h2.1 h2.2
    have := hband i; have := hfar i
    omega
  have hfirst : ∀ Q : ℕ → Prop,
      (∀ s, (∃ i, ¬ DeepIn N 1 (pos p N N (polConf p N N π e s) i)) → Q s) →
      ∃ S, t0 ≤ S ∧ Q S ∧
        ∀ s', t0 ≤ s' → s' < S → ∀ i, DeepIn N 1 (pos p N N (polConf p N N π e s') i) := by
    intro Q hQ
    have hex : ∃ s, t0 ≤ s ∧ Q s := by
      by_contra hno
      push Not at hno
      have hall' : ∀ s, t0 ≤ s → s < t0 + N * q + 0 →
          ∀ i, DeepIn N 1 (pos p N N (polConf p N N π e s) i) := by
        intro s hs _ i
        by_contra hd
        exact hno s hs (hQ s ⟨i, hd⟩)
      exact wre_shift_off_grid _ _ e' he' k hk (hper N 0 hq hall' i0)
    refine ⟨Nat.find hex, (Nat.find_spec hex).1, (Nat.find_spec hex).2, ?_⟩
    intro s' h0 h1 i
    by_contra hd
    exact Nat.find_min hex h1 ⟨h0, hQ s' ⟨i, hd⟩⟩
  have hform : ∀ S, (∀ s', t0 ≤ s' → s' < S →
        ∀ i, DeepIn N 1 (pos p N N (polConf p N N π e s') i)) →
      ∀ s, t0 ≤ s → s ≤ S → ∃ r : ℕ, ∃ z : ℤ, r < q ∧ ∀ i,
        gAx (pos p N N (polConf p N N π e s) i) =
          gAx (pos p N N (polConf p N N π e (t0 + r)) i) + z • e' := by
    intro S hS s h0 h1
    obtain ⟨n, r, hr, hsd⟩ : ∃ n r, r < q ∧ s = t0 + n * q + r := by
      refine ⟨(s - t0) / q, (s - t0) % q, Nat.mod_lt _ hq, ?_⟩
      have := Nat.div_add_mod (s - t0) q
      rw [mul_comm] at this
      omega
    refine ⟨r, (n : ℤ) * k, hr, fun i => ?_⟩
    rw [hsd]
    exact hper n r hr (fun s' a1 a2 => hS s' a1 (by omega)) i
  have hadjS : ∀ S, (∀ s', t0 ≤ s' → s' < S →
        ∀ i, DeepIn N 1 (pos p N N (polConf p N N π e s') i)) →
      ∀ s, t0 ≤ s → s ≤ S → ∀ i j, i ≠ j →
        mNorm (gAx (pos p N N (polConf p N N π e s) j) -
          gAx (pos p N N (polConf p N N π e s) i)) = 1 := by
    intro S hS s h0 h1 i j hne
    obtain ⟨r, z, hr, hz⟩ := hform S hS s h0 h1
    rw [hz i, hz j, add_sub_add_right_eq_sub]
    exact hadj r hr.le i j hne
  rcases wre_comp e' he' b with hc | hc
  · -- the glider moves parallel to the walls of orientation `b`
    obtain ⟨S, hS0, hQ, hS⟩ := hfirst (fun s => ∃ i,
        ¬ DeepIn N 1 (pos p N N (polConf p N N π e s) i) ∨
          wrDist N (!b) (pos p N N (polConf p N N π e s) i) ≤ Cs)
      (fun s ⟨i, hi⟩ => ⟨i, Or.inl hi⟩)
    have hbd : ∀ s, s ≤ S → ∀ i,
        R + 1 ≤ wrDist N b (pos p N N (polConf p N N π e s) i) + M ∧
          wrDist N b (pos p N N (polConf p N N π e s) i) ≤ R + M + 6 := by
      intro s hs i
      by_cases h0 : t0 ≤ s
      · obtain ⟨r, z, hr, hz⟩ := hform S hS s h0 hs
        have hw := wre_shift b _ _ z e' (sub_eq_iff_eq_add'.mpr (hz i))
        rw [hc, mul_zero] at hw
        have hw' : wrA b (pos p N N (polConf p N N π e s) i) =
            wrA b (pos p N N (polConf p N N π e (t0 + r)) i) := by omega
        have hd : wrDist N b (pos p N N (polConf p N N π e s) i) =
            wrDist N b (pos p N N (polConf p N N π e (t0 + r)) i) := by
          unfold wrDist; rw [hw']
        have := hearly (t0 + r) (by omega) i
        rw [hd]; exact ⟨this.1, this.2.1⟩
      · have := hearly s (by omega) i; exact ⟨this.1, this.2.1⟩
    obtain ⟨i, hi⟩ := hQ
    have hb := hbd S le_rfl i
    have hi' : wrDist N (!b) (pos p N N (polConf p N N π e S) i) ≤ Cs := by
      rcases hi with hi | hi
      · rw [wre_deep_iff N 1 b] at hi; omega
      · exact hi
    refine ⟨S, Or.inl ⟨⟨?_, i, wre_corner Cs b _ (by omega) hi'⟩, fun s hs i => (hbd s hs i).2⟩⟩
    exact ⟨i0, j0, hij, by rw [hadjS S hS S hS0 le_rfl i0 j0 hij]; norm_num⟩
  · -- the glider moves perpendicular to the walls of orientation `b`
    obtain ⟨xf, hxf⟩ : ∃ xf, xf = wrA (!b) (pos p N N (polConf p N N π e t0) j0) := ⟨_, rfl⟩
    have hon : ∀ S, (∀ s', t0 ≤ s' → s' < S →
          ∀ i, DeepIn N 1 (pos p N N (polConf p N N π e s') i)) →
        ∀ s, t0 ≤ s → s ≤ S → ∀ i, wrA (!b) (pos p N N (polConf p N N π e s) i) = xf := by
      intro S hS s h0 h1 i
      obtain ⟨r, z, hr, hz⟩ := hform S hS s h0 h1
      obtain ⟨z', hz'⟩ := hline r hr.le i j0
      have hw := wre_shift (!b) _ _ z e' (sub_eq_iff_eq_add'.mpr (hz i))
      have hw2 := wre_shift (!b) _ _ z' e' hz'
      rw [hc, mul_zero] at hw hw2
      omega
    have hxd : ∀ u : Fin N × Fin N, wrA (!b) u = xf → Cs + 1 ≤ wrDist N (!b) u + M := by
      intro u hu
      have := (hearly t0 (by omega) j0).2.2
      unfold wrDist at this ⊢
      rw [hu, hxf]; exact this
    obtain ⟨S, hS0, hQ, hS⟩ := hfirst (fun s =>
        (∃ i, ¬ DeepIn N 1 (pos p N N (polConf p N N π e s) i)) ∨
          ∀ i, wrDist N b (pos p N N (polConf p N N π e s) i) ≤ R)
      (fun s h => Or.inl h)
    have hl : ∀ i, wrA (!b) (pos p N N (polConf p N N π e S) i) = xf := hon S hS S hS0 le_rfl
    have hab : ∀ i j, i ≠ j →
        wrA b (pos p N N (polConf p N N π e S) i) ≤
          wrA b (pos p N N (polConf p N N π e S) j) + 1 := by
      intro i j hne
      have ha := hadjS S hS S hS0 le_rfl i j hne
      rw [wr_mNorm b, hl i, hl j] at ha
      omega
    have hallR : ∀ i, wrDist N b (pos p N N (polConf p N N π e S) i) ≤ R := by
      rcases hQ with ⟨i, hi⟩ | h
      · rw [wre_deep_iff N 1 b] at hi
        have hxi := hxd _ (hl i)
        have hbi : wrDist N b (pos p N N (polConf p N N π e S) i) = 0 := by omega
        intro j
        by_cases hji : j = i
        · subst hji; omega
        · have a1 := hab i j (Ne.symm hji)
          have a2 := hab j i hji
          have := wrA_lt b (pos p N N (polConf p N N π e S) i)
          have := wrA_lt b (pos p N N (polConf p N N π e S) j)
          unfold wrDist at hbi ⊢
          omega
      · exact h
    have hsym : SymArr p N R (polConf p N N π e S) := by
      refine ⟨fun i j hne => hadjS S hS S hS0 le_rfl i j hne, ?_⟩
      have hw := wre_wall N R b _ _ (hallR i0) (hallR j0) (hab i0 j0 hij) (hab j0 i0 hij.symm)
        (by omega)
      cases b
      · right
        refine ⟨fun i j => Fin.ext ?_, ?_⟩
        · have a := hl i; have c := hl j
          simp only [wrA, Bool.not_false, ite_true] at a c; omega
        · rcases hw with ⟨w1, w2⟩ | ⟨w1, w2⟩
          · left; intro i; rcases hall i with rfl | rfl
            · exact w1
            · exact w2
          · right; intro i; rcases hall i with rfl | rfl
            · exact w1
            · exact w2
      · left
        refine ⟨fun i j => Fin.ext ?_, ?_⟩
        · have a := hl i; have c := hl j
          simp only [wrA, Bool.not_true, Bool.false_eq_true, ite_false] at a c; omega
        · rcases hw with ⟨w1, w2⟩ | ⟨w1, w2⟩
          · left; intro i; rcases hall i with rfl | rfl
            · exact w1
            · exact w2
          · right; intro i; rcases hall i with rfl | rfl
            · exact w1
            · exact w2
    refine ⟨S, Or.inr ⟨xf, hsym, fun i => ⟨by rw [lc_eq_wrA]; exact hl i, hallR i⟩, ?_, ?_⟩⟩
    · intro s hs i j
      simp only [lc_eq_wrA]
      have h5a := hlc5 i j; have h5b := hlc5 j i
      have h5c := hlc5 j0 j; have h5d := hlc5 j j0
      by_cases h0 : t0 ≤ s
      · have := hon S hS s h0 hs i
        have d := wre_drift p N π e (!b) j0 t0
        omega
      · have d := wre_drift p N π e (!b) i s
        omega
    · intro s hs i
      by_cases h0 : t0 ≤ s
      · right; rw [lc_eq_wrA]; exact hon S hS s h0 hs i
      · left; exact (hearly s (by omega) i).2.1

/-- **(B) The exit**: from just outside the band, `interior_glider`'s glider reaches a corner box
or a symmetric arrival. -/
theorem wr_exit (alg : model_grid_fsync_perpetual.Algo) (h2 : alg.1.team = 2) :
    ∃ M : ℕ, ∀ R, M ≤ R → ∀ Cs, R + M + 7 ≤ Cs → ∀ N, 2 * Cs + 2 * R + 20 ≤ N →
      ∀ (b : Bool) (e : Cfg alg.1.program N N),
        NearPair alg.1.program N e →
        (∀ i, R < wrDist N b (pos alg.1.program N N e i) ∧
          wrDist N b (pos alg.1.program N N e i) ≤ R + 6) →
        (∀ i, Cs < wrDist N (!b) (pos alg.1.program N N e i)) →
        Good alg.1.program N N e ∨
          ∃ (π : ℕ → Cfg alg.1.program N N → Fin alg.1.program.robots → GFrame) (t : ℕ),
            (InCorner alg.1.program N Cs (polConf alg.1.program N N π e t) ∧
                ∀ s, s ≤ t → ∀ i,
                  wrDist N b (pos alg.1.program N N (polConf alg.1.program N N π e s) i) ≤
                    R + M + 6) ∨
              ∃ xf : ℕ, SymArr alg.1.program N R (polConf alg.1.program N N π e t) ∧
                (∀ i, lc b (pos alg.1.program N N (polConf alg.1.program N N π e t) i) = xf ∧
                  wrDist N b (pos alg.1.program N N (polConf alg.1.program N N π e t) i) ≤ R) ∧
                (∀ s, s ≤ t → ∀ i j,
                  lc b (pos alg.1.program N N (polConf alg.1.program N N π e s) i) ≤
                      lc b (pos alg.1.program N N e j) + (M + 5) ∧
                    lc b (pos alg.1.program N N e j) ≤
                      lc b (pos alg.1.program N N (polConf alg.1.program N N π e s) i) + (M + 5)) ∧
                ∀ s, s ≤ t → ∀ i,
                  wrDist N b (pos alg.1.program N N (polConf alg.1.program N N π e s) i) ≤
                      R + M + 6 ∨
                    lc b (pos alg.1.program N N (polConf alg.1.program N N π e s) i) = xf := by
  classical
  obtain ⟨M, hM2, hG⟩ := interior_glider alg h2
  refine ⟨M, fun R hMR Cs hCs N hN b e hnear hband hfar => ?_⟩
  have hdeep : ∀ i, DeepIn N M (pos alg.1.program N N e i) := fun i =>
    (wre_deep_iff N M b _).2 ⟨by have := (hband i).1; omega, by have := hfar i; omega⟩
  rcases hG N e hdeep hnear with hgood | ⟨π, t0, q, e', k, hq, htq, he', hk, hadj, hline, hper⟩
  · exact Or.inl hgood
  · exact Or.inr ⟨π, wre_main alg.1.program h2 M R Cs N hMR hCs hN b e hnear hband hfar π t0 q
      e' k hq htq he' hk hadj hline (fun n r hr h i => (hper n r hr h i).1)⟩

/-- A robot moves its coordinate along the walls by at most one per round. -/
theorem wr_lc_step {col K : ℕ} (p : EgoProgram col K) (N : ℕ)
    (π : ℕ → Cfg p N N → Fin p.robots → GFrame) (d : Cfg p N N) (b : Bool) (i : Fin p.robots) :
    ∀ s, lc b (pos p N N (polConf p N N π d s) i) ≤ lc b (pos p N N d i) + s ∧
      lc b (pos p N N d i) ≤ lc b (pos p N N (polConf p N N π d s) i) + s := by
  intro s
  induction s with
  | zero => exact ⟨le_refl _, le_refl _⟩
  | succ s ih =>
    have hstep : lc b (pos p N N (polConf p N N π d (s + 1)) i) ≤
          lc b (pos p N N (polConf p N N π d s) i) + 1 ∧
        lc b (pos p N N (polConf p N N π d s) i) ≤
          lc b (pos p N N (polConf p N N π d (s + 1)) i) + 1 := by
      rw [polConf_succ_pos]
      rcases dest_cases p N N (polConf p N N π d s) i (π s (polConf p N N π d s) i) with h | h
      · rw [h]; omega
      · rw [wr_mNorm (!b)] at h
        rw [lc_eq_wrA, lc_eq_wrA]
        omega
    omega

/-- Two robots of a near pair are within `5` along the walls. -/
theorem wr_lc_near {col K : ℕ} (p : EgoProgram col K) (hr : p.robots = 2) (N : ℕ)
    (c : Cfg p N N) (h : NearPair p N c) (b : Bool) (i j : Fin p.robots) :
    lc b (pos p N N c i) ≤ lc b (pos p N N c j) + 5 := by
  by_cases hij : i = j
  · subst hij; omega
  obtain ⟨i', j', hne, hm⟩ := h
  have hm' : mNorm (gAx (pos p N N c j) - gAx (pos p N N c i)) ≤ 5 := by
    have hv : i.val ≠ j.val := fun e => hij (Fin.ext e)
    have hv' : i'.val ≠ j'.val := fun e => hne (Fin.ext e)
    have := i.isLt; have := j.isLt; have := i'.isLt; have := j'.isLt
    have hcase : (i = i' ∧ j = j') ∨ (i = j' ∧ j = i') := by
      by_cases h2 : i.val = i'.val
      · left; exact ⟨Fin.ext h2, Fin.ext (by omega)⟩
      · right; exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
    rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hm
    · rw [mNorm_sub_comm]; exact hm
  rw [wr_mNorm (!b)] at hm'
  rw [lc_eq_wrA, lc_eq_wrA]
  omega

/-- **The wall run.**  For every large enough band `R` there is a drift bound `D ≥ R` such that for
every corner-box size `Cs ≥ D` and every large enough `N`: from robots near each other, one within
`R` of a wall of orientation `b`, outside the corner boxes, the adversary wins, or has a run of
positive length `t` that ends in a corner box with all robots within `R + D` of a wall of
orientation `b` in rounds `1, …, t`, or ends at a symmetric arrival on the line `lc b = xf`, all
robots within `R` of a wall of orientation `b`, every robot within `D` along the wall from every
starting robot in rounds `0, …, t`, and every robot within `R + D` of such a wall or on the line in
rounds `1, …, t`. -/
theorem wallRun (alg : model_grid_fsync_perpetual.Algo) (h2 : alg.1.team = 2) :
    ∃ R0, ∀ R, R0 ≤ R → ∃ D, R ≤ D ∧ ∀ Cs, D ≤ Cs → ∃ N0, ∀ N, N0 ≤ N →
      ∀ (b : Bool) (d : Cfg alg.1.program N N),
        NearPair alg.1.program N d → (∃ i, NearW N R b (pos alg.1.program N N d i)) →
        ¬ InCorner alg.1.program N Cs d →
        Good alg.1.program N N d ∨
          ∃ (π : ℕ → Cfg alg.1.program N N → Fin alg.1.program.robots → GFrame) (t : ℕ), 0 < t ∧
            ((InCorner alg.1.program N Cs (polConf alg.1.program N N π d t) ∧
                ∀ s, 0 < s → s ≤ t → ∀ i,
                  NearW N (R + D) b (pos alg.1.program N N (polConf alg.1.program N N π d s) i)) ∨
              ∃ xf : ℕ, SymArr alg.1.program N R (polConf alg.1.program N N π d t) ∧
                (∀ i, lc b (pos alg.1.program N N (polConf alg.1.program N N π d t) i) = xf ∧
                  NearW N R b (pos alg.1.program N N (polConf alg.1.program N N π d t) i)) ∧
                (∀ s, s ≤ t → ∀ i j,
                  lc b (pos alg.1.program N N (polConf alg.1.program N N π d s) i) ≤
                      lc b (pos alg.1.program N N d j) + D ∧
                    lc b (pos alg.1.program N N d j) ≤
                      lc b (pos alg.1.program N N (polConf alg.1.program N N π d s) i) + D) ∧
                ∀ s, 0 < s → s ≤ t → ∀ i,
                  NearW N (R + D) b (pos alg.1.program N N (polConf alg.1.program N N π d s) i) ∨
                    lc b (pos alg.1.program N N (polConf alg.1.program N N π d s) i) = xf) := by
  classical
  have hr : alg.1.program.robots = 2 := h2
  obtain ⟨M, hB⟩ := wr_exit alg h2
  refine ⟨M, fun R hR => ?_⟩
  obtain ⟨S, hA⟩ := wr_band alg.1.program hr R
  refine ⟨R + S + M + 20, by omega, fun Cs hCs =>
    ⟨2 * Cs + 2 * S + 2 * R + 40, fun N hN b d hnear hW hnc => ?_⟩⟩
  have hW' : ∃ i, wrDist N b (pos alg.1.program N N d i) ≤ R :=
    hW.imp (fun i h => (nearW_iff_wrDist N R b _).1 h)
  rcases hA Cs N (by omega) (by omega) b d hnear hW' hnc with
    hg | ⟨τ, hτ, hband, hcorner | ⟨hτS, hnear', hfar, hperp⟩⟩
  · exact Or.inl hg
  · refine Or.inr ⟨wrPol alg.1.program N, τ, hτ, Or.inl ⟨hcorner, fun s hs hst i => ?_⟩⟩
    rw [nearW_iff_wrDist]
    have := hband s hs hst i
    omega
  · rcases hB R hR Cs (by omega) N (by omega) b (polConf alg.1.program N N (wrPol alg.1.program N) d τ)
      hnear' (fun i => ⟨hfar i, hband τ hτ le_rfl i⟩) hperp with
      hg | ⟨π, t, hc | ⟨xf, hsym, hline, hdrift, hmid⟩⟩
    · exact Or.inl (good_of_reach alg.1.program N N d (wrPol alg.1.program N) τ hg)
    · refine Or.inr ⟨concatPol alg.1.program N N (wrPol alg.1.program N) π τ, τ + t, by omega,
        Or.inl ⟨?_, ?_⟩⟩
      · rw [polConf_concat_add]
        exact hc.1
      · intro s hs hst i
        rw [nearW_iff_wrDist]
        by_cases h : s ≤ τ
        · rw [polConf_concat_le _ _ _ _ _ _ _ s h]
          have := hband s hs h i
          omega
        · obtain ⟨u, rfl⟩ : ∃ u, s = τ + u := ⟨s - τ, by omega⟩
          rw [polConf_concat_add]
          have := hc.2 u (by omega) i
          omega
    · refine Or.inr ⟨concatPol alg.1.program N N (wrPol alg.1.program N) π τ, τ + t, by omega,
        Or.inr ⟨xf, ?_, ?_, ?_, ?_⟩⟩
      · rw [polConf_concat_add]
        exact hsym
      · intro i
        rw [polConf_concat_add, nearW_iff_wrDist]
        exact hline i
      · intro s hst i j
        by_cases h : s ≤ τ
        · rw [polConf_concat_le _ _ _ _ _ _ _ s h]
          have h1 := wr_lc_step alg.1.program N (wrPol alg.1.program N) d b i s
          have h2 := wr_lc_near alg.1.program hr N d hnear b i j
          have h3 := wr_lc_near alg.1.program hr N d hnear b j i
          constructor <;> omega
        · obtain ⟨u, rfl⟩ : ∃ u, s = τ + u := ⟨s - τ, by omega⟩
          rw [polConf_concat_add]
          have h1 := hdrift u (by omega) i j
          have h2 := wr_lc_step alg.1.program N (wrPol alg.1.program N) d b j τ
          constructor <;> omega
      · intro s hs hst i
        by_cases h : s ≤ τ
        · left
          rw [polConf_concat_le _ _ _ _ _ _ _ s h, nearW_iff_wrDist]
          have := hband s hs h i
          omega
        · obtain ⟨u, rfl⟩ : ∃ u, s = τ + u := ⟨s - τ, by omega⟩
          rw [polConf_concat_add]
          rcases hmid u (by omega) i with h1 | h1
          · left
            rw [nearW_iff_wrDist]
            omega
          · exact Or.inr h1


end MobilityMatters.Survey.ExplorationLuminous.GridRauchLower

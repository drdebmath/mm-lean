module

public import MobilityMatters.Survey.UniformCircleFormation.Rows.OpaqueLightsFsync.Solver.CV.Clocked

@[expose] public section

/-!
# UCF opaque lights FSYNC, CV phase (hub task #1886 split): the clocked program and its runs

Stub. The team-free program of a clocked algorithm (colour = round clock x colour of the algorithm,
then `d`; `e` reserved) and the bridge: every admitted run of the program, overridden on views of
colour `d`/`e`, shows no `d`/`e` before round `T`, all `d` at `T`, and its positions at `T` are those
of a clocked run from the start.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.OpaqueLightsFsync.Solver.CV

open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models

/-- Size of the palette of the team-free program of a clocked algorithm `A`: `T * c + 2`, i.e. one colour for each pair (round `t < T`, colour `l` of `A`) plus the two reserved colours `d` and `e`. -/
def ClockedAlgo.nc (A : ClockedAlgo) : ℕ := A.T * A.c + 2

/-- The reserved colour `d` of the program, the palette index `T * c`. All robots show it from round `T` on; it is never an encoding of a pair (round `t < T`, colour of `A`). -/
def ClockedAlgo.dLight (A : ClockedAlgo) : Fin A.nc := ⟨A.T * A.c, by unfold ClockedAlgo.nc; omega⟩

/-- The reserved colour `e` of the program, the palette index `T * c + 1`. It is never produced by `ClockedAlgo.enc` for a round below `T` and is left free for later phases. -/
def ClockedAlgo.eLight (A : ClockedAlgo) : Fin A.nc :=
  ⟨A.T * A.c + 1, by unfold ClockedAlgo.nc; omega⟩

/-- Encodes the clocked colour `l` of `A` at round `t` as the palette index `(t * c + l) mod nc`. For `t < T` the index is exactly `t * c + l`, hence below `T * c` and different from `d` and `e`. -/
def ClockedAlgo.enc (A : ClockedAlgo) (t : ℕ) (l : Fin A.c) : Fin A.nc :=
  ⟨(t * A.c + l.val) % A.nc, Nat.mod_lt _ (by unfold ClockedAlgo.nc; omega)⟩

/-- Decodes a palette index back to a colour of `A` by taking it modulo `c`. For `t < T` it is a left inverse of `ClockedAlgo.enc t`; on `d` and `e` it returns some arbitrary colour of `A`. -/
def ClockedAlgo.dec (A : ClockedAlgo) (l : Fin A.nc) : Fin A.c :=
  ⟨l.val % A.c, Nat.mod_lt _ (lt_of_le_of_lt (Nat.zero_le _) A.init.isLt)⟩

def ClockedAlgo.startLight (A : ClockedAlgo) : Fin A.nc :=
  if 0 < A.T then A.enc 0 A.init else A.dLight

noncomputable def ClockedAlgo.cvCompute (A : ClockedAlgo) (v : CView A.nc) :
    (ℕ → Bool) × Fin A.nc × P :=
  match v.ownLight with
  | some l =>
    if l.val < A.T * A.c then
      ((fun _ => false),
        (if l.val / A.c + 1 < A.T then
          A.enc (l.val / A.c + 1) (A.step (l.val / A.c) (v.mapColour A.dec)).2
        else A.dLight),
        (A.step (l.val / A.c) (v.mapColour A.dec)).1)
    else ((fun _ => false), l, v.own)
  | none => ((fun _ => false), A.dLight, v.own)

noncomputable def ClockedAlgo.program (A : ClockedAlgo) :
    PlaneUniformProgram axes_opaque_lights_fsync where
  c := A.nc
  init := (fun _ => false : ℕ → Bool)
  initLight := A.startLight
  compute := fun _ v => A.cvCompute (show CView A.nc from v)

/-- The colour `d` of the program: every robot shows it at round `T`, and nobody before. -/
def ClockedAlgo.d (A : ClockedAlgo) : Fin A.program.c := A.dLight

/-- The colour `e` of the program: nobody shows it before round `T`. -/
def ClockedAlgo.e (A : ClockedAlgo) : Fin A.program.c := A.eLight

theorem d_ne_e (A : ClockedAlgo) : A.d ≠ A.e := by
  intro h
  have := congrArg Fin.val h
  simp [ClockedAlgo.d, ClockedAlgo.e, ClockedAlgo.dLight, ClockedAlgo.eLight] at this

private theorem cv_enc_bound (A : ClockedAlgo) {t : ℕ} (ht : t < A.T) (l : Fin A.c) :
    t * A.c + l.val < A.T * A.c := by
  calc
    t * A.c + l.val < t * A.c + A.c := Nat.add_lt_add_left l.isLt _
    _ = (t + 1) * A.c := by rw [Nat.add_mul, Nat.one_mul]
    _ ≤ A.T * A.c := Nat.mul_le_mul_right _ ht

private theorem cv_enc_val (A : ClockedAlgo) {t : ℕ} (ht : t < A.T) (l : Fin A.c) :
    (A.enc t l).val = t * A.c + l.val :=
  Nat.mod_eq_of_lt (lt_trans (cv_enc_bound A ht l) (Nat.lt_add_of_pos_right (by decide)))

private theorem cv_enc_reserved (A : ClockedAlgo) {t : ℕ} (ht : t < A.T) (l : Fin A.c) :
    A.enc t l ≠ A.d ∧ A.enc t l ≠ A.e := by
  have hv := cv_enc_val A ht l
  have hb := cv_enc_bound A ht l
  constructor
  · intro h
    have h' : (A.enc t l).val = A.T * A.c := congrArg Fin.val h
    omega
  · intro h
    have h' : (A.enc t l).val = A.T * A.c + 1 := congrArg Fin.val h
    omega

private theorem cv_dec_enc (A : ClockedAlgo) {t : ℕ} (ht : t < A.T) (l : Fin A.c) :
    A.dec (A.enc t l) = l := by
  apply Fin.ext
  change (A.enc t l).val % A.c = l.val
  rw [cv_enc_val A ht, Nat.mul_add_mod_of_lt l.isLt]

private theorem cv_compute_enc (A : ClockedAlgo) {t : ℕ} (ht : t < A.T)
    (l : Fin A.c) (v : CView A.nc) (hv : v.ownLight = some (A.enc t l)) :
    A.cvCompute v = ((fun _ => false),
      (if t + 1 < A.T then A.enc (t + 1) (A.step t (v.mapColour A.dec)).2 else A.dLight),
      (A.step t (v.mapColour A.dec)).1) := by
  have hc : 0 < A.c := lt_of_le_of_lt (Nat.zero_le _) A.init.isLt
  have htime : (A.enc t l).val / A.c = t := by
    rw [cv_enc_val A ht, Nat.mul_comm t A.c, Nat.mul_add_div hc,
      Nat.div_eq_of_lt l.isLt, Nat.add_zero]
  have henc : (A.enc t l).val < A.T * A.c :=
    (cv_enc_val A ht l).symm ▸ cv_enc_bound A ht l
  simp only [ClockedAlgo.cvCompute, hv, ite_eq_left henc, htime]

theorem program_run (A : ClockedAlgo)
    (g : Multiset P →
      planeView (axes_opaque_lights_fsync.multiplicity.level)
        (axes_opaque_lights_fsync.memory.access) A.program.c 0 →
      planeState axes_opaque_lights_fsync.memory ×
        planeLight axes_opaque_lights_fsync.memory.access A.program.c × P)
    (k : ℕ) (w : PlaneInstance k)
    (e' : PlaneRun axes_opaque_lights_fsync
      ((PlaneUniformProgram.run
        ({ A.program with
            compute := fun F v =>
              if (show LightView Common.Multiplicity.none (Fin A.program.c) 0 from v).ownLight =
                    some A.d ∨
                  (show LightView Common.Multiplicity.none (Fin A.program.c) 0 from v).ownLight =
                    some A.e
              then g F v else A.program.compute F v } : PlaneUniformProgram axes_opaque_lights_fsync)
        k).at w.pattern))
    (hadm : Compose.Admitted (parts_opaque_lights_fsync.readings axes_opaque_lights_fsync
        goal_opaque_lights_fsync) _ rfl w e') :
    (∀ t < A.T, ∀ i, (e'.conf t i).1.2 ≠ A.d ∧ (e'.conf t i).1.2 ≠ A.e) ∧
    (∀ i, (e'.conf A.T i).1.2 = A.d) ∧
    ∃ r : ClockedRun A k, (∀ i, r.conf 0 i = (w.start i, A.init)) ∧
      ∀ i, (r.conf A.T i).1 = (show P from (e'.conf A.T i).1.1) := by
  have hs : Schedule.IsFSync e'.sched := hadm.2.1
  have hf : Common.NoFaults e' := hadm.2.2.2
  let cfg (t : ℕ) (i : Fin k) : P × Fin A.nc := (e'.conf t i).1
  let frames (t : ℕ) (i : Fin k) : Frame := (e'.adv t).frames i
  let v (t : ℕ) (i : Fin k) : CView A.nc := viewOf (frames t i) (cfg t) i
  -- Match the palette index of the override used by the team-free program.
  let tagged (t : ℕ) (i : Fin k) : CView A.program.c := v t i
  let out (t : ℕ) (i : Fin k) :=
    if (tagged t i).ownLight = some A.d ∨ (tagged t i).ownLight = some A.e then
      g w.pattern (tagged t i)
    else A.program.compute w.pattern (tagged t i)
  have hstep (t : ℕ) (i : Fin k) :
      cfg (t + 1) i = ((frames t i).toGlobal (out t i).2.2, (out t i).2.1) := by
    classical
    have hi : i ∈ e'.sched t := hs t ▸ Set.mem_univ i
    have h := hf t i
    unfold Common.RelaxedExecution.FollowsStep Common.step at h
    rw [ite_eq_left hi] at h
    change e'.conf (t + 1) i =
      (((frames t i).toGlobal (out t i).2.2, (out t i).2.1), (out t i).1) at h
    exact congrArg Prod.fst h
  -- Replay the frames while keeping the clocked colour, including at the handoff.
  let advance (t : ℕ) (x : Fin k → P × Fin A.c) (i : Fin k) : P × Fin A.c :=
    let a := A.step t (viewOf (frames t i) x i)
    ((frames t i).toGlobal a.1, a.2)
  let r : ClockedRun A k :=
    { conf := Nat.rec (fun i => (w.start i, A.init)) advance
      frames := frames
      follows := fun _ _ _ => rfl }
  have hstart (i : Fin k) : cfg 0 i = (w.start i, A.startLight) := by
    exact congrArg (fun x => (x i).1) hadm.1
  have hcfg (t : ℕ) (ht : t ≤ A.T) :
      cfg t = fun i => ((r.conf t i).1,
        if t < A.T then A.enc t (r.conf t i).2 else A.dLight) := by
    induction t with
    | zero =>
      funext i
      exact hstart i
    | succ t ih =>
      have hlt : t < A.T := ht
      have hcur : cfg t = fun i => ((r.conf t i).1, A.enc t (r.conf t i).2) := by
        simpa only [ite_eq_left hlt] using ih (Nat.le_of_lt hlt)
      funext i
      have hv : (v t i).ownLight = some (A.enc t (r.conf t i).2) := by
        change some (cfg t i).2 = _
        rw [hcur]
      have hvmap : (v t i).mapColour A.dec = viewOf (frames t i) (r.conf t) i := by
        dsimp only [v]
        rw [hcur, viewOf_mapColour]
        simp only [cv_dec_enc A hlt, Prod.eta]
      obtain ⟨hd, he⟩ := cv_enc_reserved A hlt (r.conf t i).2
      have hguard : ¬ ((tagged t i).ownLight = some A.d ∨ (tagged t i).ownLight = some A.e) := by
        rintro (h | h)
        · exact hd (Option.some.inj (hv.symm.trans h))
        · exact he (Option.some.inj (hv.symm.trans h))
      have hout : out t i = ((fun _ => false),
          (if t + 1 < A.T then A.enc (t + 1)
            (A.step t (viewOf (frames t i) (r.conf t) i)).2 else A.dLight),
          (A.step t (viewOf (frames t i) (r.conf t) i)).1) := by
        dsimp only [out]
        rw [ite_eq_right hguard]
        change A.cvCompute (v t i) = _
        rw [cv_compute_enc A hlt _ _ hv, hvmap]
      rw [hstep, hout]
      rfl
  refine ⟨?_, ?_, r, fun _ => rfl, ?_⟩
  · intro t ht i
    have hcolour := congrArg (fun x => (x i).2) (hcfg t (Nat.le_of_lt ht))
    change (e'.conf t i).1.2 = (if t < A.T then A.enc t (r.conf t i).2 else A.dLight)
      at hcolour
    rw [hcolour, ite_eq_left ht]
    exact cv_enc_reserved A ht _
  · intro i
    change (cfg A.T i).2 = A.dLight
    have hcolour := congrArg (fun x => (x i).2) (hcfg A.T le_rfl)
    simpa only [lt_irrefl, ite_false] using hcolour
  · intro i
    exact (congrArg (fun x => (x i).1) (hcfg A.T le_rfl)).symm

end MobilityMatters.Survey.UniformCircleFormation.OpaqueLightsFsync.Solver.CV

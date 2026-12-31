module

public import MobilityMatters.Survey.BroadcastAgents.HoleProgram
public import MobilityMatters.Survey.BroadcastAgents.Models.DynamicHypercube

@[expose] public section

/-!
# The hypercube lower bound: fewer than `n/2` agents fail from a separated start

[Das2026Broadcast], Theorem 6.4: on `Q_j`, if the source agent stands in one half of the
hypercube (along some coordinate `i0`) and every ignorant agent in the other half, fewer than
`n/2` agents (their `n/2 - 1` ignorant agents) cannot broadcast.

The adversary (`cubeAdv`) keeps open every edge inside the two halves and one edge `x — y`
between them, with `x` and `y` both holes.  The two halves are connected subcubes
(`half_reach`), so the snapshot is connected (`cutCube_connected`).  No agent stands on `x` or
`y`, so no agent changes half, and the source agent never shares a node with an ignorant agent
(`cube_inv_next`).  The edge exists while fewer than `n/2` agents stand on the graph: the half
of the ignorant agents has `n/2` nodes and at least two holes, and at most one of their partners
is the source agent's node (`cube_good_pair`).

The source's statement is for the adversary's placement only; the generated row asks for every
start, which this file does not prove.
-/

namespace MobilityMatters.Survey.BroadcastAgents.HypercubeLower

open MobilityMatters.Formalization
open MobilityMatters.Assemble.BroadcastAgents
open MobilityMatters.Survey.BroadcastAgents.Models
open MobilityMatters.Survey.BroadcastAgents.Core
open MobilityMatters.Survey.BroadcastAgents.HoleProgram

variable {n j : ℕ} (f : Fin n ≃ (Fin j → Bool))

/-- The neighbour across the coordinate `i`. -/
noncomputable def flipAt (i : Fin j) (v : Fin n) : Fin n :=
  f.symm (Function.update (f v) i (!(f v i)))

theorem f_flipAt (i : Fin j) (v : Fin n) :
    f (flipAt f i v) = Function.update (f v) i (!(f v i)) := by
  simp [flipAt]

theorem flipAt_flipAt (i : Fin j) (v : Fin n) : flipAt f i (flipAt f i v) = v := by
  apply f.injective
  rw [f_flipAt, f_flipAt]
  funext l
  by_cases hl : l = i
  · subst hl; simp
  · simp [Function.update_of_ne hl]

theorem flipAt_diff (i : Fin j) (v : Fin n) :
    (Finset.univ.filter fun l => f v l ≠ f (flipAt f i v) l) = {i} := by
  ext l
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, f_flipAt]
  by_cases hl : l = i
  · subst hl; simp
  · simp [hl]

variable {f}
variable {G : SimpleGraph (Fin n)}
  (hf : ∀ u v, G.Adj u v ↔ (Finset.univ.filter fun i => f u i ≠ f v i).card = 1)
include hf

theorem adj_flipAt (i : Fin j) (v : Fin n) : G.Adj v (flipAt f i v) := by
  rw [hf, flipAt_diff]; simp

/-- **The snapshot of the adversary**: the edges inside the two halves of the coordinate `i0`,
and the edge `x — y`. -/
def cutCube (G : SimpleGraph (Fin n)) (side : Fin n → Bool) (x y : Fin n) :
    SimpleGraph (Fin n) where
  Adj u v := G.Adj u v ∧ (side u = side v ∨ (u = x ∧ v = y) ∨ (u = y ∧ v = x))
  symm := ⟨fun u v h => ⟨h.1.symm, by
    rcases h.2 with h | h | h
    · exact Or.inl h.symm
    · exact Or.inr (Or.inr ⟨h.2, h.1⟩)
    · exact Or.inr (Or.inl ⟨h.2, h.1⟩)⟩⟩
  loopless := ⟨fun _ h => G.irrefl h.1⟩

omit hf in
theorem cutCube_le (side : Fin n → Bool) (x y : Fin n) : cutCube G side x y ≤ G :=
  fun _ _ h => h.1

/-- **A half of the hypercube is connected.** -/
theorem half_reach (i0 : Fin j) (x y : Fin n) :
    ∀ d, ∀ u v : Fin n, (Finset.univ.filter fun l => f u l ≠ f v l).card = d →
      f u i0 = f v i0 → (cutCube G (fun v => f v i0) x y).Reachable u v := by
  classical
  intro d
  induction d with
  | zero =>
    intro u v hd _
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hd
    have : u = v := f.injective (funext fun l => by simpa using hd (Finset.mem_univ l))
    rw [this]
  | succ d ih =>
    intro u v hd hside
    obtain ⟨i, hi⟩ : (Finset.univ.filter fun l => f u l ≠ f v l).Nonempty := by
      rw [← Finset.card_pos]; omega
    have hi' : f u i ≠ f v i := by simpa using hi
    have hii0 : i ≠ i0 := by rintro rfl; exact hi' hside
    obtain ⟨u', hu'⟩ : ∃ u', u' = flipAt f i u := ⟨_, rfl⟩
    have hfu' : f u' = Function.update (f u) i (!(f u i)) := by rw [hu', f_flipAt]
    have hadj : (cutCube G (fun v => f v i0) x y).Adj u u' := by
      refine ⟨hu' ▸ adj_flipAt hf i u, Or.inl ?_⟩
      change f u i0 = f u' i0
      rw [hfu', Function.update_of_ne hii0.symm]
    have hfilter : (Finset.univ.filter fun l => f u' l ≠ f v l) =
        (Finset.univ.filter fun l => f u l ≠ f v l).erase i := by
      ext l
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, hfu']
      by_cases hl : l = i
      · subst hl
        simp only [Function.update_self, ne_eq, not_true_eq_false, false_and, iff_false]
        cases hu : f u l <;> cases hv : f v l <;> simp_all
      · simp [hl]
    have hcard : (Finset.univ.filter fun l => f u' l ≠ f v l).card = d := by
      rw [hfilter, Finset.card_erase_of_mem hi]; omega
    have hside' : f u' i0 = f v i0 := by rw [hfu', Function.update_of_ne hii0.symm]; exact hside
    exact hadj.reachable.trans (ih u' v hcard hside')

/-- **The snapshot is connected** when `x` and `y` are adjacent and in different halves. -/
theorem cutCube_connected (i0 : Fin j) {x y : Fin n} (hxy : G.Adj x y) (hs : f x i0 ≠ f y i0) :
    (cutCube G (fun v => f v i0) x y).Connected := by
  have : Nonempty (Fin n) := ⟨x⟩
  have hreach : ∀ u, (cutCube G (fun v => f v i0) x y).Reachable u x := by
    intro u
    by_cases hu : f u i0 = f x i0
    · exact half_reach hf i0 x y _ u x rfl hu
    · have huy : f u i0 = f y i0 := bool_eq_of_ne_ne hu (fun h => hs h.symm)
      have hyx : (cutCube G (fun v => f v i0) x y).Adj y x := ⟨hxy.symm, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩
      exact (half_reach hf i0 x y _ u y rfl huy).trans hyx.reachable
  exact ⟨fun u v => (hreach u).trans (hreach v).symm⟩

/-- The hypercube itself is connected. -/
theorem cube_connected (hj : 0 < j) (hn : 0 < n) : G.Connected := by
  let x : Fin n := ⟨0, hn⟩
  let i0 : Fin j := ⟨0, hj⟩
  have hs : f x i0 ≠ f (flipAt f i0 x) i0 := by rw [f_flipAt]; simp
  have hc := cutCube_connected hf i0 (adj_flipAt hf i0 x) hs
  exact hc.mono (cutCube_le _ _ _)


/-! ## The adversary -/

omit hf in
/-- **The adversary of Theorem 6.4**: when there is an edge `x — y` between the two halves with
`x` in the half of the source agent and both ends holes, it opens the two halves and that edge;
otherwise the whole graph. -/
noncomputable def cubeAdv {k : ℕ} (G : SimpleGraph (Fin n)) (side : Fin n → Bool) (src : Fin k) :
    BAdversary n k := fun s => by
  classical
  exact if h : ∃ p : Fin n × Fin n, G.Adj p.1 p.2 ∧ side p.1 = side (s.pos src) ∧
      side p.2 ≠ side (s.pos src) ∧ IsHole s.pos p.1 ∧ IsHole s.pos p.2
    then cutCube G side h.choose.1 h.choose.2 else G

theorem cubeAdv_ok (ax : BroadcastAxes) (hdyn : ax.dynamics = .oneInterval) {k : ℕ}
    (i0 : Fin j) (src : Fin k) (hG : G.Connected) :
    AdvOk ax G (cubeAdv G (fun v => f v i0) src) := by
  classical
  intro s
  refine ⟨?_, ?_, fun h => absurd (hdyn.symm.trans h) (by decide)⟩
  · unfold cubeAdv
    split_ifs
    · exact cutCube_le _ _ _
    · exact le_rfl
  · unfold cubeAdv
    split_ifs with h
    · obtain ⟨hadj, h1, h2, -, -⟩ := h.choose_spec
      have h1' : f h.choose.1 i0 = f (s.pos src) i0 := h1
      have h2' : f h.choose.2 i0 ≠ f (s.pos src) i0 := h2
      exact cutCube_connected hf i0 hadj (by rw [h1']; exact fun e => h2' e.symm)
    · exact hG

omit hf in
/-- **The invariant**: only the source agent is informed, and every other agent is in the
other half. -/
def CubeInv {k : ℕ} (side : Fin n → Bool) (src : Fin k) (s : BState n k) : Prop :=
  ∀ a, a ≠ src → ¬ s.informed a ∧ side (s.pos a) ≠ side (s.pos src)

/-- **The edge between the halves exists** while fewer than `n/2` agents are on the graph. -/
theorem cube_good_pair {k : ℕ} (i0 : Fin j) (src : Fin k) (s : BState n k) (hk : k < n / 2)
    (hs : CubeInv (fun v => f v i0) src s) :
    ∃ p : Fin n × Fin n, G.Adj p.1 p.2 ∧ f p.1 i0 = f (s.pos src) i0 ∧
      f p.2 i0 ≠ f (s.pos src) i0 ∧ IsHole s.pos p.1 ∧ IsHole s.pos p.2 := by
  classical
  obtain ⟨σ, hσdef⟩ : ∃ σ, σ = f (s.pos src) i0 := ⟨_, rfl⟩
  rw [← hσdef]
  have hk1 : 0 < k := src.pos
  obtain ⟨T, hT⟩ : ∃ T : Finset (Fin n), T = Finset.univ.filter fun v => f v i0 ≠ σ :=
    ⟨_, rfl⟩
  obtain ⟨Tc, hTcdef⟩ : ∃ Tc : Finset (Fin n), Tc = Finset.univ.filter fun v => ¬ (f v i0 ≠ σ) :=
    ⟨_, rfl⟩
  have hflip_side : ∀ v, f (flipAt f i0 v) i0 = !(f v i0) := fun v => by rw [f_flipAt]; simp
  have hTc : Tc.card ≤ T.card := by
    rw [hT, hTcdef]
    apply Finset.card_le_card_of_injOn (flipAt f i0)
    · intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not,
        Finset.mem_coe] at hv ⊢
      rw [hflip_side, hv]; simp
    · intro a _ b _ hab
      have := congrArg (flipAt f i0) hab
      rwa [flipAt_flipAt, flipAt_flipAt] at this
  have hsum : T.card + Tc.card = n := by
    rw [hT, hTcdef, Finset.card_filter_add_card_filter_not]; simp
  obtain ⟨A, hAdef⟩ : ∃ A : Finset (Fin n),
      A = (Finset.univ.filter fun a : Fin k => a ≠ src).image s.pos := ⟨_, rfl⟩
  have hA : A.card ≤ k - 1 := by
    rw [hAdef]
    calc ((Finset.univ.filter fun a : Fin k => a ≠ src).image s.pos).card
        ≤ (Finset.univ.filter fun a : Fin k => a ≠ src).card := Finset.card_image_le
      _ = k - 1 := by rw [Finset.filter_ne' Finset.univ src, Finset.card_erase_of_mem
          (Finset.mem_univ _)]; simp
  have hdiff : 2 ≤ (T \ A).card := by
    have e1 : T.card - A.card ≤ (T \ A).card := Finset.le_card_sdiff A T
    omega
  have hhole : ∀ v ∈ T \ A, IsHole s.pos v := by
    intro v hv a ha
    rw [Finset.mem_sdiff] at hv
    by_cases has : a = src
    · rw [has] at ha
      have h1 := hv.1
      rw [hT, Finset.mem_filter] at h1
      exact h1.2 (by rw [← ha, hσdef])
    · exact hv.2 (by rw [hAdef]; exact Finset.mem_image.mpr ⟨a, by simpa using has, ha⟩)
  have hside_T : ∀ v ∈ T \ A, f v i0 ≠ σ := by
    intro v hv
    have h1 := (Finset.mem_sdiff.mp hv).1
    rw [hT, Finset.mem_filter] at h1
    exact h1.2
  -- a partner in the source's half is a hole unless it is the source agent's node
  have hpartner : ∀ v ∈ T \ A, flipAt f i0 v ≠ s.pos src → ∃ p : Fin n × Fin n,
      G.Adj p.1 p.2 ∧ f p.1 i0 = σ ∧ f p.2 i0 ≠ σ ∧ IsHole s.pos p.1 ∧ IsHole s.pos p.2 := by
    intro v hv hne
    have hσ : f (flipAt f i0 v) i0 = σ := by
      rw [hflip_side]
      have := hside_T v hv
      cases h1 : f v i0 <;> cases h2 : σ <;> simp_all
    refine ⟨(flipAt f i0 v, v), (adj_flipAt hf i0 v).symm, hσ, hside_T v hv, ?_, hhole v hv⟩
    intro a ha
    by_cases has : a = src
    · subst has; exact hne ha.symm
    · have ha' : s.pos a = flipAt f i0 v := ha
      exact (hs a has).2 (by show f (s.pos a) i0 = f (s.pos src) i0; rw [ha', hσ, hσdef])
  obtain ⟨v1, hv1, v2, hv2, hv12⟩ := Finset.one_lt_card.mp (by omega : 1 < (T \ A).card)
  by_cases h1 : flipAt f i0 v1 = s.pos src
  · apply hpartner v2 hv2
    intro h2
    apply hv12
    have := congrArg (flipAt f i0) (h1.trans h2.symm)
    rwa [flipAt_flipAt, flipAt_flipAt] at this
  · exact hpartner v1 hv1 h1

/-- **No agent changes half, and no ignorant agent is informed.** -/
theorem cube_inv_next (alg : BAlgorithm) (i0 : Fin j) (src : Fin alg.agents)
    (s : BState n alg.agents) (hk : alg.agents < n / 2)
    (hs : CubeInv (fun v => f v i0) src s) :
    CubeInv (fun v => f v i0) src (s.next alg G (cubeAdv G (fun v => f v i0) src s)) := by
  classical
  have hgood := cube_good_pair hf i0 src s hk hs
  have hadv : cubeAdv G (fun v => f v i0) src s =
      cutCube G (fun v => f v i0) hgood.choose.1 hgood.choose.2 := by
    unfold cubeAdv; rw [dite_eq_left hgood]
  obtain ⟨-, -, -, hx, hy⟩ := hgood.choose_spec
  -- every agent stays in its half
  have hmove : ∀ a t, f (moveTo (cutCube G (fun v => f v i0) hgood.choose.1 hgood.choose.2)
      (s.pos a) t) i0 = f (s.pos a) i0 := by
    intro a t
    rcases moveTo_cases (cutCube G (fun v => f v i0) hgood.choose.1 hgood.choose.2) (s.pos a) t
      with ⟨hadj, heq⟩ | heq
    · rw [heq]
      rcases hadj.2 with h | ⟨h, -⟩ | ⟨h, -⟩
      · exact h.symm
      · exact absurd h (hx a)
      · exact absurd h (hy a)
    · rw [heq]
  have hside : ∀ a, f ((s.next alg G (cubeAdv G (fun v => f v i0) src s)).pos a) i0 =
      f (s.pos a) i0 := by
    intro a
    change f (moveTo (cubeAdv G (fun v => f v i0) src s) (s.pos a) _) i0 = _
    rw [hadv]
    exact hmove a _
  intro a ha
  refine ⟨?_, by show f _ i0 ≠ f _ i0; rw [hside, hside]; exact (hs a ha).2⟩
  rintro (h | ⟨b, hb, hba⟩)
  · exact (hs a ha).1 h
  · have hbs : b = src := by
      by_contra hne; exact (hs b hne).1 hb
    subst hbs
    apply (hs a ha).2
    have hba' : (s.next alg G (cubeAdv G (fun v => f v i0) b s)).pos b =
        (s.next alg G (cubeAdv G (fun v => f v i0) b s)).pos a := hba
    show f (s.pos a) i0 = f (s.pos b) i0
    rw [← hside a, ← hside b, hba']

omit hf in
/-- **The start class of Theorem 6.4**: in some labelling of the hypercube by words, some
coordinate separates the source agent from every ignorant agent. -/
def HalfStart (w : BInstance) : Prop :=
  ∃ j, ∃ f : Fin w.n ≃ (Fin j → Bool),
    (∀ u v, w.G.Adj u v ↔ (Finset.univ.filter fun i => f u i ≠ f v i).card = 1) ∧
    ∃ i0 : Fin j, ∀ a b : Fin w.team, a.val = 0 → b.val ≠ 0 → f (w.start a) i0 ≠ f (w.start b) i0


omit hf

/-- **[Das2026Broadcast], Theorem 6.4, over the assembled model**: from a start of the class
`HalfStart`, no algorithm with fewer than `n/2` agents solves the instance. -/
theorem cube_lower (ax : BroadcastAxes) (hdyn : ax.dynamics = .oneInterval) (alg : BAlgorithm)
    (w : BInstance) (hw : HalfStart w) (hlt : alg.agents < w.n / 2) : ¬ BSolves ax alg w := by
  rintro ⟨hok, hteam, hall⟩
  obtain ⟨j, f, hf, i0, hstart⟩ := hw
  have h2 := alg.two_le
  let src : Fin alg.agents := ⟨0, by omega⟩
  let a1 : Fin alg.agents := ⟨1, by omega⟩
  obtain ⟨r, hr⟩ := hall (cubeAdv w.G (fun v => f v i0) src) (cubeAdv_ok hf ax hdyn i0 src hok.1)
  have hinv : ∀ t, CubeInv (fun v => f v i0) src
      (run alg w.G (startOf alg w hteam) (cubeAdv w.G (fun v => f v i0) src) t) := by
    intro t
    induction t with
    | zero =>
      intro a ha
      have ha0 : a.val ≠ 0 := fun h => ha (Fin.ext h)
      refine ⟨ha0, ?_⟩
      have := hstart (Fin.cast hteam src) (Fin.cast hteam a) rfl (by simpa using ha0)
      exact fun e => this e.symm
    | succ t ih => exact cube_inv_next hf alg i0 src _ hlt ih
  exact ((hinv r) a1 (fun h => absurd (congrArg Fin.val h) (by simp [src, a1]))).1 (hr a1)

/-- **The generated row 16 on the start class of Theorem 6.4**: over the generated model of
`dynamic-hypercube`, from a start in `HalfStart`, fewer than `n/2` agents fail. -/
theorem hypercube_lower_halfStart :
    ∀ u w, HalfStart w → model_dynamic_hypercube.teamAt u w < model_dynamic_hypercube.size w / 2 →
      ¬ model_dynamic_hypercube.Solves u w := by
  intro u w hw hlt hs
  change BSolves axes_dynamic_hypercube (u.runAlgorithm w.team) w at hs
  have ht : max 2 w.team = w.team := Nat.max_eq_right hs.1.2.2.1
  have hlt' : (u.runAlgorithm w.team).agents < w.n / 2 := by
    change max 2 w.team < w.n / 2
    rw [ht]; exact hlt
  exact cube_lower axes_dynamic_hypercube rfl (u.runAlgorithm w.team) w hw hlt' hs

/-! ## Non-vacuity: the cube `Q_3` -/

/-- A labelling of the nodes of `Q_3` by words of three bits. -/
noncomputable def q3e : Fin 8 ≃ (Fin 3 → Bool) := Fintype.equivOfCardEq (by simp)

/-- The cube `Q_3`. -/
noncomputable def q3Graph : SimpleGraph (Fin 8) where
  Adj u v := (Finset.univ.filter fun i => q3e u i ≠ q3e v i).card = 1
  symm := ⟨fun u v h => by
    have : (Finset.univ.filter fun i => q3e v i ≠ q3e u i) =
        Finset.univ.filter fun i => q3e u i ≠ q3e v i := by
      ext i; simp [ne_comm]
    rw [this]; exact h⟩
  loopless := ⟨fun u h => by simp at h⟩

theorem q3_adj : ∀ u v, q3Graph.Adj u v ↔
    (Finset.univ.filter fun i => q3e u i ≠ q3e v i).card = 1 := fun _ _ => Iff.rfl

theorem q3_connected : q3Graph.Connected := cube_connected q3_adj (by norm_num) (by norm_num)

theorem q3_isHypercube : IsHypercube q3Graph := ⟨3, q3e, q3_adj⟩

/-- The words of a start: the source agent on `000`, the others with first bit `1`. -/
def q3words : Fin 5 → (Fin 3 → Bool) :=
  ![![false, false, false], ![true, false, false], ![true, false, true], ![true, true, false],
    ![true, true, true]]

theorem q3words_injective : Function.Injective q3words := by decide

/-- `Q_3` with `t ≤ 5` agents: the source agent on `000`, the others in the half `1**`. -/
noncomputable def q3Instance (t : ℕ) (ht : t ≤ 5) : BInstance :=
  ⟨8, q3Graph, t, fun a => q3e.symm (q3words (Fin.castLE ht a))⟩

theorem q3Instance_halfStart (t : ℕ) (ht : t ≤ 5) : HalfStart (q3Instance t ht) := by
  refine ⟨3, q3e, q3_adj, 0, fun a b ha hb => ?_⟩
  change q3e (q3e.symm _) 0 ≠ q3e (q3e.symm _) 0
  simp only [Equiv.apply_symm_apply]
  have ha' : Fin.castLE ht a = 0 := Fin.ext ha
  rw [ha']
  have hb' : Fin.castLE ht b ≠ 0 := fun h => hb (congrArg Fin.val h)
  generalize Fin.castLE ht b = c at hb' ⊢
  fin_cases c <;> simp_all [q3words]

theorem q3Instance_ok (ax : BroadcastAxes) (htop : ax.topology = .hypercube) (t : ℕ) (ht : t ≤ 5)
    (h2 : 2 ≤ t) : InstanceOk ax (q3Instance t ht) := by
  refine ⟨q3_connected, by rw [htop]; exact q3_isHypercube, h2, fun a b h => ?_⟩
  have := q3words_injective (q3e.symm.injective h)
  exact Fin.castLE_injective ht this

/-- **Row 16 on `HalfStart` is not vacuous**: the class has an admitted instance below the
threshold (`Q_3`, three agents, `3 < 8/2`), and `holeProgram` solves an admitted instance of the
class with five agents (`n - 3`, Lemma 6.2). -/
theorem hypercube_lower_halfStart_nonvacuous :
    (∃ u w, model_dynamic_hypercube.admits u w ∧ HalfStart w ∧
      model_dynamic_hypercube.teamAt u w < model_dynamic_hypercube.size w / 2) ∧
    (∃ u w, model_dynamic_hypercube.admits u w ∧ HalfStart w ∧ model_dynamic_hypercube.Solves u w) := by
  refine ⟨⟨holeProgram, q3Instance 3 (by norm_num), ?_, q3Instance_halfStart _ _, ?_⟩,
    ⟨holeProgram, q3Instance 5 le_rfl, ?_, q3Instance_halfStart _ _, ?_⟩⟩
  · exact (assembleT_admits _ _ _ _).2 (q3Instance_ok _ rfl _ _ (by norm_num))
  · change 3 < 8 / 2; norm_num
  · exact (assembleT_admits _ _ _ _).2 (q3Instance_ok _ rfl _ _ (by norm_num))
  · exact hole_solves axes_dynamic_hypercube _ (q3Instance_ok _ rfl _ _ (by norm_num))
      (Or.inr ⟨by change 8 ≤ 5 + 3; norm_num, isHypercube_bipartite q3_isHypercube⟩)

end MobilityMatters.Survey.BroadcastAgents.HypercubeLower

module

public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import MobilityMatters.Survey.LeaderElectionAgents.Program.Linear.Disp

@[expose] public section

/-!
# The flood in `3 n` slots, the wake-up, the setup and the election (hub task 445)

The election part of the program of hub task 445 for the rows of [Chand2026MDS] and
[Kshemkalyani2025NearLinear]; **our own algorithm, not the printed one of either source**.  A node
of degree `d` that polls its ports in turn hears from an informed neighbour within `d` slots.  On a
shortest path every node is adjacent to at most three nodes of the path, so the degrees along it sum
to at most `3 n`: the flood takes `3 n` slots on every connected graph, with no term in the number of
edges.

The run (`MRun`, `Disp.lean`) uses it twice in the first block `J` with `n < 2 ^ J`, after the
dispersion.  *Wake-up*: an awake agent of degree `δ` meets every sleeping neighbour within `δ` steps.
*Election*: the setup gives every agent `x` a helper `h x ≠ x` that knows the way to the home of `x`,
and colours below 8 with different colours at `x` and `h x`.  In a flood slot `s` both poll port
`s mod deg x` of the home of `x`, in the phases of their own colours, and one of them meets the
neighbour at home.  So `x` hears from an informed neighbour within `deg x` slots, and all have heard the
largest label after `3 n` slots.  No survey row is proved here.

| source | Lean name | status |
|---|---|---|
| a shortest path as a sequence of nodes | `exists_geodesic` | PROVED |
| the degrees on a shortest path sum to at most `3 n` | `sum_degree_geodesic_le` | PROVED |
| own algorithm (hub task 445): the flood takes at most `3 n` slots | `flood` | PROVED |
| the graph on the agents after the dispersion | `Home`, `Home.Gr`, `Home.Gr_degree`, `Home.Gr_conn` | DEFINED, PROVED |
| **all are awake after the wake part of block `J`** | `Home.all_awake` | PROVED |
| the next smaller label, cyclically, as a map without repetition | `Pre`, `predL_pre`, `Pre.unique`, `Pre.inj` | DEFINED, PROVED |
| the critical block; the neighbour at port `0`; the helper | `Crit`, `Crit.f`, `Crit.h` | DEFINED |
| the step in which all are at `f` | `Crit.all_res` | PROVED |
| the sweep over the bits | `Crit.sweep_step`, `Crit.sweep_res` | PROVED |
| one setup iteration is one colour step | `Crit.iter` | PROVED |
| **fewer than 8 colours, different at `x` and `h x`, and every agent is served** | `Crit.setup` | PROVED |
| one hop of the flood | `Crit.hop` | PROVED |
| **all have heard the largest label after block `J`** | `Crit.elected` | PROVED |
-/

namespace MobilityMatters.Survey.LeaderElectionAgents.Linear

variable {V : Type*}

/-- A shortest path from `z` to `v`, as a sequence of nodes. -/
theorem exists_geodesic {G : SimpleGraph V} (hc : G.Connected) (z : V) :
    ∀ (d : ℕ) (v : V), G.dist z v = d → ∃ u : ℕ → V, u d = v ∧ (∀ i ≤ d, G.dist z (u i) = i) ∧
      ∀ i < d, G.Adj (u i) (u (i + 1)) := by
  intro d
  induction d with
  | zero => exact fun v hv => ⟨fun _ => v, rfl, fun i hi => by rw [hv]; omega, fun i hi => by omega⟩
  | succ d ih =>
    intro v hv
    obtain ⟨p, hp⟩ := hc.exists_walk_length_eq_dist v z
    rw [G.dist_comm, hv] at hp
    cases p with
    | nil => simp at hp
    | @cons _ w _ h q =>
      rw [SimpleGraph.Walk.length_cons] at hp
      have h1 : G.dist z w ≤ d := by
        rw [G.dist_comm]
        exact (SimpleGraph.dist_le q).trans (by omega)
      have h2 : G.dist z v ≤ G.dist z w + G.dist w v := hc.dist_triangle
      have h3 : G.dist w v = 1 := SimpleGraph.dist_eq_one_iff_adj.2 h.symm
      obtain ⟨u, hu1, hu2, hu3⟩ := ih w (by omega)
      refine ⟨fun i => if i ≤ d then u i else v, by simp, fun i hi => ?_, fun i hi => ?_⟩
      · by_cases hid : i ≤ d
        · simpa [hid] using hu2 i hid
        · have : i = d + 1 := by omega
          subst this
          simpa using hv
      · by_cases hid : i + 1 ≤ d
        · simpa [hid, show i ≤ d by omega] using hu3 i (by omega)
        · have : i = d := by omega
          subst this
          simpa [hu1] using h.symm

/-- **The degrees along a shortest path sum to at most `3 n`.** -/
theorem sum_degree_geodesic_le [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hc : G.Connected) (z : V) (d : ℕ) (u : ℕ → V) (hu : ∀ i ≤ d, G.dist z (u i) = i) :
    ∑ i ∈ Finset.range (d + 1), G.degree (u i) ≤ 3 * Fintype.card V := by
  have h1 : ∀ i, G.degree (u i) = ∑ w : V, if G.Adj (u i) w then 1 else 0 := by
    intro i
    rw [Finset.sum_boole, ← G.card_neighborFinset_eq_degree, G.neighborFinset_eq_filter]
    rfl
  simp only [h1]
  rw [Finset.sum_comm]
  have h2 : ∀ w ∈ (Finset.univ : Finset V),
      (∑ i ∈ Finset.range (d + 1), if G.Adj (u i) w then 1 else 0) ≤ 3 := by
    intro w _
    rw [Finset.sum_boole]
    have hsub : (Finset.range (d + 1)).filter (fun i => G.Adj (u i) w) ⊆
        Finset.Icc (G.dist z w - 1) (G.dist z w + 1) := by
      intro i hi
      obtain ⟨hi1, hi2⟩ := Finset.mem_filter.1 hi
      have hi3 := hu i (by have := Finset.mem_range.1 hi1; omega)
      have e1 : G.dist (u i) w = 1 := SimpleGraph.dist_eq_one_iff_adj.2 hi2
      have e2 : G.dist w (u i) = 1 := SimpleGraph.dist_eq_one_iff_adj.2 hi2.symm
      have t1 : G.dist z w ≤ G.dist z (u i) + G.dist (u i) w := hc.dist_triangle
      have t2 : G.dist z (u i) ≤ G.dist z w + G.dist w (u i) := hc.dist_triangle
      rw [Finset.mem_Icc]
      omega
    have h3 := Finset.card_le_card hsub
    rw [Nat.card_Icc] at h3
    simp only [Nat.cast_id]
    omega
  refine (Finset.sum_le_sum h2).trans ?_
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.mul_comm]

/-- **The flood**: `z` is informed in slot `0`, nobody forgets, and a node hears from an informed
neighbour within as many slots as it has ports.  Then all nodes are informed after `3 n` slots. -/
theorem flood [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (hc : G.Connected)
    (inf : ℕ → V → Prop) (z : V) (h0 : inf 0 z) (hmono : ∀ s t x, s ≤ t → inf s x → inf t x)
    (hhop : ∀ s x y, G.Adj y x → inf s y → inf (s + G.degree x) x) :
    ∀ v, inf (3 * Fintype.card V) v := by
  intro v
  obtain ⟨u, hu1, hu2, hu3⟩ := exists_geodesic hc z _ v rfl
  have hz : u 0 = z := ((hc.dist_eq_zero_iff).1 (hu2 0 (Nat.zero_le _))).symm
  have key : ∀ i ≤ G.dist z v, inf (∑ j ∈ Finset.range (i + 1), G.degree (u j)) (u i) := by
    intro i
    induction i with
    | zero => exact fun _ => hmono 0 _ _ (Nat.zero_le _) (by rw [hz]; exact h0)
    | succ i ih =>
      intro hi
      rw [Finset.sum_range_succ]
      exact hhop _ _ _ (hu3 i (by omega)) (ih (by omega))
  have h := key _ le_rfl
  rw [hu1] at h
  exact hmono _ _ _ (sum_degree_geodesic_le G hc z _ u hu2) h

/-! ## After the dispersion -/

/-- **The situation after the dispersion**: from step `T0` on the homes are `hom`, all different. -/
structure Home {n k : ℕ} (R : MRun n k) where
  hom : Fin k → Fin n
  inj : Function.Injective hom
  T0 : ℕ
  hP : ∀ τ, T0 ≤ τ → ∀ i, R.P τ i = hom i

namespace Home

open Classical

variable {n k : ℕ} {R : MRun n k} (H : Home R)

theorem surj : Function.Surjective H.hom :=
  ((Fintype.bijective_iff_injective_and_card H.hom).2
    ⟨H.inj, by simpa using R.hkn⟩).2

/-- The degree of the home. -/
def dg (i : Fin k) : ℕ := R.G.deg (H.hom i)

/-- The graph on the agents. -/
def Gr : SimpleGraph (Fin k) where
  Adj x y := ∃ p, p < H.dg x ∧ R.G.nb (H.hom x) p = H.hom y
  symm := ⟨by
    rintro x y ⟨p, hp, h⟩
    exact ⟨R.G.rv (H.hom x) p, by unfold dg; rw [← h]; exact R.G.rv_lt _ _ hp,
      by rw [← h]; exact R.G.nb_rv _ _ hp⟩⟩
  loopless := ⟨by
    rintro x ⟨p, hp, h⟩
    exact R.G.loop _ _ hp h⟩

theorem Gr_conn (z : Fin k) : H.Gr.Connected := by
  have : Nonempty (Fin k) := ⟨z⟩
  refine ⟨fun x y => ?_⟩
  have key : ∀ v, Relation.ReflTransGen (fun a b => ∃ p, p < R.G.deg a ∧ R.G.nb a p = b)
      (H.hom x) v → ∀ y, H.hom y = v → H.Gr.Reachable x y := by
    intro v h
    induction h with
    | refl => intro y hy; rw [H.inj hy]
    | tail _ hbc ih =>
      intro y hy
      rename_i b c _
      obtain ⟨w, hw⟩ := H.surj b
      obtain ⟨p, hp, h⟩ := hbc
      exact (ih w hw).trans (SimpleGraph.Adj.reachable ⟨p, by unfold dg; rw [hw]; exact hp,
        by rw [hw, h, hy]⟩)
  exact key _ (R.G.conn _ _) y rfl

theorem Gr_degree (x : Fin k) : H.Gr.degree x = H.dg x := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← Finset.card_range (H.dg x)]
  symm
  refine Finset.card_bij (fun p _ => Classical.choose (H.surj (R.G.nb (H.hom x) p))) ?_ ?_ ?_
  · intro p hp
    rw [SimpleGraph.mem_neighborFinset]
    exact ⟨p, Finset.mem_range.1 hp, (Classical.choose_spec (H.surj (R.G.nb (H.hom x) p))).symm⟩
  · intro p hp q hq h
    have h1 := Classical.choose_spec (H.surj (R.G.nb (H.hom x) p))
    have h2 := Classical.choose_spec (H.surj (R.G.nb (H.hom x) q))
    rw [h, h2] at h1
    exact (R.G.nb_inj _ _ _ (Finset.mem_range.1 hq) (Finset.mem_range.1 hp) h1).symm
  · intro y hy
    rw [SimpleGraph.mem_neighborFinset] at hy
    obtain ⟨p, hp, h⟩ := hy
    refine ⟨p, Finset.mem_range.2 hp, H.inj ?_⟩
    rw [Classical.choose_spec (H.surj (R.G.nb (H.hom x) p)), h]

theorem dg_le (x : Fin k) : H.dg x ≤ n := R.G.deg_le _

/-- In every window of `d` slots each residue occurs. -/
theorem exists_slot (s d p : ℕ) (hp : p < d) : ∃ s', s ≤ s' ∧ s' < s + d ∧ s' % d = p := by
  have h1 := Nat.mod_lt s (show 0 < d by omega)
  have h2 := Nat.div_add_mod s d
  by_cases h : s % d ≤ p
  · refine ⟨d * (s / d) + p, by omega, by omega, ?_⟩
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hp]
  · refine ⟨d * (s / d + 1) + p, by rw [Nat.mul_add]; omega, by rw [Nat.mul_add]; omega, ?_⟩
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hp]

theorem phase_wake {J s : ℕ} (h : s < wakeLen J) : phase J (idleLen J + s) = .wake s := by
  unfold phase
  rw [ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel_left]

/-- One hop of the wake-up. -/
theorem wake_hop {J : ℕ} (hT : H.T0 ≤ tb J + idleLen J) {s : ℕ} {x y : Fin k}
    (hadj : H.Gr.Adj y x) (hs : s + H.dg y ≤ wakeLen J)
    (hy : (R.S (tb J + (idleLen J + s)) y).stop = false) :
    (R.S (tb J + (idleLen J + (s + H.dg y))) x).stop = false := by
  obtain ⟨p, hp, hpx⟩ := hadj
  obtain ⟨s', h1, h2, h3⟩ := exists_slot s (H.dg y) p hp
  have hb : idleLen J + wakeLen J < blockLen J := by unfold blockLen setupAt; omega
  have hy' := MRun.stay_le hy (idleLen J + s') (by omega) (by omega)
  have hK := clockAt_tb J (idleLen J + s') (by omega)
  have hPy := H.hP (tb J + (idleLen J + s')) (by omega)
  by_cases hx : (R.S (tb J + (idleLen J + s')) x).stop = false
  · exact MRun.stay_le hx _ (by omega) (by omega)
  · have ex := MRun.X_sleep (R := R) (Bool.eq_true_of_not_eq_false hx)
    have hpl : plan (R.lab y) { R.S (tb J + (idleLen J + s')) y with
        hd := R.G.deg (R.P (tb J + (idleLen J + s')) y) } = [p] := by
      have hph := MRun.phase_awake hy'
      rw [hK] at hph
      replace hph := hph.trans (phase_wake (J := J) (s := s') (by omega))
      unfold plan
      simp only [hy', hph, hPy]
      rw [← h3]; rfl
    have ey := MRun.X_one hpl (by rw [hPy]; exact hp)
    refine MRun.stay_le (T := idleLen J + s' + 1)
      (MRun.awk (τ := tb J + (idleLen J + s')) (a := y) ?_ hy' (Or.inl ?_)) _ (by omega) (by omega)
    · rw [ex, ey, hPy, hPy, hpx]
    · rw [hK]; show idleLen J + s' + 1 < blockLen J; omega

/-- **All are awake after the wake part of block `J`**, if one agent is awake at its beginning. -/
theorem all_awake {J : ℕ} (hJ : n ≤ 2 ^ J) (hT : H.T0 ≤ tb J + idleLen J) {z : Fin k}
    (hz : (R.S (tb J + idleLen J) z).stop = false) {T : ℕ} (h1 : idleLen J + wakeLen J ≤ T)
    (h2 : T < blockLen J) (v : Fin k) : (R.S (tb J + T) v).stop = false := by
  have hW : wakeLen J = 4 * 2 ^ J := rfl
  have hb : idleLen J + wakeLen J < blockLen J := by unfold blockLen setupAt; omega
  have key := flood H.Gr (H.Gr_conn z)
    (fun s x => s + H.dg z ≤ wakeLen J → H.dg x ≤ s + H.dg z ∧
      (R.S (tb J + (idleLen J + (s + H.dg z - H.dg x))) x).stop = false) z
    (fun _ => ⟨by omega, by rw [Nat.zero_add, Nat.sub_self]; exact hz⟩)
    (fun s t x hst h ht => by
      obtain ⟨a, b⟩ := h (by omega)
      exact ⟨by omega, MRun.stay_le b _ (by omega) (by omega)⟩)
    (fun s x y hadj h hs => by
      rw [Gr_degree] at hs ⊢
      obtain ⟨a, b⟩ := h (by omega)
      refine ⟨by omega, ?_⟩
      have := H.wake_hop hT hadj (by omega) b
      rw [show s + H.dg x + H.dg z - H.dg x = s + H.dg z - H.dg y + H.dg y by omega]
      exact this) v
  have hk := R.hkn
  have hd := H.dg_le z
  rw [Fintype.card_fin] at key
  obtain ⟨a, b⟩ := key (by omega)
  exact MRun.stay_le b _ (by omega) h2

end Home

open Classical

/-! ## The next smaller label -/

theorem sup_mem (s : Multiset ℕ) : s.card ≠ 0 → s.sup ∈ s := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    intro _
    rw [Multiset.sup_cons, Multiset.mem_cons]
    by_cases h : s.card = 0
    · rw [Multiset.card_eq_zero] at h
      subst h; left; simp
    · rcases le_total a s.sup with h1 | h1
      · right; rw [sup_eq_right.2 h1]; exact ih h
      · left; exact sup_eq_left.2 h1

section pre

variable {A : Type*} (lab : A → ℕ) (f : A → A)

/-- `w` has the next smaller label than `x`, cyclically, among the agents with the same `f`. -/
def Pre (x w : A) : Prop :=
  f w = f x ∧ w ≠ x ∧
    ((lab w < lab x ∧ ∀ z, f z = f x → lab z < lab x → lab z ≤ lab w) ∨
      ((∀ z, f z = f x → lab x ≤ lab z) ∧ ∀ z, f z = f x → lab z ≤ lab w))

/-- Somebody else has the same `f`. -/
def Shar (x : A) : Prop := ∃ z, z ≠ x ∧ f z = f x

variable {lab f}

theorem predL_pre (hl : Function.Injective lab) {g : Multiset ℕ} {x : A}
    (hg : ∀ l, l ∈ g ↔ ∃ z, f z = f x ∧ lab z = l) (hs : Shar f x) :
    ∃ w, Pre lab f x w ∧ lab w = predL g (lab x) := by
  unfold predL
  split_ifs with h
  · have hmin : ∀ z, f z = f x → lab x ≤ lab z := by
      intro z hz
      by_contra hlt
      have : lab z ∈ g.filter (· < lab x) :=
        Multiset.mem_filter.2 ⟨(hg _).2 ⟨z, hz, rfl⟩, not_le.1 hlt⟩
      rw [Multiset.card_eq_zero.1 h] at this
      simp at this
    have hx : lab x ∈ g := (hg _).2 ⟨x, rfl, rfl⟩
    have h1 := sup_mem g (Multiset.card_pos_iff_exists_mem.2 ⟨_, hx⟩).ne'
    obtain ⟨w, hw, hw'⟩ := (hg _).1 h1
    have hmax : ∀ z, f z = f x → lab z ≤ lab w := fun z hz => by
      rw [hw']; exact Multiset.le_sup ((hg _).2 ⟨z, hz, rfl⟩)
    obtain ⟨z, hz1, hz2⟩ := hs
    refine ⟨w, ⟨hw, ?_, Or.inr ⟨hmin, hmax⟩⟩, hw'⟩
    rintro rfl
    exact hz1 (hl (le_antisymm (hmax z hz2) (hmin z hz2)))
  · have h1 := sup_mem _ h
    obtain ⟨h2, h3⟩ := Multiset.mem_filter.1 h1
    obtain ⟨w, hw, hw'⟩ := (hg _).1 h2
    refine ⟨w, ⟨hw, ?_, Or.inl ⟨by rw [hw']; exact h3, fun z hz hlt => ?_⟩⟩, hw'⟩
    · rintro rfl; omega
    · rw [hw']
      exact Multiset.le_sup (Multiset.mem_filter.2 ⟨(hg _).2 ⟨z, hz, rfl⟩, hlt⟩)

theorem Pre.unique (hl : Function.Injective lab) {x w w' : A} (h : Pre lab f x w)
    (h' : Pre lab f x w') : w = w' := by
  obtain ⟨a1, a2, a3⟩ := h
  obtain ⟨b1, b2, b3⟩ := h'
  apply hl
  rcases a3 with ⟨a3, a4⟩ | ⟨a3, a4⟩ <;> rcases b3 with ⟨b3, b4⟩ | ⟨b3, b4⟩
  · exact le_antisymm (b4 _ a1 a3) (a4 _ b1 b3)
  · have := b3 _ a1; omega
  · have := a3 _ b1; omega
  · exact le_antisymm (b4 _ a1) (a4 _ b1)

theorem Pre.inj (hl : Function.Injective lab) {x x' w : A} (h : Pre lab f x w)
    (h' : Pre lab f x' w) : x = x' := by
  obtain ⟨a1, a2, a3⟩ := h
  obtain ⟨b1, b2, b3⟩ := h'
  have hf : f x = f x' := a1.symm.trans b1
  apply hl
  rcases a3 with ⟨a3, a4⟩ | ⟨a3, a4⟩ <;> rcases b3 with ⟨b3, b4⟩ | ⟨b3, b4⟩
  · rcases lt_trichotomy (lab x) (lab x') with h | h | h
    · have := b4 x hf h; omega
    · exact h
    · have := a4 x' hf.symm h; omega
  · have := b3 w b1; have := b4 x hf; omega
  · have := a3 w a1; have := a4 x' hf.symm; omega
  · exact le_antisymm (a3 _ hf.symm) (b3 _ hf)

end pre

/-! ## The phases -/

theorem iterLen_pos (J : ℕ) : 0 < iterLen J := by unfold iterLen; omega

/-- Step `q` of the iteration `m` of the setup. -/
def sa (J m q : ℕ) : ℕ := setupAt J + (m * iterLen J + q)

theorem sa_lt {J m q : ℕ} (hm : m < bitsOf J) (hq : q < iterLen J) :
    sa J m q < setupAt J + setupLen J := by
  have := Nat.mul_le_mul_right (iterLen J) (show m + 1 ≤ bitsOf J from hm)
  rw [Nat.succ_mul] at this
  unfold sa setupLen
  omega

theorem phase_setup {J m q : ℕ} (hm : m < bitsOf J) (hq : q < iterLen J) :
    phase J (sa J m q) = iterPhase (bitsOf J) q := by
  have h := sa_lt hm hq
  have h1 : setupAt J = idleLen J + wakeLen J + 1 := rfl
  have h2 : setupAt J ≤ sa J m q := by unfold sa; omega
  unfold phase
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h]
  unfold sa
  rw [Nat.add_sub_cancel_left, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hq]

theorem phase_init (J : ℕ) : phase J (idleLen J + wakeLen J) = .init := by
  have h1 : setupAt J = idleLen J + wakeLen J + 1 := rfl
  unfold phase
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]

/-- The first step of the flood. -/
def fb (J : ℕ) : ℕ := setupAt J + setupLen J

theorem phase_flood (J s c b : ℕ) (hc : c < 8) (hb : b < 5) :
    phase J (fb J + (40 * s + 5 * c + b)) = .flood s c b := by
  have h1 : setupAt J = idleLen J + wakeLen J + 1 := rfl
  unfold phase fb
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega)]
  dsimp only
  rw [Nat.add_sub_cancel_left]
  congr 1 <;> omega

theorem phase_flood' (J a : ℕ) :
    phase J (fb J + a) = .flood (a / 40) (a % 40 / 5) (a % 5) := by
  have := phase_flood J (a / 40) (a % 40 / 5) (a % 5) (by omega) (by omega)
  rwa [show 40 * (a / 40) + 5 * (a % 40 / 5) + a % 5 = a by omega] at this

/-- The fields of the setup. -/
def fl (o : St) : ℕ × ℕ × Bool × ℕ × ℕ × ℕ × ℕ :=
  (o.c, o.got, o.lone, o.sibP, o.sibD, o.lvP, o.lvD)

/-! ## The critical block -/

/-- **The critical block** `J`: `2 ≤ n ≤ 2 ^ J`, the homes are fixed, and all are awake from its init
step on. -/
structure Crit {n k : ℕ} {R : MRun n k} (H : Home R) (J : ℕ) : Prop where
  hn : 2 ≤ n
  hJ : n ≤ 2 ^ J
  hT : H.T0 ≤ tb J + idleLen J
  aw : ∀ T, idleLen J + wakeLen J ≤ T → T < blockLen J → ∀ v, (R.S (tb J + T) v).stop = false

namespace Crit

variable {n k : ℕ} {R : MRun n k} {H : Home R} {J : ℕ} (C : Crit H J)

include C

theorem dg_pos (x : Fin k) : 0 < H.dg x := by
  have hk := R.hkn
  have hn := C.hn
  obtain ⟨y, hy⟩ := Fintype.exists_ne_of_one_lt_card (by rw [Fintype.card_fin]; omega) x
  obtain ⟨p⟩ := (H.Gr_conn x).preconnected x y
  cases p with
  | nil => exact absurd rfl hy
  | cons h _ => obtain ⟨p, hp, -⟩ := h; omega

/-- The agent at port `0`. -/
noncomputable def f (_ : Crit H J) (x : Fin k) : Fin k :=
  Classical.choose (H.surj (R.G.nb (H.hom x) 0))

theorem f_spec (x : Fin k) : H.hom (C.f x) = R.G.nb (H.hom x) 0 :=
  Classical.choose_spec (H.surj (R.G.nb (H.hom x) 0))

theorem f_ne (x : Fin k) : C.f x ≠ x := by
  intro h
  have := C.f_spec x
  rw [h] at this
  exact R.G.loop _ _ (C.dg_pos x) this.symm

/-- The port at `f x` that leads to the home of `x`. -/
def q (_ : Crit H J) (x : Fin k) : ℕ := R.G.rv (H.hom x) 0

theorem q_spec (x : Fin k) : C.q x < R.G.deg (H.hom (C.f x)) ∧
    R.G.nb (H.hom (C.f x)) (C.q x) = H.hom x := by
  rw [C.f_spec x]
  exact ⟨R.G.rv_lt _ _ (C.dg_pos x), R.G.nb_rv _ _ (C.dg_pos x)⟩

theorem exists_pre {x : Fin k} (hs : Shar C.f x) : ∃ w, Pre R.lab C.f x w := by
  obtain ⟨w, hw, -⟩ := predL_pre R.hlab
    (g := (Finset.univ.filter fun z => C.f z = C.f x).val.map R.lab) (by simp) hs
  exact ⟨w, hw⟩

/-- **The helper** of `x`: the next smaller label with the same `f`, or `f x`. -/
noncomputable def h (x : Fin k) : Fin k :=
  if hs : Shar C.f x then Classical.choose (C.exists_pre hs) else C.f x

theorem h_pre {x : Fin k} (hs : Shar C.f x) : Pre R.lab C.f x (C.h x) := by
  unfold h
  rw [dite_eq_left hs]
  exact Classical.choose_spec (C.exists_pre hs)

theorem h_lone {x : Fin k} (hs : ¬ Shar C.f x) : C.h x = C.f x := by
  unfold h
  rw [dite_eq_right hs]

theorem h_ne (x : Fin k) : x ≠ C.h x := by
  by_cases hs : Shar C.f x
  · exact (C.h_pre hs).2.1.symm
  · rw [C.h_lone hs]; exact (C.f_ne x).symm

omit C in
/-- The record in step `T` of the block. -/
def st (_ : Crit H J) (T : ℕ) (i : Fin k) : St := R.S (tb J + T) i

omit C in
theorem lt_T (_ : Crit H J) (T : ℕ) (h : setupAt J ≤ T + 1) : idleLen J + wakeLen J ≤ T := by
  unfold setupAt at h; omega

theorem P_eq {T : ℕ} (h : setupAt J ≤ T + 1) (i : Fin k) : R.P (tb J + T) i = H.hom i :=
  H.hP _ (by have := C.lt_T T h; have := C.hT; omega) i

/-- The phase, for the record of an agent. -/
theorem ph {T : ℕ} (h : setupAt J ≤ T + 1) (h' : T < blockLen J) (i : Fin k) :
    phase (R.S (tb J + T) i).j (R.S (tb J + T) i).T = phase J T := by
  have := MRun.phase_awake (C.aw T (C.lt_T T h) h' i)
  rwa [clockAt_tb J T h'] at this

/-- The fields after a step. -/
theorem fl_succ {T : ℕ} (h : setupAt J ≤ T + 1) (h' : T < blockLen J) (i : Fin k) :
    fl (C.st (T + 1) i) = fl (act (R.lab i) (R.Mm (tb J + T) i) (R.O (tb J + T) i)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := MRun.flds_awake (C.aw T (C.lt_T T h) h' i)
  unfold fl st
  rw [← Nat.add_assoc, h1, h2, h3, h4, h5, h6, h7]

/-- The plan of an agent in step `T`, by the phase. -/
theorem pl {T : ℕ} (h : setupAt J ≤ T + 1) (h' : T < blockLen J) (i : Fin k) {l : List ℕ}
    (hl : (match phase J T with
      | .wake s => [s % H.dg i]
      | .all => [0]
      | .sweep a b => if (C.st T i).lone = true ∧ (R.lab i).testBit a = b then [0] else []
      | .flood s col job => if (C.st T i).c = col then
          jobPlan { C.st T i with hd := H.dg i } s job else []
      | _ => []) = l) :
    R.X (tb J + T) i = walkOut R.G.deg R.G.nb R.G.rv (H.hom i) [] l := by
  unfold MRun.X exc
  rw [C.P_eq h i, ← hl]
  congr 1
  unfold plan
  have h1 := C.ph h h' i
  have h2 := C.aw T (C.lt_T T h) h' i
  simp only [h1, h2]
  rfl

/-! ## The setup -/

/-- The step in which all are at `f`. -/
theorem all_X {m : ℕ} (hm : m < bitsOf J) (i : Fin k) :
    R.X (tb J + sa J m 0) i = (H.hom (C.f i), [C.q i]) := by
  have h0 := iterLen_pos J
  have h1 := sa_lt hm h0
  rw [C.pl (l := [0]) (by unfold sa; omega) (by unfold blockLen; omega) i
    (by rw [phase_setup hm h0]; rfl), C.f_spec]
  have : 0 < R.G.deg (H.hom i) := C.dg_pos i
  simp [walkOut, this, q]

theorem all_mem {m : ℕ} (hm : m < bitsOf J) {i : Fin k} {x : ℕ × St} :
    x ∈ R.O (tb J + sa J m 0) i ↔
      ∃ a, (a ≠ i ∧ C.f a = C.f i) ∧ (R.lab a, R.M (tb J + sa J m 0) a) = x := by
  rw [MRun.mem_O]
  simp only [C.all_X hm]
  exact exists_congr fun a => and_congr_left fun _ => and_congr_right fun _ => H.inj.eq_iff

theorem all_pred {m : ℕ} (hm : m < bitsOf J) {u x : Fin k} (hu : C.f u = C.f x)
    (hs : Shar C.f x) :
    predL (R.lab u ::ₘ (R.O (tb J + sa J m 0) u).map Prod.fst) (R.lab x) = R.lab (C.h x) := by
  obtain ⟨w, h1, h2⟩ := predL_pre R.hlab
    (g := R.lab u ::ₘ (R.O (tb J + sa J m 0) u).map Prod.fst) (x := x) (f := C.f) (by
      intro l
      rw [Multiset.mem_cons, Multiset.mem_map]
      constructor
      · rintro (rfl | ⟨y, hy, rfl⟩)
        · exact ⟨u, hu, rfl⟩
        · obtain ⟨a, ⟨-, ha⟩, rfl⟩ := (C.all_mem hm).1 hy
          exact ⟨a, ha.trans hu, rfl⟩
      · rintro ⟨z, hz, rfl⟩
        by_cases hzu : z = u
        · exact Or.inl (by rw [hzu])
        · exact Or.inr ⟨_, (C.all_mem hm).2 ⟨z, ⟨hzu, hz.trans hu.symm⟩, rfl⟩, rfl⟩) hs
  rw [← h2, h1.unique R.hlab (C.h_pre hs)]

/-- **After the step in which all are at `f`.** -/
theorem all_res {m : ℕ} (hm : m < bitsOf J) (x : Fin k) :
    (C.st (sa J m 1) x).c = (C.st (sa J m 0) x).c ∧
    ((C.st (sa J m 1) x).lone = true ↔ ¬ Shar C.f x) ∧
    (Shar C.f x → (C.st (sa J m 1) x).got = (C.st (sa J m 0) (C.h x)).c ∧
      (C.st (sa J m 1) (C.h x)).sibP = C.q x ∧ (C.st (sa J m 1) (C.h x)).sibD = H.dg x) := by
  have h0 := iterLen_pos J
  have h1 := sa_lt hm h0
  have hs1 : setupAt J ≤ sa J m 0 + 1 := by unfold sa; omega
  have hs2 : sa J m 0 < blockLen J := by unfold blockLen; omega
  have hsucc : ∀ i, fl (C.st (sa J m 1) i) =
      fl (allStep (R.lab i) (R.Mm (tb J + sa J m 0) i) (R.O (tb J + sa J m 0) i)) := by
    intro i
    have := C.fl_succ hs1 hs2 i
    rw [show sa J m 1 = sa J m 0 + 1 from rfl, this]
    have hp : phase (R.Mm (tb J + sa J m 0) i).j (R.Mm (tb J + sa J m 0) i).T = .all :=
      (C.ph hs1 hs2 i).trans (phase_setup hm h0)
    unfold act
    rw [hp]
  have hcard : ∀ i, (R.O (tb J + sa J m 0) i).card = 0 ↔ ¬ Shar C.f i := by
    intro i
    rw [Multiset.card_eq_zero, Multiset.eq_zero_iff_forall_notMem]
    constructor
    · rintro h ⟨z, hz⟩
      exact h _ ((C.all_mem hm).2 ⟨z, hz, rfl⟩)
    · intro h y hy
      obtain ⟨a, ha, -⟩ := (C.all_mem hm).1 hy
      exact h ⟨a, ha⟩
  have hx := hsucc x
  by_cases hs : Shar C.f x
  · have hpre := C.h_pre hs
    have hs' : Shar C.f (C.h x) := ⟨x, hpre.2.1.symm, hpre.1.symm⟩
    have hw := hsucc (C.h x)
    unfold allStep at hx hw
    rw [ite_eq_right (by rw [hcard]; exact fun h => h hs)] at hx
    rw [ite_eq_right (by rw [hcard]; exact fun h => h hs')] at hw
    simp only [fl, Prod.mk.injEq] at hx hw
    obtain ⟨a1, a2, a3, -⟩ := hx
    obtain ⟨-, -, -, b1, b2, -⟩ := hw
    refine ⟨a1, by rw [a3]; simp [hs], fun _ => ⟨?_, ?_, ?_⟩⟩
    · rw [a2, C.all_pred hm rfl hs]
      refine top_eq (x := (R.lab (C.h x), R.M (tb J + sa J m 0) (C.h x)))
        (Multiset.mem_filter.2 ⟨(C.all_mem hm).2 ⟨_, ⟨hpre.2.1, hpre.1⟩, rfl⟩, rfl⟩) ?_
      intro y hy
      obtain ⟨h2, h3⟩ := Multiset.mem_filter.1 hy
      obtain ⟨a, -, rfl⟩ := (C.all_mem hm).1 h2
      rw [R.hlab h3]; rfl
    all_goals
      first
        | rw [b1]
        | rw [b2]
      refine top_eq (x := (R.lab x, R.M (tb J + sa J m 0) x))
        (Multiset.mem_filter.2 ⟨(C.all_mem hm).2 ⟨_, ⟨hpre.2.1.symm, hpre.1.symm⟩, rfl⟩,
          C.all_pred hm hpre.1 hs⟩) ?_
      intro y hy
      obtain ⟨h2, h3⟩ := Multiset.mem_filter.1 hy
      obtain ⟨a, ⟨ha1, ha2⟩, rfl⟩ := (C.all_mem hm).1 h2
      have hsa : Shar C.f a := ⟨C.h x, ha1.symm, ha2.symm⟩
      have h4 := R.hlab ((C.all_pred hm ha2.symm hsa).symm.trans h3)
      have h5 : a = x := Pre.inj R.hlab (by have := C.h_pre hsa; rwa [h4] at this) hpre
      subst h5
    · show (R.X (tb J + sa J m 0) a).2.headD 0 = _
      rw [C.all_X hm]; rfl
    · show R.G.deg (R.P (tb J + sa J m 0) a) = _
      rw [C.P_eq hs1]; rfl
  · unfold allStep at hx
    rw [ite_eq_left ((hcard x).2 hs)] at hx
    simp only [fl, Prod.mk.injEq] at hx
    exact ⟨hx.1, by rw [hx.2.2.1]; simp [hs], fun h => absurd h hs⟩

/-- Agent `x` goes to `f x` in step `q'` of the sweep. -/
def Goes (x : Fin k) (q' : ℕ) : Prop :=
  ¬ Shar C.f x ∧ (R.lab x).testBit (q' / 2) = decide (q' % 2 = 1)

/-- What `x` and the agent of `f x` learn in the sweep, for the colours `c`. -/
def Known (c : Fin k → ℕ) (o : Fin k → St) (x : Fin k) : Prop :=
  (o x).got = c (C.f x) ∧ (o (C.f x)).lvP = C.q x ∧ (o (C.f x)).lvD = H.dg x

/-- **One step of the sweep.** -/
theorem sweep_step {m q' : ℕ} (hm : m < bitsOf J) (hq : q' < 2 * bitsOf J)
    (hl : ∀ x, (C.st (sa J m (q' + 1)) x).lone = true ↔ ¬ Shar C.f x) (x : Fin k) :
    let o := C.st (sa J m (q' + 1))
    let o' := C.st (sa J m (q' + 2))
    (o' x).c = (o x).c ∧ (o' x).lone = (o x).lone ∧ (o' x).sibP = (o x).sibP ∧
      (o' x).sibD = (o x).sibD ∧ (Shar C.f x → (o' x).got = (o x).got) ∧
      (¬ Shar C.f x → (Known C (fun i => (o i).c) o x ∨ (C.Goes x q' ∧ ¬ C.Goes (C.f x) q')) →
        Known C (fun i => (o i).c) o' x) := by
  intro o o'
  have hi : q' + 1 < iterLen J := by unfold iterLen; omega
  have h1 := sa_lt hm hi
  have hs1 : setupAt J ≤ sa J m (q' + 1) + 1 := by unfold sa; omega
  have hs2 : sa J m (q' + 1) < blockLen J := by unfold blockLen; omega
  have hph : phase J (sa J m (q' + 1)) = .sweep (q' / 2) (decide (q' % 2 = 1)) := by
    rw [phase_setup hm hi]
    unfold iterPhase
    rw [ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel]
  have hX1 : ∀ i, C.Goes i q' → R.X (tb J + sa J m (q' + 1)) i = (H.hom (C.f i), [C.q i]) := by
    intro i hg
    rw [C.pl (l := [0]) hs1 hs2 i (by rw [hph]; exact ite_eq_left ⟨(hl i).2 hg.1, hg.2⟩), C.f_spec]
    have : 0 < R.G.deg (H.hom i) := C.dg_pos i
    simp [walkOut, this, q]
  have hX2 : ∀ i, ¬ C.Goes i q' → R.X (tb J + sa J m (q' + 1)) i = (H.hom i, []) := by
    intro i hg
    rw [C.pl (l := []) hs1 hs2 i
      (by rw [hph]; exact ite_eq_right fun h => hg ⟨(hl i).1 h.1, h.2⟩)]
    rfl
  have hsucc : ∀ i, fl (o' i) =
      fl (sweepStep (R.Mm (tb J + sa J m (q' + 1)) i) (R.O (tb J + sa J m (q' + 1)) i)) := by
    intro i
    have := C.fl_succ hs1 hs2 i
    show fl (C.st (sa J m (q' + 1) + 1) i) = _
    rw [this]
    have hp : phase (R.Mm (tb J + sa J m (q' + 1)) i).j (R.Mm (tb J + sa J m (q' + 1)) i).T =
        .sweep (q' / 2) (decide (q' % 2 = 1)) := (C.ph hs1 hs2 i).trans hph
    unfold act
    rw [hp]
  -- an agent that goes: it sees only the agent of `f`, if that one is at home
  have hO1 : ∀ i, C.Goes i q' → ∀ y ∈ R.O (tb J + sa J m (q' + 1)) i,
      y = (R.lab (C.f i), R.M (tb J + sa J m (q' + 1)) (C.f i)) := by
    intro i hg y hy
    obtain ⟨a, ⟨ha1, ha2⟩, rfl⟩ := MRun.mem_O.1 hy
    rw [hX1 i hg] at ha2
    by_cases hga : C.Goes a q'
    · rw [hX1 a hga] at ha2
      exact absurd ⟨a, ha1, H.inj ha2⟩ hg.1
    · rw [hX2 a hga] at ha2
      rw [H.inj ha2]
  -- an agent at home: it sees only visitors
  have hO2 : ∀ i, ¬ C.Goes i q' → ∀ y ∈ R.O (tb J + sa J m (q' + 1)) i,
      ∃ a, C.Goes a q' ∧ C.f a = i ∧ y = (R.lab a, R.M (tb J + sa J m (q' + 1)) a) := by
    intro i hg y hy
    obtain ⟨a, ⟨ha1, ha2⟩, rfl⟩ := MRun.mem_O.1 hy
    rw [hX2 i hg] at ha2
    by_cases hga : C.Goes a q'
    · rw [hX1 a hga] at ha2
      exact ⟨a, hga, H.inj ha2, rfl⟩
    · rw [hX2 a hga] at ha2
      exact absurd (H.inj ha2) ha1
  have hback1 : ∀ i, C.Goes i q' → (R.Mm (tb J + sa J m (q' + 1)) i).back ≠ [] := by
    intro i hg
    show (R.X (tb J + sa J m (q' + 1)) i).2 ≠ []
    rw [hX1 i hg]; simp
  have hback2 : ∀ i, ¬ C.Goes i q' → (R.Mm (tb J + sa J m (q' + 1)) i).back = [] := by
    intro i hg
    show (R.X (tb J + sa J m (q' + 1)) i).2 = []
    rw [hX2 i hg]
  -- the four fields that do not change, and `got` at home
  have hsame : ∀ i, (o' i).c = (o i).c ∧ (o' i).lone = (o i).lone ∧ (o' i).sibP = (o i).sibP ∧
      (o' i).sibD = (o i).sibD := by
    intro i
    have := hsucc i
    unfold sweepStep at this
    split_ifs at this <;> simp only [fl, Prod.mk.injEq] at this <;>
      exact ⟨this.1, this.2.2.1, this.2.2.2.1, this.2.2.2.2.1⟩
  have hgot : ∀ i, ¬ C.Goes i q' → (o' i).got = (o i).got := by
    intro i hg
    have := hsucc i
    unfold sweepStep at this
    rw [hback2 i hg] at this
    simp only [↓reduceIte] at this
    split_ifs at this <;> simp only [fl, Prod.mk.injEq] at this <;> exact this.2.1
  obtain ⟨e1, e2, e3, e4⟩ := hsame x
  refine ⟨e1, e2, e3, e4, fun hs => hgot x fun hg => hg.1 hs, fun hs hK => ?_⟩
  -- the reading of `x`
  have r1 : (o' x).got = (o (C.f x)).c := by
    by_cases hg : C.Goes x q'
    · have h2 := hsucc x
      unfold sweepStep at h2
      by_cases hc : (R.O (tb J + sa J m (q' + 1)) x).card = 0
      · rw [ite_eq_left hc] at h2
        simp only [fl, Prod.mk.injEq] at h2
        rcases hK with hK | ⟨-, hK⟩
        · exact h2.2.1.trans hK.1
        · exfalso
          have : (R.lab (C.f x), R.M (tb J + sa J m (q' + 1)) (C.f x)) ∈
              R.O (tb J + sa J m (q' + 1)) x :=
            MRun.in_O (C.f_ne x) (by rw [hX1 x hg, hX2 _ hK])
          rw [Multiset.card_eq_zero.1 hc] at this
          simp at this
      · rw [ite_eq_right hc, ite_eq_right (hback1 x hg)] at h2
        simp only [fl, Prod.mk.injEq] at h2
        obtain ⟨y, hy⟩ := exists_of_card hc
        rw [h2.2.1]
        exact top_eq hy fun z hz => by rw [hO1 x hg z hz]; rfl
    · rcases hK with hK | ⟨hK, -⟩
      · exact (hgot x hg).trans hK.1
      · exact absurd hK hg
  -- the note of `f x`
  have r2 : (o' (C.f x)).lvP = C.q x ∧ (o' (C.f x)).lvD = H.dg x := by
    have h2 := hsucc (C.f x)
    unfold sweepStep at h2
    by_cases hg : C.Goes (C.f x) q'
    · have hK' : Known C (fun i => (o i).c) o x := hK.resolve_right fun h => h.2 hg
      rw [ite_eq_right (hback1 _ hg)] at h2
      split_ifs at h2 <;> simp only [fl, Prod.mk.injEq] at h2 <;>
        exact ⟨h2.2.2.2.2.2.1.trans hK'.2.1, h2.2.2.2.2.2.2.trans hK'.2.2⟩
    · by_cases hc : (R.O (tb J + sa J m (q' + 1)) (C.f x)).card = 0
      · rw [ite_eq_left hc] at h2
        simp only [fl, Prod.mk.injEq] at h2
        rcases hK with hK | ⟨hK, -⟩
        · exact ⟨h2.2.2.2.2.2.1.trans hK.2.1, h2.2.2.2.2.2.2.trans hK.2.2⟩
        · exfalso
          have : (R.lab x, R.M (tb J + sa J m (q' + 1)) x) ∈
              R.O (tb J + sa J m (q' + 1)) (C.f x) :=
            MRun.in_O (C.f_ne x).symm (by rw [hX1 x hK, hX2 _ hg])
          rw [Multiset.card_eq_zero.1 hc] at this
          simp at this
      · rw [ite_eq_right hc, ite_eq_left (hback2 _ hg)] at h2
        simp only [fl, Prod.mk.injEq] at h2
        obtain ⟨y, hy⟩ := exists_of_card hc
        have hall : ∀ z ∈ R.O (tb J + sa J m (q' + 1)) (C.f x), C.Goes x q' ∧
            z = (R.lab x, R.M (tb J + sa J m (q' + 1)) x) := by
          intro z hz
          obtain ⟨a, ha1, ha2, rfl⟩ := hO2 _ hg z hz
          have : a = x := by
            by_contra hne
            exact hs ⟨a, hne, ha2⟩
          subst this
          exact ⟨ha1, rfl⟩
        have hgx := (hall y hy).1
        rw [h2.2.2.2.2.2.1, h2.2.2.2.2.2.2]
        constructor
        · refine top_eq hy fun z hz => ?_
          rw [(hall z hz).2]
          show (R.X (tb J + sa J m (q' + 1)) x).2.headD 0 = _
          rw [hX1 x hgx]; rfl
        · refine top_eq hy fun z hz => ?_
          rw [(hall z hz).2]
          show R.G.deg (R.P (tb J + sa J m (q' + 1)) x) = _
          rw [C.P_eq hs1]; rfl
  exact ⟨r1, r2⟩

/-- **After the sweep.** -/
theorem sweep_res {m : ℕ} (hm : m < bitsOf J) : ∀ q' ≤ 2 * bitsOf J, ∀ x,
    let o := C.st (sa J m 1)
    let o' := C.st (sa J m (q' + 1))
    (o' x).c = (o x).c ∧ (o' x).lone = (o x).lone ∧ (o' x).sibP = (o x).sibP ∧
      (o' x).sibD = (o x).sibD ∧ (Shar C.f x → (o' x).got = (o x).got) ∧
      (¬ Shar C.f x → (∃ r < q', C.Goes x r ∧ ¬ C.Goes (C.f x) r) →
        Known C (fun i => (o i).c) o' x) := by
  intro q'
  induction q' with
  | zero => exact fun _ x => ⟨rfl, rfl, rfl, rfl, fun _ => rfl, fun _ ⟨r, hr, _⟩ => by omega⟩
  | succ q' ih =>
    intro hq x
    have ih := ih (by omega)
    have hst := C.sweep_step hm (q' := q') (by omega)
      (fun y => by rw [(ih y).2.1]; exact (C.all_res hm y).2.1) x
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := ih x
    obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hst
    refine ⟨b1.trans a1, b2.trans a2, b3.trans a3, b4.trans a4, fun h => (b5 h).trans (a5 h),
      fun h ⟨r, hr, hg⟩ => ?_⟩
    have hcol : (fun i => (C.st (sa J m (q' + 1)) i).c) = fun i => (C.st (sa J m 1) i).c :=
      funext fun i => (ih i).1
    rw [hcol] at b6
    refine b6 h ?_
    rcases Nat.lt_succ_iff_lt_or_eq.1 hr with h1 | h1
    · exact Or.inl (a6 h ⟨r, h1, hg⟩)
    · exact Or.inr (h1 ▸ hg)

/-- Every agent `x` is served by its helper: the helper knows the way and the degree. -/
def Served (o : Fin k → St) (x : Fin k) : Prop :=
  (Shar C.f x → (o (C.h x)).sibP = C.q x ∧ (o (C.h x)).sibD = H.dg x) ∧
    (¬ Shar C.f x → (o (C.h x)).lvP = C.q x ∧ (o (C.h x)).lvD = H.dg x)

theorem lab_lt (x : Fin k) : R.lab x < 2 ^ bitsOf J := by
  have h1 := R.hlabn x
  have h2 := C.hJ
  have h3 : n ^ 2 ≤ (2 ^ J) ^ 2 := Nat.pow_le_pow_left h2 2
  have h4 : 2 ^ bitsOf J = 16 * (2 ^ J) ^ 2 := by unfold bitsOf; ring
  have h5 : 2 ^ J ≤ (2 ^ J) ^ 2 := Nat.le_self_pow (by decide) _
  have h6 : 0 < 2 ^ J := Nat.two_pow_pos J
  omega

/-- A step of the sweep in which `x` goes and `f x` is at home. -/
theorem exists_go {x : Fin k} (hs : ¬ Shar C.f x) :
    ∃ r < 2 * bitsOf J, C.Goes x r ∧ ¬ C.Goes (C.f x) r := by
  obtain ⟨i, hi⟩ : ∃ i, (R.lab x).testBit i ≠ (R.lab (C.f x)).testBit i := by
    by_contra h
    push Not at h
    exact C.f_ne x (R.hlab (Nat.eq_of_testBit_eq h)).symm
  have hlt : i < bitsOf J := by
    by_contra h
    have hp : 2 ^ bitsOf J ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (not_lt.1 h)
    exact hi (by rw [Nat.testBit_lt_two_pow ((C.lab_lt x).trans_le hp),
      Nat.testBit_lt_two_pow ((C.lab_lt (C.f x)).trans_le hp)])
  cases hb : (R.lab x).testBit i
  · refine ⟨2 * i, by omega, ⟨hs, ?_⟩, fun h => hi ?_⟩
    · rw [show 2 * i / 2 = i by omega, hb]; simp
    · have := h.2
      rw [show 2 * i / 2 = i by omega] at this
      rw [this, hb]; simp
  · refine ⟨2 * i + 1, by omega, ⟨hs, ?_⟩, fun h => hi ?_⟩
    · rw [show (2 * i + 1) / 2 = i by omega, hb]; simp [Nat.add_mod]
    · have := h.2
      rw [show (2 * i + 1) / 2 = i by omega] at this
      rw [this, hb]; simp [Nat.add_mod]

/-- **One setup iteration** is one colour step, and every agent is served after it. -/
theorem iter {m : ℕ} (hm : m < bitsOf J) (x : Fin k) :
    (C.st (sa J (m + 1) 0) x).c =
        cv (bitsOf J) (C.st (sa J m 0) x).c (C.st (sa J m 0) (C.h x)).c ∧
      Served C (C.st (sa J (m + 1) 0)) x := by
  have hi : 2 * bitsOf J + 1 < iterLen J := by unfold iterLen; omega
  have h1 := sa_lt hm hi
  have hs1 : setupAt J ≤ sa J m (2 * bitsOf J + 1) + 1 := by unfold sa; omega
  have hs2 : sa J m (2 * bitsOf J + 1) < blockLen J := by unfold blockLen; omega
  have hsucc : ∀ i, fl (C.st (sa J (m + 1) 0) i) =
      fl { R.Mm (tb J + sa J m (2 * bitsOf J + 1)) i with
        c := cv (bitsOf J) (C.st (sa J m (2 * bitsOf J + 1)) i).c
          (C.st (sa J m (2 * bitsOf J + 1)) i).got } := by
    intro i
    have := C.fl_succ hs1 hs2 i
    rw [show sa J (m + 1) 0 = sa J m (2 * bitsOf J + 1) + 1 by
      unfold sa; rw [Nat.succ_mul]; unfold iterLen; omega, this]
    have hp : phase (R.Mm (tb J + sa J m (2 * bitsOf J + 1)) i).j
        (R.Mm (tb J + sa J m (2 * bitsOf J + 1)) i).T = .upd := by
      refine (C.ph hs1 hs2 i).trans ?_
      rw [phase_setup hm hi]
      unfold iterPhase
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    have hj : (R.Mm (tb J + sa J m (2 * bitsOf J + 1)) i).j = J := by
      have := MRun.clk _ i (C.aw _ (C.lt_T _ hs1) hs2 i)
      rw [clockAt_tb J _ hs2] at this
      exact congrArg Prod.fst this
    unfold act
    rw [hp]
    dsimp only
    rw [hj]
    rfl
  have hsw := C.sweep_res hm (2 * bitsOf J) le_rfl
  have hx := hsucc x
  have hw := hsucc (C.h x)
  simp only [fl, Prod.mk.injEq] at hx hw
  obtain ⟨a1, -⟩ := hx
  obtain ⟨-, -, -, b1, b2, b3, b4⟩ := hw
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := hsw x
  have hall := C.all_res hm x
  constructor
  · rw [a1, c1, hall.1]
    congr 1
    by_cases hs : Shar C.f x
    · rw [c5 hs, (hall.2.2 hs).1]
    · rw [(c6 hs (C.exists_go hs)).1, C.h_lone hs]
      exact (C.all_res hm (C.f x)).1
  · constructor
    · intro hs
      obtain ⟨-, d1, d2⟩ := hall.2.2 hs
      obtain ⟨-, -, e1, e2, -⟩ := hsw (C.h x)
      exact ⟨(b1.trans e1).trans d1, (b2.trans e2).trans d2⟩
    · intro hs
      obtain ⟨-, d1, d2⟩ := c6 hs (C.exists_go hs)
      rw [← C.h_lone hs] at d1 d2
      exact ⟨b3.trans d1, b4.trans d2⟩

/-- **The setup**: fewer than 8 colours, different at `x` and `h x`, and every agent is served. -/
theorem setup (x : Fin k) : (C.st (fb J) x).c < 8 ∧ (C.st (fb J) x).c ≠ (C.st (fb J) (C.h x)).c ∧
    Served C (C.st (fb J)) x := by
  have hF : fb J = sa J (bitsOf J) 0 := rfl
  have h0 : ∀ i, (C.st (sa J 0 0) i).c = R.lab i := by
    intro i
    have hs1 : setupAt J ≤ (idleLen J + wakeLen J) + 1 := le_rfl
    have hs2 : idleLen J + wakeLen J < blockLen J := by unfold blockLen setupAt; omega
    have := C.fl_succ hs1 hs2 i
    have hp : phase (R.Mm (tb J + (idleLen J + wakeLen J)) i).j
        (R.Mm (tb J + (idleLen J + wakeLen J)) i).T = .init :=
      (C.ph hs1 hs2 i).trans (phase_init J)
    unfold act at this
    rw [hp] at this
    rw [show sa J 0 0 = idleLen J + wakeLen J + 1 by unfold sa setupAt; omega]
    exact congrArg Prod.fst this
  have hc := colours_final C.h (bitsOf J) (by unfold bitsOf; omega)
    (fun m i => (C.st (sa J m 0) i).c) (fun i => by rw [h0]; exact C.lab_lt i)
    (fun i => by rw [h0, h0]; exact fun e => C.h_ne i (R.hlab e))
    (fun m i hm => (C.iter hm i).1) x
  rw [hF]
  refine ⟨hc.1, hc.2, ?_⟩
  have h4 : bitsOf J = (bitsOf J - 1) + 1 := by unfold bitsOf; omega
  have := (C.iter (m := bitsOf J - 1) (by omega) x).2
  rwa [← h4] at this

/-! ## The flood -/

omit C in
theorem fb_lt (_ : Crit H J) {a : ℕ} (ha : a < floodLen J) :
    setupAt J ≤ fb J + a + 1 ∧ fb J + a < blockLen J := by
  unfold fb blockLen
  omega

/-- The setup fields do not change in the flood. -/
theorem flood_fl (i : Fin k) : ∀ a < floodLen J, fl (C.st (fb J + a) i) = fl (C.st (fb J) i)
  | 0, _ => rfl
  | a + 1, ha => by
    obtain ⟨h1, h2⟩ := C.fb_lt (a := a) (by omega)
    rw [← flood_fl i a (by omega)]
    have := C.fl_succ h1 h2 i
    have hp : phase (R.Mm (tb J + (fb J + a)) i).j (R.Mm (tb J + (fb J + a)) i).T =
        .flood (a / 40) (a % 40 / 5) (a % 5) := (C.ph h1 h2 i).trans (phase_flood' J a)
    unfold act at this
    rw [hp] at this
    exact this

/-- An agent of another colour is at home. -/
theorem flood_home {s c b : ℕ} (hc : c < 8) (hb : b < 5) (hs : 40 * s + 5 * c + b < floodLen J)
    {y : Fin k} (hy : (C.st (fb J) y).c ≠ c) :
    (R.X (tb J + (fb J + (40 * s + 5 * c + b))) y).1 = H.hom y := by
  obtain ⟨h1, h2⟩ := C.fb_lt hs
  have hf := congrArg Prod.fst (C.flood_fl y _ hs)
  rw [C.pl (l := []) h1 h2 y (by
    rw [phase_flood J s c b hc hb]
    exact ite_eq_right fun h => hy (hf.symm.trans h))]
  rfl

/-- An agent does the jobs of its colour. -/
theorem flood_job {s b : ℕ} {e : Fin k} (hc : (C.st (fb J) e).c < 8) (hb : b < 5)
    (hs : 40 * s + 5 * (C.st (fb J) e).c + b < floodLen J) :
    R.X (tb J + (fb J + (40 * s + 5 * (C.st (fb J) e).c + b))) e =
      walkOut R.G.deg R.G.nb R.G.rv (H.hom e) []
        (jobPlan { C.st (fb J) e with hd := H.dg e } s b) := by
  obtain ⟨h1, h2⟩ := C.fb_lt hs
  have hf := C.flood_fl e _ hs
  refine C.pl h1 h2 e ?_
  rw [phase_flood J s _ b hc hb]
  simp only [fl, Prod.mk.injEq] at hf
  obtain ⟨f1, -, -, f2, f3, f4, f5⟩ := hf
  refine (ite_eq_left f1).trans ?_
  rcases b with _ | _ | _ | _ | _ <;> simp only [jobPlan, f2, f3, f4, f5]

omit C in
/-- The largest label heard in step `a` of the flood. -/
theorem mx_flood (_ : Crit H J) {a a' : ℕ} (h : a ≤ a') (i : Fin k) :
    (R.S (tb J + (fb J + a)) i).mx ≤ (R.S (tb J + (fb J + a')) i).mx :=
  MRun.mx_mono (by omega) i

/-- **One hop of the flood**: `x` hears from an informed neighbour within `deg x` slots. -/
theorem hop {B s : ℕ} {x y : Fin k} (hadj : H.Gr.Adj y x) (hs : s + H.dg x ≤ 3 * n)
    (hy : B ≤ (R.S (tb J + (fb J + 40 * s)) y).mx) :
    B ≤ (R.S (tb J + (fb J + 40 * (s + H.dg x))) x).mx := by
  obtain ⟨p, hp, hpx⟩ := hadj.symm
  obtain ⟨s', h1, h2, h3⟩ := Home.exists_slot s (H.dg x) p hp
  have hfl : ∀ c < 8, ∀ b < 5, 40 * s' + 5 * c + b < floodLen J := by
    intro c hc b hb
    have := C.hJ
    unfold floodLen; omega
  obtain ⟨-, hne, hsv⟩ := C.setup x
  obtain ⟨e, he, hey⟩ := exists_scanner (fun i => (C.st (fb J) i).c) C.h x y hne
  have hc8 := (C.setup e).1
  have hdx : 0 < H.dg x := C.dg_pos x
  have hp' : p < R.G.deg (H.hom x) := hp
  -- meeting `y` at home, in the job `b`
  have meet : ∀ b < 5, ∀ u v : Fin k, (C.st (fb J) v).c ≠ (C.st (fb J) e).c → (u = e ∨ u = v) →
      (R.X (tb J + (fb J + (40 * s' + 5 * (C.st (fb J) e).c + b))) e).1 = H.hom v →
      ∀ w, (w = e ∨ w = v) →
      (R.S (tb J + (fb J + (40 * s' + 5 * (C.st (fb J) e).c + b))) u).mx ≤
        (R.S (tb J + (fb J + (40 * s' + 5 * (C.st (fb J) e).c + b) + 1)) w).mx := by
    intro b hb u v hv hu hX w hw
    have hh := C.flood_home hc8 hb (hfl _ hc8 b hb) hv
    refine MRun.mx_share ?_
    rcases hu with rfl | rfl <;> rcases hw with rfl | rfl <;> first
      | rfl
      | exact hX.trans hh.symm
      | exact hh.trans hX.symm
  have hy1 : ∀ b, B ≤ (R.S (tb J + (fb J + (40 * s' + 5 * (C.st (fb J) e).c + b))) y).mx :=
    fun b => hy.trans (C.mx_flood (by omega) y)
  by_cases hex : e = x
  · -- `x` polls its own port
    subst hex
    have hX := C.flood_job (s := s') (b := 0) hc8 (by omega) (hfl _ hc8 0 (by omega))
    have hj : jobPlan { C.st (fb J) e with hd := H.dg e } s' 0 = [p] := by
      show [s' % H.dg e] = [p]
      rw [h3]
    rw [hj] at hX
    have := meet 0 (by omega) y y hey.symm (Or.inr rfl)
      (by rw [hX]; simp [walkOut, hp', hpx]) e (Or.inl rfl)
    refine ((hy1 0).trans this).trans ?_
    exact MRun.mx_mono (by omega) e
  · -- the helper polls the port of `x`, and tells `x`
    have he : e = C.h x := he.resolve_left hex
    have hxe : (C.st (fb J) x).c ≠ (C.st (fb J) e).c := by rw [he]; exact hne
    obtain ⟨q1, q2⟩ := C.q_spec x
    have tell : ∀ b b', b < b' → b' < 5 →
        (R.X (tb J + (fb J + (40 * s' + 5 * (C.st (fb J) e).c + b))) e).1 = H.hom y →
        (R.X (tb J + (fb J + (40 * s' + 5 * (C.st (fb J) e).c + b'))) e).1 = H.hom x →
        B ≤ (R.S (tb J + (fb J + 40 * (s + H.dg x))) x).mx := by
      intro b b' hbb hb' e1 e2
      have m1 := meet b (by omega) y y hey.symm (Or.inr rfl) e1 e (Or.inl rfl)
      have m2 := meet b' hb' e x hxe (Or.inl rfl) e2 x (Or.inr rfl)
      refine ((hy1 b).trans m1).trans (le_trans (MRun.mx_mono (by omega) e) (m2.trans ?_))
      exact MRun.mx_mono (by omega) x
    by_cases hsh : Shar C.f x
    · obtain ⟨g1, g2⟩ := hsv.1 hsh
      rw [← he] at g1 g2
      have hfe : C.f e = C.f x := by rw [he]; exact (C.h_pre hsh).1
      have he0 : 0 < R.G.deg (H.hom e) := C.dg_pos e
      have hnb : R.G.nb (H.hom e) 0 = H.hom (C.f x) := by rw [← hfe, C.f_spec]
      have j1 : jobPlan { C.st (fb J) e with hd := H.dg e } s' 1 = [0, C.q x, p] := by
        simp only [jobPlan, g1, g2, h3]
        exact ite_eq_right (by omega)
      have j3 : jobPlan { C.st (fb J) e with hd := H.dg e } s' 3 = [0, C.q x] := by
        simp only [jobPlan, g1, g2]
        exact ite_eq_right (by omega)
      refine tell 1 3 (by omega) (by omega) ?_ ?_
      · rw [C.flood_job hc8 (by omega) (hfl _ hc8 1 (by omega)), j1]
        simp [walkOut, he0, hnb, q1, q2, hp', hpx]
      · rw [C.flood_job hc8 (by omega) (hfl _ hc8 3 (by omega)), j3]
        simp [walkOut, he0, hnb, q1, q2]
    · obtain ⟨g1, g2⟩ := hsv.2 hsh
      rw [← he] at g1 g2
      have hfe : e = C.f x := by rw [he, C.h_lone hsh]
      rw [← hfe] at q1 q2
      have j2 : jobPlan { C.st (fb J) e with hd := H.dg e } s' 2 = [C.q x, p] := by
        simp only [jobPlan, g1, g2, h3]
        exact ite_eq_right (by omega)
      have j4 : jobPlan { C.st (fb J) e with hd := H.dg e } s' 4 = [C.q x] := by
        simp only [jobPlan, g1, g2]
        exact ite_eq_right (by omega)
      refine tell 2 4 (by omega) (by omega) ?_ ?_
      · rw [C.flood_job hc8 (by omega) (hfl _ hc8 2 (by omega)), j2]
        simp [walkOut, q1, q2, hp', hpx]
      · rw [C.flood_job hc8 (by omega) (hfl _ hc8 4 (by omega)), j4]
        simp [walkOut, q1, q2]

/-- **All have heard the largest label** after block `J`. -/
theorem elected (z : Fin k) {τ : ℕ} (hτ : tb J + blockLen J ≤ τ) (v : Fin k) :
    R.lab z ≤ (R.S τ v).mx := by
  have key := flood H.Gr (H.Gr_conn z)
    (fun s x => s ≤ 3 * n → R.lab z ≤ (R.S (tb J + (fb J + 40 * s)) x).mx) z
    (fun _ => by
      have h1 : fb J = idleLen J + wakeLen J + setupLen J + 1 := by unfold fb setupAt; omega
      rw [h1]
      exact MRun.lab_le_mx (R := R) (tb J + (idleLen J + wakeLen J + setupLen J)) z)
    (fun s t x hst h ht => (h (by omega)).trans (C.mx_flood (by omega) x))
    (fun s x y hadj h hs => by
      rw [Home.Gr_degree] at hs ⊢
      exact C.hop hadj hs (h (by omega))) v
  have hk := R.hkn
  rw [Fintype.card_fin] at key
  refine (key (by omega)).trans (MRun.mx_mono ?_ v)
  have := C.hJ
  have : blockLen J = fb J + floodLen J := rfl
  have : floodLen J = (3 * 2 ^ J + 1) * 40 := rfl
  omega

end Crit

end MobilityMatters.Survey.LeaderElectionAgents.Linear

module

public import MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeAHDests

@[expose] public section

/-!
# Algorithm `A_H`: runs under round robin, and class 2.1 (13 Nov 2026, session 3)

Everything here is for every dimension `d`; the facts about the moves that are used are
collected as hypotheses in `ShapeFacts d` (proved for `d = 3` in `HypercubeAHQ3Bound.lean`).

* `rrAct σ hk t = σ (t mod k)`: round robin, abstractly; `rrAct_epoch`: every window of `k`
  rounds is an epoch, `rrAct_window_inj`.
* `IsRun pos act`: the active robot lands in `ahNext` of the occupied set, the others stay.
  `exec_isRun`: **every execution of the engine** (`HExecution`, variant `hypercube-rr`, rule
  `ahRule`) is one, with `act = rrAct π`.
* The shapes `IsP2` (class 2.1: two adjacent nodes), `IsP3` (class 3.3: a path of three nodes),
  `IsD2` (class 2.2: two nodes at distance two).
* **`P2_gathers`**: from two adjacent occupied nodes `x, y`, if the robots on `y` are exactly
  the robots active in `[t₀, t₁)` (the round-robin order lists all of them before all robots on
  `x`), everybody is on `x` at `t₁`.
* **`gathers_of_P2`** (the two-block property): from a start that is neither a `P₂` nor a
  `P₃`, if a run ever reaches class 2.1 at round `t`, all robots are on one node by round
  `t + k`.  The first entry into class 2.1 comes from class 2.2 (a lone robot arrives at an
  empty node, and it was activated last) or from class 3.3 (which was itself entered from
  class 2.2 less than an epoch before, and in which every robot on the centre was activated
  after every robot still on an end).
* `epochsWithin_le`: under a sequential schedule `m` epochs need `m k` rounds.
* `not_unsolvable`: the starts of `solvableStart_hypercube_rr` are not `P₂`, not `P₃`, and do
  not fill the cube.
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeAH

open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Schedule

variable {d k : ℕ}

/-! ## Round robin -/

/-- Round robin, abstractly: the robot `σ (t mod k)` is active in round `t`. -/
def rrAct (σ : Equiv.Perm (Fin k)) (hk : 0 < k) (t : ℕ) : Fin k := σ ⟨t % k, Nat.mod_lt _ hk⟩

theorem rrAct_window_inj (σ : Equiv.Perm (Fin k)) (hk : 0 < k) {s t t' : ℕ} (ht : s ≤ t)
    (ht' : t < s + k) (hu : s ≤ t') (hu' : t' < s + k) (h : rrAct σ hk t = rrAct σ hk t') :
    t = t' := by
  have hm : t % k = t' % k := Fin.mk.inj_iff.1 (σ.injective h)
  rcases le_total t t' with hle | hle
  · have h0 : (t' - t) % k = 0 := Nat.sub_mod_eq_zero_of_mod_eq hm.symm
    rw [Nat.mod_eq_of_lt (by omega)] at h0
    omega
  · have h0 : (t - t') % k = 0 := Nat.sub_mod_eq_zero_of_mod_eq hm
    rw [Nat.mod_eq_of_lt (by omega)] at h0
    omega

/-- Every robot is active in every window of `k` rounds. -/
theorem rrAct_cover (σ : Equiv.Perm (Fin k)) (hk : 0 < k) (s : ℕ) (r : Fin k) :
    ∃ t, s ≤ t ∧ t < s + k ∧ rrAct σ hk t = r := by
  let f : Fin k → Fin k := fun i => rrAct σ hk (s + i)
  have hf : Function.Injective f := fun i j hij => by
    have := rrAct_window_inj σ hk (s := s) (t := s + i) (t' := s + j) (by omega)
      (by have := i.isLt; omega) (by omega) (by have := j.isLt; omega) hij
    exact Fin.ext (by omega)
  obtain ⟨i, hi⟩ := Finite.surjective_of_injective hf r
  exact ⟨s + i, by omega, by have := i.isLt; omega, hi⟩

/-! ## Runs -/

/-- A run: the active robot lands in `ahNext` of the occupied set, the others stay. -/
structure IsRun (pos : ℕ → Fin k → W d) (act : ℕ → Fin k) : Prop where
  lands : ∀ t, pos (t + 1) (act t) ∈ ahNext (occ (pos t)) (pos t (act t))
  stays : ∀ t r, r ≠ act t → pos (t + 1) r = pos t r

/-- A move changes the occupied set into `insert q S` or `insert q (S.erase p)`. -/
theorem occ_update' (c : Fin k → W d) (a : Fin k) (q : W d) :
    occ (Function.update c a q) = insert q (occ c) ∨
      occ (Function.update c a q) = insert q ((occ c).erase (c a)) := by
  by_cases h : ∃ r, r ≠ a ∧ c r = c a
  · left
    obtain ⟨r0, hr0, hr0a⟩ := h
    ext x
    rw [mem_occ, Finset.mem_insert, mem_occ]
    constructor
    · rintro ⟨r, rfl⟩
      by_cases hr : r = a
      · subst hr; left; simp
      · right; exact ⟨r, by rw [Function.update_of_ne hr]⟩
    · rintro (rfl | ⟨r, rfl⟩)
      · exact ⟨a, by simp⟩
      · by_cases hr : r = a
        · subst hr; exact ⟨r0, by rw [Function.update_of_ne hr0, hr0a]⟩
        · exact ⟨r, by rw [Function.update_of_ne hr]⟩
  · right
    push Not at h
    ext x
    rw [mem_occ, Finset.mem_insert, Finset.mem_erase, mem_occ]
    constructor
    · rintro ⟨r, rfl⟩
      by_cases hr : r = a
      · subst hr; left; simp
      · right; rw [Function.update_of_ne hr]; exact ⟨h r hr, r, rfl⟩
    · rintro (rfl | ⟨hx, r, rfl⟩)
      · exact ⟨a, by simp⟩
      · have hr : r ≠ a := fun e => hx (by rw [e])
        exact ⟨r, by rw [Function.update_of_ne hr]⟩

section run

variable {pos : ℕ → Fin k → W d} {act : ℕ → Fin k}

theorem IsRun.update (h : IsRun pos act) (t : ℕ) :
    pos (t + 1) = Function.update (pos t) (act t) (pos (t + 1) (act t)) := by
  funext r
  by_cases hr : r = act t
  · subst hr; simp
  · rw [Function.update_of_ne hr, h.stays t r hr]

theorem IsRun.occ_step (h : IsRun pos act) (t : ℕ) :
    occ (pos (t + 1)) = insert (pos (t + 1) (act t)) (occ (pos t)) ∨
      occ (pos (t + 1)) = insert (pos (t + 1) (act t)) ((occ (pos t)).erase (pos t (act t))) := by
  have e := h.update t
  have := occ_update' (pos t) (act t) (pos (t + 1) (act t))
  rw [← e] at this
  exact this

/-- A robot not activated in `[s, v)` has not moved. -/
theorem IsRun.idle (h : IsRun pos act) {s v : ℕ} (hsv : s ≤ v) (r : Fin k)
    (hr : ∀ u, s ≤ u → u < v → act u ≠ r) : pos v r = pos s r := by
  induction v, hsv using Nat.le_induction with
  | base => rfl
  | succ v hle ih =>
    rw [h.stays v r (fun e => hr v hle (by omega) e.symm),
      ih (fun u h1 h2 => hr u h1 (by omega))]

/-- **Gathered robots stay gathered.** -/
theorem IsRun.gathered_stays (h : IsRun pos act) {t : ℕ} {x : W d} (hx : ∀ r, pos t r = x) :
    ∀ t', t ≤ t' → ∀ r, pos t' r = x := by
  intro t' ht'
  induction t', ht' using Nat.le_induction with
  | base => exact hx
  | succ t' _ ih =>
    intro r
    by_cases hr : r = act t'
    · have hocc : (occ (pos t')).card ≤ 1 := by
        apply Finset.card_le_one.2
        intro a ha b hb
        obtain ⟨i, rfl⟩ := (mem_occ _ _).1 ha
        obtain ⟨j, rfl⟩ := (mem_occ _ _).1 hb
        rw [ih i, ih j]
      have hl := h.lands t'
      rw [ahNext_gathered hocc, Finset.mem_singleton] at hl
      rw [hr, hl, ih]
    · rw [h.stays t' r hr, ih]

/-- An occupied set with at most one node: everybody is on one node. -/
theorem gathered_of_card (hk : 0 < k) (c : Fin k → W d) (h : (occ c).card ≤ 1) :
    ∀ r, c r = c ⟨0, hk⟩ := fun r =>
  Finset.card_le_one.1 h _ ((mem_occ _ _).2 ⟨r, rfl⟩) _ ((mem_occ _ _).2 ⟨_, rfl⟩)

end run

/-! ## Shapes -/

/-- Class 2.1: two adjacent nodes. -/
def IsP2 (S : Finset (W d)) : Prop := ∃ x j, S = {x, flip x j}

/-- Class 3.3: a path of three nodes, with centre `c`. -/
def IsP3 (S : Finset (W d)) : Prop := ∃ c i j, i ≠ j ∧ S = {c, flip c i, flip c j}

/-- Two nodes at distance two. -/
def Dist2 (u v : W d) : Prop := ∃ a b, a ≠ b ∧ v = flip (flip u a) b

/-- Class 2.2: two nodes at distance two. -/
def IsD2 (S : Finset (W d)) : Prop := ∃ u v, Dist2 u v ∧ S = {u, v}

theorem flip_comm (x : W d) (a b : Fin d) : flip (flip x a) b = flip (flip x b) a := by
  funext i
  unfold flip
  cases x i <;> cases unitW a i <;> cases unitW b i <;> rfl

theorem flip_diff {x : W d} {i j : Fin d} (h : x i ≠ flip x j i) : i = j := by
  by_contra hij
  exact h (flip_apply_ne x hij).symm

theorem Dist2.diff {u v : W d} (h : Dist2 u v) : ∃ a b, a ≠ b ∧ u a ≠ v a ∧ u b ≠ v b := by
  obtain ⟨a, b, hab, rfl⟩ := h
  refine ⟨a, b, hab, ?_, ?_⟩
  · rw [flip_apply_ne _ hab, flip_apply_self]; cases u a <;> simp
  · rw [flip_apply_self, flip_apply_ne _ (Ne.symm hab)]; cases u b <;> simp

theorem Dist2.ne {u v : W d} (h : Dist2 u v) : u ≠ v := by
  rintro rfl
  obtain ⟨a, _, _, ha, _⟩ := h.diff
  exact ha rfl

theorem not_dist2_flip (x : W d) (j : Fin d) : ¬ Dist2 x (flip x j) := fun h => by
  obtain ⟨a, b, hab, ha, hb⟩ := h.diff
  exact hab ((flip_diff ha).trans (flip_diff hb).symm)

theorem not_dist2_flip' (x : W d) (j : Fin d) : ¬ Dist2 (flip x j) x := fun h => by
  obtain ⟨a, b, hab, ha, hb⟩ := h.diff
  exact hab ((flip_diff (Ne.symm ha)).trans (flip_diff (Ne.symm hb)).symm)

/-- Two nodes at distance two never contain a node and its neighbour. -/
theorem pair_dist2_absurd {u v x : W d} {j : Fin d} (huv : Dist2 u v)
    (hx : x ∈ ({u, v} : Finset (W d))) (hy : flip x j ∈ ({u, v} : Finset (W d))) : False := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with h' | h'
  · exact flip_ne _ _ h'
  · rw [← h'] at huv; exact not_dist2_flip _ _ huv
  · rw [← h'] at huv; exact not_dist2_flip' _ _ huv
  · exact flip_ne _ _ h'

theorem card_P2 (x : W d) (j : Fin d) : ({x, flip x j} : Finset (W d)).card = 2 :=
  Finset.card_pair (flip_ne x j).symm

theorem card_P3 (c : W d) {i j : Fin d} (hij : i ≠ j) :
    ({c, flip c i, flip c j} : Finset (W d)).card = 3 := by
  rw [Finset.card_insert_of_notMem, Finset.card_pair]
  · exact fun e => hij (flip_injective c e)
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨(flip_ne c i).symm, (flip_ne c j).symm⟩

theorem IsP2.adj {S : Finset (W d)} (h : IsP2 S) {u v : W d} (hu : u ∈ S) (hv : v ∈ S)
    (huv : u ≠ v) : ∃ j, v = flip u j := by
  obtain ⟨x, j, rfl⟩ := h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
  · exact absurd rfl huv
  · exact ⟨j, rfl⟩
  · exact ⟨j, (flip_flip _ j).symm⟩
  · exact absurd rfl huv

theorem IsP2.card {S : Finset (W d)} (h : IsP2 S) : S.card = 2 := by
  obtain ⟨x, j, rfl⟩ := h; exact card_P2 x j

/-! ## The facts about the moves that the class-2.1 argument uses -/

/-- The facts about `ahNext` used below (proved for `d = 3` by `decide`, `shapeFacts3`):
class 2.1 (each robot's only move is onto the other node), class 3.3 (every robot's only
destination is the centre), and the entries into classes 2.1 and 3.3. -/
structure ShapeFacts (d : ℕ) : Prop where
  P2 : ∀ {S : Finset (W d)} {p : W d} {j : Fin d}, S.card = 2 → p ∈ S → flip p j ∈ S →
    ahNext S p = {flip p j}
  P3 : ∀ {c : W d} {i j : Fin d}, i ≠ j → ∀ u ∈ ({c, flip c i, flip c j} : Finset (W d)),
    ahNext {c, flip c i, flip c j} u = {c}
  entry : ∀ {S S' : Finset (W d)} {p q : W d}, p ∈ S → q ∈ ahNext S p →
    (S' = insert q S ∨ S' = insert q (S.erase p)) → S' ≠ S →
    (IsP3 S' → IsD2 S ∧ q ∉ S) ∧ (IsP2 S' → (IsD2 S ∧ q ∉ S) ∨ (IsP3 S ∧ q ∈ S))

/-! ## Class 2.1 -/

section P2

variable {pos : ℕ → Fin k → W d} {act : ℕ → Fin k}

/-- **Class 2.1 with two blocks gathers.**  At `t₀` the occupied nodes are `x` and
`y = flip x j`; the robots on `y` are exactly those active in `[t₀, t₁)`, each once.  Then at
`t₁` every robot is on `x`. -/
theorem P2_gathers (F : ShapeFacts d) (h : IsRun pos act) {t₀ t₁ : ℕ} (ht : t₀ ≤ t₁)
    (hinj : ∀ t t', t₀ ≤ t → t < t₁ → t₀ ≤ t' → t' < t₁ → act t = act t' → t = t')
    {x : W d} {j : Fin d} (hocc : occ (pos t₀) = {x, flip x j})
    (hblock : ∀ r, pos t₀ r = flip x j ↔ ∃ t, t₀ ≤ t ∧ t < t₁ ∧ act t = r) :
    ∀ r, pos t₁ r = x := by
  have hin : ∀ r, pos t₀ r = x ∨ pos t₀ r = flip x j := fun r => by
    have : pos t₀ r ∈ occ (pos t₀) := (mem_occ _ _).2 ⟨r, rfl⟩
    rw [hocc] at this; simpa using this
  obtain ⟨r0, hr0⟩ : ∃ r, pos t₀ r = x := (mem_occ _ _).1 (by rw [hocc]; simp)
  have inv : ∀ v, t₀ ≤ v → v ≤ t₁ → ∀ r,
      ((∃ t, t₀ ≤ t ∧ t < v ∧ act t = r) → pos v r = x) ∧
      ((¬ ∃ t, t₀ ≤ t ∧ t < v ∧ act t = r) → pos v r = pos t₀ r) := by
    intro v hv
    induction v, hv using Nat.le_induction with
    | base =>
      intro _ r
      exact ⟨fun ⟨t, h1, h2, _⟩ => absurd h2 (by omega), fun _ => rfl⟩
    | succ v hv ih =>
      intro hv1 r
      have ih := ih (by omega)
      have ha0 : pos t₀ (act v) = flip x j := (hblock (act v)).2 ⟨v, hv, by omega, rfl⟩
      have hna : ¬ ∃ t, t₀ ≤ t ∧ t < v ∧ act t = act v := fun ⟨t, h1, h2, h3⟩ => by
        have := hinj t v h1 (by omega) hv (by omega) h3
        omega
      have hav : pos v (act v) = flip x j := by rw [(ih (act v)).2 hna, ha0]
      have hr0v : pos v r0 = x := by
        by_cases hc : ∃ t, t₀ ≤ t ∧ t < v ∧ act t = r0
        · exact (ih r0).1 hc
        · rw [(ih r0).2 hc, hr0]
      have hS : occ (pos v) = {x, flip x j} := by
        apply Finset.Subset.antisymm
        · intro z hz
          obtain ⟨r', rfl⟩ := (mem_occ _ _).1 hz
          by_cases hc : ∃ t, t₀ ≤ t ∧ t < v ∧ act t = r'
          · rw [(ih r').1 hc]; simp
          · rw [(ih r').2 hc]; rcases hin r' with e | e <;> rw [e] <;> simp
        · intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact (mem_occ _ _).2 ⟨r0, hr0v⟩
          · exact (mem_occ _ _).2 ⟨_, hav⟩
      have hmove : pos (v + 1) (act v) = x := by
        have hl := h.lands v
        rw [hS, hav] at hl
        have hx : flip (flip x j) j = x := flip_flip x j
        rw [F.P2 (card_P2 x j) (by simp) (by rw [hx]; simp), Finset.mem_singleton, hx] at hl
        exact hl
      by_cases hr : r = act v
      · rw [hr]
        exact ⟨fun _ => hmove, fun hc => absurd ⟨v, hv, by omega, rfl⟩ hc⟩
      · have hst := h.stays v r hr
        constructor
        · rintro ⟨t, h1, h2, h3⟩
          rw [hst]
          apply (ih r).1
          refine ⟨t, h1, ?_, h3⟩
          rcases Nat.lt_succ_iff_lt_or_eq.1 h2 with h2 | h2
          · exact h2
          · exact absurd (by rw [← h3, h2]) hr
        · intro hc
          rw [hst]
          apply (ih r).2
          rintro ⟨t, h1, h2, h3⟩
          exact hc ⟨t, h1, by omega, h3⟩
  intro r
  by_cases hc : ∃ t, t₀ ≤ t ∧ t < t₁ ∧ act t = r
  · exact (inv t₁ ht le_rfl r).1 hc
  · rw [(inv t₁ ht le_rfl r).2 hc]
    rcases hin r with e | e
    · exact e
    · exact absurd ((hblock r).1 e) hc

/-- **Every entry into class 2.1 has two blocks, so the run gathers within `k` rounds.**
From a start that is neither a `P₂` nor a `P₃`, under round robin: if the occupied nodes are a
`P₂` at round `t`, all robots are on one node at some round `T ≤ t + k`. -/
theorem gathers_of_P2 (F : ShapeFacts d) {σ : Equiv.Perm (Fin k)} {hk : 0 < k}
    {pos : ℕ → Fin k → W d} (h : IsRun pos (rrAct σ hk))
    (h0 : ¬ IsP2 (occ (pos 0))) (h0' : ¬ IsP3 (occ (pos 0))) {t : ℕ}
    (ht : IsP2 (occ (pos t))) : ∃ T, T ≤ t + k ∧ ∃ x, ∀ r, pos T r = x := by
  classical
  have hex : ∃ t, IsP2 (occ (pos t)) := ⟨t, ht⟩
  set t₀ := Nat.find hex with ht₀def
  have hP2 : IsP2 (occ (pos t₀)) := Nat.find_spec hex
  have ht₀t : t₀ ≤ t := Nat.find_min' hex ht
  have ht₀0 : t₀ ≠ 0 := fun e => h0 (by rw [← e]; exact hP2)
  obtain ⟨s, hs⟩ : ∃ s, t₀ = s + 1 := ⟨t₀ - 1, by omega⟩
  have hnP2 : ¬ IsP2 (occ (pos s)) := Nat.find_min hex (by omega)
  set act := rrAct σ hk with hact
  have hp : pos s (act s) ∈ occ (pos s) := (mem_occ _ _).2 ⟨_, rfl⟩
  have hq : pos (s + 1) (act s) ∈ ahNext (occ (pos s)) (pos s (act s)) := h.lands s
  have hupd := h.occ_step s
  have hne : occ (pos (s + 1)) ≠ occ (pos s) := fun e => hnP2 (by rw [← e, ← hs]; exact hP2)
  rw [← hs] at hupd hne hq
  obtain ⟨_, hE2⟩ := F.entry hp hq hupd hne
  have hwin : ∀ s' t t', s' ≤ t → t < s' + k → s' ≤ t' → t' < s' + k → act t = act t' → t = t' :=
    fun s' t t' h1 h2 h3 h4 e => rrAct_window_inj σ hk h1 h2 h3 h4 e
  rcases hE2 hP2 with ⟨⟨u, v, huv, hSuv⟩, hqS⟩ | ⟨⟨c, i, i', hii', hSc⟩, hqS⟩
  · -- **from class 2.2**: a lone robot arrives at an empty node
    set p := pos s (act s)
    set q := pos t₀ (act s)
    obtain ⟨w, hw, hpw, hSw⟩ : ∃ w, w ∈ occ (pos s) ∧ w ≠ p ∧ occ (pos s) = {p, w} := by
      have hp' := hp
      rw [hSuv] at hp' ⊢
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp'
      rcases hp' with e | e
      · exact ⟨v, by simp, by rw [e]; exact huv.ne.symm, by rw [e]⟩
      · exact ⟨u, by simp, by rw [e]; exact huv.ne, by rw [e, Finset.pair_comm]⟩
    have hqw : q ≠ w := fun e => hqS (e ▸ hw)
    have hqp : q ≠ p := fun e => hqS (e ▸ hp)
    have hwS' : w ∈ occ (pos t₀) := by
      obtain ⟨r, hr⟩ := (mem_occ _ _).1 hw
      have hra : r ≠ act s := fun e => hpw (by rw [← hr, e])
      exact (mem_occ _ _).2 ⟨r, by rw [hs, h.stays s r hra, hr]⟩
    have hqS' : q ∈ occ (pos t₀) := (mem_occ _ _).2 ⟨act s, rfl⟩
    have hS'eq : occ (pos t₀) = {q, w} := by
      refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
      · intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact hqS'
        · exact hwS'
      · rw [hP2.card, Finset.card_pair hqw]
    obtain ⟨j, hj⟩ := hP2.adj hqS' hwS' hqw
    have hpS' : p ∉ occ (pos t₀) := by
      rw [hS'eq]; simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun e => hqp e.symm, hpw.symm⟩
    refine ⟨s + k, by omega, q, ?_⟩
    apply P2_gathers F h (t₀ := t₀) (by omega)
      (fun t t' h1 h2 h3 h4 e => hwin s t t' (by omega) (by omega) (by omega) (by omega) e)
      (j := j) (by rw [hS'eq, hj])
    intro r
    rw [← hj]
    constructor
    · intro hr
      have hra : r ≠ act s := fun e => hqw (by rw [← hr, e])
      obtain ⟨t', h1, h2, h3⟩ := rrAct_cover σ hk s r
      refine ⟨t', ?_, by omega, h3⟩
      rcases eq_or_lt_of_le h1 with e | e
      · exact absurd (by rw [← h3, ← e]) hra
      · omega
    · rintro ⟨t', h1, h2, h3⟩
      have hra : r ≠ act s := fun e => by
        have := hwin s t' s (by omega) (by omega) le_rfl (by omega) (by rw [h3, e])
        omega
      have hrS : pos s r ∈ occ (pos s) := (mem_occ _ _).2 ⟨r, rfl⟩
      have hr' : pos t₀ r = pos s r := by rw [hs]; exact h.stays s r hra
      rw [hSw] at hrS
      simp only [Finset.mem_insert, Finset.mem_singleton] at hrS
      rcases hrS with e | e
      · exfalso; apply hpS'; rw [← e, ← hr']; exact (mem_occ _ _).2 ⟨r, rfl⟩
      · rw [hr', e]
  · -- **from class 3.3**: the end robots move onto the centre `c`
    set S := occ (pos s) with hSdef
    have hc_next : ∀ u ∈ S, ahNext S u = {c} := by rw [hSc]; exact F.P3 hii'
    have hS3 : S.card = 3 := by rw [hSc]; exact card_P3 c hii'
    -- the start of the phase in which the occupied set is `S`
    have hex2 : ∃ u, ∀ v, u ≤ v → v ≤ s → occ (pos v) = S :=
      ⟨s, fun v h1 h2 => by rw [show v = s by omega]⟩
    set t₂ := Nat.find hex2
    have hph : ∀ v, t₂ ≤ v → v ≤ s → occ (pos v) = S := Nat.find_spec hex2
    have ht₂s : t₂ ≤ s := Nat.find_min' hex2 (fun v h1 h2 => by rw [show v = s by omega])
    have ht₂0 : t₂ ≠ 0 := fun e => h0' (by
      rw [hph 0 (by omega) (by omega), hSc]; exact ⟨c, i, i', hii', rfl⟩)
    obtain ⟨s₂, hs₂⟩ : ∃ s₂, t₂ = s₂ + 1 := ⟨t₂ - 1, by omega⟩
    have hR : occ (pos s₂) ≠ S := by
      intro e
      apply Nat.find_min hex2 (m := s₂) (by omega)
      intro v h1 h2
      rcases eq_or_lt_of_le h1 with e' | e'
      · rw [← e', e]
      · exact hph v (by omega) h2
    set R := occ (pos s₂) with hRdef
    have hp₂ : pos s₂ (act s₂) ∈ R := (mem_occ _ _).2 ⟨_, rfl⟩
    have hq₂ : pos (s₂ + 1) (act s₂) ∈ ahNext R (pos s₂ (act s₂)) := h.lands s₂
    have hupd2 := h.occ_step s₂
    rw [hph (s₂ + 1) (by omega) (by omega)] at hupd2
    obtain ⟨hE3, _⟩ := F.entry hp₂ hq₂ hupd2 (Ne.symm hR)
    obtain ⟨⟨u, v, huv, hRuv⟩, hq₂R⟩ := hE3 ⟨c, i, i', hii', hSc⟩
    set q₂ := pos (s₂ + 1) (act s₂)
    have hR2 : R.card = 2 := by rw [hRuv]; exact Finset.card_pair huv.ne
    have hSins : S = insert q₂ R := by
      rcases hupd2 with e | e
      · exact e
      · exfalso
        have h1 := Finset.card_insert_le q₂ (R.erase (pos s₂ (act s₂)))
        rw [Finset.card_erase_of_mem hp₂, ← e] at h1
        omega
    have memR : ∀ z ∈ S, z ≠ q₂ → z ∈ R := fun z hz hne' => by
      rw [hSins] at hz; exact (Finset.mem_insert.1 hz).resolve_left hne'
    have hq₂c : q₂ = c := by
      have hq₂S : q₂ ∈ S := by rw [hSins]; exact Finset.mem_insert_self _ _
      have hcS : c ∈ S := by rw [hSc]; simp
      have hiS : flip c i ∈ S := by rw [hSc]; simp
      have hi'S : flip c i' ∈ S := by rw [hSc]; simp
      rw [hSc] at hq₂S
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq₂S
      rcases hq₂S with e | e | e
      · exact e
      · exfalso
        have h1 := memR c hcS (by rw [e]; exact (flip_ne c i).symm)
        have h2 := memR _ hi'S (by rw [e]; exact fun e' => hii' (flip_injective c e').symm)
        rw [hRuv] at h1 h2
        exact pair_dist2_absurd huv h1 h2
      · exfalso
        have h1 := memR c hcS (by rw [e]; exact (flip_ne c i').symm)
        have h2 := memR _ hiS (by rw [e]; exact fun e' => hii' (flip_injective c e'))
        rw [hRuv] at h1 h2
        exact pair_dist2_absurd huv h1 h2
    have hcR : c ∉ R := hq₂c ▸ hq₂R
    -- during the phase, every robot activated since `s₂` is on the centre
    have phase : ∀ v, t₂ ≤ v → v ≤ t₀ → ∀ r, (∃ u, s₂ ≤ u ∧ u < v ∧ act u = r) → pos v r = c := by
      intro v hv
      induction v, hv using Nat.le_induction with
      | base =>
        rintro _ r ⟨u, h1, h2, h3⟩
        have hu : u = s₂ := by omega
        rw [← h3, hu, hs₂]
        exact hq₂c
      | succ v hv ih =>
        rintro hv1 r ⟨u, h1, h2, h3⟩
        have hvS : occ (pos v) = S := hph v hv (by omega)
        by_cases hr : r = act v
        · have hl := h.lands v
          have hmem : pos v (act v) ∈ S := by rw [← hvS]; exact (mem_occ _ _).2 ⟨_, rfl⟩
          rw [hvS, hc_next _ hmem, Finset.mem_singleton] at hl
          rw [hr]; exact hl
        · rw [h.stays v r hr]
          apply ih (by omega) r
          refine ⟨u, h1, ?_, h3⟩
          rcases Nat.lt_succ_iff_lt_or_eq.1 h2 with e | e
          · exact e
          · exact absurd (by rw [← h3, e]) hr
    -- the phase lasts less than an epoch
    have hwin2 : t₀ ≤ s₂ + k := by
      by_contra hlt
      push Not at hlt
      have hall : ∀ r, pos (s₂ + k) r = c := fun r => by
        obtain ⟨u, h1, h2, h3⟩ := rrAct_cover σ hk s₂ r
        exact phase (s₂ + k) (by omega) (by omega) r ⟨u, h1, h2, h3⟩
      have hocc := hph (s₂ + k) (by omega) (by omega)
      have hle : (occ (pos (s₂ + k))).card ≤ 1 := by
        apply Finset.card_le_one.2
        intro a ha b hb
        obtain ⟨r1, rfl⟩ := (mem_occ _ _).1 ha
        obtain ⟨r2, rfl⟩ := (mem_occ _ _).1 hb
        rw [hall, hall]
      rw [hocc] at hle
      omega
    have off : ∀ r, (¬ ∃ u, s₂ ≤ u ∧ u < t₀ ∧ act u = r) → pos t₀ r = pos s₂ r :=
      fun r hr => h.idle (by omega) r (fun u h1 h2 e => hr ⟨u, h1, h2, e⟩)
    have hcS' : c ∈ occ (pos t₀) :=
      (mem_occ _ _).2 ⟨act s, phase t₀ (by omega) le_rfl _ ⟨s, by omega, by omega, rfl⟩⟩
    obtain ⟨x0, j0, hx0⟩ := hP2
    obtain ⟨z, hzS', hzc⟩ : ∃ z ∈ occ (pos t₀), z ≠ c := by
      rw [hx0] at hcS' ⊢
      simp only [Finset.mem_insert, Finset.mem_singleton] at hcS'
      rcases hcS' with e | e
      · exact ⟨flip x0 j0, by simp, by rw [e]; exact flip_ne _ _⟩
      · exact ⟨x0, by simp, by rw [e]; exact (flip_ne _ _).symm⟩
    have hS'eq : occ (pos t₀) = {c, z} := by
      refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
      · intro y hy
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl
        · exact hcS'
        · exact hzS'
      · rw [hx0, card_P2, Finset.card_pair hzc.symm]
    obtain ⟨j, hj⟩ := IsP2.adj ⟨x0, j0, hx0⟩ hcS' hzS' hzc.symm
    refine ⟨s₂ + k, by omega, c, ?_⟩
    apply P2_gathers F h (t₀ := t₀) hwin2
      (fun t t' h1 h2 h3 h4 e => hwin s₂ t t' (by omega) (by omega) (by omega) (by omega) e)
      (j := j) (by rw [hS'eq, hj])
    intro r
    rw [← hj]
    constructor
    · intro hr
      have hna : ¬ ∃ u, s₂ ≤ u ∧ u < t₀ ∧ act u = r := fun hc =>
        hzc (by rw [← hr]; exact phase t₀ (by omega) le_rfl r hc)
      obtain ⟨u, h1, h2, h3⟩ := rrAct_cover σ hk s₂ r
      refine ⟨u, ?_, h2, h3⟩
      by_contra hh
      exact hna ⟨u, h1, by omega, h3⟩
    · rintro ⟨u, h1, h2, h3⟩
      have hna : ¬ ∃ u, s₂ ≤ u ∧ u < t₀ ∧ act u = r := fun ⟨u', h1', h2', h3'⟩ => by
        have := hwin s₂ u' u h1' (by omega) (by omega) h2 (h3'.trans h3.symm)
        omega
      have e := off r hna
      have hm : pos t₀ r ∈ occ (pos t₀) := (mem_occ _ _).2 ⟨r, rfl⟩
      have hnc : pos t₀ r ≠ c := fun e' =>
        hcR (by rw [← e', e]; exact (mem_occ _ _).2 ⟨r, rfl⟩)
      rw [hS'eq] at hm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      exact hm.resolve_left hnc

end P2

end MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeAH

module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.CompleteFsyncStrong
public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.Assumptions.CompleteFsyncStrong
public import MobilityMatters.Formalization.Claims.GatheringObliviousGraphs.CompleteFsyncStrong
public import MobilityMatters.Survey.GatheringObliviousGraphs.CompleteFibLower

@[expose] public section

/-!
# Rows of `gathering-oblivious-graphs/complete_fsync_strong` (hub task #708)

| source | Lean name | status |
|---|---|---|
| [Cicerone2021Gathering] Thm 1 p.6, Thm 10 p.13 (ungatherable starts) | `obligation_lb_Cicerone2021Gathering_complete_fsync_strong_0` | PROVED |
| [Cicerone2021Gathering] Thm 16 p.20, Cor. 17 p.21 (`Ω(log k)` on the Fibonacci starts) | `obligation_lb_Cicerone2021Gathering_complete_fsync_strong_1` | PROVED (via `CompleteFibLower.fib_lower`, subtask #710, done) |

## Row `lb_1` (instances := `Models.fibStart_complete_fsync_strong`, `c = 3`)

The row is reduced to `CompleteFibLower.fib_lower` (subtask #710), proved:
`log₂ k ≤ 3 · time + 3`, i.e. `time ≥ (log₂ F_ℓ − 3)/3` on the `ℓ`-th Fibonacci start; weaker by
a constant than the source's `⌈(log_φ(√5 · F_(ℓ−1) − 1) − 1)/2⌉` (Thm 16 p.20).
Declared readings this relies on:
* E3: under FSYNC an epoch is one round (every robot active each round), so `cTime` counts rounds;
* E4: frames are chosen per robot and per round (fixing the robot's node), so the adversary may
  give robots of one tower different frames and split the tower;
* the proof uses a coarser invariant than the paper's fibos (`ClassInv m`: every count value present
  is held by at least `m` nodes, divided by at most 4 per round), which costs the constant `3`;
* audit #266 R3: the row's clause is vacuous when `F_ℓ` is composite (such a start is ungatherable,
  so no rule solves it and `hs` cannot hold); it is non-vacuous at `ℓ = 4`, three robots on `K₅`
  (`Complete.w5_fib`, `Complete.w5_solvable`; gathered by `CompleteClique.clique`, row 31).

## Row `lb_0` (instances := `Models.unsolvableStart_complete_fsync_strong`)

For every rule and every admitted (dispersed) start with `k ≥ 2` and either `k = n` or
`minFac k ≤ n − k`, the adversary keeps the configuration `p`-symmetric, `p = minFac k`:
an injective map `ι : Fin p × Fin q → nodes` covers every occupied node, the count of robots at
`ι (i, b)` does not depend on `i`, and either `ι` is onto or fewer than `q` columns `b` are
occupied (so an empty column always exists; this is where `p ≤ n − k` is used, `q = k/p + 1`).
Frames (engine finding E4: chosen per robot and round, fixing the robot's node) are transported
along the cyclic shift of the first coordinate, so all robots of one column see the same view and
their targets are shifted copies of each other; a target outside the image of `ι` is replaced by
an empty node of an empty column (same count, so the view is unchanged).  A gathered
configuration is never `p`-symmetric, so no execution gathers.  Declared readings used: E3 (FSYNC:
every robot active each round), E4 (frames), E5 (`k ≥ 2` from the class).  Inhabited: `Complete.w4`.
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.RowsCompleteFsyncStrong

open MobilityMatters.Formalization
open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs

section Sym

variable {n k p q : ℕ}

/-- The `p`-symmetry the adversary keeps. -/
structure SymInv (ι : Fin (p + 2) × Fin q → Fin n) (c : Fin k → Fin n) : Prop where
  mem : ∀ j, ∃ a, ι a = c j
  eq : ∀ i i' b, ccount c (ι (i, b)) = ccount c (ι (i', b))
  room : (∀ x, ∃ a, ι a = x) ∨
    (Finset.univ.filter (fun b => 0 < ccount c (ι (0, b)))).card < q

/-- `ι` onto its image. -/
noncomputable def fEq (ι : Fin (p + 2) × Fin q → Fin n) (hι : Function.Injective ι) :
    Fin (p + 2) × Fin q ≃ {x : Fin n // ∃ a, ι a = x} :=
  Equiv.ofBijective (fun a => ⟨ι a, a, rfl⟩)
    ⟨fun _ _ h => hι (congrArg Subtype.val h), fun ⟨_, a, ha⟩ => ⟨a, Subtype.ext ha⟩⟩

/-- The cyclic shift by `s` of the first coordinate, the identity off the image. -/
noncomputable def shift (ι : Fin (p + 2) × Fin q → Fin n) (hι : Function.Injective ι)
    (s : Fin (p + 2)) : Equiv.Perm (Fin n) :=
  Equiv.Perm.extendDomain (Equiv.prodCongr (Equiv.addRight s) (Equiv.refl (Fin q))) (fEq ι hι)

/-- If `hι` says `ι` is injective, then for the cyclic shift `s` and any pair `a`, the shift sends the node `ι a` to `ι (a.1 + s, a.2)`: the first coordinate is advanced by `s` (in `Fin (p + 2)`), and the second coordinate is unchanged. -/
theorem shift_apply {ι : Fin (p + 2) × Fin q → Fin n} (hι : Function.Injective ι)
    (s : Fin (p + 2)) (a : Fin (p + 2) × Fin q) : shift ι hι s (ι a) = ι (a.1 + s, a.2) :=
  Equiv.Perm.extendDomain_apply_image
    (e := Equiv.prodCongr (Equiv.addRight s) (Equiv.refl (Fin q))) (f := fEq ι hι) a

/-- The special case of `shift_apply` for the pair `(i, b)`: if `hι` says `ι` is injective, then `shift ι hι s (ι (i, b)) = ι (i + s, b)` for any `s i : Fin (p + 2)` and `b : Fin q`. -/
theorem shift_apply_mk {ι : Fin (p + 2) × Fin q → Fin n} (hι : Function.Injective ι)
    (s i : Fin (p + 2)) (b : Fin q) : shift ι hι s (ι (i, b)) = ι (i + s, b) :=
  shift_apply hι s (i, b)

/-- Off the image of `ι`, the shift is the identity: if `hι` says `ι` is injective and `x : Fin n` satisfies `¬ ∃ a, ι a = x`, then `shift ι hι s x = x` for every `s : Fin (p + 2)`. -/
theorem shift_off {ι : Fin (p + 2) × Fin q → Fin n} (hι : Function.Injective ι)
    (s : Fin (p + 2)) {x : Fin n} (hx : ¬ ∃ a, ι a = x) : shift ι hι s x = x :=
  Equiv.Perm.extendDomain_apply_not_subtype
    (e := Equiv.prodCongr (Equiv.addRight s) (Equiv.refl (Fin q))) (f := fEq ι hι) hx

/-- A node outside the image of `ι` is unoccupied. If `hc : SymInv ι c` and `x : Fin n` satisfies `¬ ∃ a, ι a = x`, then `ccount c x = 0`: by `hc.mem` every robot `j` has `c j` in the image of `ι`, so no robot is at `x`. -/
theorem count_off {ι : Fin (p + 2) × Fin q → Fin n} {c : Fin k → Fin n} (hc : SymInv ι c)
    {x : Fin n} (hx : ¬ ∃ a, ι a = x) : ccount c x = 0 := by
  unfold ccount
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro j _ hj
  obtain ⟨a, ha⟩ := hc.mem j
  exact hx ⟨a, ha.trans hj⟩

/-- Shifting preserves robot counts. If `hι` says `ι` is injective and `hc : SymInv ι c`, then for every `s : Fin (p + 2)` and every `x : Fin n`, `ccount c (shift ι hι s x) = ccount c x`. -/
theorem count_shift {ι : Fin (p + 2) × Fin q → Fin n} (hι : Function.Injective ι)
    {c : Fin k → Fin n} (hc : SymInv ι c) (s : Fin (p + 2)) (x : Fin n) :
    ccount c (shift ι hι s x) = ccount c x := by
  by_cases hx : ∃ a, ι a = x
  · obtain ⟨⟨i, b⟩, rfl⟩ := hx
    rw [shift_apply_mk]
    exact hc.eq _ _ _
  · rw [shift_off hι s hx]

/-- **The symmetry is kept** when every robot of the cell `ι (i, b)` moves to `ι (T b + i, D b)`. -/
theorem inv_of_map {ι : Fin (p + 2) × Fin q → Fin n} (hι : Function.Injective ι)
    {c c' : Fin k → Fin n} (hc : SymInv ι c)
    (I : Fin k → Fin (p + 2)) (B : Fin k → Fin q) (hIB : ∀ j, c j = ι (I j, B j))
    (T : Fin q → Fin (p + 2)) (D : Fin q → Fin q)
    (hc' : ∀ j, c' j = ι (T (B j) + I j, D (B j))) : SymInv ι c' := by
  have key : ∀ i' b'', ccount c' (ι (i', b'')) =
      ∑ b ∈ Finset.univ.filter (fun b => D b = b''), ccount c (ι (0, b)) := by
    intro i' b''
    have hH : ∀ j ∈ Finset.univ.filter (fun j => c' j = ι (i', b'')),
        B j ∈ Finset.univ.filter (fun b => D b = b'') := by
      intro j hj
      rw [Finset.mem_filter, hc', hι.eq_iff, Prod.mk.injEq] at hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj.2.2⟩
    show (Finset.univ.filter (fun j => c' j = ι (i', b''))).card = _
    rw [Finset.card_eq_sum_card_fiberwise hH]
    refine Finset.sum_congr rfl fun b hb => ?_
    have hDb : D b = b'' := (Finset.mem_filter.mp hb).2
    rw [← hc.eq (i' - T b) 0 b]
    show _ = (Finset.univ.filter (fun j => c j = ι (i' - T b, b))).card
    congr 1
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hc', hIB, hι.eq_iff, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨h1, -⟩, h3⟩
      subst h3
      exact ⟨by rw [← h1]; abel, rfl⟩
    · rintro ⟨h1, h2⟩
      subst h2
      exact ⟨⟨by rw [h1]; abel, hDb⟩, rfl⟩
  refine ⟨fun j => ⟨_, (hc' j).symm⟩, fun i i' b => by rw [key, key], ?_⟩
  rcases hc.room with hs | hcard
  · exact Or.inl hs
  · right
    refine lt_of_le_of_lt ?_ hcard
    calc (Finset.univ.filter fun b'' => 0 < ccount c' (ι (0, b''))).card
        ≤ ((Finset.univ.filter fun b => 0 < ccount c (ι (0, b))).image D).card := by
          apply Finset.card_le_card
          intro b'' hb''
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb''
          rw [key] at hb''
          by_contra hn
          rw [Finset.mem_image] at hn
          push_neg at hn
          have h0 : ∑ b ∈ Finset.univ.filter (fun b => D b = b''), ccount c (ι (0, b)) = 0 :=
            Finset.sum_eq_zero fun b hb => by
              by_contra hne
              exact hn b (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.pos_of_ne_zero hne⟩)
                (Finset.mem_filter.mp hb).2
          omega
      _ ≤ _ := Finset.card_image_le

/-- **A `p`-symmetric configuration is not gathered.** -/
theorem not_gathered {ι : Fin (p + 2) × Fin q → Fin n} (hι : Function.Injective ι)
    {c : Fin k → Fin n} (hc : SymInv ι c) (hk : 1 ≤ k) : ¬ Gathered c := by
  intro hg
  obtain ⟨a, ha⟩ := hc.mem ⟨0, hk⟩
  have hpos : 0 < ccount c (ι (a.1 + 1, a.2)) := by
    rw [hc.eq (a.1 + 1) a.1 a.2]
    exact Finset.card_pos.mpr ⟨⟨0, hk⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha.symm⟩⟩
  obtain ⟨j, hj⟩ := Finset.card_pos.mp hpos
  have hj' : c j = ι (a.1 + 1, a.2) := (Finset.mem_filter.mp hj).2
  have h1 : ι (a.1 + 1, a.2) = ι a := by rw [← hj', hg j ⟨0, hk⟩, ← ha]
  have h2 : a.1 + 1 = a.1 := congrArg Prod.fst (hι h1)
  simp at h2

end Sym

/-! ## The adversary's step -/

section Step

variable (w : CInstance) {p q : ℕ} (ι : Fin (p + 2) × Fin q → Fin w.n) (u : CRule)
  (c : Fin w.k → Fin w.n)

/-- A base frame of column `b`. -/
def psi (b : Fin q) : Equiv.Perm (Fin w.n) := Equiv.swap w.o (ι (0, b))

/-- The answer of the rule through it. -/
def rr (b : Fin q) : Fin w.n := w.idx (u.move w.n (cview .strong c (psi w ι b)))

/-- The node it names. -/
def zz (b : Fin q) : Fin w.n := psi w ι b (rr w ι u c b)

open Classical in
/-- The node the adversary sends column `b` to. -/
noncomputable def yy (b : Fin q) : Fin w.n :=
  if ∃ a, ι a = zz w ι u c b then zz w ι u c b
  else if hb : ∃ b0, ccount c (ι (0, b0)) = 0 then ι (0, hb.choose) else zz w ι u c b

/-- The frame of column `b`. -/
noncomputable def phi (b : Fin q) : Equiv.Perm (Fin w.n) :=
  (psi w ι b).trans (Equiv.swap (zz w ι u c b) (yy w ι u c b))

end Step

/-- One adversary step preserves `SymInv`. Given `hι : Function.Injective ι`, a rule `u`, and a configuration `c : Fin w.k → Fin w.n` with `hc : SymInv ι c`, there are frames `F : Fin w.k → Equiv.Perm (Fin w.n)` such that each frame sends the origin `w.o` to the robot's current node (`F j w.o = c j`) and the next configuration `fun j => F j (w.idx (u.move w.n (cview .strong c (F j))))` again satisfies `SymInv ι`. -/
theorem step_ex {w : CInstance} {p q : ℕ} {ι : Fin (p + 2) × Fin q → Fin w.n}
    (hι : Function.Injective ι) (u : CRule) {c : Fin w.k → Fin w.n} (hc : SymInv ι c) :
    ∃ F : Fin w.k → Equiv.Perm (Fin w.n), (∀ j, F j w.o = c j) ∧
      SymInv ι (fun j => F j (w.idx (u.move w.n (cview .strong c (F j))))) := by
  have hzero : (∃ x, ¬ ∃ a, ι a = x) → ∃ b0, ccount c (ι (0, b0)) = 0 := by
    rintro ⟨x, hx⟩
    rcases hc.room with hs | hcard
    · exact absurd (hs x) hx
    · by_contra hne
      push_neg at hne
      have : (Finset.univ.filter fun b => 0 < ccount c (ι (0, b))) = Finset.univ :=
        Finset.filter_true_of_mem fun b _ => Nat.pos_of_ne_zero (hne b)
      rw [this, Finset.card_univ, Fintype.card_fin] at hcard
      exact lt_irrefl _ hcard
  have hy : ∀ b, (∃ a, ι a = yy w ι u c b) ∧ (zz w ι u c b ≠ yy w ι u c b →
      (¬ ∃ a, ι a = zz w ι u c b) ∧ ccount c (yy w ι u c b) = 0) := by
    intro b
    by_cases h1 : ∃ a, ι a = zz w ι u c b
    · have e : yy w ι u c b = zz w ι u c b := by unfold yy; rw [if_pos h1]
      rw [e]
      exact ⟨h1, fun h => absurd rfl h⟩
    · have hb := hzero ⟨_, h1⟩
      have e : yy w ι u c b = ι (0, hb.choose) := by unfold yy; rw [if_neg h1, dif_pos hb]
      rw [e]
      exact ⟨⟨_, rfl⟩, fun _ => ⟨h1, hb.choose_spec⟩⟩
  have hcnt : ∀ b v, ccount c (phi w ι u c b v) = ccount c (psi w ι b v) := by
    intro b v
    show ccount c (Equiv.swap (zz w ι u c b) (yy w ι u c b) (psi w ι b v)) = _
    by_cases hzy : zz w ι u c b = yy w ι u c b
    · rw [hzy, Equiv.swap_self, Equiv.refl_apply]
    · obtain ⟨h1, h2⟩ := (hy b).2 hzy
      have h3 : ccount c (zz w ι u c b) = 0 := count_off hc h1
      rw [Equiv.swap_apply_def]
      split_ifs with e1 e2
      · rw [e1, h2, h3]
      · rw [e2, h2, h3]
      · rfl
  have hview : ∀ b, cview .strong c (phi w ι u c b) = cview .strong c (psi w ι b) := by
    intro b
    funext v
    show cap .strong (ccount c (phi w ι u c b v)) = cap .strong (ccount c (psi w ι b v))
    rw [hcnt]
  have hr : ∀ b, phi w ι u c b (rr w ι u c b) = yy w ι u c b := fun b => by
    show Equiv.swap (zz w ι u c b) (yy w ι u c b) (zz w ι u c b) = _
    exact Equiv.swap_apply_left _ _
  have hphi0 : ∀ b, 0 < ccount c (ι (0, b)) → phi w ι u c b w.o = ι (0, b) := by
    intro b hb
    have hpsi : psi w ι b w.o = ι (0, b) := by
      show Equiv.swap w.o (ι (0, b)) w.o = _
      exact Equiv.swap_apply_left _ _
    show Equiv.swap (zz w ι u c b) (yy w ι u c b) (psi w ι b w.o) = _
    rw [hpsi]
    by_cases hzy : zz w ι u c b = yy w ι u c b
    · rw [hzy, Equiv.swap_self, Equiv.refl_apply]
    · obtain ⟨h1, h2⟩ := (hy b).2 hzy
      apply Equiv.swap_apply_of_ne_of_ne
      · intro e
        exact h1 ⟨_, e⟩
      · intro e
        rw [← e] at h2
        omega
  have hsv : ∀ (s : Fin (p + 2)) (σ : Equiv.Perm (Fin w.n)),
      cview .strong c (σ.trans (shift ι hι s)) = cview .strong c σ := by
    intro s σ
    funext v
    show cap .strong (ccount c (shift ι hι s (σ v))) = cap .strong (ccount c (σ v))
    rw [count_shift hι hc]
  choose a ha using hc.mem
  choose t ht using fun b => (hy b).1
  refine ⟨fun j => (phi w ι u c (a j).2).trans (shift ι hι (a j).1), fun j => ?_, ?_⟩
  · have hpos : 0 < ccount c (ι (0, (a j).2)) := by
      rw [← hc.eq (a j).1 0 (a j).2]
      exact Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (ha j).symm⟩⟩
    show shift ι hι (a j).1 (phi w ι u c (a j).2 w.o) = c j
    rw [hphi0 _ hpos, shift_apply_mk, zero_add]
    exact ha j
  · refine inv_of_map hι hc (fun j => (a j).1) (fun j => (a j).2) (fun j => (ha j).symm)
      (fun b => (t b).1) (fun b => (t b).2) (fun j => ?_)
    show shift ι hι (a j).1 (phi w ι u c (a j).2 (w.idx (u.move w.n
      (cview .strong c ((phi w ι u c (a j).2).trans (shift ι hι (a j).1)))))) = _
    rw [hsv, hview]
    show shift ι hι (a j).1 (phi w ι u c (a j).2 (rr w ι u c (a j).2)) = _
    rw [hr, ← ht, shift_apply]

/-! ## The adversary's execution -/

open Classical in
/-- The frames of one round. -/
noncomputable def nextF {w : CInstance} {p q : ℕ} {ι : Fin (p + 2) × Fin q → Fin w.n}
    (hι : Function.Injective ι) (u : CRule) (c : Fin w.k → Fin w.n) :
    Fin w.k → Equiv.Perm (Fin w.n) :=
  if h : SymInv ι c then Classical.choose (step_ex hι u h) else fun j => Equiv.swap w.o (c j)

/-- The positions of the adversary's run. -/
noncomputable def runPos {w : CInstance} {p q : ℕ} {ι : Fin (p + 2) × Fin q → Fin w.n}
    (hι : Function.Injective ι) (u : CRule) : ℕ → Fin w.k → Fin w.n
  | 0 => w.start
  | t + 1 => fun j => nextF hι u (runPos hι u t) j
      (w.idx (u.move w.n (cview .strong (runPos hι u t) (nextF hι u (runPos hι u t) j))))

/-- The frame `nextF hι u c j` for robot `j` sends the origin `w.o` to that robot's current node `c j`. This holds for every `j : Fin w.k`, whether or not `c` is `SymInv`. -/
theorem nextF_fix {w : CInstance} {p q : ℕ} {ι : Fin (p + 2) × Fin q → Fin w.n}
    (hι : Function.Injective ι) (u : CRule) (c : Fin w.k → Fin w.n) (j : Fin w.k) :
    nextF hι u c j w.o = c j := by
  unfold nextF
  split_ifs with h
  · exact (Classical.choose_spec (step_ex hι u h)).1 j
  · exact Equiv.swap_apply_left _ _

/-- The adversary's positions stay `SymInv`. If `hι : Function.Injective ι` and the starting configuration `w.start` satisfies `h0 : SymInv ι w.start`, then for every time `t : ℕ`, `SymInv ι (runPos hι u t)` holds. -/
theorem runPos_inv {w : CInstance} {p q : ℕ} {ι : Fin (p + 2) × Fin q → Fin w.n}
    (hι : Function.Injective ι) (u : CRule) (h0 : SymInv ι w.start) (t : ℕ) :
    SymInv ι (runPos hι u t) := by
  induction t with
  | zero => exact h0
  | succ t ih =>
    have e : nextF hι u (runPos hι u t) = Classical.choose (step_ex hι u ih) := by
      unfold nextF
      rw [dif_pos ih]
    rw [runPos, e]
    exact (Classical.choose_spec (step_ex hι u ih)).2

/-- The adversary's run is an execution that stays `SymInv`. If `hι : Function.Injective ι` and `h0 : SymInv ι w.start`, then there is an execution `e : CExecution Models.axes_complete_fsync_strong w u` (built from `runPos` and `nextF`) such that for every time `t`, `SymInv ι (e.pos t)` holds. -/
theorem run_exists {w : CInstance} {p q : ℕ} {ι : Fin (p + 2) × Fin q → Fin w.n}
    (hι : Function.Injective ι) (u : CRule) (h0 : SymInv ι w.start) :
    ∃ e : CExecution Models.axes_complete_fsync_strong w u, ∀ t, SymInv ι (e.pos t) :=
  ⟨{ pos := runPos hι u
     active := fun _ => Set.univ
     frame := fun t j => nextF hι u (runPos hι u t) j
     frame_fix := fun _ j => nextF_fix hι u _ j
     start := rfl
     step_active := fun _ _ _ => rfl
     step_idle := fun _ j hj => absurd (Set.mem_univ j) hj
     sched := fun _ => rfl }, runPos_inv hι u h0⟩

/-! ## The symmetric start -/

/-- The decomposition of a natural number into a remainder `b < m` and a quotient `i` is unique: if `hb : b < m`, `hb' : b' < m`, and `b + m * i = b' + m * i'`, then `b = b'` and `i = i'`. -/
theorem idx_inj {m b b' i i' : ℕ} (hb : b < m) (hb' : b' < m) (h : b + m * i = b' + m * i') :
    b = b' ∧ i = i' := by
  have hm : 0 < m := by omega
  have h1 : (b + m * i) % m = (b' + m * i') % m := by rw [h]
  have h2 : (b + m * i) / m = (b' + m * i') / m := by rw [h]
  rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb,
    Nat.mod_eq_of_lt hb'] at h1
  rw [Nat.add_mul_div_left _ _ hm, Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt hb,
    Nat.div_eq_of_lt hb', zero_add, zero_add] at h2
  exact ⟨h1, h2⟩

/-- Robot `b + m i`. -/
def cell (m p : ℕ) {k : ℕ} (hkm : k = m * (p + 2)) (i : Fin (p + 2)) (b : ℕ) (hb : b < m) :
    Fin k :=
  ⟨b + m * i.val, by
    have h2 : m * (i.val + 1) ≤ m * (p + 2) := Nat.mul_le_mul_left m i.isLt
    rw [hkm]
    nlinarith⟩

/-- The indexing by `cell` is injective: under the implicit `hkm : k = m * (p + 2)`, if `cell m p hkm i b hb = cell m p hkm i' b' hb'`, then `i = i'` and `b = b'`. -/
theorem cell_inj {m p k : ℕ} {hkm : k = m * (p + 2)} {i i' : Fin (p + 2)} {b b' : ℕ}
    {hb : b < m} {hb' : b' < m} (h : cell m p hkm i b hb = cell m p hkm i' b' hb') :
    i = i' ∧ b = b' := by
  have := idx_inj hb hb' (congrArg Fin.val h)
  exact ⟨Fin.ext this.2, this.1⟩

/-- Every robot index is covered by `cell`: under `hkm : k = m * (p + 2)`, for every `j : Fin k` there exist `i : Fin (p + 2)`, `b : ℕ` and `hb : b < m` such that `cell m p hkm i b hb = j`. -/
theorem cell_cover {m p k : ℕ} (hkm : k = m * (p + 2)) (j : Fin k) :
    ∃ (i : Fin (p + 2)) (b : ℕ) (hb : b < m), cell m p hkm i b hb = j := by
  have hj : j.val < m * (p + 2) := lt_of_lt_of_eq j.isLt hkm
  have hm : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · rw [h] at hj; simp at hj
    · exact h
  refine ⟨⟨j.val / m, ?_⟩, j.val % m, Nat.mod_lt _ hm, Fin.ext (Nat.mod_add_div j.val m)⟩
  rw [Nat.div_lt_iff_lt_mul hm]
  linarith [Nat.mul_comm m (p + 2)]

theorem ccount_inj {n k : ℕ} {s : Fin k → Fin n} (hs : Function.Injective s) (j : Fin k) :
    ccount s (s j) = 1 := by
  unfold ccount
  rw [Finset.card_eq_one]
  exact ⟨j, by ext j'; simp [hs.eq_iff]⟩

theorem ccount_none {n k : ℕ} {s : Fin k → Fin n} {x : Fin n} (hx : ∀ j, s j ≠ x) :
    ccount s x = 0 := by
  unfold ccount
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro j _
  exact hx j

/-- The grid when every node is occupied (`k = n`). -/
def ιB {n k m p : ℕ} (s : Fin k → Fin n) (hkm : k = m * (p + 2)) :
    Fin (p + 2) × Fin m → Fin n :=
  fun a => s (cell m p hkm a.1 a.2.val a.2.isLt)

theorem initB {n k m p : ℕ} {s : Fin k → Fin n} (hs : Function.Injective s) (hkn : k = n)
    (hkm : k = m * (p + 2)) : Function.Injective (ιB s hkm) ∧ SymInv (ιB s hkm) s := by
  have hmem : ∀ j, ∃ a, ιB s hkm a = s j := by
    intro j
    obtain ⟨i, b, hb, h⟩ := cell_cover hkm j
    exact ⟨(i, ⟨b, hb⟩), by show s (cell m p hkm i b hb) = s j; rw [h]⟩
  refine ⟨fun a a' h => ?_, hmem, fun i i' b => ?_, Or.inl fun x => ?_⟩
  · have := cell_inj (hs h)
    exact Prod.ext this.1 (Fin.ext this.2)
  · simp only [ιB, ccount_inj hs]
  · have hsurj : Function.Surjective s :=
      ((Fintype.bijective_iff_injective_and_card s).mpr ⟨hs, by simp [hkn]⟩).2
    obtain ⟨j, rfl⟩ := hsurj x
    exact hmem j

/-- The grid with one extra column of empty nodes. -/
def ιA {n k m p : ℕ} (s : Fin k → Fin n) (hkm : k = m * (p + 2)) (E : Fin (p + 2) → Fin n) :
    Fin (p + 2) × Fin (m + 1) → Fin n :=
  fun a => if h : a.2.val < m then s (cell m p hkm a.1 a.2.val h) else E a.1

theorem initA {n k m p : ℕ} {s : Fin k → Fin n} (hs : Function.Injective s)
    (hkm : k = m * (p + 2)) (E : Fin (p + 2) → Fin n) (hE : Function.Injective E)
    (hEs : ∀ i j, s j ≠ E i) : Function.Injective (ιA s hkm E) ∧ SymInv (ιA s hkm E) s := by
  have hcnt : ∀ i b, ccount s (ιA s hkm E (i, b)) = if b.val < m then 1 else 0 := by
    intro i b
    by_cases hb : b.val < m
    · simp [ιA, hb, ccount_inj hs]
    · simp [ιA, hb, ccount_none (hEs i)]
  refine ⟨fun a a' h => ?_, fun j => ?_, fun i i' b => by rw [hcnt, hcnt], Or.inr ?_⟩
  · have ha := a.2.isLt
    have ha' := a'.2.isLt
    simp only [ιA] at h
    split_ifs at h with h1 h2 h2
    · have := cell_inj (hs h)
      exact Prod.ext this.1 (Fin.ext this.2)
    · exact absurd h (hEs _ _)
    · exact absurd h.symm (hEs _ _)
    · exact Prod.ext (hE h) (Fin.ext (by omega))
  · obtain ⟨i, b, hb, h⟩ := cell_cover hkm j
    refine ⟨(i, ⟨b, by omega⟩), ?_⟩
    show (if h : b < m then s (cell m p hkm i b h) else E i) = s j
    rw [dif_pos hb, h]
  · have hlt : (Finset.univ.filter fun b : Fin (m + 1) => 0 < ccount s (ιA s hkm E (0, b))).card
        < (Finset.univ : Finset (Fin (m + 1))).card :=
      Finset.card_lt_card (Finset.filter_ssubset.mpr
        ⟨⟨m, by omega⟩, Finset.mem_univ _, by rw [hcnt]; simp⟩)
    simpa using hlt

theorem exists_E {n k p : ℕ} {s : Fin k → Fin n} (hs : Function.Injective s)
    (h : p + 2 ≤ n - k) : ∃ E : Fin (p + 2) → Fin n, Function.Injective E ∧ ∀ i j, s j ≠ E i := by
  classical
  set S := Finset.univ \ Finset.univ.image s with hS
  have hcard : p + 2 ≤ S.card := by
    rw [hS, Finset.card_univ_sdiff, Finset.card_image_of_injective _ hs]
    simpa using h
  refine ⟨fun i => (S.equivFin.symm (Fin.castLE hcard i)).val, ?_, ?_⟩
  · intro a b hab
    have h1 := S.equivFin.symm.injective (Subtype.ext hab)
    exact Fin.ext (by simpa using congrArg Fin.val h1)
  · intro i j hj
    have hm := (S.equivFin.symm (Fin.castLE hcard i)).property
    simp only at hj
    rw [← hj] at hm
    simp [hS] at hm

/-! ## The row -/

/-- **[Cicerone2021Gathering] Theorems 1 and 10, the impossibility direction**: no rule gathers
any ungatherable start (`k ≥ 2`, and `k = n` or `minFac k ≤ n − k`) under FSYNC with strong
multiplicity detection. -/
theorem obligation_lb_Cicerone2021Gathering_complete_fsync_strong_0 :
    Claims.gathering_oblivious_graphs.obligation_lb_Cicerone2021Gathering_complete_fsync_strong_0
      Models.model_complete_fsync_strong Models.model_complete_fsync_strong_assumptions
      Models.unsolvableStart_complete_fsync_strong := by
  intro u w hadm hcls hsol
  have hinj : Function.Injective w.start := hadm
  obtain ⟨hk2, hcase⟩ := hcls
  obtain ⟨p, hp⟩ : ∃ p, Nat.minFac w.k = p + 2 :=
    ⟨Nat.minFac w.k - 2, by
      have := (Nat.minFac_prime (show w.k ≠ 1 by omega)).two_le
      omega⟩
  obtain ⟨m, hm⟩ := Nat.minFac_dvd w.k
  rw [hp] at hm
  have hkm : w.k = m * (p + 2) := by rw [Nat.mul_comm]; exact hm
  obtain ⟨q, ι, hι, h0⟩ : ∃ q, ∃ ι : Fin (p + 2) × Fin q → Fin w.n,
      Function.Injective ι ∧ SymInv ι w.start := by
    rcases hcase with h | h
    · exact ⟨m, _, initB hinj h hkm⟩
    · rw [hp] at h
      obtain ⟨E, hE, hEs⟩ := exists_E hinj h
      exact ⟨m + 1, _, initA hinj hkm E hE hEs⟩
  obtain ⟨e, he⟩ := run_exists hι u h0
  exact not_gathers_of_forall (fun t => not_gathered hι (he t) w.one_le) (hsol.2 e)

/-- **[Cicerone2021Gathering] Theorem 16, Corollary 17** on each Fibonacci start, `c = 3`
(from subtask #710). -/
theorem obligation_lb_Cicerone2021Gathering_complete_fsync_strong_1 :
    Claims.gathering_oblivious_graphs.obligation_lb_Cicerone2021Gathering_complete_fsync_strong_1
      Models.model_complete_fsync_strong Models.model_complete_fsync_strong_assumptions
      Models.fibStart_complete_fsync_strong :=
  ⟨3, by norm_num, fun u w hadm hfib hs hb => CompleteFibLower.fib_lower u w hadm hfib hs hb⟩

/-- The class of the row is inhabited (`K₄`, two robots). -/
theorem lb_0_inhabited : ∃ w, Models.unsolvableStart_complete_fsync_strong w ∧
    Function.Injective w.start ∧ 2 ≤ w.k :=
  ⟨⟨4, by norm_num, 2, by norm_num, ![0, 1]⟩,
    ⟨le_rfl, Or.inr (by
      show Nat.minFac 2 ≤ 4 - 2
      exact (Nat.minFac_le (by norm_num)).trans (by norm_num))⟩,
    by show Function.Injective (![0, 1] : Fin 2 → Fin 4); decide, le_rfl⟩

end MobilityMatters.Survey.GatheringObliviousGraphs.RowsCompleteFsyncStrong

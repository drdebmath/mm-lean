module

public import MobilityMatters.Survey.Rendezvous.Rows.LabelledMetropolis

@[expose] public section

/-!
# Closed explorations inserted into a schedule by aligned blocks (hub task #7305)

[Pattanayak2026Rendezvous] §5.4 (PDF p.26-28) inserts explorations that return to their start (closed
explorations) into the schedule of an agent, for all sizes at once, so that every window of rounds
contains a complete one (Lemma 5.10). This file has the combinatorics, for any instructions `R` and
any states `S`.

**What differs from the source.** The source inserts an exploration after a fixed number of rounds
of the schedule, with the rates `1 / (16 (k+1)²)`. Here the final time line is cut into aligned
blocks: a block of level `g + 1` is `sc g` blocks of level `g`, and its first free slots execute the
exploration of level `g`. The number of slots that remain free in a block of level `g` is `cp g`.

| Source | Lean name | Status |
|---|---|---|
| insertion of closed explorations (p.27) | `Levels.ins`, `Levels.fill` | DEFINED (aligned blocks) |
| the inserted explorations do not change the schedule (p.27) | `Levels.run_tm` | PROVED |
| Lemma 5.10 (i): every aligned block contains a complete exploration of each level | `Levels.window` | PROVED |
| Lemma 5.10 (ii): the time of a slot of the schedule | `Levels.tm_block`, `Levels.le_tm` | PROVED |
-/

namespace MobilityMatters.Survey.Rendezvous.Shared.WindowSchedule

open MobilityMatters.Survey.Rendezvous.Rows.Metropolis (run run_add)

variable {R S : Type*}

/-- A run depends only on the instructions it has read. -/
theorem run_congr (step : R → S → S) {σ σ' : ℕ → R} (x : S) (t : ℕ)
    (h : ∀ j < t, σ j = σ' j) : run step σ x t = run step σ' x t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [run, run, ih fun j hj => h j (by omega), h t (by omega)]

theorem block_div {C j : ℕ} (b : ℕ) (hj : j < C) : (b * C + j) / C = b := by
  rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hj, Nat.add_zero]

theorem block_mod {C j : ℕ} (b : ℕ) (hj : j < C) : (b * C + j) % C = j := by
  rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]

/-- The levels: the length `b0` of a block of level `0`, the number `sc g` of blocks of level `g` in
one of level `g + 1`, and the exploration `X g` of level `g`, of `ex g` slots. -/
structure Levels (R : Type*) where
  b0 : ℕ
  sc : ℕ → ℕ
  ex : ℕ → ℕ
  X : ℕ → ℕ → R

namespace Levels

variable (L : Levels R)

/-- The free slots of a block of level `g`. -/
def cp : ℕ → ℕ
  | 0 => L.b0
  | g + 1 => L.sc g * cp g - L.ex g

/-- The length of a block of level `g`. -/
def bl : ℕ → ℕ
  | 0 => L.b0
  | g + 1 => L.sc g * bl g

/-- The schedule `Z` with the explorations of level `g`: the first `ex g` of any `sc g * cp g`
consecutive slots execute the exploration. -/
def ins (g : ℕ) (Z : ℕ → R) (u : ℕ) : R :=
  if u % (L.sc g * L.cp g) < L.ex g then L.X g (u % (L.sc g * L.cp g))
  else Z (u / (L.sc g * L.cp g) * L.cp (g + 1) + (u % (L.sc g * L.cp g) - L.ex g))

/-- The schedule `Z` with the explorations of all levels below `g`, the highest inserted first. -/
def fill : ℕ → (ℕ → R) → ℕ → R
  | 0, Z => Z
  | g + 1, Z => fill g (L.ins g Z)

/-- The slot of `ins g Z` that executes the slot `u` of `Z`. -/
def ix (g u : ℕ) : ℕ :=
  u / L.cp (g + 1) * (L.sc g * L.cp g) + L.ex g + u % L.cp (g + 1)

/-- The slot of `fill g Z` that executes the slot `u` of `Z`. -/
def tm : ℕ → ℕ → ℕ
  | 0, u => u
  | g + 1, u => tm g (L.ix g u)

variable {L}

section one

variable {step : R → S → S} {g : ℕ} (hex : L.ex g < L.sc g * L.cp g)
include hex

theorem cp_pos : 0 < L.cp (g + 1) := by
  show 0 < L.sc g * L.cp g - L.ex g
  omega

/-- The exploration at the start of a block. -/
theorem ins_run_ex (Z : ℕ → R) (x : S) (b k : ℕ) (hk : k ≤ L.ex g) :
    run step (L.ins g Z) x (b * (L.sc g * L.cp g) + k) =
      run step (L.X g) (run step (L.ins g Z) x (b * (L.sc g * L.cp g))) k := by
  rw [run_add]
  refine run_congr _ _ _ fun j hj => ?_
  unfold ins
  rw [block_mod b (show j < L.sc g * L.cp g by omega), ite_eq_left (by omega)]

variable (hcl : ∀ x : S, run step (L.X g) x (L.ex g) = x)
include hcl

theorem ins_run_free (Z : ℕ → R) (x : S) (b : ℕ)
    (hb : run step (L.ins g Z) x (b * (L.sc g * L.cp g)) = run step Z x (b * L.cp (g + 1)))
    (k : ℕ) (hk : k ≤ L.cp (g + 1)) :
    run step (L.ins g Z) x (b * (L.sc g * L.cp g) + L.ex g + k) =
      run step Z x (b * L.cp (g + 1) + k) := by
  have hc : L.cp (g + 1) = L.sc g * L.cp g - L.ex g := rfl
  rw [run_add, ins_run_ex hex Z x b _ le_rfl, hcl, hb, run_add step Z]
  refine run_congr _ _ _ fun j hj => ?_
  unfold ins
  rw [Nat.add_assoc, block_mod b (show L.ex g + j < L.sc g * L.cp g by omega),
    block_div b (show L.ex g + j < L.sc g * L.cp g by omega), ite_eq_right (by omega),
    Nat.add_sub_cancel_left]

theorem ins_run_block (Z : ℕ → R) (x : S) (b : ℕ) :
    run step (L.ins g Z) x (b * (L.sc g * L.cp g)) = run step Z x (b * L.cp (g + 1)) := by
  have hc : L.cp (g + 1) = L.sc g * L.cp g - L.ex g := rfl
  induction b with
  | zero => rw [Nat.zero_mul, Nat.zero_mul]; rfl
  | succ b ih =>
    have := ins_run_free hex hcl Z x b ih (L.cp (g + 1)) le_rfl
    rw [Nat.add_one_mul, Nat.add_one_mul, ← this]
    congr 1
    omega

theorem ins_run (Z : ℕ → R) (x : S) (u : ℕ) :
    run step (L.ins g Z) x (L.ix g u) = run step Z x u := by
  have h := ins_run_free hex hcl Z x (u / L.cp (g + 1)) (ins_run_block hex hcl Z x _)
    (u % L.cp (g + 1)) (Nat.mod_lt _ (cp_pos hex)).le
  unfold ix
  rw [h]
  congr 1
  rw [Nat.mul_comm]
  exact Nat.div_add_mod _ _

end one

variable {step : R → S → S} (h0 : 0 < L.b0) (hex : ∀ g, L.ex g < L.sc g * L.cp g)
  (hcl : ∀ g (x : S), run step (L.X g) x (L.ex g) = x)

include hex hcl in
/-- **The inserted explorations do not change the schedule**: before the slot that executes `Z u`
the state is the one before `Z u` without insertions. -/
theorem run_tm (g : ℕ) (Z : ℕ → R) (x : S) (u : ℕ) :
    run step (L.fill g Z) x (L.tm g u) = run step Z x u := by
  induction g generalizing Z u with
  | zero => rfl
  | succ g ih =>
    show run step (L.fill g (L.ins g Z)) x (L.tm g (L.ix g u)) = _
    rw [ih, ins_run (hex g) (hcl g)]

include h0 hex in
theorem cp_pos' (g : ℕ) : 0 < L.cp g := by
  cases g with
  | zero => exact h0
  | succ g => exact cp_pos (hex g)

theorem le_tm (g u : ℕ) : u ≤ L.tm g u := by
  induction g generalizing u with
  | zero => exact le_rfl
  | succ g ih =>
    refine le_trans ?_ (ih _)
    have hc : L.cp (g + 1) = L.sc g * L.cp g - L.ex g := rfl
    unfold ix
    have h1 := Nat.div_add_mod u (L.cp (g + 1))
    have h2 : u / L.cp (g + 1) * L.cp (g + 1) ≤ u / L.cp (g + 1) * (L.sc g * L.cp g) :=
      Nat.mul_le_mul_left _ (by omega)
    rw [Nat.mul_comm] at h1
    omega

include h0 hex in
/-- The slots `b * cp g, …, (b + 1) * cp g - 1` of `Z` are executed in block `b` of level `g`. -/
theorem tm_block (g u : ℕ) :
    u / L.cp g * L.bl g ≤ L.tm g u ∧ L.tm g u < (u / L.cp g + 1) * L.bl g := by
  induction g generalizing u with
  | zero =>
    show u / L.b0 * L.b0 ≤ u ∧ u < (u / L.b0 + 1) * L.b0
    refine ⟨Nat.div_mul_le_self _ _, ?_⟩
    rw [Nat.mul_comm]
    exact Nat.lt_mul_div_succ u h0
  | succ g ih =>
    obtain ⟨h1, h2⟩ := ih (L.ix g u)
    have hcg := cp_pos' h0 hex g
    have hc : L.cp (g + 1) = L.sc g * L.cp g - L.ex g := rfl
    have hr := Nat.mod_lt u (cp_pos (hex g))
    have hx := hex g
    set q := u / L.cp (g + 1) with hq
    have hix : L.ix g u = q * (L.sc g * L.cp g) + L.ex g + u % L.cp (g + 1) := rfl
    have l1 : q * L.sc g ≤ L.ix g u / L.cp g := by
      rw [Nat.le_div_iff_mul_le hcg, hix, Nat.mul_assoc]; omega
    have l2 : L.ix g u / L.cp g < (q + 1) * L.sc g := by
      rw [Nat.div_lt_iff_lt_mul hcg, hix, Nat.mul_assoc, Nat.add_one_mul]; omega
    constructor
    · refine le_trans ?_ h1
      show q * (L.sc g * L.bl g) ≤ _
      rw [← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ l1
    · refine h2.trans_le ?_
      show _ ≤ (q + 1) * (L.sc g * L.bl g)
      rw [← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ l2

theorem fill_split {g G : ℕ} (h : g ≤ G) (Z : ℕ → R) : ∃ Z', L.fill G Z = L.fill g Z' := by
  induction G generalizing Z with
  | zero => rw [Nat.le_zero.1 h]; exact ⟨Z, rfl⟩
  | succ G ih =>
    rcases Nat.lt_or_ge G g with h' | h'
    · rw [show g = G + 1 by omega]; exact ⟨Z, rfl⟩
    · exact ih h' (L.ins G Z)

include h0 hex hcl in
/-- **Every aligned block contains a complete exploration of every level** ([Pattanayak2026Rendezvous]
Lemma 5.10 (i), PDF p.27): in block `b` of level `g + 1` the run passes through all states of the
exploration of level `g`, from one state `y`. -/
theorem window {g G : ℕ} (hg : g < G) (Z : ℕ → R) (x : S) (b : ℕ) :
    ∃ y, ∀ k < L.ex g, ∃ t, b * L.bl (g + 1) ≤ t ∧ t < (b + 1) * L.bl (g + 1) ∧
      run step (L.fill G Z) x t = run step (L.X g) y k := by
  obtain ⟨Z', hZ⟩ := fill_split (L := L) (show g + 1 ≤ G from hg) Z
  refine ⟨run step (L.ins g Z') x (b * (L.sc g * L.cp g)), fun k hk => ?_⟩
  set u := b * (L.sc g * L.cp g) + k with hu
  have hcg := cp_pos' h0 hex g
  have hx := hex g
  obtain ⟨h1, h2⟩ := tm_block h0 hex g u
  have l1 : b * L.sc g ≤ u / L.cp g := by
    rw [Nat.le_div_iff_mul_le hcg, hu, Nat.mul_assoc]; omega
  have l2 : u / L.cp g < (b + 1) * L.sc g := by
    rw [Nat.div_lt_iff_lt_mul hcg, hu, Nat.mul_assoc, Nat.add_one_mul]; omega
  refine ⟨L.tm g u, ?_, ?_, ?_⟩
  · refine le_trans ?_ h1
    show b * (L.sc g * L.bl g) ≤ _
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ l1
  · refine h2.trans_le ?_
    show _ ≤ (b + 1) * (L.sc g * L.bl g)
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ l2
  · rw [hZ]
    show run step (L.fill g (L.ins g Z')) x (L.tm g u) = _
    rw [run_tm hex hcl, hu, ins_run_ex hx Z' x b k hk.le]

end Levels

/-! ## Tables chosen in the increasing order of the labels -/

/-- The table in which the entry of `l` is chosen from the entries of the smaller labels. -/
def tableOf {α : Type*} (d : α) (F : (ℕ → α) → α) (l : ℕ) : α :=
  F fun m => if _h : m < l then tableOf d F m else d
termination_by l

/-- If for every family there is an entry in relation `B` with all its members, there is a table
in which every entry is in relation `B` with all smaller ones. -/
theorem exists_tableOf {α : Type*} [Nonempty α] {B : α → α → ℕ → Prop}
    (h : ∀ P : ℕ → α, ∃ σ, ∀ m, B σ (P m) m) : ∃ ρ : ℕ → α, ∀ l m, m < l → B (ρ l) (ρ m) m := by
  choose F hF using h
  refine ⟨tableOf (Classical.arbitrary α) F, fun l m hml => ?_⟩
  have h1 := hF (fun m => if _h : m < l then tableOf (Classical.arbitrary α) F m
    else Classical.arbitrary α) m
  rw [dite_eq_left hml] at h1
  rw [tableOf]
  exact h1

end MobilityMatters.Survey.Rendezvous.Shared.WindowSchedule

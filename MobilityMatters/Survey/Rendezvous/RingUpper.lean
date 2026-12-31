module

public import MobilityMatters.Survey.Rendezvous.LabelledArbitrary
public import MobilityMatters.Survey.Rendezvous.RingCodeLower
public import MobilityMatters.Graphs.PortGraphMask

@[expose] public section

/-!
# Labelled rendezvous on rings with a simultaneous start, in `O(d log λ)` rounds (12 Nov 2026)

Row 6 of `verify/survey/rendezvous.md`, `obligation_Dessmark2006Deterministic_labelled_rings_simultaneous_0`
([Dessmark2006Deterministic] Theorem 3.1, upper half), and row 27 (`Θ(d log λ)`, whose lower half
is row 26, `RingCodeLower`).

**The algorithm** (a variant of the source's §3.1, with the two schedules of the source in
fixed-length halves instead of time slices).  An agent with label `ℓ` has the **class**
`κ ℓ = size (size ℓ)` (so `size ℓ < 2^κ ≤ 2 size ℓ + 1`).  Time is cut into **stages**
`s = 0, 1, …` of `16 · 2^s` rounds, each in two halves of `8 · 2^s` rounds:

* **half A** (the source's *Different-Length-Labels*): sub-phases `p = 0, …, s` of `4 · 2^p`
  rounds, then a pause; in the sub-phase `p = s − κ` the agent makes one **excursion** of radius
  `2^p` (`2^p` steps one way, `2^{p+1}` back, `2^p` steps back to its start), otherwise it stays;
* **half B** (the source's *Similar-Length-Labels*): if `κ ≤ s`, `2^κ` blocks of `4 · 2^{s+1−κ}`
  rounds; in the block `i` the agent makes an excursion of radius `2^{s+1−κ}` if the bit `i` of
  its label is set, and stays otherwise.

Every boundary of a stage, a half, or a sub-phase of half A is the same for all labels; the
blocks of half B are the same for the labels of one class.  Two agents of different classes
meet in half A of the stage `κ_min + ⌈log₂ d⌉` (the agent of the smaller class makes an
excursion of radius at least `d` while the other one stays); two agents of one class meet in
half B of that stage, in the block of the first bit where their labels differ.  The stages up to
it take `O(2^κ_min · d) = O(d log λ)` rounds.

## Contents

1. the schedule, as a displacement `X ℓ t ∈ ℤ`; the meeting window (`window`); the time bound
   (`T_window_le`, `192 · d · (⌊log₂ λ⌋ + 1)`);
2. the line view of a ring port graph: the straight walk `Φ` through the start (forward = the
   agent's port `0`), and every node within distance `m` is on it within `m` (`walk_Φ`);
3. the program `rProgram` (the register holds `pair t plusPort`; an agent that sees the other
   one stays for ever), its solo runs (`solo_iter`), the synchronous run (`r_run_eq`);
4. the rows: `upper` (`ClaimT`, read on the admitted instances), row 6
   (`obligation_Dessmark2006Deterministic_labelled_rings_simultaneous_0`) and row 27
   (`obligation_optimal_time_labelled_rings_simultaneous`, with `RingCodeLower` for the lower
   half).

Row 6 is generated as `ClaimT M Bound.finite` since 12 Nov 2026 (`CLAIM_ADMITTED_FAMILIES`): as a
`Claim` its time bound would be read on every two-agent port graph of the engine, not only on
the rings (defect queue item 30).
-/

namespace MobilityMatters.Survey.Rendezvous.RingUpper

/-! ## 1. The schedule -/

/-- **An excursion of radius `r`**: the displacement after `u` rounds (`r` steps forward, `2r`
back, `r` forward). -/
def exc (r u : ℕ) : ℤ :=
  if u ≤ r then (u : ℤ) else if u ≤ 3 * r then 2 * (r : ℤ) - u else (u : ℤ) - 4 * r

/-- An excursion of radius `r` starts at displacement `0`: before any step, the agent is at its start. -/
theorem exc_zero (r : ℕ) : exc r 0 = 0 := by simp [exc]

/-- An excursion of radius `r` lasts `4 * r` rounds and returns to displacement `0`, so it can be followed by the next segment without a jump. -/
theorem exc_end (r : ℕ) : exc r (4 * r) = 0 := by
  unfold exc; split_ifs <;> push_cast <;> omega

/-- Successive displacements of an excursion of radius `r` differ by at most one: each round moves the agent by at most one step, in either direction. -/
theorem exc_step (r u : ℕ) : |exc r (u + 1) - exc r u| ≤ 1 := by
  unfold exc; rw [abs_le]; split_ifs <;> push_cast <;> constructor <;> omega

/-- **An excursion covers the ball**: every displacement `j` with `|j| ≤ r` is reached before
the end. -/
theorem exc_cover (r : ℕ) (hr : 1 ≤ r) (j : ℤ) (hj : |j| ≤ r) : ∃ u < 4 * r, exc r u = j := by
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg j
  · refine ⟨m, ?_, ?_⟩
    · have : (m : ℤ) ≤ r := le_trans (le_abs_self _) hj
      omega
    · have : (m : ℤ) ≤ r := le_trans (le_abs_self _) hj
      unfold exc; rw [ite_eq_left (by omega)]
  · have : (m : ℤ) ≤ r := by rw [abs_neg] at hj; exact le_trans (le_abs_self _) hj
    refine ⟨2 * r + m, by omega, ?_⟩
    unfold exc; rw [ite_eq_right (by omega), ite_eq_left (by omega)]; push_cast; ring

/-- A segment: an excursion of radius `r`, or a stay of the same length (`4r`). -/
def seg (b : Bool) (r : ℕ) : ℕ → ℤ := if b then exc r else fun _ => 0

/-- **Concatenation** of a piece of length `len` and the rest. -/
def cat (len : ℕ) (f g : ℕ → ℤ) (u : ℕ) : ℤ := if u < len then f u else g (u - len)

/-- Before the first piece ends, concatenation agrees with it: if `u < len`, then `cat len f g u = f u`. -/
theorem cat_lt {len : ℕ} {f g : ℕ → ℤ} {u : ℕ} (h : u < len) : cat len f g u = f u := by
  simp [cat, h]

/-- After the first piece of length `len`, concatenation is the second piece shifted by `len`: at time `len + v` it reads `g v`. -/
theorem cat_add (len : ℕ) (f g : ℕ → ℤ) (v : ℕ) : cat len f g (len + v) = g v := by
  simp [cat]

/-- One step changes the displacement by at most one. -/
def Lip (f : ℕ → ℤ) : Prop := ∀ u, |f (u + 1) - f u| ≤ 1

/-- A step of a concatenation changes the displacement by at most one, provided the step inside `f` is bounded (`hf`, and `hfl` at the boundary `u + 1 = len`), `f` ends at `0` and `g` starts at `0` (`hfe`, `hg0`), and steps inside `g` are bounded (`hg`). The boundary case uses `f len = 0` and `g 0 = 0` so the hand-over itself is a step of size at most one. -/
theorem cat_step {len : ℕ} {f g : ℕ → ℤ} (u : ℕ) (hf : u + 1 < len → |f (u + 1) - f u| ≤ 1)
    (hfl : u + 1 = len → |f (u + 1) - f u| ≤ 1) (hfe : f len = 0) (hg0 : g 0 = 0)
    (hg : len ≤ u → |g (u - len + 1) - g (u - len)| ≤ 1) :
    |cat len f g (u + 1) - cat len f g u| ≤ 1 := by
  unfold cat
  by_cases h1 : u + 1 < len
  · rw [ite_eq_left h1, ite_eq_left (by omega)]; exact hf h1
  · by_cases h2 : u < len
    · rw [ite_eq_right h1, ite_eq_left h2, show u + 1 - len = 0 by omega, hg0]
      have h := hfl (by omega)
      rwa [show u + 1 = len by omega, hfe] at h
    · rw [ite_eq_right h1, ite_eq_right h2, show u + 1 - len = u - len + 1 by omega]
      exact hg (by omega)

/-- The concatenation of two 1-Lipschitz pieces (`Lip f`, `Lip g`) is 1-Lipschitz when `f` ends at `0` (`hfe`) and `g` starts at `0` (`hg0`), so consecutive segments join without a jump. -/
theorem cat_lip {len : ℕ} {f g : ℕ → ℤ} (hf : Lip f) (hfe : f len = 0) (hg : Lip g)
    (hg0 : g 0 = 0) : Lip (cat len f g) :=
  fun u => cat_step u (fun _ => hf u) (fun _ => hf u) hfe hg0 (fun _ => hg _)

/-- A concatenation starts at `0` when both pieces start at `0` (`hf`, `hg`): at time `0` it reads `f 0` or, for `len = 0`, `g 0`. -/
theorem cat_zero {len : ℕ} {f g : ℕ → ℤ} (hf : f 0 = 0) (hg : g 0 = 0) : cat len f g 0 = 0 := by
  unfold cat; split_ifs <;> simp_all

/-- The constant displacement `0` (the stay) is 1-Lipschitz: consecutive values differ by `0`. -/
theorem zero_lip : Lip (fun _ => (0 : ℤ)) := fun _ => by simp

/-- A segment is 1-Lipschitz for either choice of `b`: when `b` is true it is the excursion `exc r`, and when `b` is false it is the constant stay `0`. -/
theorem seg_lip (b : Bool) (r : ℕ) : Lip (seg b r) := by
  intro u; cases b
  · simp [seg]
  · simpa [seg] using exc_step r u

/-- A segment starts at displacement `0` for either choice of `b`: the excursion starts at `0`, and the stay is constantly `0`. -/
theorem seg_zero (b : Bool) (r : ℕ) : seg b r 0 = 0 := by
  cases b <;> simp [seg, exc_zero]

/-- A segment of length `4 * r` ends at displacement `0` for either choice of `b`: the excursion returns to its start, and the stay is constantly `0`. -/
theorem seg_end (b : Bool) (r : ℕ) : seg b r (4 * r) = 0 := by
  cases b <;> simp [seg, exc_end]

/-- The **class** of a label. -/
def κ (ℓ : ℕ) : ℕ := Nat.size (Nat.size ℓ)

/-- **Half A** from the sub-phase `p` on (`m` sub-phases), for the class `k` in the stage `s`. -/
def subs (k s : ℕ) : ℕ → ℕ → ℕ → ℤ
  | _, 0 => fun _ => 0
  | p, m + 1 => cat (4 * 2 ^ p) (seg (decide (p + k = s)) (2 ^ p)) (subs k s (p + 1) m)

/-- **Half B** from the block `i` on (`m` blocks of radius `r`), for the label `ℓ`. -/
def blocks (ℓ r : ℕ) : ℕ → ℕ → ℕ → ℤ
  | _, 0 => fun _ => 0
  | i, m + 1 => cat (4 * r) (seg (ℓ.testBit i) r) (blocks ℓ r (i + 1) m)

/-- Half B of the stage `s`. -/
def halfB (ℓ s : ℕ) : ℕ → ℤ :=
  if κ ℓ ≤ s then blocks ℓ (2 ^ (s + 1 - κ ℓ)) 0 (2 ^ κ ℓ) else fun _ => 0

/-- The stage `s` (`16 · 2^s` rounds). -/
def stage (ℓ s : ℕ) : ℕ → ℤ := cat (8 * 2 ^ s) (subs (κ ℓ) s 0 (s + 1)) (halfB ℓ s)

/-- The stages from `s` on. -/
def stages (ℓ : ℕ) (s t : ℕ) : ℤ :=
  if t < 16 * 2 ^ s then stage ℓ s t else stages ℓ (s + 1) (t - 16 * 2 ^ s)
termination_by t
decreasing_by have := Nat.two_pow_pos s; omega

/-- **The displacement** of the agent labelled `ℓ` after `t` rounds, in its own frame. -/
def X (ℓ : ℕ) : ℕ → ℤ := stages ℓ 0

/-- The stages from `s` on, unfolded one stage at a time: the stage `s` itself, of length `16 * 2 ^ s`, followed by the stages from `s + 1` on, shifted by that length via `cat`. This is the definition of `stages` written as a single concatenation, for every starting time `t` and every stage `s`. -/
theorem stages_eq (ℓ s t : ℕ) :
    stages ℓ s t = cat (16 * 2 ^ s) (stage ℓ s) (stages ℓ (s + 1)) t := by
  rw [stages]; rfl

/-- The length of `m` sub-phases from `p` on. -/
def A : ℕ → ℕ → ℕ
  | _, 0 => 0
  | p, j + 1 => 4 * 2 ^ p + A (p + 1) j

/-- The offset of the next sub-phase after the `j`-th sub-phase from `p`: `A p j` is the total length of the first `j` sub-phases starting at `p` (each sub-phase `q` lasting `4 * 2 ^ q`), and adding the length `4 * 2 ^ p` of the sub-phase at `p` gives the length of the first `j + 1` sub-phases, `4 * 2 ^ (p + j)`. -/
theorem A_eq : ∀ p j, A p j + 4 * 2 ^ p = 4 * 2 ^ (p + j)
  | p, 0 => by simp [A]
  | p, j + 1 => by
    have := A_eq (p + 1) j
    simp only [A]; rw [show p + (j + 1) = p + 1 + j by omega, ← this, pow_succ]; ring

/-- Half A, from sub-phase `p` on, for `m` sub-phases, starts at displacement `0`: at time `0` the agent is at its start, whatever the class `k`, stage `s`, starting sub-phase `p` and number `m` of sub-phases. For `m = 0` this is the constant stay; otherwise it follows from `seg_zero` and the induction hypothesis through `cat_zero`. -/
theorem subs_zero (k s : ℕ) : ∀ p m, subs k s p m 0 = 0
  | _, 0 => rfl
  | p, m + 1 => cat_zero (seg_zero _ _) (subs_zero k s (p + 1) m)

/-- Past the end of half A from sub-phase `p` on: once `u` reaches `A p m`, the total length of the `m` sub-phases starting at `p`, the displacement of `subs k s p m` is `0`. The class `k` and stage `s` are irrelevant, since every segment ends at `0` and the exhausted tail is the constant stay. -/
theorem subs_beyond (k s : ℕ) : ∀ p m u, A p m ≤ u → subs k s p m u = 0
  | _, 0, _, _ => rfl
  | p, m + 1, u, h => by
    simp only [A] at h
    simp only [subs, cat]
    rw [ite_eq_right (by omega)]
    exact subs_beyond k s (p + 1) m _ (by omega)

/-- Half A from sub-phase `p` on is 1-Lipschitz: consecutive displacements of `subs k s p m` differ by at most one, for every class `k`, stage `s`, starting sub-phase `p` and number `m` of sub-phases. Each segment is 1-Lipschitz by `seg_lip` and joins the next at displacement `0`, so `cat_lip` applies inductively. -/
theorem subs_lip (k s : ℕ) : ∀ p m, Lip (subs k s p m)
  | _, 0 => zero_lip
  | p, m + 1 => cat_lip (seg_lip _ _) (seg_end _ _) (subs_lip k s (p + 1) m) (subs_zero k s _ _)

/-- Reading off one sub-phase of half A: if `j < m`, the `j`-th sub-phase from `p` starts at offset `A p j` and lasts `4 * 2 ^ (p + j)` rounds. At offset `A p j + v`, with `v` inside that sub-phase, `subs k s p m` equals the segment `seg (decide (p + j + k = s)) (2 ^ (p + j)) v`: an excursion of radius `2 ^ (p + j)` exactly when `p + j + k = s`, and the stay otherwise. -/
theorem subs_eval (k s : ℕ) : ∀ j p m v, j < m → v < 4 * 2 ^ (p + j) →
    subs k s p m (A p j + v) = seg (decide (p + j + k = s)) (2 ^ (p + j)) v
  | 0, p, m + 1, v, _, hv => by simp only [A, Nat.zero_add, add_zero] at hv ⊢; simp [subs, cat_lt hv]
  | j + 1, p, m + 1, v, hj, hv => by
    simp only [A, subs]
    rw [Nat.add_assoc, cat_add, show p + (j + 1) = p + 1 + j by omega]
    exact subs_eval k s j (p + 1) m v (by omega) (by rwa [show p + 1 + j = p + (j + 1) by omega])

/-- Half B, from block `i` on, for `m` blocks of radius `r`, starts at displacement `0`: at time `0` the agent is at its start, whatever the label `ℓ`, starting block `i` and number `m` of blocks. For `m = 0` this is the constant stay; otherwise it follows from `seg_zero` and the induction hypothesis through `cat_zero`. -/
theorem blocks_zero (ℓ r : ℕ) : ∀ i m, blocks ℓ r i m 0 = 0
  | _, 0 => rfl
  | i, m + 1 => cat_zero (seg_zero _ _) (blocks_zero ℓ r (i + 1) m)

/-- Past the end of half B from block `i` on: once `u` reaches `4 * r * m`, the total length of the `m` blocks of radius `r`, the displacement of `blocks ℓ r i m` is `0`. The label `ℓ` and starting block `i` are irrelevant, since every segment ends at `0` and the exhausted tail is the constant stay. -/
theorem blocks_beyond (ℓ r : ℕ) : ∀ i m u, 4 * r * m ≤ u → blocks ℓ r i m u = 0
  | _, 0, _, _ => rfl
  | i, m + 1, u, h => by
    simp only [blocks, cat]
    rw [ite_eq_right (by nlinarith)]
    exact blocks_beyond ℓ r (i + 1) m _ (by rw [Nat.mul_succ] at h; omega)

/-- Half B from block `i` on is 1-Lipschitz: consecutive displacements of `blocks ℓ r i m` differ by at most one, for every label `ℓ`, radius `r`, starting block `i` and number `m` of blocks. Each segment is 1-Lipschitz by `seg_lip` and joins the next at displacement `0`, so `cat_lip` applies inductively. -/
theorem blocks_lip (ℓ r : ℕ) : ∀ i m, Lip (blocks ℓ r i m)
  | _, 0 => zero_lip
  | i, m + 1 => cat_lip (seg_lip _ _) (seg_end _ _) (blocks_lip ℓ r (i + 1) m) (blocks_zero ℓ r _ _)

/-- Reading off one block of half B: if `j < m`, the `j`-th block from `i` starts at offset `4 * r * j` and lasts `4 * r` rounds. At offset `4 * r * j + v`, with `v` inside that block, `blocks ℓ r i m` equals the segment `seg (ℓ.testBit (i + j)) r v`: an excursion of radius `r` exactly when the bit `i + j` of the label `ℓ` is set, and the stay otherwise. -/
theorem blocks_eval (ℓ r : ℕ) : ∀ j i m v, j < m → v < 4 * r →
    blocks ℓ r i m (4 * r * j + v) = seg (ℓ.testBit (i + j)) r v
  | 0, i, m + 1, v, _, hv => by simp [blocks, cat_lt hv]
  | j + 1, i, m + 1, v, hj, hv => by
    simp only [blocks]
    rw [show 4 * r * (j + 1) + v = 4 * r + (4 * r * j + v) by ring, cat_add,
      show i + (j + 1) = i + 1 + j by omega]
    exact blocks_eval ℓ r j (i + 1) m v (by omega) hv

/-- Half B of the stage `s` starts at displacement `0`. If `κ ℓ ≤ s` it is `blocks ℓ (2 ^ (s + 1 - κ ℓ)) 0 (2 ^ κ ℓ)`, so `blocks_zero` applies; otherwise it is the constant stay `0`. -/
theorem halfB_zero (ℓ s : ℕ) : halfB ℓ s 0 = 0 := by
  unfold halfB; split_ifs
  · exact blocks_zero _ _ _ _
  · rfl

/-- Half B of the stage `s` is 1-Lipschitz: consecutive displacements of `halfB ℓ s` differ by at most one. If `κ ℓ ≤ s` it is the block concatenation `blocks ℓ (2 ^ (s + 1 - κ ℓ)) 0 (2 ^ κ ℓ)`, so `blocks_lip` applies; otherwise it is the constant stay `0`, which is 1-Lipschitz by `zero_lip`. -/
theorem halfB_lip (ℓ s : ℕ) : Lip (halfB ℓ s) := by
  unfold halfB; split_ifs
  · exact blocks_lip _ _ _ _
  · exact zero_lip

/-- Splitting a power of two at a class `k ≤ s`: the truncated exponent `s + 1 - k` plus `k` is `s + 1`, so `2 ^ (s + 1 - k) * 2 ^ k = 2 ^ (s + 1) = 2 * 2 ^ s`. This is what makes the `2 ^ κ ℓ` blocks of half B, each of radius `2 ^ (s + 1 - κ ℓ)`, fill exactly the second half of the stage. -/
theorem pow_split {k s : ℕ} (h : k ≤ s) : 2 ^ (s + 1 - k) * 2 ^ k = 2 * 2 ^ s := by
  rw [← pow_add, show s + 1 - k + k = s + 1 by omega, pow_succ]; ring

/-- Half B ends at displacement `0` after its `8 * 2 ^ s` rounds. If `κ ℓ ≤ s`, half B is `blocks ℓ (2 ^ (s + 1 - κ ℓ)) 0 (2 ^ κ ℓ)`, whose total length `4 * 2 ^ (s + 1 - κ ℓ) * 2 ^ κ ℓ` equals `8 * 2 ^ s` by `pow_split`, so `blocks_beyond` applies; otherwise half B is the constant stay. -/
theorem halfB_end (ℓ s : ℕ) : halfB ℓ s (8 * 2 ^ s) = 0 := by
  unfold halfB; split_ifs with h
  · apply blocks_beyond
    have := pow_split h; nlinarith
  · rfl

/-- Half A of the stage `s` fits in the first half of the stage: `A 0 (s + 1)`, the total length of the `s + 1` sub-phases `p = 0, …, s` starting at `p = 0`, is at most `8 * 2 ^ s`. By `A_eq` it is `4 * 2 ^ (s + 1) - 4`. -/
theorem A_le (s : ℕ) : A 0 (s + 1) ≤ 8 * 2 ^ s := by
  have := A_eq 0 (s + 1); simp only [pow_zero, Nat.zero_add, pow_succ] at this; omega

/-- A whole stage is 1-Lipschitz: consecutive displacements of `stage ℓ s` differ by at most one. The stage is `cat (8 * 2 ^ s)` of half A (`subs (κ ℓ) s 0 (s + 1)`) and half B; both halves are 1-Lipschitz, half A ends at displacement `0` by `subs_beyond` and `A_le`, and half B starts at `0`. -/
theorem stage_lip (ℓ s : ℕ) : Lip (stage ℓ s) :=
  cat_lip (subs_lip _ _ _ _) (subs_beyond _ _ _ _ _ (A_le s)) (halfB_lip ℓ s) (halfB_zero ℓ s)

/-- A stage starts at displacement `0`: `stage ℓ s 0 = 0`, since both halves, half A (`subs (κ ℓ) s 0 (s + 1)`) and half B, start at `0`. -/
theorem stage_zero (ℓ s : ℕ) : stage ℓ s 0 = 0 := cat_zero (subs_zero _ _ _ _) (halfB_zero _ _)

/-- A stage ends at displacement `0`: after its `16 * 2 ^ s` rounds, `stage ℓ s` is at `0`. Writing `16 * 2 ^ s` as `8 * 2 ^ s + 8 * 2 ^ s` reduces the concatenation to half B at its own end, which is `0` by `halfB_end`. -/
theorem stage_end (ℓ s : ℕ) : stage ℓ s (16 * 2 ^ s) = 0 := by
  unfold stage; rw [show 16 * 2 ^ s = 8 * 2 ^ s + 8 * 2 ^ s by ring, cat_add, halfB_end]

/-- The stages from any starting stage `s` begin at displacement `0`: `stages ℓ s 0 = 0`, because time `0` lies inside the first stage and `stage ℓ s 0 = 0`. -/
theorem stages_zero (ℓ s : ℕ) : stages ℓ s 0 = 0 := by
  rw [stages_eq, cat_lt (by positivity)]; exact stage_zero ℓ s

/-- The stages from any starting stage `s` move by at most one node per round: consecutive displacements of `stages ℓ s` differ by at most one, for every `u`. This is proved by strong induction on `u`, stepping across a stage boundary with `cat_step`, using `stage_lip` inside a stage, `stage_end` at the boundary and `stages_zero` for the next stage. -/
theorem stages_step (ℓ : ℕ) : ∀ u s, |stages ℓ s (u + 1) - stages ℓ s u| ≤ 1 := by
  intro u
  induction u using Nat.strong_induction_on with
  | _ u ih =>
    intro s
    rw [stages_eq, stages_eq]
    refine cat_step u (fun _ => stage_lip ℓ s u) (fun _ => stage_lip ℓ s u) (stage_end ℓ s)
      (stages_zero ℓ (s + 1)) (fun h => ih _ ?_ _)
    have := Nat.two_pow_pos s; omega

/-- **The displacement moves by at most one node per round.** -/
theorem X_step (ℓ u : ℕ) : |X ℓ (u + 1) - X ℓ u| ≤ 1 := stages_step ℓ u 0

/-- The displacement `X ℓ` starts at `0`: before any round, the agent labelled `ℓ` is at its start. -/
theorem X_zero (ℓ : ℕ) : X ℓ 0 = 0 := stages_zero ℓ 0

/-- The start of the stage `s`. -/
def T : ℕ → ℕ
  | 0 => 0
  | s + 1 => T s + 16 * 2 ^ s

/-- The start time `T s` of the stage `s` satisfies `T s + 16 = 16 * 2 ^ s`: the length of one stage, so `T (s + 1) = T s + 16 * 2 ^ s` and the stages tile time without gaps. -/
theorem T_eq : ∀ s, T s + 16 = 16 * 2 ^ s
  | 0 => rfl
  | s + 1 => by have := T_eq s; simp only [T, pow_succ]; omega

/-- At absolute time `T s + u`, the displacement `X ℓ` is the displacement `u` rounds into the stages from `s` on: `X ℓ (T s + u) = stages ℓ s u`. In particular, `T s` is the start of the stage `s`. -/
theorem X_T (ℓ : ℕ) : ∀ s u, X ℓ (T s + u) = stages ℓ s u
  | 0, u => by simp [X, T]
  | s + 1, u => by
    have := X_T ℓ s (16 * 2 ^ s + u)
    rw [show T (s + 1) + u = T s + (16 * 2 ^ s + u) by simp [T]; ring, this, stages_eq, cat_add]

/-- **Inside a stage.** -/
theorem X_stage (ℓ s u : ℕ) (h : u < 16 * 2 ^ s) : X ℓ (T s + u) = stage ℓ s u := by
  rw [X_T, stages_eq, cat_lt h]

/-- **Half A, sub-phase `p` of the stage `s`.** -/
theorem X_halfA (ℓ s p v : ℕ) (hp : p ≤ s) (hv : v < 4 * 2 ^ p) :
    X ℓ (T s + (A 0 p + v)) = seg (decide (p + κ ℓ = s)) (2 ^ p) v := by
  have h1 := A_eq 0 p
  have h2 : 2 ^ p ≤ 2 ^ s := Nat.pow_le_pow_right (by norm_num) hp
  simp only [pow_zero, Nat.zero_add] at h1
  rw [X_stage _ _ _ (by omega), stage, cat_lt (by omega)]
  have := subs_eval (κ ℓ) s p 0 (s + 1) v (by omega) (by simpa using hv)
  simpa using this

/-- **Half B, block `i` of the stage `s`** (`κ ℓ ≤ s`). -/
theorem X_halfB (ℓ s i v : ℕ) (hk : κ ℓ ≤ s) (hi : i < 2 ^ κ ℓ)
    (hv : v < 4 * 2 ^ (s + 1 - κ ℓ)) :
    X ℓ (T s + (8 * 2 ^ s + (4 * 2 ^ (s + 1 - κ ℓ) * i + v))) =
      seg (ℓ.testBit i) (2 ^ (s + 1 - κ ℓ)) v := by
  have hsplit := pow_split hk
  have hlt : 4 * 2 ^ (s + 1 - κ ℓ) * i + v < 8 * 2 ^ s := by
    have : 4 * 2 ^ (s + 1 - κ ℓ) * (i + 1) ≤ 4 * 2 ^ (s + 1 - κ ℓ) * 2 ^ κ ℓ :=
      Nat.mul_le_mul_left _ hi
    nlinarith
  rw [X_stage _ _ _ (by omega), stage, cat_add, halfB, ite_eq_left hk,
    blocks_eval _ _ i 0 _ v hi hv, Nat.zero_add]

/-! ### The meeting window -/

/-- The power of two indexed by `Nat.size m` is at most `2 * m + 1`. This bounds `2 ^ κ ℓ = 2 ^ (Nat.size (Nat.size ℓ))` in terms of the label, and is used for the time bound in `T_window_le`. -/
theorem size_pow_le (m : ℕ) : 2 ^ Nat.size m ≤ 2 * m + 1 := by
  rcases Nat.eq_zero_or_pos (Nat.size m) with h | h
  · rw [h]; omega
  · obtain ⟨j, hj⟩ : ∃ j, Nat.size m = j + 1 := ⟨Nat.size m - 1, by omega⟩
    have : 2 ^ j ≤ m := Nat.lt_size.1 (by omega)
    rw [hj, pow_succ]; omega

/-- Every label `ℓ` is strictly below `2 ^ (2 ^ κ ℓ)`, where `κ ℓ = Nat.size (Nat.size ℓ)` is the class of `ℓ`. No hypothesis on `ℓ` is needed: `ℓ < 2 ^ (Nat.size ℓ)` and `Nat.size ℓ ≤ 2 ^ κ ℓ` give the bound by monotonicity of powers of two. -/
theorem lt_pow_κ (ℓ : ℕ) : ℓ < 2 ^ (2 ^ κ ℓ) :=
  lt_of_lt_of_le (Nat.lt_size_self ℓ)
    (Nat.pow_le_pow_right (by norm_num) (Nat.lt_size_self (Nat.size ℓ)).le)

/-- The class `κ = Nat.size ∘ Nat.size` is monotone: if `h : a ≤ b` then `κ a ≤ κ b`. This follows by applying monotonicity of `Nat.size` twice. -/
theorem κ_mono {a b : ℕ} (h : a ≤ b) : κ a ≤ κ b :=
  Nat.size_le_size (Nat.size_le_size h)

/-- The class of the minimum is the minimum of the classes: `κ (min a b) = min (κ a) (κ b)`. Either `a ≤ b`, so both minima pick `a` and `κ a` by `κ_mono`, or `b ≤ a`, so both pick `b` and `κ b`. -/
theorem κ_min (a b : ℕ) : κ (min a b) = min (κ a) (κ b) := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, min_eq_left (κ_mono h)]
  · rw [min_eq_right h, min_eq_right (κ_mono h)]

/-- The radius of the meeting stage: `2^p ≥ d`, `p = size (d − 1)`. -/
theorem le_pow_size (d : ℕ) (hd : 1 ≤ d) : d ≤ 2 ^ Nat.size (d - 1) := by
  have := Nat.lt_size_self (d - 1); omega

/-- **The meeting window**: for two distinct labels and a distance `d ≥ 1`, a window of `4r`
rounds, `r ≥ d`, ending by the end of the stage `min κ + size (d − 1)`, in which one agent makes
an excursion of radius `r` while the other one stays at its start. -/
theorem window (a b d : ℕ) (hab : a ≠ b) (hd : 1 ≤ d) :
    ∃ t0 r, d ≤ r ∧ t0 + 4 * r ≤ T (min (κ a) (κ b) + Nat.size (d - 1) + 1) ∧
      ((∀ v < 4 * r, X a (t0 + v) = exc r v ∧ X b (t0 + v) = 0) ∨
       (∀ v < 4 * r, X b (t0 + v) = exc r v ∧ X a (t0 + v) = 0)) := by
  set p := Nat.size (d - 1) with hp
  have hdp : d ≤ 2 ^ p := le_pow_size d hd
  have hTs : ∀ s, T (s + 1) = T s + 16 * 2 ^ s := fun s => rfl
  -- half A, when the classes differ
  have halfA_win : ∀ x y : ℕ, κ x < κ y →
      ∃ t0 r, d ≤ r ∧ t0 + 4 * r ≤ T (κ x + p + 1) ∧
        ∀ v < 4 * r, X x (t0 + v) = exc r v ∧ X y (t0 + v) = 0 := by
    intro x y hxy
    set s := κ x + p
    refine ⟨T s + A 0 p, 2 ^ p, hdp, ?_, fun v hv => ⟨?_, ?_⟩⟩
    · have h1 := A_eq 0 p
      have h2 : 2 ^ p ≤ 2 ^ s := Nat.pow_le_pow_right (by norm_num) (by omega)
      simp only [pow_zero, Nat.zero_add] at h1
      rw [hTs]; omega
    · rw [Nat.add_assoc, X_halfA x s p v (by omega) hv]
      simp [seg, show p + κ x = s by omega]
    · rw [Nat.add_assoc, X_halfA y s p v (by omega) hv]
      simp [seg, show p + κ y ≠ s by omega]
  rcases lt_trichotomy (κ a) (κ b) with h | h | h
  · obtain ⟨t0, r, h1, h2, h3⟩ := halfA_win a b h
    exact ⟨t0, r, h1, by rwa [min_eq_left h.le], Or.inl h3⟩
  · -- one class: half B, the block of a differing bit
    set k := κ a
    set s := k + p
    obtain ⟨i, hi⟩ := LabelBits.exists_bit hab
    have hik : i < 2 ^ k := by
      by_contra hc
      push Not at hc
      have ha : a.testBit i = false :=
        Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (lt_pow_κ a)
          (Nat.pow_le_pow_right (by norm_num) hc))
      have hb : b.testBit i = false :=
        Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (lt_pow_κ b)
          (Nat.pow_le_pow_right (by norm_num) (h ▸ hc)))
      exact hi (ha.trans hb.symm)
    have hks : k ≤ s := by omega
    have hr : s + 1 - k = p + 1 := by omega
    have hsplit := pow_split hks
    set r := 2 ^ (s + 1 - k)
    have hdr : d ≤ r := by
      have : 2 ^ p ≤ 2 ^ (s + 1 - k) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    have hend : T s + (8 * 2 ^ s + 4 * r * i) + 4 * r ≤ T (min (κ a) (κ b) + p + 1) := by
      rw [← h, min_self, hTs]
      have : 4 * r * (i + 1) ≤ 4 * r * 2 ^ k := Nat.mul_le_mul_left _ hik
      nlinarith
    have hA := fun v (hv : v < 4 * r) => X_halfB a s i v hks hik hv
    have hB := fun v (hv : v < 4 * r) => X_halfB b s i v (h ▸ hks) (h ▸ hik) (h ▸ hv)
    rw [← h] at hB
    rcases Bool.eq_false_or_eq_true (a.testBit i) with ha | ha
    · have hb : b.testBit i = false := by
        rcases Bool.eq_false_or_eq_true (b.testBit i) with hb | hb
        · exact absurd (ha.trans hb.symm) hi
        · exact hb
      refine ⟨T s + (8 * 2 ^ s + 4 * r * i), r, hdr, hend, Or.inl fun v hv => ⟨?_, ?_⟩⟩
      · rw [show T s + (8 * 2 ^ s + 4 * r * i) + v = T s + (8 * 2 ^ s + (4 * r * i + v)) by ring,
          hA v hv, ha]; rfl
      · rw [show T s + (8 * 2 ^ s + 4 * r * i) + v = T s + (8 * 2 ^ s + (4 * r * i + v)) by ring,
          hB v hv, hb]; rfl
    · have hb : b.testBit i = true := by
        rcases Bool.eq_false_or_eq_true (b.testBit i) with hb | hb
        · exact hb
        · exact absurd (ha.trans hb.symm) hi
      refine ⟨T s + (8 * 2 ^ s + 4 * r * i), r, hdr, hend, Or.inr fun v hv => ⟨?_, ?_⟩⟩
      · rw [show T s + (8 * 2 ^ s + 4 * r * i) + v = T s + (8 * 2 ^ s + (4 * r * i + v)) by ring,
          hB v hv, hb]; rfl
      · rw [show T s + (8 * 2 ^ s + 4 * r * i) + v = T s + (8 * 2 ^ s + (4 * r * i + v)) by ring,
          hA v hv, ha]; rfl
  · obtain ⟨t0, r, h1, h2, h3⟩ := halfA_win b a h
    exact ⟨t0, r, h1, by rwa [min_eq_right h.le], Or.inr h3⟩

/-! ### The time bound -/

/-- For a nonzero `n` (`hn : n ≠ 0`), `Nat.size n = Nat.log2 n + 1`: the bit-length of `n` is one more than its base-2 logarithm. -/
theorem size_eq_log2 (n : ℕ) (hn : n ≠ 0) : Nat.size n = Nat.log2 n + 1 := by
  apply le_antisymm
  · exact Nat.size_le.2 (Nat.lt_log2_self)
  · exact Nat.lt_size.2 (Nat.log2_self_le hn)

/-- **The stages up to the meeting window take `O(d log λ)` rounds.** -/
theorem T_window_le (a b d : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (hd : 1 ≤ d) :
    T (min (κ a) (κ b) + Nat.size (d - 1) + 1) ≤ 192 * (d * (Nat.log2 (min a b) + 1)) := by
  set lam := min a b
  have hlam : 1 ≤ lam := le_min ha hb
  have hk : 2 ^ (min (κ a) (κ b)) ≤ 2 * (Nat.log2 lam + 1) + 1 := by
    rw [← κ_min, κ, size_eq_log2 lam (by omega)]
    exact size_pow_le _
  have hp : 2 ^ Nat.size (d - 1) ≤ 2 * d := by have := size_pow_le (d - 1); omega
  have hT := T_eq (min (κ a) (κ b) + Nat.size (d - 1) + 1)
  rw [pow_succ, pow_add] at hT
  have h3 : 2 * (Nat.log2 lam + 1) + 1 ≤ 3 * (Nat.log2 lam + 1) := by omega
  have := Nat.mul_le_mul (hk.trans h3) hp
  nlinarith

/-! ## 2. The line view of a ring port graph -/

open MobilityMatters.Graphs.AgentsRound

section line

variable {V : Type*} {D : ℕ} (G : PortGraph V D)

/-- **One node forward**, from (node, the port that leads forward). -/
def plusMove (x : V × ℕ) : V × ℕ :=
  if h : x.2 < D then (G.nbr x.1 ⟨x.2, h⟩, 1 - (G.rev x.1 ⟨x.2, h⟩).val) else x

/-- **One node back**: by the other port. -/
def minusMove (x : V × ℕ) : V × ℕ :=
  if h : 1 - x.2 < D then (G.nbr x.1 ⟨1 - x.2, h⟩, (G.rev x.1 ⟨1 - x.2, h⟩).val) else x

variable (hdeg : ∀ v, G.degree v = 2)
include hdeg

/-- Under the degree-two hypothesis `hdeg : ∀ v, G.degree v = 2`, the port range has at least two ports: `2 ≤ D`, since `G.degree v ≤ D` for any node `v`. -/
theorem two_le_D (v : V) : 2 ≤ D := hdeg v ▸ G.degree_le v

/-- On a graph of degree two, the port back from `nbr v p` leads back through `p`. -/
theorem rev_rev (v : V) (p : Fin D) (hp : p.val < 2) : G.rev (G.nbr v p) (G.rev v p) = p := by
  have hv : p.val < G.degree v := by rw [hdeg]; exact hp
  have h1 := G.rev_valid v p hv
  have h2 := G.rev_valid _ _ h1
  rw [G.rev_spec v p hv] at h2
  have h3 := G.rev_spec _ _ h1
  rw [G.rev_spec v p hv] at h3
  by_contra hne
  exact G.nbr_inj v _ _ h2 hv hne h3

/-- Under `hdeg : ∀ v, G.degree v = 2`, the reverse port of a port `p : Fin D` with `hp : p.val < 2` at a node `v` also lies below `2`: `(G.rev v p).val < 2`. -/
theorem rev_lt (v : V) (p : Fin D) (hp : p.val < 2) : (G.rev v p).val < 2 := by
  have h := G.rev_valid v p (by rw [hdeg]; exact hp)
  rwa [hdeg] at h

/-- Under `hdeg : ∀ v, G.degree v = 2`, one forward step preserves the port bound: if `hx : x.2 < 2` then `(plusMove G x).2 < 2`, so `plusMove` stays among the two ports of a degree-two node. -/
theorem plusMove_good (x : V × ℕ) (hx : x.2 < 2) : (plusMove G x).2 < 2 := by
  have hD := two_le_D G hdeg x.1
  unfold plusMove; rw [dite_eq_left (by omega)]; dsimp only; omega

/-- Under `hdeg : ∀ v, G.degree v = 2`, one backward step preserves the port bound: if `hx : x.2 < 2` then `(minusMove G x).2 < 2`, so `minusMove` stays among the two ports of a degree-two node. -/
theorem minusMove_good (x : V × ℕ) (hx : x.2 < 2) : (minusMove G x).2 < 2 := by
  have hD := two_le_D G hdeg x.1
  unfold minusMove; rw [dite_eq_left (by omega)]
  exact rev_lt G hdeg _ _ (by dsimp only; omega)

/-- Under `hdeg : ∀ v, G.degree v = 2`, stepping back undoes stepping forward: for `hx : x.2 < 2`, `minusMove G (plusMove G x) = x`. The port bound `hx` keeps both steps in the degree-two case. -/
theorem minus_plus (x : V × ℕ) (hx : x.2 < 2) : minusMove G (plusMove G x) = x := by
  obtain ⟨v, q⟩ := x
  have hD := two_le_D G hdeg v
  dsimp only at hx
  have hr := rev_lt G hdeg v ⟨q, by omega⟩ hx
  unfold plusMove; rw [dite_eq_left (show q < D by omega)]
  unfold minusMove; dsimp only
  rw [dite_eq_left (by omega)]
  have hf : (⟨1 - (1 - (G.rev v ⟨q, by omega⟩).val), by omega⟩ : Fin D) = G.rev v ⟨q, by omega⟩ :=
    Fin.ext (by dsimp only; omega)
  rw [hf, G.rev_spec v _ (by rw [hdeg]; exact hx), rev_rev G hdeg v _ hx]

/-- Under `hdeg : ∀ v, G.degree v = 2`, stepping forward undoes stepping back: for `hx : x.2 < 2`, `plusMove G (minusMove G x) = x`. The port bound `hx` keeps both steps in the degree-two case. -/
theorem plus_minus (x : V × ℕ) (hx : x.2 < 2) : plusMove G (minusMove G x) = x := by
  obtain ⟨v, q⟩ := x
  have hD := two_le_D G hdeg v
  dsimp only at hx
  have h1 : (1 - q) < 2 := by omega
  unfold minusMove; rw [dite_eq_left (show 1 - q < D by omega)]
  unfold plusMove; dsimp only
  have hr := rev_lt G hdeg v ⟨1 - q, by omega⟩ h1
  rw [dite_eq_left (by omega)]
  have hf : (⟨(G.rev v ⟨1 - q, by omega⟩).val, by omega⟩ : Fin D) = G.rev v ⟨1 - q, by omega⟩ :=
    Fin.ext rfl
  rw [hf, G.rev_spec v _ (by rw [hdeg]; exact h1), rev_rev G hdeg v _ h1]
  ext <;> dsimp only; omega

omit hdeg in
/-- **The straight walk** through `x0`: the node `j` steps forward (`j ≥ 0`) or back. -/
def Φ (x0 : V × ℕ) : ℤ → V × ℕ
  | Int.ofNat n => (plusMove G)^[n] x0
  | Int.negSucc n => (minusMove G)^[n + 1] x0

/-- Under `hdeg : ∀ v, G.degree v = 2`, iterating the forward step preserves the port bound: if `hx : x0.2 < 2` then for every `n`, `((plusMove G)^[n] x0).2 < 2`. Proved by induction on `n` with `plusMove_good`. -/
theorem iter_plus_good (x0 : V × ℕ) (hx : x0.2 < 2) : ∀ n, ((plusMove G)^[n] x0).2 < 2
  | 0 => hx
  | n + 1 => by rw [Function.iterate_succ_apply']; exact plusMove_good G hdeg _ (iter_plus_good x0 hx n)

/-- Under `hdeg : ∀ v, G.degree v = 2`, iterating the backward step preserves the port bound: if `hx : x0.2 < 2` then for every `n`, `((minusMove G)^[n] x0).2 < 2`. Proved by induction on `n` with `minusMove_good`. -/
theorem iter_minus_good (x0 : V × ℕ) (hx : x0.2 < 2) : ∀ n, ((minusMove G)^[n] x0).2 < 2
  | 0 => hx
  | n + 1 => by
    rw [Function.iterate_succ_apply']; exact minusMove_good G hdeg _ (iter_minus_good x0 hx n)

theorem Φ_good (x0 : V × ℕ) (hx : x0.2 < 2) : ∀ j, (Φ G x0 j).2 < 2
  | Int.ofNat n => iter_plus_good G hdeg x0 hx n
  | Int.negSucc n => iter_minus_good G hdeg x0 hx (n + 1)

omit hdeg in
theorem Φ_zero (x0 : V × ℕ) : Φ G x0 0 = x0 := rfl

theorem Φ_succ (x0 : V × ℕ) (hx : x0.2 < 2) : ∀ j, Φ G x0 (j + 1) = plusMove G (Φ G x0 j)
  | Int.ofNat n => by
    show (plusMove G)^[n + 1] x0 = _
    rw [Function.iterate_succ_apply']; rfl
  | Int.negSucc 0 => by
    show x0 = plusMove G (minusMove G x0)
    rw [plus_minus G hdeg x0 hx]
  | Int.negSucc (m + 1) => by
    show (minusMove G)^[m + 1] x0 = plusMove G ((minusMove G)^[m + 2] x0)
    rw [Function.iterate_succ_apply' (f := minusMove G) (n := m + 1),
      plus_minus G hdeg _ (iter_minus_good G hdeg x0 hx _)]

theorem Φ_pred (x0 : V × ℕ) (hx : x0.2 < 2) (j : ℤ) : Φ G x0 (j - 1) = minusMove G (Φ G x0 j) := by
  have h := Φ_succ G hdeg x0 hx (j - 1)
  rw [sub_add_cancel] at h
  rw [h, minus_plus G hdeg _ (Φ_good G hdeg x0 hx _)]

variable (H : SimpleGraph V)
  (compat : ∀ v w, H.Adj v w ↔ ∃ p : Fin D, p.val < G.degree v ∧ G.nbr v p = w)
include compat

/-- **The neighbours of a node of the straight walk are the next and the previous nodes.** -/
theorem adj_Φ (x0 : V × ℕ) (hx : x0.2 < 2) (j : ℤ) (u : V) (h : H.Adj (Φ G x0 j).1 u) :
    u = (Φ G x0 (j + 1)).1 ∨ u = (Φ G x0 (j - 1)).1 := by
  obtain ⟨p, hp, rfl⟩ := (compat _ _).1 h
  rw [hdeg] at hp
  rw [Φ_succ G hdeg x0 hx, Φ_pred G hdeg x0 hx]
  have hq := Φ_good G hdeg x0 hx j
  generalize Φ G x0 j = y at hq ⊢
  obtain ⟨v, q⟩ := y
  have hD := two_le_D G hdeg v
  dsimp only at hq ⊢
  unfold plusMove minusMove
  rw [dite_eq_left (show q < D by omega), dite_eq_left (show 1 - q < D by omega)]
  dsimp only
  rcases Nat.lt_or_ge p.val q with h1 | h1
  · right; congr 1; exact Fin.ext (by dsimp only; omega)
  · rcases Nat.lt_or_ge q p.val with h2 | h2
    · right; congr 1; exact Fin.ext (by dsimp only; omega)
    · left; congr 1; exact Fin.ext (by dsimp only; omega)

/-- **Every node within distance `m` of a node of the straight walk is on it, within `m`.** -/
theorem walk_Φ (x0 : V × ℕ) (hx : x0.2 < 2) :
    ∀ {u v : V} (p : H.Walk u v) (j0 : ℤ), (Φ G x0 j0).1 = u →
      ∃ j, |j - j0| ≤ p.length ∧ (Φ G x0 j).1 = v
  | _, _, .nil, j0, h => ⟨j0, by simp, h⟩
  | _, _, .cons hadj p, j0, h => by
    rw [← h] at hadj
    rcases adj_Φ G hdeg H compat x0 hx j0 _ hadj with h1 | h1
    · obtain ⟨j, hj, hv⟩ := walk_Φ x0 hx p (j0 + 1) h1.symm
      refine ⟨j, ?_, hv⟩
      rw [SimpleGraph.Walk.length_cons]; rw [abs_le] at hj ⊢; push_cast; constructor <;> omega
    · obtain ⟨j, hj, hv⟩ := walk_Φ x0 hx p (j0 - 1) h1.symm
      refine ⟨j, ?_, hv⟩
      rw [SimpleGraph.Walk.length_cons]; rw [abs_le] at hj ⊢; push_cast; constructor <;> omega

end line

/-! ## 3. The program and its runs -/

open MobilityMatters.Common
open MobilityMatters.Formalization
open MobilityMatters.Graphs
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Assemble.GraphAgents.Compose
open MobilityMatters.Survey.Rendezvous.Models
open MobilityMatters.Survey.Rendezvous.LabelledArbitrary
open MobilityMatters.Schedule

/-- **One decision**, from the label, the arrival ports of the node and the state
`(t, plusPort)`: step forward, step back or stay, as the displacement `X ℓ` says. -/
def rDecide (lab D : ℕ) (arr : Fin D → Fin D) (st : ℕ × ℕ) : (ℕ × ℕ) × AgentAct (Fin D) :=
  if X lab (st.1 + 1) - X lab st.1 = 1 then
    if h : st.2 < D then ((st.1 + 1, 1 - (arr ⟨st.2, h⟩).val), .leave ⟨st.2, h⟩)
    else ((st.1 + 1, st.2), .stay)
  else if X lab (st.1 + 1) - X lab st.1 = -1 then
    if h : 1 - st.2 < D then ((st.1 + 1, (arr ⟨1 - st.2, h⟩).val), .leave ⟨1 - st.2, h⟩)
    else ((st.1 + 1, st.2), .stay)
  else ((st.1 + 1, st.2), .stay)

section solo

variable {V : Type*} {D : ℕ} (G : PortGraph V D)

/-- The arrival ports the engine shows at `v`: `G.rev v` at the ports of `v`, the port itself
above the degree (`AgentsRound.look_arrival`).  On a ring (degree 2) `rDecide` reads only the
ports `0` and `1`, where this is `G.rev v`. -/
def rArrival (v : V) : Fin D → Fin D := fun q => if q.val < G.degree v then G.rev v q else q

/-- `rArrival` is the reverse-port map of `PortGraph.mask`. -/
theorem rArrival_eq_mask (v : V) : rArrival G v = (PortGraph.mask G).rev v := rfl

/-- **One step of the solo run**, on the graph. -/
def rStep (lab : ℕ) (x : V × (ℕ × ℕ)) : V × (ℕ × ℕ) :=
  (actMove G x.1 (rDecide lab D (rArrival G x.1) x.2).2, (rDecide lab D (rArrival G x.1) x.2).1)

variable (hdeg : ∀ v, G.degree v = 2)
include hdeg

theorem rStep_Φ (lab : ℕ) (x0 : V × ℕ) (hx : x0.2 < 2) (t : ℕ) :
    rStep G lab ((Φ G x0 (X lab t)).1, (t, (Φ G x0 (X lab t)).2)) =
      ((Φ G x0 (X lab (t + 1))).1, (t + 1, (Φ G x0 (X lab (t + 1))).2)) := by
  have hq := Φ_good G hdeg x0 hx (X lab t)
  have hs := X_step lab t
  rw [abs_le] at hs
  have hD := two_le_D G hdeg x0.1
  unfold rStep rDecide
  dsimp only
  by_cases h1 : X lab (t + 1) - X lab t = 1
  · have hX : X lab (t + 1) = X lab t + 1 := by omega
    rw [ite_eq_left h1, dite_eq_left (show (Φ G x0 (X lab t)).2 < D by omega), hX,
      Φ_succ G hdeg x0 hx]
    unfold plusMove
    rw [dite_eq_left (show (Φ G x0 (X lab t)).2 < D by omega)]
    have hv : (Φ G x0 (X lab t)).2 < G.degree (Φ G x0 (X lab t)).1 := by rw [hdeg]; exact hq
    simp only [actMove, rArrival, hv, ↓reduceIte]
  · by_cases h2 : X lab (t + 1) - X lab t = -1
    · have hX : X lab (t + 1) = X lab t - 1 := by omega
      rw [ite_eq_right h1, ite_eq_left h2, dite_eq_left (show 1 - (Φ G x0 (X lab t)).2 < D by omega), hX,
        Φ_pred G hdeg x0 hx]
      unfold minusMove
      rw [dite_eq_left (show 1 - (Φ G x0 (X lab t)).2 < D by omega)]
      have hv : 1 - (Φ G x0 (X lab t)).2 < G.degree (Φ G x0 (X lab t)).1 := by rw [hdeg]; omega
      simp only [actMove, rArrival, hv, ↓reduceIte]
    · have hX : X lab (t + 1) = X lab t := by omega
      rw [ite_eq_right h1, ite_eq_right h2, hX]; rfl

/-- **The solo run**: after `t` rounds alone, the agent is on the node `X ℓ t` of the straight
walk through its start (forward = its port `0`), with its clock at `t`. -/
theorem solo_iter (lab : ℕ) (s0 : V) :
    ∀ t, (rStep G lab)^[t] (s0, (0, 0)) =
      ((Φ G (s0, 0) (X lab t)).1, (t, (Φ G (s0, 0) (X lab t)).2))
  | 0 => by rw [X_zero]; rfl
  | t + 1 => by
    rw [Function.iterate_succ_apply', solo_iter lab s0 t,
      rStep_Φ G hdeg lab (s0, 0) (by norm_num) t]

end solo

/-- **The program**: two agents, one state, one data value, a register holding
`pair t plusPort`.  An agent that sees the other one stays for ever. -/
def rProgram : GraphAgentProgram where
  agents := 2
  hagents := by decide
  states := 1
  hstates := le_rfl
  dataStates := 1
  hdata := le_rfl
  usesReg := true
  init := 0
  initLight := fun _ => ⟨⟨none, 0⟩, none, (Nat.pair 0 0 : ℕ)⟩
  compute := fun D _ snap =>
    if 2 ≤ snap.extra then (0, snap.own, .stay)
    else
      (0, { snap.own with
          reg := (Nat.pair (rDecide (snap.own.label.getD 0) D snap.arrival
              (Nat.unpair snap.own.reg)).1.1
            (rDecide (snap.own.label.getD 0) D snap.arrival (Nat.unpair snap.own.reg)).1.2 : ℕ) },
        (rDecide (snap.own.label.getD 0) D snap.arrival (Nat.unpair snap.own.reg)).2)

/-- The program, with an output channel that produces nothing. -/
def rAlgorithm : GraphAgentAlgorithm where
  program := rProgram
  output := fun _ => ⟨fun _ _ => ⟨none, none, none, none⟩⟩

/-- The program does not read the co-located agents (it reads only their number). -/
theorem r_admissible (axes : GraphAgentAxes) :
    axes.communication = .none → rProgram.Silent :=
  fun _ _ _ _ => rfl

section step

variable {w : GraphAgentInstance} (active : Set (Fin rProgram.agents))
  (adv : (graphAgentSystem w rProgram).Adv) (c : GraphAgentConf w rProgram)

/-- The (node, state) of an agent. -/
def rpOf (c : GraphAgentConf w rProgram) (i : Fin rProgram.agents) : Fin w.n × (ℕ × ℕ) :=
  ((c i).1.1, Nat.unpair (c i).1.2.reg)

theorem r_look_extra (i : Fin rProgram.agents) :
    ((graphAgentSystem w rProgram).look adv (fun j => (c j).1) i).extra =
      (@Finset.filter _ (fun a => @Eq (Fin w.n) (c a).1.1 (c i).1.1)
        (fun _ => instDecidableEqFin w.n _ _) Finset.univ).card := rfl

theorem r_extra_lt_two {a b : Fin rProgram.agents} (hab : a ≠ b) (hne : (c a).1.1 ≠ (c b).1.1) :
    ((graphAgentSystem w rProgram).look adv (fun j => (c j).1) b).extra < 2 := by
  rw [r_look_extra]
  have : (@Finset.filter _ (fun x => @Eq (Fin w.n) (c x).1.1 (c b).1.1)
      (fun _ => instDecidableEqFin w.n _ _) Finset.univ) = {b} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hx
      by_contra hxb
      have hxa : x = a := by
        have h1 := x.isLt; have h2 := a.isLt; have h3 := b.isLt
        have h4 : a.val ≠ b.val := fun h => hab (Fin.ext h)
        have h5 : x.val ≠ b.val := fun h => hxb (Fin.ext h)
        change x.val < 2 at h1; change a.val < 2 at h2; change b.val < 2 at h3
        exact Fin.ext (by omega)
      exact hne (hxa ▸ hx)
    · rintro rfl; rfl
  rw [this, Finset.card_singleton]
  omega

theorem r_two_le_extra {a b : Fin rProgram.agents} (hab : a ≠ b) (heq : (c a).1.1 = (c b).1.1) :
    2 ≤ ((graphAgentSystem w rProgram).look adv (fun j => (c j).1) b).extra := by
  rw [r_look_extra, ← Finset.card_pair hab]
  apply Finset.card_le_card
  intro x hx
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rcases hx with rfl | rfl
  · exact heq
  · rfl

theorem r_step_label (i : Fin rProgram.agents) :
    (Common.step (graphAgentSystem w rProgram) (rProgram.toAlgorithm w)
      active adv c i).1.2.label = (c i).1.2.label := by
  unfold Common.step
  by_cases hi : i ∈ active
  · simp only [hi, ite_true]
    rfl
  · simp only [hi, ite_false]

/-- An agent that sees another agent at its node keeps its node and its light. -/
theorem r_step_still (i : Fin rProgram.agents)
    (hs : 2 ≤ ((graphAgentSystem w rProgram).look adv (fun j => (c j).1) i).extra) :
    (Common.step (graphAgentSystem w rProgram) (rProgram.toAlgorithm w)
      active adv c i).1 = (c i).1 := by
  unfold Common.step
  by_cases hi : i ∈ active
  · simp only [hi, ite_true]
    have hc : rProgram.compute w.D (c i).2
        ((graphAgentSystem w rProgram).look adv (fun j => (c j).1) i) =
        (⟨0, rProgram.hstates⟩,
          ((graphAgentSystem w rProgram).look adv (fun j => (c j).1) i).own, .stay) :=
      ite_eq_left hs
    simp only [GraphAgentProgram.toAlgorithm, GraphAgentProgram.computeFixed, hc]
    rfl
  · simp only [hi, ite_false]

theorem r_move_eq (pos : Fin rProgram.agents → (graphAgentSystem w rProgram).Pos ×
      (graphAgentSystem w rProgram).Light) (i : Fin rProgram.agents)
    (act : AgentAct (Fin w.D)) :
    (graphAgentSystem w rProgram).move adv pos i act = actMove w.G (pos i).1 act := by
  cases act <;> rfl

/-- An active agent that is alone makes one step of its solo run. -/
theorem r_step_walk (i : Fin rProgram.agents) (hi : i ∈ active) (lab : ℕ)
    (hl : (c i).1.2.label = some lab)
    (hx : ((graphAgentSystem w rProgram).look adv (fun j => (c j).1) i).extra < 2) :
    rpOf (Common.step (graphAgentSystem w rProgram) (rProgram.toAlgorithm w)
      active adv c) i = rStep w.G lab (rpOf c i) := by
  unfold rpOf Common.step
  simp only [hi, ite_true]
  have hc : rProgram.compute w.D (c i).2
      ((graphAgentSystem w rProgram).look adv (fun j => (c j).1) i) =
      (⟨0, rProgram.hstates⟩, { (c i).1.2 with
          reg := (Nat.pair (rDecide lab w.D (rArrival w.G (c i).1.1) (Nat.unpair (c i).1.2.reg)).1.1
            (rDecide lab w.D (rArrival w.G (c i).1.1) (Nat.unpair (c i).1.2.reg)).1.2 : ℕ) },
        (rDecide lab w.D (rArrival w.G (c i).1.1) (Nat.unpair (c i).1.2.reg)).2) := by
    have h1 : ((graphAgentSystem w rProgram).look adv (fun j => (c j).1) i).own.label.getD 0
        = lab := by
      change (c i).1.2.label.getD 0 = lab
      rw [hl]; rfl
    refine (ite_eq_right (by omega)).trans ?_
    rw [h1]
    rfl
  simp only [GraphAgentProgram.toAlgorithm, GraphAgentProgram.computeFixed, hc]
  unfold rStep
  rw [Nat.unpair_pair, r_move_eq]

end step

section run

variable {w : GraphAgentInstance}
  (e : Common.RelaxedExecution (graphAgentSystem w rProgram) (rProgram.toAlgorithm w))
  (hfol : ∀ t i, e.FollowsStep t i) (hfs : IsFSync e.sched)
include hfol

theorem r_conf_succ_eq (t : ℕ) :
    e.conf (t + 1) = Common.step (graphAgentSystem w rProgram) (rProgram.toAlgorithm w)
      (e.sched t) (e.adv t) (e.conf t) :=
  funext (hfol t)

theorem r_label_const (i : Fin rProgram.agents) :
    ∀ t, (e.conf t i).1.2.label = (e.conf 0 i).1.2.label
  | 0 => rfl
  | t + 1 => by rw [r_conf_succ_eq e hfol, r_step_label, r_label_const i t]

variable (a b : Fin rProgram.agents) (hab : a ≠ b) (la lb : ℕ)
  (hla : (e.conf 0 a).1.2.label = some la) (hlb : (e.conf 0 b).1.2.label = some lb)
  (r0 : ℕ)
  (hr0 : ((rStep w.G la)^[r0] (rpOf (e.conf 0) a)).1 = ((rStep w.G lb)^[r0] (rpOf (e.conf 0) b)).1)
  (hmin : ∀ r < r0, ((rStep w.G la)^[r] (rpOf (e.conf 0) a)).1 ≠
    ((rStep w.G lb)^[r] (rpOf (e.conf 0) b)).1)
include hfs hab hla hlb hr0 hmin

/-- **The run follows the solo runs until their first common node, and stays there.** -/
theorem r_run_eq : ∀ t, rpOf (e.conf t) a = (rStep w.G la)^[min t r0] (rpOf (e.conf 0) a) ∧
    rpOf (e.conf t) b = (rStep w.G lb)^[min t r0] (rpOf (e.conf 0) b)
  | 0 => by simp
  | t + 1 => by
    obtain ⟨ha, hb⟩ := r_run_eq t
    have hla' : (e.conf t a).1.2.label = some la := (r_label_const e hfol a t).trans hla
    have hlb' : (e.conf t b).1.2.label = some lb := (r_label_const e hfol b t).trans hlb
    have hpa : (e.conf t a).1.1 = (rpOf (e.conf t) a).1 := rfl
    have hpb : (e.conf t b).1.1 = (rpOf (e.conf t) b).1 := rfl
    rw [r_conf_succ_eq e hfol]
    by_cases ht : t < r0
    · have hne : (e.conf t a).1.1 ≠ (e.conf t b).1.1 := by
        rw [hpa, hpb, ha, hb, min_eq_left ht.le]; exact hmin t ht
      have hact : ∀ i, i ∈ e.sched t := fun i => by rw [hfs t]; trivial
      rw [r_step_walk _ _ _ a (hact a) la hla' (r_extra_lt_two _ _ hab.symm (Ne.symm hne)),
        r_step_walk _ _ _ b (hact b) lb hlb' (r_extra_lt_two _ _ hab hne), ha, hb,
        min_eq_left ht.le, min_eq_left (show t + 1 ≤ r0 by omega),
        Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact ⟨rfl, rfl⟩
    · have heq : (e.conf t a).1.1 = (e.conf t b).1.1 := by
        rw [hpa, hpb, ha, hb, min_eq_right (by omega)]; exact hr0
      have hsa := r_step_still (e.sched t) (e.adv t) (e.conf t) a
        (r_two_le_extra _ _ hab.symm heq.symm)
      have hsb := r_step_still (e.sched t) (e.adv t) (e.conf t) b (r_two_le_extra _ _ hab heq)
      rw [min_eq_right (show r0 ≤ t + 1 by omega)]
      rw [min_eq_right (show r0 ≤ t by omega)] at ha hb
      refine ⟨?_, ?_⟩
      · unfold rpOf at ha ⊢; rw [hsa]; exact ha
      · unfold rpOf at hb ⊢; rw [hsb]; exact hb

/-- **The two agents meet at the round `r0`.** -/
theorem r_meets : (e.conf r0 a).1.1 = (e.conf r0 b).1.1 := by
  have h := r_run_eq e hfol hfs a b hab la lb hla hlb r0 hr0 hmin r0
  rw [min_self] at h
  change (rpOf (e.conf r0) a).1 = (rpOf (e.conf r0) b).1
  rw [h.1, h.2]; exact hr0

end run

/-! ## 4. The row -/

/-- The rounds by which two solo runs meet: `0` from one node, else the end of the meeting
window's stage. -/
def Tw (la lb d : ℕ) : ℕ := if d = 0 then 0 else T (min (κ la) (κ lb) + Nat.size (d - 1) + 1)

theorem Tw_le (la lb d : ℕ) (ha : 1 ≤ la) (hb : 1 ≤ lb) :
    Tw la lb d ≤ 192 * (d * (Nat.log2 (min la lb) + 1)) := by
  unfold Tw; split_ifs with hd
  · omega
  · exact T_window_le la lb d ha hb (by omega)

/-- **On a ring, every node has two ports.** -/
theorem ring_degree (w : GraphAgentInstance)
    (hreg : letI := w.hAdj; w.H.IsRegularOfDegree 2) (v : Fin w.n) : w.G.degree v = 2 := by
  let := w.hAdj
  have h1 : w.H.neighborFinset v =
      (Finset.univ.filter (fun p : Fin w.D => p.val < w.G.degree v)).image (w.G.nbr v) := by
    ext u
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and, w.compat]
  have h2 : (w.H.neighborFinset v).card = w.G.degree v := by
    rw [h1, Finset.card_image_of_injOn]
    · rw [Fin.card_filter_val_lt]; exact min_eq_right (w.G.degree_le v)
    · intro p hp q hq hpq
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hp hq
      by_contra hne
      exact w.G.nbr_inj v p q hp hq hne hpq
  rw [← h2, SimpleGraph.card_neighborFinset_eq_degree]; exact hreg v

section meet

variable {V : Type*} {D : ℕ} (G : PortGraph V D) (hdeg : ∀ v, G.degree v = 2) (H : SimpleGraph V)
  (compat : ∀ v w, H.Adj v w ↔ ∃ p : Fin D, p.val < G.degree v ∧ G.nbr v p = w)
  (hconn : H.Connected)
include hdeg compat hconn

/-- **Two solo runs from nodes at distance `d` meet by the round `Tw`.** -/
theorem solo_meet_by (la lb : ℕ) (hab : la ≠ lb) (sa sb : V) :
    ∃ t ≤ Tw la lb (H.dist sa sb),
      ((rStep G la)^[t] (sa, (0, 0))).1 = ((rStep G lb)^[t] (sb, (0, 0))).1 := by
  simp only [solo_iter G hdeg]
  by_cases hd : H.dist sa sb = 0
  · refine ⟨0, Nat.zero_le _, ?_⟩
    have : sa = sb := (hconn.preconnected sa sb |>.dist_eq_zero_iff).1 hd
    rw [X_zero, X_zero, this]
  · have hd1 : 1 ≤ H.dist sa sb := by omega
    obtain ⟨t0, r, hdr, hend, hwin⟩ := window la lb (H.dist sa sb) hab hd1
    have hTw : Tw la lb (H.dist sa sb) = T (min (κ la) (κ lb) + Nat.size (H.dist sa sb - 1) + 1) := by
      unfold Tw; rw [ite_eq_right hd]
    rcases hwin with hw | hw
    · -- `a` makes the excursion, `b` stays at `sb`
      obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist sa sb
      obtain ⟨j, hj, hv⟩ := walk_Φ G hdeg H compat (sa, 0) (by norm_num) p 0 rfl
      rw [hp, sub_zero] at hj
      obtain ⟨u, hu, hexc⟩ := exc_cover r (by omega) j (by omega)
      refine ⟨t0 + u, by rw [hTw]; omega, ?_⟩
      rw [(hw u hu).1, (hw u hu).2, hexc, hv]; rfl
    · obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist sb sa
      obtain ⟨j, hj, hv⟩ := walk_Φ G hdeg H compat (sb, 0) (by norm_num) p 0 rfl
      rw [hp, sub_zero, SimpleGraph.dist_comm] at hj
      obtain ⟨u, hu, hexc⟩ := exc_cover r (by omega) j (by omega)
      refine ⟨t0 + u, by rw [hTw]; omega, ?_⟩
      rw [(hw u hu).1, (hw u hu).2, hexc, hv]; rfl

end meet

section generic

variable (axes : GraphAgentAxes)

/-- The algorithm, in the generated model of the axes. -/
def rAlgoOf : (compose axes familyGoal false (partsOf axes familyGoal)).Algo :=
  ⟨rAlgorithm, fun hc => r_admissible axes (cast (communicationOf_isNone _) hc)⟩

theorem r_follows_of_execOk (hfaults : axes.faults = .none)
    {w : GraphAgentInstance} (h : rProgram.agents = w.team)
    (e : Common.RelaxedExecution (graphAgentSystem w rProgram) (rProgram.toAlgorithm w))
    (hok : (partsOf axes familyGoal).execOk axes w h e)
    (hglob : (communicationOf axes.communication).glob = false := by decide) : ∀ t i, e.FollowsStep t i := by
  exact execOk_noFaults hfaults hok hglob

theorem r_initial_label (hids : axes.ids = .unique) (w : GraphAgentInstance)
    (h : rProgram.agents = w.team) (i : Fin rProgram.agents) :
    ((partsOf axes familyGoal).initialConf w rProgram h i).1.2.label = some (w.labels (Fin.cast h i)) := by
  show (idsOf axes.ids).visible w (Fin.cast h i) = _
  rw [hids]
  rfl

theorem r_initial_rp (w : GraphAgentInstance) (h : rProgram.agents = w.team)
    (i : Fin rProgram.agents) :
    rpOf ((partsOf axes familyGoal).initialConf w rProgram h) i = (w.start (Fin.cast h i), (0, 0)) :=
  Prod.ext rfl (Nat.unpair_pair 0 0)

variable (hids : axes.ids = .unique) (hfaults : axes.faults = .none)
  (htime : axes.timing = .sync)
include hids hfaults htime

omit hids hfaults htime in
/-- **The facts of a two-agent ring instance**: the first meeting round `r0` of the solo runs,
at most `Tw`. -/
theorem r_instance_facts (w : GraphAgentInstance) (hteam : w.team = 2)
    (hinj : Function.Injective w.labels) (hconn : w.H.Connected)
    (hdeg : ∀ v, w.G.degree v = 2) :
    ∃ (a b : Fin rProgram.agents) (r0 : ℕ), a ≠ b ∧
      r0 ≤ Tw (w.labels (Fin.cast hteam.symm a)) (w.labels (Fin.cast hteam.symm b))
        (w.H.dist (w.start (Fin.cast hteam.symm a)) (w.start (Fin.cast hteam.symm b))) ∧
      ((rStep w.G (w.labels (Fin.cast hteam.symm a)))^[r0]
          (w.start (Fin.cast hteam.symm a), (0, 0))).1 =
        ((rStep w.G (w.labels (Fin.cast hteam.symm b)))^[r0]
          (w.start (Fin.cast hteam.symm b), (0, 0))).1 ∧
      ∀ r < r0, ((rStep w.G (w.labels (Fin.cast hteam.symm a)))^[r]
          (w.start (Fin.cast hteam.symm a), (0, 0))).1 ≠
        ((rStep w.G (w.labels (Fin.cast hteam.symm b)))^[r]
          (w.start (Fin.cast hteam.symm b), (0, 0))).1 := by
  classical
  let a : Fin rProgram.agents := ⟨0, by decide⟩
  let b : Fin rProgram.agents := ⟨1, by decide⟩
  have hab : a ≠ b := by decide
  have hne : w.labels (Fin.cast hteam.symm a) ≠ w.labels (Fin.cast hteam.symm b) :=
    fun he => hab (Fin.cast_injective _ (hinj he))
  obtain ⟨t, ht, hmeet⟩ := solo_meet_by w.G hdeg w.H w.compat hconn _ _ hne
    (w.start (Fin.cast hteam.symm a)) (w.start (Fin.cast hteam.symm b))
  have hex : ∃ t, ((rStep w.G (w.labels (Fin.cast hteam.symm a)))^[t]
          (w.start (Fin.cast hteam.symm a), (0, 0))).1 =
        ((rStep w.G (w.labels (Fin.cast hteam.symm b)))^[t]
          (w.start (Fin.cast hteam.symm b), (0, 0))).1 := ⟨t, hmeet⟩
  exact ⟨a, b, Nat.find hex, hab, le_trans (Nat.find_min' hex hmeet) ht, Nat.find_spec hex,
    fun r hr => Nat.find_min hex hr⟩

/-- **The program solves every two-agent ring instance with distinct labels.** -/
theorem r_solves (w : GraphAgentInstance) (hteam : w.team = 2)
    (hinj : Function.Injective w.labels) (hconn : w.H.Connected)
    (hdeg : ∀ v, w.G.degree v = 2)
    (hglob : (communicationOf axes.communication).glob = false := by decide) :
    (compose axes familyGoal false (partsOf axes familyGoal)).Solves (rAlgoOf axes) w := by
  have h : rProgram.agents = w.team := hteam.symm
  obtain ⟨a, b, r0, hab, -, hr0, hmin⟩ :=
    r_instance_facts w hteam hinj hconn hdeg
  have hrun : ∀ (h' : rProgram.agents = w.team)
      (e : Common.RelaxedExecution (graphAgentSystem w rProgram) (rProgram.toAlgorithm w)),
      (timingOf axes.timing).predicate e.sched →
      e.conf 0 = (partsOf axes familyGoal).initialConf w rProgram h' → (partsOf axes familyGoal).execOk axes w h' e →
      ∀ t, rpOf (e.conf t) a = (rStep w.G (w.labels (Fin.cast h a)))^[min t r0]
          (w.start (Fin.cast h a), (0, 0)) ∧
        rpOf (e.conf t) b = (rStep w.G (w.labels (Fin.cast h b)))^[min t r0]
          (w.start (Fin.cast h b), (0, 0)) := by
    intro h' e hT h0 hok t
    have hfs : IsFSync e.sched := by
      have hT' : (timingOf axes.timing).predicate e.sched := hT
      rw [htime] at hT'; exact hT'
    have hl : ∀ i, (e.conf 0 i).1.2.label = some (w.labels (Fin.cast h i)) := fun i => by
      rw [h0]; exact r_initial_label axes hids w h' i
    have hp : ∀ i, rpOf (e.conf 0) i = (w.start (Fin.cast h i), (0, 0)) := fun i => by
      rw [h0]; exact r_initial_rp axes w h' i
    have := r_run_eq e (r_follows_of_execOk axes hfaults h' e hok hglob) hfs a b hab _ _ (hl a) (hl b)
      r0 (by rw [hp, hp]; exact hr0) (by rw [hp, hp]; exact hmin) t
    rw [hp, hp] at this
    exact this
  refine ⟨h, ⟨(rAlgoOf axes).2, ?_⟩,
    fun h => absurd h (show ¬ (goalOf familyGoal).isExploration by decide), fun _ => hteam, ?_⟩
  · -- the register is bounded on the instance
    refine ⟨(Finset.range (r0 + 1)).sup (fun j =>
      Nat.size (Nat.pair ((rStep w.G (w.labels (Fin.cast h a)))^[j]
        (w.start (Fin.cast h a), (0, 0))).2.1 ((rStep w.G (w.labels (Fin.cast h a)))^[j]
        (w.start (Fin.cast h a), (0, 0))).2.2)) ⊔
      (Finset.range (r0 + 1)).sup (fun j =>
      Nat.size (Nat.pair ((rStep w.G (w.labels (Fin.cast h b)))^[j]
        (w.start (Fin.cast h b), (0, 0))).2.1 ((rStep w.G (w.labels (Fin.cast h b)))^[j]
        (w.start (Fin.cast h b), (0, 0))).2.2)), ?_⟩
    rintro _ ⟨r, ⟨h', e, t, i, hT, h0, hok, -, -, rfl⟩, rfl⟩
    have hT' : (timingOf axes.timing).predicate e.sched := by
      exact hT
    obtain ⟨hA, hB⟩ := hrun h' e hT' h0 hok t
    show Nat.size (e.conf t i).1.2.reg ≤ _
    have hreg : (e.conf t i).1.2.reg = Nat.pair (rpOf (e.conf t) i).2.1 (rpOf (e.conf t) i).2.2 :=
      (Nat.pair_unpair _).symm
    have hmem : min t r0 ∈ Finset.range (r0 + 1) := Finset.mem_range.2 (by omega)
    rcases LabelBits.two_agents a b i hab with rfl | rfl
    · rw [hreg, hA]
      exact le_sup_of_le_left (Finset.le_sup (f := fun j =>
        Nat.size (Nat.pair ((rStep w.G (w.labels (Fin.cast h i)))^[j]
          (w.start (Fin.cast h i), (0, 0))).2.1 ((rStep w.G (w.labels (Fin.cast h i)))^[j]
          (w.start (Fin.cast h i), (0, 0))).2.2)) hmem)
    · rw [hreg, hB]
      exact le_sup_of_le_right (Finset.le_sup (f := fun j =>
        Nat.size (Nat.pair ((rStep w.G (w.labels (Fin.cast h i)))^[j]
          (w.start (Fin.cast h i), (0, 0))).2.1 ((rStep w.G (w.labels (Fin.cast h i)))^[j]
          (w.start (Fin.cast h i), (0, 0))).2.2)) hmem)
  · intro h' e hT h0 hok
    obtain ⟨hA, hB⟩ := hrun h' e hT h0 hok r0
    rw [min_self] at hA hB
    refine ⟨r0, a, b, hab, ?_⟩
    change (rpOf (e.conf r0) a).1 = (rpOf (e.conf r0) b).1
    rw [hA, hB]
    exact hr0

/-- **The time bound**: in every admitted run the agents meet by the round `Tw` (both agents
good). -/
theorem r_timeBound (w : GraphAgentInstance) (hteam : w.team = 2)
    (hinj : Function.Injective w.labels) (hconn : w.H.Connected)
    (hdeg : ∀ v, w.G.degree v = 2) (hgood : w.goodCount = 2)
    (hglob : (communicationOf axes.communication).glob = false := by decide) :
    ∃ (a b : Fin rProgram.agents), a ≠ b ∧
      (partsOf axes familyGoal).TimeBound axes rAlgorithm w hteam.symm
        (Tw (w.labels (Fin.cast hteam.symm a)) (w.labels (Fin.cast hteam.symm b))
          (w.H.dist (w.start (Fin.cast hteam.symm a)) (w.start (Fin.cast hteam.symm b)))) := by
  have h : rProgram.agents = w.team := hteam.symm
  obtain ⟨a, b, r0, hab, hle, hr0, hmin⟩ :=
    r_instance_facts w hteam hinj hconn hdeg
  refine ⟨a, b, hab, fun e hT h0 hok => ?_⟩
  have hfs : IsFSync e.sched := by
    have hT' : (timingOf axes.timing).predicate e.sched := hT
    rw [htime] at hT'; exact hT'
  have hl : ∀ i, (e.conf 0 i).1.2.label = some (w.labels (Fin.cast h i)) := fun i => by
    rw [h0]; exact r_initial_label axes hids w h i
  have hp : ∀ i, rpOf (e.conf 0) i = (w.start (Fin.cast h i), (0, 0)) := fun i => by
    rw [h0]; exact r_initial_rp axes w h i
  have hmeet := r_meets e (r_follows_of_execOk axes hfaults h e hok hglob) hfs a b hab _ _ (hl a) (hl b)
    r0 (by rw [hp, hp]; exact hr0) (by rw [hp, hp]; exact hmin)
  refine ⟨r0, le_trans hle (Nat.le_add_left _ _), a, b, ?_, ?_, hab, hmeet⟩
  · simp only [goodTeamOf]
    rw [hgood]
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, a.isLt⟩
  · simp only [goodTeamOf]
    rw [hgood]
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, b.isLt⟩

end generic

/-! ### Over the generated model `model_labelled_rings_simultaneous` -/

open MobilityMatters.Assemble.GraphAgentsArbitraryLabels in
/-- **Admitted instances are two-agent rings** with distinct positive labels, both good. -/
theorem admitted_facts (w : GraphAgentInstance)
    (hw : model_labelled_rings_simultaneous.admits (rAlgoOf axes_labelled_rings_simultaneous) w) :
    w.team = 2 ∧ Function.Injective w.labels ∧ (∀ i, 0 < w.labels i) ∧ w.H.Connected ∧
      (∀ v, w.G.degree v = 2) ∧ w.goodCount = 2 := by
  obtain ⟨hteam, hinst⟩ := hw
  obtain ⟨-, hidsOk, hpos, hgood, -, htop, hconn, -⟩ := hinst
  have hteam' : w.team = 2 := hteam
  refine ⟨hteam', hidsOk, hpos, hconn trivial, ring_degree w htop.2, ?_⟩
  rw [hgood.2.2 rfl, hteam']

/-- The time measure of the model is the least time bound (the legacy `instanceTime`). -/
theorem time_eq (w : GraphAgentInstance) :
    model_labelled_rings_simultaneous.time (rAlgoOf axes_labelled_rings_simultaneous) w =
      leastTime ((partsOf axes_labelled_rings_simultaneous familyGoal).TimeBound axes_labelled_rings_simultaneous rAlgorithm w) := rfl

open MobilityMatters.Assemble.GraphAgentsArbitraryLabels in
/-- **The time is `O(d log λ)`** on every admitted instance: at most `192 · d · (⌊log₂ λ⌋ + 1)`,
and the time is a uniform bound. -/
theorem r_time_le (w : GraphAgentInstance)
    (hw : model_labelled_rings_simultaneous.admits (rAlgoOf axes_labelled_rings_simultaneous) w) :
    model_labelled_rings_simultaneous.time (rAlgoOf axes_labelled_rings_simultaneous) w ≤
        192 * (model_labelled_rings_simultaneous.startDistance w *
          (Nat.log2 (model_labelled_rings_simultaneous.minLabel w) + 1)) ∧
      model_labelled_rings_simultaneous.timeBounded (rAlgoOf axes_labelled_rings_simultaneous) w := by
  obtain ⟨hteam, hinj, hpos, hconn, hdeg, hgood⟩ := admitted_facts w hw
  obtain ⟨a, b, hab, hTB⟩ := r_timeBound axes_labelled_rings_simultaneous rfl rfl rfl w hteam
    hinj hconn hdeg hgood
  set ia := Fin.cast hteam.symm a
  set ib := Fin.cast hteam.symm b
  have hiab : ia ≠ ib := fun h => hab (Fin.cast_injective _ h)
  -- the distance is the start distance's term, the smaller label is `λ`
  have hd : w.H.dist (w.start ia) (w.start ib) ≤ startDistance w :=
    Finset.le_sup (f := fun ij : Fin w.team × Fin w.team => w.H.dist (w.start ij.1) (w.start ij.2))
      (Finset.mem_univ (ia, ib))
  have hmin : min (w.labels ia) (w.labels ib) = minLabel w := by
    obtain ⟨k, hk⟩ := minLabel_attained w
    have h1 := minLabel_le w ia
    have h2 := minLabel_le w ib
    have hk2 : k = ia ∨ k = ib := by
      have := k.isLt; have := ia.isLt; have := ib.isLt
      have h4 : ia.val ≠ ib.val := fun h => hiab (Fin.ext h)
      rcases Nat.lt_or_ge k.val 1 with h5 | h5
      · by_cases h6 : ia.val = 0
        · exact Or.inl (Fin.ext (by omega))
        · exact Or.inr (Fin.ext (by omega))
      · by_cases h6 : ia.val = 1
        · exact Or.inl (Fin.ext (by omega))
        · exact Or.inr (Fin.ext (by omega))
    rcases hk2 with rfl | rfl <;> omega
  have hle := Tw_le (w.labels ia) (w.labels ib) (w.H.dist (w.start ia) (w.start ib))
    (hpos ia) (hpos ib)
  rw [hmin] at hle
  have htime := leastTime_le (B := (partsOf axes_labelled_rings_simultaneous familyGoal).TimeBound
    axes_labelled_rings_simultaneous rAlgorithm w) hteam.symm _ hTB
  refine ⟨?_, ⟨hteam.symm, _, hTB⟩⟩
  rw [time_eq]
  refine le_trans htime (le_trans hle ?_)
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hd)

/-- The witness ring: the four-node ring with the labels `1, 2`. -/
theorem r_admits_ring4 :
    model_labelled_rings_simultaneous.admits (rAlgoOf axes_labelled_rings_simultaneous)
      (LabelBits.relabel LabelledRingsTrees.ring4Labelled) :=
  ⟨rfl, LabelBits.relabel_ok axes_labelled_rings_simultaneous rfl _
    LabelledRingsTrees.ring4Labelled_ok⟩

/-- **[Dessmark2006Deterministic] Theorem 3.1, upper half**, over the generated model on its
admitted instances: one algorithm, the time `O(d log λ)` (constant `192`), the register bounded
on every instance. -/
theorem upper :
    ClaimT model_labelled_rings_simultaneous Bound.finite Bound.finite Bound.finite
      (Bound.bigO (fun w => (model_labelled_rings_simultaneous.startDistance w *
        (Nat.log2 (model_labelled_rings_simultaneous.minLabel w) + 1)))) := by
  refine ⟨rAlgoOf axes_labelled_rings_simultaneous, 0, ⟨⟨_, r_admits_ring4, trivial⟩, trivial,
    trivial, ⟨⟨192, fun w hw => ?_⟩, fun w hw => (r_time_le w hw.1).2⟩, fun w hw => ?_⟩⟩
  · dsimp only; have := (r_time_le w hw.1).1; omega
  · obtain ⟨hteam, hinj, -, hconn, hdeg, -⟩ := admitted_facts w hw.1
    exact r_solves axes_labelled_rings_simultaneous rfl rfl rfl w hteam hinj hconn hdeg

/-- **Row 27**: `Θ(d log λ)` — the upper half above, the lower half `RingCodeLower`. -/
theorem obligation_optimal_time_labelled_rings_simultaneous :
    Claims.rendezvous.obligation_optimal_time_labelled_rings_simultaneous
      model_labelled_rings_simultaneous model_labelled_rings_simultaneous_assumptions :=
  ⟨upper, RingCodeLower.lb_Dessmark2006Deterministic_labelled_rings_simultaneous_0⟩

/-- **Row 6**: [Dessmark2006Deterministic] Theorem 3.1, upper half, `O(d log λ)`, as generated
(read on the admitted instances, `CLAIM_ADMITTED_FAMILIES`). -/
theorem obligation_Dessmark2006Deterministic_labelled_rings_simultaneous_0 :
    Claims.rendezvous.obligation_Dessmark2006Deterministic_labelled_rings_simultaneous_0
      model_labelled_rings_simultaneous model_labelled_rings_simultaneous_assumptions :=
  upper

end MobilityMatters.Survey.Rendezvous.RingUpper

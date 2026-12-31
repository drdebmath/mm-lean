module

public import MobilityMatters.Survey.Exploration.TreePolylog.Seg

@[expose] public section

/-!
# The field bounds of the machine (a syntactic invariant)

On any graph whose degrees are at most `Δ` (and whose arrival ports are at most `Δ`), every
state the machine reaches from `st0` satisfies `WFs Δ`: the frames form a chain of levels
`k, k−1, …` above the outer frame, and every field of a frame of level `l` is at most
`(Δ + 2) · 2^(l+1)` (`FrameOK`).  This is preserved by every transition (`mstep_wf`), whatever the
graph; it bounds every number of the state except the number of entries, which the call lemma
bounds.
-/

namespace MobilityMatters.Survey.Exploration.TreePolylog

/-- The scan index bound of a control point. -/
def ctlOK (Δ : ℕ) : Ctl → Prop
  | .start p => p ≤ Δ
  | .scan _ i => i ≤ Δ
  | .wait _ i => i + 1 ≤ Δ
  | _ => True

/-- The index of a scan, `Δ` outside scans. -/
def ctlIdx (Δ : ℕ) : Ctl → ℕ
  | .scan _ i => i
  | .wait _ i => i
  | _ => Δ

/-- The control points of the descent, before the decision. -/
def preDecide : Ctl → Prop
  | .scan false _ => True
  | .wait false _ => True
  | .decide => True
  | _ => False

/-- The control points at which the depth is at most the count. -/
def dLeN : Ctl → Prop
  | .start _ => False
  | .arrive => False
  | _ => True

/-- **The field bounds of a frame.** -/
structure FrameOK (Δ : ℕ) (g : Frame) : Prop where
  a_le : g.a ≤ Δ
  h_le : g.h ≤ Δ
  fp_le : g.fp ≤ Δ
  mp_le : g.mp ≤ Δ
  ent_le : ∀ e ∈ g.ent, e.1 ≤ g.N ∧ e.2 ≤ Δ
  ctl_ok : ctlOK Δ g.ctl
  res_le : ∀ v, g.res = some v → v ≤ cap g.lvl
  mx_le : g.mx ≤ 2 ^ g.lvl
  S_le : g.S ≤ ctlIdx Δ g.ctl * 2 ^ g.lvl
  F_le : g.F ≤ ctlIdx Δ g.ctl
  N_le : g.N ≤ (Δ + 2) * 2 ^ g.lvl
  N_pre : preDecide g.ctl → g.N ≤ 2 ^ g.lvl
  N_cap : (g.ctl = .arrive ∨ g.ctl = .vawait ∨ g.ctl = .descend ∨ ∃ p, g.ctl = .start p) →
    g.N ≤ cap g.lvl
  d_le : g.d ≤ g.N + 1
  d_leN : dLeN g.ctl → g.d ≤ g.N
  start_ent : (∃ p, g.ctl = .start p) → g.ent = []
  lvl0 : g.lvl = 0 → ∃ p, g.ctl = .start p

/-- The levels of the frames form a chain down from `k`. -/
def Chain (k : ℕ) : List Frame → Prop
  | [] => True
  | [f] => f.lvl = k
  | f :: g :: L => f.lvl + 1 = g.lvl ∧ Chain k (g :: L)

/-- **The invariant of the states.** -/
def WFs (Δ : ℕ) (s : St) : Prop :=
  (s.2 = [] → s.1.i ≤ Δ) ∧ (s.2 ≠ [] → s.1.i + 1 ≤ Δ) ∧ Chain s.1.k s.2 ∧
    ∀ g ∈ s.2, FrameOK Δ g

/-- The cap for level `l` is strictly below `2 ^ l`. Since `cap l = 2 ^ l - 1` (see `Machine.cap`), this strict form is what the `FrameOK` bounds use when a count at level `l` must fit under `2 ^ l`; `cap_le_pow` is its non-strict weakening. -/
theorem cap_lt (l : ℕ) : cap l < 2 ^ l := by
  unfold cap; have := Nat.one_le_two_pow (n := l); omega

/-- The cap for level `l` is at most `2 ^ l`. This is the non-strict form of `cap_lt`, used where only `cap l ≤ 2 ^ l` is needed to absorb a `cap`-bounded field into the `(Δ + 2) * 2 ^ l` bound of `FrameOK.N_le`. -/
theorem cap_le_pow (l : ℕ) : cap l ≤ 2 ^ l := (cap_lt l).le

/-- The new frame of a call. -/
theorem newFrame_ok (Δ j p : ℕ) (hp : p ≤ Δ) : FrameOK Δ (newFrame j p) := by
  refine ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, by simp [newFrame], hp,
    by simp [newFrame], Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _,
    by simp [newFrame, preDecide], fun _ => Nat.zero_le _, by simp [newFrame], by simp [newFrame, dLeN],
    fun _ => rfl, fun _ => ⟨p, rfl⟩⟩

end MobilityMatters.Survey.Exploration.TreePolylog

namespace MobilityMatters.Survey.Exploration.TreePolylog

section steps

variable {Δ : ℕ}

/-- Preservation of `FrameOK Δ` across a `.start p` step. Given `hf : FrameOK Δ f`, `hc : f.ctl = .start p`, `hl0 : f.lvl ≠ 0` and `hr : r ≤ Δ`, the frame `{ f with ctl := .arrive, d := 1, a := r, N := 0 }` still satisfies `FrameOK Δ`: `ent` is empty by `FrameOK.start_ent`, `N` resets to `0`, and `d = 1` meets the bound for `.arrive`. -/
theorem ok_start (f : Frame) (hf : FrameOK Δ f) (p : ℕ) (hc : f.ctl = .start p)
    (hl0 : f.lvl ≠ 0) (r : ℕ) (hr : r ≤ Δ) :
    FrameOK Δ { f with ctl := .arrive, d := 1, a := r, N := 0 } := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17⟩ := hf
  have he : f.ent = [] := h16 ⟨p, hc⟩
  rw [hc] at h9 h10
  refine ⟨hr, h2, h3, h4, by simp [he], trivial, h7, h8, h9, h10, Nat.zero_le _,
    by simp [preDecide], fun _ => Nat.zero_le _, le_rfl, by simp [dLeN], by simp,
    fun h0 => absurd h0 hl0⟩

/-- Preservation of `FrameOK Δ` across an `.arrive` step. Given `hf : FrameOK Δ f` and `hc : f.ctl = .arrive`, the frame `{ f with ctl := .scan false 0, N := f.N + 1, S := 0, F := 0, fp := 0, mx := 0, mp := 0 }` still satisfies `FrameOK Δ`: `N` grows by one from a value already bounded by `cap f.lvl` (`FrameOK.N_cap`), while the scan counters reset to `0`. -/
theorem ok_arrive (f : Frame) (hf : FrameOK Δ f) (hc : f.ctl = .arrive) :
    FrameOK Δ { f with ctl := .scan false 0, N := f.N + 1, S := 0, F := 0, fp := 0, mx := 0,
                       mp := 0 } := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17⟩ := hf
  have hN : f.N ≤ cap f.lvl := h13 (Or.inl hc)
  have hcap := cap_lt f.lvl
  have hl0 : f.lvl ≠ 0 := fun h0 => by obtain ⟨q, hq⟩ := h17 h0; rw [hc] at hq; cases hq
  refine ⟨h1, h2, Nat.zero_le _, Nat.zero_le _, fun e he => ⟨(h5 e he).1.trans (Nat.le_succ _),
    (h5 e he).2⟩, Nat.zero_le _, h7, Nat.zero_le _, by simp [ctlIdx], by simp [ctlIdx], ?_,
    fun _ => by simp only; omega, ?_, by simp only; omega, ?_, by simp, fun h0 => absurd h0 hl0⟩
  · simp only
    have : 2 ^ f.lvl ≤ (Δ + 2) * 2 ^ f.lvl := Nat.le_mul_of_pos_left _ (by omega)
    omega
  · rintro (h | h | h | ⟨q, h⟩) <;> simp at h
  · intro _; simp only; have := h14; omega

/-- Preservation of `FrameOK Δ` at the end of a scan. Given `hf : FrameOK Δ f`, `b : Bool`, `i : ℕ` and `hc : f.ctl = .scan b i`, the frame with `ctl` replaced by `if b then .recDecide else .decide` still satisfies `FrameOK Δ`; the scan index bound `i ≤ Δ` from `ctlOK` is discharged by the target control point, and `S`/`F` bounds are read through `ctlIdx` of the new control. -/
theorem ok_scan_end (f : Frame) (hf : FrameOK Δ f) (b : Bool) (i : ℕ) (hc : f.ctl = .scan b i) :
    FrameOK Δ { f with ctl := if b then .recDecide else .decide } := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17⟩ := hf
  rw [hc] at h6 h9 h10 h12 h15
  simp only [ctlOK] at h6
  simp only [ctlIdx] at h9 h10
  have hl0 : f.lvl ≠ 0 := fun h0 => by obtain ⟨q, hq⟩ := h17 h0; rw [hc] at hq; cases hq
  refine ⟨h1, h2, h3, h4, h5, by cases b <;> trivial, h7, h8, ?_, ?_, h11, ?_, ?_, h14, ?_,
    by cases b <;> simp, fun h0 => absurd h0 hl0⟩
  · cases b <;> simp only [ctlIdx, Bool.false_eq_true, ite_false, ite_true] <;>
      exact h9.trans (Nat.mul_le_mul_right _ h6)
  · cases b <;> simp only [ctlIdx, Bool.false_eq_true, ite_false, ite_true] <;> omega
  · cases b <;> simp [preDecide] at h12 ⊢ <;> exact h12
  · cases b <;> simp
  · cases b <;> simp [dLeN] at h15 ⊢ <;> exact h15

/-- Preservation of `FrameOK Δ` when a scan advances. Given `hf : FrameOK Δ f`, `b : Bool`, `i : ℕ`, `hc : f.ctl = .scan b i` and `hi : i + 1 ≤ Δ`, the frame `{ f with ctl := .scan b (i + 1) }` still satisfies `FrameOK Δ`: the new index `i + 1` is within `Δ`, and the `S` bound follows from the old `S` bound at index `i`. -/
theorem ok_scan_skip (f : Frame) (hf : FrameOK Δ f) (b : Bool) (i : ℕ) (hc : f.ctl = .scan b i)
    (hi : i + 1 ≤ Δ) : FrameOK Δ { f with ctl := .scan b (i + 1) } := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17⟩ := hf
  rw [hc] at h9 h10 h12 h15
  simp only [ctlIdx] at h9 h10
  have hl0 : f.lvl ≠ 0 := fun h0 => by obtain ⟨q, hq⟩ := h17 h0; rw [hc] at hq; cases hq
  refine ⟨h1, h2, h3, h4, h5, hi, h7, h8, ?_, by simp only [ctlIdx]; omega, h11,
    fun h => h12 (by cases b <;> simp_all [preDecide]), ?_, h14,
    fun _ => h15 (by simp [dLeN]), by simp, fun h0 => absurd h0 hl0⟩
  · simp only [ctlIdx]; exact h9.trans (Nat.mul_le_mul_right _ (Nat.le_succ _))
  · rintro (h | h | h | ⟨q, h⟩) <;> simp at h

/-- Preservation of `FrameOK Δ` when a scan waits. Given `hf : FrameOK Δ f`, `b : Bool`, `i : ℕ`, `hc : f.ctl = .scan b i` and `hi : i + 1 ≤ Δ`, the frame `{ f with ctl := .wait b i }` still satisfies `FrameOK Δ`: `ctlOK` for `.wait b i` requires `i + 1 ≤ Δ`, exactly `hi`, and `ctlIdx` is unchanged from the `.scan b i` source. -/
theorem ok_scan_wait (f : Frame) (hf : FrameOK Δ f) (b : Bool) (i : ℕ) (hc : f.ctl = .scan b i)
    (hi : i + 1 ≤ Δ) : FrameOK Δ { f with ctl := .wait b i } := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17⟩ := hf
  rw [hc] at h9 h10 h12 h15
  simp only [ctlIdx] at h9 h10
  have hl0 : f.lvl ≠ 0 := fun h0 => by obtain ⟨q, hq⟩ := h17 h0; rw [hc] at hq; cases hq
  refine ⟨h1, h2, h3, h4, h5, hi, h7, h8, by simp only [ctlIdx]; exact h9,
    by simp only [ctlIdx]; exact h10, h11, by cases b <;> simp [preDecide] at h12 ⊢ <;> exact h12,
    ?_, h14, by cases b <;> simp [dLeN] at h15 ⊢ <;> exact h15, by simp, fun h0 => absurd h0 hl0⟩
  rintro (h | h | h | ⟨q, h⟩) <;> simp at h

/-- A frame satisfying `FrameOK Δ` whose control is never a `.start p` has positive level. Given `hf : FrameOK Δ f` and `hc : ∀ p, f.ctl ≠ .start p`, `f.lvl ≠ 0`: `FrameOK.lvl0` would force `f.ctl` to be some `.start p` if `f.lvl = 0`, contradicting `hc`. -/
theorem lvl_ne_zero_of (f : Frame) (hf : FrameOK Δ f) (hc : ∀ p, f.ctl ≠ .start p) : f.lvl ≠ 0 :=
  fun h0 => by obtain ⟨q, hq⟩ := hf.lvl0 h0; exact hc q hq

/-- Preservation of `FrameOK Δ` when a `.decide` returns. Given `hf : FrameOK Δ f`, `hc : f.ctl = .decide`, `r : Option ℕ` and `hr : ∀ v, r = some v → v ≤ cap f.lvl`, the frame `{ f with N := f.N + f.S, ctl := .retMove, res := r }` still satisfies `FrameOK Δ`: `N + S` is absorbed by `(Δ + 2) * 2 ^ f.lvl` using `FrameOK.N_pre` and the `S` bound, and `hr` supplies the new `res` bound. -/
theorem ok_decide_ret (f : Frame) (hf : FrameOK Δ f) (hc : f.ctl = .decide) (r : Option ℕ)
    (hr : ∀ v, r = some v → v ≤ cap f.lvl) :
    FrameOK Δ { f with N := f.N + f.S, ctl := .retMove, res := r } := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17⟩ := hf
  rw [hc] at h9 h10 h12 h15
  simp only [ctlIdx] at h9 h10
  have hN : f.N ≤ 2 ^ f.lvl := h12 trivial
  have hl0 : f.lvl ≠ 0 := fun h0 => by obtain ⟨q, hq⟩ := h17 h0; rw [hc] at hq; cases hq
  refine ⟨h1, h2, h3, h4, fun e he => ⟨(h5 e he).1.trans (Nat.le_add_right _ _), (h5 e he).2⟩,
    trivial, hr, h8, by simp only [ctlIdx]; exact h9, by simp only [ctlIdx]; exact h10, ?_,
    by simp [preDecide], ?_, by simp only; omega, fun _ => by simp only; have := h15 trivial; omega,
    by simp, fun h0 => absurd h0 hl0⟩
  · simp only
    calc f.N + f.S ≤ 2 ^ f.lvl + Δ * 2 ^ f.lvl := Nat.add_le_add hN h9
      _ ≤ (Δ + 2) * 2 ^ f.lvl := by ring_nf; omega
  · rintro (h | h | h | ⟨q, h⟩) <;> simp at h

/-- Preservation of `FrameOK Δ` when a `.decide` goes to `.vawait`. Given `hf : FrameOK Δ f`, `hc : f.ctl = .decide` and `hcap : f.N + f.S ≤ cap f.lvl`, the frame `{ f with N := f.N + f.S, h := f.fp, ctl := .vawait }` still satisfies `FrameOK Δ`: `hcap` is exactly the `FrameOK.N_cap` bound required at `.vawait`, and `h := f.fp` stays within `Δ` by `FrameOK.fp_le`. -/
theorem ok_decide_va (f : Frame) (hf : FrameOK Δ f) (hc : f.ctl = .decide)
    (hcap : f.N + f.S ≤ cap f.lvl) :
    FrameOK Δ { f with N := f.N + f.S, h := f.fp, ctl := .vawait } := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17⟩ := hf
  rw [hc] at h9 h10 h12 h15
  simp only [ctlIdx] at h9 h10
  have hl0 : f.lvl ≠ 0 := fun h0 => by obtain ⟨q, hq⟩ := h17 h0; rw [hc] at hq; cases hq
  have hcl := cap_lt f.lvl
  refine ⟨h1, h3, h3, h4, fun e he => ⟨(h5 e he).1.trans (Nat.le_add_right _ _), (h5 e he).2⟩,
    trivial, h7, h8, by simp only [ctlIdx]; exact h9, by simp only [ctlIdx]; exact h10, ?_,
    by simp [preDecide], fun _ => hcap, by simp only; omega,
    fun _ => by simp only; have := h15 trivial; omega, by simp, fun h0 => absurd h0 hl0⟩
  simp only
  have : 2 ^ f.lvl ≤ (Δ + 2) * 2 ^ f.lvl := Nat.le_mul_of_pos_left _ (by omega)
  omega

/-- Preservation of `FrameOK Δ` across a `.descend` step. Given `hf : FrameOK Δ f`, `hc : f.ctl = .descend`, `r : ℕ` and `hr : r ≤ Δ`, the frame `{ f with ctl := .arrive, d := f.d + 1, a := r }` still satisfies `FrameOK Δ`: `d` grows by one from a value already bounded by `f.N` (`FrameOK.d_leN`), and `N` still satisfies the `cap` bound required at `.arrive`. -/
theorem ok_descend (f : Frame) (hf : FrameOK Δ f) (hc : f.ctl = .descend) (r : ℕ) (hr : r ≤ Δ) :
    FrameOK Δ { f with ctl := .arrive, d := f.d + 1, a := r } := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17⟩ := hf
  rw [hc] at h9 h10 h12 h15
  simp only [ctlIdx] at h9 h10
  have hl0 : f.lvl ≠ 0 := fun h0 => by obtain ⟨q, hq⟩ := h17 h0; rw [hc] at hq; cases hq
  refine ⟨hr, h2, h3, h4, h5, trivial, h7, h8, by simp only [ctlIdx]; exact h9,
    by simp only [ctlIdx]; exact h10, h11, by simp [preDecide], fun _ => h13 (by rw [hc]; simp),
    by simp only; have := h15 trivial; omega, by simp [dLeN], by simp, fun h0 => absurd h0 hl0⟩

/-- Preservation of `FrameOK Δ` when a `.retMove` finishes. Given `hf : FrameOK Δ f` and `hc : f.ctl = .retMove`, the frame `{ f with ctl := .fin, d := 0 }` still satisfies `FrameOK Δ`: resetting `d` to `0` satisfies both depth bounds, and `.fin` is not one of the control points carrying a `cap` requirement on `N`. -/
theorem ok_ret_fin (f : Frame) (hf : FrameOK Δ f) (hc : f.ctl = .retMove) :
    FrameOK Δ { f with ctl := .fin, d := 0 } := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17⟩ := hf
  rw [hc] at h9 h10 h12 h15
  simp only [ctlIdx] at h9 h10
  have hl0 : f.lvl ≠ 0 := fun h0 => by obtain ⟨q, hq⟩ := h17 h0; rw [hc] at hq; cases hq
  refine ⟨h1, h2, h3, h4, h5, trivial, h7, h8, by simp only [ctlIdx]; exact h9,
    by simp only [ctlIdx]; exact h10, h11, by simp [preDecide], ?_, by simp only; omega,
    fun _ => by simp only; omega, by simp, fun h0 => absurd h0 hl0⟩
  rintro (h | h | h | ⟨q, h⟩) <;> simp at h

theorem ok_ret_up (f : Frame) (hf : FrameOK Δ f) (hc : f.ctl = .retMove) (r : ℕ) (hr : r ≤ Δ) :
    FrameOK Δ { f with ctl := .scan true 0, d := f.d - 1, h := r, S := 0, F := 0, fp := 0,
                       mx := 0, mp := 0 } := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17⟩ := hf
  rw [hc] at h15
  have hl0 : f.lvl ≠ 0 := fun h0 => by obtain ⟨q, hq⟩ := h17 h0; rw [hc] at hq; cases hq
  refine ⟨h1, hr, Nat.zero_le _, Nat.zero_le _, h5, Nat.zero_le _, h7, Nat.zero_le _,
    by simp [ctlIdx], by simp [ctlIdx], h11, by simp [preDecide], ?_, by simp only; omega,
    fun _ => by simp only; have := h15 trivial; omega, by simp, fun h0 => absurd h0 hl0⟩
  rintro (h | h | h | ⟨q, h⟩) <;> simp at h

theorem ok_recDec (f : Frame) (hf : FrameOK Δ f) (hc : f.ctl = .recDecide) :
    FrameOK Δ (recDec f) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17⟩ := hf
  rw [hc] at h9 h10 h12 h15
  simp only [ctlIdx] at h9 h10
  have hl0 : f.lvl ≠ 0 := fun h0 => by obtain ⟨q, hq⟩ := h17 h0; rw [hc] at hq; cases hq
  have hrp : recPort f ≤ Δ := by unfold recPort; split_ifs <;> assumption
  unfold recDec
  rcases hE : f.ent with _ | ⟨⟨dd, pp⟩, rest⟩
  · refine ⟨hrp, h2, h3, h4, by simp, trivial, h7, h8, by simp only [ctlIdx]; exact h9,
      by simp only [ctlIdx]; exact h10, h11, by simp [preDecide], ?_, h14,
      fun _ => h15 trivial, by simp, fun h0 => absurd h0 hl0⟩
    rintro (h | h | h | ⟨q, h⟩) <;> simp at h
  · have hpp : pp ≤ Δ := (h5 (dd, pp) (by rw [hE]; simp)).2
    simp only
    split_ifs
    · refine ⟨hpp, h2, h3, h4, fun e he => h5 e (by rw [hE]; exact List.mem_cons_of_mem _ he),
        trivial, h7, h8, by simp only [ctlIdx]; exact h9, by simp only [ctlIdx]; exact h10, h11,
        by simp [preDecide], ?_, h14, fun _ => h15 trivial, by simp, fun h0 => absurd h0 hl0⟩
      rintro (h | h | h | ⟨q, h⟩) <;> simp at h
    · refine ⟨hrp, h2, h3, h4, by rw [← hE]; exact h5, trivial, h7, h8,
        by simp only [ctlIdx]; exact h9, by simp only [ctlIdx]; exact h10, h11,
        by simp [preDecide], ?_, h14, fun _ => h15 trivial, by simp, fun h0 => absurd h0 hl0⟩
      rintro (h | h | h | ⟨q, h⟩) <;> simp at h

theorem accum_lvl (g : Frame) (i : ℕ) (r : Option ℕ) :
    ({ accum g i r with ctl := Ctl.scan true 0 } : Frame).lvl = g.lvl ∨ True := Or.inr trivial

theorem ok_accum (g : Frame) (hg : FrameOK Δ g) (b : Bool) (i : ℕ) (hc : g.ctl = .wait b i)
    (r : Option ℕ) (hr : ∀ v, r = some v → v ≤ 2 ^ g.lvl) :
    FrameOK Δ { accum g i r with ctl := .scan b (i + 1) } := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17⟩ := hg
  rw [hc] at h6 h9 h10 h12 h15
  simp only [ctlOK] at h6
  simp only [ctlIdx] at h9 h10
  have hl0 : g.lvl ≠ 0 := fun h0 => by obtain ⟨q, hq⟩ := h17 h0; rw [hc] at hq; cases hq
  unfold accum
  rcases r with _ | v
  · refine ⟨h1, h2, by simp only; omega, h4, h5, h6, h7, h8, ?_, by simp only [ctlIdx]; omega, h11,
      fun h => h12 (by cases b <;> simp_all [preDecide]), ?_, h14,
      fun _ => h15 (by simp [dLeN]), by simp, fun h0 => absurd h0 hl0⟩
    · simp only [ctlIdx]; exact h9.trans (Nat.mul_le_mul_right _ (Nat.le_succ _))
    · rintro (h | h | h | ⟨q, h⟩) <;> simp at h
  · have hv := hr v rfl
    refine ⟨h1, h2, h3, ?_, h5, h6, h7, ?_, ?_, by simp only [ctlIdx]; omega, h11,
      fun h => h12 (by cases b <;> simp_all [preDecide]), ?_, h14,
      fun _ => h15 (by simp [dLeN]), by simp, fun h0 => absurd h0 hl0⟩
    · simp only; split_ifs <;> omega
    · simp only; split_ifs <;> omega
    · simp only [ctlIdx]
      calc g.S + v ≤ i * 2 ^ g.lvl + 2 ^ g.lvl := Nat.add_le_add h9 hv
        _ = (i + 1) * 2 ^ g.lvl := by ring
    · rintro (h | h | h | ⟨q, h⟩) <;> simp at h

theorem ok_push (g : Frame) (hg : FrameOK Δ g) (hc : g.ctl = .vawait) (r : Option ℕ) :
    FrameOK Δ { g with ctl := .descend, ent := pushEnt g r } := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17⟩ := hg
  rw [hc] at h9 h10 h12 h15
  simp only [ctlIdx] at h9 h10
  have hl0 : g.lvl ≠ 0 := fun h0 => by obtain ⟨q, hq⟩ := h17 h0; rw [hc] at hq; cases hq
  have hent : ∀ e ∈ pushEnt g r, e.1 ≤ g.N ∧ e.2 ≤ Δ := by
    intro e he
    unfold pushEnt at he
    rcases r with _ | v
    · exact h5 e he
    · simp only at he
      split_ifs at he
      · rcases List.mem_cons.1 he with rfl | he
        · exact ⟨h15 trivial, h1⟩
        · exact h5 e he
      · exact h5 e he
  refine ⟨h1, h2, h3, h4, hent, trivial, h7, h8, by simp only [ctlIdx]; exact h9,
    by simp only [ctlIdx]; exact h10, h11, by simp [preDecide],
    fun _ => h13 (by rw [hc]; simp), h14, fun _ => h15 trivial, by simp, fun h0 => absurd h0 hl0⟩

theorem chain_cons_lvl {k : ℕ} {f g : Frame} {K : List Frame} (h : Chain k (f :: g :: K)) :
    f.lvl + 1 = g.lvl := h.1

theorem recv_cons_shape (o : Outer) (g : Frame) (K : List Frame) (hg : FrameOK Δ g)
    (r : Option ℕ) (hr : ∀ v, r = some v → v ≤ 2 ^ g.lvl) :
    ∃ g', recv r (o, g :: K) = (o, g' :: K) ∧ g'.lvl = g.lvl ∧ FrameOK Δ g' := by
  rcases hgc : g.ctl with _ | _ | ⟨b, i⟩ | ⟨b, i⟩ | _ | _ | _ | _ | _ | _
  · exact ⟨g, by simp [recv, hgc], rfl, hg⟩
  · exact ⟨g, by simp [recv, hgc], rfl, hg⟩
  · exact ⟨g, by simp [recv, hgc], rfl, hg⟩
  · exact ⟨{ accum g i r with ctl := .scan b (i + 1) }, by simp [recv, hgc],
      (accum_other g i r).1, ok_accum g hg b i hgc r hr⟩
  · exact ⟨g, by simp [recv, hgc], rfl, hg⟩
  · exact ⟨{ g with ctl := .descend, ent := pushEnt g r }, by simp [recv, hgc], rfl,
      ok_push g hg hgc r⟩
  · exact ⟨g, by simp [recv, hgc], rfl, hg⟩
  · exact ⟨g, by simp [recv, hgc], rfl, hg⟩
  · exact ⟨g, by simp [recv, hgc], rfl, hg⟩
  · exact ⟨g, by simp [recv, hgc], rfl, hg⟩

/-- **Delivering a result keeps the invariant.** -/
theorem recv_wf (o : Outer) (f : Frame) (K : List Frame) (hs : WFs Δ (o, f :: K)) (r : Option ℕ)
    (hr : ∀ v, r = some v → v ≤ cap f.lvl) : WFs Δ (recv r (o, K)) := by
  obtain ⟨-, hi, hch, hok⟩ := hs
  have hi' : o.i + 1 ≤ Δ := hi (by simp)
  cases K with
  | nil =>
    simp only [recv]
    exact ⟨fun _ => hi', fun h => absurd rfl h, trivial, by simp⟩
  | cons g K =>
    have hl : f.lvl + 1 = g.lvl := hch.1
    have hch' : Chain o.k (g :: K) := hch.2
    have hg : FrameOK Δ g := hok g (by simp)
    have hK : ∀ g' ∈ K, FrameOK Δ g' := fun g' hg' => hok g' (by simp [hg'])
    have hr' : ∀ v, r = some v → v ≤ 2 ^ g.lvl := by
      intro v hv
      have h1 := hr v hv
      have h2 := cap_lt f.lvl
      have h3 : 2 ^ f.lvl ≤ 2 ^ g.lvl := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    obtain ⟨g', he, hgl, hg'⟩ := recv_cons_shape o g K hg r hr'
    rw [he]
    refine ⟨fun h => by simp at h, fun _ => hi', ?_, ?_⟩
    · cases K with
      | nil => show g'.lvl = o.k; rw [hgl]; exact hch'
      | cons g2 K => exact ⟨by rw [hgl]; exact hch'.1, hch'.2⟩
    · intro g'' hg''
      simp only [List.mem_cons] at hg''
      rcases hg'' with rfl | hg''
      · exact hg'
      · exact hK g'' hg''

theorem wf_replace (o : Outer) (f f' : Frame) (K : List Frame) (hs : WFs Δ (o, f :: K))
    (hl : f'.lvl = f.lvl) (hf' : FrameOK Δ f') : WFs Δ (o, f' :: K) := by
  obtain ⟨h0, hi, hch, hok⟩ := hs
  refine ⟨fun h => by simp at h, fun _ => hi (by simp), ?_, ?_⟩
  · cases K with
    | nil => show f'.lvl = o.k; rw [hl]; exact hch
    | cons g K => exact ⟨by rw [hl]; exact hch.1, hch.2⟩
  · intro g hg
    simp only [List.mem_cons] at hg
    rcases hg with rfl | hg
    · exact hf'
    · exact hok g (List.mem_cons_of_mem _ hg)

theorem wf_push (o : Outer) (f f' n : Frame) (K : List Frame) (hs : WFs Δ (o, f :: K))
    (hl : f'.lvl = f.lvl) (hf' : FrameOK Δ f') (hn : n.lvl + 1 = f'.lvl) (hnok : FrameOK Δ n) :
    WFs Δ (o, n :: f' :: K) := by
  have h1 := wf_replace o f f' K hs hl hf'
  obtain ⟨h0, hi, hch, hok⟩ := h1
  refine ⟨fun h => by simp at h, fun _ => hi (by simp), ⟨hn, hch⟩, ?_⟩
  intro g hg
  simp only [List.mem_cons] at hg
  rcases hg with rfl | hg
  · exact hnok
  · exact hok g (by simpa using hg)

theorem recDec_lvl (f : Frame) : (recDec f).lvl = f.lvl := by
  unfold recDec; split
  · split_ifs <;> rfl
  · rfl

/-- **Every transition keeps the invariant**, on any graph of degrees at most `Δ`. -/
theorem mstep_wf (deg : ℕ) (rv : ℕ → ℕ) (hdeg : deg ≤ Δ) (hrv : ∀ q, rv q ≤ Δ) (s : St)
    (hs : WFs Δ s) : WFs Δ (mstep deg rv s).2 := by
  obtain ⟨o, L⟩ := s
  cases L with
  | nil =>
    obtain ⟨h0, -, -, -⟩ := hs
    have hi : o.i ≤ Δ := h0 rfl
    by_cases h1 : o.halted
    · simp only [mstep, h1, ite_true]
      exact ⟨fun _ => hi, fun h => absurd rfl h, trivial, by simp⟩
    by_cases h2 : o.i < deg
    · simp only [mstep, h1, h2, ite_true, Bool.false_eq_true, ite_false]
      refine ⟨fun h => by simp at h, fun _ => show o.i + 1 ≤ Δ by omega, rfl, ?_⟩
      intro g hg; simp at hg; subst hg; exact newFrame_ok Δ _ _ hi
    by_cases h3 : o.ok
    · simp only [mstep, h1, h2, h3, ite_true, Bool.false_eq_true, ite_false]
      exact ⟨fun _ => hi, fun h => absurd rfl h, trivial, by simp⟩
    · simp only [mstep, h1, h2, h3, Bool.false_eq_true, ite_false]
      exact ⟨fun _ => Nat.zero_le _, fun h => absurd rfl h, trivial, by simp⟩
  | cons f K =>
    have hf : FrameOK Δ f := hs.2.2.2 f (by simp)
    show WFs Δ (fstep deg rv o f K).2
    unfold fstep
    rcases hc : f.ctl with p | _ | ⟨b, i⟩ | ⟨b, i⟩ | _ | _ | _ | _ | _ | _
    · -- start
      by_cases hl0 : f.lvl = 0
      · simp only [hl0, ite_true]
        exact recv_wf o f K hs none (by simp)
      · simp only [hl0, ite_false]
        exact wf_replace o f _ K hs rfl (ok_start f hf p hc hl0 _ (hrv p))
    · exact wf_replace o f _ K hs rfl (ok_arrive f hf hc)
    · -- scan
      have hl0 : f.lvl ≠ 0 := fun h0 => by obtain ⟨q, hq⟩ := hf.lvl0 h0; rw [hc] at hq; cases hq
      by_cases h1 : deg ≤ i
      · simp only [h1, ite_true]
        exact wf_replace o f _ K hs rfl (ok_scan_end f hf b i hc)
      · simp only [h1, ite_false]
        by_cases h2 : i = (if b then f.h else f.a)
        · rw [if_pos h2]
          exact wf_replace o f _ K hs rfl (ok_scan_skip f hf b i hc (by omega))
        · rw [if_neg h2]
          exact wf_push o f _ _ K hs rfl (ok_scan_wait f hf b i hc (by omega))
            (by simp [newFrame]; omega) (newFrame_ok Δ _ _ (by omega))
    · exact hs
    · -- decide
      have hl0 : f.lvl ≠ 0 := fun h0 => by obtain ⟨q, hq⟩ := hf.lvl0 h0; rw [hc] at hq; cases hq
      by_cases h1 : cap f.lvl < f.N + f.S
      · rw [if_pos h1]
        exact wf_replace o f _ K hs rfl (ok_decide_ret f hf hc none (by simp))
      rw [if_neg h1]
      by_cases h2 : f.F = 0
      · rw [if_pos h2]
        exact wf_replace o f _ K hs rfl (ok_decide_ret f hf hc _ (by simp; omega))
      rw [if_neg h2]
      by_cases h3 : 2 ≤ f.F
      · rw [if_pos h3]
        exact wf_replace o f _ K hs rfl (ok_decide_ret f hf hc none (by simp))
      rw [if_neg h3]
      exact wf_push o f _ _ K hs rfl (ok_decide_va f hf hc (by omega))
        (by simp [newFrame]; omega) (newFrame_ok Δ _ _ hf.a_le)
    · exact hs
    · exact wf_replace o f _ K hs rfl (ok_descend f hf hc _ (hrv _))
    · -- retMove
      by_cases h1 : f.d ≤ 1
      · rw [if_pos h1]
        exact wf_replace o f _ K hs rfl (ok_ret_fin f hf hc)
      · rw [if_neg h1]
        exact wf_replace o f _ K hs rfl (ok_ret_up f hf hc _ (hrv _))
    · exact wf_replace o f _ K hs (recDec_lvl f) (ok_recDec f hf hc)
    · exact recv_wf o f K hs f.res hf.res_le

end steps



end MobilityMatters.Survey.Exploration.TreePolylog

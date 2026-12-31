module

public import MobilityMatters.Survey.Exploration.TreePolylog.Call
public import MobilityMatters.Survey.Exploration.TreePolylog.WF

@[expose] public section

/-!
# The run from the start: the top loop

At level `k` the agent calls `Explore_k(s, c)` for every port `c` of its start `s` in turn
(`level_ports`); if all of them are OK it halts at `s` (`halt_fixed`), otherwise it goes to level
`k + 1`.  Hence (`run_halts`): if some level is `good` (every branch at `s` is below `2^k`), the run
halts at `s` at the first good level `K`, having visited every branch at `s`, and every state on the
way has outer level `≤ K` and at most `2K` entries; if no level is good (`run_levels`), the run
reaches every level.
-/

namespace MobilityMatters.Survey.Exploration.TreePolylog

open MobilityMatters.Graphs.AgentsRound

variable {V : Type*} {D : ℕ} {G : PortGraph V D}

/-- Every branch at `s` is OK at level `k`. -/
def good (G : PortGraph V D) (s : V) (k : ℕ) : Prop :=
  ∀ c : Fin D, c.val < G.degree s → (val (G := G) k s c).isSome

/-- The outer state at level `k`, port `i`. -/
def oState (k i : ℕ) (ok : Bool) : St := (⟨k, i, ok, false⟩, [])

/-- The halted state. -/
def hState (k i : ℕ) : St := (⟨k, i, true, true⟩, [])

/-- The configurations of the top loop at level `k`. -/
def TopP (k : ℕ) (c : V × St) : Prop := c.2.1.k = k ∧ entries c.2.2 ≤ Bm k 0

/-- The memory predicate of the whole run up to level `K`. -/
def MemP (K : ℕ) (c : V × St) : Prop := c.2.1.k ≤ K ∧ entries c.2.2 ≤ 2 * K

/-- A top-loop configuration at level `k ≤ K` satisfies the run-wide memory predicate `MemP K`: the
level is `k ≤ K` and `Bm k 0 ≤ 2 * K`.  Used to lift `TopP k` segments to `MemP` in `run_upto` and
`run_halts`. -/
theorem TopP.memP {k K : ℕ} (hk : k ≤ K) (c : V × St) (h : TopP k c) : MemP K c := by
  refine ⟨h.1 ▸ hk, h.2.trans ?_⟩
  unfold Bm; omega

/-- The branches at `s`, from port `i` on, whose value is OK at level `k`. -/
def topSet (G : PortGraph V D) (s : V) (k i : ℕ) : Set V :=
  {v | ∃ c : Fin D, i ≤ c.val ∧ c.val < G.degree s ∧ (val (G := G) k s c).isSome ∧ InBr G s c v}

/-- At port `i < G.degree s`, one step `Fs` of the outer state `oState k i ok` at `s` stays at `s` and
pushes the call frame `newFrame k i`.  Used in `level_ports`. -/
theorem Fs_outer_call (s : V) (k i : ℕ) (ok : Bool) (hi : i < G.degree s) :
    Fs G (s, oState k i ok) = (s, (⟨k, i, ok, false⟩, [newFrame k i])) := by
  simp [Fs_def, mstep, oState, hi]

/-- With all ports done (`i = G.degree s`) and `ok = true`, one step `Fs` at `s` moves the outer state
to the halted state `hState k (G.degree s)`.  Used in `run_halts`. -/
theorem Fs_outer_halt (s : V) (k : ℕ) :
    Fs G (s, oState k (G.degree s) true) = (s, hState k (G.degree s)) := by
  simp [Fs_def, mstep, oState, hState]

/-- With all ports done (`i = G.degree s`) and `ok = false`, one step `Fs` at `s` moves to the outer
state `oState (k + 1) 0 true` of the next level.  Used in `run_upto`. -/
theorem Fs_outer_next (s : V) (k : ℕ) :
    Fs G (s, oState k (G.degree s) false) = (s, oState (k + 1) 0 true) := by
  simp [Fs_def, mstep, oState]

/-- **The halted state is a fixed point.** -/
theorem halt_fixed (s : V) (k i : ℕ) : Fs G (s, hState k i) = (s, hState k i) := by
  simp [Fs_def, mstep, hState]

/-- **One level of the top loop.** -/
theorem level_ports (s : V) (k : ℕ) : ∀ (n i : ℕ) (ok : Bool), G.degree s - i = n →
    ∃ ok' : Bool, Seg G (TopP k) (topSet G s k i) (s, oState k i ok)
        (s, oState k (max i (G.degree s)) ok') ∧
      (ok' = true ↔ ok = true ∧ ∀ c : Fin D, i ≤ c.val → c.val < G.degree s →
        (val (G := G) k s c).isSome) := by
  intro n
  induction n with
  | zero =>
    intro i ok hn
    rw [max_eq_left (by omega)]
    refine ⟨ok, (Seg.refl _ _).mono_set ?_, ?_⟩
    · rintro v ⟨c, h1, h2, -⟩; omega
    · exact ⟨fun h => ⟨h, fun c h1 h2 => absurd h2 (by omega)⟩, fun h => h.1⟩
  | succ n ih =>
    intro i ok hn
    have hi : i < G.degree s := by omega
    set c : Fin D := pt G s i hi
    have h1 := Fs_outer_call (G := G) s k i ok hi
    have hcall := call_spec (G := G) k s c hi 0 (by simp) ⟨k, i, ok, false⟩ []
    have hrecv : recv (val (G := G) k s c) (⟨k, i, ok, false⟩, []) =
        oState k (i + 1) (ok && (val (G := G) k s c).isSome) := by
      simp [recv, oState]
    rw [hrecv] at hcall
    obtain ⟨ok', hseg, hiff⟩ := ih (i + 1) (ok && (val (G := G) k s c).isSome) (by omega)
    rw [show max (i + 1) (G.degree s) = max i (G.degree s) by omega] at hseg
    have hP0 : TopP k (s, oState k i ok) := ⟨rfl, by simp [oState]⟩
    have hlift : ∀ x : V × St, CallP k 0 ⟨k, i, ok, false⟩ [] x → TopP k x := by
      rintro x ⟨L, hL, he⟩
      refine ⟨by rw [hL], ?_⟩
      rw [hL]; simpa using he
    refine ⟨ok', ((Seg.step hP0 h1).trans ((hcall.mono hlift subset_rfl).trans hseg)).mono_set ?_,
      ?_⟩
    · rintro v ⟨c', hc1, hc2, hc3, hc4⟩
      by_cases hci : c'.val = i
      · have hcc : c' = c := Fin.ext hci
        subst hcc
        right; left
        show v ∈ (if (val (G := G) k s c).isSome then BrSet G s c else ∅)
        rw [if_pos hc3]; exact hc4
      · right; right
        exact ⟨c', by omega, hc2, hc3, hc4⟩
    · rw [hiff]
      constructor
      · rintro ⟨h1, h2⟩
        simp only [Bool.and_eq_true] at h1
        refine ⟨h1.1, fun c' hc1 hc2 => ?_⟩
        by_cases hci : c'.val = i
        · have hcc : c' = c := Fin.ext hci
          rw [hcc]; exact h1.2
        · exact h2 c' (by omega) hc2
      · rintro ⟨h1, h2⟩
        refine ⟨by simp [h1, h2 c (le_refl _) hi], fun c' hc1 hc2 => h2 c' (by omega) hc2⟩

/-- The visited set of a halting run: the start and every branch at it. -/
def allSet (G : PortGraph V D) (s : V) : Set V :=
  {s} ∪ {v | ∃ c : Fin D, c.val < G.degree s ∧ InBr G s c v}

/-- **The run up to level `k`**, when no lower level is good. -/
theorem run_upto (s : V) : ∀ k, 1 ≤ k → (∀ k', 1 ≤ k' → k' < k → ¬ good G s k') →
    Seg G (MemP k) ∅ (s, oState 1 0 true) (s, oState k 0 true) := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => intro _; exact (Seg.refl _ _).mono_set (Set.empty_subset _)
  | succ k hk ih =>
    intro hng
    have h1 := ih (fun k' h1 h2 => hng k' h1 (by omega))
    obtain ⟨ok', hseg, hiff⟩ := level_ports (G := G) s k (G.degree s - 0) 0 true rfl
    rw [Nat.zero_max] at hseg
    have hok : ok' = false := by
      by_contra hc
      have := (hiff.1 (by simpa using hc)).2
      exact hng k hk (by omega) (fun c hc => this c (Nat.zero_le _) hc)
    rw [hok] at hseg
    have hP : MemP (k + 1) (s, oState k (G.degree s) false) := ⟨by simp [oState], by simp [oState]⟩
    exact ((h1.mono (fun x hx => ⟨hx.1.trans (by omega), hx.2.trans (by omega)⟩) subset_rfl).trans
      ((hseg.mono (fun x hx => TopP.memP (by omega) x hx) subset_rfl).trans
        (Seg.step hP (Fs_outer_next s k)))).mono_set (Set.empty_subset _)

/-- **The halting run.**  At the first good level `K` the agent halts at its start, having
visited every branch at it. -/
theorem run_halts (s : V) (K : ℕ) (hK : 1 ≤ K) (hgood : good G s K)
    (hng : ∀ k', 1 ≤ k' → k' < K → ¬ good G s k') :
    Seg G (MemP K) (allSet G s) (s, oState 1 0 true) (s, hState K (G.degree s)) := by
  have h1 := run_upto (G := G) s K hK hng
  obtain ⟨ok', hseg, hiff⟩ := level_ports (G := G) s K (G.degree s - 0) 0 true rfl
  rw [Nat.zero_max] at hseg
  have hok : ok' = true := hiff.2 ⟨rfl, fun c _ hc => hgood c hc⟩
  rw [hok] at hseg
  have hP : MemP K (s, oState K (G.degree s) true) := ⟨by simp [oState], by simp [oState]⟩
  refine ((h1.trans (hseg.mono (fun x hx => TopP.memP le_rfl x hx) subset_rfl)).trans
    (Seg.step hP (Fs_outer_halt s K))).mono_set ?_
  rintro v (hv | ⟨c, hc, hin⟩)
  · right; left; exact hv
  · left; right
    exact ⟨c, Nat.zero_le _, hc, hgood c hc, hin⟩

/-- **The run without a good level reaches every level.** -/
theorem run_levels (s : V) (hng : ∀ k, 1 ≤ k → ¬ good G s k) (k : ℕ) (hk : 1 ≤ k) :
    ∃ t, ((Fs G)^[t] (s, oState 1 0 true)).2.1.k = k := by
  obtain ⟨m, hm, -, -⟩ := run_upto (G := G) s k hk (fun k' h1 _ => hng k' h1)
  exact ⟨m, by rw [hm]; rfl⟩

end MobilityMatters.Survey.Exploration.TreePolylog

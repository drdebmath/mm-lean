module

public import MobilityMatters.Survey.Exploration.TreePolylog.Machine
public import MobilityMatters.Survey.Exploration.ChooseNextTree

@[expose] public section

/-!
# Increasing DFS ([Fraigniaud2005Automaton], Fig. 2) as a machine

The state: `lim` (the depth bound of the phase), `cur` (the next port to try at the current
node), `stk` (one port per level: the port leading back to the parent).  One activation at a
node of degree `deg` with arrival map `rv`: go down by `cur` if the stack is shorter than `lim`
and `cur < deg`; else go back up by the top of the stack (`cur := rv r + 1`); at the start with
an empty stack, begin the next phase.

* `dfs`: from `(x, ⟨lim, 0, P⟩)`, `|P| + k = lim`, the run comes back to `x` with `P` and the
  ports exhausted, having visited the end of every walk of length `≤ k` from `x`;
* `phase`: a phase `d` ends at the start with `lim = d + 1`;
* `run_phase`: the run reaches every phase.
-/

namespace MobilityMatters.Survey.Exploration.IncDFS

open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Survey.Exploration.TreePolylog
open Function

/-- The state of increasing DFS. -/
structure DSt where
  lim : ℕ
  cur : ℕ
  stk : List ℕ
  deriving DecidableEq

/-- **One activation.** -/
def dstep (deg : ℕ) (rv : ℕ → ℕ) (s : DSt) : Option ℕ × DSt :=
  if s.stk.length < s.lim ∧ s.cur < deg then (some s.cur, ⟨s.lim, 0, rv s.cur :: s.stk⟩)
  else
    match s.stk with
    | r :: rest => (some r, ⟨s.lim, rv r + 1, rest⟩)
    | [] => (none, ⟨s.lim + 1, 0, []⟩)

/-- The initial state. -/
def ds0 : DSt := ⟨0, 0, []⟩

section graph

variable {V : Type*} {D : ℕ} (G : PortGraph V D)

/-- **The configuration map.** -/
def Fd (c : V × DSt) : V × DSt :=
  (moveAt G c.1 (dstep (G.degree c.1) (rvAt G c.1) c.2).1, (dstep (G.degree c.1) (rvAt G c.1) c.2).2)

/-- One activation of `Fd` at `(x, s)` spelled out: the new position is `moveAt G x` applied to the move chosen by `dstep (G.degree x) (rvAt G x) s`, and the new state is the second component of that same `dstep` call. This is the definitional unfolding of `Fd`, used to compute the next configuration in each step lemma. -/
theorem Fd_def (x : V) (s : DSt) :
    Fd G (x, s) = (moveAt G x (dstep (G.degree x) (rvAt G x) s).1,
      (dstep (G.degree x) (rvAt G x) s).2) := rfl

/-- The node `v` is visited within `j` activations from `c`. -/
def Vis (c : V × DSt) (j : ℕ) (v : V) : Prop := ∃ t ≤ j, ((Fd G)^[t] c).1 = v

/-- Monotonicity of `Vis` in its time bound. If `v` is visited from `c` within `j` activations (`h : Vis G c j v`) and `j ≤ j'`, then the same visiting time `t ≤ j` also satisfies `t ≤ j'`, so `v` is visited from `c` within `j'` activations. -/
theorem Vis_mono {c : V × DSt} {j j' : ℕ} {v : V} (h : Vis G c j v) (hj : j ≤ j') : Vis G c j' v := by
  obtain ⟨t, ht, hv⟩ := h; exact ⟨t, ht.trans hj, hv⟩

/-- Shifting a visit along an iterate of `Fd`. If `(Fd G)^[j₁] c = c'` and `v` is visited from `c'` within `j₂` activations, then `v` is visited from `c` within `j₂ + j₁` activations: the witnessing time `t` from `c'` becomes `t + j₁` from `c`, since the first `j₁` iterates carry `c` to `c'`. -/
theorem Vis_shift {c c' : V × DSt} {j₁ j₂ : ℕ} {v : V} (h1 : (Fd G)^[j₁] c = c')
    (h2 : Vis G c' j₂ v) : Vis G c (j₂ + j₁) v := by
  obtain ⟨t, ht, hv⟩ := h2
  refine ⟨t + j₁, by omega, ?_⟩
  rw [iterate_add_apply, h1, hv]

/-- Moving along a valid port. Under `hc : c < G.degree x`, the port `c` is a genuine neighbour port at `x`, so `moveAt G x (some c)` is the neighbour `G.nbr x ⟨c, _⟩` rather than the fallback staying at `x`. The `Fin` proof is obtained from `hc` and `G.degree_le x`. -/
theorem moveAt_some {x : V} {c : ℕ} (hc : c < G.degree x) :
    moveAt G x (some c) = G.nbr x ⟨c, lt_of_lt_of_le hc (G.degree_le x)⟩ := by
  show (if h : c < G.degree x then G.nbr x ⟨c, lt_of_lt_of_le h (G.degree_le x)⟩ else x) = _
  rw [dif_pos hc]

/-- The reverse port of a valid port. Under `hc : c < G.degree x`, `rvAt G x c` is the value of `G.rev x ⟨c, _⟩`, the port at the neighbour of `x` leading back to `x`, rather than the fallback value `0`. The `Fin` proof is obtained from `hc` and `G.degree_le x`. -/
theorem rvAt_some {x : V} {c : ℕ} (hc : c < G.degree x) :
    rvAt G x c = (G.rev x ⟨c, lt_of_lt_of_le hc (G.degree_le x)⟩).val := by
  unfold rvAt; rw [dif_pos hc]

variable {H : SimpleGraph V}
  (compat : ∀ v w, H.Adj v w ↔ ∃ p : Fin D, p.val < G.degree v ∧ G.nbr v p = w)

/-- Going down by `c` and back. -/
theorem down_step (x : V) (lim c : ℕ) (P : List ℕ) (hP : P.length < lim) (hc : c < G.degree x) :
    Fd G (x, ⟨lim, c, P⟩) = (G.nbr x ⟨c, lt_of_lt_of_le hc (G.degree_le x)⟩,
      ⟨lim, 0, (G.rev x ⟨c, lt_of_lt_of_le hc (G.degree_le x)⟩).val :: P⟩) := by
  rw [Fd_def]
  unfold dstep
  simp only [hP, hc, and_self, ite_true]
  rw [moveAt_some G hc, rvAt_some G hc]

/-- The upward step of `dstep`. At `y` in state `⟨lim, c, r :: P⟩`, the hypothesis `hno` rules out the downward branch (the stack `r :: P` is not shorter than `lim` with `c < G.degree y`), so one `Fd` activation pops the top port `r`, moves to `G.nbr y ⟨r, _⟩`, and sets the state to `⟨lim, (G.rev y ⟨r, _⟩).val + 1, P⟩`: the next port to try at the parent is one past the reverse port of `r`. The hypothesis `hr : r < G.degree y` makes `r` a valid port at `y`. -/
theorem up_step (y : V) (lim c r : ℕ) (P : List ℕ) (hno : ¬ ((r :: P).length < lim ∧ c < G.degree y))
    (hr : r < G.degree y) :
    Fd G (y, ⟨lim, c, r :: P⟩) = (G.nbr y ⟨r, lt_of_lt_of_le hr (G.degree_le y)⟩,
      ⟨lim, (G.rev y ⟨r, lt_of_lt_of_le hr (G.degree_le y)⟩).val + 1, P⟩) := by
  rw [Fd_def]
  unfold dstep
  rw [if_neg hno]
  simp only
  rw [moveAt_some G hr, rvAt_some G hr]

include compat in
/-- **The DFS lemma.** -/
theorem dfs (k : ℕ) : ∀ (x : V) (lim : ℕ) (P : List ℕ), P.length + k = lim →
    ∃ j, (Fd G)^[j] (x, ⟨lim, 0, P⟩) = (x, ⟨lim, if 0 < k then G.degree x else 0, P⟩) ∧
      ∀ v (p : H.Walk x v), p.length ≤ k → Vis G (x, ⟨lim, 0, P⟩) j v := by
  induction k with
  | zero =>
    intro x lim P _
    refine ⟨0, rfl, fun v p hp => ⟨0, le_rfl, ?_⟩⟩
    have : p.length = 0 := by omega
    exact (SimpleGraph.Walk.eq_of_length_eq_zero this)
  | succ k ih =>
    intro x lim P hlim
    -- the ports one by one
    have hports : ∀ c, c ≤ G.degree x → ∃ j, (Fd G)^[j] (x, ⟨lim, 0, P⟩) = (x, ⟨lim, c, P⟩) ∧
        ∀ c' (hc' : c' < c) (hcd : c' < G.degree x) v
          (p : H.Walk (G.nbr x ⟨c', lt_of_lt_of_le hcd (G.degree_le x)⟩) v),
          p.length ≤ k → Vis G (x, ⟨lim, 0, P⟩) j v := by
      intro c
      induction c with
      | zero => intro _; exact ⟨0, rfl, fun c' hc' => absurd hc' (by omega)⟩
      | succ c ihc =>
        intro hc
        have hcd : c < G.degree x := by omega
        obtain ⟨j, hj, hv⟩ := ihc (by omega)
        set pc : Fin D := ⟨c, lt_of_lt_of_le hcd (G.degree_le x)⟩
        set y := G.nbr x pc
        set r := (G.rev x pc).val
        have hr : r < G.degree y := G.rev_valid x pc hcd
        have h1 := down_step G x lim c P (by omega) hcd
        obtain ⟨j2, hj2, hv2⟩ := ih y lim (r :: P) (by simp; omega)
        have hno : ¬ ((r :: P).length < lim ∧ (if 0 < k then G.degree y else 0) < G.degree y) := by
          rintro ⟨h1, h2⟩
          split_ifs at h2 with hk
          · omega
          · simp at h1; omega
        have h3 := up_step G y lim _ r P hno hr
        have hback : G.nbr y ⟨r, lt_of_lt_of_le hr (G.degree_le y)⟩ = x := by
          have : (⟨r, lt_of_lt_of_le hr (G.degree_le y)⟩ : Fin D) = G.rev x pc := Fin.ext rfl
          rw [this]; exact G.rev_spec x pc hcd
        have hport : (G.rev y ⟨r, lt_of_lt_of_le hr (G.degree_le y)⟩).val = c := by
          have : (⟨r, lt_of_lt_of_le hr (G.degree_le y)⟩ : Fin D) = G.rev x pc := Fin.ext rfl
          rw [this, ChooseNextTree.rev_rev G hcd]
        rw [hback, hport] at h3
        refine ⟨(1 + j2 + 1) + j, ?_, fun c' hc' hcd' v p hp => ?_⟩
        · have e1 : (Fd G)^[j2 + 1] (x, ⟨lim, c, P⟩) =
              (y, ⟨lim, if 0 < k then G.degree y else 0, r :: P⟩) := by
            rw [iterate_succ_apply, h1, hj2]
          rw [iterate_add_apply, hj, show 1 + j2 + 1 = 1 + (j2 + 1) by omega, iterate_add_apply,
            e1, iterate_one, h3]
        · rcases Nat.lt_succ_iff_lt_or_eq.1 hc' with hlt | rfl
          · exact Vis_mono G (hv c' hlt hcd' v p hp) (by omega)
          · have hy := hv2 v p hp
            have hjj : (Fd G)^[1 + j] (x, ⟨lim, 0, P⟩) = (y, ⟨lim, 0, r :: P⟩) := by
              rw [iterate_add_apply, hj, iterate_one, h1]
            exact Vis_mono G (Vis_shift G hjj hy) (by omega)
    obtain ⟨j, hj, hv⟩ := hports (G.degree x) le_rfl
    refine ⟨j, by rw [hj, if_pos (by omega)], fun v p hp => ?_⟩
    cases p with
    | nil => exact ⟨0, Nat.zero_le _, rfl⟩
    | cons hadj q =>
      obtain ⟨c, hc, rfl⟩ := (compat _ _).1 hadj
      simp only [SimpleGraph.Walk.length_cons] at hp
      exact hv c.val hc hc v q (by omega)

include compat in
/-- **A phase.** -/
theorem phase (s : V) (d : ℕ) :
    ∃ j, (Fd G)^[j] (s, ⟨d, 0, []⟩) = (s, ⟨d, if 0 < d then G.degree s else 0, []⟩) ∧
      (Fd G)^[j + 1] (s, ⟨d, 0, []⟩) = (s, ⟨d + 1, 0, []⟩) ∧
      ∀ v (p : H.Walk s v), p.length ≤ d → Vis G (s, ⟨d, 0, []⟩) j v := by
  obtain ⟨j, hj, hv⟩ := dfs G compat d s d [] (by simp)
  refine ⟨j, hj, ?_, hv⟩
  rw [iterate_succ_apply', hj, Fd_def]
  unfold dstep
  have hno : ¬ (([] : List ℕ).length < d ∧ (if 0 < d then G.degree s else 0) < G.degree s) := by
    rintro ⟨h1, h2⟩; split_ifs at h2 <;> simp at h1 <;> omega
  rw [if_neg hno]
  rfl

include compat in
/-- **Every phase is reached.** -/
theorem run_phase (s : V) : ∀ d, ∃ j, (Fd G)^[j] (s, ds0) = (s, ⟨d, 0, []⟩) := by
  intro d
  induction d with
  | zero => exact ⟨0, rfl⟩
  | succ d ih =>
    obtain ⟨j, hj⟩ := ih
    obtain ⟨j2, -, h2, -⟩ := phase G compat s d
    exact ⟨(j2 + 1) + j, by rw [iterate_add_apply, hj, h2]⟩

/-- One activation never decreases the phase bound. The `lim` component of `(Fd G c).2` is at least `c.2.lim`: a downward step and an upward step keep `lim`, and a step from an empty stack starts the next phase with `lim + 1`. -/
theorem lim_step (c : V × DSt) : c.2.lim ≤ (Fd G c).2.lim := by
  obtain ⟨x, st⟩ := c
  rw [Fd_def]
  unfold dstep
  split_ifs
  · exact le_rfl
  · cases st.stk with
    | nil => simp
    | cons r rest => exact le_rfl

/-- Monotonicity of `lim` along iterates of `Fd`. If `j ≤ j'`, then the `lim` component after `j` activations from `c` is at most the `lim` component after `j'` activations: the bound only stays the same or increases at each step, by `lim_step`. -/
theorem lim_mono (c : V × DSt) {j j' : ℕ} (h : j ≤ j') :
    ((Fd G)^[j] c).2.lim ≤ ((Fd G)^[j'] c).2.lim := by
  induction j', h using Nat.le_induction with
  | base => exact le_rfl
  | succ j' _ ih => exact ih.trans (by rw [iterate_succ_apply']; exact lim_step G _)

/-- The invariant of the states: the stack is at most `lim` long, its entries are ports. -/
def Good (D : ℕ) (S : DSt) : Prop := S.stk.length ≤ S.lim ∧ (∀ e ∈ S.stk, e < D) ∧ S.cur ≤ D

/-- One activation preserves the invariant `Good D`. If the state `c.2` has stack length at most `lim`, every stack entry below `D`, and `cur ≤ D`, then so does the state after one `Fd` activation: pushing a reverse port keeps the length bound (the stack was shorter than `lim`) and adds an entry below `D`; popping keeps the length bound and sets `cur` to one past a reverse port, hence at most `D`; and an empty-stack step resets `cur` to `0` with an empty stack and increases `lim`. -/
theorem good_step (c : V × DSt) (h : Good D c.2) : Good D (Fd G c).2 := by
  obtain ⟨x, st⟩ := c
  obtain ⟨h1, h2, h3⟩ := h
  rw [Fd_def]
  unfold dstep
  split_ifs with hc
  · refine ⟨by simp; omega, fun e he => ?_, Nat.zero_le _⟩
    simp only [List.mem_cons] at he
    rcases he with rfl | he
    · rw [rvAt_some G hc.2]; exact Fin.isLt _
    · exact h2 e he
  · cases hs : st.stk with
    | nil => exact ⟨by simp, by simp, Nat.zero_le _⟩
    | cons r rest =>
      simp only
      rw [hs] at h1 h2
      refine ⟨by simp at h1 ⊢; omega, fun e he => h2 e (List.mem_cons_of_mem _ he), ?_⟩
      unfold rvAt
      split_ifs with hr
      · exact Fin.isLt _
      · show 0 + 1 ≤ D
        have := h2 r (List.mem_cons_self ..); omega

/-- The invariant `Good D` is preserved by every iterate of `Fd`. If `Good D c.2` holds initially, then `Good D ((Fd G)^[j] c).2` holds for all `j`, by induction on `j` using `good_step`. -/
theorem good_iter (c : V × DSt) (h : Good D c.2) : ∀ j, Good D ((Fd G)^[j] c).2 := by
  intro j
  induction j with
  | zero => exact h
  | succ j ih => rw [iterate_succ_apply']; exact good_step G _ ih

/-- The initial state `ds0 = ⟨0, 0, []⟩` satisfies `Good D`: its empty stack has length `0 ≤ 0 = lim`, it has no entries to check, and its `cur` is `0 ≤ D`. -/
theorem good_ds0 : Good D ds0 := ⟨le_rfl, by simp [ds0], Nat.zero_le _⟩

include compat in
/-- The agent moves along the edges: its node is reachable from the start. -/
theorem reach_iter (s : V) (st : DSt) : ∀ j, H.Reachable s ((Fd G)^[j] (s, st)).1 := by
  intro j
  induction j with
  | zero => exact SimpleGraph.Reachable.refl _
  | succ j ih =>
    rw [iterate_succ_apply']
    generalize (Fd G)^[j] (s, st) = c at ih
    obtain ⟨x, t⟩ := c
    rw [Fd_def]
    generalize (dstep (G.degree x) (rvAt G x) t).1 = mv
    cases mv with
    | none => exact ih
    | some q =>
      show H.Reachable s (moveAt G x (some q))
      by_cases hq : q < G.degree x
      · rw [moveAt_some G hq]
        exact ih.trans (SimpleGraph.Adj.reachable ((compat _ _).2 ⟨_, hq, rfl⟩))
      · show H.Reachable s (if h : q < G.degree x then _ else x)
        rw [dif_neg hq]; exact ih

include compat in
/-- **Coverage at phase `R`.** -/
theorem cover (s : V) (R : ℕ) (hR : ∀ v, ∃ p : H.Walk s v, p.length ≤ R) :
    ∃ J, (∀ v, Vis G (s, ds0) J v) ∧ ((Fd G)^[J] (s, ds0)).2.lim = R ∧ (R = 0 → J = 0) := by
  by_cases hR0 : R = 0
  · subst hR0
    refine ⟨0, fun v => ⟨0, le_rfl, ?_⟩, rfl, fun _ => rfl⟩
    obtain ⟨p, hp⟩ := hR v
    have hl : p.length = 0 := by omega
    exact SimpleGraph.Walk.eq_of_length_eq_zero hl
  obtain ⟨j0, h0⟩ := run_phase G compat s R
  obtain ⟨j1, h1, -, hv⟩ := phase G compat s R
  refine ⟨j1 + j0, fun v => ?_, by rw [iterate_add_apply, h0, h1], fun h => absurd h hR0⟩
  obtain ⟨p, hp⟩ := hR v
  exact Vis_shift G h0 (hv v p hp)

end graph

end MobilityMatters.Survey.Exploration.IncDFS

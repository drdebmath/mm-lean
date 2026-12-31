module

public import MobilityMatters.Survey.Dispersion.CrashGridOriented.Walk

@[expose] public section

/-!
# The rule of the crash-tolerant dispersion on oriented grids, for one agent (hub task 6076)

`rule` is one stage (three rounds) of an agent with the registers `Rg`; `Ob` is what it reads.

| phase | what the agent does |
|---|---|
| 0, 1 | search for the boundary, walk to a corner and on to the next one: `N` is known |
| 2 | wait for the stage `TT N`; the smallest label at each corner becomes a post |
| 3 | post, at rest |
| 4, 5 | lap that records the key of each corner; way to the landmark, the corner of smallest key |
| 6 | lap that records the corners in use, seen from the landmark; then the rank is read |
| 7, 8, 9 | target on the boundary: walk there; else walk to its column, test the table `j`, go home |
| 10, 11 | last walk with the accepted table; done |

This part follows one agent that does not crash, given what it reads (`Run`).

| Source | Lean name | Status |
|---|---|---|
| none (own algorithm): the program | `rule`, `mstep` | DEFINED |
| none (own lemma): the side is measured within `TT N` stages | `phaseA` | PROVED |
| none (own lemma): one test accepts the table iff it is right on the column | `slot` | PROVED |
| none (own lemma): the agent rests on its target within `UU N` stages | `to_target` | PROVED |
| none (own lemma): the tour ends at the landmark within `WW N + 1` stages | `tour` | PROVED |

Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace MobilityMatters.Survey.Dispersion.CrashGridWalk

section

/-! ## The program, one stage at a time -/

/-- The registers of an agent (the micro-step registers are in `Wd`). -/
structure Rg where
  ph : ℕ
  x : ℕ
  N : ℕ
  c : ℕ
  fl : ℕ
  ky : ℕ
  rk : ℕ
  j : ℕ
  q : ℕ
  k0 : ℕ
  k1 : ℕ
  k2 : ℕ
  k3 : ℕ

/-- What an agent reads off the co-located agents. -/
structure Ob where
  key : ℕ
  lm : ℕ → Prop
  mn : Prop
  rk : ℕ

/-- The action of a stage. -/
inductive Ac where
  | stay
  | go (p : ℕ)
  | pr (b : Bool)

/-- Search bound. -/
noncomputable def RR (N : ℕ) : ℕ := 4 * nT * (N + 1)
/-- The common round (in stages) of the choice of the posts. -/
noncomputable def TT (N : ℕ) : ℕ := RR N + 2 * N + 3
/-- The length of the way home. -/
noncomputable def HH (N : ℕ) : ℕ := RR N + 4 * N

/-- The smaller of two keys, `0` meaning no key. -/
def mk2 (a b : ℕ) : ℕ := if a = 0 then b else if b = 0 then a else min a b

/-- The corners in use, in lap order. -/
def Occ (N k0 k1 k2 k3 : ℕ) (p : ℕ × ℕ) : Prop :=
  (p = (0, 0) ∧ k0 ≠ 0) ∨ (p = (N, 0) ∧ k1 ≠ 0) ∨ (p = (N, N) ∧ k2 ≠ 0) ∨ (p = (0, N) ∧ k3 ≠ 0)

open Classical in
/-- The free places. -/
noncomputable def Fr (N k0 k1 k2 k3 : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range (N + 1) ×ˢ Finset.range (N + 1)).filter fun p => ¬ Occ N k0 k1 k2 k3 p

/-- The target of an agent, from its rank and the free places. -/
noncomputable def tgt (M : Rg) : ℕ × ℕ := (Fr M.N M.k0 M.k1 M.k2 M.k3).toList.getD M.rk (0, 0)

/-- Interior places. -/
def Inn (N : ℕ) (t : ℕ × ℕ) : Prop := 0 < t.1 ∧ t.1 < N ∧ 0 < t.2 ∧ t.2 < N
/-- The test for interior places is decidable. -/

instance (N : ℕ) (t : ℕ × ℕ) : Decidable (Inn N t) := by unfold Inn; infer_instance

/-- The place of a boundary point on the lap from `(0, 0)`. -/
def dl (N : ℕ) (t : ℕ × ℕ) : ℕ :=
  if t.2 = 0 ∧ t.1 < N then t.1 else if t.1 = N ∧ t.2 < N then N + t.2
  else if t.2 = N ∧ 0 < t.1 then 3 * N - t.1 else 4 * N - t.2

/-- Record the key of a corner. -/
def rcd (M : Rg) (k : ℕ) : Rg :=
  if M.x = 0 then { M with k0 := k } else if M.x = M.N then { M with k1 := k }
  else if M.x = 2 * M.N then { M with k2 := k } else if M.x = 3 * M.N then { M with k3 := k } else M

open Classical in
/-- One step of the way home. -/
noncomputable def hstep (deg r : ℕ) (M : Rg) (o : Ob) : Rg × Ac :=
  if deg = 4 then ({ M with x := M.x + 1 }, .go (app (dv M.x) M.q r))
  else if o.lm M.ky then ({ M with x := M.x + 1 }, .stay)
  else ({ M with x := M.x + 1, c := M.c + 1 }, .pr false)

/-- The verdict on the table `j`: the column ended on the opposite side, at the right place. -/
def ok (M : Rg) (a : ℕ) : Prop :=
  M.fl = 1 ∧ ((M.q = 1 ∧ M.c = a + M.N) ∨ (M.q = 0 ∧ M.c = 3 * M.N - a))
/-- The verdict is decidable. -/

instance (M : Rg) (a : ℕ) : Decidable (ok M a) := by unfold ok; infer_instance

/-- One step along the table `j`. -/
noncomputable def tstep (deg r : ℕ) (M : Rg) : Rg × Ac :=
  ({ M with x := M.x + 1 }, if deg = 4 then .go (app (tab M.j) M.q r) else .stay)

open Classical in
/-- **The rule** of a stage. -/
noncomputable def rule (deg r : ℕ) (M : Rg) (o : Ob) : Rg × Ac :=
  match M.ph with
  | 0 => if deg = 4 then ({ M with x := M.x + 1 }, .go (app (dv M.x) M.q r))
      else if deg = 3 then ({ M with x := M.x + 1 }, .pr false)
      else if deg = 2 then ({ M with ph := 1, c := 1, x := M.x + 1 }, .pr false)
      else ({ M with ph := 2, N := 0, x := M.x + 1 }, .stay)
  | 1 => if deg = 2 then ({ M with ph := 2, N := M.c, x := M.x + 1 }, .stay)
      else ({ M with c := M.c + 1, x := M.x + 1 }, .pr false)
  | 2 => if M.x < TT M.N then ({ M with x := M.x + 1 }, .stay)
      else if o.mn then ({ M with ph := 3 }, .stay)
      else ({ M with ph := 4, x := 0, q := 1 }, .stay)
  | 3 => (M, .stay)
  | 4 => if M.x < 4 * M.N then ({ rcd M o.key with x := M.x + 1 }, .pr false)
      else ({ M with
        ph := 5, x := 0, c := 0, ky := mk2 (mk2 M.k0 M.k1) (mk2 M.k2 M.k3) - 1 }, .stay)
  | 5 => if M.x < HH M.N then hstep deg r M o
      else ({ M with ph := 6, x := 0, q := 1 }, .stay)
  | 6 => if M.x < 4 * M.N then ({ rcd M o.key with x := M.x + 1 }, .pr false)
      else ({ M with ph := 7, x := 0, q := 1, j := 0, rk := o.rk }, .stay)
  | 7 => if Inn M.N (tgt M) then
        if M.x < (tgt M).1 then ({ M with x := M.x + 1 }, .pr false)
        else ({ M with ph := 8, x := 0 }, .pr true)
      else if M.x < dl M.N (tgt M) then ({ M with x := M.x + 1 }, .pr false)
      else ({ M with ph := 11 }, .stay)
  | 8 => if M.x < M.N - 1 then tstep deg r M
      else ({ M with ph := 9, x := 0, c := 0, fl := if deg = 4 then 0 else 1 }, .stay)
  | 9 => if M.x < HH M.N then hstep deg r M o
      else if ok M (tgt M).1 then ({ M with ph := 10, x := 0, q := 1 }, .stay)
      else ({ M with ph := if M.j + 1 < nT then 7 else 11, x := 0, q := 1, j := M.j + 1 }, .stay)
  | 10 => if M.x < (tgt M).1 then ({ M with x := M.x + 1 }, .pr false)
      else if M.x = (tgt M).1 then ({ M with x := M.x + 1 }, .pr true)
      else if M.x < (tgt M).1 + (tgt M).2 then tstep deg r M
      else ({ M with ph := 11 }, .stay)
  | _ => (M, .stay)

variable {V : Type*}

/-- The effect of an action. -/
def exec (G : NG V) (v : V) : Rg × Ac → V × Rg
  | (M, .stay) => (v, M)
  | (M, .go p) => ((go G p (v, M.q)).1, { M with q := (go G p (v, M.q)).2 })
  | (M, .pr b) => ((pr G b (v, M.q)).1, { M with q := (pr G b (v, M.q)).2 })

/-- **One stage** of an agent. -/
noncomputable def mstep (G : NG V) (o : Ob) (s : V × Rg) : V × Rg :=
  exec G s.1 (rule (G.deg s.1) (G.rv s.1 s.2.q) s.2 o)

/-- The registers before the first round. -/
def Rg0 : Rg := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

/-- A run of one agent, given what it reads. -/
def Run (G : NG V) (E : ℕ → Ob) (st : ℕ → V × Rg) : Prop :=
  ∀ s, st (s + 1) = mstep G (E s) (st s)

/-- The node and the entry port of a state. -/
abbrev zz (s : V × Rg) : V × ℕ := (s.1, s.2.q)

end

section

variable {V : Type*} {G : NG V} {N : ℕ} {F : Tab} {φ : V → ℕ × ℕ} {E : ℕ → Ob} {st : ℕ → V × Rg}

/-! ## The stages, case by case -/

/-- Phase 0 at an interior node: a step of the search. -/
theorem ms0_4 {o : Ob} {s : V × Rg} (h : s.2.ph = 0) (hd : G.deg s.1 = 4) :
    mstep G o s = ((gF G (dv s.2.x) (zz s)).1,
      { s.2 with x := s.2.x + 1, q := (gF G (dv s.2.x) (zz s)).2 }) := by
  simp [mstep, rule, h, hd, exec, gF, go]

/-- Phase 0 at a side node: a step of the boundary walk. -/
theorem ms0_3 {o : Ob} {s : V × Rg} (h : s.2.ph = 0) (hd : G.deg s.1 = 3) :
    mstep G o s = ((pr G false (zz s)).1,
      { s.2 with x := s.2.x + 1, q := (pr G false (zz s)).2 }) := by
  simp [mstep, rule, h, hd, exec]

/-- Phase 0 at a corner: the measurement of the side starts. -/
theorem ms0_2 {o : Ob} {s : V × Rg} (h : s.2.ph = 0) (hd : G.deg s.1 = 2) :
    mstep G o s = ((pr G false (zz s)).1,
      { s.2 with ph := 1, c := 1, x := s.2.x + 1, q := (pr G false (zz s)).2 }) := by
  simp [mstep, rule, h, hd, exec]

/-- Phase 1 at a corner: the side is measured. -/
theorem ms1_2 {o : Ob} {s : V × Rg} (h : s.2.ph = 1) (hd : G.deg s.1 = 2) :
    mstep G o s = (s.1, { s.2 with ph := 2, N := s.2.c, x := s.2.x + 1 }) := by
  simp [mstep, rule, h, hd, exec]

/-- Phase 1 on a side: the measurement goes on. -/
theorem ms1_3 {o : Ob} {s : V × Rg} (h : s.2.ph = 1) (hd : G.deg s.1 ≠ 2) :
    mstep G o s = ((pr G false (zz s)).1,
      { s.2 with c := s.2.c + 1, x := s.2.x + 1, q := (pr G false (zz s)).2 }) := by
  simp [mstep, rule, h, hd, exec]

/-! ## Phase A: the side of the grid is measured -/

/-- The inner nodes of a side have degree three. -/
theorem side_deg (h : Chart G N F φ) {x : ℕ} {z : V × ℕ} (hz : Bd G φ x z) (h0 : 0 < x)
    (hx : x < N) : G.deg z.1 = 3 := by
  have := h.deg_eq z.1
  rw [hz.1] at this; rw [this]; simp only; split_ifs <;> omega

/-- The end of a side has degree two. -/
theorem corner_deg (h : Chart G N F φ) (hN : 1 ≤ N) {z : V × ℕ} (hz : Bd G φ N z) :
    G.deg z.1 = 2 := by
  have := h.deg_eq z.1
  rw [hz.1] at this; rw [this]; simp only; split_ifs <;> omega

/-- The agent is in phase A up to the step `s`. -/
def InA (st : ℕ → V × Rg) (s : ℕ) : Prop := ∀ s' ≤ s, (st s').2.ph ≤ 1

/-- Phase A goes on while the phase is at most one. -/
theorem InA.succ {s : ℕ} (h : InA st s) (h1 : (st (s + 1)).2.ph ≤ 1) : InA st (s + 1) := by
  intro s' hs'
  rcases Nat.lt_or_ge s' (s + 1) with h2 | h2
  · exact h s' (by omega)
  · obtain rfl : s' = s + 1 := by omega
    exact h1

/-- In phase A the clock counts the stages, the counter is at most the clock, and `N` is
zero. -/
theorem phA_inv (hr : Run G E st) (h0 : (st 0).2 = Rg0) {s : ℕ} (h : InA st s) :
    (st s).2.x = s ∧ (st s).2.c ≤ s ∧ (st s).2.N = 0 := by
  induction s with
  | zero => rw [h0]; exact ⟨rfl, le_rfl, rfl⟩
  | succ s ih =>
    obtain ⟨h1, h2, h3⟩ := ih fun s' hs' => h s' (by omega)
    have h4 := h s (by omega)
    have h5 := h (s + 1) le_rfl
    rw [hr s] at h5 ⊢
    rcases (by omega : (st s).2.ph = 0 ∨ (st s).2.ph = 1) with h6 | h6
    · by_cases d4 : G.deg (st s).1 = 4
      · rw [ms0_4 h6 d4]; exact ⟨by simp [h1], by simp; omega, h3⟩
      by_cases d3 : G.deg (st s).1 = 3
      · rw [ms0_3 h6 d3]; exact ⟨by simp [h1], by simp; omega, h3⟩
      by_cases d2 : G.deg (st s).1 = 2
      · rw [ms0_2 h6 d2]; exact ⟨by simp [h1], by simp, h3⟩
      · simp [mstep, rule, h6, d4, d3, d2, exec] at h5
    · by_cases d2 : G.deg (st s).1 = 2
      · rw [ms1_2 h6 d2] at h5; simp at h5
      · rw [ms1_3 h6 d2]; exact ⟨by simp [h1], by simp; omega, h3⟩

/-- From the second corner side on, the count is the side. -/
theorem phA_count (h : Chart G N F φ) (hN : 1 ≤ N) (hr : Run G E st) (d : ℕ) :
    ∀ {s r : ℕ}, r + d = N → 1 ≤ r → Bd G φ r (zz (st s)) → (st s).2.ph = 1 → (st s).2.c = r →
      InA st s → ∃ s1, s1 = s + d + 1 ∧ G.deg (st s1).1 = 2 ∧ (st s1).2.ph = 2 ∧
        (st s1).2.N = N ∧ InA st (s1 - 1) := by
  induction d with
  | zero =>
    intro s r hrd h1 hb hp hc hA
    obtain rfl : r = N := by omega
    have hd := corner_deg h hN hb
    refine ⟨s + 1, rfl, ?_, ?_, ?_, hA⟩ <;> rw [hr s, ms1_2 hp hd]
    · exact hd
    · exact hc
  | succ d ih =>
    intro s r hrd h1 hb hp hc hA
    have hd := side_deg h hb h1 (by omega)
    have e : st (s + 1) = _ := (hr s).trans (ms1_3 hp (by
      have : G.deg (st s).1 = 3 := hd
      omega))
    obtain ⟨s1, h2, h3⟩ := ih (s := s + 1) (r := r + 1) (by omega) (by omega)
      (by rw [e]; exact bd_step h hb (by omega)) (by rw [e]; exact hp)
      (by rw [e]; exact congrArg (· + 1) hc)
      (hA.succ (by rw [e]; exact hp.le))
    exact ⟨s1, by omega, h3⟩

/-- From a side to the first corner, then along one side. -/
theorem phA_first (h : Chart G N F φ) (hN : 1 ≤ N) (hr : Run G E st) (d : ℕ) :
    ∀ {s r : ℕ}, r + d = N → 1 ≤ r → Bd G φ r (zz (st s)) → (st s).2.ph = 0 →
      InA st s → ∃ s1, s1 = s + d + N + 1 ∧ G.deg (st s1).1 = 2 ∧ (st s1).2.ph = 2 ∧
        (st s1).2.N = N ∧ InA st (s1 - 1) := by
  induction d with
  | zero =>
    intro s r hrd h1 hb hp hA
    obtain rfl : r = N := by omega
    have hd := corner_deg h hN hb
    have e : st (s + 1) = _ := (hr s).trans (ms0_2 hp hd)
    obtain ⟨s1, h2, h3⟩ := phA_count h.trn hN hr (r - 1) (s := s + 1) (r := 1) (by omega) le_rfl
      (by rw [e]; exact bd_step h.trn (bd_turn hN hb) (by omega)) (by rw [e]) (by rw [e])
      (hA.succ (by rw [e]))
    exact ⟨s1, by omega, h3⟩
  | succ d ih =>
    intro s r hrd h1 hb hp hA
    have hd := side_deg h hb h1 (by omega)
    have e : st (s + 1) = _ := (hr s).trans (ms0_3 hp hd)
    obtain ⟨s1, h2, h3⟩ := ih (s := s + 1) (r := r + 1) (by omega) (by omega)
      (by rw [e]; exact bd_step h hb (by omega)) (by rw [e]; exact hp)
      (hA.succ (by rw [e]; exact hp.le.trans (by omega)))
    exact ⟨s1, by omega, h3⟩

/-- **Phase A** (`N ≥ 1`): within `R + 2 N + 1` stages the agent stands at a corner and
knows the side. -/
theorem phaseA (h : Chart G N F φ) (hN : 1 ≤ N) (hr : Run G E st) (h0 : (st 0).2 = Rg0) :
    ∃ s1, 0 < s1 ∧ s1 ≤ RR N + 2 * N + 1 ∧ G.deg (st s1).1 = 2 ∧ (st s1).2.ph = 2 ∧
      (st s1).2.N = N ∧ InA st (s1 - 1) := by
  have hpre : ∀ u, (∀ u' < u, G.deg (st u').1 = 4) → (∀ u' ≤ u, (st u').2.ph = 0) := by
    intro u
    induction u with
    | zero => intro _ u' hu'; obtain rfl : u' = 0 := by omega
              rw [h0]; rfl
    | succ u ih =>
      intro hu u' hu'
      have h1 := ih fun u' h => hu u' (by omega)
      rcases Nat.lt_or_ge u' (u + 1) with h2 | h2
      · exact h1 u' (by omega)
      · obtain rfl : u' = u + 1 := by omega
        rw [hr u, ms0_4 (h1 u le_rfl) (hu u (by omega))]; exact h1 u le_rfl
  have hA : ∀ u, (∀ u' < u, G.deg (st u').1 = 4) → InA st u := fun u hu u' hu' => by
    rw [hpre u hu u' hu']; omega
  have hex : ∃ u ≤ RR N, G.deg (st u).1 ≠ 4 := by
    refine search_hits h (z := fun u => zz (st u)) ?_ ?_
    · have hd := h.deg_eq (st 0).1
      have := h.le (st 0).1
      simp only [h0, Rg0]; rw [hd]; split_ifs <;> omega
    · intro u _ h4
      have hu : ∀ u' < u, G.deg (st u').1 = 4 := fun u' hu' => h4 u' (by omega)
      have hx := (phA_inv hr h0 (hA u hu)).1
      simp only [zz]
      rw [hr u, ms0_4 (hpre u hu u le_rfl) (h4 u le_rfl), hx]
  classical
  obtain ⟨u1, hu1, hd1⟩ := hex
  have hex' : ∃ u, G.deg (st u).1 ≠ 4 := ⟨u1, hd1⟩
  obtain ⟨u, hu⟩ : ∃ u, u = Nat.find hex' := ⟨_, rfl⟩
  have hle : u ≤ RR N := by rw [hu]; exact (Nat.find_min' hex' hd1).trans hu1
  have hd : G.deg (st u).1 ≠ 4 := by rw [hu]; exact Nat.find_spec hex'
  have hlt : ∀ u' < u, G.deg (st u').1 = 4 := fun u' h' => by
    rw [hu] at h'; exact not_not.1 (Nat.find_min hex' h')
  have hp := hpre u hlt u le_rfl
  obtain ⟨χ, hχ, j, -, x, hx, hv, hb⟩ := bd_start h hN (q := (st u).2.q) hd
  have hC : Chart G N F ((trn N)^[j] χ) := by
    rcases hχ with rfl | rfl; exacts [h.trnI j, h.swp.trnI j]
  have hdeg := hC.deg_eq (st u).1
  rw [hv] at hdeg
  simp only at hdeg
  rcases Nat.eq_zero_or_pos x with rfl | hx0
  · have hd2 : G.deg (st u).1 = 2 := by rw [hdeg]; split_ifs <;> omega
    have e : st (u + 1) = _ := (hr u).trans (ms0_2 hp hd2)
    obtain ⟨s1, h2, h3⟩ := phA_count hC hN hr (N - 1) (s := u + 1) (r := 1) (by omega) le_rfl
      (by rw [e]; exact hb) (by rw [e]) (by rw [e]) ((hA u hlt).succ (by rw [e]))
    exact ⟨s1, by omega, by omega, h3⟩
  · have hd3 : G.deg (st u).1 = 3 := by rw [hdeg]; split_ifs <;> omega
    have e : st (u + 1) = _ := (hr u).trans (ms0_3 hp hd3)
    obtain ⟨s1, h2, h3⟩ := phA_first hC hN hr (N - (x + 1)) (s := u + 1) (r := x + 1) (by omega)
      (by omega) (by rw [e]; exact hb) (by rw [e]; exact hp)
      ((hA u hlt).succ (by rw [e]; exact hp.le.trans (by omega)))
    exact ⟨s1, by omega, by omega, h3⟩

/-! ## The lap -/

/-- A corner with the two ports along the axes: port `0` along the first, port `1` along the
second. -/
theorem corner_chart (h : Chart G N F φ) (hN : 1 ≤ N) {v : V} (hd : G.deg v = 2) :
    ∃ χ, Chart G N F χ ∧ Bd G χ 0 (v, 1) := by
  obtain ⟨j, -, x, hx, hv⟩ := side_exists h hN (v := v) (by omega)
  have hψ := h.trnI j
  have hdeg := hψ.deg_eq v
  rw [hv, hd] at hdeg
  simp only at hdeg
  obtain rfl : x = 0 := by
    by_contra h0; split_ifs at hdeg <;> omega
  have hs := hψ.stp (v := v) (p := 1) (by omega)
  rcases hc : (trn N)^[j] φ (G.nb v 1) with ⟨a, b⟩
  rw [hv, hc] at hs
  unfold Stp at hs
  simp only at hs
  rcases (by omega : (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0)) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨_, hψ, hv, by simp [hd], hc⟩
  · exact ⟨_, hψ.swp, by simp [swp, hv], by simp [hd], by simp [swp, hc]⟩

@[simp] theorem rcd_q (M : Rg) (k : ℕ) : (rcd M k).q = M.q := by
  unfold rcd; split_ifs <;> rfl

/-- A step of a lap: record the key and walk on. -/
theorem ms_lap {o : Ob} {s : V × Rg} (h : s.2.ph = 4 ∨ s.2.ph = 6) (hx : s.2.x < 4 * s.2.N) :
    mstep G o s = ((pr G false (zz s)).1,
      { rcd s.2 o.key with x := s.2.x + 1, q := (pr G false (zz s)).2 }) := by
  rcases h with h | h <;> simp [mstep, rule, h, hx, exec]

/-- The registers during a lap started at the step `s`. -/
def lapRg (E : ℕ → Ob) (M : Rg) (s N i q : ℕ) : Rg :=
  { M with
    x := i, q := q
    k0 := if 0 < i then (E s).key else M.k0
    k1 := if N < i then (E (s + N)).key else M.k1
    k2 := if 2 * N < i then (E (s + 2 * N)).key else M.k2
    k3 := if 3 * N < i then (E (s + 3 * N)).key else M.k3 }

/-- The state after `i` steps of a lap. -/
theorem lap_run (hN : 1 ≤ N) (hr : Run G E st) {s : ℕ} (hp : (st s).2.ph = 4 ∨ (st s).2.ph = 6)
    (hx : (st s).2.x = 0) (hNN : (st s).2.N = N) : ∀ i ≤ 4 * N,
      st (s + i) = (((pr G false)^[i] (zz (st s))).1,
        lapRg E (st s).2 s N i ((pr G false)^[i] (zz (st s))).2) := by
  intro i
  induction i with
  | zero =>
    intro _
    refine Prod.ext rfl ?_
    rcases hM : (st s).2 with ⟨⟩
    rw [hM] at hx
    simp only at hx
    subst hx
    simp [lapRg, zz, hM]
  | succ i ih =>
    intro hi
    have e := ih (by omega)
    rw [← Nat.add_assoc, hr (s + i), ms_lap (by rw [e]; exact hp)
      (by rw [e]; simp only [lapRg]; rw [hNN]; omega), Function.iterate_succ_apply']
    rw [e]
    refine Prod.ext rfl ?_
    simp only [rcd, lapRg, hNN, zz]
    by_cases h0 : i = 0
    · subst h0
      simp only [ite_true]
      congr 1 <;> split_ifs <;> first | rfl | omega
    by_cases h1 : i = N
    · subst h1
      simp only [h0, ite_true, ite_false]
      congr 1 <;> split_ifs <;> first | rfl | omega
    by_cases h2 : i = 2 * N
    · subst h2
      simp only [h0, h1, ite_true, ite_false]
      congr 1 <;> split_ifs <;> first | rfl | omega
    by_cases h3 : i = 3 * N
    · subst h3
      simp only [h0, h1, h2, ite_true, ite_false]
      congr 1 <;> split_ifs <;> first | rfl | omega
    · simp only [h0, h1, h2, h3, ite_false]
      congr 1 <;> split_ifs <;> first | rfl | omega

/-! ## The way home -/

/-- The way home at an interior node: a step of the search. -/
theorem ms_h4 {o : Ob} {s : V × Rg} (h : s.2.ph = 5 ∨ s.2.ph = 9) (hx : s.2.x < HH s.2.N)
    (hd : G.deg s.1 = 4) : mstep G o s = ((gF G (dv s.2.x) (zz s)).1,
      { s.2 with x := s.2.x + 1, q := (gF G (dv s.2.x) (zz s)).2 }) := by
  rcases h with h | h <;> simp [mstep, rule, h, hx, hd, exec, hstep, gF, go]

/-- The way home at the landmark: wait. -/
theorem ms_hs {o : Ob} {s : V × Rg} (h : s.2.ph = 5 ∨ s.2.ph = 9) (hx : s.2.x < HH s.2.N)
    (hd : G.deg s.1 ≠ 4) (hl : o.lm s.2.ky) :
    mstep G o s = (s.1, { s.2 with x := s.2.x + 1 }) := by
  rcases h with h | h <;> simp [mstep, rule, h, hx, hd, exec, hstep, hl]

/-- The way home on the boundary, away from the landmark: walk and count. -/
theorem ms_hp {o : Ob} {s : V × Rg} (h : s.2.ph = 5 ∨ s.2.ph = 9) (hx : s.2.x < HH s.2.N)
    (hd : G.deg s.1 ≠ 4) (hl : ¬ o.lm s.2.ky) :
    mstep G o s = ((pr G false (zz s)).1,
      { s.2 with x := s.2.x + 1, c := s.2.c + 1, q := (pr G false (zz s)).2 }) := by
  rcases h with h | h <;> simp [mstep, rule, h, hx, hd, exec, hstep, hl]

/-- **The way home**: after `H` stages the agent stands on the landmark `c`; if it
started on the boundary, its count and its entry port tell where. -/
theorem home_run (h : Chart G N F φ) (hN : 1 ≤ N) (hr : Run G E st) {s : ℕ} {c : V}
    (hc : φ c = (0, 0)) (hp : (st s).2.ph = 5 ∨ (st s).2.ph = 9) (hx : (st s).2.x = 0)
    (hc0 : (st s).2.c = 0) (hNN : (st s).2.N = N) (hq : (st s).2.q < G.deg (st s).1)
    (hlm : ∀ i, (E (s + i)).lm (st s).2.ky ↔ (st (s + i)).1 = c) :
    ∃ q' c', st (s + HH N) = (c, { (st s).2 with x := HH N, c := c', q := q' }) ∧
      ((st s).1 = c → c' = 0) ∧
      (G.deg (st s).1 ≠ 4 → (st s).1 ≠ c → q' < G.deg c ∧
        ∃ χ, (χ = φ ∨ χ = swp φ) ∧ χ (G.nb c q') = (0, 1) ∧
        ∃ i, 0 < i ∧ i < 4 * N ∧ χ (st s).1 = bpos N i ∧ c' = 4 * N - i) := by
  set M := (st s).2 with hM
  have hdc : G.deg c ≠ 4 := by
    have := h.deg_eq c
    rw [hc] at this; rw [this]; simp only; split_ifs <;> omega
  -- the search
  have hpre : ∀ u ≤ HH N, (∀ u' < u, G.deg (st (s + u')).1 = 4) →
      (st (s + u)).2 = { M with x := u, q := (st (s + u)).2.q } := by
    intro u
    induction u with
    | zero =>
      intro _ _
      rcases hM' : (st s).2 with ⟨⟩
      rw [hM, hM'] at hx; simp only at hx; subst hx
      simp [hM, hM']
    | succ u ih =>
      intro hu h4
      have e := ih (by omega) fun u' h => h4 u' (by omega)
      rw [← Nat.add_assoc, hr (s + u), ms_h4 (by rw [e]; exact hp)
        (by rw [e]; simp only [hNN]; omega) (h4 u (by omega))]
      simp only
      rw [e]
  have hRH : RR N ≤ HH N := Nat.le_add_right _ _
  have hex : ∃ u ≤ RR N, G.deg (st (s + u)).1 ≠ 4 := by
    refine search_hits h (z := fun u => zz (st (s + u))) hq ?_
    intro u hu h4
    have hu' : u < RR N := hu
    have e := hpre u (by omega) fun u' h' => h4 u' (by omega)
    have := hr (s + u)
    rw [ms_h4 (by rw [e]; exact hp) (by rw [e]; simp only [hNN]; omega) (h4 u le_rfl)] at this
    simp only [zz, ← Nat.add_assoc]
    rw [this]
    have hxu : (st (s + u)).2.x = u := by rw [e]
    rw [hxu]
  classical
  obtain ⟨u1, hu1, hd1⟩ := hex
  have hex' : ∃ u, G.deg (st (s + u)).1 ≠ 4 := ⟨u1, hd1⟩
  obtain ⟨u, hu⟩ : ∃ u, u = Nat.find hex' := ⟨_, rfl⟩
  have hle : u ≤ RR N := by rw [hu]; exact (Nat.find_min' hex' hd1).trans hu1
  have hd : G.deg (st (s + u)).1 ≠ 4 := by rw [hu]; exact Nat.find_spec hex'
  have hlt : ∀ u' < u, G.deg (st (s + u')).1 = 4 := fun u' h' => by
    rw [hu] at h'; exact not_not.1 (Nat.find_min hex' h')
  have hu0 : G.deg (st s).1 ≠ 4 → u = 0 := by
    intro h4; by_contra h5
    exact h4 (hlt 0 (by omega))
  have e0 := hpre u (by omega) hlt
  -- standing on the landmark
  have hstay : ∀ w c' q', w ≤ HH N → st (s + w) = (c, { M with x := w, c := c', q := q' }) →
      st (s + HH N) = (c, { M with x := HH N, c := c', q := q' }) := by
    intro w c' q' hw e
    obtain ⟨d, hd'⟩ : ∃ d, HH N = w + d := ⟨HH N - w, by omega⟩
    have : ∀ d', w + d' ≤ HH N →
        st (s + (w + d')) = (c, { M with x := w + d', c := c', q := q' }) := by
      intro d'
      induction d' with
      | zero => intro _; exact e
      | succ d' ih =>
        intro h1
        have e1 := ih (by omega)
        have h2 := (hlm (w + d')).2 (by rw [e1])
        have := hr (s + (w + d'))
        rw [ms_hs (by rw [e1]; exact hp) (by rw [e1]; simp only [hNN]; omega)
          (by rw [e1]; exact hdc) (by rw [e1]; exact h2)] at this
        rw [← Nat.add_assoc w, ← Nat.add_assoc s, this, e1]
    have := this d (by omega)
    rwa [← hd'] at this
  by_cases hcu : (st (s + u)).1 = c
  · refine ⟨_, 0, hstay u 0 (st (s + u)).2.q (by omega) ?_, fun _ => rfl, ?_⟩
    · refine Prod.ext hcu ?_
      rw [← hc0]; exact e0
    · intro h4 h5
      rw [hu0 h4] at hcu; exact absurd hcu h5
  · obtain ⟨χ, hχ, i, hi0, hi, hpos, hway, hend, hB⟩ :=
      home h hN (z := zz (st (s + u))) hd hc hcu
    have hprobe : ∀ l ≤ 4 * N - i, st (s + (u + l)) =
        (((pr G false)^[l] (zz (st (s + u)))).1,
          { M with x := u + l, c := l, q := ((pr G false)^[l] (zz (st (s + u)))).2 }) := by
      intro l
      induction l with
      | zero =>
        intro _
        refine Prod.ext rfl ?_
        simp only [Function.iterate_zero, id, Nat.add_zero, zz]
        rw [← hc0]; exact e0
      | succ l ih =>
        intro hl
        have e1 := ih (by omega)
        have hw := hway l (by omega)
        have h2 := mt (hlm (u + l)).1 (by rw [e1]; exact hw.1)
        have := hr (s + (u + l))
        rw [ms_hp (by rw [e1]; exact hp) (by rw [e1]; simp only [hNN]; unfold HH; omega)
          (by rw [e1]; exact hw.2) (by rw [e1]; exact h2)] at this
        rw [← Nat.add_assoc u, ← Nat.add_assoc s, this, Function.iterate_succ_apply', e1]
    have e2 := hprobe _ le_rfl
    rw [hend] at e2
    refine ⟨_, _, hstay _ _ _ (by unfold HH; omega) e2, ?_, ?_⟩
    · intro h1
      exfalso
      have h3 := hu0 (by rw [h1]; exact hdc)
      rw [h3] at hcu; exact hcu h1
    · intro h4 _
      have h3 := hu0 h4
      have h5 := hB.2.1
      have h6 := hB.2.2
      rw [hend] at h5 h6
      refine ⟨h5, χ, hχ, by simpa using h6, i, hi0, hi, ?_, rfl⟩
      rw [h3] at hpos; exact hpos

end

section

variable {V : Type*} {G : NG V} {N : ℕ} {F : Tab} {φ : V → ℕ × ℕ} {E : ℕ → Ob} {st : ℕ → V × Rg}

/-! ## The walk to the target -/

/-- The walk along the first side to the column of the target. -/
theorem ms_w {o : Ob} {s : V × Rg} (h : s.2.ph = 7 ∧ Inn s.2.N (tgt s.2) ∨ s.2.ph = 10)
    (hx : s.2.x < (tgt s.2).1) : mstep G o s = ((pr G false (zz s)).1,
      { s.2 with x := s.2.x + 1, q := (pr G false (zz s)).2 }) := by
  rcases h with ⟨h, hi⟩ | h
  · simp [mstep, rule, h, hx, hi, exec]
  · simp [mstep, rule, h, hx, exec]

/-- The step from the first side into the column, for a test. -/
theorem ms7_in {o : Ob} {s : V × Rg} (h : s.2.ph = 7) (hi : Inn s.2.N (tgt s.2))
    (hx : s.2.x = (tgt s.2).1) : mstep G o s = ((pr G true (zz s)).1,
      { s.2 with ph := 8, x := 0, q := (pr G true (zz s)).2 }) := by
  simp [mstep, rule, h, hx, hi, exec]

/-- The step from the first side into the column, on the last walk. -/
theorem ms10_in {o : Ob} {s : V × Rg} (h : s.2.ph = 10)
    (hx : s.2.x = (tgt s.2).1) : mstep G o s = ((pr G true (zz s)).1,
      { s.2 with x := s.2.x + 1, q := (pr G true (zz s)).2 }) := by
  simp [mstep, rule, h, hx, exec]

/-- A step along the column with the table `j`. -/
theorem ms_t {o : Ob} {s : V × Rg} (h : s.2.ph = 8 ∧ s.2.x < s.2.N - 1 ∨
    s.2.ph = 10 ∧ (tgt s.2).1 < s.2.x ∧ s.2.x < (tgt s.2).1 + (tgt s.2).2) :
    mstep G o s = ((gF G (tab s.2.j) (zz s)).1,
      { s.2 with x := s.2.x + 1, q := (gF G (tab s.2.j) (zz s)).2 }) := by
  rcases h with ⟨h, hx⟩ | ⟨h, hx, hy⟩
  · by_cases h4 : G.deg s.1 = 4 <;> simp [mstep, rule, h, hx, exec, tstep, gF, h4, go]
  · have h1 : ¬ s.2.x < (tgt s.2).1 := by omega
    have h2 : ¬ s.2.x = (tgt s.2).1 := by omega
    by_cases h4 : G.deg s.1 = 4 <;> simp [mstep, rule, h, h1, h2, hy, exec, tstep, gF, h4, go]

/-- Back at the landmark, the table is accepted. -/
theorem ms9_ok {o : Ob} {s : V × Rg} (h : s.2.ph = 9) (hx : s.2.x = HH s.2.N)
    (hk : ok s.2 (tgt s.2).1) :
    mstep G o s = (s.1, { s.2 with ph := 10, x := 0, q := 1 }) := by
  simp [mstep, rule, h, hx, exec, hk]

/-- Back at the landmark, the table is rejected. -/
theorem ms9_no {o : Ob} {s : V × Rg} (h : s.2.ph = 9) (hx : s.2.x = HH s.2.N)
    (hk : ¬ ok s.2 (tgt s.2).1) : mstep G o s = (s.1, { s.2 with
      ph := if s.2.j + 1 < nT then 7 else 11, x := 0, q := 1, j := s.2.j + 1 }) := by
  simp [mstep, rule, h, hx, exec, hk]

/-- The state after the inward step of the column of the target. -/
def zA (G : NG V) (c : V) (a : ℕ) : V × ℕ := pr G true ((pr G false)^[a] (c, 1))

/-- The state after `i` steps of the walk to the column. -/
theorem walk_run (hr : Run G E st) {s : ℕ} {M : Rg} {c : V} (e0 : st s = (c, M))
    (h : M.ph = 7 ∧ Inn M.N (tgt M) ∨ M.ph = 10) (hx : M.x = 0) (hq : M.q = 1) :
    ∀ i ≤ (tgt M).1, st (s + i) = (((pr G false)^[i] (c, 1)).1,
      { M with x := i, q := ((pr G false)^[i] (c, 1)).2 }) := by
  intro i
  induction i with
  | zero =>
    intro _
    rcases M with ⟨⟩
    simp only at hx hq; subst hx; subst hq; exact e0
  | succ i ih =>
    intro hi
    have e := ih (by omega)
    rw [← Nat.add_assoc, hr (s + i), ms_w (by rw [e]; exact h) (by rw [e]; exact hi),
      Function.iterate_succ_apply', e]

/-- The state after `k` steps along the column. -/
theorem table_run (hr : Run G E st) {s : ℕ} {M : Rg} {v : V} (e0 : st s = (v, M)) (K : ℕ)
    (h : ∀ k < K, M.ph = 8 ∧ M.x + k < M.N - 1 ∨
      M.ph = 10 ∧ (tgt M).1 < M.x + k ∧ M.x + k < (tgt M).1 + (tgt M).2) :
    ∀ k ≤ K, st (s + k) = (((gF G (tab M.j))^[k] (v, M.q)).1,
      { M with x := M.x + k, q := ((gF G (tab M.j))^[k] (v, M.q)).2 }) := by
  intro k
  induction k with
  | zero => intro _; exact e0
  | succ k ih =>
    intro hk
    have e := ih (by omega)
    rw [← Nat.add_assoc, hr (s + k), ms_t (by rw [e]; exact h k (by omega)),
      Function.iterate_succ_apply', e]
    rfl

/-- The test of the table `j` on the column `a` is passed. -/
def Good (G : NG V) (φ : V → ℕ × ℕ) (N : ℕ) (c : V) (a j : ℕ) : Prop :=
  φ ((gF G (tab j))^[N - 1] (zA G c a)).1 = (a, N)

/-- The first node of the column `a` and its entry port. -/
theorem zA_spec (h : Chart G N F φ) {c : V} (hB : Bd G φ 0 (c, 1)) {a : ℕ} (h0 : 0 < a)
    (ha : a < N) : φ (zA G c a).1 = (a, 1) ∧ (zA G c a).2 < G.deg (zA G c a).1 ∧
      φ (G.nb (zA G c a).1 (zA G c a).2) = (a, 0) := by
  have := bd_iter h hB a (by omega)
  rw [Nat.zero_add] at this
  exact in_step h this h0 ha

/-- Repeated steps along a table keep the entry port valid. -/
theorem iter_valid {F' : Tab} {z : V × ℕ} (hz : z.2 < G.deg z.1) (k : ℕ) :
    ((gF G F')^[k] z).2 < G.deg ((gF G F')^[k] z).1 := by
  induction k with
  | zero => exact hz
  | succ k ih => rw [Function.iterate_succ_apply']; exact gF_valid ih

/-- The length of one test. -/
noncomputable def SL (N a : ℕ) : ℕ := a + N + HH N + 2

/-- **One test**: the agent is back at the landmark `c`, and it accepts the table exactly when
the column went straight to the opposite side. -/
theorem slot (h : Chart G N F φ) (hN : 1 ≤ N) (hr : Run G E st) {s : ℕ} {M : Rg} {c : V}
    (hB : Bd G φ 0 (c, 1)) (e0 : st s = (c, M)) (hp : M.ph = 7) (hx : M.x = 0) (hq : M.q = 1)
    (hNN : M.N = N) (hi : Inn N (tgt M))
    (hlm : ∀ i, (E (s + i)).lm M.ky ↔ (st (s + i)).1 = c) :
    ∃ f' c', (Good G φ N c (tgt M).1 M.j ∧ st (s + SL N (tgt M).1) =
        (c, { M with ph := 10, x := 0, q := 1, fl := f', c := c' })) ∨
      (¬ Good G φ N c (tgt M).1 M.j ∧ st (s + SL N (tgt M).1) =
        (c, { M with ph := if M.j + 1 < nT then 7 else 11, x := 0, q := 1, j := M.j + 1,
                     fl := f', c := c' })) := by
  obtain ⟨ha0, ha, hb0, hb⟩ := id hi
  have hi' : Inn M.N (tgt M) := by rw [hNN]; exact hi
  generalize hta : (tgt M).1 = a at *
  -- the walk along the side and the inward step
  have e1 := walk_run hr e0 (Or.inl ⟨hp, hi'⟩) hx hq a hta.ge
  have e2 := hr (s + a)
  rw [ms7_in (by rw [e1]; exact hp) (by rw [e1]; exact hi') (by rw [e1]; exact hta.symm), e1] at e2
  -- the column
  have hzA := zA_spec h hB ha0 ha
  have e3 := table_run hr e2 (N - 1) (fun k hk => Or.inl ⟨rfl, by simp only [hNN]; omega⟩)
    (N - 1) le_rfl
  obtain ⟨zB, hzB⟩ : ∃ zB, zB = (gF G (tab M.j))^[N - 1] (zA G c a) := ⟨_, rfl⟩
  have hvB : zB.2 < G.deg zB.1 := by rw [hzB]; exact iter_valid hzA.2.1 _
  have e3' : st (s + a + 1 + (N - 1)) = (zB.1, { M with ph := 8, x := N - 1, q := zB.2 }) := by
    rw [e3, hzB]; simp only [Nat.zero_add]; rfl
  have e4 : st (s + (a + N + 1)) = (zB.1,
      { M with ph := 9, x := 0, c := 0, q := zB.2, fl := if G.deg zB.1 = 4 then 0 else 1 }) := by
    have := hr (s + a + 1 + (N - 1))
    rw [e3'] at this
    rw [show s + (a + N + 1) = s + a + 1 + (N - 1) + 1 by omega, this]
    simp [mstep, rule, exec, hNN]
  -- the way home
  have hcc : φ c = (0, 0) := hB.1
  obtain ⟨q', c', e5, h0, hinfo⟩ := home_run h hN hr (s := s + (a + N + 1)) (c := c) hcc
    (by rw [e4]; exact Or.inr rfl) (by rw [e4]) (by rw [e4]) (by rw [e4]; exact hNN)
    (by rw [e4]; exact hvB) (fun i => by
      rw [Nat.add_assoc]
      have := hlm (a + N + 1 + i)
      rw [e4]; exact this)
  rw [e4] at e5 h0 hinfo
  simp only at e5 h0 hinfo
  have e6 := hr (s + (a + N + 1) + HH N)
  rw [e5] at e6
  have hidx : s + SL N a = s + (a + N + 1) + HH N + 1 := by unfold SL; omega
  -- the verdict
  have hq1 : ∀ χ, (χ = φ ∨ χ = swp φ) → q' < G.deg c → χ (G.nb c q') = (0, 1) →
      (χ = φ ∧ q' = 1) ∨ (χ = swp φ ∧ q' = 0) := by
    intro χ hχ hq' hχq
    have h1 : φ (G.nb c 1) = (0, 1) := by simpa using hB.2.2
    have h2 : 1 < G.deg c := hB.2.1
    rcases hχ with rfl | rfl
    · exact Or.inl ⟨rfl, G.inj c _ _ hq' h2 (h.inj (hχq.trans h1.symm))⟩
    · refine Or.inr ⟨rfl, ?_⟩
      have hd := h.deg_eq c
      rw [hcc] at hd
      simp only at hd
      have hd2 : G.deg c = 2 := by rw [hd]; split_ifs <;> omega
      by_contra h3
      obtain rfl : q' = 1 := by omega
      simp only [swp, h1, Prod.mk.injEq] at hχq
      omega
  have hiff : (G.deg zB.1 ≠ 4 ∧ ((q' = 1 ∧ c' = a + N) ∨ (q' = 0 ∧ c' = 3 * N - a))) ↔
      φ zB.1 = (a, N) := by
    constructor
    · rintro ⟨h4, hv⟩
      by_cases hzc : zB.1 = c
      · have := h0 hzc; omega
      · obtain ⟨hq', χ, hχ, hχq, i, hi0, hi4, hpos, hc'⟩ := hinfo h4 hzc
        rcases hq1 χ hχ hq' hχq with ⟨rfl, hq''⟩ | ⟨rfl, hq''⟩
        · have : i = 3 * N - a := by omega
          rw [hpos, this]; unfold bpos
          rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
          ext <;> simp only; omega
        · have : i = N + a := by omega
          rw [this] at hpos; unfold bpos at hpos
          rw [ite_eq_right (by omega), ite_eq_left (by omega)] at hpos
          simp only [swp, Prod.mk.injEq] at hpos
          ext <;> simp only <;> omega
    · intro hz
      have h4 : G.deg zB.1 ≠ 4 := by
        have := h.deg_eq zB.1
        rw [hz] at this; rw [this]; simp only; split_ifs <;> omega
      have hzc : zB.1 ≠ c := by
        intro h5; rw [h5, hcc] at hz; simp only [Prod.mk.injEq] at hz; omega
      refine ⟨h4, ?_⟩
      obtain ⟨hq', χ, hχ, hχq, i, hi0, hi4, hpos, hc'⟩ := hinfo h4 hzc
      rcases hq1 χ hχ hq' hχq with ⟨rfl, hq''⟩ | ⟨rfl, hq''⟩
      · left; refine ⟨hq'', ?_⟩
        rw [hz] at hpos; unfold bpos at hpos
        split_ifs at hpos <;> simp only [Prod.mk.injEq] at hpos <;> omega
      · right; refine ⟨hq'', ?_⟩
        simp only [swp, hz] at hpos; unfold bpos at hpos
        split_ifs at hpos <;> simp only [Prod.mk.injEq] at hpos <;> omega
  have hG : Good G φ N c a M.j ↔ φ zB.1 = (a, N) := by unfold Good; rw [hzB]
  refine ⟨if G.deg zB.1 = 4 then 0 else 1, c', ?_⟩
  rw [hidx, e6, hG]
  obtain ⟨MM, hMM⟩ : ∃ MM : Rg, MM = { M with
      ph := 9, x := HH N, c := c', q := q', fl := if G.deg zB.1 = 4 then 0 else 1 } := ⟨_, rfl⟩
  have hta' : (tgt MM).1 = a := by rw [hMM]; exact hta
  have hok : ok MM (tgt MM).1 ↔
      (G.deg zB.1 ≠ 4 ∧ ((q' = 1 ∧ c' = a + N) ∨ (q' = 0 ∧ c' = 3 * N - a))) := by
    rw [hta']
    unfold ok
    rw [hMM]
    simp only [hNN]
    by_cases h4 : G.deg zB.1 = 4 <;> simp [h4]
  have h9 : MM.ph = 9 := by rw [hMM]
  have hxM : MM.x = HH MM.N := by rw [hMM]; simp only [hNN]
  by_cases hz : φ zB.1 = (a, N)
  · left
    refine ⟨hz, ?_⟩
    have := ms9_ok (G := G) (o := E (s + (a + N + 1) + HH N)) (s := (c, MM)) h9 hxM
      (hok.2 (hiff.2 hz))
    rw [hMM] at this
    exact this
  · right
    refine ⟨hz, ?_⟩
    have := ms9_no (G := G) (o := E (s + (a + N + 1) + HH N)) (s := (c, MM)) h9 hxM
      (fun h5 => hz (hiff.1 (hok.1 h5)))
    rw [hMM] at this
    exact this

/-- **The last walk** with an accepted table ends on the target. -/
theorem last_walk (h : Chart G N F φ) (hr : Run G E st) {s : ℕ} {M : Rg} {c : V}
    (hB : Bd G φ 0 (c, 1)) (e0 : st s = (c, M)) (hp : M.ph = 10) (hx : M.x = 0) (hq : M.q = 1)
    (hi : Inn N (tgt M)) (hG : Good G φ N c (tgt M).1 M.j) :
    (st (s + ((tgt M).1 + (tgt M).2 + 1))).2.ph = 11 ∧
      φ (st (s + ((tgt M).1 + (tgt M).2 + 1))).1 = tgt M := by
  obtain ⟨ha0, ha, hb0, hb⟩ := id hi
  have e1 := walk_run hr e0 (Or.inr hp) hx hq (tgt M).1 le_rfl
  have e2 := hr (s + (tgt M).1)
  rw [ms10_in (by rw [e1]; exact hp) (by rw [e1]; rfl), e1] at e2
  have hzA := zA_spec h hB ha0 ha
  have e3 := table_run hr e2 ((tgt M).2 - 1) (fun k hk => Or.inr ⟨hp, by
    show (tgt M).1 < (tgt M).1 + 1 + k ∧ (tgt M).1 + 1 + k < (tgt M).1 + (tgt M).2
    omega⟩) ((tgt M).2 - 1) le_rfl
  have e4 := hr (s + (tgt M).1 + 1 + ((tgt M).2 - 1))
  rw [show s + ((tgt M).1 + (tgt M).2 + 1) = s + (tgt M).1 + 1 + ((tgt M).2 - 1) + 1 by omega, e4,
    e3]
  have hcol := column_back h (tab M.j) hzA.1 (K := N - 1) (a' := (tgt M).1)
    (by rw [hG]; ext <;> simp only; omega) ((tgt M).2 - 1) (by omega)
  have key : ∀ (v : V) (M' : Rg) (o : Ob), M'.ph = 10 → M'.x = (tgt M').1 + (tgt M').2 →
      0 < (tgt M').2 → (mstep G o (v, M')).2.ph = 11 ∧ (mstep G o (v, M')).1 = v := by
    intro v M' o h1 h2 h3
    have h4 : ¬ M'.x < (tgt M').1 := by omega
    have h5 : ¬ M'.x = (tgt M').1 := by omega
    have h6 : ¬ M'.x < (tgt M').1 + (tgt M').2 := by omega
    simp [mstep, rule, h1, h4, h5, h6, exec]
  obtain ⟨k1, k2⟩ := key ((gF G (tab M.j))^[(tgt M).2 - 1] (zA G c (tgt M).1)).1
    { M with
      x := (tgt M).1 + 1 + ((tgt M).2 - 1),
      q := ((gF G (tab M.j))^[(tgt M).2 - 1] (zA G c (tgt M).1)).2 }
    (E (s + (tgt M).1 + 1 + ((tgt M).2 - 1))) hp (by
      show (tgt M).1 + 1 + ((tgt M).2 - 1) = (tgt M).1 + (tgt M).2
      omega) hb0
  refine ⟨k1, ?_⟩
  refine (congrArg φ k2).trans (hcol.trans ?_)
  ext <;> simp only; omega

end

section

variable {V : Type*} {G : NG V} {N : ℕ} {F : Tab} {φ : V → ℕ × ℕ} {E : ℕ → Ob} {st : ℕ → V × Rg}

/-! ## The tests until a table is accepted, and the target -/

/-- An agent that is done keeps its state. -/
theorem done_stay (hr : Run G E st) {s : ℕ} (h : (st s).2.ph = 11) :
    ∀ d, st (s + d) = st s := by
  intro d
  induction d with
  | zero => rfl
  | succ d ih => rw [← Nat.add_assoc, hr (s + d), ih]; simp [mstep, rule, h, exec]

/-- The time of the tests. -/
noncomputable def UU (N : ℕ) : ℕ := nT * SL N N + 4 * N + 2

/-- The tests of the tables `M.j, …, j0` end with the agent on its interior target. -/
theorem tests (h : Chart G N F φ) (hN : 1 ≤ N) (hr : Run G E st) {c : V}
    (hB : Bd G φ 0 (c, 1)) {t : ℕ × ℕ} {ky : ℕ} (hi : Inn N t) (j0 : ℕ) (hj0 : j0 < nT)
    (hF : tab j0 = F) (d : ℕ) : ∀ {s : ℕ} {M : Rg}, st s = (c, M) → M.ph = 7 → M.x = 0 →
      M.q = 1 → M.N = N → tgt M = t → M.ky = ky → M.j ≤ j0 → j0 - M.j ≤ d →
      (∀ i, (E (s + i)).lm ky ↔ (st (s + i)).1 = c) →
      ∃ u ≤ (d + 1) * SL N t.1 + (t.1 + t.2 + 1),
        (st (s + u)).2.ph = 11 ∧ φ (st (s + u)).1 = t := by
  have hgood : Good G φ N c t.1 j0 := by
    obtain ⟨h1, h2, h3⟩ := zA_spec h hB hi.1 hi.2.1
    unfold Good
    rw [hF, column_true h hi.1 hi.2.1 h1 h2 h3 (N - 1) le_rfl]
    have := hi.1; have := hi.2.1
    ext <;> simp only; omega
  induction d with
  | zero =>
    intro s M e0 hp hx hq hNN ht hky hj hd hlm
    obtain rfl : M.j = j0 := by omega
    subst ht; subst hky
    obtain ⟨f', c', ⟨-, h2⟩ | ⟨h1, -⟩⟩ := slot h hN hr hB e0 hp hx hq hNN hi hlm
    · have := last_walk h hr hB h2 rfl rfl rfl hi hgood
      refine ⟨SL N (tgt M).1 + ((tgt M).1 + (tgt M).2 + 1), by omega, ?_⟩
      rw [← Nat.add_assoc]; exact this
    · exact absurd hgood h1
  | succ d ih =>
    intro s M e0 hp hx hq hNN ht hky hj hd hlm
    subst ht; subst hky
    obtain ⟨f', c', ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := slot h hN hr hB e0 hp hx hq hNN hi hlm
    · have := last_walk h hr hB h2 rfl rfl rfl hi h1
      refine ⟨SL N (tgt M).1 + ((tgt M).1 + (tgt M).2 + 1), ?_, ?_⟩
      · have : 1 * SL N (tgt M).1 ≤ (d + 1 + 1) * SL N (tgt M).1 :=
          Nat.mul_le_mul_right _ (by omega)
        omega
      · rw [← Nat.add_assoc]; exact this
    · have hne : M.j ≠ j0 := fun h3 => h1 (h3 ▸ hgood)
      rw [ite_eq_left (show M.j + 1 < nT by omega)] at h2
      obtain ⟨u, hu, h3⟩ := ih h2 rfl rfl rfl hNN rfl rfl (show M.j + 1 ≤ j0 by omega)
        (show j0 - (M.j + 1) ≤ d by omega) (fun i => by rw [Nat.add_assoc]; exact hlm _)
      refine ⟨SL N (tgt M).1 + u, ?_, ?_⟩
      · rw [Nat.succ_mul (d + 1)]; omega
      · rw [← Nat.add_assoc]; exact h3

/-- The walk along the boundary to a boundary target. -/
theorem ms7_b {o : Ob} {s : V × Rg} (h : s.2.ph = 7) (hi : ¬ Inn s.2.N (tgt s.2))
    (hx : s.2.x < dl s.2.N (tgt s.2)) : mstep G o s = ((pr G false (zz s)).1,
      { s.2 with x := s.2.x + 1, q := (pr G false (zz s)).2 }) := by
  simp [mstep, rule, h, hx, hi, exec]

/-- The arrival at a boundary target. -/
theorem ms7_e {o : Ob} {s : V × Rg} (h : s.2.ph = 7) (hi : ¬ Inn s.2.N (tgt s.2))
    (hx : s.2.x = dl s.2.N (tgt s.2)) : mstep G o s = (s.1, { s.2 with ph := 11 }) := by
  simp [mstep, rule, h, hx, hi, exec]

/-- `dl` is the place of a boundary point on the lap. -/
theorem dl_spec {t : ℕ × ℕ} (hN : 1 ≤ N) (h1 : t.1 ≤ N) (h2 : t.2 ≤ N) (hi : ¬ Inn N t) :
    dl N t < 4 * N ∧ bpos N (dl N t) = t := by
  obtain ⟨a, b⟩ := t
  unfold Inn at hi
  unfold dl bpos
  simp only [not_and_or, not_lt] at h1 h2 hi ⊢
  constructor
  · split_ifs <;> omega
  · split_ifs <;> simp only [Prod.mk.injEq, true_and] <;> omega

/-- **From the landmark to the target**: with its rank and the free places known, the agent ends
on its target. -/
theorem to_target (h : Chart G N F φ) (hN : 1 ≤ N) (hr : Run G E st) {c : V} {s : ℕ} {M : Rg}
    (hB : Bd G φ 0 (c, 1)) (e0 : st s = (c, M)) (hp : M.ph = 7) (hx : M.x = 0) (hq : M.q = 1)
    (hNN : M.N = N) (hj : M.j = 0) (h1 : (tgt M).1 ≤ N) (h2 : (tgt M).2 ≤ N)
    (hlm : ∀ i, (E (s + i)).lm M.ky ↔ (st (s + i)).1 = c) :
    ∀ d, UU N ≤ d → φ (st (s + d)).1 = tgt M ∧ (st (s + d)).2.ph = 11 := by
  have key : ∃ u ≤ UU N, (st (s + u)).2.ph = 11 ∧ φ (st (s + u)).1 = tgt M := by
    by_cases hi : Inn N (tgt M)
    · obtain ⟨j0, hj0, hF⟩ := tab_surj F
      have hF' : tab j0 = F := by simpa using hF 0
      obtain ⟨u, hu, h3⟩ := tests h hN hr hB hi j0 hj0 hF' (nT - 1) e0 hp hx hq hNN rfl rfl
        (by omega) (by omega) hlm
      refine ⟨u, hu.trans ?_, h3⟩
      have h4 : SL N (tgt M).1 ≤ SL N N := by unfold SL; omega
      have := Nat.mul_le_mul_left nT h4
      rw [Nat.sub_add_cancel nT_pos]
      unfold UU; omega
    · obtain ⟨h3, h4⟩ := dl_spec hN h1 h2 hi
      have hi2 : ¬ Inn M.N (tgt M) := by rw [hNN]; exact hi
      have hwalk : ∀ i ≤ dl N (tgt M), st (s + i) = (((pr G false)^[i] (c, 1)).1,
          { M with x := i, q := ((pr G false)^[i] (c, 1)).2 }) := by
        intro i
        induction i with
        | zero =>
          intro _
          rcases M with ⟨⟩
          simp only at hx hq; subst hx; subst hq; exact e0
        | succ i ih =>
          intro hi'
          have e := ih (by omega)
          rw [← Nat.add_assoc, hr (s + i), Function.iterate_succ_apply', ms7_b (by rw [e]; exact hp)
            (by rw [e]; exact hi2) (by rw [e]; show i < dl M.N (tgt M); rw [hNN]; exact hi'), e]
      have e := hwalk _ le_rfl
      refine ⟨dl N (tgt M) + 1, by unfold UU; omega, ?_⟩
      rw [← Nat.add_assoc, hr (s + dl N (tgt M)), ms7_e (by rw [e]; exact hp)
        (by rw [e]; exact hi2) (by rw [e]; show dl N (tgt M) = dl M.N (tgt M); rw [hNN]), e]
      exact ⟨rfl, by simp only; rw [lap_pos h hB h3, h4]⟩
  obtain ⟨u, hu, h3, h4⟩ := key
  intro d hd
  obtain ⟨e, rfl⟩ : ∃ e, d = u + e := ⟨d - u, by omega⟩
  rw [← Nat.add_assoc, done_stay hr h3 e]; exact ⟨h4, h3⟩

/-! ## From the choice of the posts to the rank -/

/-- The key of the corners: the smallest one, `0` for none. -/
def key4 (a b c d : ℕ) : ℕ := mk2 (mk2 a b) (mk2 c d)

/-- `key4` is the least of the keys that are not `0`. -/
theorem key4_spec {a b c d : ℕ} (h : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 ∨ d ≠ 0) :
    (key4 a b c d = a ∨ key4 a b c d = b ∨ key4 a b c d = c ∨ key4 a b c d = d) ∧
    key4 a b c d ≠ 0 ∧ (a ≠ 0 → key4 a b c d ≤ a) ∧ (b ≠ 0 → key4 a b c d ≤ b) ∧
    (c ≠ 0 → key4 a b c d ≤ c) ∧ (d ≠ 0 → key4 a b c d ≤ d) := by
  unfold key4 mk2; split_ifs <;> omega

/-- The corner of coordinates `p`. -/
theorem corner_iff (h : Chart G N F φ) (hN : 1 ≤ N) {v : V} : G.deg v = 2 ↔
    φ v = (0, 0) ∨ φ v = (N, 0) ∨ φ v = (N, N) ∨ φ v = (0, N) := by
  have h1 := h.deg_eq v
  have h2 := h.le v
  rcases hv : φ v with ⟨a, b⟩
  rw [hv] at h1 h2
  simp only at h1 h2
  rw [h1]
  simp only [Prod.mk.injEq]
  constructor
  · intro h3; split_ifs at h3 <;> omega
  · intro h3; split_ifs <;> omega

/-- The keys recorded in a lap from the corner `(0, 0)`: those of the four corners. -/
theorem lap_keys (h : Chart G N F φ) (hN : 1 ≤ N) (hr : Run G E st) {s : ℕ}
    (hp : (st s).2.ph = 4 ∨ (st s).2.ph = 6) (hx : (st s).2.x = 0) (hNN : (st s).2.N = N)
    (hB : Bd G φ 0 (zz (st s))) {κ : V → ℕ}
    (hκ : ∀ i, (E (s + i)).key = κ (st (s + i)).1) :
    ∃ q' c0 c1 c2 c3, φ c0 = (0, 0) ∧ φ c1 = (N, 0) ∧ φ c2 = (N, N) ∧ φ c3 = (0, N) ∧
      st (s + 4 * N) = ((st s).1, { (st s).2 with
        x := 4 * N, q := q', k0 := κ c0, k1 := κ c1, k2 := κ c2, k3 := κ c3 }) ∧
      q' < G.deg (st s).1 := by
  have hrun := lap_run hN hr hp hx hNN
  have hpos : ∀ i < 4 * N, φ (st (s + i)).1 = bpos N i := fun i hi => by
    rw [hrun i hi.le]; exact lap_pos h hB hi
  have hend := lap_end h hN hB
  have hc : ((pr G false)^[4 * N] (zz (st s))).1 = (st s).1 := h.inj (hend.1.trans hB.1.symm)
  refine ⟨((pr G false)^[4 * N] (zz (st s))).2, (st s).1, (st (s + N)).1, (st (s + 2 * N)).1,
    (st (s + 3 * N)).1, hB.1, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hpos N (by omega)]; unfold bpos; split_ifs <;> first | omega | (ext <;> simp only; omega)
  · rw [hpos _ (by omega)]; unfold bpos; split_ifs <;> first | omega | (ext <;> simp only; omega)
  · rw [hpos _ (by omega)]; unfold bpos; split_ifs <;> first | omega | (ext <;> simp only; omega)
  · rw [hrun _ le_rfl, hc]
    refine Prod.ext rfl ?_
    have k0 := hκ 0
    rw [Nat.add_zero] at k0
    simp only [lapRg]
    rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega),
      ite_eq_left (by omega), k0, hκ, hκ, hκ]
  · have := hend.2.1
    rw [hc] at this; exact this

/-- The time from the start of the tour to the rank. -/
noncomputable def WW (N : ℕ) : ℕ := 4 * N + 1 + HH N + 1 + 4 * N

/-- **The tour**: the agent ends at the landmark, the corner of smallest key, and knows the
corners in use. -/
theorem tour (h : Chart G N F φ) (hN : 1 ≤ N) (hr : Run G E st) {s : ℕ}
    (hp : (st s).2.ph = 4) (hx : (st s).2.x = 0) (hq : (st s).2.q = 1) (hNN : (st s).2.N = N)
    (hd : G.deg (st s).1 = 2) {κ : V → ℕ} (hκ : ∀ i, (E (s + i)).key = κ (st (s + i)).1)
    {c : V} (hc : G.deg c = 2) (hmin : ∀ v, G.deg v = 2 → κ v ≠ 0 → κ c ≤ κ v) (hc0 : κ c ≠ 0)
    (hlm' : ∀ i, (E (s + i)).lm (κ c - 1) ↔ (st (s + i)).1 = c)
    {χ : V → ℕ × ℕ} (hχ : Chart G N F χ) (hB : Bd G χ 0 (c, 1)) :
    ∃ M, st (s + WW N + 1) = (c, M) ∧ M.ph = 7 ∧ M.x = 0 ∧ M.q = 1 ∧ M.j = 0 ∧ M.N = N ∧
      M.ky = κ c - 1 ∧ M.rk = (E (s + WW N)).rk ∧ (st (s + WW N)).1 = c ∧
      (st (s + WW N)).2.ph = 6 ∧ ∃ c0 c1 c2 c3, χ c0 = (0, 0) ∧ χ c1 = (N, 0) ∧
        χ c2 = (N, N) ∧ χ c3 = (0, N) ∧
        M.k0 = κ c0 ∧ M.k1 = κ c1 ∧ M.k2 = κ c2 ∧ M.k3 = κ c3 := by
  -- the first lap
  obtain ⟨ψ, hψ, hB1⟩ := corner_chart h hN hd
  obtain ⟨q1, c0, c1, c2, c3, p0, p1, p2, p3, e1, hq1⟩ :=
    lap_keys hψ hN hr (Or.inl hp) hx hNN (by rw [zz, hq]; exact hB1) hκ
  have hdc : ∀ v, G.deg v = 2 ↔ v = c0 ∨ v = c1 ∨ v = c2 ∨ v = c3 := by
    intro v
    rw [corner_iff hψ hN, ← p0, ← p1, ← p2, ← p3]
    simp only [hψ.inj.eq_iff]
  have hky : key4 (κ c0) (κ c1) (κ c2) (κ c3) = κ c := by
    have hcc := (hdc c).1 hc
    have hne : κ c0 ≠ 0 ∨ κ c1 ≠ 0 ∨ κ c2 ≠ 0 ∨ κ c3 ≠ 0 := by
      rcases hcc with rfl | rfl | rfl | rfl <;> simp [hc0]
    obtain ⟨k1, k2, k3, k4, k5, k6⟩ := key4_spec hne
    have m0 := hmin c0 ((hdc _).2 (by simp))
    have m1 := hmin c1 ((hdc _).2 (by simp))
    have m2 := hmin c2 ((hdc _).2 (by simp))
    have m3 := hmin c3 ((hdc _).2 (by simp))
    apply le_antisymm
    · rcases hcc with e | e | e | e <;> rw [e] at hc0 ⊢
      exacts [k3 hc0, k4 hc0, k5 hc0, k6 hc0]
    · rcases k1 with e | e | e | e <;> rw [e] at k2 ⊢
      exacts [m0 k2, m1 k2, m2 k2, m3 k2]
  have e2 : st (s + (4 * N + 1)) = ((st s).1, { (st s).2 with
      ph := 5, x := 0, c := 0, q := q1, ky := κ c - 1,
      k0 := κ c0, k1 := κ c1, k2 := κ c2, k3 := κ c3 }) := by
    have := hr (s + 4 * N)
    rw [e1] at this
    rw [← Nat.add_assoc, this, ← hky]
    simp [mstep, rule, hp, hNN, exec, key4]
  -- the way home
  have hφc : χ c = (0, 0) := hB.1
  obtain ⟨q2, c', e3, -, -⟩ := home_run hχ hN hr (s := s + (4 * N + 1)) (c := c) hφc
    (by rw [e2]; exact Or.inl rfl) (by rw [e2]) (by rw [e2]) (by rw [e2]; exact hNN)
    (by rw [e2]; exact hq1) (fun i => by rw [Nat.add_assoc, e2]; exact hlm' _)
  rw [e2] at e3
  have e4 : st (s + (4 * N + 1 + HH N + 1)) = (c, { (st s).2 with
      ph := 6, x := 0, c := c', q := 1, ky := κ c - 1,
      k0 := κ c0, k1 := κ c1, k2 := κ c2, k3 := κ c3 }) := by
    have := hr (s + (4 * N + 1) + HH N)
    rw [e3] at this
    rw [show s + (4 * N + 1 + HH N + 1) = s + (4 * N + 1) + HH N + 1 by omega, this]
    simp [mstep, rule, hNN, exec]
  -- the second lap
  obtain ⟨q3, d0, d1, d2, d3, r0, r1, r2, r3, e5, -⟩ :=
    lap_keys hχ hN hr (s := s + (4 * N + 1 + HH N + 1)) (by rw [e4]; exact Or.inr rfl)
      (by rw [e4]) (by rw [e4]; exact hNN) (by rw [e4]; exact hB)
      (fun i => by rw [Nat.add_assoc]; exact hκ _)
  rw [e4] at e5
  have hW : s + (4 * N + 1 + HH N + 1) + 4 * N = s + WW N := by unfold WW; omega
  rw [hW] at e5
  have e6 := hr (s + WW N)
  rw [e5] at e6
  have e7 : st (s + WW N + 1) = (c, { (st s).2 with
      ph := 7, x := 0, c := c', q := 1, j := 0, ky := κ c - 1, rk := (E (s + WW N)).rk,
      k0 := κ d0, k1 := κ d1, k2 := κ d2, k3 := κ d3 }) := by
    rw [e6]; simp [mstep, rule, hNN, exec]
  exact ⟨_, e7, rfl, rfl, rfl, rfl, hNN, rfl, rfl, by rw [e5], by rw [e5], d0, d1, d2, d3,
    r0, r1, r2, r3, rfl, rfl, rfl, rfl⟩

end

end MobilityMatters.Survey.Dispersion.CrashGridWalk

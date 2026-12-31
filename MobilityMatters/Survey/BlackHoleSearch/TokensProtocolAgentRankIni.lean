module

public import MobilityMatters.Survey.BlackHoleSearch.TokensProtocolAgentRankDefs

@[expose] public section

/-!
# Lemma 6 (p. 40) per agent: Initialize and the cautious step R1

Source: Dobrev, Flocchini, Královič and Santoro, TCS 472 (2013) 28–45, Lemma 6 (p. 40).
Piece of hub #3293 (per-agent rank of the repaired interpreter, hub #3112).
One frame of group 2 (ini0, ini1, cs0, cs1, cs2) keeps `Inv`, does not raise `rankA`, lowers it at a port
take, and leaves neither `cs2` nor `vBack 0` on top after a control frame.

| Source | Lean name | Status |
|---|---|---|
| Lemma 6, p. 40 (Initialize and the cautious step R1) | `step1_good_ini` | PROVED |
-/

namespace MobilityMatters.Survey.BlackHoleSearch.TokensProtocolAgentRankIni
open MobilityMatters.Assemble.BlackHole
open TokensProtocolImplementation TokensProtocolAgentRankDefs

/-- A cautious-step frame `f` (a `cs0`, `cs1` or `cs2` frame, as `isCs f = true` means) is none of the other frame kinds: it is not core, mid, `bChk`, `B`, `ini1`, `ini0`, `r4fin` or a `scan` frame with `prog = false`, and it equals neither `Fr.mainLoop`, nor any `Fr.scan x h p`, `Fr.bChk j`, `Fr.ini1 x` or `Fr.exStart u l`, nor `Fr.ini0`. -/
theorem cs_facts {f : Fr} (h : isCs f = true) :
    isCore f = false ∧ isMid f = false ∧ isBChk f = false ∧ isB f = false ∧ isIni1 f = false ∧
    isIni0 f = false ∧ isR4fin f = false ∧ isScanF f = false ∧ f ≠ Fr.mainLoop ∧
    (∀ x h p, f ≠ Fr.scan x h p) ∧ (∀ j, f ≠ Fr.bChk j) ∧ (∀ x, f ≠ Fr.ini1 x) ∧
    (∀ u l, f ≠ Fr.exStart u l) ∧ f ≠ Fr.ini0 := by
  cases f <;> simp_all [isCs, isCore, isMid, isBChk, isB, isIni1, isIni0, isR4fin, isScanF]

/-- A frame `f` that is not top-only (`isTop f = false`) is not a cautious-step frame, not a cautious step of Initialize (`isCsT f = false`), and not `Fr.ini0`: the only top-only frames are the cautious-step frames, `vBack _` and `ini0`. -/
theorem top_facts {f : Fr} (h : isTop f = false) :
    isCs f = false ∧ isCsT f = false ∧ isIni0 f = false := by
  cases f <;> simp_all [isTop, isCs, isCsT, isIni0]

/-- The frame `f` at the head of a stack `s` (when `s.head? = some f`) occurs in `s`. -/
theorem head_mem {s : List Fr} {f : Fr} (h : s.head? = some f) : f ∈ s := by
  cases s <;> simp_all

/-- Replacing a cautious-step frame on top by `home` or by another cautious-step frame of the
same procedure keeps `Inv`. -/
theorem inv_swap (m m' : Mem) (fr g : Fr) (rest : List Fr) (hs : m.stk = fr :: rest)
    (hI : Inv m) (hfr : isCs fr = true)
    (hg : g = Fr.home ∨ (isCs g = true ∧ isCsT g = isCsT fr))
    (hst : m'.stk = g :: rest) (hmap : m'.map = m.map) (hex : m'.ex = m.ex)
    (hab : m'.abort = m.abort) : Inv m' := by
  obtain ⟨hI1, hI2, hI3, hI4, hI5, hI6, hI7, hI8, hI9, hI10, hI11, hI12, hI13⟩ := hI
  obtain ⟨F1, F2, F3, F4, F5, F6, F7, F8, F9, F10, F11, F12, F13, F14⟩ := cs_facts hfr
  have G : isCore g = false ∧ isMid g = false ∧ isBChk g = false ∧ isB g = false ∧
      isIni1 g = false ∧ isIni0 g = false ∧ isR4fin g = false ∧ isScanF g = false ∧
      g ≠ Fr.mainLoop ∧ (∀ x h p, g ≠ Fr.scan x h p) ∧ (∀ j, g ≠ Fr.bChk j) ∧
      (∀ x, g ≠ Fr.ini1 x) ∧ (∀ u l, g ≠ Fr.exStart u l) ∧ g ≠ Fr.ini0 ∧
      (isCsT g = true → isCsT fr = true) := by
    rcases hg with rfl | ⟨hc, ht⟩
    · simp [isCore, isMid, isBChk, isB, isIni1, isIni0, isR4fin, isScanF, isCsT]
    · obtain ⟨d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14⟩ := cs_facts hc
      exact ⟨d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14,
        fun h => by rw [← ht]; exact h⟩
  obtain ⟨G1, G2, G3, G4, G5, G6, G7, G8, G9, G10, G11, G12, G13, G14, G15⟩ := G
  have hin : ∀ f, f ∈ rest → f ∈ m.stk := fun f hf => by rw [hs]; exact List.mem_cons_of_mem _ hf
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hmap]; exact hI1
  · intro f hf
    rw [hst, List.tail_cons] at hf
    exact hI2 f (by rw [hs, List.tail_cons]; exact hf)
  · rw [hst]; rw [hs] at hI3
    rcases hg with rfl | ⟨hc, ht⟩
    · exact csOK_of_head _ (fun f hf => by
        simp only [List.head?_cons, Option.some.injEq] at hf; subst hf; rfl)
    · cases rest with
      | nil => simp [csOK, hfr] at hI3
      | cons c r' =>
        simp only [csOK] at hI3 ⊢
        intro _; rw [ht]; exact hI3 hfr
  · intro h
    rw [hex]
    rw [hst, List.any_cons, G4, Bool.false_or] at h
    exact hI4 (by rw [hs, List.any_cons]; simp [h])
  · intro x p hx
    rw [hmap]; rw [hst] at hx
    rcases List.mem_cons.mp hx with h | h
    · exact absurd h.symm (G10 x true p)
    · exact hI5 x p (hin _ h)
  · intro u l hx
    rw [hmap]; rw [hst] at hx
    rcases List.mem_cons.mp hx with h | h
    · exact absurd h.symm (G13 u l)
    · exact hI6 u l (hin _ h)
  · intro h
    rw [hmap, hex]
    apply hI7
    rw [hst] at h
    simp only [List.any_cons, G2, G3, Bool.false_or] at h
    rw [hs]
    simp only [List.any_cons, F2, F3, Bool.false_or]
    exact h
  · intro j hj
    rw [hex]; rw [hst] at hj
    rcases List.mem_cons.mp hj with h | h
    · exact absurd h.symm (G11 j)
    · exact hI8 j (hin _ h)
  · rw [hst, List.countP_cons]
    rw [hs, List.countP_cons] at hI9
    simp only [G1, F1] at hI9 ⊢
    simpa using hI9
  · intro ha
    rw [hab] at ha
    obtain ⟨A1, A2, A3⟩ := hI10 ha
    rw [hs] at A1 A2 A3
    rw [hst]
    refine ⟨?_, ?_, ?_⟩
    · intro j hj
      exfalso
      rcases List.mem_cons.mp hj with h | h
      · exact G11 j h.symm
      · have := A1 j (List.mem_cons_of_mem _ h)
        simp only [List.head?_cons, Option.some.injEq] at this
        exact F11 j this
    · intro x hx
      exfalso
      rcases List.mem_cons.mp hx with h | h
      · exact G12 x h.symm
      · have := A2 x (List.mem_cons_of_mem _ h)
        simp only [List.head?_cons, Option.some.injEq] at this
        exact F12 x this
    · intro f hf
      rcases List.mem_cons.mp hf with h | h
      · subst h
        refine ⟨G2, ?_, G6⟩
        cases hT : isCsT f
        · rfl
        · have := (A3 fr (by simp)).2.1
          rw [G15 hT] at this
          exact absurd this (by decide)
      · exact A3 f (List.mem_cons_of_mem _ h)
  · intro h
    exfalso
    rw [hst, List.any_cons, G7, Bool.false_or] at h
    have := hI11 (by rw [hs, List.any_cons]; simp [h])
    rw [hs, List.any_cons, hfr] at this
    simp at this
  · obtain ⟨J1, J2⟩ := hI12
    rw [hs] at J1 J2
    refine ⟨fun h0 => ?_, fun x hx => ?_⟩
    · exfalso
      rw [hst] at h0
      rcases List.mem_cons.mp h0 with h | h
      · exact G14 h.symm
      · have := J1 (List.mem_cons_of_mem _ h)
        simp only [List.cons.injEq] at this
        exact F14 this.1
    · rw [hst] at hx ⊢
      rcases List.mem_cons.mp hx with h | h
      · exact absurd h.symm (G12 x)
      · obtain ⟨pre, hpre, hpf⟩ := J2 x (List.mem_cons_of_mem _ h)
        cases pre with
        | nil =>
          simp only [List.nil_append, List.cons.injEq] at hpre
          exact absurd hpre.1 (F12 x)
        | cons p0 pre' =>
          simp only [List.cons_append, List.cons.injEq] at hpre
          obtain ⟨-, hr⟩ := hpre
          refine ⟨g :: pre', by rw [hr]; rfl, ?_⟩
          intro f hf
          rcases List.mem_cons.mp hf with h' | h'
          · subst h'; exact ⟨G5, G1⟩
          · exact hpf f (List.mem_cons_of_mem _ h')
  · obtain ⟨K1, K2⟩ := hI13
    rw [hs] at K1 K2
    refine ⟨fun x h hx => ?_, fun pre post hpp => ?_⟩
    · rw [hst] at hx ⊢
      rcases List.mem_cons.mp hx with h' | h'
      · exact absurd h'.symm (G10 x h false)
      · obtain ⟨Q1, Q2⟩ := K1 x h (List.mem_cons_of_mem _ h')
        refine ⟨fun f hf => ?_, ?_⟩
        · rcases List.mem_cons.mp hf with h'' | h''
          · subst h''; exact ⟨G1, G5⟩
          · exact Q1 f (List.mem_cons_of_mem _ h'')
        · rw [List.countP_cons] at Q2 ⊢
          simp only [G8, F8] at Q2 ⊢
          simpa using Q2
    · rw [hst] at hpp
      cases pre with
      | nil =>
        simp only [List.nil_append, List.cons.injEq] at hpp
        exact absurd hpp.1 G9
      | cons p0 pre' =>
        simp only [List.cons_append, List.cons.injEq] at hpp
        exact K2 (fr :: pre') post (by rw [hpp.2]; rfl)

/-- Popping a cautious-step frame keeps `Inv` (given the abort clause for the rest). -/
theorem inv_pop (m m' : Mem) (fr : Fr) (rest : List Fr) (hs : m.stk = fr :: rest)
    (hI : Inv m) (hfr : isCs fr = true) (hst : m'.stk = rest) (hmap : m'.map = m.map)
    (hex : m'.ex = m.ex) (hab : m'.abort = true → AbortOK rest) : Inv m' := by
  obtain ⟨hI1, hI2, hI3, hI4, hI5, hI6, hI7, hI8, hI9, hI10, hI11, hI12, hI13⟩ := hI
  obtain ⟨F1, F2, F3, F4, F5, F6, F7, F8, F9, F10, F11, F12, F13, F14⟩ := cs_facts hfr
  have hin : ∀ f, f ∈ rest → f ∈ m.stk := fun f hf => by rw [hs]; exact List.mem_cons_of_mem _ hf
  have hnt : ∀ f ∈ rest, isTop f = false := fun f hf => hI2 f (by rw [hs, List.tail_cons]; exact hf)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hmap]; exact hI1
  · intro f hf
    rw [hst] at hf
    exact hnt f (List.mem_of_mem_tail hf)
  · rw [hst]
    exact csOK_of_head _ (fun f hf => (top_facts (hnt f (head_mem hf))).1)
  · intro h
    rw [hex]; rw [hst] at h
    exact hI4 (by rw [hs, List.any_cons]; simp [h])
  · intro x p hx
    rw [hmap]; rw [hst] at hx
    exact hI5 x p (hin _ hx)
  · intro u l hx
    rw [hmap]; rw [hst] at hx
    exact hI6 u l (hin _ hx)
  · intro h
    rw [hmap, hex]
    apply hI7
    rw [hst] at h
    rw [hs]
    simp only [List.any_cons, F2, F3, Bool.false_or]
    exact h
  · intro j hj
    rw [hex]; rw [hst] at hj
    exact hI8 j (hin _ hj)
  · rw [hst]
    rw [hs, List.countP_cons] at hI9
    simp only [F1] at hI9
    simpa using hI9
  · rw [hst]; exact hab
  · intro _
    rw [hst]
    exact List.any_eq_false.mpr (fun f hf => by simp [(top_facts (hnt f hf)).1])
  · obtain ⟨J1, J2⟩ := hI12
    rw [hs] at J1 J2
    refine ⟨fun h0 => ?_, fun x hx => ?_⟩
    · exfalso
      rw [hst] at h0
      have := hnt _ h0
      simp [isTop] at this
    · rw [hst] at hx ⊢
      obtain ⟨pre, hpre, hpf⟩ := J2 x (List.mem_cons_of_mem _ hx)
      cases pre with
      | nil =>
        simp only [List.nil_append, List.cons.injEq] at hpre
        exact absurd hpre.1 (F12 x)
      | cons p0 pre' =>
        simp only [List.cons_append, List.cons.injEq] at hpre
        obtain ⟨-, hr⟩ := hpre
        exact ⟨pre', hr, fun f hf => hpf f (List.mem_cons_of_mem _ hf)⟩
  · obtain ⟨K1, K2⟩ := hI13
    rw [hs] at K1 K2
    refine ⟨fun x h hx => ?_, fun pre post hpp => ?_⟩
    · rw [hst] at hx ⊢
      obtain ⟨Q1, Q2⟩ := K1 x h (List.mem_cons_of_mem _ hx)
      refine ⟨fun f hf => Q1 f (List.mem_cons_of_mem _ hf), ?_⟩
      rw [List.countP_cons] at Q2
      simp only [F8] at Q2
      simpa using Q2
    · rw [hst] at hpp
      exact K2 (fr :: pre) post (by rw [hpp]; rfl)

/-- The consumer of a cautious step (Alg. 2 and Alg. 3: `ini1` for Initialize, `exStart` or `bChk`
for Explore). -/
theorem consumer (m : Mem) (fr : Fr) (rest : List Fr) (hs : m.stk = fr :: rest) (hI : Inv m)
    (hfr : isCs fr = true) :
    (isCsT fr = true ∧ ∃ y, rest = [Fr.ini1 y]) ∨
    (isCsT fr = false ∧ (∀ x, Fr.ini1 x ∉ rest) ∧
      ((∃ u l r', rest = Fr.exStart u l :: r' ∧ ∀ f ∈ r', isCore f = false) ∨
       (∃ j r', rest = Fr.bChk j :: r' ∧ ∀ f ∈ r', isCore f = false))) := by
  obtain ⟨-, -, hI3, -, -, -, -, -, hI9, -, -, hI12, -⟩ := hI
  have F1 := (cs_facts hfr).1
  rw [hs] at hI3 hI9 hI12
  cases rest with
  | nil => simp [csOK, hfr] at hI3
  | cons c r' =>
    simp only [csOK] at hI3
    have hc := hI3 hfr
    cases hT : isCsT fr
    · right
      have h2 := hc.2 hT
      have hcc : isCore c = true := by cases c <;> simp_all [isExStart, isBChk, isCore]
      have hr' : ∀ f ∈ r', isCore f = false := by
        intro f hf
        rw [List.countP_cons, List.countP_cons] at hI9
        simp only [F1, hcc, ↓reduceIte, Bool.false_eq_true] at hI9
        have h0 : r'.countP isCore = 0 := by omega
        have := List.countP_eq_zero.mp h0 f hf
        simpa using this
      have hno : ∀ x, Fr.ini1 x ∉ c :: r' := by
        intro x hx
        obtain ⟨pre, hpre, hpf⟩ := hI12.2 x (List.mem_cons_of_mem _ hx)
        have hcm : c ∈ pre ++ [Fr.ini1 x] := by rw [← hpre]; simp
        rcases List.mem_append.mp hcm with h | h
        · have := (hpf c h).2
          rw [hcc] at this
          exact absurd this (by decide)
        · simp at h
          subst h
          simp [isCore] at hcc
      refine ⟨rfl, hno, ?_⟩
      cases c <;> simp [isExStart, isBChk] at h2
      · exact Or.inl ⟨_, _, r', rfl, hr'⟩
      · exact Or.inr ⟨_, r', rfl, hr'⟩
    · left
      refine ⟨rfl, ?_⟩
      have h1 := hc.1 hT
      obtain ⟨y, rfl⟩ : ∃ y, c = Fr.ini1 y := by cases c <;> simp_all [isIni1]
      obtain ⟨pre, hpre, hpf⟩ := hI12.2 y (by simp)
      refine ⟨y, ?_⟩
      cases pre with
      | nil => simp at hpre
      | cons p0 pre' =>
        simp only [List.cons_append, List.cons.injEq] at hpre
        obtain ⟨-, hr⟩ := hpre
        cases pre' with
        | nil =>
          simp only [List.nil_append, List.cons.injEq] at hr
          rw [hr.2]
        | cons p1 pre'' =>
          simp only [List.cons_append, List.cons.injEq] at hr
          have := (hpf p1 (by simp)).1
          rw [← hr.1] at this
          simp [isIni1] at this

/-- Taking one identified port strictly lowers the epoch budget. If the map has `L < N` nodes and `nz` identified ports with `nz ≤ L * Δ` (at most `Δ` ports per node), then the epoch value after the take, `(cA N Δ - nz - 1) * cP N + (L - 1) * (L + 1)`, is strictly below the value before it, `(cA N Δ - nz) * cP N`: the `(L - 1) * (L + 1)` share of the running Explore call fits inside one `cP N = 1 + (N - 2) * N` block. -/
theorem epoch_take_lt (N Δ L nz : ℕ) (hL : L < N) (hnz : nz ≤ L * Δ) :
    (cA N Δ - nz - 1) * cP N + (L - 1) * (L + 1) < (cA N Δ - nz) * cP N := by
  have h1 : L * Δ ≤ (N - 1) * Δ := Nat.mul_le_mul_right _ (by omega)
  have h2 : (L - 1) * (L + 1) ≤ (N - 2) * N := Nat.mul_le_mul (by omega) (by omega)
  have hA : cA N Δ = (N - 1) * Δ + 1 := rfl
  have hP : cP N = 1 + (N - 2) * N := rfl
  obtain ⟨k, hk⟩ : ∃ k, cA N Δ - nz = k + 1 := ⟨cA N Δ - nz - 1, by omega⟩
  rw [hk, Nat.add_sub_cancel, Nat.add_mul, Nat.one_mul]
  omega

/-- When no `r4fin` frame is pending on `m.stk`, `rankA N Δ m` is the non-reset branch of `rankA`: the Initialize remainder `iniT m`, plus `cE N Δ` unless both storeroom flags `sr1` and `sr2` are set, plus the current `epoch N Δ m`. -/
theorem rankA_of (N Δ : ℕ) (m : Mem) (h : m.stk.any isR4fin = false) :
    rankA N Δ m = iniT m + (if (m.sr1 && m.sr2) = true then 0 else cE N Δ) + epoch N Δ m := by
  simp [rankA, h]

/-- When no core frame occurs on `m.stk`, the epoch is the full `(cA N Δ - nzc m.map) * cP N`, with `nzc m.map` the number of identified ports of the map, plus `1` when `m.abort` is set and no `ini1` frame is on the stack. -/
theorem epoch_none (N Δ : ℕ) (m : Mem) (h : m.stk.find? isCore = none) :
    epoch N Δ m = (cA N Δ - nzc m.map) * cP N +
      (if (m.abort && !(m.stk.any isIni1)) = true then 1 else 0) := by
  simp [epoch, h]

/-- When the first core frame on `m.stk` is `Fr.exStart u l` (an Explore call on port `(u, l)`), the epoch depends on the cautious step and the abort flag: with a cautious-step frame on the stack it is `(cA N Δ - nzc m.map) * cP N`, plus `1` if `m.abort`; with no cautious step but `m.abort` it is `(cA N Δ - nzc m.map) * cP N`; otherwise it is one `cP N` block lower, `(cA N Δ - nzc m.map - 1) * cP N`, plus the share `(m.map.length - 1) * (m.map.length + 1)` already spent in this call. -/
theorem epoch_ex (N Δ : ℕ) (m : Mem) (u l : ℕ) (h : m.stk.find? isCore = some (Fr.exStart u l)) :
    epoch N Δ m =
      if m.stk.any isCs then (cA N Δ - nzc m.map) * cP N + (if m.abort then 1 else 0)
      else if m.abort then (cA N Δ - nzc m.map) * cP N
      else (cA N Δ - nzc m.map - 1) * cP N + (m.map.length - 1) * (m.map.length + 1) := by
  simp [epoch, h]

/-- When the first core frame on `m.stk` is `Fr.bChk j` (a candidate test at step `j` of `β`), the epoch is `(cA N Δ - nzc m.map - 1) * cP N` plus one `(m.map.length + 1)` share for each remaining candidate in `m.ex.cands`, plus the remaining work `curW m (Fr.bChk j)`: the `m.ex.beta.length - j - 1` steps of `β` still to check, plus `1` if a cautious-step frame is on the stack and `1` if `m.abort`. -/
theorem epoch_bchk (N Δ : ℕ) (m : Mem) (j : ℕ) (h : m.stk.find? isCore = some (Fr.bChk j)) :
    epoch N Δ m = (cA N Δ - nzc m.map - 1) * cP N + m.ex.cands.length * (m.map.length + 1) +
      ((m.ex.beta.length - j - 1) + (if m.stk.any isCs then 1 else 0) +
        (if m.abort then 1 else 0)) := by
  simp [epoch, h, curW]

/-- Swapping cautious-step frames of the same procedure keeps the rank. -/
theorem rank_swap (N Δ : ℕ) (m m' : Mem) (fr g : Fr) (rest : List Fr) (hs : m.stk = fr :: rest)
    (hst : m'.stk = g :: rest) (hfr : isCs fr = true) (hg : isCs g = true)
    (hT : isCsT g = isCsT fr) (hmap : m'.map = m.map) (hab : m'.abort = m.abort)
    (hsr1 : m'.sr1 = m.sr1) (hsr2 : m'.sr2 = m.sr2) (hex : m'.ex = m.ex) :
    rankA N Δ m' = rankA N Δ m := by
  obtain ⟨c1, -, -, -, c5, c6, c7, -⟩ := cs_facts hfr
  obtain ⟨d1, -, -, -, d5, d6, d7, -⟩ := cs_facts hg
  have hW : ∀ f, curW m' f = curW m f := by
    intro f
    cases f <;> simp [curW, hst, hs, hmap, hab, hex, List.any_cons, hfr, hg]
  have hR : m'.stk.any isR4fin = m.stk.any isR4fin := by
    rw [hst, hs, List.any_cons, List.any_cons, c7, d7]
  have hI : iniT m' = iniT m := by
    simp only [iniT, hst, hs, hab, List.any_cons, c5, d5, c6, d6, hT]
  have hE : epoch N Δ m' = epoch N Δ m := by
    have hf : m'.stk.find? isCore = m.stk.find? isCore := by
      rw [hst, hs, List.find?_cons, List.find?_cons, c1, d1]
    have hc : m'.stk.any isCs = m.stk.any isCs := by
      rw [hst, hs, List.any_cons, List.any_cons, hfr, hg]
    have hi : m'.stk.any isIni1 = m.stk.any isIni1 := by
      rw [hst, hs, List.any_cons, List.any_cons, c5, d5]
    unfold epoch
    rw [hf, hc, hi, hmap, hab, hex]
    simp only [hW]
  simp only [rankA, hR, hI, hE, hab, hsr1, hsr2]

/-- A frame that is not core (`isCore f = false`) is neither mid nor a `bChk` frame: both `isMid` and `isBChk` frames are core frames. -/
theorem mid_of_core {f : Fr} (h : isCore f = false) : isMid f = false ∧ isBChk f = false := by
  cases f <;> simp_all [isCore, isMid, isBChk]

/-- `Inv` for a stack without Explore frames and with no abort flag. -/
theorem inv_mk (m : Mem) (hmp : ∀ nd ∈ m.map, nd.ports.length = nd.deg)
    (h2 : ∀ f ∈ m.stk.tail, isTop f = false) (h3 : csOK m.stk) (hB : m.stk.any isB = false)
    (hsc : ∀ x h p, Fr.scan x h p ∉ m.stk) (hcore : ∀ f ∈ m.stk, isCore f = false)
    (hab : m.abort = false) (hr4 : m.stk.any isR4fin = false) (hini : IniOK m.stk)
    (hpos : PosOK m.stk) : Inv m := by
  refine ⟨hmp, h2, h3, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hini, hpos⟩
  · intro h; rw [hB] at h; exact absurd h (by decide)
  · intro x p hx; exact absurd hx (hsc x true p)
  · intro u l hx; have := hcore _ hx; simp [isCore] at this
  · intro h
    have e1 : m.stk.any isMid = false :=
      List.any_eq_false.mpr (fun f hf => by simp [(mid_of_core (hcore f hf)).1])
    have e2 : m.stk.any isBChk = false :=
      List.any_eq_false.mpr (fun f hf => by simp [(mid_of_core (hcore f hf)).2])
    rw [e1, e2] at h; exact absurd h (by decide)
  · intro j hj; have := hcore _ hj; simp [isCore] at this
  · have : m.stk.countP isCore = 0 := List.countP_eq_zero.mpr (fun f hf => by simp [hcore f hf])
    omega
  · intro h; rw [hab] at h; exact absurd h (by decide)
  · intro h; rw [hr4] at h; exact absurd h (by decide)

/-- A stack `s` with no `Fr.scan x h false` frame and no `Fr.mainLoop` satisfies `PosOK`: the first clause of `PosOK` never applies, and no decomposition `s = pre ++ Fr.mainLoop :: post` exists. -/
theorem posOK_noMain (s : List Fr) (h1 : ∀ x h, Fr.scan x h false ∉ s) (h2 : Fr.mainLoop ∉ s) :
    PosOK s :=
  ⟨fun x h hx => absurd hx (h1 x h), fun pre post hpp => by
    exfalso; apply h2; rw [hpp]; simp⟩

/-- The waiting step of Initialize. Starting from `m` whose stack is exactly `[Fr.ini0]`, with no abort flag in `m` or `m1`, an empty stack in `m1`, the same storeroom flags `sr1`/`sr2` and the same number `nzc` of identified ports in `m1.map` as in `m.map`, and every node record of `m1.map` having as many ports as its degree, the wait action that pushes `Fr.ini0` onto `m1` is `FrameGood`: it preserves `Inv` and does not raise `rankA`. -/
theorem ini0_wait (N Δ : ℕ) (m m1 : Mem) (ws : List (Option ℕ)) (hs : m.stk = [Fr.ini0])
    (hab0 : m.abort = false) (h1 : m1.stk = []) (hab : m1.abort = false) (hs1 : m1.sr1 = m.sr1)
    (hs2 : m1.sr2 = m.sr2) (hnz : nzc m1.map = nzc m.map)
    (hmp : ∀ nd ∈ m1.map, nd.ports.length = nd.deg) :
    FrameGood N Δ m (.act none .wait ws (push m1 [Fr.ini0])) := by
  have hst : (push m1 [Fr.ini0]).stk = [Fr.ini0] := by simp [push, h1]
  refine ⟨?_, ?_, ?_, ?_⟩
  · show Inv (push m1 [Fr.ini0])
    refine inv_mk _ hmp ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> (try rw [hst])
    · simp
    · simp [csOK, isCs]
    · simp [isB]
    · simp
    · simp [isCore]
    · exact hab
    · simp [isR4fin]
    · exact ⟨fun _ => rfl, fun x hx => by simp at hx⟩
    · exact posOK_noMain _ (by simp) (by simp)
  · simp [resMem, rankA, iniT, epoch, push, h1, hs, hab, hab0, hs1, hs2, hnz, isR4fin, isIni0, isCore,
      isIni1, isCsT]
  · intro q a wf m2 h; simp at h
  · intro m2 h; simp at h

/-- The cautious-step step of Initialize. Starting from `m` whose stack is exactly `[Fr.ini0]`, with no abort flag in `m` or `m1`, an empty stack in `m1`, the same storeroom flags `sr1`/`sr2` and the same number `nzc` of identified ports in `m1.map` as in `m.map`, and every node record of `m1.map` having as many ports as its degree, the control result pushing the cautious-step frame `Fr.cs0 x true` for storeroom `x` above its consumer `Fr.ini1 x` is `FrameGood`: it preserves `Inv` and does not raise `rankA`. -/
theorem ini0_go (N Δ : ℕ) (m m1 : Mem) (x : ℕ) (hs : m.stk = [Fr.ini0])
    (hab0 : m.abort = false) (h1 : m1.stk = []) (hab : m1.abort = false) (hs1 : m1.sr1 = m.sr1)
    (hs2 : m1.sr2 = m.sr2) (hnz : nzc m1.map = nzc m.map)
    (hmp : ∀ nd ∈ m1.map, nd.ports.length = nd.deg) :
    FrameGood N Δ m (.ctl (push m1 [Fr.cs0 x true, Fr.ini1 x])) := by
  have hst : (push m1 [Fr.cs0 x true, Fr.ini1 x]).stk = [Fr.cs0 x true, Fr.ini1 x] := by
    simp [push, h1]
  refine ⟨?_, ?_, ?_, ?_⟩
  · show Inv (push m1 [Fr.cs0 x true, Fr.ini1 x])
    refine inv_mk _ hmp ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> (try rw [hst])
    · simp [isTop]
    · simp [csOK, isCs, isCsT, isIni1]
    · simp [isB]
    · simp
    · simp [isCore]
    · exact hab
    · simp [isR4fin]
    · refine ⟨fun h => by simp at h, fun y hy => ?_⟩
      simp at hy; subst hy
      exact ⟨[Fr.cs0 y true], rfl, by simp [isIni1, isCore]⟩
    · exact posOK_noMain _ (by simp) (by simp)
  · simp [resMem, rankA, iniT, epoch, push, h1, hs, hab, hab0, hs1, hs2, hnz, isR4fin, isIni0, isCore,
      isIni1, isCsT]
  · intro q a wf m2 h; simp at h
  · intro m2 h f hf
    simp only [Res.ctl.injEq] at h; subst h
    rw [hst] at hf; simp at hf; subst hf; simp [isCs2]

theorem good_ini0 (N Δ : ℕ) (v : NView) (m : Mem) (rest : List Fr)
    (hs : m.stk = Fr.ini0 :: rest) (hI : Inv m) :
    FrameGood N Δ m (step1 N Δ v { m with stk := rest } Fr.ini0) := by
  obtain ⟨hI1, -, -, -, -, -, -, -, -, hI10, -, hI12, -⟩ := hI
  have hst : m.stk = [Fr.ini0] := hI12.1 (by rw [hs]; simp)
  have hr : rest = [] := by rw [hs] at hst; simpa using hst
  subst hr
  have hab0 : m.abort = false := by
    cases h : m.abort
    · rfl
    · have := (hI10 h).2.2 Fr.ini0 (by rw [hs]; simp)
      simp [isIni0] at this
  simp only [step1]
  by_cases hw : 0 < tok v (some 0) ∧ 0 < tok v (some 1)
  · rw [ite_cond_eq_true _ _ (eq_true hw)]
    apply ini0_wait N Δ m _ _ hst hab0
    · split_ifs <;> rfl
    · split_ifs <;> simp [hab0]
    · split_ifs <;> rfl
    · split_ifs <;> rfl
    · by_cases h : m.map.isEmpty = true
      · have h0 : m.map = [] := List.isEmpty_iff.mp h
        simp [h, h0, nzc]
      · simp [h]
    · by_cases h : m.map.isEmpty = true
      · simp [h]
      · simpa [h] using hI1
  · rw [ite_cond_eq_false _ _ (eq_false hw)]
    apply ini0_go N Δ m _ _ hst hab0
    · split_ifs <;> rfl
    · split_ifs <;> simp [hab0]
    · split_ifs <;> rfl
    · split_ifs <;> rfl
    · by_cases h : m.map.isEmpty = true
      · have h0 : m.map = [] := List.isEmpty_iff.mp h
        simp [h, h0, nzc]
      · simp [h]
    · by_cases h : m.map.isEmpty = true
      · simp [h]
      · simpa [h] using hI1

theorem good_ini1 (N Δ : ℕ) (v : NView) (m : Mem) (x : ℕ) (rest : List Fr)
    (hs : m.stk = Fr.ini1 x :: rest) (hI : Inv m) :
    FrameGood N Δ m (step1 N Δ v { m with stk := rest } (Fr.ini1 x)) := by
  obtain ⟨hI1, -, -, -, -, -, -, -, -, -, -, hI12, -⟩ := hI
  have hr : rest = [] := by
    obtain ⟨pre, hpre, hpf⟩ := hI12.2 x (by rw [hs]; simp)
    rw [hs] at hpre
    cases pre with
    | nil => simpa using hpre
    | cons p0 pre' =>
      simp only [List.cons_append, List.cons.injEq] at hpre
      have := (hpf p0 (by simp)).1
      rw [← hpre.1] at this; simp [isIni1] at this
  subst hr
  simp only [step1]
  split_ifs with ha
  · have hst : (push { { m with stk := [] } with abort := false } [Fr.ini0]).stk = [Fr.ini0] := rfl
    refine ⟨?_, ?_, ?_, ?_⟩
    · show Inv (push { { m with stk := [] } with abort := false } [Fr.ini0])
      refine inv_mk _ hI1 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> (try rw [hst])
      · simp
      · simp [csOK, isCs]
      · simp [isB]
      · simp
      · simp [isCore]
      · rfl
      · simp [isR4fin]
      · exact ⟨fun _ => rfl, fun x hx => by simp at hx⟩
      · exact posOK_noMain _ (by simp) (by simp)
    · have ha' : m.abort = true := ha
      simp [resMem, rankA, iniT, epoch, push, hs, ha', isR4fin, isIni0, isCore, isIni1, isCsT]
    · intro q a wf m2 h; simp at h
    · intro m2 h f hf
      simp only [Res.ctl.injEq] at h; subst h
      rw [hst] at hf; simp at hf; subst hf; simp [isCs2]
  · have ha' : m.abort = false := by simpa using ha
    have hst : (push { m with stk := [] } [Fr.mainLoop]).stk = [Fr.mainLoop] := rfl
    refine ⟨?_, ?_, ?_, ?_⟩
    · show Inv (push { m with stk := [] } [Fr.mainLoop])
      refine inv_mk _ hI1 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> (try rw [hst])
      · simp
      · simp [csOK, isCs]
      · simp [isB]
      · simp
      · simp [isCore]
      · exact ha'
      · simp [isR4fin]
      · exact ⟨fun h => by simp at h, fun x hx => by simp at hx⟩
      · refine ⟨fun x h hx => by simp at hx, fun pre post hpp => ?_⟩
        have := congrArg List.length hpp
        simp at this
        have hp : post = [] := List.eq_nil_of_length_eq_zero (by omega)
        subst hp; simp
    · simp [resMem, rankA, iniT, epoch, push, hs, ha', isR4fin, isIni0, isCore, isIni1, isCsT]
    · intro q a wf m2 h; simp at h
    · intro m2 h; simp at h

theorem rest_facts (m : Mem) (fr : Fr) (rest : List Fr) (hs : m.stk = fr :: rest) (hI : Inv m)
    (hfr : isCs fr = true) :
    rest.any (fun f => isIni0 f || isCsT f) = false ∧ rest.any isCs = false ∧
      rest.any isR4fin = false ∧ ∀ f ∈ rest, isTop f = false := by
  have hnt : ∀ f ∈ rest, isTop f = false :=
    fun f hf => hI.2.1 f (by rw [hs, List.tail_cons]; exact hf)
  refine ⟨List.any_eq_false.mpr (fun f hf => ?_), List.any_eq_false.mpr (fun f hf => ?_), ?_, hnt⟩
  · obtain ⟨-, a2, a3⟩ := top_facts (hnt f hf); simp [a2, a3]
  · simp [(top_facts (hnt f hf)).1]
  · cases h : rest.any isR4fin
    · rfl
    · have := hI.2.2.2.2.2.2.2.2.2.2.1 (by rw [hs, List.any_cons]; simp [h])
      rw [hs, List.any_cons, hfr] at this; simp at this

theorem noIni1 (rest : List Fr) (hno : ∀ x, Fr.ini1 x ∉ rest) : rest.any isIni1 = false :=
  List.any_eq_false.mpr (fun f hf => by
    cases f <;> first | exact absurd hf (hno _) | simp [isIni1])

theorem abort_false_of_csT (m : Mem) (fr : Fr) (rest : List Fr) (hs : m.stk = fr :: rest)
    (hI : Inv m) (hT : isCsT fr = true) : m.abort = false := by
  cases h : m.abort
  · rfl
  · have := (hI.2.2.2.2.2.2.2.2.2.1 h).2.2 fr (by rw [hs]; simp)
    rw [hT] at this; simp at this

theorem abort_false_of_bChk (m : Mem) (fr : Fr) (rest : List Fr) (hs : m.stk = fr :: rest)
    (hI : Inv m) (hfr : isCs fr = true) (j : ℕ) (hj : Fr.bChk j ∈ rest) : m.abort = false := by
  cases h : m.abort
  · rfl
  · have := (hI.2.2.2.2.2.2.2.2.2.1 h).1 j (by rw [hs]; exact List.mem_cons_of_mem _ hj)
    rw [hs] at this; simp only [List.head?_cons, Option.some.injEq] at this
    exact absurd this ((cs_facts hfr).2.2.2.2.2.2.2.2.2.2.1 j)

theorem abortOK_rest (m : Mem) (fr : Fr) (rest : List Fr) (hs : m.stk = fr :: rest) (hI : Inv m)
    (hfr : isCs fr = true) : AbortOK rest := by
  obtain ⟨-, -, -, hnt⟩ := rest_facts m fr rest hs hI hfr
  rcases consumer m fr rest hs hI hfr with ⟨-, y, hr⟩ | ⟨-, hno, ⟨u, l1, r', hr, hr'⟩ | ⟨j, r', hr, hr'⟩⟩
  · subst hr; simp [AbortOK, isMid, isCsT, isIni0]
  · refine ⟨fun j hj => ?_, fun x hx => absurd hx (hno x), fun f hf => ?_⟩
    · exfalso; rw [hr] at hj
      rcases List.mem_cons.mp hj with h | h
      · simp at h
      · have := hr' _ h; simp [isCore] at this
    · obtain ⟨-, a2, a3⟩ := top_facts (hnt f hf)
      refine ⟨?_, a2, a3⟩
      rw [hr] at hf
      rcases List.mem_cons.mp hf with h | h
      · subst h; rfl
      · exact (mid_of_core (hr' f h)).1
  · refine ⟨fun j' hj => ?_, fun x hx => absurd hx (hno x), fun f hf => ?_⟩
    · rw [hr] at hj ⊢
      rcases List.mem_cons.mp hj with h | h
      · rw [h]; rfl
      · have := hr' _ h; simp [isCore] at this
    · obtain ⟨-, a2, a3⟩ := top_facts (hnt f hf)
      refine ⟨?_, a2, a3⟩
      rw [hr] at hf
      rcases List.mem_cons.mp hf with h | h
      · subst h; rfl
      · exact (mid_of_core (hr' f h)).1

theorem rank_cs0_abort (N Δ : ℕ) (m m' : Mem) (l : ℕ) (b : Bool) (rest : List Fr)
    (hs : m.stk = Fr.cs0 l b :: rest) (hI : Inv m) (hst : m'.stk = rest) (hmap : m'.map = m.map)
    (hab : m'.abort = true) (hex : m'.ex = m.ex) (hsr1 : m'.sr1 = m.sr1) (hsr2 : m'.sr2 = m.sr2) :
    rankA N Δ m' ≤ rankA N Δ m := by
  have hfr : isCs (Fr.cs0 l b) = true := rfl
  obtain ⟨hA, hC, hR, -⟩ := rest_facts m _ rest hs hI hfr
  have hRm : m.stk.any isR4fin = false := by rw [hs, List.any_cons]; simp [isR4fin, hR]
  have hRx : m'.stk.any isR4fin = false := by rw [hst]; exact hR
  rw [rankA_of N Δ m hRm, rankA_of N Δ m' hRx, hsr1, hsr2]
  rcases consumer m _ rest hs hI hfr with ⟨hT, y, hr⟩ | ⟨hT, hno, ⟨u, l1, r', hr, hr'⟩ | ⟨j, r', hr, hr'⟩⟩
  · have hab0 := abort_false_of_csT m _ rest hs hI hT
    simp only [isCsT] at hT
    subst hr hT
    have hiM : iniT m = 1 := by simp [iniT, hs, isIni0, isCsT]
    have hiX : iniT m' = 1 := by simp [iniT, hst, hab, isIni1]
    have heM : epoch N Δ m = (cA N Δ - nzc m.map) * cP N := by
      rw [epoch_none N Δ m (by rw [hs]; simp [isCore])]; simp [hab0]
    have heX : epoch N Δ m' = (cA N Δ - nzc m.map) * cP N := by
      rw [epoch_none N Δ m' (by rw [hst]; simp [isCore])]; simp [hab, hmap, hst, isIni1]
    omega
  · simp only [isCsT] at hT
    subst hT
    have hI1r := noIni1 rest hno
    have hiM : iniT m = 0 := by
      simp only [iniT, hs, List.any_cons, hA, hI1r]; simp [isIni0, isCsT, isIni1]
    have hiX : iniT m' = 0 := by
      simp only [iniT, hst, hA, hI1r]; simp
    have hfM : m.stk.find? isCore = some (Fr.exStart u l1) := by rw [hs, hr]; simp [isCore]
    have hfX : m'.stk.find? isCore = some (Fr.exStart u l1) := by rw [hst, hr]; simp [isCore]
    have hcM : m.stk.any isCs = true := by rw [hs]; simp [isCs]
    have hcX : m'.stk.any isCs = false := by rw [hst]; exact hC
    rw [epoch_ex N Δ m u l1 hfM, epoch_ex N Δ m' u l1 hfX, hcM, hcX, hab, hmap]
    simp only [ite_true, Bool.false_eq_true, ite_false]
    omega
  · simp only [isCsT] at hT
    subst hT
    have hab0 := abort_false_of_bChk m _ rest hs hI hfr j (by rw [hr]; simp)
    have hI1r := noIni1 rest hno
    have hiM : iniT m = 0 := by
      simp only [iniT, hs, List.any_cons, hA, hI1r]; simp [isIni0, isCsT, isIni1]
    have hiX : iniT m' = 0 := by
      simp only [iniT, hst, hA, hI1r]; simp
    have hfM : m.stk.find? isCore = some (Fr.bChk j) := by rw [hs, hr]; simp [isCore]
    have hfX : m'.stk.find? isCore = some (Fr.bChk j) := by rw [hst, hr]; simp [isCore]
    have hcM : m.stk.any isCs = true := by rw [hs]; simp [isCs]
    have hcX : m'.stk.any isCs = false := by rw [hst]; exact hC
    rw [epoch_bchk N Δ m j hfM, epoch_bchk N Δ m' j hfX, hcM, hcX, hab, hab0, hmap, hex]
    simp only [ite_true, Bool.false_eq_true, ite_false]
    omega

theorem good_cs0 (N Δ : ℕ) (v : NView) (m : Mem) (l : ℕ) (b : Bool) (rest : List Fr)
    (hs : m.stk = Fr.cs0 l b :: rest) (hI : Inv m) :
    FrameGood N Δ m (step1 N Δ v { m with stk := rest } (Fr.cs0 l b)) := by
  have hfr : isCs (Fr.cs0 l b) = true := rfl
  simp only [step1]
  split_ifs with h1 h2
  · have he : push { m with stk := rest } [Fr.cs0 l b] = m := by
      cases m with
      | mk map trace pending sr1 sr2 dang1 flag abort ex stk =>
        simp only at hs; subst hs; rfl
    rw [he]
    exact ⟨hI, le_refl _, fun q a wf m2 h => by simp at h, fun m2 h => by simp at h⟩
  · refine ⟨?_, ?_, ?_, ?_⟩
    · exact inv_pop m _ (Fr.cs0 l b) rest hs hI hfr rfl rfl rfl
        (fun _ => abortOK_rest m _ rest hs hI hfr)
    · exact rank_cs0_abort N Δ m _ l b rest hs hI rfl rfl rfl rfl rfl rfl
    · intro q a wf m2 h; simp at h
    · intro m2 h f hf
      simp only [Res.ctl.injEq] at h; subst h
      obtain ⟨-, -, -, hnt⟩ := rest_facts m _ rest hs hI hfr
      obtain ⟨-, a2, a3⟩ := notTop_facts (hnt f (head_mem hf))
      exact ⟨a2, a3 0⟩
  · have hst : (push { m with stk := rest } [Fr.cs1 l b]).stk = Fr.cs1 l b :: rest := rfl
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact inv_swap m _ (Fr.cs0 l b) (Fr.cs1 l b) rest hs hI rfl (Or.inr ⟨rfl, rfl⟩) hst
        rfl rfl rfl
    · exact le_of_eq (rank_swap N Δ m _ (Fr.cs0 l b) (Fr.cs1 l b) rest hs hst rfl rfl rfl
        rfl rfl rfl rfl rfl)
    · intro q a wf m2 h; simp at h
    · intro m2 h; simp at h

theorem good_cs1 (N Δ : ℕ) (v : NView) (m : Mem) (l : ℕ) (b : Bool) (rest : List Fr)
    (hs : m.stk = Fr.cs1 l b :: rest) (hI : Inv m) :
    FrameGood N Δ m (step1 N Δ v { m with stk := rest } (Fr.cs1 l b)) := by
  simp only [step1]
  have hst : (push { m with stk := rest } [Fr.cs2 l b]).stk = Fr.cs2 l b :: rest := rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact inv_swap m _ (Fr.cs1 l b) (Fr.cs2 l b) rest hs hI rfl (Or.inr ⟨rfl, rfl⟩) hst rfl rfl rfl
  · exact le_of_eq (rank_swap N Δ m _ (Fr.cs1 l b) (Fr.cs2 l b) rest hs hst rfl rfl rfl
      rfl rfl rfl rfl rfl)
  · intro q a wf m2 h; simp at h
  · intro m2 h; simp at h

theorem rank_cs2 (N Δ : ℕ) (v : NView) (m mx : Mem) (l : ℕ) (b : Bool) (rest : List Fr)
    (hs : m.stk = Fr.cs2 l b :: rest) (hI : Inv m) (hF : FirstOK N Δ v m)
    (hst : mx.stk = Fr.home :: rest) (hmap : mx.map = m.map) (hab : mx.abort = m.abort)
    (hex : mx.ex = m.ex) (hm1 : m.sr1 = true → mx.sr1 = true)
    (hm2 : m.sr2 = true → mx.sr2 = true) : rankA N Δ mx < rankA N Δ m := by
  have hfr : isCs (Fr.cs2 l b) = true := rfl
  obtain ⟨hA, hC, hR, -⟩ := rest_facts m _ rest hs hI hfr
  have hRm : m.stk.any isR4fin = false := by rw [hs, List.any_cons]; simp [isR4fin, hR]
  have hRx : mx.stk.any isR4fin = false := by rw [hst, List.any_cons]; simp [isR4fin, hR]
  rw [rankA_of N Δ m hRm, rankA_of N Δ mx hRx]
  have hS : (if (mx.sr1 && mx.sr2) = true then 0 else cE N Δ) ≤
      (if (m.sr1 && m.sr2) = true then 0 else cE N Δ) := by
    by_cases h : (m.sr1 && m.sr2) = true
    · have h' : (mx.sr1 && mx.sr2) = true := by
        simp only [Bool.and_eq_true] at h ⊢; exact ⟨hm1 h.1, hm2 h.2⟩
      simp [h, h']
    · rw [if_neg h]; split_ifs <;> omega
  have hcM : m.stk.any isCs = true := by rw [hs]; simp [isCs]
  have hcX : mx.stk.any isCs = false := by rw [hst, List.any_cons, hC]; rfl
  rcases consumer m _ rest hs hI hfr with ⟨hT, y, hr⟩ | ⟨hT, hno, ⟨u, l1, r', hr, hr'⟩ | ⟨j, r', hr, hr'⟩⟩
  · have hab0 := abort_false_of_csT m _ rest hs hI hT
    simp only [isCsT] at hT
    subst hr hT
    have hiM : iniT m = 1 := by simp [iniT, hs, isIni0, isCsT]
    have hiX : iniT mx = 0 := by simp [iniT, hst, hab, hab0, isIni0, isCsT]
    have heM : epoch N Δ m = (cA N Δ - nzc m.map) * cP N := by
      rw [epoch_none N Δ m (by rw [hs]; simp [isCore])]; simp [hab0]
    have heX : epoch N Δ mx = (cA N Δ - nzc m.map) * cP N := by
      rw [epoch_none N Δ mx (by rw [hst]; simp [isCore])]; simp [hab, hab0, hmap]
    omega
  · simp only [isCsT] at hT
    subst hT
    have hI1r := noIni1 rest hno
    have hiM : iniT m = 0 := by
      simp only [iniT, hs, List.any_cons, hA, hI1r]; simp [isIni0, isCsT, isIni1]
    have hiX : iniT mx = 0 := by
      simp only [iniT, hst, List.any_cons, hA, hI1r]; simp [isIni0, isCsT, isIni1]
    have hfM : m.stk.find? isCore = some (Fr.exStart u l1) := by rw [hs, hr]; simp [isCore]
    have hfX : mx.stk.find? isCore = some (Fr.exStart u l1) := by rw [hst, hr]; simp [isCore]
    obtain ⟨hL, hdeg⟩ := hF.1 l false (by rw [hs]; rfl)
    have hnz : nzc m.map ≤ m.map.length * Δ :=
      nzc_le_of_shape Δ m.map (fun nd hnd => ⟨hI.1 nd hnd, hdeg nd hnd⟩)
    have key := epoch_take_lt N Δ m.map.length (nzc m.map) hL hnz
    rw [epoch_ex N Δ m u l1 hfM, epoch_ex N Δ mx u l1 hfX, hcM, hcX, hab, hmap]
    cases m.abort
    · simp only [ite_true, Bool.false_eq_true, ite_false]
      omega
    · simp only [ite_true, Bool.false_eq_true, ite_false]
      omega
  · simp only [isCsT] at hT
    subst hT
    have hab0 := abort_false_of_bChk m _ rest hs hI hfr j (by rw [hr]; simp)
    have hI1r := noIni1 rest hno
    have hiM : iniT m = 0 := by
      simp only [iniT, hs, List.any_cons, hA, hI1r]; simp [isIni0, isCsT, isIni1]
    have hiX : iniT mx = 0 := by
      simp only [iniT, hst, List.any_cons, hA, hI1r]; simp [isIni0, isCsT, isIni1]
    have hfM : m.stk.find? isCore = some (Fr.bChk j) := by rw [hs, hr]; simp [isCore]
    have hfX : mx.stk.find? isCore = some (Fr.bChk j) := by rw [hst, hr]; simp [isCore]
    rw [epoch_bchk N Δ m j hfM, epoch_bchk N Δ mx j hfX, hcM, hcX, hab, hab0, hmap, hex]
    simp only [ite_true, Bool.false_eq_true, ite_false]
    omega

theorem good_cs2 (N Δ : ℕ) (v : NView) (m : Mem) (l : ℕ) (b : Bool) (rest : List Fr)
    (hs : m.stk = Fr.cs2 l b :: rest) (hI : Inv m) (hF : FirstOK N Δ v m) :
    FrameGood N Δ m (step1 N Δ v { m with stk := rest } (Fr.cs2 l b)) := by
  suffices H : ∀ (m1 : Mem) (ps : List ℕ), m1.stk = rest → m1.map = m.map →
      m1.abort = m.abort → m1.ex = m.ex → (m.sr1 = true → m1.sr1 = true) →
      (m.sr2 = true → m1.sr2 = true) →
      FrameGood N Δ m (.act (some (false, some l)) .wait []
        (push m1 [Fr.home, Fr.wk0, Fr.home, Fr.route ps, Fr.cs3 l])) by
    simp only [step1]
    refine H _ _ ?_ ?_ ?_ ?_ ?_ ?_
    · split_ifs <;> rfl
    · split_ifs <;> rfl
    · split_ifs <;> rfl
    · split_ifs <;> rfl
    · intro h; split_ifs <;> simp [h]
    · intro h; split_ifs <;> simp [h]
  intro m1 ps h1 h2 h3 h4 h5 h6
  have hIx : Inv { m1 with stk := Fr.home :: rest } :=
    inv_swap m _ (Fr.cs2 l b) Fr.home rest hs hI rfl (Or.inl rfl) rfl h2 h4 h3
  obtain ⟨hI2, hR2, -⟩ := neutral_good N Δ { m1 with stk := Fr.home :: rest }
    (push m1 [Fr.home, Fr.wk0, Fr.home, Fr.route ps, Fr.cs3 l]) Fr.home rest
    [Fr.home, Fr.wk0, Fr.home, Fr.route ps, Fr.cs3 l] rfl hIx rfl
    (by simp [isNeutral]) (by simp [push, h1]) rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (by simp [isB]) (by simp)
    (by
      rintro ⟨f, hf, h⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl <;> simp [isScanF] at h)
  have hlt := rank_cs2 N Δ v m { m1 with stk := Fr.home :: rest } l b rest hs hI hF rfl h2 h3 h4
    h5 h6
  refine ⟨hI2, ?_, ?_, ?_⟩
  · show rankA N Δ (push m1 [Fr.home, Fr.wk0, Fr.home, Fr.route ps, Fr.cs3 l]) ≤ _
    omega
  · intro q a wf m3 h
    simp only [Res.act.injEq] at h
    obtain ⟨-, -, -, rfl⟩ := h
    omega
  · intro m3 h; simp at h

theorem step1_good_ini (N Δ : ℕ) (v : NView) (m : Mem) (fr : Fr) (rest : List Fr)
    (hs : m.stk = fr :: rest) (hI : Inv m) (hF : FirstOK N Δ v m) (hg : frGroup fr = 2) :
    FrameGood N Δ m (step1 N Δ v { m with stk := rest } fr) := by
  have hc : fr = Fr.ini0 ∨ (∃ x, fr = Fr.ini1 x) ∨ (∃ l b, fr = Fr.cs0 l b) ∨
      (∃ l b, fr = Fr.cs1 l b) ∨ (∃ l b, fr = Fr.cs2 l b) := by
    cases fr <;> simp_all [frGroup]
  rcases hc with rfl | ⟨x, rfl⟩ | ⟨l, b, rfl⟩ | ⟨l, b, rfl⟩ | ⟨l, b, rfl⟩
  · exact good_ini0 N Δ v m rest hs hI
  · exact good_ini1 N Δ v m x rest hs hI
  · exact good_cs0 N Δ v m l b rest hs hI
  · exact good_cs1 N Δ v m l b rest hs hI
  · exact good_cs2 N Δ v m l b rest hs hI hF

end MobilityMatters.Survey.BlackHoleSearch.TokensProtocolAgentRankIni

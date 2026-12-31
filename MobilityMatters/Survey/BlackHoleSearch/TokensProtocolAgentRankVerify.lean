module

public import MobilityMatters.Survey.BlackHoleSearch.TokensProtocolAgentRankDefs

@[expose] public section

/-!
# Lemma 6 (p. 40) per agent: Verify frames

Source: Dobrev, Flocchini, Královič and Santoro, TCS 472 (2013) 28–45, Lemma 6 (p. 40).
Piece of hub #3293 (per-agent rank of the repaired interpreter, hub #3112).
One frame of group 4 (vStart, vH, vSr, vSrWait, vLoop, vOther, vH13, vFwd, vBack) keeps `Inv`, does not raise `rankA`, lowers it at a port
take, and leaves neither `cs2` nor `vBack 0` on top after a control frame.

Proof outline. Verify (Alg. 4, p. 36) changes only `ex.pos`, `ex.neg` and `flag`, which neither
`Inv` nor `rankA` reads. The neutral frames go through `neutral_good`. A frame replacing a
Verify frame on top by another (`vFwd j → vBack n`, `vBack (j+1) → vBack j`, `vBack 0 → vLoop`)
keeps `Inv` and the rank (`swap4`); `vBack 0 → vLoop` and `vFwd → vBack n` (`n = |β| ≥ 1`) leave
no `vBack 0` on top. The take at the centre of `vBack 0` (Verify l. 24–27) is not a port take.
The R4 trigger of Verify l. 20 (`vBack 0` with an empty centre, stack `[r4go w, r4fin]`) has rank
`A·P + [abort]`; before it either `r4fin` was already pending (same rank) or, by `FirstOK`, the
two storerooms were not both known, so the old rank is at least `E = A·P + 1` (`good_r4`).

| Source | Lean name | Status |
|---|---|---|
| Lemma 6, p. 40 (Verify frames) | `step1_good_verify` | PROVED |
| Alg. 4 l. 14–27: swapping the Verify frame on top | `swap4`, `good_swap` | PROVED |
| Alg. 4 l. 20 + R4 (p. 35): the reset trigger does not raise the rank | `good_r4` | PROVED |
| group 4 = Verify frames, flags of `TokensProtocolAgentRankDefs` | `G4F`, `g4F` | DEFINED, PROVED |
| Alg. 4 l. 1–19: Verify frames pushing frames the rank does not see | `good_neutral` | PROVED |
| equal ranks transport `FrameGood` | `good_congr` | PROVED |
-/

namespace MobilityMatters.Survey.BlackHoleSearch.TokensProtocolAgentRankVerify
open MobilityMatters.Assemble.BlackHole
open TokensProtocolImplementation TokensProtocolAgentRankDefs

/-- What a frame of group 4 (a Verify frame of Alg. 4, p. 36) is and is not: not a core
(Explore) frame, not `r4fin`, not an Initialize frame (`ini0`, `ini1 x`), not a cautious step
(`cs0`/`cs1`/`cs2`, of Initialize or not), not `isMid`/`bChk`, not `mainLoop` and not a scan
frame; and it reads the sequence β (`isB f = true`). The Boolean fields and the `≠` fields give
the same facts in the two forms the clauses of `Inv` and `rankA` read. -/
structure G4F (f : Fr) : Prop where
  core : isCore f = false
  r4 : isR4fin f = false
  ini0b : isIni0 f = false
  csT : isCsT f = false
  ini1b : isIni1 f = false
  cs : isCs f = false
  cs2 : isCs2 f = false
  mid : isMid f = false
  bchkb : isBChk f = false
  b : isB f = true
  scanF : isScanF f = false
  ml : f ≠ Fr.mainLoop
  bchk : ∀ j, f ≠ Fr.bChk j
  ini1 : ∀ x, f ≠ Fr.ini1 x
  ini0 : f ≠ Fr.ini0
  exs : ∀ u l, f ≠ Fr.exStart u l
  scan : ∀ x h p, f ≠ Fr.scan x h p

/-- Every frame with `frGroup f = 4` (`vStart`, `vH`, `vSr`, `vSrWait`, `vLoop`, `vOther`,
`vH13`, `vFwd j`, `vBack j`) satisfies `G4F`. Proof: case split on `f`; `frGroup` excludes the
other frames and the flags evaluate. Used by `swap4`, `good_swap` and `step1_good_verify`. -/
theorem g4F {f : Fr} (h : frGroup f = 4) : G4F f := by
  cases f <;> simp [frGroup] at h <;> constructor <;>
    simp [isCore, isR4fin, isIni0, isCsT, isIni1, isCs, isCs2, isMid, isBChk, isB, isScanF]

/-- The fields of the memory read by `Inv` and `rankA`, apart from the stack. -/
abbrev Same (m m' : Mem) : Prop :=
  m'.map = m.map ∧ m'.abort = m.abort ∧ m'.sr1 = m.sr1 ∧ m'.sr2 = m.sr2 ∧ m'.ex.u = m.ex.u ∧
  m'.ex.l1 = m.ex.l1 ∧ m'.ex.k = m.ex.k ∧ m'.ex.beta = m.ex.beta ∧ m'.ex.cands = m.ex.cands

/-- Replacing the group-4 frame on top by another one keeps `Inv` and the rank. -/
theorem swap4 (N Δ : ℕ) (m m' : Mem) (fr fr' : Fr) (rest : List Fr)
    (hs : m.stk = fr :: rest) (hs' : m'.stk = fr' :: rest) (hI : Inv m)
    (hg : frGroup fr = 4) (hg' : frGroup fr' = 4) (hsame : Same m m') :
    Inv m' ∧ rankA N Δ m' = rankA N Δ m := by
  obtain ⟨hmap, hab, hsr1, hsr2, hu, hl, hk, hb, hc⟩ := hsame
  obtain ⟨hI1, hI2, hI3, hI4, hI5, hI6, hI7, hI8, hI9, hI10, hI11, hI12, hI13⟩ := hI
  have F := g4F hg
  have F' := g4F hg'
  have eAny : ∀ p : Fr → Bool, p fr = false → p fr' = false →
      m'.stk.any p = m.stk.any p := by
    intro p h1 h2; rw [hs, hs']; simp [List.any_cons, h1, h2]
  have eR4 := eAny isR4fin F.r4 F'.r4
  have eIni := eAny (fun f => isIni0 f || isCsT f) (by simp [F.ini0b, F.csT])
    (by simp [F'.ini0b, F'.csT])
  have eI1 := eAny isIni1 F.ini1b F'.ini1b
  have eCs := eAny isCs F.cs F'.cs
  have eMid := eAny isMid F.mid F'.mid
  have eBChk := eAny isBChk F.bchkb F'.bchkb
  have eFind : m'.stk.find? isCore = m.stk.find? isCore := by
    rw [hs, hs']; simp [F.core, F'.core]
  have hrank : rankA N Δ m' = rankA N Δ m := by
    simp only [rankA, iniT, epoch, curW, eR4, eIni, eI1, eCs, eFind, hmap, hab, hsr1, hsr2, hb,
      hk, hc]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hrank⟩
  · rw [hmap]; exact hI1
  · rw [hs']; rw [hs] at hI2; exact hI2
  · apply csOK_of_head
    intro f hf
    rw [hs'] at hf
    simp only [List.head?_cons, Option.some.injEq] at hf
    subst hf; exact F'.cs
  · intro _; rw [hb]; exact hI4 (by rw [hs]; simp [F.b])
  · intro x p hx
    rw [hmap]; rw [hs'] at hx
    rcases List.mem_cons.mp hx with h | h
    · exact absurd h.symm (F'.scan x true p)
    · exact hI5 x p (by rw [hs]; exact List.mem_cons_of_mem _ h)
  · intro u l hx
    rw [hmap]; rw [hs'] at hx
    rcases List.mem_cons.mp hx with h | h
    · exact absurd h.symm (F'.exs u l)
    · exact hI6 u l (by rw [hs]; exact List.mem_cons_of_mem _ h)
  · intro h
    rw [hmap, hu, hl]
    rw [eMid, eBChk] at h
    exact hI7 h
  · intro j hj
    rw [hk, hb]; rw [hs'] at hj
    rcases List.mem_cons.mp hj with h | h
    · exact absurd h.symm (F'.bchk j)
    · exact hI8 j (by rw [hs]; exact List.mem_cons_of_mem _ h)
  · rw [hs, List.countP_cons] at hI9
    rw [hs', List.countP_cons]
    simpa [F.core, F'.core] using hI9
  · intro ha
    rw [hab] at ha
    obtain ⟨A1, A2, A3⟩ := hI10 ha
    rw [hs] at A1 A2 A3
    rw [hs']
    refine ⟨?_, ?_, ?_⟩
    · intro j hj
      exfalso
      rcases List.mem_cons.mp hj with h | h
      · exact F'.bchk j h.symm
      · have := A1 j (List.mem_cons_of_mem _ h)
        simp only [List.head?_cons, Option.some.injEq] at this
        exact F.bchk j this
    · intro x hx
      exfalso
      rcases List.mem_cons.mp hx with h | h
      · exact F'.ini1 x h.symm
      · have := A2 x (List.mem_cons_of_mem _ h)
        simp only [List.head?_cons, Option.some.injEq] at this
        exact F.ini1 x this
    · intro f hf
      rcases List.mem_cons.mp hf with h | h
      · subst h; exact ⟨F'.mid, F'.csT, F'.ini0b⟩
      · exact A3 f (List.mem_cons_of_mem _ h)
  · intro h
    rw [eR4] at h
    rw [eCs]
    exact hI11 h
  · obtain ⟨J1, J2⟩ := hI12
    rw [hs] at J1 J2
    rw [hs']
    refine ⟨?_, ?_⟩
    · intro h0
      exfalso
      rcases List.mem_cons.mp h0 with h | h
      · exact F'.ini0 h.symm
      · have := J1 (List.mem_cons_of_mem _ h)
        simp only [List.cons.injEq] at this
        exact F.ini0 this.1
    · intro x hx
      rcases List.mem_cons.mp hx with h | h
      · exact absurd h.symm (F'.ini1 x)
      · obtain ⟨pre, hpre, hpf⟩ := J2 x (List.mem_cons_of_mem _ h)
        cases pre with
        | nil =>
          simp only [List.nil_append, List.cons.injEq] at hpre
          exact absurd hpre.1 (F.ini1 x)
        | cons g pre' =>
          simp only [List.cons_append, List.cons.injEq] at hpre
          obtain ⟨rfl, hr⟩ := hpre
          refine ⟨fr' :: pre', by rw [hr]; rfl, ?_⟩
          intro f hf
          rcases List.mem_cons.mp hf with h' | h'
          · subst h'; exact ⟨F'.ini1b, F'.core⟩
          · exact hpf f (List.mem_cons_of_mem _ h')
  · obtain ⟨K1, K2⟩ := hI13
    rw [hs] at K1 K2
    rw [hs']
    refine ⟨?_, ?_⟩
    · intro x h hx
      rcases List.mem_cons.mp hx with e | e
      · exact absurd e.symm (F'.scan x h false)
      · obtain ⟨Q1, Q2⟩ := K1 x h (List.mem_cons_of_mem _ e)
        refine ⟨?_, ?_⟩
        · intro f hf
          rcases List.mem_cons.mp hf with h' | h'
          · subst h'; exact ⟨F'.core, F'.ini1b⟩
          · exact Q1 f (List.mem_cons_of_mem _ h')
        · rw [List.countP_cons] at Q2 ⊢
          simpa [F.scanF, F'.scanF] using Q2
    · intro pre post hpp
      cases pre with
      | nil =>
        simp only [List.nil_append, List.cons.injEq] at hpp
        exact absurd hpp.1 F'.ml
      | cons g pre' =>
        simp only [List.cons_append, List.cons.injEq] at hpp
        obtain ⟨rfl, hr⟩ := hpp
        exact K2 (fr :: pre') post (by rw [hr]; rfl)

/-- Transport of `FrameGood` along equal ranks: if `rankA N Δ m0 = rankA N Δ m`, a result that
is good from `m0` is good from `m` (`Inv` and the control clause read only the result; the two
rank clauses are rewritten). Used in `step1_good_verify` for the centre take of `vBack 0`
(Verify l. 24–27), read as the swap `vBack 0 → vH` (`swap4`) followed by the neutral pop of
`vH`. -/
theorem good_congr {N Δ : ℕ} {m m0 : Mem} {r : Res} (h : rankA N Δ m0 = rankA N Δ m)
    (hg : FrameGood N Δ m0 r) : FrameGood N Δ m r := by
  obtain ⟨a, b, c, d⟩ := hg
  refine ⟨a, by rw [← h]; exact b, fun q a' wf m2 hr => by rw [← h]; exact c q a' wf m2 hr, d⟩

/-- A neutral group-4 frame pushing neutral frames (no main traversal frame). -/
theorem good_neutral (N Δ : ℕ) (m : Mem) (fr : Fr) (rest pushed : List Fr) (r : Res)
    (hs : m.stk = fr :: rest) (hI : Inv m) (hfr : isNeutral fr = true) (hfB : isB fr = true)
    (hp : ∀ f ∈ pushed, isNeutral f = true ∧ f ≠ Fr.mainLoop ∧ isScanF f = false ∧
      ∀ x p, f ≠ Fr.scan x true p)
    (hst : (resMem r).stk = pushed ++ rest) (hsame : Same m (resMem r))
    (htake : ∀ q a wf m2, r ≠ .act (some (false, some q)) a wf m2) :
    FrameGood N Δ m r := by
  obtain ⟨hmap, hab, hsr1, hsr2, hu, hl, hk, hb, hc⟩ := hsame
  have hB : 1 ≤ m.ex.beta.length := hI.2.2.2.1 (by rw [hs]; simp [hfB])
  obtain ⟨h1, h2, h3⟩ := neutral_good N Δ m (resMem r) fr rest pushed hs hI hfr
    (fun f hf => (hp f hf).1) hst hmap hab hsr1 hsr2 hu hl hk hb hc (fun _ => hB)
    (fun x p hx => absurd rfl ((hp _ hx).2.2.2 x p))
    (by
      rintro ⟨f, hf, hf'⟩
      exfalso
      rcases hf' with h | h
      · exact (hp f hf).2.1 h
      · rw [(hp f hf).2.2.1] at h; exact Bool.false_ne_true h)
  refine ⟨h1, h2.le, fun q a wf m2 h => absurd h (htake q a wf m2), fun m2 hm2 f hf => ?_⟩
  subst hm2
  exact h3 f hf

/-- A group-4 frame replaced on top by another group-4 frame. -/
theorem good_swap (N Δ : ℕ) (m : Mem) (fr fr' : Fr) (rest : List Fr) (r : Res)
    (hs : m.stk = fr :: rest) (hI : Inv m) (hg : frGroup fr = 4) (hg' : frGroup fr' = 4)
    (hst : (resMem r).stk = fr' :: rest) (hsame : Same m (resMem r))
    (htake : ∀ q a wf m2, r ≠ .act (some (false, some q)) a wf m2)
    (hctl : ∀ m2, r = .ctl m2 → fr' ≠ Fr.vBack 0) : FrameGood N Δ m r := by
  obtain ⟨h1, h2⟩ := swap4 N Δ m (resMem r) fr fr' rest hs hst hI hg hg' hsame
  refine ⟨h1, h2.le, fun q a wf m2 h => absurd h (htake q a wf m2), fun m2 hm2 f hf => ?_⟩
  have hc := hctl m2 hm2
  subst hm2
  change m2.stk = _ at hst
  rw [hst] at hf
  simp only [List.head?_cons, Option.some.injEq] at hf
  subst hf
  exact ⟨(g4F hg').cs2, hc⟩

/-- Verify l. 20 with an empty centre: the R4 reset `[r4go w, r4fin]` does not raise the rank. -/
theorem good_r4 (N Δ : ℕ) (m : Mem) (rest : List Fr) (v : NView) (w : Bool) (m' : Mem)
    (hs : m.stk = Fr.vBack 0 :: rest) (hI : Inv m) (hF : FirstOK N Δ v m)
    (htok : tok v none = 0) (hst : m'.stk = [Fr.r4go w, Fr.r4fin]) (hmap : m'.map = m.map)
    (hab : m'.abort = m.abort) : FrameGood N Δ m (.ctl m') := by
  have hnot : ¬ (m.sr1 = true ∧ m.sr2 = true) := by
    rintro ⟨h1, h2⟩
    have := hF.2 (by rw [hs]; rfl) h1 h2
    unfold tok at htok; omega
  have hnew : rankA N Δ m' = cA N Δ * cP N + (if m.abort then 1 else 0) := by
    simp [rankA, hst, hab, isR4fin]
  have hold : cA N Δ * cP N + (if m.abort then 1 else 0) ≤ rankA N Δ m := by
    unfold rankA
    by_cases hr : m.stk.any isR4fin = true
    · simp only [hr, ↓reduceIte, le_refl]
    · simp only [hr, Bool.false_eq_true, ↓reduceIte]
      have hsr : (m.sr1 && m.sr2) = true ↔ (m.sr1 = true ∧ m.sr2 = true) := by simp
      have hsr' : ¬ ((m.sr1 && m.sr2) = true) := fun h => hnot (hsr.mp h)
      simp only [hsr', Bool.false_eq_true, ↓reduceIte]
      rw [cE]
      generalize cA N Δ * cP N = X
      split_ifs <;> omega
  obtain ⟨hI1, -⟩ := hI
  have hmem : ∀ f, f ∈ m'.stk → f = Fr.r4go w ∨ f = Fr.r4fin := by
    intro f hf; rw [hst] at hf; simpa using hf
  change Inv m' ∧ rankA N Δ m' ≤ rankA N Δ m ∧ _ ∧ _
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, by rw [hnew]; exact hold, ?_, ?_⟩
  · rw [hmap]; exact hI1
  · rw [hst]; simp [isTop]
  · rw [hst]; simp [csOK, isCs]
  · rw [hst]; simp [isB]
  · intro x p hx; rcases hmem _ hx with h | h <;> cases h
  · intro u l hx; rcases hmem _ hx with h | h <;> cases h
  · rw [hst]; simp [isMid, isBChk]
  · intro j hj; rcases hmem _ hj with h | h <;> cases h
  · rw [hst]; simp [isCore]
  · intro _
    refine ⟨fun j hj => ?_, fun x hx => ?_, fun f hf => ?_⟩
    · rcases hmem _ hj with h | h <;> cases h
    · rcases hmem _ hx with h | h <;> cases h
    · rcases hmem _ hf with h | h <;> subst h <;> simp [isMid, isCsT, isIni0]
  · rw [hst]; simp [isCs]
  · refine ⟨fun h0 => ?_, fun x hx => ?_⟩
    · rcases hmem _ h0 with h | h <;> cases h
    · rcases hmem _ hx with h | h <;> cases h
  · refine ⟨fun x h hx => ?_, fun pre post hpp => ?_⟩
    · rcases hmem _ hx with h | h <;> cases h
    · have : Fr.mainLoop ∈ m'.stk := by rw [hpp]; simp
      rcases hmem _ this with h | h <;> cases h
  · intro q a wf m2 h; cases h
  · intro m2 hm2 f hf
    cases hm2
    rw [hst] at hf
    simp only [List.head?_cons, Option.some.injEq] at hf
    subst hf
    simp [isCs2]

/-- **Lemma 6 (p. 40), Verify frames.** If the memory `m` (stack `fr :: rest`) satisfies `Inv`
and `FirstOK N Δ v m`, and `frGroup fr = 4`, then the result of `step1` on `fr` (run on the
stack `rest`) is `FrameGood`. Cases (Alg. 4, p. 36): `vStart`, `vH`, `vSr`, `vSrWait`, `vLoop`,
`vOther`, `vH13` push only neutral frames (`good_neutral`); `vFwd j` with `|β| ≤ j` becomes
`vBack |β|` (`good_swap`, not `vBack 0` since `|β| ≥ 1` by `Inv`), otherwise moves and pushes
`vFwd (j+1)`; `vBack 0` with an empty centre is the R4 trigger (`good_r4`, using `FirstOK`),
with `pos, neg < Kb` becomes `vLoop` (`good_swap`), otherwise takes the centre token, which is
not a port take (`swap4`, `good_neutral`, `good_congr`); `vBack (j+1)` moves and becomes
`vBack j` (an `act` result, so the control clause is vacuous). -/
theorem step1_good_verify (N Δ : ℕ) (v : NView) (m : Mem) (fr : Fr) (rest : List Fr)
    (hs : m.stk = fr :: rest) (hI : Inv m) (hF : FirstOK N Δ v m) (hg : frGroup fr = 4) :
    FrameGood N Δ m (step1 N Δ v { m with stk := rest } fr) := by
  have hB : 1 ≤ m.ex.beta.length := hI.2.2.2.1 (by rw [hs]; simp [(g4F hg).b])
  cases fr
  all_goals first
    | (exfalso; simp [frGroup] at hg; done)
    | skip
  case vStart =>
    simp only [step1]
    exact good_neutral N Δ m _ rest [Fr.home, Fr.vH] _ hs hI rfl rfl
      (by simp [isNeutral, isScanF]) rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      (by intro _ _ _ _ h; cases h)
  case vH =>
    simp only [step1]
    split_ifs
    · exact good_neutral N Δ m _ rest [Fr.vH] _ hs hI rfl rfl
        (by simp [isNeutral, isScanF]) rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        (by intro _ _ _ _ h; cases h)
    · exact good_neutral N Δ m _ rest [Fr.vSr] _ hs hI rfl rfl
        (by simp [isNeutral, isScanF]) rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        (by intro _ _ _ _ h; cases h)
  case vSr =>
    simp only [step1]
    split_ifs
    · exact good_neutral N Δ m _ rest [Fr.route [primP { m with stk := rest }], Fr.vLoop] _ hs
        hI rfl rfl (by simp [isNeutral, isScanF]) rfl
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (by intro _ _ _ _ h; cases h)
    · exact good_neutral N Δ m _ rest [Fr.vSrWait] _ hs hI rfl rfl
        (by simp [isNeutral, isScanF]) rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        (by intro _ _ _ _ h; cases h)
  case vSrWait =>
    simp only [step1]
    split_ifs
    · exact good_neutral N Δ m _ rest [Fr.vSrWait] _ hs hI rfl rfl
        (by simp [isNeutral, isScanF]) rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        (by intro _ _ _ _ h; cases h)
    · exact good_neutral N Δ m _ rest [Fr.vH] _ hs hI rfl rfl
        (by simp [isNeutral, isScanF]) rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        (by intro _ _ _ _ h; cases h)
  case vLoop =>
    simp only [step1]
    split_ifs
    · exact good_neutral N Δ m _ rest [Fr.home, Fr.route [1], Fr.vOther, Fr.home, Fr.vH13] _
        hs hI rfl rfl (by simp [isNeutral, isScanF]) rfl
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (by intro _ _ _ _ h; cases h)
    · exact good_neutral N Δ m _ rest [Fr.home, Fr.vH13] _ hs hI rfl rfl
        (by simp [isNeutral, isScanF]) rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        (by intro _ _ _ _ h; cases h)
  case vOther =>
    simp only [step1]
    split_ifs
    · exact good_neutral N Δ m _ rest [Fr.vOther] _ hs hI rfl rfl
        (by simp [isNeutral, isScanF]) rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        (by intro _ _ _ _ h; cases h)
    · exact good_neutral N Δ m _ rest [] _ hs hI rfl rfl
        (by simp) rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        (by intro _ _ _ _ h; cases h)
  case vH13 =>
    simp only [step1]
    split_ifs
    · exact good_neutral N Δ m _ rest [Fr.vH13] _ hs hI rfl rfl
        (by simp [isNeutral, isScanF]) rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        (by intro _ _ _ _ h; cases h)
    · split
      · exact good_neutral N Δ m _ rest [Fr.vH13] _ hs hI rfl rfl
          (by simp [isNeutral, isScanF]) rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
          (by intro _ _ _ _ h; cases h)
      · exact good_neutral N Δ m _ rest [Fr.vFwd 0] _ hs hI rfl rfl
          (by simp [isNeutral, isScanF]) rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
          (by intro _ _ _ _ h; cases h)
  case vFwd j =>
    simp only [step1]
    split_ifs
    · exact good_swap N Δ m _ (Fr.vBack m.ex.beta.length) rest _ hs hI rfl rfl rfl
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (by intro _ _ _ _ h; cases h)
        (fun _ _ h => by have := Fr.vBack.inj h; omega)
    · exact good_swap N Δ m _ (Fr.vBack m.ex.beta.length) rest _ hs hI rfl rfl rfl
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (by intro _ _ _ _ h; cases h)
        (fun _ _ h => by have := Fr.vBack.inj h; omega)
    · exact good_neutral N Δ m _ rest [Fr.vFwd (j + 1)] _ hs hI rfl rfl
        (by simp [isNeutral, isScanF]) rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        (by intro _ _ _ _ h; cases h)
  case vBack j =>
    simp only [step1]
    split_ifs with h0 h1 h2
    · subst h0
      exact good_r4 N Δ m rest v _ _ hs hI hF h1 rfl rfl rfl
    · exact good_swap N Δ m _ Fr.vLoop rest _ hs hI rfl rfl rfl
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (by intro _ _ _ _ h; cases h)
        (fun _ _ h => by cases h)
    · obtain ⟨hI0, hr0⟩ := swap4 N Δ m { m with stk := Fr.vH :: rest } _ Fr.vH rest hs rfl hI
        rfl rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      exact good_congr hr0 (good_neutral N Δ { m with stk := Fr.vH :: rest } Fr.vH rest [] _
        rfl hI0 rfl rfl (by simp) rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        (by intro _ _ _ _ h; cases h))
    · exact good_swap N Δ m _ (Fr.vBack (j - 1)) rest _ hs hI rfl rfl rfl
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (by intro _ _ _ _ h; cases h)
        (fun _ h => by cases h)

end MobilityMatters.Survey.BlackHoleSearch.TokensProtocolAgentRankVerify

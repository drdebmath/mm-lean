module

public import MobilityMatters.Survey.BlackHoleSearch.Shared.Helpers14
public import MobilityMatters.Survey.BlackHoleSearch.TokensFMovesInv

@[expose] public section

/-!
# `dobrevProtocolF`, Lemma 9 invariant: Grab-Token, Suspend and Wake-Up frames keep it (hub #3364 split)

Source: Dobrev, Flocchini, Královič, Santoro, TCS 472 (2013): Alg. 5–7 (pp. 36–37), R1 (p. 32), Lemma 9's proof
(p. 40). Frames `grab0–grab3, sus0–sus5, wk0, wk1` interpreted by `TokensProtocolFaithful.step1F` keep the location-typed
invariant `TokensFMovesInv.AgOK` (`StepPresF`: a `.ctl` result is `AgOK`, an `.act` result is
`AgOKB` and every move is valid and is the cautious step, a `SafeStep`, or Grab-Token l. 4).
Any view consistent with the location (any tokens, any carried count). If a statement is false
for these frames, post the counterexample memory: the invariant (`FPre`/`FExit` of the frame)
is to be corrected in `TokensFMovesInv` by its holder, not worked around.

Proof (against the invariant as corrected on 11 Dec 2026 by #3366: `StkOK _ [] = False`,
`AgOK` carries the R-G grammar `Good`). These frames are not Initialize frames, so `KnowsSr`
gives a known storeroom (`sr1 ∨ sr2`) and the move from H by `primP` is a `SafeStep`; `AbortCtx`
gives `abort = false`. Moves back to H follow the one-record trace (`TraceBack`, `back_home`).
Grab-Token l. 4 (`grab2`, to the other storeroom) is the third clause of `ResOK`. A frame that
pops itself (`grab0` with a carried token, `wk0`, `wk1`, `sus5`) exposes a stack that `Good`
types (`IsX`/`IsW`, or `[mainLoop]` under Suspend): `good_isX`, `topCtx_isX`. R-A in `grab3`
replaces the stack by `[r4wake _, r4fin]` with both storerooms marked.

| source | Lean name | status |
|---|---|---|
| Alg. 5–7 (pp. 36–37) | `stepPresF_grab` | PROVED |
| R1 / one-step trace back to H | `back_home` | PROVED |
-/

namespace MobilityMatters.Survey.BlackHoleSearch.TokensFStepGrab
open MobilityMatters.Assemble.BlackHole
open MobilityMatters.Papers.BlackHoleModel hiding Protocol
open TokenPlaces TokensProtocolImplementation TokensProtocolFaithful TokensFMovesInv TokensFStep

/-! ## Ports and links -/

/-- One step from H, the trace's back port is valid and leads to H. -/
theorem back_home {w : GraphInst} {b z : Fin w.n} {s : ℕ × ℕ}
    (h : TokensProtocolTraceSound.TraceBack w b z [s]) :
    s.2 < w.G.degree z ∧ nb w z s.2 = w.h ∧ nb w z s.2 ≠ b := by
  obtain ⟨y, o, -, ho, hyz, hr, hyb, hy⟩ := h
  have hy' : y = w.h := hy
  subst hyz
  have hv := w.G.rev_valid y o ho
  rw [← hr]
  have hn : nb w (w.G.nbr y o) (w.G.rev y o).val = y := by
    rw [nb_eq hv]
    simpa using w.G.rev_spec y o ho
  refine ⟨hv, hn.trans hy', ?_⟩
  rw [hn]
  exact hyb

/-- The primary storeroom port `primP M` (`0` if `sr1`, else `1`) is a valid port of H, since H
has at least two ports (`two_le_degree_home`). -/
theorem prim_lt (w : GraphInst) (M : Mem) : primP M < w.G.degree w.h := by
  have := two_le_degree_home w
  unfold primP
  split <;> omega

/-- With a known storeroom, the move from H by `primP` is safe. -/
theorem safe_prim {w : GraphInst} {b : Fin w.n} {M : Mem} (hsr : M.sr1 = true ∨ M.sr2 = true) :
    SafeStep w b M w.h (primP M) := by
  refine ⟨prim_lt w M, Or.inr ⟨rfl, ?_⟩⟩
  unfold primP
  by_cases h1 : M.sr1 = true
  · simp [h1]
  · have h2 : M.sr2 = true := hsr.resolve_left h1
    simp [h1, h2]

/-- With the one-record trace `[s]`, the port back towards H (`backP`) is the record's entry
port `s.2`. Used by `grab1`, `grab3`, `sus1` and `wk1` to name their move back to H. -/
theorem backP_of {M : Mem} {s : ℕ × ℕ} (h : M.trace = [s]) : backP M = s.2 := by
  simp [backP, h]

/-! ## Memories that agree on what the stack typing reads -/

/-- Transport of a typing of the stack `r` at every location from `m` to a `Same` memory `M`.
Used for the stack below the running frame when the frame changes only `stk`, `pending` or
`trace`. -/
theorem stkOK_of_same {w : GraphInst} {b : Fin w.n} {φ : ℕ → Fin w.n} {m M : Mem} {r : List Fr}
    (hs : Same M m) (h : ∀ l', StkOK w b m φ l' r) (l' : Loc w) : StkOK w b M φ l' r :=
  (stkOK_same hs φ r l').2 (h l')

/-- The stack `[mainLoop]` is typed at every location: `FPre .mainLoop` is `True` and
`FExit .mainLoop` is `False`, so the empty stack below it is never reached. -/
theorem stk_main {w : GraphInst} {b : Fin w.n} {M : Mem} {φ : ℕ → Fin w.n} {l : Loc w} :
    StkOK w b M φ l [.mainLoop] := by
  simp [StkOK, FPre, FExit]

/-! ## The stacks below Grab-Token and Wake-Up -/

/-- A stack allowed below Grab-Token (`IsX`: a stack below Wake-Up, `[r4wake _, r4fin]` or
`[mainLoop]`) satisfies the R-G grammar `Good` by itself, so a Grab-Token or Wake-Up frame that
pops itself (`grab0` with a carried token, `wk0`, `wk1`) leaves a `Good` stack. -/
theorem good_isX {r : List Fr} (h : TokensInterpreterGoodIni.IsX r) :
    TokensInterpreterGoodIni.Good r := by
  rcases h with (⟨ps, l, c, rfl, hc⟩ | rfl) | ⟨wk, rfl⟩ | rfl
  · exact Or.inl ⟨ps, l, c, rfl, hc⟩
  · exact rfl
  · exact rfl
  · exact rfl

/-- A stack allowed below Grab-Token has no `cs0` on top, so `TopCtx` holds of it trivially. -/
theorem topCtx_isX {w : GraphInst} {M : Mem} {φ : ℕ → Fin w.n} {l : Loc w} {r : List Fr}
    (h : TokensInterpreterGoodIni.IsX r) : TopCtx w M φ l r := by
  rcases h with (⟨_, _, _, rfl, -⟩ | rfl) | ⟨_, rfl⟩ | rfl <;> trivial

/-! ## Building the invariant -/

/-- A `wait` result whose memory is `AgOK` with `abort = false` is `ResOK` (there is no move to
check). -/
theorem res_wait {w : GraphInst} {b z : Fin w.n} {e : Option ℕ} {o : Option (Bool × Option ℕ)}
    {wf : List (Option ℕ)} {M : Mem} (h : AgOK w b z e M) (hab : M.abort = false) :
    ResOK w b z e (.act o .wait wf M) :=
  by
    simp only [ResOK]
    exact ⟨fun _ => ⟨h, hab⟩, fun p hp => by cases hp⟩

/-- A `go p` result is `ResOK` when `p` (given as `p'`, e.g. `backP m` rewritten by `hpp`) is a
valid port of `z`, the move is the cautious step (`o = some (true, some p')`), a `SafeStep` or
Grab-Token l. 4 (from H by `1 - primP M` with `grab3` on top), and the arrival memory is `AgOKB`
whenever the far end is not Bh. -/
theorem res_go {w : GraphInst} {b z : Fin w.n} {e : Option ℕ} {o : Option (Bool × Option ℕ)}
    {wf : List (Option ℕ)} {M : Mem} {p p' : ℕ} (hpp : p = p') (hp : p' < w.G.degree z)
    (hmv : o = some (true, some p') ∨ SafeStep w b M z p' ∨
      (z = w.h ∧ p' = 1 - primP M ∧ M.stk.head? = some .grab3))
    (har : nb w z p' ≠ b → AgOKB w b (nb w z p') (some (rv w z p'))
      (arriveE (some (rv w z p')) { M with pending := some p' })) :
    ResOK w b z e (.act o (.go p) wf M) := by
  subst hpp
  simp only [ResOK]
  refine ⟨fun h => (by cases h), fun q hq => ?_⟩
  cases hq
  exact ⟨hp, hmv, har⟩

/-- From H with an empty trace, the move by `primP M` arrives at the primary storeroom with the
one-record trace (`SrAt`). -/
theorem srAt_arrive {w : GraphInst} {M : Mem} {e : Option ℕ} {tr : List (ℕ × ℕ)}
    (htr : tr = []) : SrAt w M (stepL w ⟨w.h, e, tr⟩ (primP M)) := by
  subst htr
  exact ⟨rfl, rfl⟩

/-- From H with an empty trace, the move by `1 - primP M` (Grab-Token l. 4) arrives at the other
storeroom with the one-record trace (`OtherAt`). -/
theorem otherAt_arrive {w : GraphInst} {M : Mem} {e : Option ℕ} {tr : List (ℕ × ℕ)}
    (htr : tr = []) : OtherAt w M (stepL w ⟨w.h, e, tr⟩ (1 - primP M)) := by
  subst htr
  exact ⟨rfl, rfl⟩

/-- With the one-record trace `[s]` and `nb w z s.2 = H`, the move by `s.2` arrives at H with an
empty trace (`HomeAt`): `arriveTr` drops the record. -/
theorem home_arrive {w : GraphInst} {z : Fin w.n} {s : ℕ × ℕ} {e : Option ℕ}
    {tr : List (ℕ × ℕ)} (htr : tr = [s]) (hh : nb w z s.2 = w.h) :
    HomeAt (stepL w ⟨z, e, tr⟩ s.2) := by
  subst htr
  exact ⟨hh, by simp [stepL, arriveTr]⟩

/-- The Grab-Token, Suspend and Wake-Up frames keep the invariant. -/
theorem stepPresF_grab (w : GraphInst) (b : Fin w.n) (hb : b ≠ w.h) (N Δ : ℕ) (f : Fr)
    (hf : grpGrab f = true) : StepPresF w b N Δ f := by
  intro z e m rest v hok htb hstk _ _
  obtain ⟨hzb, hE, hg, hks, hac, φ, hts, hst, -⟩ := hok
  rw [hstk] at hg hst
  have hsr : m.sr1 = true ∨ m.sr2 = true := by
    by_contra hc
    simp only [not_or, Bool.not_eq_true] at hc
    have h1 := (hks hc.1 hc.2).1 f (by rw [hstk]; exact List.mem_cons_self ..)
    cases f <;> simp [grpGrab, iniFr] at hf h1
  have hab : m.abort = false := by
    cases h : m.abort
    · rfl
    · obtain ⟨f', r', h1, h2⟩ := hac h
      rw [hstk] at h1
      simp only [List.cons.injEq] at h1
      obtain ⟨rfl, rfl⟩ := h1
      cases f <;> simp [grpGrab, abortFr] at hf h2
  obtain ⟨hpre, hex⟩ := hst
  cases f
  case grab0 =>
    have hR : ∀ l', StkOK w b m φ l' rest := fun l' => hex l' trivial
    have hx : TokensInterpreterGoodIni.IsX rest := hg
    obtain ⟨hz, htr⟩ : z = w.h ∧ m.trace = [] := hpre
    subst hz
    change ResOK w b w.h e (step1 N Δ v { m with stk := rest } .grab0)
    simp only [step1]
    split
    · exact agOK_mk hzb hE (good_isX hx) hsr hab φ hts
        (stkOK_of_same (by exact ⟨rfl, rfl, rfl, rfl, rfl⟩) hR _) (topCtx_isX hx)
    · split
      · exact res_wait (agOK_mk hzb hE (good_isX hx) hsr hab φ hts
          (stkOK_of_same (by exact ⟨rfl, rfl, rfl, rfl, rfl⟩) hR _) (topCtx_isX hx)) hab
      · refine res_go (p' := primP m) rfl (prim_lt w m) (Or.inr (Or.inl (safe_prim hsr)))
          (fun hnb => agOKB_move (e := e) (prim_lt w m) hzb hnb hx hsr hab φ hts ?_ trivial)
        exact ⟨srAt_arrive htr, fun l' _ => stkOK_of_same (by exact ⟨rfl, rfl, rfl, rfl, rfl⟩) hR l'⟩
  case grab1 =>
    have hR : ∀ l', StkOK w b m φ l' rest := fun l' => hex l' trivial
    have hx : TokensInterpreterGoodIni.IsX rest := hg
    have htr : m.trace = [(primP m, rv w w.h (primP m))] := hpre.2
    generalize (primP m, rv w w.h (primP m)) = s at htr
    rw [htr] at htb
    obtain ⟨hp, hh, hnb⟩ := back_home htb
    change ResOK w b z e (step1 N Δ v { m with stk := rest } .grab1)
    simp only [step1]
    split
    · exact res_wait (agOK_mk hzb hE (good_isX hx) hsr hab φ hts
          (stkOK_of_same (by exact ⟨rfl, rfl, rfl, rfl, rfl⟩) hR _) (topCtx_isX hx)) hab
    · refine res_go (by exact backP_of htr) hp (Or.inr (Or.inl ⟨hp, Or.inl hnb⟩))
        (fun _ => agOKB_move (e := e) hp hzb hnb hx hsr hab φ hts ?_ trivial)
      exact ⟨home_arrive htr hh, fun l' _ => stkOK_of_same (by exact ⟨rfl, rfl, rfl, rfl, rfl⟩) hR l'⟩
  case grab2 =>
    have hR : ∀ l', StkOK w b m φ l' rest := fun l' => hex l' trivial
    have hx : TokensInterpreterGoodIni.IsX rest := hg
    obtain ⟨hz, htr⟩ : z = w.h ∧ m.trace = [] := hpre
    subst hz
    have h2 := two_le_degree_home w
    have hp : 1 - primP m < w.G.degree w.h := by omega
    change ResOK w b w.h e (step1 N Δ v { m with stk := rest } .grab2)
    simp only [step1]
    split
    · exact res_wait (agOK_mk hzb hE (good_isX hx) hsr hab φ hts
          (stkOK_of_same (by exact ⟨rfl, rfl, rfl, rfl, rfl⟩) hR _) (topCtx_isX hx)) hab
    · refine res_go (p' := 1 - primP m) rfl hp (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))
        (fun hnb => agOKB_move (e := e) hp hzb hnb hx hsr hab φ hts ?_ trivial)
      exact ⟨otherAt_arrive htr, fun l' _ => stkOK_of_same (by exact ⟨rfl, rfl, rfl, rfl, rfl⟩) hR l'⟩
  case grab3 =>
    have hR : ∀ l', StkOK w b m φ l' rest := fun l' => hex l' trivial
    have hx : TokensInterpreterGoodIni.IsX rest := hg
    have htr : m.trace = [(1 - primP m, rv w w.h (1 - primP m))] := hpre.2
    generalize (1 - primP m, rv w w.h (1 - primP m)) = s at htr
    rw [htr] at htb
    obtain ⟨hp, hh, hnb⟩ := back_home htb
    simp only [step1F]
    split
    · split <;> split
      all_goals first
        | exact res_wait (agOK_mk hzb hE (good_isX hx) hsr hab φ hts
            (stkOK_of_same (by exact ⟨rfl, rfl, rfl, rfl, rfl⟩) hR _) (topCtx_isX hx)) hab
        | (refine res_wait (agOK_mk hzb hE ?_ ?_ hab φ hts ?_ ?_) hab
           · exact rfl
           · exact Or.inl rfl
           · simp [StkOK, FPre, FExit]
           · trivial)
    · refine res_go (by exact backP_of htr) hp (Or.inr (Or.inl ⟨hp, Or.inl hnb⟩))
        (fun _ => agOKB_move (e := e) hp hzb hnb hx hsr hab φ hts ?_ trivial)
      exact ⟨home_arrive htr hh, fun l' _ => stkOK_of_same (by exact ⟨rfl, rfl, rfl, rfl, rfl⟩) hR l'⟩
  case sus0 =>
    have hr : rest = [.mainLoop] := hg
    subst hr
    obtain ⟨hz, htr⟩ : z = w.h ∧ m.trace = [] := hpre
    subst hz
    change ResOK w b w.h e (step1 N Δ v { m with stk := [.mainLoop] } .sus0)
    simp only [step1]
    split
    · exact res_wait (agOK_mk hzb hE rfl hsr hab φ hts ⟨⟨rfl, htr⟩, fun _ _ => stk_main⟩ trivial) hab
    · split
      · exact res_wait (agOK_mk hzb hE rfl hsr hab φ hts ⟨⟨rfl, htr⟩, fun _ _ => stk_main⟩ trivial) hab
      · refine res_go (p' := primP m) rfl (prim_lt w m) (Or.inr (Or.inl (safe_prim hsr)))
          (fun hnb => agOKB_move (e := e) (prim_lt w m) hzb hnb rfl hsr hab φ hts ?_ trivial)
        exact ⟨srAt_arrive htr, fun _ _ => stk_main⟩
  case sus1 =>
    have hr : rest = [.mainLoop] := hg
    subst hr
    have htr : m.trace = [(primP m, rv w w.h (primP m))] := hpre.2
    generalize (primP m, rv w w.h (primP m)) = s at htr
    rw [htr] at htb
    obtain ⟨hp, hh, hnb⟩ := back_home htb
    change ResOK w b z e (step1 N Δ v { m with stk := [.mainLoop] } .sus1)
    simp only [step1]
    refine res_go (by exact backP_of htr) hp (Or.inr (Or.inl ⟨hp, Or.inl hnb⟩))
      (fun _ => agOKB_move (e := e) hp hzb hnb rfl hsr hab φ hts ?_ trivial)
    exact ⟨home_arrive htr hh, fun _ _ => stk_main⟩
  case sus2 =>
    have hr : rest = [.mainLoop] := hg
    subst hr
    obtain ⟨hz, htr⟩ : z = w.h ∧ m.trace = [] := hpre
    subst hz
    change ResOK w b w.h e (step1 N Δ v { m with stk := [.mainLoop] } .sus2)
    simp only [step1]
    split
    · exact agOK_mk hzb hE (Or.inr (Or.inr rfl)) hsr hab φ hts
        ⟨⟨rfl, htr⟩, fun _ _ => stk_main⟩ trivial
    · split
      · exact agOK_mk hzb hE (Or.inl ⟨rfl, rfl⟩) hsr hab φ hts
          ⟨⟨rfl, htr⟩, fun _ hl' => ⟨hl' rfl, fun _ _ => stk_main⟩⟩ trivial
      · refine res_go (p' := primP m) rfl (prim_lt w m) (Or.inr (Or.inl (safe_prim hsr)))
          (fun hnb => agOKB_move (e := e) (prim_lt w m) hzb hnb rfl hsr hab φ hts ?_ trivial)
        exact ⟨trivial, fun _ _ => stk_main⟩
  case sus3 =>
    have hr : rest = [.mainLoop] := hg
    subst hr
    obtain ⟨hz, htr⟩ : z = w.h ∧ m.trace = [] := hpre
    subst hz
    change ResOK w b w.h e (step1 N Δ v { m with stk := [.mainLoop] } .sus3)
    simp only [step1]
    split
    · exact agOK_mk hzb hE (Or.inr (Or.inr rfl)) hsr hab φ hts
        ⟨⟨rfl, htr⟩, fun _ _ => stk_main⟩ trivial
    · exact agOK_mk hzb hE rfl hsr hab φ hts ⟨⟨rfl, htr⟩, fun _ _ => stk_main⟩ trivial
  case sus4 =>
    have hr : rest = [.mainLoop] := hg
    subst hr
    obtain ⟨hz, htr⟩ : z = w.h ∧ m.trace = [] := hpre
    subst hz
    change ResOK w b w.h e (step1 N Δ v { m with stk := [.mainLoop] } .sus4)
    simp only [step1]
    split
    · exact agOK_mk hzb hE (Or.inr (Or.inr rfl)) hsr hab φ hts
        ⟨⟨rfl, htr⟩, fun _ _ => stk_main⟩ trivial
    · exact res_wait (agOK_mk hzb hE rfl hsr hab φ hts ⟨⟨rfl, htr⟩, fun _ _ => stk_main⟩ trivial) hab
  case sus5 =>
    have hr : rest = [.mainLoop] := hg
    subst hr
    change ResOK w b z e (step1 N Δ v { m with stk := [.mainLoop] } .sus5)
    simp only [step1]
    split
    · exact res_wait (agOK_mk hzb hE rfl hsr hab φ hts ⟨trivial, fun _ _ => stk_main⟩ trivial) hab
    · exact agOK_mk hzb hE rfl hsr hab φ hts stk_main trivial
  case wk0 =>
    have hR : ∀ l', StkOK w b m φ l' rest := fun l' => hex l' trivial
    have hw : TokensInterpreterGoodIni.IsW rest := hg
    have hx : TokensInterpreterGoodIni.IsX rest := Or.inl hw
    obtain ⟨hz, htr⟩ : z = w.h ∧ m.trace = [] := hpre
    subst hz
    change ResOK w b w.h e (step1 N Δ v { m with stk := rest } .wk0)
    simp only [step1]
    split
    · exact agOK_mk hzb hE (good_isX hx) hsr hab φ hts
        (stkOK_of_same (by exact ⟨rfl, rfl, rfl, rfl, rfl⟩) hR _) (topCtx_isX hx)
    · refine res_go (p' := primP m) rfl (prim_lt w m) (Or.inr (Or.inl (safe_prim hsr)))
        (fun hnb => agOKB_move (e := e) (prim_lt w m) hzb hnb hw hsr hab φ hts ?_ trivial)
      exact ⟨srAt_arrive htr, fun l' _ => stkOK_of_same (by exact ⟨rfl, rfl, rfl, rfl, rfl⟩) hR l'⟩
  case wk1 =>
    have hR : ∀ l', StkOK w b m φ l' rest := fun l' => hex l' trivial
    have hw : TokensInterpreterGoodIni.IsW rest := hg
    have hx : TokensInterpreterGoodIni.IsX rest := Or.inl hw
    have htr : m.trace = [(primP m, rv w w.h (primP m))] := hpre.2
    generalize (primP m, rv w w.h (primP m)) = s at htr
    rw [htr] at htb
    obtain ⟨hp, hh, hnb⟩ := back_home htb
    change ResOK w b z e (step1 N Δ v { m with stk := rest } .wk1)
    simp only [step1]
    split
    · exact agOK_mk hzb hE (good_isX hx) hsr hab φ hts
        (stkOK_of_same (by exact ⟨rfl, rfl, rfl, rfl, rfl⟩) hR _) (topCtx_isX hx)
    · refine res_go (by exact backP_of htr) hp (Or.inr (Or.inl ⟨hp, Or.inl hnb⟩))
        (fun _ => agOKB_move (e := e) hp hzb hnb (Or.inr (Or.inl ⟨rest, rfl, hw⟩)) hsr hab φ hts ?_ trivial)
      refine ⟨⟨?_, trivial⟩, fun _ _ => ⟨trivial, fun l'' hl'' =>
        ⟨hl'', fun l3 _ => stkOK_of_same (by exact ⟨rfl, rfl, rfl, rfl, rfl⟩) hR l3⟩⟩⟩
      show SafeStep w b _ (nb w z s.2) _
      rw [hh]
      exact safe_prim hsr
  all_goals exact absurd hf (by simp [grpGrab])

end MobilityMatters.Survey.BlackHoleSearch.TokensFStepGrab

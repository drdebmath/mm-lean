module

public import MobilityMatters.Survey.BlackHoleSearch.TokensFTokDebtDefs

@[expose] public section

/-!
# Token matching `TokDebt` for `dobrevProtocolF`: frames grab0–grab3, sus0–sus5, wk0, wk1 (hub #3381 split)

Source: Dobrev, Flocchini, Královič, Santoro, *Exploring an unknown dangerous graph using tokens*, TCS 472 (2013) 28–45: Alg. 5–7 (pp. 36–37). Contract approved on #3381 (11 Dec 2026). One frame of `step1F` on top of a
memory satisfying `LedgerPreC` in the world `b = nb h x` gives a result satisfying `LedgerRes`
against the start memory. The positional facts (`AgOK`, `FPre`, `KnowsSr`) are those of
`TokensFMovesInv`; the frame-by-frame `AgOK` preservation is `TokensFStepGrab`.

Proof. Below Grab-Token and Wake-Up frames the stack grammar (`IsX`) has no Verify-after-put
frame and no `grab1`/`cs1`/`cs2` on top (`isX_factsG`); Suspend frames sit on `[mainLoop]`.
`grab2`/`grab3` are bad frames, excluded by `FlagsBad`. `grab0`, `sus0`, `sus2`, `wk0` run at H
(`HomeAt`), and H is not P (`nb_home_neG`, no loops). `grab1` and `wk1` run at the primary
storeroom (`SrAt`), which is P because `FlagsBad` + `KnowsSr` give `primP = 1 - x`
(`primP_eq_of_badG`); so at `grab1` the view clause of `LedgerPreC` gives a centre token and
the take branch is the only one. The `sus0` put is at H, the `wk1` put at P.

| source | Lean name | status |
|---|---|---|
| Alg. 5–7 (pp. 36–37) | `ledgerFC_grab` | PROVED |
| contract statement | `ledgerF_grab` | PROVED from `ledgerFC_grab` |
| helpers | `flagsBad_pushG`, `claimInd_consG`, `claimInd_le_oneG`, `claimInd_grab1G`, `isX_factsG`, `nb_home_neG`, `primP_eq_of_badG` | PROVED |
-/

namespace MobilityMatters.Survey.BlackHoleSearch.TokensProtocolFTokDebt
open MobilityMatters.Assemble.BlackHole
open MobilityMatters.Papers.BlackHoleModel hiding Protocol
open TokenPlaces TokensProtocolImplementation TokensProtocolFaithful TokensFMovesInv

/-- **`FlagsBad` is preserved by a push.** If `M` keeps the storeroom flags of `m` (`h1`, `h2`),
its stack is `fs ++ rest`, `rest` is the stack below the top frame `f` of `m` (`hs`), and every
frame of `fs` has `badFr = false` (`hb`), then `FlagsBad x M`: the frames of `fs` are checked by
`hb`, those of `rest` by `hfl`. Used for the `FlagsBad` clause of `LedgerRes` after every push in
`ledgerFC_grab` (the only clause of `LedgerRes` that every frame must re-establish). -/
theorem flagsBad_pushG {x : ℕ} {m M : Mem} {f : Fr} {rest : List Fr} (fs : List Fr)
    (hs : m.stk = f :: rest) (hfl : FlagsBad x m) (h1 : M.sr1 = m.sr1) (h2 : M.sr2 = m.sr2)
    (hst : M.stk = fs ++ rest) (hb : fs.any badFr = false) : FlagsBad x M := by
  refine ⟨by rw [h1, h2]; exact hfl.1, fun g hg => ?_⟩
  rw [hst] at hg
  rcases List.mem_append.1 hg with hg | hg
  · simpa using List.any_eq_false.1 hb g hg
  · exact hfl.2 g (by rw [hs]; exact List.mem_cons_of_mem _ hg)

/-- **A stack with an unclaimed top claims nothing.** If the head `g` of the stack is neither a
Verify-after-put frame (`depFr g = false`) nor `grab1`, and no frame of the tail `r` is a Verify
frame (`r.any depFr = false`), then `claimInd = 0`. Applied to the stacks that `grab0`, `sus*`,
`wk0` and `wk1` push, whose head is a Grab-Token, Suspend or Wake-Up frame other than `grab1`. -/
theorem claimInd_consG {M : Mem} (g : Fr) (r : List Fr) (hM : M.stk = g :: r)
    (hg : depFr g = false) (hg1 : g ≠ .grab1) (hr : r.any depFr = false) : claimInd M = 0 := by
  unfold claimInd
  rw [hM]
  split_ifs with h
  · exfalso
    rcases h with h | h
    · simp [List.any_cons, hg, hr] at h
    · exact hg1 (by simpa using h)
  · rfl

/-- **`claimInd` is an indicator.** The claim index is `0` or `1`: one agent claims at most one
token. Used to bound the claim index of a pushed stack by `claimInd m + 1` in the `wk1` put
branch of `ledgerFC_grab`. -/
theorem claimInd_le_oneG (M : Mem) : claimInd M ≤ 1 := by
  unfold claimInd; split <;> omega

/-- **An agent at `grab1` claims the token.** `grab1` on top of the stack gives `claimInd = 1`, so
the agent is counted in `claimers`. Used to read the view clause `0 < tok v none` of
`LedgerPreC` at `grab1`, where the take branch is then the only possible one. -/
theorem claimInd_grab1G {M : Mem} {r : List Fr} (hM : M.stk = .grab1 :: r) : claimInd M = 1 := by
  unfold claimInd; rw [hM]; simp

/-- **Facts about the stack below Grab-Token and Wake-Up** (`IsX`: a full loop tail, the R4 tail
`[r4wake w, r4fin]`, or `[mainLoop]`). Such a stack holds no Verify-after-put frame, and every
memory with this stack has no token out on a cautious-step link (`csTop = false`) and claims
nothing (`claimInd = 0`). These are the three facts `ledgerFC_grab` needs for the tail `rest`
below `grab0`, `grab1`, `wk0` and `wk1`. -/
theorem isX_factsG {r : List Fr} (h : TokensInterpreterGoodIni.IsX r) :
    r.any depFr = false ∧ ∀ M : Mem, M.stk = r → csTop M = false ∧ claimInd M = 0 := by
  simp only [TokensInterpreterGoodIni.IsX, TokensInterpreterGoodIni.IsW,
    TokensInterpreterGoodIni.IsT, TokensInterpreterGoodIni.IsC] at h
  rcases h with ((⟨ps, l, c, rfl, (⟨y, rfl⟩ | ⟨u, l', rfl⟩ | ⟨j, rfl⟩)⟩ | rfl) | ⟨w', rfl⟩ | rfl)
  all_goals
    refine ⟨by simp [depFr], fun M hM => ⟨?_, ?_⟩⟩
    · unfold csTop; rw [hM]
    · unfold claimInd; rw [hM]; simp [depFr]

/-- **H is not its own neighbour at ports `0` and `1`.** H has at least two ports
(`two_le_degree_home`), so `p ≤ 1` is a real port of H, and H has no loops (`noLoops`): the
neighbour `nb w w.h p` is another node. With `x ≤ 1` this gives `nb w w.h (1 - x) ≠ w.h`, i.e.
the other storeroom P is not H; it separates the H frames (`grab0`, `sus0`, `sus2`, `wk0`) from the
P frames (`grab1`, `wk1`) in `ledgerFC_grab`. -/
theorem nb_home_neG (w : GraphInst) {p : ℕ} (hp : p ≤ 1) : nb w w.h p ≠ w.h := by
  have h2 := two_le_degree_home w
  have hD : w.G.degree w.h ≤ w.D := w.G.degree_le w.h
  have hpD : p < w.D := by omega
  simp only [nb, hpD, ↓reduceDIte]
  exact w.noLoops w.h ⟨p, hpD⟩ (by simp only; omega)

/-- **The primary storeroom is P when the storeroom `x` is unknown.** If `x ≤ 1`, the agent does
not know the storeroom `nb h x` (`FlagsBad x m`), and it has left Initialize (a frame `g` of its
stack has `iniFr g = false`), then `primP m = 1 - x`. For `x = 0` this is `sr1 = false`; for
`x = 1`, `sr2 = false` and `KnowsSr` rules out `sr1 = false`, because then `g` would have to be an
Initialize frame. Used at `grab1` and `wk1` to place the agent at `nb w w.h (1 - x)` (`FPre`),
where the ledger expects it to claim the P token. -/
theorem primP_eq_of_badG {x : ℕ} {m : Mem} (hx : x ≤ 1) (hfl : FlagsBad x m) (hks : KnowsSr m)
    (g : Fr) (hg : g ∈ m.stk) (hgi : iniFr g = false) : primP m = 1 - x := by
  unfold primP
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hx with rfl | rfl
  · have h1 : m.sr1 = false := by simpa using hfl.1
    simp [h1]
  · have h2 : m.sr2 = false := by simpa using hfl.1
    cases h1 : m.sr1
    · exfalso
      have := (hks h1 h2).1 g hg
      rw [hgi] at this
      exact Bool.false_ne_true this
    · simp

/-- Frames grab0–grab3, sus0–sus5, wk0, wk1 keep the ledger contract under `LedgerPreC` (Alg. 5–7 (pp. 36–37)). -/
theorem ledgerFC_grab (w : GraphInst) (b : Fin w.n) (N Δ : ℕ) (f : Fr) (hf : grpGrab f = true) :
    LedgerPresFC w b N Δ f := by
  intro x z e m rest v hpre _ hs
  obtain ⟨hx, -, hag, hfl, -, -, -, -, hP⟩ := hpre
  have hg : TokensInterpreterGoodIni.Good (f :: rest) := hs ▸ good_of_agOK hag
  obtain ⟨-, -, -, hks, -, φ, -, hstk, -⟩ := hag
  rw [hs] at hstk
  have hF := hstk.1
  have hPh : nb w w.h (1 - x) ≠ w.h := nb_home_neG w (by omega)
  have hbad : badFr f = false := hfl.2 f (by rw [hs]; simp)
  have hcm : csTop m = false := by
    unfold csTop; rw [hs]
    cases f <;> first | rfl | simp [grpGrab] at hf
  cases f with
  | grab0 =>
    have hX : TokensInterpreterGoodIni.IsX rest := hg
    obtain ⟨hrd, hR⟩ := isX_factsG hX
    obtain ⟨hR1, hR2⟩ := hR { m with stk := rest } rfl
    have hz : z = w.h := hF.1
    have hm0 : claimInd m = 0 := claimInd_consG _ _ hs rfl nofun hrd
    show LedgerRes w x z v m (step1 N Δ v { m with stk := rest } .grab0)
    simp only [step1]
    split_ifs with h1 h2
    · simp only [LedgerRes]
      exact ⟨flagsBad_pushG [] hs hfl rfl rfl rfl rfl, by rw [hR2]; omega, hR1⟩
    · simp only [LedgerRes]
      refine ⟨flagsBad_pushG [] hs hfl rfl rfl rfl rfl, hcm, hR2, fun h => ?_⟩
      rw [hz] at h; exact absurd h.symm hPh
    · simp only [LedgerRes]
      exact ⟨flagsBad_pushG [.grab1] hs hfl rfl rfl rfl rfl, fun _ => by rw [hcm]; rfl,
        Or.inr ⟨hm0, hz, by omega, by omega, hcm⟩⟩
  | grab1 =>
    have hX : TokensInterpreterGoodIni.IsX rest := hg
    obtain ⟨_, hR⟩ := isX_factsG hX
    obtain ⟨_, hR2⟩ := hR { m with stk := rest } rfl
    have hm1 : claimInd m = 1 := claimInd_grab1G hs
    have hpr : primP m = 1 - x := primP_eq_of_badG hx hfl hks .grab1 (by rw [hs]; simp) rfl
    have hz : z = nb w w.h (1 - x) := by rw [← hpr]; exact hF.1
    have ht : 0 < tok v none := hP hz hm1
    show LedgerRes w x z v m (step1 N Δ v { m with stk := rest } .grab1)
    simp only [step1, ht, ↓reduceIte, LedgerRes]
    exact ⟨flagsBad_pushG [] hs hfl rfl rfl rfl rfl, hcm, hR2, fun _ => hm1⟩
  | grab2 => simp [badFr] at hbad
  | grab3 => simp [badFr] at hbad
  | wk0 =>
    have hX : TokensInterpreterGoodIni.IsX rest := Or.inl hg
    obtain ⟨hrd, hR⟩ := isX_factsG hX
    obtain ⟨hR1, hR2⟩ := hR { m with stk := rest } rfl
    show LedgerRes w x z v m (step1 N Δ v { m with stk := rest } .wk0)
    simp only [step1]
    split_ifs with h1
    · simp only [LedgerRes]
      exact ⟨flagsBad_pushG [] hs hfl rfl rfl rfl rfl, by rw [hR2]; omega, hR1⟩
    · simp only [LedgerRes]
      exact ⟨flagsBad_pushG [.wk1] hs hfl rfl rfl rfl rfl, fun _ => by rw [hcm]; rfl,
        Or.inl (by rw [claimInd_consG .wk1 rest rfl rfl nofun hrd]; omega)⟩
  | wk1 =>
    have hX : TokensInterpreterGoodIni.IsX rest := Or.inl hg
    obtain ⟨_, hR⟩ := isX_factsG hX
    obtain ⟨hR1, hR2⟩ := hR { m with stk := rest } rfl
    have hpr : primP m = 1 - x := primP_eq_of_badG hx hfl hks .wk1 (by rw [hs]; simp) rfl
    have hz : z = nb w w.h (1 - x) := by rw [← hpr]; exact hF.1
    show LedgerRes w x z v m (step1 N Δ v { m with stk := rest } .wk1)
    simp only [step1]
    split_ifs with h1
    · simp only [LedgerRes]
      exact ⟨flagsBad_pushG [] hs hfl rfl rfl rfl rfl, by rw [hR2]; omega, hR1⟩
    · simp only [LedgerRes]
      refine ⟨flagsBad_pushG [.route [primP { m with stk := rest }], .home, .grab0] hs hfl rfl rfl
        rfl rfl, Or.inr hz, rfl, ?_⟩
      simp only [hz, ↓reduceIte]
      have := claimInd_le_oneG (push { m with stk := rest }
        [.route [primP { m with stk := rest }], .home, .grab0])
      omega
  | sus0 | sus1 | sus2 | sus3 | sus4 | sus5 =>
    have hr : rest = [.mainLoop] := hg
    subst hr
    have z0 : ∀ (M : Mem) (g : Fr), M.stk = [g, .mainLoop] → depFr g = false → g ≠ .grab1 →
        claimInd M = 0 := fun M g h a c => claimInd_consG g _ h a c rfl
    have hm0 : claimInd m = 0 := z0 m _ hs rfl nofun
    have fl : ∀ (M : Mem) (fs : List Fr), M.sr1 = m.sr1 → M.sr2 = m.sr2 →
        M.stk = fs ++ [.mainLoop] → fs.any badFr = false → FlagsBad x M :=
      fun M fs h1 h2 h3 h4 => flagsBad_pushG fs hs hfl h1 h2 h3 h4
    first
    | (have hz : z = w.h := hF.1
       show LedgerRes w x z v m (step1 N Δ v { m with stk := [.mainLoop] } .sus0)
       simp only [step1]
       split
       · simp only [LedgerRes]
         exact ⟨fl _ [.sus0] rfl rfl rfl rfl, fun _ => by rw [hcm]; rfl,
           Or.inl (by rw [z0 _ .sus0 rfl rfl nofun]; omega)⟩
       · split
         · simp only [LedgerRes]
           exact ⟨fl _ [.sus0] rfl rfl rfl rfl, fun _ => by rw [hcm]; rfl,
             Or.inl (by rw [z0 _ .sus0 rfl rfl nofun]; omega)⟩
         · simp only [LedgerRes]
           exact ⟨fl _ [.sus1] rfl rfl rfl rfl, Or.inl hz, rfl,
             by rw [z0 _ .sus1 rfl rfl nofun]; omega⟩)
    | (show LedgerRes w x z v m (step1 N Δ v { m with stk := [.mainLoop] } .sus1)
       simp only [step1, LedgerRes]
       exact ⟨fl _ [.sus2] rfl rfl rfl rfl, fun _ => by rw [hcm]; rfl,
         Or.inl (by rw [z0 _ .sus2 rfl rfl nofun]; omega)⟩)
    | (have hz : z = w.h := hF.1
       show LedgerRes w x z v m (step1 N Δ v { m with stk := [.mainLoop] } .sus2)
       simp only [step1]
       split_ifs with h1 h2
       · simp only [LedgerRes]
         exact ⟨fl _ [.grab0] rfl rfl rfl rfl, by rw [z0 _ .grab0 rfl rfl nofun]; omega, rfl⟩
       · simp only [LedgerRes]
         exact ⟨fl _ [.scan 0 false true, .sus3] rfl rfl rfl rfl,
           by rw [claimInd_consG (.scan 0 false true) [.sus3, .mainLoop] rfl rfl nofun rfl]; omega,
           rfl⟩
       · simp only [LedgerRes]
         refine ⟨fl _ [.sus5] rfl rfl rfl rfl, hcm, z0 _ .sus5 rfl rfl nofun, fun h => ?_⟩
         rw [hz] at h; exact absurd h.symm hPh)
    | (show LedgerRes w x z v m (step1 N Δ v { m with stk := [.mainLoop] } .sus3)
       simp only [step1]
       split_ifs with h1
       · simp only [LedgerRes]
         exact ⟨fl _ [.grab0] rfl rfl rfl rfl, by rw [z0 _ .grab0 rfl rfl nofun]; omega, rfl⟩
       · simp only [LedgerRes]
         exact ⟨fl _ [.sus4] rfl rfl rfl rfl, by rw [z0 _ .sus4 rfl rfl nofun]; omega, rfl⟩)
    | (show LedgerRes w x z v m (step1 N Δ v { m with stk := [.mainLoop] } .sus4)
       simp only [step1]
       split_ifs with h1
       · simp only [LedgerRes]
         exact ⟨fl _ [.grab0] rfl rfl rfl rfl, by rw [z0 _ .grab0 rfl rfl nofun]; omega, rfl⟩
       all_goals
         simp only [LedgerRes]
         exact ⟨fl _ [.sus4] rfl rfl rfl rfl, fun _ => by rw [hcm]; rfl,
           Or.inl (by rw [z0 _ .sus4 rfl rfl nofun]; omega)⟩)
    | (show LedgerRes w x z v m (step1 N Δ v { m with stk := [.mainLoop] } .sus5)
       simp only [step1]
       split_ifs with h1
       · simp only [LedgerRes]
         exact ⟨fl _ [.sus5] rfl rfl rfl rfl, fun _ => by rw [hcm]; rfl,
           Or.inl (by rw [z0 _ .sus5 rfl rfl nofun]; omega)⟩
       · simp only [LedgerRes]
         exact ⟨fl _ [] rfl rfl rfl rfl,
           by rw [claimInd_consG .mainLoop [] rfl rfl nofun rfl]; omega, rfl⟩)
  | _ => simp [grpGrab] at hf

/-- The posted statement (contract #3381), from `ledgerFC_grab`. -/
theorem ledgerF_grab (w : GraphInst) (b : Fin w.n) (N Δ : ℕ) (f : Fr) (hf : grpGrab f = true) :
    LedgerPresF w b N Δ f :=
  ledgerPresF_of_C (ledgerFC_grab w b N Δ f hf)

end MobilityMatters.Survey.BlackHoleSearch.TokensProtocolFTokDebt

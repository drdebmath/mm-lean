module

public import MobilityMatters.Survey.BlackHoleSearch.TokensPortsInv

@[expose] public section

/-!
# Positional invariant of the Dobrev frames: main loop, home, route, scan, Initialize (hub #3182 split)

Each frame keeps `TokensPortsInv.AgentInv` and requests moves only through ports below the
degree (`TokensPortsInv.FrameOK`). Source: Dobrev, Flocchini, Královič, Santoro, TCS 472 (2013),
Alg. 1 (p. 32), Alg. 2 Initialize (p. 33), Alg. 6 l. 6 progress scan (p. 37); protocol `TokensProtocolImplementation.step1` (hub #16 as repaired by #3112).

| source | Lean name | status |
|---|---|---|
| Alg. 1 (p. 32), Alg. 2 Initialize (p. 33), Alg. 6 l. 6 progress scan (p. 37) | `frameOK_mainLoop` | PROVED |
| Alg. 1 (p. 32), Alg. 2 Initialize (p. 33), Alg. 6 l. 6 progress scan (p. 37) | `frameOK_home` | PROVED |
| Alg. 1 (p. 32), Alg. 2 Initialize (p. 33), Alg. 6 l. 6 progress scan (p. 37) | `frameOK_route` | PROVED |
| Alg. 1 (p. 32), Alg. 2 Initialize (p. 33), Alg. 6 l. 6 progress scan (p. 37) | `frameOK_scan` | PROVED |
| Alg. 1 (p. 32), Alg. 2 Initialize (p. 33), Alg. 6 l. 6 progress scan (p. 37) | `frameOK_ini0` | PROVED |
| Alg. 1 (p. 32), Alg. 2 Initialize (p. 33), Alg. 6 l. 6 progress scan (p. 37) | `frameOK_ini1` | PROVED |

Helpers (PROVED): `ok_congr`/`ok_tr` (the stack condition reads only `map`, `ex`, `abort`,
`sr1`), `abort_push` (stale frames keep `AbortOK`), `tb_arrive` (the trace after a move through
a valid port, `arrive`), `post_go` (a move through a valid port keeps the invariant),
`ini0_post` (Alg. 2 cautious-step start), `ok_route_scan` (route to a map node, then scan it).
-/

namespace MobilityMatters.Survey.BlackHoleSearch.TokensPortsScan
open MobilityMatters.Assemble.BlackHole
open TokensProtocolImplementation TokensPortsInv

/-- The stack condition reads only `map`, `ex`, `abort` and `sr1` of the memory. -/
theorem ok_congr (w : GraphInst) (f : ℕ → Fin w.n) (m m' : Mem) (h1 : m'.map = m.map)
    (h2 : m'.ex = m.ex) (h3 : m'.abort = m.abort) (h4 : m'.sr1 = m.sr1) :
    ∀ (T : List Fr) (c : PCtx w), OK w f m c T ↔ OK w f m' c T := by
  obtain ⟨map, tr, pe, s1, s2, d1, fl, ab, ex, stk⟩ := m
  obtain ⟨map', tr', pe', s1', s2', d1', fl', ab', ex', stk'⟩ := m'
  simp only at h1 h2 h3 h4
  subst h1 h2 h3 h4
  intro T
  induction T with
  | nil => intro c; exact Iff.rfl
  | cons F T ih =>
    intro c
    obtain ⟨pos, ent, tr0⟩ := c
    cases F with
    | route ps =>
      cases ps with
      | nil => simp only [OK]; exact ih _
      | cons q qs =>
        cases pos with
        | none => simp only [OK, ih]
        | some x => simp only [OK, ih]
    | _ => simp only [OK, ih] <;> exact Iff.rfl

/-- Transport of the stack condition `OK` to a memory `m'` that agrees with `m` on `map`, `ex`,
`abort` and `sr1` (the forward direction of `ok_congr`). Used after every frame step that
changes only other fields (the stack, trace, pending move or flags such as `dang1`). -/
theorem ok_tr (w : GraphInst) (f : ℕ → Fin w.n) {m m' : Mem} {T : List Fr}
    {c : PCtx w} (h : OK w f m c T) (h1 : m'.map = m.map)
    (h2 : m'.ex = m.ex) (h3 : m'.abort = m.abort) (h4 : m'.sr1 = m.sr1) : OK w f m' c T :=
  (ok_congr w f m m' h1 h2 h3 h4 T c).mp h

/-- Replacing a frame by stale frames keeps `AbortOK`. -/
theorem abort_push (m : Mem) (F : Fr) (P T : List Fr) (hP : ∀ G ∈ P, StaleFr G)
    (hF1 : ∀ j, F ≠ .bChk j) (hF2 : ∀ l, F ≠ .ini1 l) (m' : Mem) (habm : m'.abort = m.abort)
    (hstk : m'.stk = P ++ T) (h : AbortOK { m with stk := F :: T }) : AbortOK m' := by
  intro ha
  rw [habm] at ha
  rcases h ha with ⟨j, T', hj⟩ | ⟨l, T', hl⟩ | hall
  · exact absurd (List.cons.inj hj).1 (hF1 j)
  · exact absurd (List.cons.inj hl).1 (hF2 l)
  · right; right
    intro G hG
    rw [hstk] at hG
    rcases List.mem_append.mp hG with hG | hG
    · exact hP G hG
    · exact hall G (List.mem_cons_of_mem _ hG)

/-- The trace after a move through port `q` (Alg. 1 bookkeeping, `arrive`). -/
theorem tb_arrive (w : GraphInst) (b x : Fin w.n) (q : ℕ) (m' : Mem) (hq : q < w.G.degree x)
    (hxb : x ≠ b) (htr : TokensProtocolTraceSound.TraceBack w b x m'.trace) :
    TokensProtocolTraceSound.TraceBack w b (nbrN w x q)
      (arriveE (some (revN w x q)) { m' with pending := some q }).trace := by
  have hqD : q < w.D := lt_of_lt_of_le hq (w.G.degree_le x)
  have hnew : ∀ t, TokensProtocolTraceSound.TraceBack w b x t →
      TokensProtocolTraceSound.TraceBack w b (nbrN w x q) ((q, revN w x q) :: t) := by
    intro t ht
    exact ⟨x, ⟨q, hqD⟩, rfl, hq, (nbrN_val w x ⟨q, hqD⟩).symm, (revN_val w x ⟨q, hqD⟩).symm,
      hxb, ht⟩
  obtain ⟨map, tr, pe, s1, s2, d1, fl, ab, ex, stk⟩ := m'
  simp only at htr
  cases tr with
  | nil => exact hnew [] htr
  | cons s t =>
    by_cases h : q = s.2
    · simp only [arriveE, arrive, h, ite_true]
      obtain ⟨y, o, -, ho, hnb, hrv, -, ht⟩ := htr
      have key := nbrN_revN w y o.val ho
      rw [nbrN_val, revN_val, hnb, hrv] at key
      rw [key]
      exact ht
    · simp only [arriveE, arrive, h, ite_false]
      exact hnew _ htr

/-- A move through a port below the degree, with the invariant at the far end. -/
theorem post_go (w : GraphInst) (b x : Fin w.n) (ent : Option ℕ) (o : Option (Bool × Option ℕ))
    (wf : List (Option ℕ)) (q : ℕ) (m' : Mem) (hq : q < w.G.degree x) (hxb : x ≠ b)
    (htr : TokensProtocolTraceSound.TraceBack w b x m'.trace) (hab : AbortOK m')
    (f : ℕ → Fin w.n) (hf : MapF w f m'.map)
    (hok : OK w f m' ⟨some (nbrN w x q), some (some (revN w x q)), none⟩ m'.stk) :
    StepPost w b x ent (.act o (.go q) wf m') := by
  refine ⟨hq, fun hnb => ⟨hnb, rfl, tb_arrive w b x q m' hq hxb htr, ?_, hab, f, hf, ?_⟩⟩
  · intro e he
    cases he
    exact revN_lt w x q hq
  · have h := ok_mono w f m' ⟨some (nbrN w x q), some (some (revN w x q)), none⟩
      ⟨some (nbrN w x q), some (some (revN w x q)),
        some (arriveE (some (revN w x q)) { m' with pending := some q }).trace⟩
      (Or.inr rfl) (Or.inr rfl) (Or.inl rfl) _ hok
    exact ok_tr w f h rfl rfl rfl rfl

/-- The cautious-step start of Initialize (Alg. 2, p. 33), for any memory with the map built. -/
theorem ini0_post (w : GraphInst) (b z : Fin w.n) (ent : Option ℕ) (v : NView) (M1 : Mem)
    (hzb : z ≠ b) (hpe : M1.pending = none)
    (htr : TokensProtocolTraceSound.TraceBack w b z M1.trace)
    (hen : ∀ e, ent = some e → e < w.G.degree z) (hab : M1.abort = false) (hstk : M1.stk = [])
    (f : ℕ → Fin w.n) (hf : MapF w f M1.map) (hne : M1.map ≠ []) :
    StepPost w b z ent (if 0 < tok v (some 0) ∧ 0 < tok v (some 1) then
        .act none .wait [some 0, some 1] (push M1 [.ini0])
      else
        let x := if tok v (some 0) = 0 then 0 else 1
        .ctl (push { M1 with dang1 := decide (x = 1) } [.cs0 x true, .ini1 x])) := by
  have hab' : ∀ M : Mem, M.abort = M1.abort → AbortOK M := by
    intro M hM ha
    rw [hM, hab] at ha
    cases ha
  split
  · refine ⟨hzb, hpe, htr, hen, hab' _ rfl, f, hf, ?_⟩
    show OK w f _ _ ([.ini0] ++ M1.stk)
    rw [hstk]
    exact ⟨rfl, Or.inl hne⟩
  · refine ⟨hzb, hpe, htr, hen, hab' _ rfl, f, hf, ?_⟩
    show OK w f _ _ ([.cs0 _ true, .ini1 _] ++ M1.stk)
    rw [hstk]
    refine ⟨z, rfl, ?_, hne⟩
    have h2 := degree_two_le w z
    split <;> omega

/-- The main loop frame (Alg. 1, p. 32) keeps the positional invariant: it is the only frame
on the stack, and its control step pushes `home`, `scan 0 false false`, `mainLoop`; the new
stack satisfies `OK` and the stale-abort condition `AbortOK` is kept. -/
theorem frameOK_mainLoop (w : GraphInst) : FrameOK w .mainLoop := by
  intro b N Δ z ent m T v hb hdeg hent ⟨hzb, hpe, htr, hen, hab, f, hf, hok⟩
  have hT : T = [] := hok
  subst hT
  refine ⟨hzb, hpe, htr, hen, abort_push m .mainLoop _ [] (by simp [StaleFr])
    (fun _ h => by cases h) (fun _ h => by cases h) _ rfl rfl hab, f, hf, ?_⟩
  exact ⟨fun _ => rfl, rfl, rfl⟩

/-- The `home` frame (return to H along the trace, Alg. 1 bookkeeping, p. 32) keeps the
positional invariant: with an empty trace the agent is at H and pops the frame; otherwise it
moves back through the head port of the trace, which is below the degree by `TraceBack`. -/
theorem frameOK_home (w : GraphInst) : FrameOK w .home := by
  intro b N Δ z ent m T v hb hdeg hent ⟨hzb, hpe, htr, hen, hab, f, hf, hok⟩
  have hT : OK w f { m with stk := .home :: T } (homeC w) T := hok
  have htr0 : TokensProtocolTraceSound.TraceBack w b z m.trace := htr
  cases htm : m.trace with
  | nil =>
    rw [htm] at htr0
    have hz : z = w.h := htr0
    simp only [step1]
    refine ⟨hzb, hpe, htr0, hen, abort_push m .home [] T (by simp)
      (fun _ h => by cases h) (fun _ h => by cases h) _ rfl rfl hab, f, hf, ?_⟩
    exact ok_mono w f _ (homeC w) _ (Or.inr (by simp [homeC, hz])) (Or.inl rfl)
      (Or.inr (by simp [homeC])) _ (ok_tr w f hT rfl rfl rfl rfl)
  | cons s t =>
    rw [htm] at htr0
    have htr1 := htr0
    obtain ⟨y, o, -, ho, hnb, hrv, -, -⟩ := htr0
    have hq : s.2 < w.G.degree z := by
      have := revN_lt w y o.val ho
      rwa [nbrN_val, revN_val, hnb, hrv] at this
    simp only [step1]
    refine post_go w b z ent none [] s.2 _ hq hzb htr1 (abort_push m .home [.home] T
      (by simp [StaleFr]) (fun _ h => by cases h) (fun _ h => by cases h) _ rfl rfl hab) f hf ?_
    exact ok_tr w f hT rfl rfl rfl rfl

/-- The `route ps` frame (walk to a map node along its safe-tree path, Alg. 1 l. 3, p. 32)
keeps the positional invariant: an empty route pops itself; otherwise the first port is below
the degree (the route is a real walk by `OK`) and the agent moves through it. -/
theorem frameOK_route (w : GraphInst) (ps : List ℕ) : FrameOK w (.route ps) := by
  intro b N Δ z ent m T v hb hdeg hent ⟨hzb, hpe, htr, hen, hab, f, hf, hok⟩
  cases ps with
  | nil =>
    have hT : OK w f { m with stk := .route [] :: T } ⟨some z, some ent, some m.trace⟩ T := hok
    exact ⟨hzb, hpe, htr, hen, abort_push m (.route []) [] T (by simp)
      (fun _ h => by cases h) (fun _ h => by cases h) _ rfl rfl hab, f, hf,
      ok_tr w f hT rfl rfl rfl rfl⟩
  | cons p ps =>
    obtain ⟨y, e, hw, hT⟩ : ∃ y e, walkTo w z none (p :: ps) = some (y, e) ∧
        OK w f { m with stk := .route (p :: ps) :: T } ⟨some y, some e, none⟩ T := hok
    have hp : p < w.G.degree z := by
      by_contra hcon
      simp [walkTo, hcon] at hw
    have hw' : walkTo w (nbrN w z p) (some (revN w z p)) ps = some (y, e) := by
      simpa [walkTo, hp] using hw
    refine post_go w b z ent none [] p _ hp hzb htr (abort_push m (.route (p :: ps)) [.route ps] T
      (by simp [StaleFr]) (fun _ h => by cases h) (fun _ h => by cases h) _ rfl rfl hab) f hf ?_
    cases ps with
    | nil =>
      simp only [walkTo, Option.some.injEq, Prod.mk.injEq] at hw'
      obtain ⟨rfl, rfl⟩ := hw'
      exact ok_tr w f hT rfl rfl rfl rfl
    | cons q qs =>
      exact ⟨y, e, hw', ok_tr w f hT rfl rfl rfl rfl⟩

/-- The route to a map node followed by the scan of that node. -/
theorem ok_route_scan (w : GraphInst) (f : ℕ → Fin w.n) (M : Mem) (c : PCtx w) (z : Fin w.n)
    (hc : c.pos = some z) (ps : List ℕ) (x : ℕ) (prog : Bool) (T : List Fr) (e : Option ℕ)
    (hw : walkTo w z none ps = some (f x, e)) (hx : x < M.map.length)
    (hpT : prog = false → T = [.mainLoop]) (hT : OK w f M (anyC w) T) :
    OK w f M c (.route ps :: .scan x true prog :: T) := by
  obtain ⟨pos, ent, tr⟩ := c
  simp only at hc
  subst hc
  cases ps with
  | nil =>
    simp only [walkTo, Option.some.injEq, Prod.mk.injEq] at hw
    exact ⟨hpT, hT, hx, by rw [hw.1]⟩
  | cons q qs => exact ⟨f x, e, hw, hpT, hT, hx, rfl⟩

/-- The `scan x here prog` frame (progress scan of the map, Alg. 1 and Alg. 6 l. 6, pp. 32, 37)
keeps the positional invariant: from H it routes to map node `x` (past the map it ends the scan,
terminates by the Alg. 1 test, or goes home to Suspend); at `f x` it looks for an unexplored
port without a token below the recorded degree, which `MapF` makes the real degree, and starts
a cautious step on it (or, in a progress scan, sets the flag and goes home). -/
theorem frameOK_scan (w : GraphInst) (x : ℕ) (here prog : Bool) :
    FrameOK w (.scan x here prog) := by
  intro b N Δ z ent m T v hb hdeg hent ⟨hzb, hpe, htr, hen, hab, f, hf, hok⟩
  obtain ⟨hpT, hT, hpos⟩ := hok
  have hab' : ∀ P : List Fr, (∀ G ∈ P, StaleFr G) → ∀ m' : Mem, m'.abort = m.abort →
      m'.stk = P ++ T → AbortOK m' := fun P hP m' h1 h2 =>
    abort_push m (.scan x here prog) P T hP (fun _ h => by cases h) (fun _ h => by cases h)
      m' h1 h2 hab
  have hT' : ∀ (M : Mem) (c : PCtx w), M.map = m.map → M.ex = m.ex → M.abort = m.abort →
      M.sr1 = m.sr1 → OK w f M c T := fun M c h1 h2 h3 h4 =>
    ok_mono w f M (anyC w) c (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) T (ok_tr w f hT h1 h2 h3 h4)
  cases here with
  | false =>
    have hz : z = w.h := by simpa using hpos
    subst hz
    by_cases hlen : m.map.length ≤ x
    · cases prog with
      | true =>
        simp only [step1, Bool.not_false, hlen, ↓reduceIte]
        exact ⟨hzb, hpe, htr, hen, hab' [] (by simp) _ rfl rfl, f, hf,
          hT' _ _ rfl rfl rfl rfl⟩
      | false =>
        by_cases hfin : m.map.length + 1 = N ∧ count0 m.map ≤ Δ
        · simp only [step1, Bool.not_false, hlen, hfin, ↓reduceIte]
          trivial
        · simp only [step1, Bool.not_false, hlen, hfin, ↓reduceIte]
          exact ⟨hzb, hpe, htr, hen, hab' [.home, .sus0] (by simp [StaleFr]) _ rfl rfl, f, hf,
            rfl, rfl, hT' _ _ rfl rfl rfl rfl⟩
    · have hx : x < m.map.length := by omega
      simp only [step1, Bool.not_false, hlen, ↓reduceIte]
      obtain ⟨⟨y, e⟩, hw, hy⟩ := Option.map_eq_some_iff.mp (walk_pathSteps w f m.map hf x hx)
      simp only at hy
      subst hy
      refine ⟨hzb, hpe, htr, hen, hab' [_, _] (by simp [StaleFr]) _ rfl rfl, f, hf, ?_⟩
      exact ok_route_scan w f _ _ w.h rfl _ x prog T e hw hx hpT (hT' _ _ rfl rfl rfl rfl)
  | true =>
    obtain ⟨hx, hz⟩ := hpos
    simp only [Option.some.injEq] at hz
    subst hz
    have hdx : (nodeAt m.map x).deg = w.G.degree (f x) := by
      rcases Nat.eq_zero_or_pos x with h0 | h0
      · subst h0
        rw [hf.1]
        exact hf.2.1 (List.ne_nil_of_length_pos hx)
      · exact (hf.2.2 x h0 hx).2.2.2.2
    simp only [step1, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    split
    · rename_i p hfind
      have hp : p < w.G.degree (f x) := by
        have := List.mem_of_find?_eq_some hfind
        rw [List.mem_range] at this
        omega
      cases prog with
      | true =>
        simp only [↓reduceIte]
        exact ⟨hzb, hpe, htr, hen, hab' [.home] (by simp [StaleFr]) _ rfl rfl, f, hf,
          hT' _ _ rfl rfl rfl rfl⟩
      | false =>
        have hT0 := hpT rfl
        subst hT0
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact ⟨hzb, hpe, htr, hen, hab' [_, _] (by simp [StaleFr]) _ rfl rfl, f, hf,
          f x, rfl, hp, rfl, rfl, hx⟩
    · exact ⟨hzb, hpe, htr, hen, hab' [_, _] (by simp [StaleFr]) _ rfl rfl, f, hf,
        hpT, hT' _ _ rfl rfl rfl rfl, rfl⟩

/-- The first Initialize frame `ini0` (Alg. 2, p. 33) keeps the positional invariant: at H it
builds the one-node map of H if needed, then waits while both ports `#1`, `#2` carry a token,
or starts the cautious step on a free one (`ini0_post`); ports `0`, `1` are below the degree
by `degree_two_le`. -/
theorem frameOK_ini0 (w : GraphInst) : FrameOK w .ini0 := by
  intro b N Δ z ent m T v hb hdeg hent ⟨hzb, hpe, htr, hen, hab, f, hf, hok⟩
  obtain ⟨hT, hpos⟩ := hok
  subst hT
  have habf : m.abort = false := by
    cases ha : m.abort with
    | false => rfl
    | true =>
      exfalso
      rcases hab ha with ⟨j, T', h⟩ | ⟨l, T', h⟩ | hall
      · simp at h
      · simp at h
      · exact hall .ini0 List.mem_cons_self
  refine ini0_post w b z ent v _ hzb ?_ ?_ hen ?_ ?_ f ?_ ?_
  · split <;> exact hpe
  · split <;> exact htr
  · split <;> exact habf
  · split <;> rfl
  · split
    · rename_i hE
      have hE' : m.map = [] := List.isEmpty_iff.mp hE
      have hz : z = w.h := by
        rcases hpos with h | h
        · exact absurd hE' h
        · simpa using h
      refine ⟨hf.1, fun _ => ?_, fun y hy hy1 => ?_⟩
      · simp [nodeAt, hdeg, hz]
      · simp at hy1
        omega
    · exact hf
  · split
    · simp
    · rename_i hE
      intro h
      exact hE (List.isEmpty_iff.mpr h)

/-- The second Initialize frame `ini1 x` (Alg. 2, p. 33) keeps the positional invariant: after
an abort of the cautious step it clears the flag and restarts `ini0`; otherwise it moves back
through the entry port, below the degree (port `0` when there is no entry), and pushes
`mainLoop`. -/
theorem frameOK_ini1 (w : GraphInst) (x : ℕ) : FrameOK w (.ini1 x) := by
  intro b N Δ z ent m T v hb hdeg hent ⟨hzb, hpe, htr, hen, hab, f, hf, hok⟩
  obtain ⟨hT, hne⟩ := hok
  subst hT
  cases ha : m.abort with
  | true =>
    simp only [step1, ↓reduceIte]
    exact ⟨hzb, hpe, htr, hen, fun h => by simp [push] at h, f, hf, rfl, Or.inl hne⟩
  | false =>
    simp only [step1, Bool.false_eq_true, ↓reduceIte]
    have hq : entryN v < w.G.degree z := by
      unfold entryN
      rw [hent]
      cases ent with
      | none => exact lt_of_lt_of_le (by norm_num) (degree_two_le w z)
      | some e => exact hen e rfl
    exact post_go w b z ent none [] (entryN v) _ hq hzb htr
      (fun h => by simp [push] at h) f hf rfl

end MobilityMatters.Survey.BlackHoleSearch.TokensPortsScan

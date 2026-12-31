module

public import MobilityMatters.Survey.BlackHoleSearch.Shared.Helpers14
public import MobilityMatters.Survey.BlackHoleSearch.TokensFMovesInv

@[expose] public section

/-!
# `dobrevProtocolF`, Lemma 9 invariant: Initialize and cautious-step frames keep it (hub #3364 split)

Source: Dobrev, Flocchini, Královič, Santoro, TCS 472 (2013): Alg. 2 (p. 33), R1 (p. 32), Alg. 7 (p. 37) and Lemma 9's
proof (p. 40). Frames `ini0, ini1, cs0, cs1, cs2, cs3` interpreted by `TokensProtocolFaithful.step1F` keep the location-typed
invariant `TokensFMovesInv.AgOK` (`StepPresF`: a `.ctl` result is `AgOK`, an `.act` result is
`AgOKB` and every move is valid and is the cautious step, a `SafeStep`, or Grab-Token l. 4).
Any view consistent with the location (any tokens, any carried count). If a statement is false
for these frames, post the counterexample memory: the invariant (`FPre`/`FExit` of the frame)
is to be corrected in `TokensFMovesInv` by its holder, not worked around.

| source | Lean name | status |
|---|---|---|
| Alg. 2 (p. 33) and R1 (p. 32) | `stepPresF_ini` | PROVED |
| graph facts used (rev of a valid port leads back) | `rv_lt`, `nb_nb_rv`, `entryOK_step` (`Shared/Helpers14`) | PROVED |
| the reversed trace is a safe walk from H (Alg. 7 return, R1) | `trace_walk` | PROVED |
| the typing reads only map, storeroom flags, abort, Explore registers | `stkOK_congr`, `stkOK_of` | PROVED |
| port and walk helpers | `lt_D`, `nb_of_lt`, `rv_of_lt`, `nb_val`, `swalk_append`, `walkN_append`, `walkL_z` | PROVED |
| memory helpers (congruence, arrival, storeroom knowledge, abort) | `swalk_same` (`Shared/Helpers14`), `fpre_congr`, `fexit_congr`, `arriveE_some`, `sr_of_knows`, `knows_of_sr`, `abort_false`, `stkOK_ini1` | PROVED |
| Alg. 2 l. 1-3 (p. 33): the `ini0` result | `ini0_aux` | PROVED |
| R1 (p. 32) and Alg. 7 (p. 37): the `cs2` result | `cs2_aux` | PROVED |
| R-A leaves the Ini group unchanged | `step1F_ini` | PROVED |

Proof: cases on the frame. `ini0` (Alg. 2 l. 1-3) at H waits or pushes `cs0 x true, ini1 x`
(`x ≤ 1 < deg H`, `two_le_degree_home`); `ini1` with `abort` restarts `ini0` at H, otherwise
returns by the entry port to H (a `SafeStep`) with `mainLoop`, a storeroom being known
(`KnowsSr`); `cs0` waits (same memory), aborts into its consumer (`TopCtx`, R-G grammar: only
`[mainLoop]` below it), or makes the cautious step (R1); `cs1` returns by the entry port; `cs2`
pushes the Wake-Up return `home, wk0, home, route (trace reversed), cs3 l`, typed by the trace
walk (`trace_walk`); `cs3` re-crosses a link known not to lead to Bh.
-/

namespace MobilityMatters.Survey.BlackHoleSearch.TokensFStepIni
open MobilityMatters.Assemble.BlackHole
open MobilityMatters.Papers.BlackHoleModel hiding Protocol
open TokenPlaces TokensProtocolImplementation TokensProtocolFaithful TokensFMovesInv TokensFStep

/-! ## Ports -/

/-- A valid port of `z` (`p < degree z`) is below the port bound `D` (`degree_le`). -/
theorem lt_D {w : GraphInst} {z : Fin w.n} {p : ℕ} (h : p < w.G.degree z) : p < w.D :=
  lt_of_lt_of_le h (w.G.degree_le z)

/-- Through a valid port, `nb` is the port graph's neighbour `nbr`. -/
theorem nb_of_lt {w : GraphInst} {z : Fin w.n} {p : ℕ} (h : p < w.G.degree z) :
    nb w z p = w.G.nbr z ⟨p, lt_D h⟩ := by
  simp [nb, lt_D h]

/-- Through a valid port, `rv` is the port graph's reverse port `rev`. -/
theorem rv_of_lt {w : GraphInst} {z : Fin w.n} {p : ℕ} (h : p < w.G.degree z) :
    rv w z p = (w.G.rev z ⟨p, lt_D h⟩).val := by
  simp [rv, lt_D h]

/-- The entry port at the far end of a valid port is a valid port of the node reached
(`rev_valid`). -/
theorem rv_lt {w : GraphInst} {z : Fin w.n} {p : ℕ} (h : p < w.G.degree z) :
    rv w z p < w.G.degree (nb w z p) := by
  rw [nb_of_lt h, rv_of_lt h]
  exact w.G.rev_valid z _ h

/-- Going back through the entry port of a valid port returns to `z` (`rev_spec`). -/
theorem nb_nb_rv {w : GraphInst} {z : Fin w.n} {p : ℕ} (h : p < w.G.degree z) :
    nb w (nb w z p) (rv w z p) = z := by
  have h2 := rv_lt h
  rw [nb_of_lt h2]
  have hs := w.G.rev_spec z ⟨p, lt_D h⟩ h
  have e1 : (⟨rv w z p, lt_D h2⟩ : Fin w.D) = w.G.rev z ⟨p, lt_D h⟩ := Fin.ext (rv_of_lt h)
  rw [e1]
  convert hs using 2
  exact nb_of_lt h

/-- `nb` at the number of a port `o : Fin D` is `nbr` (no validity needed: `o < D`). -/
theorem nb_val {w : GraphInst} (y : Fin w.n) (o : Fin w.D) : nb w y o.val = w.G.nbr y o := by
  simp [nb, o.isLt]

/-! ## Walks -/

/-- A safe walk along `ps ++ qs` from `z` is a safe walk along `ps` from `z` followed by a safe
walk along `qs` from the node `ps` reaches. -/
theorem swalk_append {w : GraphInst} {b : Fin w.n} {m : Mem} :
    ∀ (z : Fin w.n) (ps qs : List ℕ),
      SWalk w b m z (ps ++ qs) ↔ SWalk w b m z ps ∧ SWalk w b m (walkN w z ps) qs
  | z, [], qs => by simp [SWalk, walkN]
  | z, p :: ps, qs => by
    have ih := swalk_append (b := b) (m := m) (nb w z p) ps qs
    simp only [List.cons_append, SWalk, ih, and_assoc]
    rfl

/-- The node reached along `ps ++ qs` is the node reached along `qs` after `ps`. -/
theorem walkN_append {w : GraphInst} (z : Fin w.n) (ps qs : List ℕ) :
    walkN w z (ps ++ qs) = walkN w (walkN w z ps) qs := by
  simp [walkN, List.foldl_append]

/-- The node of the location reached by `walkL` is the node reached by `walkN` from the start
node (the trace does not affect the node). -/
theorem walkL_z {w : GraphInst} : ∀ (l : Loc w) (ps : List ℕ), (walkL w l ps).z = walkN w l.z ps
  | _, [] => rfl
  | l, p :: ps => walkL_z (stepL w l p) ps

/-- The reversed trace is a safe walk from H back to the agent's node. -/
theorem trace_walk {w : GraphInst} {b : Fin w.n} (m : Mem) :
    ∀ (z : Fin w.n) (t : List (ℕ × ℕ)), TokensProtocolTraceSound.TraceBack w b z t → z ≠ b →
      SWalk w b m w.h (t.reverse.map Prod.fst) ∧ walkN w w.h (t.reverse.map Prod.fst) = z
  | z, [], h, _ => by
    have hz : z = w.h := h
    subst hz
    exact ⟨trivial, rfl⟩
  | z, s :: t, h, hz => by
    obtain ⟨y, o, ho, hlt, hnbr, -, hyb, ht⟩ := h
    obtain ⟨hs, hw⟩ := trace_walk m y t ht hyb
    have hmap : (s :: t).reverse.map Prod.fst = t.reverse.map Prod.fst ++ [s.1] := by simp
    have hnb : nb w y s.1 = z := by rw [← ho, nb_val]; exact hnbr
    rw [hmap, swalk_append, walkN_append, hw]
    refine ⟨⟨hs, ⟨ho ▸ hlt, Or.inl (by rw [hnb]; exact hz)⟩, trivial⟩, ?_⟩
    simp [walkN, hnb]

/-! ## Memory congruence -/

/-- `FPre` reads only `map`, `sr1`, `sr2`, `abort` and the Explore registers `ex` of the
memory. -/
theorem fpre_congr {w : GraphInst} {b : Fin w.n} {m1 m2 : Mem} (h1 : m1.map = m2.map)
    (h2 : m1.sr1 = m2.sr1) (h3 : m1.sr2 = m2.sr2) (h4 : m1.abort = m2.abort) (h5 : m1.ex = m2.ex)
    (φ : ℕ → Fin w.n) (l : Loc w) (f : Fr) : FPre w b m1 φ l f ↔ FPre w b m2 φ l f := by
  have hs := swalk_same (w := w) (b := b) h2 h3
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ := m1
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10⟩ := m2
  simp only at h1 h2 h3 h4 h5
  subst h1 h2 h3 h4 h5
  cases f <;> first | exact Iff.rfl | exact hs _ _ | (rename_i _ hh _; cases hh <;> exact Iff.rfl)

/-- `FExit` reads only the Explore registers `ex` of the memory. -/
theorem fexit_congr {w : GraphInst} {m1 m2 : Mem} (h5 : m1.ex = m2.ex) (l l' : Loc w) (f : Fr) :
    FExit w m1 l l' f ↔ FExit w m2 l l' f := by
  cases f <;> simp only [FExit, h5]

/-- `StkOK` reads only `map`, `sr1`, `sr2`, `abort` and `ex`: two memories that agree on them
type the same stacks (by `fpre_congr`, `fexit_congr`). -/
theorem stkOK_congr {w : GraphInst} {b : Fin w.n} {m1 m2 : Mem} (h1 : m1.map = m2.map)
    (h2 : m1.sr1 = m2.sr1) (h3 : m1.sr2 = m2.sr2) (h4 : m1.abort = m2.abort) (h5 : m1.ex = m2.ex)
    (φ : ℕ → Fin w.n) : ∀ (l : Loc w) (s : List Fr), StkOK w b m1 φ l s ↔ StkOK w b m2 φ l s
  | _, [] => Iff.rfl
  | l, f :: s => by
    simp only [StkOK]
    exact and_congr (fpre_congr h1 h2 h3 h4 h5 φ l f)
      (forall_congr' fun l' => imp_congr (fexit_congr h5 l l' f)
        (stkOK_congr h1 h2 h3 h4 h5 φ l' s))

/-- Transport of a stack typing to a memory that agrees on `map`, `sr1`, `sr2`, `abort`, `ex`
(the direction of `stkOK_congr` used after a frame changes `stk`, `trace` or `pending`). -/
theorem stkOK_of {w : GraphInst} {b : Fin w.n} {φ : ℕ → Fin w.n} {m1 m2 : Mem} {l : Loc w}
    {s : List Fr} (h : StkOK w b m1 φ l s) (h1 : m2.map = m1.map) (h2 : m2.sr1 = m1.sr1)
    (h3 : m2.sr2 = m1.sr2) (h4 : m2.abort = m1.abort) (h5 : m2.ex = m1.ex) :
    StkOK w b m2 φ l s :=
  (stkOK_congr h1 h2 h3 h4 h5 φ l s).2 h

/-- Arrival after the pending move through port `p`, entered by `e`: `pending` is cleared and the
trace is updated by `arriveTr` (the next `ResOK` memory of a move). -/
theorem arriveE_some (e p : ℕ) (m : Mem) :
    arriveE (some e) { m with pending := some p } =
      { m with pending := none, trace := arriveTr m.trace p e } := by
  cases m with
  | mk map trace pending sr1 sr2 dang1 flag abort ex stk => cases trace <;> rfl

/-! ## Storeroom knowledge and abort -/

/-- Under `KnowsSr`, a frame on the stack that is not an Initialize frame (`iniFr f = false`)
forces a known storeroom. -/
theorem sr_of_knows {m : Mem} (hk : KnowsSr m) {f : Fr} (hf : f ∈ m.stk)
    (hi : iniFr f = false) : m.sr1 = true ∨ m.sr2 = true := by
  cases h1 : m.sr1 <;> cases h2 : m.sr2 <;> simp
  have := (hk h1 h2).1 f hf
  rw [hi] at this
  exact absurd this (by decide)

/-- A known storeroom (`sr1` or `sr2` set) gives `KnowsSr`. -/
theorem knows_of_sr {m : Mem} (h : m.sr1 = true ∨ m.sr2 = true) : KnowsSr m := by
  intro h1 h2
  rcases h with h | h <;> simp_all

/-- Under `AbortCtx`, a top frame that does not consume `abort` (`abortFr f = false`) forces
`abort = false`. -/
theorem abort_false {m : Mem} {f : Fr} {rest : List Fr} (ha : AbortCtx m)
    (hstk : m.stk = f :: rest) (hf : abortFr f = false) : m.abort = false := by
  cases h : m.abort
  · rfl
  · obtain ⟨g, r, hs, hg⟩ := ha h
    rw [hstk] at hs
    cases hs
    rw [hf] at hg
    exact absurd hg (by decide)

/-- The typing of the one-frame stack `[ini1 x]` reads only `abort` of the memory (used when
`cs2 l true` sets `sr1` or `sr2` above `ini1 x`). -/
theorem stkOK_ini1 {w : GraphInst} {b : Fin w.n} {φ : ℕ → Fin w.n} {m1 m2 : Mem}
    (h : m1.abort = m2.abort) (l : Loc w) (x : ℕ) :
    StkOK w b m1 φ l [.ini1 x] ↔ StkOK w b m2 φ l [.ini1 x] := by
  simp only [StkOK, FPre, FExit, h]

/-! ## The frames -/

/-- The `ini0` frame (Alg. 2 l. 1-3, p. 33) at H with nothing below it, `abort = false` and a
sound tree: if both ports 0 and 1 of H carry a token it waits on them (an `.act` result, `AgOKB`);
otherwise it picks `x = 0` if port 0 has no token, else `x = 1`, sets `dang1 := (x = 1)` and
pushes `cs0 x true, ini1 x` (a `.ctl` result, `AgOK`; `x ≤ 1 < deg H` by `two_le_degree_home`).
`m1` is the memory after the map initialisation of `step1`. -/
theorem ini0_aux {w : GraphInst} {b z : Fin w.n} {e : Option ℕ} (hzb : z ≠ b)
    (hen : EntryOK w b z e) (hzh : z = w.h) (φ : ℕ → Fin w.n) (v : NView) (m1 : Mem)
    (hs1 : m1.stk = []) (hab : m1.abort = false) (ht : TreeSound w b m1.map φ) :
    ResOK w b z e (if 0 < tok v (some 0) ∧ 0 < tok v (some 1) then
        Res.act none .wait [some 0, some 1] (push m1 [.ini0])
      else Res.ctl (push { m1 with dang1 := decide ((if tok v (some 0) = 0 then 0 else 1) = 1) }
        [.cs0 (if tok v (some 0) = 0 then 0 else 1) true,
         .ini1 (if tok v (some 0) = 0 then 0 else 1)])) := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ := m1
  simp only at hs1 hab ht
  subst hs1 hab
  split
  · refine ⟨fun _ => ⟨⟨hzb, hen, ?_, ?_, ?_, φ, ht, ?_, ?_⟩, rfl⟩, fun p hp => by cases hp⟩
    · simp [push, TokensInterpreterGoodIni.Good, TokensInterpreterGoodIni.Ctx]
    · intro _ _; simp [push, iniFr]
    · intro h; simp [push] at h
    · simp only [push, List.cons_append, List.nil_append, StkOK, FPre, FExit]
      exact ⟨hzh, fun _ h => h.elim⟩
    · simp [push, TopCtx]
  · have h2 := two_le_degree_home w
    generalize hx : (if tok v (some 0) = 0 then 0 else 1) = x
    have hx1 : x ≤ 1 := by rw [← hx]; split <;> omega
    refine ⟨hzb, hen, ?_, ?_, ?_, φ, ht, ?_, ?_⟩
    · simp [push, TokensInterpreterGoodIni.Good, TokensInterpreterGoodIni.Ctx,
        TokensInterpreterGoodIni.IsCi]
    · intro _ _; refine ⟨by simp [push, iniFr], by simp [push]⟩
    · intro h; simp [push] at h
    · simp only [push, List.cons_append, List.nil_append, StkOK, FPre, FExit]
      refine ⟨trivial, fun l' hl' => ⟨⟨hx1, fun h => absurd h (by decide), fun _ => ?_⟩,
        fun _ h => h.elim⟩⟩
      rw [hl'.1, hl'.2, hzh]
      exact ⟨rfl, rfl⟩
    · simp only [push, List.cons_append, List.nil_append, TopCtx]
      exact ⟨by rw [hzh]; omega, Or.inl ⟨trivial, trivial, hzh, hx1⟩⟩

/-- The `cs2 l` frame (R1, p. 32, and Alg. 7 Wake-Up, p. 37) at `z` with a valid port `l` not
leading to Bh: it takes the token on port `l` and pushes the Wake-Up return
`home, wk0, home, route (trace reversed), cs3 l` over `rest` (an `IsC` consumer typed at the far
end of `l`); the route is typed by `trace_walk`. `m2` is `m` with `stk := rest`, possibly with
`sr1` or `sr2` set (the `ini = true` case of Alg. 2); it keeps `map` and `trace`, has
`abort = false` and a known storeroom. Shared by both cases of `cs2` in `stepPresF_ini`. -/
theorem cs2_aux {w : GraphInst} {b z : Fin w.n} {e : Option ℕ} (hzb : z ≠ b)
    (hen : EntryOK w b z e) (φ : ℕ → Fin w.n) (m m2 : Mem) (l : ℕ) (rest : List Fr)
    (htb : TokensProtocolTraceSound.TraceBack w b z m.trace) (hl : l < w.G.degree z)
    (hnb : nb w z l ≠ b) (hmap : m2.map = m.map) (htr : m2.trace = m.trace)
    (hab : m2.abort = false) (hstk2 : m2.stk = rest) (hsr : m2.sr1 = true ∨ m2.sr2 = true)
    (hC : TokensInterpreterGoodIni.IsC rest) (ht : TreeSound w b m.map φ)
    (hrest : ∀ l' : Loc w, l'.z = nb w z l ∧ l'.e = some (rv w z l) → StkOK w b m2 φ l' rest) :
    ResOK w b z e (.act (some (false, some l)) .wait []
      (push m2 [.home, .wk0, .home, .route (m2.trace.reverse.map Prod.fst), .cs3 l])) := by
  refine ⟨fun _ => ⟨⟨hzb, hen, ?_, knows_of_sr hsr, ?_, φ, ?_, ?_, ?_⟩, hab⟩, fun p hp => by cases hp⟩
  · show TokensInterpreterGoodIni.Good
      (.home :: .wk0 :: .home :: .route (m2.trace.reverse.map Prod.fst) :: .cs3 l :: m2.stk)
    rw [hstk2]
    exact Or.inr (Or.inl ⟨_, rfl, Or.inl ⟨_, _, _, rfl, hC⟩⟩)
  · intro h
    exact Bool.noConfusion (h.symm.trans hab)
  · show TreeSound w b m2.map φ
    rw [hmap]
    exact ht
  · simp only [push, List.cons_append, List.nil_append, StkOK, FPre, FExit]
    refine ⟨trivial, fun l1 h1 => ⟨h1, fun l2 _ => ⟨trivial, fun l3 h3 => ⟨?_, fun l4 h4 => ?_⟩⟩⟩⟩
    · rw [h3.1, htr]
      exact (trace_walk _ z m.trace htb hzb).1
    · have hz4 : l4.z = z := by
        rw [h4, walkL_z, h3.1, htr]
        exact (trace_walk m z m.trace htb hzb).2
      rw [hz4]
      refine ⟨⟨hl, hnb⟩, fun l5 h5 => ?_⟩
      rw [hstk2]
      exact stkOK_of (hrest l5 h5) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl)
  · simp [push, TopCtx]

/-- On the Ini group (`ini0`, `ini1`, `cs0`-`cs3`), the faithful `step1F` is the accepted
`step1` (R-A changes only `grab3` and `r4go`). -/
theorem step1F_ini (N Δ : ℕ) (v : NView) (m : Mem) (f : Fr) (hf : grpIni f = true) :
    step1F N Δ v m f = step1 N Δ v m f := by
  cases f <;> simp [grpIni] at hf <;> simp only [step1F]

/-- The Initialize and cautious-step frames keep the invariant. -/
theorem stepPresF_ini (w : GraphInst) (b : Fin w.n) (hb : b ≠ w.h) (N Δ : ℕ) (f : Fr)
    (hf : grpIni f = true) : StepPresF w b N Δ f := by
  intro z e m rest v hok htb hstk hdeg hent
  obtain ⟨hzb, hen, hg, hk, ha, φ, ht, hs, hc⟩ := hok
  rw [hstk] at hg hs hc
  rw [step1F_ini N Δ v _ f hf]
  cases f <;> first | (exfalso; simp [grpIni] at hf; done) | skip
  case ini0 =>
    have hab := abort_false ha hstk rfl
    have hr : rest = [] := hg
    subst hr
    have hzh : z = w.h := hs.1
    refine ini0_aux hzb hen hzh φ v
      (if ({ m with stk := [] } : Mem).map.isEmpty then
        { ({ m with stk := [] } : Mem) with
          map := [⟨v.degree, List.replicate v.degree (0, 0, 0), (0, 0, 0)⟩] }
       else { m with stk := [] }) (by split <;> rfl) (by split <;> exact hab) ?_
    split
    · refine ⟨ht.1, ?_, ?_⟩
      · intro x hx
        have hx0 : x = 0 := by simpa using hx
        subst hx0
        refine ⟨by rw [ht.1]; exact fun h => hb h.symm, ?_⟩
        rw [ht.1, ← hzh, ← hdeg]
        rfl
      · intro x h0 hx
        simp at hx
        omega
    · exact ht
  case ini1 x =>
    have hr : rest = [] := hg
    subst hr
    simp only [StkOK, FPre] at hs
    obtain ⟨⟨hx1, hab1, hab0⟩, -⟩ := hs
    have h2 := two_le_degree_home w
    have hxd : x < w.G.degree w.h := by omega
    show ResOK w b z e (step1 N Δ v { m with stk := [] } (.ini1 x))
    cases hab : m.abort
    · obtain ⟨hz, he⟩ := hab0 hab
      have hsr : m.sr1 = true ∨ m.sr2 = true := by
        cases h1 : m.sr1 <;> cases h2 : m.sr2 <;> simp
        have := (hk h1 h2).2 x [] hstk
        rw [hab] at this
        exact absurd this (by decide)
      simp only [step1, Bool.false_eq_true, ↓reduceIte]
      have hen' : entryN v = rv w w.h x := by simp [entryN, hent, he]
      rw [hen']
      subst hz
      have hp := rv_lt hxd
      have hback := nb_nb_rv hxd
      refine ⟨(fun h => by cases h), fun p hp' => ?_⟩
      injection hp' with hp'
      subst hp'
      refine ⟨hp, Or.inr (Or.inl ⟨hp, Or.inl (by rw [hback]; exact fun h => hb h.symm)⟩),
        fun hnb => ?_⟩
      rw [arriveE_some]
      refine ⟨⟨hnb, entryOK_step hp hzb, ?_, knows_of_sr hsr, ?_, φ, ht, ?_, ?_⟩, rfl⟩
      · simp [push, TokensInterpreterGoodIni.Good, TokensInterpreterGoodIni.Ctx]
      · intro h; simp [push] at h
      · simp [push, StkOK, FPre, FExit]
      · simp [push, TopCtx]
    · have hz := hab1 hab
      simp only [step1, ↓reduceIte]
      refine ⟨hzb, hen, ?_, ?_, ?_, φ, ht, ?_, ?_⟩
      · simp [push, TokensInterpreterGoodIni.Good, TokensInterpreterGoodIni.Ctx]
      · intro _ _; exact ⟨by simp [push, iniFr], by simp [push]⟩
      · intro h; simp [push] at h
      · simp [push, StkOK, FPre, FExit, hz]
      · simp [push, TopCtx]
  case cs0 l ini =>
    have hab := abort_false ha hstk rfl
    have hg' : TokensInterpreterGoodIni.IsCi ini rest := hg
    unfold TokensInterpreterGoodIni.IsCi at hg'
    have hlz : l < w.G.degree z := by
      rcases hg' with ⟨-, x, rfl⟩ | ⟨-, ⟨u, l1, rfl⟩ | ⟨j, rfl⟩⟩ <;>
        (simp only [TopCtx] at hc; exact hc.1)
    show ResOK w b z e (step1 N Δ v { m with stk := rest } (.cs0 l ini))
    simp only [step1]
    split
    · have hm : push { m with stk := rest } [.cs0 l ini] = m := by
        cases m
        simp only at hstk
        subst hstk
        rfl
      rw [hm]
      refine ⟨fun _ => ⟨⟨hzb, hen, by rw [hstk]; exact hg, hk, ha, φ, ht, by rw [hstk]; exact hs,
        by rw [hstk]; exact hc⟩, hab⟩, fun p hp => by cases hp⟩
    split
    · rcases hg' with ⟨rfl, x, rfl⟩ | ⟨rfl, ⟨u, l1, rfl⟩ | ⟨j, rfl⟩⟩
      · simp only [TopCtx] at hc
        obtain ⟨-, hcase⟩ := hc
        rcases hcase with ⟨-, hgx, hzh, hl1⟩ | ⟨hf, -⟩ | ⟨hf, -⟩
        · cases hgx
          refine ⟨hzb, hen, ?_, ?_, ?_, φ, ht, ?_, ?_⟩
          · simp [TokensInterpreterGoodIni.Good, TokensInterpreterGoodIni.Ctx]
          · intro _ _
            exact ⟨by simp [iniFr], fun _ _ _ => rfl⟩
          · intro _
            exact ⟨_, _, rfl, rfl⟩
          · simp only [StkOK, FPre, FExit]
            exact ⟨⟨hl1, fun _ => hzh, fun h => absurd h (by decide)⟩, fun _ h => h.elim⟩
          · simp [TopCtx]
        · cases hf
        · cases hf
      · have hsr := sr_of_knows hk (f := .cs0 l false) (by rw [hstk]; simp) rfl
        simp only [TopCtx] at hc
        obtain ⟨-, hcase⟩ := hc
        rcases hcase with ⟨hf, -⟩ | ⟨-, u', hgu, hu, hzu⟩ | ⟨-, j, hgj, -⟩
        · cases hf
        · cases hgu
          refine ⟨hzb, hen, ?_, knows_of_sr hsr, ?_, φ, ht, ?_, ?_⟩
          · simp [TokensInterpreterGoodIni.Good, TokensInterpreterGoodIni.Ctx]
          · intro _
            exact ⟨_, _, rfl, rfl⟩
          · simp only [StkOK, FPre, FExit]
            exact ⟨⟨hu, hzu ▸ hlz, fun _ => hzu, fun h => absurd h (by decide)⟩,
              fun _ _ => ⟨trivial, fun _ h => h.elim⟩⟩
          · simp [TopCtx]
        · cases hgj
      · have hsr := sr_of_knows hk (f := .cs0 l false) (by rw [hstk]; simp) rfl
        have hs' := hs
        simp only [StkOK] at hs'
        have hb' := (hs'.2 ⟨nb w z l, some (rv w z l), []⟩ (by simp [FExit])).1
        simp only [FPre] at hb'
        obtain ⟨h1, h2, h3, h4, h5, h6, h7, h9, h8, -, -⟩ := hb'
        simp only [TopCtx] at hc
        obtain ⟨-, hcase⟩ := hc
        rcases hcase with ⟨hf, -⟩ | ⟨-, u', hgu, -⟩ | ⟨-, j', hgj, hzj, -⟩
        · cases hf
        · cases hgu
        · cases hgj
          refine ⟨hzb, hen, ?_, knows_of_sr hsr, ?_, φ, ht, ?_, ?_⟩
          · simp [TokensInterpreterGoodIni.Good, TokensInterpreterGoodIni.Ctx]
          · intro _
            exact ⟨_, _, rfl, rfl⟩
          · simp only [StkOK, FPre, FExit]
            exact ⟨⟨h1, h2, h3, h4, h5, h6, h7, h9, h8, fun _ => hzj, fun h => absurd h (by decide)⟩,
              fun _ _ => ⟨trivial, fun _ h => h.elim⟩⟩
          · simp [TopCtx]
    · refine ⟨(fun h => by cases h), fun p hp => ?_⟩
      injection hp with hp
      subst hp
      refine ⟨hlz, Or.inl rfl, fun hnb => ?_⟩
      rw [arriveE_some]
      have hs' := hs
      simp only [StkOK] at hs'
      refine ⟨⟨hnb, entryOK_step hlz hzb, ?_, ?_, ?_, φ, ht, ?_, ?_⟩, hab⟩
      · show TokensInterpreterGoodIni.Good (.cs1 l ini :: rest)
        exact hg
      · intro h1 h2
        obtain ⟨hall, -⟩ := hk h1 h2
        rw [hstk] at hall
        refine ⟨?_, fun x r h => by simp [push] at h⟩
        intro f hf
        simp only [push, List.cons_append, List.nil_append, List.mem_cons] at hf
        rcases hf with rfl | hf
        · simpa [iniFr] using hall (.cs0 l ini) (by simp)
        · exact hall f (by simp [hf])
      · intro h; simp [push, hab] at h
      · simp only [push, List.cons_append, List.nil_append, StkOK]
        refine ⟨?_, fun l' hl' => ?_⟩
        · simp only [FPre]
          exact ⟨z, hlz, hzb, rfl, rfl⟩
        · exact stkOK_of (hs'.2 l' hl') (by rfl) (by rfl) (by rfl) (by rfl) (by rfl)
      · simp [push, TopCtx]
  case cs1 l ini =>
    have hab := abort_false ha hstk rfl
    simp only [StkOK] at hs
    obtain ⟨hpre, hex⟩ := hs
    simp only [FPre] at hpre
    obtain ⟨y, hly, hyb, hzy, hey⟩ := hpre
    have hent' : entryN v = rv w y l := by simp [entryN, hent, hey]
    show ResOK w b z e (.act none (.go (entryN v)) [] (push { m with stk := rest } [.cs2 l ini]))
    rw [hent']
    subst hzy hey
    have hp := rv_lt hly
    have hback := nb_nb_rv hly
    refine ⟨(fun h => by cases h), fun p hp' => ?_⟩
    injection hp' with hp'
    subst hp'
    refine ⟨hp, Or.inr (Or.inl ⟨hp, Or.inl (by rw [hback]; exact hyb)⟩), fun hnb => ?_⟩
    have hE := entryOK_step hp hzb
    rw [arriveE_some]
    rw [hback] at hE ⊢
    refine ⟨⟨hyb, hE, ?_, ?_, ?_, φ, ht, ?_, ?_⟩, hab⟩
    · show TokensInterpreterGoodIni.Good (.cs2 l ini :: rest)
      exact hg
    · intro h1 h2
      obtain ⟨hall, -⟩ := hk h1 h2
      rw [hstk] at hall
      refine ⟨?_, fun x r h => by simp [push] at h⟩
      intro f hf
      simp only [push, List.cons_append, List.nil_append, List.mem_cons] at hf
      rcases hf with rfl | hf
      · simpa [iniFr] using hall (.cs1 l ini) (by simp)
      · exact hall f (by simp [hf])
    · intro h; simp [push, hab] at h
    · simp only [push, List.cons_append, List.nil_append, StkOK]
      refine ⟨?_, fun l' hl' => ?_⟩
      · simp only [FPre]
        exact ⟨hly, hzb⟩
      · exact stkOK_of (hex l' hl') (by rfl) (by rfl) (by rfl) (by rfl) (by rfl)
    · simp [push, TopCtx]
  case cs2 l ini =>
    have hab := abort_false ha hstk rfl
    simp only [StkOK] at hs
    obtain ⟨hpre, hex⟩ := hs
    simp only [FPre] at hpre
    have hg' : TokensInterpreterGoodIni.IsCi ini rest := hg
    unfold TokensInterpreterGoodIni.IsCi at hg'
    cases ini
    · have hsr := sr_of_knows hk (f := .cs2 l false) (by rw [hstk]; simp) rfl
      have hC : TokensInterpreterGoodIni.IsC rest := by
        rcases hg' with ⟨h, -⟩ | ⟨-, h⟩
        · cases h
        · exact Or.inr h
      exact cs2_aux hzb hen φ m { m with stk := rest } l rest htb hpre.1 hpre.2 rfl rfl hab rfl
        hsr hC ht (fun l' h' => stkOK_of (hex l' h') (by rfl) (by rfl) (by rfl) (by rfl) (by rfl))
    · have hr : ∃ x, rest = [.ini1 x] := by
        rcases hg' with ⟨-, h⟩ | ⟨h, -⟩
        · exact h
        · cases h
      obtain ⟨x, rfl⟩ := hr
      exact cs2_aux hzb hen φ m
        (if l = 0 then { ({ m with stk := [.ini1 x] } : Mem) with sr1 := true }
          else { ({ m with stk := [.ini1 x] } : Mem) with sr2 := true }) l [.ini1 x] htb
        hpre.1 hpre.2 (by split <;> rfl) (by split <;> rfl) (by split <;> exact hab)
        (by split <;> rfl) (by split <;> simp) (Or.inl ⟨x, rfl⟩) ht
        (fun l' h' => (stkOK_ini1 (by split <;> rfl) l' x).2 (hex l' h'))
  case cs3 l =>
    have hab := abort_false ha hstk rfl
    simp only [StkOK] at hs
    obtain ⟨hpre, hex⟩ := hs
    simp only [FPre] at hpre
    have hsr := sr_of_knows hk (f := .cs3 l) (by rw [hstk]; simp) rfl
    have hC : TokensInterpreterGoodIni.IsC rest := hg
    show ResOK w b z e (.act none (.go l) [] { m with stk := rest })
    refine ⟨(fun h => by cases h), fun p hp => ?_⟩
    injection hp with hp
    subst hp
    refine ⟨hpre.1, Or.inr (Or.inl ⟨hpre.1, Or.inl hpre.2⟩), fun hnb => ?_⟩
    rw [arriveE_some]
    refine ⟨⟨hnb, entryOK_step hpre.1 hzb, ?_, knows_of_sr hsr, ?_, φ, ht, ?_, ?_⟩, hab⟩
    · show TokensInterpreterGoodIni.Good rest
      rcases hC with ⟨x, rfl⟩ | ⟨u, l1, rfl⟩ | ⟨j, rfl⟩ <;>
        simp [TokensInterpreterGoodIni.Good, TokensInterpreterGoodIni.Ctx]
    · intro h
      exact Bool.noConfusion (h.symm.trans hab)
    · exact stkOK_of (hex ⟨nb w z l, some (rv w z l), arriveTr m.trace l (rv w z l)⟩ ⟨rfl, rfl⟩)
        (by rfl) (by rfl) (by rfl) (by rfl) (by rfl)
    · show TopCtx w _ φ _ rest
      rcases hC with ⟨x, rfl⟩ | ⟨u, l1, rfl⟩ | ⟨j, rfl⟩ <;> simp [TopCtx]


end MobilityMatters.Survey.BlackHoleSearch.TokensFStepIni

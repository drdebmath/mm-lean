module

public import MobilityMatters.Survey.BlackHoleSearch.Lemmas.TokensLargeStepWrk

@[expose] public section

/-!
# Black hole search, `tokens`, large graphs: termination and the cost

A lemma file of the family (hub task 6155): it proves no generated row. A lexicographic potential drops at every step that changes something, so the home handshakes end; then every worker dies or explores alone, and the secretary survives with a covering walk.

The protocol is **not** the one of [Balamohan2016Tokens] Thm 4 (p. 179), whose agents know `m`; it is
our own, with `d + 2` agents (a secretary at the home node and `d + 1` workers). Nothing here says that
`d + 1` agents are insufficient.

| source | Lean name | status |
|---|---|---|
| (own) steps of the secretary lower the potential | `sec_drop` | PROVED |
| (own) steps of a worker lower the potential | `wrk_drop` | PROVED |
| (own) the covering walk is announced | `exists_over` | PROVED |
| (own) every fair run is solved | `team_solves` | PROVED |
| (own) at most `14 n (∑ deg + n)` moves | `team_moves` | PROVED |
| (own) the statement of `large_graphs` | `team_large_graphs` | PROVED |
-/

namespace MobilityMatters.Survey.BlackHoleSearch.TokensLargeGraphs

open MobilityMatters.Assemble.BlackHole MobilityMatters.Survey.BlackHoleSearch.Models
open MobilityMatters.Graphs.AgentsRound MobilityMatters.Papers.BlackHoleModel

/-! ## Liveness, part 1: the potential of a handshake -/

/-- Remaining work of a handshake whose sender is in the state `snd`, on the channel digits
`(dat, ack)`. -/
def hsM (snd : SndState) (dat ack : ℕ) : ℕ :=
  2 * snd.rem.length + (if ack = ackSym snd.par then 0 else 1) + (if dat = 0 then 1 else 0) + 1

lemma hsPhase_dat {bs : List Bool} {dat ack : ℕ} {snd : SndState} {r : Option RcvState}
    (h : HsPhase bs dat ack (some snd) r) : dat = 0 ∨ dat = encSym snd.par snd.rem.head? := by
  cases h <;> simp

/-- A sender step that does not finish either changes nothing or lowers the work. -/
lemma snd_meas {bs : List Bool} {dat ack dat' : ℕ} {snd snd' : SndState} {r : Option RcvState}
    (h : HsPhase bs dat ack (some snd) r) (hs : sndStep snd ack = (dat', .inl snd')) :
    (snd' = snd ∧ dat' = dat) ∨ hsM snd' dat' ack < hsM snd dat ack := by
  have hd := hsPhase_dat h
  rcases snd with ⟨rem, par⟩
  unfold sndStep at hs
  split at hs
  · rename_i hack
    cases rem with
    | nil => simp at hs
    | cons a rest =>
      simp only [Prod.mk.injEq, Sum.inl.injEq] at hs
      obtain ⟨rfl, rfl⟩ := hs
      right
      simp only [hsM, encSym_ne_zero, ↓reduceIte, List.length_cons]
      split_ifs <;> omega
  · rename_i hack
    simp only [Prod.mk.injEq, Sum.inl.injEq] at hs
    obtain ⟨rfl, rfl⟩ := hs
    rcases hd with rfl | rfl
    · right; simp only [hsM, encSym_ne_zero, ↓reduceIte]; omega
    · exact Or.inl ⟨rfl, rfl⟩

/-- A receiver step that does not finish either changes nothing or lowers the work. -/
lemma rcv_meas {bs : List Bool} {dat ack ack' : ℕ} {snd : SndState} {rcv rcv' : RcvState}
    (h : HsPhase bs dat ack (some snd) (some rcv)) (hs : rcvStep rcv dat = (ack', .inl rcv')) :
    (rcv' = rcv ∧ ack' = ack) ∨ hsM snd dat ack' < hsM snd dat ack := by
  cases h with
  | idleRcv =>
    have h0 : rcvStep (.recving [] false) 0 = (0, .inl (.recving [] false)) := rfl
    rw [h0] at hs
    simp only [Prod.mk.injEq, Sum.inl.injEq] at hs
    exact Or.inl ⟨hs.2.symm, hs.1.symm⟩
  | mid pre rem par ack hbs hpar hack =>
    have hne : ack ≠ ackSym par := by
      rcases hack with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> cases par <;> decide
    have ha : ack' = ackSym par := by
      simp only [rcvStep, decSym_encSym] at hs
      cases rem <;> simp at hs <;> exact hs.1.symm
    right; subst ha; simp only [hsM, hne, ↓reduceIte]; omega
  | acked pre a rest par hbs hpar =>
    have hne : (a :: pre.reverse).isEmpty = false := rfl
    simp only [rcvStep, decSym_wrong_par, hne, Bool.false_eq_true, ↓reduceIte, Bool.not_not,
      Prod.mk.injEq, Sum.inl.injEq] at hs
    exact Or.inl ⟨hs.2.symm, hs.1.symm⟩
  | eofAcked par hpar =>
    simp only [rcvStep, encSym_ne_zero, ↓reduceIte, ← hpar, Prod.mk.injEq, Sum.inl.injEq] at hs
    exact Or.inl ⟨hs.2.symm, hs.1.symm⟩

/-- Once the sender has finished, the receiver finishes at its next step. -/
lemma rcv_none {bs : List Bool} {dat ack : ℕ} {rcv : RcvState}
    (h : HsPhase bs dat ack none (some rcv)) : rcvStep rcv dat = (0, .inr bs) := by
  cases h; simp [rcvStep]

/-- In a handshake with both sides present, one of the two steps changes something. -/
lemma hs_progress {bs : List Bool} {dat ack : ℕ} {so : Option SndState} {rcv : RcvState}
    (h : HsPhase bs dat ack so (some rcv))
    (h1 : ∀ snd, so = some snd → sndStep snd ack = (dat, .inl snd))
    (h2 : rcvStep rcv dat = (ack, .inl rcv)) : False := by
  cases so with
  | none => rw [rcv_none h] at h2; simp at h2
  | some snd =>
    have h1 := h1 snd rfl
    cases h with
    | idleRcv =>
      have hne : (0 : ℕ) ≠ ackSym false := by decide
      simp only [sndStep, hne, ↓reduceIte, Prod.mk.injEq] at h1
      exact encSym_ne_zero _ _ h1.1
    | mid pre rem par ack hbs hpar hack =>
      have hne : ack ≠ ackSym par := by
        rcases hack with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> cases par <;> decide
      simp only [rcvStep, decSym_encSym] at h2
      cases rem <;> simp at h2
    | acked pre a rest par hbs hpar =>
      simp only [sndStep, ↓reduceIte, Prod.mk.injEq, Sum.inl.injEq, SndState.mk.injEq] at h1
      have := congrArg List.length h1.2.1; simp at this
    | eofAcked par hpar => simp [sndStep] at h1

/-- A sender that waits has written a symbol. -/
lemma snd_inert_dat {snd : SndState} {dat ack : ℕ} (h : sndStep snd ack = (dat, .inl snd)) :
    dat ≠ 0 := by
  rcases snd with ⟨rem, par⟩
  unfold sndStep at h
  split at h
  · cases rem with
    | nil => simp at h
    | cons a rest => simp only [Prod.mk.injEq] at h; rw [← h.1]; exact encSym_ne_zero _ _
  · simp only [Prod.mk.injEq] at h; rw [← h.1]; exact encSym_ne_zero _ _

/-! ## Liveness, part 2: the potential of the team -/

/-- Stage of worker `j` in its cycle, counted down; a cycle restarts only when the secretary hands
out a new port. -/
def stage {D d : ℕ} (sec : SecState D d) (j : Fin (d + 1)) (w : WrkState D) : ℕ :=
  match w with
  | .sendReq _ .wantTry => 2
  | .sendReq _ (.wantLock ..) => 8
  | .sendReq _ .wantAck => 4
  | .recvRep _ .wantTry =>
    if (secPend sec j).isSome then 1 else if (secRcvOf j sec).isSome then 2 else 10
  | .recvRep _ (.wantLock ..) =>
    if (secPend sec j).isSome then 7 else if (secRcvOf j sec).isSome then 8 else 6
  | .recvRep _ .wantAck =>
    if (secPend sec j).isSome then 4 else if (secRcvOf j sec).isSome then 4 else 3
  | .goOut .. | .atTarget .. | .goBack .. => 9
  | .doTour .. | .clearOut .. | .clearAt .. | .clearBack .. => 5
  | .phase2 _ => 0

/-- `stage`, or `0` for a worker that is dead or has stopped. -/
def stageS {D d : ℕ} (sec : SecState D d) (j : Fin (d + 1)) (w : WrkState D) : Status D → ℕ
  | .here | .transit _ => stage sec j w
  | .dead | .done _ => 0

/-- Mode of the secretary. -/
def secMode {D d : ℕ} : SecState D d → ℕ
  | .init => 2
  | .main .. => 1
  | .recving .. => 0
  | .sending .. => 2

/-- Actions left in the current walk of a worker. -/
def walkM {D : ℕ} : WrkState D → ℕ
  | .goOut _ _ _ ba rem => rem.length + 3 + ba.length
  | .atTarget _ _ _ ba => 2 + ba.length
  | .goBack _ _ _ _ _ _ rem => rem.length
  | .doTour _ _ _ _ pa ba _ rem _ => rem.length + pa.length + 4 + ba.length
  | .clearOut _ _ _ _ _ ba _ rem => rem.length + 3 + ba.length
  | .clearAt _ _ _ _ _ ba _ => 2 + ba.length
  | .clearBack _ _ _ _ _ rem => rem.length
  | _ => 0

def transitM {D : ℕ} : Status D → ℕ
  | .transit _ => 1
  | _ => 0

/-- Work left inside a stage: the walk of the worker, or the running handshake. -/
def fine {D d : ℕ} (sec : SecState D d) (j : Fin (d + 1)) (w : WrkState D) (st : Status D)
    (wd wa sa sd : ℕ) : ℕ :=
  2 * walkM w + transitM st +
    (match w with | .sendReq snd _ => hsM snd wd sa | _ => 0) +
    (match secSndOf j sec with | some snd => hsM snd sd wa | none => 0)

/-- Slow part of the potential. -/
def mu1 {D d : ℕ} (E : ℕ) (sec : SecState D d) (wst : Fin (d + 1) → WrkState D)
    (stat : Fin (d + 1) → Status D) : ℕ :=
  3 * (10 * (E - (secOut sec).length) + ∑ j, stageS sec j (wst j) (stat j)) + secMode sec

/-- Fast part of the potential. -/
def mu2 {D d : ℕ} (sec : SecState D d) (wst : Fin (d + 1) → WrkState D)
    (stat : Fin (d + 1) → Status D) (bd : Fin (d + 2) → ℕ) : ℕ :=
  ∑ j : Fin (d + 1), fine sec j (wst j) (stat j) (getWDat (bd j.succ)) (getWAck (bd j.succ))
    (getSAck (bd 0) j) (getSDat (bd 0) j)

lemma sum_change {k : ℕ} (f g : Fin k → ℕ) (j₀ : Fin k) (h : ∀ j ≠ j₀, g j = f j) :
    ∑ j, g j + f j₀ = ∑ j, f j + g j₀ := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀), ← Finset.add_sum_erase _ f (Finset.mem_univ j₀)]
  have : ∑ j ∈ Finset.univ.erase j₀, g j = ∑ j ∈ Finset.univ.erase j₀, f j :=
    Finset.sum_congr rfl fun j hj => h j (Finset.ne_of_mem_erase hj)
  omega

/-! ### The secretary's action -/

lemma getSDat_lt {d : ℕ} (x : ℕ) (j : Fin (d + 1)) : getSDat x j < 7 := by
  have : getDigit 21 j.val (x / 2) < 21 := Nat.mod_lt _ (by decide)
  unfold getSDat; omega

lemma secAct_main {n d D : ℕ} (M : GMap D) (out : List (ℕ × Fin D)) (lk : Option (Fin (d + 1)))
    (pend : Fin (d + 1) → Option (Req D)) (nextJ : Fin (d + 1)) (v : View (Fin (d + 2) → ℕ) D)
    (hlt : ¬ n - 1 ≤ M.sz) :
    (secAct n d D (.main M out lk pend nextJ) v).2.1 0 =
      packSec (d := d) false (fun i => getSAck (v.board 0) i) (fun i => getSDat (v.board 0) i % 7) ∧
    ((∃ j, getWDat (v.board j.succ) ≠ 0 ∧ (secAct n d D (.main M out lk pend nextJ) v).1 =
        .recving M out lk pend j (.recving [] false)) ∨
     (∃ j, lk = none ∧ pend j = some .lock ∧ (secAct n d D (.main M out lk pend nextJ) v).1 =
        .sending M out (some j) (Function.update pend j none) nextJ j
          ⟨encRepBits D (.tourMap M.tour), false⟩) ∨
     (∃ j e s, pend j = some .idle ∧ (secAct n d D (.main M out lk pend nextJ) v).1 =
        .sending M (e :: out) lk (Function.update pend j none) nextJ j s) ∨
     ((secAct n d D (.main M out lk pend nextJ) v).1 = .main M out lk pend nextJ ∧
        (∀ j : Fin (d + 1), getWDat (v.board j.succ) = 0) ∧
        (lk = none → ∀ j, pend j ≠ some .lock) ∧
        ((∀ j, pend j ≠ some .idle) ∨ ∀ e ∈ M.unres, e ∈ out))) := by
  cases hfw : findRR nextJ (fun j => decide (getWDat (v.board j.succ) ≠ 0)) with
  | some j =>
    refine ⟨by simp only [secAct, hlt, ↓reduceIte, hfw, Function.update_self], Or.inl ⟨j, ?_, ?_⟩⟩
    · exact of_decide_eq_true (findRR_some _ _ _ hfw)
    · simp only [secAct, hlt, ↓reduceIte, hfw]
  | none =>
    have hw0 : ∀ j : Fin (d + 1), getWDat (v.board j.succ) = 0 := fun j => by
      by_contra hne
      have := of_decide_eq_false (findRR_none _ _ hfw j)
      exact this hne
    have key : ∀ (hL : ¬ (lk = none ∧ ∃ j, findRR nextJ (fun j => decide (pend j = some .lock)) = some j)),
        (secAct n d D (.main M out lk pend nextJ) v) =
          match findRR nextJ (fun j => decide (pend j = some .idle)),
                M.unres.filter (fun e => decide (e ∉ out)) with
          | some j, e :: _ =>
            (.sending M (e :: out) lk (Function.update pend j none) nextJ j
              ⟨encRepBits D (.tryPort e.1 e.2 (M.path e.1) (M.back e.1)), false⟩,
              Function.update v.board 0 (packSec (d := d) false (fun i => getSAck (v.board 0) i)
                (fun i => getSDat (v.board 0) i % 7)), .wait)
          | _, _ =>
            (.main M out lk pend nextJ,
              Function.update v.board 0 (packSec (d := d) false (fun i => getSAck (v.board 0) i)
                (fun i => getSDat (v.board 0) i % 7)), .wait) := by
      intro hL
      cases lk with
      | some k => simp only [secAct, hlt, ↓reduceIte, hfw]; rfl
      | none =>
        cases hfl : findRR nextJ (fun j => decide (pend j = some .lock)) with
        | some j => exact absurd ⟨rfl, j, hfl⟩ hL
        | none => simp only [secAct, hlt, ↓reduceIte, hfw, hfl]; rfl
    by_cases hL : lk = none ∧ ∃ j, findRR nextJ (fun j => decide (pend j = some .lock)) = some j
    · obtain ⟨rfl, j, hfl⟩ := hL
      refine ⟨by simp only [secAct, hlt, ↓reduceIte, hfw, hfl, Function.update_self],
        Or.inr (Or.inl ⟨j, rfl, of_decide_eq_true (findRR_some _ _ _ hfl), ?_⟩)⟩
      simp only [secAct, hlt, ↓reduceIte, hfw, hfl]
    · rw [key hL]
      have hlock : lk = none → ∀ j, pend j ≠ some .lock := fun hn j hj => by
        cases hfl : findRR nextJ (fun j => decide (pend j = some .lock)) with
        | some j => exact hL ⟨hn, j, hfl⟩
        | none => exact of_decide_eq_false (findRR_none _ _ hfl j) hj
      cases hfi : findRR nextJ (fun j => decide (pend j = some .idle)) with
      | none =>
        refine ⟨by simp only [Function.update_self], Or.inr (Or.inr (Or.inr ⟨rfl, hw0, hlock, Or.inl fun j hj => ?_⟩))⟩
        exact of_decide_eq_false (findRR_none _ _ hfi j) hj
      | some j =>
        cases hfu : M.unres.filter (fun e => decide (e ∉ out)) with
        | nil =>
          refine ⟨by simp only [Function.update_self], Or.inr (Or.inr (Or.inr ⟨rfl, hw0, hlock, Or.inr fun e he => ?_⟩))⟩
          by_contra hne
          have : e ∈ M.unres.filter (fun e => decide (e ∉ out)) :=
            List.mem_filter.mpr ⟨he, decide_eq_true hne⟩
          rw [hfu] at this; cases this
        | cons e es =>
          exact ⟨by simp only [Function.update_self],
            Or.inr (Or.inr (Or.inl ⟨j, e, _, of_decide_eq_true (findRR_some _ _ _ hfi), rfl⟩))⟩

lemma secAct_stop {n d D : ℕ} (M : GMap D) (out : List (ℕ × Fin D)) (lk : Option (Fin (d + 1)))
    (pend : Fin (d + 1) → Option (Req D)) (nextJ : Fin (d + 1)) (v : View (Fin (d + 2) → ℕ) D)
    (hlt : n - 1 ≤ M.sz) :
    getOver ((secAct n d D (.main M out lk pend nextJ) v).2.1 0) = true := by
  simp only [secAct, hlt, ↓reduceIte, Function.update_self]; exact getOver_packSec _ _ _

/-! ## Liveness, part 3: every active step lowers the potential or changes nothing -/

section Decrease
open Classical

variable {V : Type*} [Fintype V] {d D : ℕ} {G : PortGraph V D} {h b : V}
  {σ : ℕ → Fin (d + 2) × Bool} {t : ℕ}

/-- The run of the team, as an abbreviation. -/
noncomputable abbrev tRun (G : PortGraph V D) (h b : V) (σ : ℕ → Fin (d + 2) × Bool) (t : ℕ) :
    Config V (TeamState D d) (Fin (d + 2) → ℕ) D (d + 2) :=
  run (net G) b h (teamProto (Fintype.card V) d D) σ t

/-- The secretary's state in a configuration. -/
def cSec (c : Config V (TeamState D d) (Fin (d + 2) → ℕ) D (d + 2)) : SecState D d :=
  match c.state 0 with
  | .sec s => s
  | .wrk .. => .init

/-- The state of worker `j` in a configuration. -/
def cWrk (c : Config V (TeamState D d) (Fin (d + 2) → ℕ) D (d + 2)) (j : Fin (d + 1)) : WrkState D :=
  match c.state j.succ with
  | .wrk _ w => w
  | .sec _ => .phase2 .init

lemma cSec_eq (hinv : TeamInvData G h b σ t) : cSec (tRun G h b σ t) = hinv.secSt := by
  unfold cSec; rw [hinv.hsec_st]

lemma cWrk_eq (hinv : TeamInvData G h b σ t) (j : Fin (d + 1)) :
    cWrk (tRun G h b σ t) j = hinv.wst j := by
  unfold cWrk; rw [hinv.hwrk_st j]

/-- Slow part of the potential of a configuration. -/
noncomputable def pot1 (G : PortGraph V D) (c : Config V (TeamState D d) (Fin (d + 2) → ℕ) D (d + 2)) : ℕ :=
  mu1 (∑ x, G.degree x) (cSec c) (cWrk c) (fun j => c.status j.succ)

/-- Fast part of the potential of a configuration. -/
def pot2 (h : V) (c : Config V (TeamState D d) (Fin (d + 2) → ℕ) D (d + 2)) : ℕ :=
  mu2 (cSec c) (cWrk c) (fun j => c.status j.succ) (c.board h)

/-- The two configurations agree on states, statuses and handshake digits at home. -/
def SameCh (h : V) (c c' : Config V (TeamState D d) (Fin (d + 2) → ℕ) D (d + 2)) : Prop :=
  c'.state = c.state ∧ c'.status = c.status ∧
  ∀ j : Fin (d + 1), getSAck (c'.board h 0) j = getSAck (c.board h 0) j ∧
    getSDat (c'.board h 0) j = getSDat (c.board h 0) j ∧
    getWDat (c'.board h j.succ) = getWDat (c.board h j.succ) ∧
    getWAck (c'.board h j.succ) = getWAck (c.board h j.succ)

lemma pot1_same {c c' : Config V (TeamState D d) (Fin (d + 2) → ℕ) D (d + 2)}
    (hs : SameCh h c c') : pot1 G c' = pot1 G c := by
  unfold pot1 cSec cWrk; rw [hs.1, hs.2.1]

omit [Fintype V] in
lemma pot2_same {c c' : Config V (TeamState D d) (Fin (d + 2) → ℕ) D (d + 2)}
    (hs : SameCh h c c') : pot2 h c' = pot2 h c := by
  unfold pot2 mu2 cSec cWrk; rw [hs.1, hs.2.1]
  refine Finset.sum_congr rfl fun j _ => ?_
  obtain ⟨h1, h2, h3, h4⟩ := hs.2.2 j
  rw [h1, h2, h3, h4]

/-- The effect of an active step of the secretary. -/
lemma sec_step (hinv : TeamInvData G h b σ t) (hσ : σ t = (0, true))
    (hst : (tRun G h b σ t).status 0 = .here) :
    let r := secAct (Fintype.card V) d D hinv.secSt
      ⟨G.degree h, (tRun G h b σ t).board h, (tRun G h b σ t).entry 0⟩
    (tRun G h b σ (t + 1)).state 0 = .sec r.1 ∧
    (tRun G h b σ (t + 1)).board h 0 = r.2.1 0 ∧
    ∀ j : Fin (d + 1), (tRun G h b σ (t + 1)).state j.succ = (tRun G h b σ t).state j.succ ∧
      (tRun G h b σ (t + 1)).status j.succ = (tRun G h b σ t).status j.succ ∧
      (tRun G h b σ (t + 1)).board h j.succ = (tRun G h b σ t).board h j.succ := by
  intro r
  set c := tRun G h b σ t
  have hstep : tRun G h b σ (t + 1) = actStep (net G) (teamProto (Fintype.card V) d D) c 0 := by
    change step (net G) b _ c (σ t) = _
    rw [hσ]; simp [step, hst]
  have hv : viewOf (net G) c 0 = ⟨G.degree h, c.board h, c.entry 0⟩ := by
    have hp : c.pos 0 = h := hinv.hsec_pos
    unfold viewOf; rw [hp]; rfl
  have hs : c.state 0 = .sec hinv.secSt := hinv.hsec_st
  have hown := (teamProto_own_board (Fintype.card V) d D (c.state 0) (viewOf (net G) c 0)).1
  rw [hs] at hown
  have hp : c.pos 0 = h := hinv.hsec_pos
  rw [hstep]
  refine ⟨?_, ?_, fun j => ⟨?_, ?_, ?_⟩⟩
  · simp only [actStep, Function.update_self]; rw [hs, hv]; rfl
  · simp only [actStep]; rw [hp, Function.update_self, hs, hv]; rfl
  · simp only [actStep]; rw [Function.update_of_ne (Fin.succ_ne_zero j)]
  · simp only [actStep]; rw [Function.update_of_ne (Fin.succ_ne_zero j)]
  · simp only [actStep]; rw [hp, Function.update_self, hs]
    rw [hown j.succ (Fin.succ_ne_zero j), hv]

lemma cur_get (x : ℕ) (j : Fin (d + 1)) :
    getSAck (packSec (d := d) false (fun i => getSAck x i) (fun i => getSDat x i % 7)) j = getSAck x j ∧
    getSDat (packSec (d := d) false (fun i => getSAck x i) (fun i => getSDat x i % 7)) j = getSDat x j :=
  ⟨getSAck_packSec _ _ _ (fun _ => getSAck_lt _ _) (fun _ => Nat.mod_lt _ (by decide)) j, by
    rw [getSDat_packSec _ _ _ (fun _ => getSAck_lt _ _) (fun _ => Nat.mod_lt _ (by decide)) j]
    exact Nat.mod_eq_of_lt (getSDat_lt _ _)⟩

lemma stageS_congr {sec sec' : SecState D d} {j : Fin (d + 1)} (w : WrkState D) (st : Status D)
    (h1 : secPend sec' j = secPend sec j)
    (h2 : (secRcvOf j sec').isSome = (secRcvOf j sec).isSome) :
    stageS sec' j w st = stageS sec j w st := by
  unfold stageS stage; rw [h1, h2]

omit [Fintype V] in
/-- The handshake invariant of a worker with a pending request. -/
lemma hs_pend {M : GMap D} {emb : ℕ → V} {n : ℕ} {sec : SecState D d} {j : Fin (d + 1)}
    {c : Config V (TeamState D d) (Fin (d + 2) → ℕ) D (d + 2)} {w : WrkState D} {asgn : Option (ℕ × Fin D)}
    (hh : WrkHsInv G h b M emb n sec j c w asgn) {req : Req D} (hp : secPend sec j = some req) :
    c.status j.succ = .here ∧ ∃ after, w = .recvRep (.recving [] false) after ∧
      secRcvOf j sec = none ∧ secLock sec ≠ some j ∧
      ((req = .idle ∧ after = .wantTry) ∨
       (req = .lock ∧ (∃ u p q dg pa ba, after = .wantLock u p q dg pa ba) ∧ True)) := by
  rcases hh.2 with ⟨_, _, _, _, _, _, _, _, _, h0, _⟩ | ⟨h1, req', after, hw, hp', hr, _, _, _, _, _, hc⟩ | ⟨_, _, _, _, _, h0, _⟩ | ⟨_, _, h0, _⟩
  · rw [hp] at h0; cases h0
  · rw [hp] at hp'; cases hp'
    rcases hc with ⟨h2, h3, _, h4⟩ | ⟨u, p, q, dg, pa, ba, h2, h3, _, h4⟩
    · exact ⟨h1, after, hw, hr, h4, Or.inl ⟨h2, h3⟩⟩
    · exact ⟨h1, after, hw, hr, h4, Or.inr ⟨h2, ⟨u, p, q, dg, pa, ba, h3⟩, trivial⟩⟩
  · rw [hp] at h0; cases h0
  · rw [hp] at h0; cases h0

omit [Fintype V] in
/-- The handshake invariant of the worker the secretary is receiving from. -/
lemma hs_rcv {M : GMap D} {emb : ℕ → V} {n : ℕ} {sec : SecState D d} {j : Fin (d + 1)}
    {c : Config V (TeamState D d) (Fin (d + 2) → ℕ) D (d + 2)} {w : WrkState D} {asgn : Option (ℕ × Fin D)}
    (hh : WrkHsInv G h b M emb n sec j c w asgn) {rcv : RcvState} (hp : secRcvOf j sec = some rcv) :
    c.status j.succ = .here ∧ ∃ req after sndOpt,
      ((∃ snd, w = .sendReq snd after ∧ sndOpt = some snd) ∨
       (w = .recvRep (.recving [] false) after ∧ sndOpt = none ∧
        secRcvOf j sec = some (.closing (encReqBits D req)))) ∧
      HsPhase (encReqBits D req) (getWDat (c.board h j.succ)) (getSAck (c.board h 0) j)
        sndOpt (some rcv) ∧
      secSndOf j sec = none ∧ secPend sec j = none ∧
      ReqCompat G b M emb (secLock sec) j asgn req after := by
  rcases hh.2 with ⟨h1, req, after, so, ho, hph, _, _, h2, h3, h4⟩ | ⟨_, _, _, _, _, h0, _⟩ | ⟨_, _, _, _, _, _, h0, _⟩ | ⟨h0, _⟩
  · rw [hp] at hph; exact ⟨h1, req, after, so, ho, hph, h2, h3, h4⟩
  all_goals rw [hp] at h0; cases h0

omit [Fintype V] in
/-- The handshake invariant of the worker the secretary is sending to. -/
lemma hs_snd {M : GMap D} {emb : ℕ → V} {n : ℕ} {sec : SecState D d} {j : Fin (d + 1)}
    {c : Config V (TeamState D d) (Fin (d + 2) → ℕ) D (d + 2)} {w : WrkState D} {asgn : Option (ℕ × Fin D)}
    (hh : WrkHsInv G h b M emb n sec j c w asgn) {snd : SndState} (hp : secSndOf j sec = some snd) :
    c.status j.succ = .here ∧ ∃ rep after rcv, w = .recvRep rcv after ∧ secPend sec j = none ∧
      HsPhase (encRepBits D rep) (getSDat (c.board h 0) j) (getWAck (c.board h j.succ))
        (some snd) (some rcv) := by
  rcases hh.2 with ⟨_, _, _, _, _, _, _, _, h0, _⟩ | ⟨_, _, _, _, _, _, h0, _⟩ | ⟨h1, rep, after, rcv, hw, h2, _, _, _, hph, _⟩ | ⟨_, h0, _⟩
  · rw [hp] at h0; cases h0
  · rw [hp] at h0; cases h0
  · rw [hp] at hph; exact ⟨h1, rep, after, rcv, hw, h2, hph⟩
  · rw [hp] at h0; cases h0

/-- What the potential comparison says about one step. -/
def Drop (G : PortGraph V D) (h : V) (c c' : Config V (TeamState D d) (Fin (d + 2) → ℕ) D (d + 2)) : Prop :=
  pot1 G c' < pot1 G c ∨ (pot1 G c' = pot1 G c ∧ pot2 h c' < pot2 h c) ∨ SameCh h c c'

/-- **An active step of the secretary lowers the potential or changes nothing**, as long as the walk
has not been announced. -/
lemma sec_drop (hinv : TeamInvData G h b σ t) (hinv' : TeamInvData G h b σ (t + 1))
    (hσ : σ t = (0, true)) (hov : getOver ((tRun G h b σ t).board h 0) = false)
    (hov' : getOver ((tRun G h b σ (t + 1)).board h 0) = false) :
    Drop G h (tRun G h b σ t) (tRun G h b σ (t + 1)) := by
  have hst : (tRun G h b σ t).status 0 = .here := by
    rcases hinv.hsec_stat with h1 | h1
    · exact h1.2
    · exact absurd h1.1 (by rw [hov]; decide)
  have hst' : (tRun G h b σ (t + 1)).status 0 = .here := by
    rcases hinv'.hsec_stat with h1 | h1
    · exact h1.2
    · exact absurd h1.1 (by rw [hov']; decide)
  obtain ⟨hS, hB, hW⟩ := sec_step hinv hσ hst
  have hhs := hinv.hhs hov
  have hE := out_length_le_deg_sum hinv'.hmap _ hinv'.hout_nodup hinv'.hout_valid
  have hsec' : hinv'.secSt = (secAct (Fintype.card V) d D hinv.secSt
      ⟨G.degree h, (tRun G h b σ t).board h, (tRun G h b σ t).entry 0⟩).1 := by
    have := hinv'.hsec_st; rw [show _ = _ from hS] at this; injection this with this; exact this.symm
  have hwst' : hinv'.wst = hinv.wst := funext fun j => by
    rw [← cWrk_eq hinv' j, ← cWrk_eq hinv j]; unfold cWrk; rw [(hW j).1]
  have hstat' : (fun j : Fin (d + 1) => (tRun G h b σ (t + 1)).status j.succ) =
      fun j => (tRun G h b σ t).status j.succ := funext fun j => (hW j).2.1
  set c := tRun G h b σ t with hc
  set c' := tRun G h b σ (t + 1) with hc'
  have p1 : pot1 G c = mu1 (∑ x, G.degree x) hinv.secSt hinv.wst (fun j => c.status j.succ) := by
    unfold pot1; rw [cSec_eq hinv, show cWrk c = hinv.wst from funext (cWrk_eq hinv)]
  have p1' : pot1 G c' = mu1 (∑ x, G.degree x) hinv'.secSt hinv.wst (fun j => c.status j.succ) := by
    unfold pot1; rw [cSec_eq hinv', show cWrk c' = hinv.wst from hwst' ▸ funext (cWrk_eq hinv'), hstat']
  have p2 : pot2 h c = ∑ j : Fin (d + 1), fine hinv.secSt j (hinv.wst j) (c.status j.succ)
      (getWDat (c.board h j.succ)) (getWAck (c.board h j.succ)) (getSAck (c.board h 0) j)
      (getSDat (c.board h 0) j) := by
    unfold pot2 mu2; rw [cSec_eq hinv, show cWrk c = hinv.wst from funext (cWrk_eq hinv)]
  have p2' : pot2 h c' = ∑ j : Fin (d + 1), fine hinv'.secSt j (hinv.wst j) (c.status j.succ)
      (getWDat (c.board h j.succ)) (getWAck (c.board h j.succ)) (getSAck (c'.board h 0) j)
      (getSDat (c'.board h 0) j) := by
    unfold pot2 mu2; rw [cSec_eq hinv', show cWrk c' = hinv.wst from hwst' ▸ funext (cWrk_eq hinv')]
    exact Finset.sum_congr rfl fun j _ => by dsimp only; rw [(hW j).2.1, (hW j).2.2]
  have same : hinv'.secSt = hinv.secSt → (∀ j : Fin (d + 1), getSAck (c'.board h 0) j = getSAck (c.board h 0) j ∧
      getSDat (c'.board h 0) j = getSDat (c.board h 0) j) → Drop G h c c' := fun e1 e2 => by
    refine Or.inr (Or.inr ⟨funext fun i => ?_, funext fun i => ?_, fun j => ⟨(e2 j).1, (e2 j).2, by rw [(hW j).2.2], by rw [(hW j).2.2]⟩⟩)
    · cases i using Fin.cases with
      | zero => rw [show c'.state 0 = _ from hinv'.hsec_st, e1]; exact hinv.hsec_st.symm
      | succ j => exact (hW j).1
    · cases i using Fin.cases with
      | zero => rw [hst', hst]
      | succ j => exact (hW j).2.1
  -- comparison of the slow part when only worker `j₀` changes its stage
  have cmp : ∀ j₀ : Fin (d + 1),
      (∀ j ≠ j₀, stageS hinv'.secSt j (hinv.wst j) (c.status j.succ) =
        stageS hinv.secSt j (hinv.wst j) (c.status j.succ)) →
      3 * (10 * ((∑ x, G.degree x) - (secOut hinv'.secSt).length) +
          stageS hinv'.secSt j₀ (hinv.wst j₀) (c.status j₀.succ)) + secMode hinv'.secSt <
        3 * (10 * ((∑ x, G.degree x) - (secOut hinv.secSt).length) +
          stageS hinv.secSt j₀ (hinv.wst j₀) (c.status j₀.succ)) + secMode hinv.secSt →
      Drop G h c c' := fun j₀ h1 h2 => by
    left; rw [p1, p1']; unfold mu1; dsimp only
    have := sum_change (fun j => stageS hinv.secSt j (hinv.wst j) (c.status j.succ))
      (fun j => stageS hinv'.secSt j (hinv.wst j) (c.status j.succ)) j₀ h1
    omega
  -- comparison of the fast part when only the channel of `j₀` changes
  have cmp2 : ∀ j₀ : Fin (d + 1),
      (∀ j, stageS hinv'.secSt j (hinv.wst j) (c.status j.succ) =
        stageS hinv.secSt j (hinv.wst j) (c.status j.succ)) →
      (secOut hinv'.secSt) = secOut hinv.secSt → secMode hinv'.secSt = secMode hinv.secSt →
      (∀ j ≠ j₀, secSndOf j hinv'.secSt = secSndOf j hinv.secSt ∧
        getSAck (c'.board h 0) j = getSAck (c.board h 0) j ∧
        getSDat (c'.board h 0) j = getSDat (c.board h 0) j) →
      fine hinv'.secSt j₀ (hinv.wst j₀) (c.status j₀.succ)
        (getWDat (c.board h j₀.succ)) (getWAck (c.board h j₀.succ)) (getSAck (c'.board h 0) j₀)
        (getSDat (c'.board h 0) j₀) <
      fine hinv.secSt j₀ (hinv.wst j₀) (c.status j₀.succ)
        (getWDat (c.board h j₀.succ)) (getWAck (c.board h j₀.succ)) (getSAck (c.board h 0) j₀)
        (getSDat (c.board h 0) j₀) →
      Drop G h c c' := fun j₀ h1 h2 h3 h4 h5 => by
    right; left
    refine ⟨?_, ?_⟩
    · rw [p1, p1']; unfold mu1; rw [h2, h3]; simp only [h1]
    · rw [p2, p2']
      have := sum_change (fun j : Fin (d + 1) => fine hinv.secSt j (hinv.wst j) (c.status j.succ)
          (getWDat (c.board h j.succ)) (getWAck (c.board h j.succ)) (getSAck (c.board h 0) j)
          (getSDat (c.board h 0) j))
        (fun j => fine hinv'.secSt j (hinv.wst j) (c.status j.succ)
          (getWDat (c.board h j.succ)) (getWAck (c.board h j.succ)) (getSAck (c'.board h 0) j)
          (getSDat (c'.board h 0) j)) j₀ (fun j hj => by
            obtain ⟨e1, e2, e3⟩ := h4 j hj
            unfold fine; rw [e1, e2, e3])
      omega
  cases hs : hinv.secSt with
  | init =>
    have e : hinv'.secSt = .main (GMap.init (G.degree h)) [] none (fun _ => none) ⟨0, Nat.succ_pos d⟩ := by
      rw [hsec', hs]; rfl
    refine cmp 0 (fun j _ => ?_) ?_
    · rw [e, hs]; cases hinv.wst j <;> rename_i a <;> cases a <;> rfl
    · rw [e, hs]
      have : stageS (.main (GMap.init (G.degree h)) [] none (fun _ => none) ⟨0, Nat.succ_pos d⟩) 0 (hinv.wst 0)
          (c.status (Fin.succ 0)) = stageS (SecState.init (D := D) (d := d)) 0 (hinv.wst 0) (c.status (Fin.succ 0)) := by
        cases hinv.wst 0 <;> rename_i a <;> cases a <;> rfl
      rw [this]; simp [secOut, secMode]
  | main M out lk pend nextJ =>
    rw [hs] at hB hsec'
    have hlt : ¬ Fintype.card V - 1 ≤ M.sz := fun hle => by
      have := secAct_stop (d := d) M out lk pend nextJ ⟨G.degree h, c.board h, c.entry 0⟩ hle
      rw [← hB, hov'] at this; cases this
    obtain ⟨hb, hcase⟩ := secAct_main M out lk pend nextJ ⟨G.degree h, c.board h, c.entry 0⟩ hlt
    have hget : ∀ j : Fin (d + 1), getSAck (c'.board h 0) j = getSAck (c.board h 0) j ∧
        getSDat (c'.board h 0) j = getSDat (c.board h 0) j := fun j => by
      rw [hB, hb]; exact cur_get _ j
    rcases hcase with ⟨j₀, hwd, hr⟩ | ⟨j₀, hlk, hpe, hr⟩ | ⟨j₀, e₀, s, hpe, hr⟩ | ⟨hr, -⟩
    · have e := hsec'.trans hr
      obtain ⟨hhere, snd, after, hw⟩ : c.status j₀.succ = .here ∧ ∃ snd after, hinv.wst j₀ = .sendReq snd after := by
        rcases (hhs j₀).2 with ⟨h0, req, after, so, ho, _⟩ | ⟨_, _, _, _, _, _, _, h0, _⟩ | ⟨_, _, _, _, _, _, _, h0, _⟩ | ⟨_, _, _, h0, _⟩
        · rcases ho with ⟨snd, hw, _⟩ | ⟨_, _, hrc⟩
          · exact ⟨h0, snd, after, hw⟩
          · rw [hs] at hrc; simp [secRcvOf] at hrc
        all_goals exact absurd h0 hwd
      refine cmp j₀ (fun j hj => ?_) ?_
      · rw [e, hs]; exact stageS_congr _ _ rfl (by simp [secRcvOf, Ne.symm hj])
      · rw [e, hs, hw, hhere]; cases after <;> simp [stageS, stage, secOut, secMode]
    · have e := hsec'.trans hr
      obtain ⟨hhere, after, hw, -, -, hc⟩ := hs_pend (hhs j₀) (by rw [hs]; exact hpe)
      rcases hc with ⟨hc, -⟩ | ⟨-, ⟨u, p, q, dg, pa, ba, rfl⟩, -⟩
      · cases hc
      refine cmp j₀ (fun j hj => ?_) ?_
      · rw [e, hs]; exact stageS_congr _ _ (by simp [secPend, Function.update_of_ne hj]) rfl
      · rw [e, hs, hw, hhere]; simp [stageS, stage, secPend, secRcvOf, secOut, secMode, hpe]; omega
    · have e := hsec'.trans hr
      obtain ⟨hhere, after, hw, -, -, hc⟩ := hs_pend (hhs j₀) (by rw [hs]; exact hpe)
      rcases hc with ⟨-, rfl⟩ | ⟨hc, -⟩
      swap
      · cases hc
      rw [e] at hE; simp only [secOut, List.length_cons] at hE
      refine cmp j₀ (fun j hj => ?_) ?_
      · rw [e, hs]; exact stageS_congr _ _ (by simp [secPend, Function.update_of_ne hj]) rfl
      · rw [e, hs, hw, hhere]; simp [stageS, stage, secPend, secRcvOf, secOut, secMode, hpe]; omega
    · exact same ((hsec'.trans hr).trans hs.symm) hget
  | recving M out lk pend j₀ rcv =>
    rw [hs] at hB hsec'
    obtain ⟨hhere, req, after, so, hopt, hph, hsn, hpe, hrc⟩ := hs_rcv (hhs j₀) (rcv := rcv) (by rw [hs]; simp [secRcvOf])
    rcases hrs : rcvStep rcv (getWDat (c.board h j₀.succ)) with ⟨a', res⟩
    have ha' : a' < 3 := by have := rcvStep_lt rcv (getWDat (c.board h j₀.succ)); rw [hrs] at this; exact this
    have hget : c'.board h 0 = packSec (d := d) false (Function.update (fun i => getSAck (c.board h 0) i) j₀ a')
        (fun i => getSDat (c.board h 0) i % 7) → ∀ j : Fin (d + 1),
        getSAck (c'.board h 0) j = Function.update (fun i => getSAck (c.board h 0) i) j₀ a' j ∧
        getSDat (c'.board h 0) j = getSDat (c.board h 0) j := fun hb j => by
      have h3 : ∀ i, Function.update (fun i : Fin (d + 1) => getSAck (c.board h 0) i) j₀ a' i < 3 := fun i => by
        by_cases hi : i = j₀
        · subst hi; rw [Function.update_self]; exact ha'
        · rw [Function.update_of_ne hi]; exact getSAck_lt _ _
      rw [hb, getSAck_packSec _ _ _ h3 (fun _ => Nat.mod_lt _ (by decide)) j,
        getSDat_packSec _ _ _ h3 (fun _ => Nat.mod_lt _ (by decide)) j]
      exact ⟨rfl, Nat.mod_eq_of_lt (getSDat_lt _ _)⟩
    cases res with
    | inl rcv' =>
      have hr : secAct (Fintype.card V) d D (.recving M out lk pend j₀ rcv) ⟨G.degree h, c.board h, c.entry 0⟩ =
          (.recving M out lk pend j₀ rcv', Function.update (c.board h) 0 (packSec (d := d) false
            (Function.update (fun i => getSAck (c.board h 0) i) j₀ a') (fun i => getSDat (c.board h 0) i % 7)), .wait) := by
        simp only [secAct, hrs]
      rw [hr] at hB hsec'
      have hget := hget (by rw [hB]; dsimp only; rw [Function.update_self])
      cases so with
      | none => rw [rcv_none hph] at hrs; simp at hrs
      | some snd =>
        obtain ⟨snd', hw, hsnd⟩ | ⟨-, h0, -⟩ := hopt
        swap
        · cases h0
        cases hsnd
        rcases rcv_meas hph hrs with ⟨rfl, rfl⟩ | hlt
        · refine same (hsec'.trans hs.symm) fun j => ⟨?_, (hget j).2⟩
          rw [(hget j).1]; by_cases hj : j = j₀
          · subst hj; rw [Function.update_self]
          · rw [Function.update_of_ne hj]
        · refine cmp2 j₀ (fun j => ?_) (by rw [hsec', hs]; rfl) (by rw [hsec', hs]; rfl) (fun j hj => ⟨by rw [hsec', hs]; rfl, ?_, (hget j).2⟩) ?_
          · rw [hsec', hs]; refine stageS_congr _ _ rfl ?_
            by_cases hj : j₀ = j <;> simp [secRcvOf, hj]
          · rw [(hget j).1, Function.update_of_ne hj]
          · rw [(hget j₀).1, (hget j₀).2, Function.update_self, hsec', hs, hw]
            simpa [fine, secSndOf, walkM] using hlt
    | inr bs =>
      have hres := hsPhase_rcv_step hph
      rw [hrs] at hres
      obtain ⟨rfl, -, rfl, rfl⟩ := hres
      have hw : hinv.wst j₀ = .recvRep (.recving [] false) after := by
        rcases hopt with ⟨_, _, h0⟩ | ⟨hw, -, -⟩
        · cases h0
        · exact hw
      have hdec := decReqBits_encReqBits D req
      rcases hrc with ⟨rfl, rfl, -⟩ | ⟨u, p, q, dg, pa, ba, rfl, rfl, -⟩ | ⟨u, p, q, dg, fd, rfl, rfl, -⟩
      · have hr : (secAct (Fintype.card V) d D (.recving M out lk pend j₀ rcv) ⟨G.degree h, c.board h, c.entry 0⟩).1 =
            .main M out lk (Function.update pend j₀ (some .idle)) (nextRR j₀) := by
          simp only [secAct, hrs, hdec]
        have e := hsec'.trans hr
        refine cmp j₀ (fun j hj => ?_) ?_
        · rw [e, hs]; exact stageS_congr _ _ (by simp [secPend, Function.update_of_ne hj]) (by simp [secRcvOf, Ne.symm hj])
        · rw [hs] at hpe; simp only [secPend] at hpe
          rw [e, hs, hw, hhere]; simp [stageS, stage, secPend, secRcvOf, secOut, secMode, hpe]; omega
      · have hr : (secAct (Fintype.card V) d D (.recving M out lk pend j₀ rcv) ⟨G.degree h, c.board h, c.entry 0⟩).1 =
            .main M out lk (Function.update pend j₀ (some .lock)) (nextRR j₀) := by
          simp only [secAct, hrs, hdec]
        have e := hsec'.trans hr
        refine cmp j₀ (fun j hj => ?_) ?_
        · rw [e, hs]; exact stageS_congr _ _ (by simp [secPend, Function.update_of_ne hj]) (by simp [secRcvOf, Ne.symm hj])
        · rw [hs] at hpe; simp only [secPend] at hpe
          rw [e, hs, hw, hhere]; simp [stageS, stage, secPend, secRcvOf, secOut, secMode, hpe]; omega
      · have hr : ∃ M', (secAct (Fintype.card V) d D (.recving M out lk pend j₀ rcv) ⟨G.degree h, c.board h, c.entry 0⟩).1 =
            .sending M' out none pend (nextRR j₀) j₀ ⟨encRepBits D .ack, false⟩ := by
          simp only [secAct, hrs, hdec]; exact ⟨_, rfl⟩
        obtain ⟨M', hr⟩ := hr
        have e := hsec'.trans hr
        refine cmp j₀ (fun j hj => ?_) ?_
        · rw [e, hs]; exact stageS_congr _ _ rfl (by simp [secRcvOf, Ne.symm hj])
        · rw [hs] at hpe; simp only [secPend] at hpe
          rw [e, hs, hw, hhere]; simp [stageS, stage, secPend, secRcvOf, secOut, secMode, hpe]; omega
  | sending M out lk pend nextJ j₀ snd =>
    rw [hs] at hB hsec'
    obtain ⟨hhere, rep, after, rcv, hw, -, hph⟩ := hs_snd (hhs j₀) (snd := snd) (by rw [hs]; simp [secSndOf])
    rcases hrs : sndStep snd (getWAck (c.board h j₀.succ)) with ⟨s', res⟩
    have hs'7 : s' < 7 := by have := sndStep_lt snd (getWAck (c.board h j₀.succ)); rw [hrs] at this; exact this
    cases res with
    | inl snd' =>
      have hr : secAct (Fintype.card V) d D (.sending M out lk pend nextJ j₀ snd) ⟨G.degree h, c.board h, c.entry 0⟩ =
          (.sending M out lk pend nextJ j₀ snd', Function.update (c.board h) 0 (packSec (d := d) false
            (fun i => getSAck (c.board h 0) i) (Function.update (fun i => getSDat (c.board h 0) i % 7) j₀ s')), .wait) := by
        simp only [secAct, hrs]
      rw [hr] at hB hsec'
      have hget : ∀ j : Fin (d + 1), getSAck (c'.board h 0) j = getSAck (c.board h 0) j ∧
          getSDat (c'.board h 0) j = Function.update (fun i => getSDat (c.board h 0) i) j₀ s' j := fun j => by
        have h7 : ∀ i, Function.update (fun i : Fin (d + 1) => getSDat (c.board h 0) i % 7) j₀ s' i < 7 := fun i => by
          by_cases hi : i = j₀
          · subst hi; rw [Function.update_self]; exact hs'7
          · rw [Function.update_of_ne hi]; exact Nat.mod_lt _ (by decide)
        rw [hB]; dsimp only
        rw [Function.update_self, getSAck_packSec _ _ _ (fun _ => getSAck_lt _ _) h7 j,
          getSDat_packSec _ _ _ (fun _ => getSAck_lt _ _) h7 j]
        refine ⟨rfl, ?_⟩
        by_cases hj : j = j₀
        · subst hj; rw [Function.update_self, Function.update_self]
        · rw [Function.update_of_ne hj, Function.update_of_ne hj]; exact Nat.mod_eq_of_lt (getSDat_lt _ _)
      rcases snd_meas hph hrs with ⟨rfl, rfl⟩ | hlt
      · refine same (hsec'.trans hs.symm) fun j => ⟨(hget j).1, ?_⟩
        rw [(hget j).2]; by_cases hj : j = j₀
        · subst hj; rw [Function.update_self]
        · rw [Function.update_of_ne hj]
      · refine cmp2 j₀ (fun j => ?_) (by rw [hsec', hs]; rfl) (by rw [hsec', hs]; rfl) (fun j hj => ⟨?_, (hget j).1, ?_⟩) ?_
        · rw [hsec', hs]; exact stageS_congr _ _ rfl rfl
        · rw [hsec', hs]; simp [secSndOf, Ne.symm hj]
        · rw [(hget j).2, Function.update_of_ne hj]
        · rw [(hget j₀).1, (hget j₀).2, Function.update_self, hsec', hs, hw]
          simpa [fine, secSndOf, walkM] using hlt
    | inr u =>
      have hr : (secAct (Fintype.card V) d D (.sending M out lk pend nextJ j₀ snd) ⟨G.degree h, c.board h, c.entry 0⟩).1 =
          .main M out lk pend nextJ := by
        simp only [secAct, hrs]
      have e := hsec'.trans hr
      refine cmp j₀ (fun j hj => ?_) ?_
      · rw [e, hs]; exact stageS_congr _ _ rfl rfl
      · rw [e, hs, stageS_congr (sec := .main M out lk pend nextJ) (sec' := .sending M out lk pend nextJ j₀ snd) _ _ rfl rfl]
        simp [secOut, secMode]

end Decrease

section WorkerDecrease
open Classical

variable {V : Type*} [Fintype V] {d D : ℕ} {G : PortGraph V D} {h b : V}
  {σ : ℕ → Fin (d + 2) × Bool} {t : ℕ}

/-- The worker is on one of its walks. -/
def isWalk {D : ℕ} : WrkState D → Bool
  | .sendReq .. | .recvRep .. | .phase2 _ => false
  | _ => true

/-- An action on a walk shortens the walk, or ends it with a request at home. -/
lemma wrkAct_walk (n : ℕ) (j : Fin (d + 1)) (w : WrkState D) (hw : isWalk w = true)
    (v : View (Fin (d + 2) → ℕ) D) :
    ((∃ s a, (wrkAct n d D j w v).1 = .sendReq s a) ∧ (wrkAct n d D j w v).2.2 = .wait ∧
      ∀ sec : SecState D d, stage sec j (wrkAct n d D j w v).1 < stage sec j w) ∨
    (isWalk (wrkAct n d D j w v).1 = true ∧ walkM (wrkAct n d D j w v).1 < walkM w ∧
      ((wrkAct n d D j w v).2.2 = .wait ∨ ∃ p, (wrkAct n d D j w v).2.2 = .go p) ∧
      ∀ sec : SecState D d, stage sec j (wrkAct n d D j w v).1 = stage sec j w) := by
  cases w with
  | sendReq _ _ => cases hw
  | recvRep _ _ => cases hw
  | phase2 _ => cases hw
  | goOut u p pa ba rem =>
    right; cases rem <;> simp [wrkAct, isWalk, walkM, stage]
  | atTarget u p pa ba => right; simp [wrkAct, isWalk, walkM, stage]
  | goBack u p q dg pa ba rem =>
    cases rem with
    | nil => left; simp [wrkAct, stage]
    | cons r rs => right; simp [wrkAct, isWalk, walkM, stage]
  | doTour u p q dg pa ba curU rem fd =>
    right; cases rem <;> simp [wrkAct, isWalk, walkM, stage]
  | clearOut u p q dg pa ba fd rem =>
    right; cases rem <;> simp [wrkAct, isWalk, walkM, stage]
  | clearAt u p q dg pa ba fd => right; simp [wrkAct, isWalk, walkM, stage]
  | clearBack u p q dg fd rem =>
    cases rem with
    | nil => left; simp [wrkAct, stage]
    | cons r rs => right; simp [wrkAct, isWalk, walkM, stage]

omit [Fintype V] in
lemma afterAct_go (N : Net V D) (x : V) {a : Action D} (ha : a = .wait ∨ ∃ p, a = .go p) :
    afterAct N x a = .here ∨ ∃ p, afterAct N x a = .transit p := by
  rcases ha with rfl | ⟨p, rfl⟩
  · exact Or.inl rfl
  · by_cases hp : p.val < N.degree x
    · exact Or.inr ⟨p, by simp [afterAct, hp]⟩
    · exact Or.inl (by simp [afterAct, hp])

/-- An event of agent `i` leaves the state, status and node of every other agent alone. -/
lemma step_other {i : Fin (d + 2)} (hi : σ t ≠ (i, true)) :
    (tRun G h b σ (t + 1)).state i = (tRun G h b σ t).state i ∧
    (tRun G h b σ (t + 1)).status i = (tRun G h b σ t).status i ∧
    (tRun G h b σ (t + 1)).pos i = (tRun G h b σ t).pos i := by
  change (step (net G) b _ (tRun G h b σ t) (σ t)).state i = _ ∧
    (step (net G) b _ (tRun G h b σ t) (σ t)).status i = _ ∧
    (step (net G) b _ (tRun G h b σ t) (σ t)).pos i = _
  rcases hs : σ t with ⟨k, fl⟩
  cases fl with
  | false => simp [step]
  | true =>
    have hne : i ≠ k := fun e => hi (by rw [hs, e])
    unfold step; simp only [↓reduceIte]
    split
    · simp [actStep, Function.update_of_ne hne]
    · unfold arriveStep; split_ifs <;> simp [Function.update_of_ne hne]
    · exact ⟨rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl⟩

/-- The effect of an active step of worker `j₀` standing at a node. -/
lemma wrk_step (hinv : TeamInvData G h b σ t) (j₀ : Fin (d + 1)) (hσ : σ t = (j₀.succ, true))
    (hst : (tRun G h b σ t).status j₀.succ = .here) :
    let c := tRun G h b σ t
    let r := wrkAct (Fintype.card V) d D j₀ (hinv.wst j₀) (viewOf (net G) c j₀.succ)
    (tRun G h b σ (t + 1)).state j₀.succ = .wrk j₀ r.1 ∧
    (tRun G h b σ (t + 1)).status j₀.succ = afterAct (net G) (c.pos j₀.succ) r.2.2 ∧
    (c.pos j₀.succ = h → (tRun G h b σ (t + 1)).board h j₀.succ = r.2.1 j₀.succ) ∧
    ∀ i ≠ j₀.succ, (tRun G h b σ (t + 1)).board h i = c.board h i := by
  intro c r
  have hstep : tRun G h b σ (t + 1) = actStep (net G) (teamProto (Fintype.card V) d D) c j₀.succ := by
    change step (net G) b _ c (σ t) = _
    rw [hσ]; simp [step, show c.status j₀.succ = .here from hst]
  have hs : c.state j₀.succ = .wrk j₀ (hinv.wst j₀) := hinv.hwrk_st j₀
  have hown := (teamProto_own_board (Fintype.card V) d D (c.state j₀.succ) (viewOf (net G) c j₀.succ)).1
  rw [hs] at hown
  rw [hstep]
  refine ⟨?_, ?_, fun hp => ?_, fun i hi => ?_⟩
  · simp only [actStep, Function.update_self]; rw [hs]; rfl
  · simp only [actStep, Function.update_self]; rw [hs]; rfl
  · simp only [actStep]
    have : Function.update c.board (c.pos j₀.succ)
        ((teamProto (Fintype.card V) d D).act (c.state j₀.succ) (viewOf (net G) c j₀.succ)).2.1 h =
        ((teamProto (Fintype.card V) d D).act (c.state j₀.succ) (viewOf (net G) c j₀.succ)).2.1 := by
      conv_lhs => rw [← hp]
      exact Function.update_self ..
    rw [this, hs]; rfl
  · simp only [actStep]
    by_cases hp : h = c.pos j₀.succ
    · have : Function.update c.board (c.pos j₀.succ)
          ((teamProto (Fintype.card V) d D).act (c.state j₀.succ) (viewOf (net G) c j₀.succ)).2.1 h =
          ((teamProto (Fintype.card V) d D).act (c.state j₀.succ) (viewOf (net G) c j₀.succ)).2.1 := by
        conv_lhs => rw [hp]
        exact Function.update_self ..
      rw [this, hs, hown i hi]
      change c.board (c.pos j₀.succ) i = _; rw [← hp]
    · rw [Function.update_of_ne hp]

/-- The effect of an arrival of worker `j₀`. -/
lemma wrk_arrive (j₀ : Fin (d + 1)) (hσ : σ t = (j₀.succ, true)) {q : Fin D}
    (hst : (tRun G h b σ t).status j₀.succ = .transit q) :
    (tRun G h b σ (t + 1)).state = (tRun G h b σ t).state ∧
    (tRun G h b σ (t + 1)).board = (tRun G h b σ t).board ∧
    ((tRun G h b σ (t + 1)).status j₀.succ = .dead ∨ (tRun G h b σ (t + 1)).status j₀.succ = .here) := by
  have hstep : tRun G h b σ (t + 1) = arriveStep (net G) b (tRun G h b σ t) j₀.succ q := by
    change step (net G) b _ (tRun G h b σ t) (σ t) = _
    rw [hσ]; simp [step, hst]
  rw [hstep]; unfold arriveStep; split_ifs <;> simp

/-- **An active step of a worker lowers the potential or changes nothing**, as long as the walk has
not been announced. -/
lemma wrk_drop (hinv : TeamInvData G h b σ t) (hinv' : TeamInvData G h b σ (t + 1)) (j₀ : Fin (d + 1))
    (hσ : σ t = (j₀.succ, true)) (hov : getOver ((tRun G h b σ t).board h 0) = false) :
    Drop G h (tRun G h b σ t) (tRun G h b σ (t + 1)) := by
  have hhs := hinv.hhs hov j₀
  have hot : ∀ i ≠ j₀.succ, σ t ≠ (i, true) := fun i hi e => hi (by rw [hσ] at e; exact (Prod.mk.inj e).1.symm)
  have hsec' : hinv'.secSt = hinv.secSt := by
    rw [← cSec_eq hinv', ← cSec_eq hinv]; unfold cSec
    rw [(step_other (hot 0 (Fin.succ_ne_zero j₀).symm)).1]
  have hwne : ∀ j ≠ j₀, hinv'.wst j = hinv.wst j := fun j hj => by
    rw [← cWrk_eq hinv' j, ← cWrk_eq hinv j]; unfold cWrk
    rw [(step_other (hot j.succ (fun e => hj (Fin.succ_inj.mp e)))).1]
  have hsne : ∀ j ≠ j₀, (tRun G h b σ (t + 1)).status j.succ = (tRun G h b σ t).status j.succ := fun j hj =>
    (step_other (hot j.succ (fun e => hj (Fin.succ_inj.mp e)))).2.1
  have hbne : ∀ i ≠ j₀.succ, (tRun G h b σ (t + 1)).board h i = (tRun G h b σ t).board h i := by
    cases hst : (tRun G h b σ t).status j₀.succ with
    | here => exact (wrk_step hinv j₀ hσ hst).2.2.2
    | transit q => intro i _; rw [(wrk_arrive j₀ hσ hst).2.1]
    | dead =>
      intro i _
      have : tRun G h b σ (t + 1) = tRun G h b σ t := by
        change step (net G) b _ (tRun G h b σ t) (σ t) = _
        rw [hσ]; simp [step, hst]
      rw [this]
    | done o =>
      intro i _
      have : tRun G h b σ (t + 1) = tRun G h b σ t := by
        change step (net G) b _ (tRun G h b σ t) (σ t) = _
        rw [hσ]; simp [step, hst]
      rw [this]
  have hstate' : (tRun G h b σ (t + 1)).state j₀.succ = .wrk j₀ (hinv'.wst j₀) := hinv'.hwrk_st j₀
  set c := tRun G h b σ t with hc
  set c' := tRun G h b σ (t + 1) with hc'
  have p1 : pot1 G c = mu1 (∑ x, G.degree x) hinv.secSt hinv.wst (fun j => c.status j.succ) := by
    unfold pot1; rw [cSec_eq hinv, show cWrk c = hinv.wst from funext (cWrk_eq hinv)]
  have p1' : pot1 G c' = mu1 (∑ x, G.degree x) hinv.secSt hinv'.wst (fun j => c'.status j.succ) := by
    unfold pot1; rw [cSec_eq hinv', show cWrk c' = hinv'.wst from funext (cWrk_eq hinv'), hsec']
  have p2 : pot2 h c = mu2 hinv.secSt hinv.wst (fun j => c.status j.succ) (c.board h) := by
    unfold pot2; rw [cSec_eq hinv, show cWrk c = hinv.wst from funext (cWrk_eq hinv)]
  have p2' : pot2 h c' = mu2 hinv.secSt hinv'.wst (fun j => c'.status j.succ) (c'.board h) := by
    unfold pot2; rw [cSec_eq hinv', show cWrk c' = hinv'.wst from funext (cWrk_eq hinv'), hsec']
  have same : hinv'.wst j₀ = hinv.wst j₀ → c'.status j₀.succ = c.status j₀.succ →
      getWDat (c'.board h j₀.succ) = getWDat (c.board h j₀.succ) →
      getWAck (c'.board h j₀.succ) = getWAck (c.board h j₀.succ) → Drop G h c c' := fun e1 e2 e3 e4 => by
    refine Or.inr (Or.inr ⟨funext fun i => ?_, funext fun i => ?_, fun j => ⟨?_, ?_, ?_, ?_⟩⟩)
    · by_cases hi : i = j₀.succ
      · subst hi; rw [hstate', e1]; exact (hinv.hwrk_st j₀).symm
      · exact (step_other (hot i hi)).1
    · by_cases hi : i = j₀.succ
      · subst hi; exact e2
      · exact (step_other (hot i hi)).2.1
    · rw [hbne 0 (Fin.succ_ne_zero j₀).symm]
    · rw [hbne 0 (Fin.succ_ne_zero j₀).symm]
    · by_cases hj : j = j₀
      · subst hj; exact e3
      · rw [hbne j.succ (fun e => hj (Fin.succ_inj.mp e))]
    · by_cases hj : j = j₀
      · subst hj; exact e4
      · rw [hbne j.succ (fun e => hj (Fin.succ_inj.mp e))]
  have hsum1 := sum_change (fun j => stageS hinv.secSt j (hinv.wst j) (c.status j.succ))
      (fun j => stageS hinv.secSt j (hinv'.wst j) (c'.status j.succ)) j₀
      (fun j hj => by rw [hwne j hj, hsne j hj])
  have cmp : stageS hinv.secSt j₀ (hinv'.wst j₀) (c'.status j₀.succ) <
      stageS hinv.secSt j₀ (hinv.wst j₀) (c.status j₀.succ) → Drop G h c c' := fun h2 => by
    left; rw [p1, p1']; unfold mu1; dsimp only; omega
  have cmp2 : stageS hinv.secSt j₀ (hinv'.wst j₀) (c'.status j₀.succ) =
      stageS hinv.secSt j₀ (hinv.wst j₀) (c.status j₀.succ) →
      fine hinv.secSt j₀ (hinv'.wst j₀) (c'.status j₀.succ) (getWDat (c'.board h j₀.succ))
        (getWAck (c'.board h j₀.succ)) (getSAck (c.board h 0) j₀) (getSDat (c.board h 0) j₀) <
      fine hinv.secSt j₀ (hinv.wst j₀) (c.status j₀.succ) (getWDat (c.board h j₀.succ))
        (getWAck (c.board h j₀.succ)) (getSAck (c.board h 0) j₀) (getSDat (c.board h 0) j₀) →
      Drop G h c c' := fun h1 h2 => by
    right; left
    refine ⟨?_, ?_⟩
    · rw [p1, p1']; unfold mu1; dsimp only; omega
    · rw [p2, p2']; unfold mu2; rw [hbne 0 (Fin.succ_ne_zero j₀).symm]
      have := sum_change (fun j : Fin (d + 1) => fine hinv.secSt j (hinv.wst j) (c.status j.succ)
          (getWDat (c.board h j.succ)) (getWAck (c.board h j.succ)) (getSAck (c.board h 0) j)
          (getSDat (c.board h 0) j))
        (fun j => fine hinv.secSt j (hinv'.wst j) (c'.status j.succ)
          (getWDat (c'.board h j.succ)) (getWAck (c'.board h j.succ)) (getSAck (c.board h 0) j)
          (getSDat (c.board h 0) j)) j₀ (fun j hj => by
            rw [hwne j hj, hsne j hj, hbne j.succ (fun e => hj (Fin.succ_inj.mp e))])
      dsimp only; omega
  have hp2 : isPhase2 (hinv.wst j₀) = false := hhs.1
  have hwalk : WrkWalkInv G h b (secMap (G.degree h) hinv.secSt) hinv.emb j₀ c (hinv.wst j₀)
    (hinv.assigned j₀) (secLock hinv.secSt) := hinv.hwalk j₀
  -- on a walk no message is on its way to the worker
  have hnosnd : isWalk (hinv.wst j₀) = true → secSndOf j₀ hinv.secSt = none := fun hw => by
    rcases hhs.2 with ⟨_, _, _, _, _, _, _, _, h0, _⟩ | ⟨_, _, _, _, _, _, h0, _⟩ | ⟨_, _, _, _, h0, _⟩ | ⟨_, h0, _⟩
    · exact h0
    · exact h0
    · rw [h0] at hw; cases hw
    · exact h0
  cases hst : c.status j₀.succ with
  | dead =>
    have : c' = c := by
      change step (net G) b _ c (σ t) = _; rw [hσ]; simp [step, hst]
    rw [this]; exact Or.inr (Or.inr ⟨rfl, rfl, fun _ => ⟨rfl, rfl, rfl, rfl⟩⟩)
  | done o =>
    have : c' = c := by
      change step (net G) b _ c (σ t) = _; rw [hσ]; simp [step, hst]
    rw [this]; exact Or.inr (Or.inr ⟨rfl, rfl, fun _ => ⟨rfl, rfl, rfl, rfl⟩⟩)
  | transit q =>
    obtain ⟨e1, e2, e3⟩ := wrk_arrive j₀ hσ hst
    have ew : hinv'.wst j₀ = hinv.wst j₀ := by
      rw [← cWrk_eq hinv' j₀, ← cWrk_eq hinv j₀]; unfold cWrk; rw [e1]
    have hw : isWalk (hinv.wst j₀) = true := by
      unfold WrkWalkInv at hwalk; rw [hst] at hwalk
      rcases hwalk with h0 | ⟨-, h1, h2, -⟩
      · rw [hp2] at h0; cases h0
      · cases hww : hinv.wst j₀ with
        | sendReq s a => exact absurd hww (h1 s a)
        | recvRep s a => exact absurd hww (h2 s a)
        | phase2 _ => rw [hww] at hp2; cases hp2
        | _ => rfl
    rcases e3 with e3 | e3
    · refine cmp ?_
      rw [ew, show c'.status j₀.succ = _ from e3, hst]
      cases hww : hinv.wst j₀ <;> rw [hww] at hw <;> first | (simp [stageS, stage]; done) | cases hw
    · refine cmp2 ?_ ?_
      · rw [ew, show c'.status j₀.succ = _ from e3, hst]; rfl
      · rw [ew, show c'.status j₀.succ = _ from e3, hst, show c'.board = c.board from e2]
        simp [fine, transitM]
  | here =>
    obtain ⟨eS, eT, eB, -⟩ := wrk_step hinv j₀ hσ hst
    have ew : hinv'.wst j₀ = (wrkAct (Fintype.card V) d D j₀ (hinv.wst j₀) (viewOf (net G) c j₀.succ)).1 := by
      have := hstate'.symm.trans eS; injection this
    have eT : c'.status j₀.succ = afterAct (net G) (c.pos j₀.succ)
      (wrkAct (Fintype.card V) d D j₀ (hinv.wst j₀) (viewOf (net G) c j₀.succ)).2.2 := eT
    unfold WrkWalkInv at hwalk; rw [hst] at hwalk; dsimp only at hwalk
    by_cases hw : isWalk (hinv.wst j₀) = true
    · rcases wrkAct_walk (Fintype.card V) j₀ (hinv.wst j₀) hw (viewOf (net G) c j₀.succ) with
        ⟨-, ha, hlt⟩ | ⟨hw', hlt, ha, hstg⟩
      · refine cmp ?_
        rw [ew, show c'.status j₀.succ = _ from eT, ha, hst]; exact hlt _
      · have hn := hnosnd hw
        have hz : ∀ (w : WrkState D) (st : Status D) (x y z u : ℕ), isWalk w = true →
            fine hinv.secSt j₀ w st x y z u = 2 * walkM w + transitM st := fun w st x y z u hh => by
          unfold fine; rw [hn]; cases w <;> first | rfl | cases hh
        refine cmp2 ?_ ?_
        · rw [ew, show c'.status j₀.succ = _ from eT, hst]
          rcases afterAct_go (net G) (c.pos j₀.succ) ha with h1 | ⟨p, h1⟩ <;> rw [h1] <;> exact hstg _
        · rw [ew, hz _ _ _ _ _ _ hw', hz _ _ _ _ _ _ hw, show c'.status j₀.succ = _ from eT, hst]
          rcases afterAct_go (net G) (c.pos j₀.succ) ha with h1 | ⟨p, h1⟩ <;> rw [h1] <;>
            simp only [transitM] <;> omega
    · cases hww : hinv.wst j₀ with
      | sendReq snd after =>
        have hph : c.pos j₀.succ = h := by rw [hww] at hwalk; cases after <;> exact hwalk.1
        have hb : (viewOf (net G) c j₀.succ).board = c.board h := by unfold viewOf; rw [hph]
        obtain ⟨req, hp, hsn, hpe⟩ : ∃ req, HsPhase (encReqBits D req) (getWDat (c.board h j₀.succ))
            (getSAck (c.board h 0) j₀) (some snd) (secRcvOf j₀ hinv.secSt) ∧
            secSndOf j₀ hinv.secSt = none ∧ secPend hinv.secSt j₀ = none := by
          rcases hhs.2 with ⟨_, req, a, so, ho, hp, _, _, h1, h2, _⟩ | ⟨_, _, _, h0, _⟩ | ⟨_, _, _, _, h0, _⟩ | ⟨_, _, _, _, _, _, _, h0⟩
          · rcases ho with ⟨s, h3, h4⟩ | ⟨h3, _⟩
            · rw [hww] at h3; cases h3; subst h4; exact ⟨req, hp, h1, h2⟩
            · rw [hww] at h3; cases h3
          · rw [hww] at h0; cases h0
          · rw [hww] at h0; cases h0
          · rcases h0 with h0 | ⟨h0, _⟩
            · exact absurd hst h0
            · exact absurd hww (h0 snd after)
        rcases hrs : sndStep snd (getSAck (c.board h 0) j₀) with ⟨w', res⟩
        have hw7 : w' < 7 := by have := sndStep_lt snd (getSAck (c.board h 0) j₀); rw [hrs] at this; exact this
        have eB := eB hph
        cases res with
        | inl snd' =>
          have hr : wrkAct (Fintype.card V) d D j₀ (.sendReq snd after) (viewOf (net G) c j₀.succ) =
              (.sendReq snd' after, Function.update (c.board h) j₀.succ (packWrk w'
                (getWAck (c.board h j₀.succ)) (getTok (c.board h j₀.succ)) 0), .wait) := by
            simp only [wrkAct, hb, hov, hrs, Bool.false_eq_true, ↓reduceIte]
          rw [hww, hr] at ew eT eB
          dsimp only at eB; rw [Function.update_self] at eB
          have ha : getWAck (c'.board h j₀.succ) = getWAck (c.board h j₀.succ) := by
            rw [eB]; exact getWAck_packWrk hw7 (getWAck_lt _)
          have hd : getWDat (c'.board h j₀.succ) = w' := by rw [eB]; exact getWDat_packWrk hw7
          have eT : c'.status j₀.succ = .here := eT
          rcases snd_meas hp hrs with ⟨rfl, rfl⟩ | hlt
          · exact same (ew.trans hww.symm) (eT.trans hst.symm) hd ha
          · refine cmp2 ?_ ?_
            · rw [ew, eT, hst, hww]; cases after <;> rfl
            · rw [ew, eT, hst, hww, ha, hd]; simpa [fine, walkM, hsn] using hlt
        | inr u =>
          have hr : wrkAct (Fintype.card V) d D j₀ (.sendReq snd after) (viewOf (net G) c j₀.succ) =
              (.recvRep (.recving [] false) after, Function.update (c.board h) j₀.succ (packWrk w'
                (getWAck (c.board h j₀.succ)) (getTok (c.board h j₀.succ)) 0), .wait) := by
            simp only [wrkAct, hb, hov, hrs, Bool.false_eq_true, ↓reduceIte]
          rw [hww, hr] at ew eT eB
          have eT : c'.status j₀.succ = .here := eT
          have hs2 := hsPhase_snd_step hp
          rw [hrs] at hs2
          have hcl := hsPhase_none_snd hs2.2
          refine cmp2 ?_ ?_
          · rw [ew, eT, hst, hww]; cases after <;> simp [stageS, stage, hpe, hcl]
          · rw [ew, eT, hst, hww]; simp [fine, walkM, hsn, hsM]
      | recvRep rcv after =>
        have hph : c.pos j₀.succ = h := by rw [hww] at hwalk; cases after <;> exact hwalk.1
        have hb : (viewOf (net G) c j₀.succ).board = c.board h := by unfold viewOf; rw [hph]
        have eB := eB hph
        have noop : rcv = .recving [] false → getSDat (c.board h 0) j₀ = 0 →
            getWAck (c.board h j₀.succ) = 0 → Drop G h c c' := fun h1 h2 h3 => by
          subst h1
          have hrs : rcvStep (.recving [] false) (getSDat (c.board h 0) j₀) = (0, .inl (.recving [] false)) := by
            rw [h2]; rfl
          have hr : wrkAct (Fintype.card V) d D j₀ (.recvRep (.recving [] false) after) (viewOf (net G) c j₀.succ) =
              (.recvRep (.recving [] false) after, Function.update (c.board h) j₀.succ
                (packWrk (getWDat (c.board h j₀.succ)) 0 (getTok (c.board h j₀.succ)) 0), .wait) := by
            simp only [wrkAct, hb, hov, hrs, Bool.false_eq_true, ↓reduceIte]
          rw [hww, hr] at ew eT eB
          dsimp only at eB; rw [Function.update_self] at eB
          have eT : c'.status j₀.succ = .here := eT
          exact same (ew.trans hww.symm) (eT.trans hst.symm)
            (by rw [eB]; exact getWDat_packWrk (getWDat_lt _))
            (by rw [eB, h3]; exact getWAck_packWrk (getWDat_lt _) (by decide))
        rcases hhs.2 with ⟨_, req, a, so, ho, _, h1, h2, _⟩ | ⟨_, _, _, h0, _, _, _, _, _, h1, h2, _⟩ | ⟨_, rep, a, rcv', h0, hpe, hrc, _, _, hp, hcomp⟩ | ⟨_, _, _, _, _, _, _, h0⟩
        · rcases ho with ⟨s, h3, _⟩ | ⟨h3, _⟩
          · rw [hww] at h3; cases h3
          · rw [hww] at h3; cases h3; exact noop rfl h1 h2
        · rw [hww] at h0; cases h0; exact noop rfl h1 h2
        · rw [hww] at h0; cases h0
          rcases hrs : rcvStep rcv (getSDat (c.board h 0) j₀) with ⟨a', res⟩
          have ha3 : a' < 3 := by have := rcvStep_lt rcv (getSDat (c.board h 0) j₀); rw [hrs] at this; exact this
          cases res with
          | inl rcv' =>
            have hr : wrkAct (Fintype.card V) d D j₀ (.recvRep rcv after) (viewOf (net G) c j₀.succ) =
                (.recvRep rcv' after, Function.update (c.board h) j₀.succ
                  (packWrk (getWDat (c.board h j₀.succ)) a' (getTok (c.board h j₀.succ)) 0), .wait) := by
              simp only [wrkAct, hb, hov, hrs, Bool.false_eq_true, ↓reduceIte]
            rw [hww, hr] at ew eT eB
            dsimp only at eB; rw [Function.update_self] at eB
            have eT : c'.status j₀.succ = .here := eT
            have hd : getWDat (c'.board h j₀.succ) = getWDat (c.board h j₀.succ) := by
              rw [eB]; exact getWDat_packWrk (getWDat_lt _)
            have ha : getWAck (c'.board h j₀.succ) = a' := by
              rw [eB]; exact getWAck_packWrk (getWDat_lt _) ha3
            cases hsn : secSndOf j₀ hinv.secSt with
            | none => rw [hsn] at hp; rw [show rcvStep rcv (getSDat (c.board h 0) j₀) = _ from rcv_none hp] at hrs; simp at hrs
            | some snd =>
              rw [hsn] at hp
              rcases rcv_meas hp hrs with ⟨rfl, rfl⟩ | hlt
              · exact same (ew.trans hww.symm) (eT.trans hst.symm) hd ha
              · refine cmp2 ?_ ?_
                · rw [ew, eT, hst, hww]; cases after <;> rfl
                · rw [ew, eT, hst, hww, ha, hd]; simpa [fine, walkM, hsn] using hlt
          | inr bs =>
            have hs2 := hsPhase_rcv_step hp
            rw [show rcvStep rcv (getSDat ((run (net G) b h (teamProto (Fintype.card V) d D) σ t).board h 0) j₀) = _ from hrs] at hs2
            obtain ⟨-, -, -, rfl⟩ := hs2
            have hdec := decRepBits_encRepBits D rep
            refine cmp ?_
            rcases hcomp with ⟨u, p, pa, ba, rfl, rfl, _⟩ | ⟨u, p, q, dg, pa, ba, tour, rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩
            all_goals
              rw [hww] at ew eT
              simp only [wrkAct, hb, hov, hrs, hdec, Bool.false_eq_true, ↓reduceIte] at ew eT
              rw [ew, show c'.status j₀.succ = .here from eT, hst, hww]
              simp [stageS, stage, hpe, hrc]
        · rcases h0 with h0 | ⟨_, h0⟩
          · exact absurd hst h0
          · exact absurd hww (h0 rcv after)
      | phase2 _ => rw [hww] at hp2; cases hp2
      | _ => rw [hww] at hw; exact absurd rfl hw

end WorkerDecrease

/-! ## Liveness, part 4: the covering walk is announced -/

lemma exists_min_from (f : ℕ → ℕ) (T₀ : ℕ) : ∃ T, T₀ ≤ T ∧ ∀ t, T₀ ≤ t → f T ≤ f t := by
  obtain ⟨m, ⟨T, hT, rfl⟩, hmin⟩ := WellFounded.has_min Nat.lt_wfRel.wf
    {m | ∃ T, T₀ ≤ T ∧ f T = m} ⟨_, T₀, le_rfl, rfl⟩
  exact ⟨T, hT, fun t ht => Nat.le_of_not_lt (hmin (f t) ⟨t, ht, rfl⟩)⟩

/-- A lexicographic potential that drops at every step outside `S` forces `S` from some instant on. -/
lemma eventually_stays (p q : ℕ → ℕ) (S : ℕ → Prop)
    (hstep : ∀ t, p (t + 1) < p t ∨ (p (t + 1) = p t ∧ q (t + 1) < q t) ∨ S t)
    (hS : ∀ t, S t → p (t + 1) = p t ∧ q (t + 1) = q t) : ∃ T, ∀ t, T ≤ t → S t := by
  obtain ⟨T₁, -, h1⟩ := exists_min_from p 0
  have hle : ∀ t, p (t + 1) ≤ p t := fun t => by
    rcases hstep t with h | h | h
    · exact h.le
    · exact h.1.le
    · exact (hS t h).1.le
  have hp : ∀ k, p (T₁ + k) = p T₁ := fun k => by
    refine le_antisymm ?_ (h1 _ (Nat.zero_le _))
    induction k with
    | zero => exact le_rfl
    | succ k ih => exact (hle _).trans ih
  obtain ⟨T₂, h2, h3⟩ := exists_min_from q T₁
  have hp' : ∀ t, T₁ ≤ t → p t = p T₁ := fun t ht => by
    have := hp (t - T₁); rwa [Nat.add_sub_of_le ht] at this
  have hqle : ∀ t, T₁ ≤ t → q (t + 1) ≤ q t := fun t ht => by
    rcases hstep t with h | h | h
    · rw [hp' t ht, hp' (t + 1) (by omega)] at h; exact absurd h (lt_irrefl _)
    · exact h.2.le
    · exact (hS t h).2.le
  have hq : ∀ k, q (T₂ + k) ≤ q T₂ := fun k => by
    induction k with
    | zero => exact le_rfl
    | succ k ih => exact (hqle (T₂ + k) (h2.trans (Nat.le_add_right _ _))).trans ih
  refine ⟨T₂, fun t ht => ?_⟩
  rcases hstep t with h | h | h
  · rw [hp' t (by omega), hp' (t + 1) (by omega)] at h; exact absurd h (lt_irrefl _)
  · have e1 := hq (t - T₂); rw [Nat.add_sub_of_le ht] at e1
    have e2 := h3 (t + 1) (by omega); omega
  · exact h

lemma mem_unres_isRes {D : ℕ} {M : GMap D} {u : ℕ} {p : Fin D} (hm : (u, p) ∈ M.unres) :
    M.isRes u p = false := by
  unfold GMap.unres at hm
  simp only [List.mem_flatMap, List.mem_map, List.mem_filter, Prod.mk.injEq, Bool.and_eq_true,
    Bool.not_eq_true'] at hm
  obtain ⟨u', -, p', ⟨-, -, h1⟩, rfl, rfl⟩ := hm
  exact h1

section Announce
open Classical

variable {V : Type*} [Fintype V] {d D : ℕ} {G : PortGraph V D} {h b : V}
  {σ : ℕ → Fin (d + 2) × Bool} {t : ℕ}

omit [Fintype V] in
lemma sameCh_trans {c₁ c₂ c₃ : Config V (TeamState D d) (Fin (d + 2) → ℕ) D (d + 2)}
    (h1 : SameCh h c₁ c₂) (h2 : SameCh h c₂ c₃) : SameCh h c₁ c₃ :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, fun j =>
    ⟨(h2.2.2 j).1.trans (h1.2.2 j).1, (h2.2.2 j).2.1.trans (h1.2.2 j).2.1,
      (h2.2.2 j).2.2.1.trans (h1.2.2 j).2.2.1, (h2.2.2 j).2.2.2.trans (h1.2.2 j).2.2.2⟩⟩

/-- Every step before the announcement lowers the potential or changes nothing. -/
lemma drop_all (hhb : h ≠ b) (hov : ∀ t, getOver ((tRun G h b σ t).board h 0) = false) (t : ℕ) :
    Drop G h (tRun G h b σ t) (tRun G h b σ (t + 1)) := by
  rcases teamInv_all G h b hhb σ t with ⟨hinv⟩
  rcases teamInv_all G h b hhb σ (t + 1) with ⟨hinv'⟩
  rcases hs : σ t with ⟨i, fl⟩
  cases fl with
  | false =>
    have : tRun G h b σ (t + 1) = tRun G h b σ t := by
      change step (net G) b _ (tRun G h b σ t) (σ t) = _; rw [hs]; simp [step]
    rw [this]; exact Or.inr (Or.inr ⟨rfl, rfl, fun _ => ⟨rfl, rfl, rfl, rfl⟩⟩)
  | true =>
    cases i using Fin.cases with
    | zero => exact sec_drop hinv hinv' hs (hov t) (hov (t + 1))
    | succ j => exact wrk_drop hinv hinv' j hs (hov t)

/-- A worker whose steps change nothing is not on a walk. -/
lemma frozen_wrk (hinv : TeamInvData G h b σ t) (j : Fin (d + 1)) (hσ : σ t = (j.succ, true))
    (hov : getOver ((tRun G h b σ t).board h 0) = false)
    (hs : SameCh h (tRun G h b σ t) (tRun G h b σ (t + 1))) :
    (∀ q, (tRun G h b σ t).status j.succ ≠ .transit q) ∧
    ((tRun G h b σ t).status j.succ = .here → isWalk (hinv.wst j) = false ∧
      (∀ snd after, hinv.wst j = .sendReq snd after →
        sndStep snd (getSAck ((tRun G h b σ t).board h 0) j) =
          (getWDat ((tRun G h b σ t).board h j.succ), .inl snd)) ∧
      (∀ rcv after, hinv.wst j = .recvRep rcv after →
        rcvStep rcv (getSDat ((tRun G h b σ t).board h 0) j) =
          (getWAck ((tRun G h b σ t).board h j.succ), .inl rcv))) := by
  refine ⟨fun q hq => ?_, fun hst => ?_⟩
  · rcases (wrk_arrive j hσ hq).2.2 with h1 | h1 <;> rw [hs.2.1, hq] at h1 <;> cases h1
  obtain ⟨eS, -, eB, -⟩ := wrk_step hinv j hσ hst
  set c := tRun G h b σ t with hc
  set c' := tRun G h b σ (t + 1) with hc'
  have ew : (wrkAct (Fintype.card V) d D j (hinv.wst j) (viewOf (net G) c j.succ)).1 = hinv.wst j := by
    have e1 : c.state j.succ = .wrk j (hinv.wst j) := hinv.hwrk_st j
    have := eS.symm.trans ((congrFun hs.1 j.succ).trans e1); injection this
  have hwalk : WrkWalkInv G h b (secMap (G.degree h) hinv.secSt) hinv.emb j c (hinv.wst j)
    (hinv.assigned j) (secLock hinv.secSt) := hinv.hwalk j
  unfold WrkWalkInv at hwalk; rw [hst] at hwalk; dsimp only at hwalk
  refine ⟨?_, fun snd after hww => ?_, fun rcv after hww => ?_⟩
  · by_contra hw
    have hw : isWalk (hinv.wst j) = true := by simpa using hw
    rcases wrkAct_walk (Fintype.card V) j (hinv.wst j) hw (viewOf (net G) c j.succ) with ⟨-, -, hlt⟩ | ⟨-, hlt, -⟩
    · have := hlt .init; rw [ew] at this; exact lt_irrefl _ this
    · rw [ew] at hlt; exact lt_irrefl _ hlt
  · have hph : c.pos j.succ = h := by rw [hww] at hwalk; cases after <;> exact hwalk.1
    have hb : (viewOf (net G) c j.succ).board = c.board h := by unfold viewOf; rw [hph]
    have eB : c'.board h j.succ = (wrkAct (Fintype.card V) d D j (hinv.wst j) (viewOf (net G) c j.succ)).2.1 j.succ := eB hph
    have h7 := sndStep_lt snd (getSAck (c.board h 0) j)
    have hd := (hs.2.2 j).2.2.1
    rw [hww] at ew eB
    rcases hrs : sndStep snd (getSAck (c.board h 0) j) with ⟨w', res⟩
    rw [hrs] at h7
    simp only [wrkAct, hb, hov, hrs, Bool.false_eq_true, ↓reduceIte] at ew eB
    cases res with
    | inl snd' =>
      simp only [WrkState.sendReq.injEq, and_true] at ew
      simp only [Function.update_self] at eB
      rw [eB, getWDat_packWrk h7] at hd
      rw [ew, ← hd]
    | inr u => simp at ew
  · have hph : c.pos j.succ = h := by rw [hww] at hwalk; cases after <;> exact hwalk.1
    have hb : (viewOf (net G) c j.succ).board = c.board h := by unfold viewOf; rw [hph]
    have eB : c'.board h j.succ = (wrkAct (Fintype.card V) d D j (hinv.wst j) (viewOf (net G) c j.succ)).2.1 j.succ := eB hph
    have h3 := rcvStep_lt rcv (getSDat (c.board h 0) j)
    have hd := (hs.2.2 j).2.2.2
    rw [hww] at ew eB
    rcases hrs : rcvStep rcv (getSDat (c.board h 0) j) with ⟨a', res⟩
    rw [hrs] at h3
    simp only [wrkAct, hb, hov, hrs, Bool.false_eq_true, ↓reduceIte] at ew eB
    cases res with
    | inl rcv' =>
      simp only [WrkState.recvRep.injEq, and_true] at ew
      simp only [Function.update_self] at eB
      rw [eB, getWAck_packWrk (getWDat_lt _) h3] at hd
      rw [ew, ← hd]
    | inr bs =>
      exfalso; dsimp only at ew
      generalize decRepBits D bs = rr at ew
      cases after <;> cases rr <;> simp at ew

/-- What a secretary whose step changes nothing looks like. -/
lemma frozen_sec (hinv : TeamInvData G h b σ t) (hσ : σ t = (0, true))
    (hov : getOver ((tRun G h b σ t).board h 0) = false)
    (hov' : getOver ((tRun G h b σ (t + 1)).board h 0) = false)
    (hs : SameCh h (tRun G h b σ t) (tRun G h b σ (t + 1))) :
    (∃ M out lk pend nextJ, hinv.secSt = .main M out lk pend nextJ ∧ ¬ Fintype.card V - 1 ≤ M.sz ∧
      (∀ j : Fin (d + 1), getWDat ((tRun G h b σ t).board h j.succ) = 0) ∧
      (lk = none → ∀ j, pend j ≠ some .lock) ∧
      ((∀ j, pend j ≠ some .idle) ∨ ∀ e ∈ M.unres, e ∈ out)) ∨
    (∃ M out lk pend j rcv, hinv.secSt = .recving M out lk pend j rcv ∧
      rcvStep rcv (getWDat ((tRun G h b σ t).board h j.succ)) =
        (getSAck ((tRun G h b σ t).board h 0) j, .inl rcv)) ∨
    (∃ M out lk pend nextJ j snd, hinv.secSt = .sending M out lk pend nextJ j snd ∧
      sndStep snd (getWAck ((tRun G h b σ t).board h j.succ)) =
        (getSDat ((tRun G h b σ t).board h 0) j, .inl snd)) := by
  have hst : (tRun G h b σ t).status 0 = .here := by
    rcases hinv.hsec_stat with h1 | h1
    · exact h1.2
    · exact absurd h1.1 (by rw [hov]; decide)
  obtain ⟨hS, hB, -⟩ := sec_step hinv hσ hst
  set c := tRun G h b σ t with hc
  set c' := tRun G h b σ (t + 1) with hc'
  have ew : (secAct (Fintype.card V) d D hinv.secSt ⟨G.degree h, c.board h, c.entry 0⟩).1 = hinv.secSt := by
    have e1 : c.state 0 = .sec hinv.secSt := hinv.hsec_st
    have := hS.symm.trans ((congrFun hs.1 0).trans e1); injection this
  cases hsec : hinv.secSt with
  | init => rw [hsec] at ew; simp [secAct] at ew
  | main M out lk pend nextJ =>
    rw [hsec] at ew hB
    have hlt : ¬ Fintype.card V - 1 ≤ M.sz := fun hle => by
      have := secAct_stop (d := d) M out lk pend nextJ ⟨G.degree h, c.board h, c.entry 0⟩ hle
      rw [← hB, hov'] at this; cases this
    left
    refine ⟨M, out, lk, pend, nextJ, rfl, hlt, ?_⟩
    rcases (secAct_main M out lk pend nextJ ⟨G.degree h, c.board h, c.entry 0⟩ hlt).2 with
      ⟨j, -, hr⟩ | ⟨j, -, -, hr⟩ | ⟨j, e, s, -, hr⟩ | ⟨-, h1⟩
    · rw [ew] at hr; cases hr
    · rw [ew] at hr; cases hr
    · rw [ew] at hr; cases hr
    · exact h1
  | recving M out lk pend j rcv =>
    right; left
    refine ⟨M, out, lk, pend, j, rcv, rfl, ?_⟩
    have h3 := rcvStep_lt rcv (getWDat (c.board h j.succ))
    have hd := (hs.2.2 j).1
    rw [hsec] at ew hB
    rcases hrs : rcvStep rcv (getWDat (c.board h j.succ)) with ⟨a', res⟩
    rw [hrs] at h3
    simp only [secAct, hrs] at ew hB
    cases res with
    | inl rcv' =>
      simp only [SecState.recving.injEq, true_and] at ew
      simp only [Function.update_self] at hB
      rw [hB, getSAck_packSec _ _ _ (fun i => by
        by_cases hi : i = j
        · subst hi; rw [Function.update_self]; exact h3
        · rw [Function.update_of_ne hi]; exact getSAck_lt _ _) (fun _ => Nat.mod_lt _ (by decide)) j,
        Function.update_self] at hd
      rw [ew, ← hd]
    | inr bs =>
      exfalso; dsimp only at ew
      generalize decReqBits D bs = rr at ew
      cases rr <;> simp at ew
  | sending M out lk pend nextJ j snd =>
    right; right
    refine ⟨M, out, lk, pend, nextJ, j, snd, rfl, ?_⟩
    have h7 := sndStep_lt snd (getWAck (c.board h j.succ))
    have hd := (hs.2.2 j).2.1
    rw [hsec] at ew hB
    rcases hrs : sndStep snd (getWAck (c.board h j.succ)) with ⟨s', res⟩
    rw [hrs] at h7
    simp only [secAct, hrs] at ew hB
    cases res with
    | inl snd' =>
      simp only [SecState.sending.injEq, true_and] at ew
      simp only [Function.update_self] at hB
      rw [hB, getSDat_packSec _ _ _ (fun _ => getSAck_lt _ _) (fun i => by
        by_cases hi : i = j
        · subst hi; rw [Function.update_self]; exact h7
        · rw [Function.update_of_ne hi]; exact Nat.mod_lt _ (by decide)) j,
        Function.update_self] at hd
      rw [ew, ← hd]
    | inr u => simp at ew

omit [Fintype V] in
lemma hs_idle_asgn {M : GMap D} {emb : ℕ → V} {n : ℕ} {sec : SecState D d} {j : Fin (d + 1)}
    {c : Config V (TeamState D d) (Fin (d + 2) → ℕ) D (d + 2)} {w : WrkState D} {asgn : Option (ℕ × Fin D)}
    (hh : WrkHsInv G h b M emb n sec j c w asgn) (hp : secPend sec j = some .idle) : asgn = none := by
  rcases hh.2 with ⟨_, _, _, _, _, _, _, _, _, h0, _⟩ | ⟨_, req, _, _, hp', _, _, _, _, _, _, hc⟩ | ⟨_, _, _, _, _, h0, _⟩ | ⟨_, _, h0, _⟩
  · rw [hp] at h0; cases h0
  · rw [hp] at hp'; cases hp'
    rcases hc with ⟨_, _, h4, _⟩ | ⟨u, p, q, dg, pa, ba, h2, _⟩
    · exact h4
    · cases h2
  · rw [hp] at h0; cases h0
  · rw [hp] at h0; cases h0

/-- **In every fair execution the secretary announces the covering walk.** -/
theorem exists_over (h2 : TwoConnected G) (hhb : h ≠ b) (hdb : G.degree b ≤ d) (hσ : Fair σ) :
    ∃ T, getOver ((tRun G h b σ T).board h 0) = true := by
  by_contra hno
  have hov : ∀ t, getOver ((tRun G h b σ t).board h 0) = false := fun t => by
    cases ho : getOver ((tRun G h b σ t).board h 0) with
    | false => rfl
    | true => exact absurd ⟨t, ho⟩ hno
  obtain ⟨T, hT⟩ := eventually_stays (fun t => pot1 G (tRun G h b σ t)) (fun t => pot2 h (tRun G h b σ t))
    (fun t => SameCh h (tRun G h b σ t) (tRun G h b σ (t + 1))) (drop_all hhb hov)
    (fun t hs => ⟨pot1_same hs, pot2_same hs⟩)
  have hTT : ∀ k, SameCh h (tRun G h b σ T) (tRun G h b σ (T + k)) := fun k => by
    induction k with
    | zero => exact ⟨rfl, rfl, fun _ => ⟨rfl, rfl, rfl, rfl⟩⟩
    | succ k ih => exact sameCh_trans ih (hT (T + k) (by omega))
  have hTt : ∀ t, T ≤ t → SameCh h (tRun G h b σ T) (tRun G h b σ t) := fun t ht => by
    have := hTT (t - T); rwa [Nat.add_sub_of_le ht] at this
  rcases teamInv_all G h b hhb σ T with ⟨I⟩
  have hhs := I.hhs (hov T)
  -- the frozen facts of the workers, at the instant `T`
  have hW : ∀ j : Fin (d + 1), (∀ q, (tRun G h b σ T).status j.succ ≠ .transit q) ∧
      ((tRun G h b σ T).status j.succ = .here → isWalk (I.wst j) = false ∧
        (∀ snd after, I.wst j = .sendReq snd after →
          sndStep snd (getSAck ((tRun G h b σ T).board h 0) j) =
            (getWDat ((tRun G h b σ T).board h j.succ), .inl snd)) ∧
        (∀ rcv after, I.wst j = .recvRep rcv after →
          rcvStep rcv (getSDat ((tRun G h b σ T).board h 0) j) =
            (getWAck ((tRun G h b σ T).board h j.succ), .inl rcv))) := fun j => by
    obtain ⟨t, ht, hact⟩ := hσ j.succ T
    rcases teamInv_all G h b hhb σ t with ⟨J⟩
    have hs := hTt t ht
    have hw : J.wst j = I.wst j := by
      rw [← cWrk_eq J j, ← cWrk_eq I j]; unfold cWrk; rw [hs.1]
    have := frozen_wrk J j hact (hov t) (hT t ht)
    rw [hs.2.1, hw, (hs.2.2 j).1, (hs.2.2 j).2.1, (hs.2.2 j).2.2.1, (hs.2.2 j).2.2.2] at this
    exact this
  obtain ⟨t, ht, hact⟩ := hσ 0 T
  rcases teamInv_all G h b hhb σ t with ⟨J⟩
  have hs := hTt t ht
  have hsec : J.secSt = I.secSt := by
    rw [← cSec_eq J, ← cSec_eq I]; unfold cSec; rw [hs.1]
  rcases frozen_sec J hact (hov t) (hov (t + 1)) (hT t ht) with
    ⟨M, out, lk, pend, nextJ, hS, hlt, hwd, hlock, hidle⟩ | ⟨M, out, lk, pend, j, rcv, hS, hr⟩ |
    ⟨M, out, lk, pend, nextJ, j, snd, hS, hr⟩
  · rw [hsec] at hS
    -- every worker is dead, or waits at home with a request the secretary has received
    have hall : ∀ j : Fin (d + 1), (tRun G h b σ T).status j.succ = .dead ∨ ∃ req, pend j = some req := by
      intro j
      cases hst : (tRun G h b σ T).status j.succ with
      | dead => exact Or.inl rfl
      | transit q => exact absurd hst ((hW j).1 q)
      | done o =>
        have hw := I.hwalk j
        unfold WrkWalkInv at hw
        rw [show (run (net G) b h (teamProto (Fintype.card V) d D) σ T).status j.succ = _ from hst] at hw
        have h1 := (hhs j).1; rw [show isPhase2 (I.wst j) = true from hw] at h1; cases h1
      | here =>
        right
        obtain ⟨hnw, hsnd, hrcv⟩ := (hW j).2 hst
        rcases (hhs j).2 with ⟨_, req, a, so, ho, _⟩ | ⟨_, req, _, _, hp, _⟩ | ⟨_, rep, a, rcv, hw, _, _, _, _, hp, _⟩ | ⟨_, _, _, _, _, _, _, h0⟩
        · rcases ho with ⟨snd, hw, _⟩ | ⟨_, _, hrc⟩
          · have h1 := snd_inert_dat (hsnd snd a hw)
            rw [← (hs.2.2 j).2.2.1] at h1; exact absurd (hwd j) h1
          · rw [hS] at hrc; simp [secRcvOf] at hrc
        · rw [hS] at hp; exact ⟨req, hp⟩
        · rw [hS] at hp
          have h1 := hrcv rcv a hw
          rw [show rcvStep rcv (getSDat ((tRun G h b σ T).board h 0) j) = _ from rcv_none hp] at h1
          simp at h1
        · rcases h0 with h0 | ⟨h3, h4⟩
          · exact absurd hst h0
          · exfalso
            have h1 := (hhs j).1
            cases hww : I.wst j with
            | sendReq s a => exact h3 s a hww
            | recvRep s a => exact h4 s a hww
            | phase2 _ => rw [hww] at h1; cases h1
            | _ => rw [hww] at hnw; cases hnw
    have hdeadw : ∀ j : Fin (d + 1), (tRun G h b σ T).status j.succ = .dead →
        ∃ u p, I.assigned j = some (u, p) ∧ secLock I.secSt ≠ some j ∧
          u < (secMap (G.degree h) I.secSt).sz ∧ p.val < G.degree (I.emb u) ∧ G.nbr (I.emb u) p = b := by
      intro j hst
      have hw := I.hwalk j
      unfold WrkWalkInv at hw
      rw [show (run (net G) b h (teamProto (Fintype.card V) d D) σ T).status j.succ = _ from hst] at hw
      rcases hw with hw | ⟨u, p, h1, h3, h4, h5, h6, -⟩
      · have h1 := (hhs j).1; rw [hw] at h1; cases h1
      · exact ⟨u, p, h1, h3, h4, h5, h6⟩
    have hlk : lk = none := by
      cases hlk : lk with
      | none => rfl
      | some j =>
        exfalso
        have hl : secLock I.secSt = some j := by rw [hS, hlk]; rfl
        rcases hall j with hd | ⟨req, hp⟩
        · obtain ⟨_, _, _, h3, _⟩ := hdeadw j hd; exact h3 hl
        · obtain ⟨_, _, _, _, h3, _⟩ := hs_pend (hhs j) (by rw [hS]; exact hp); exact h3 hl
    have hidl : ∀ j req, pend j = some req → req = .idle := fun j req hp => by
      obtain ⟨_, _, _, _, _, h3⟩ := hs_pend (hhs j) (by rw [hS]; exact hp)
      rcases h3 with ⟨h3, _⟩ | ⟨h3, _⟩
      · exact h3
      · rw [h3] at hp; exact absurd hp (hlock hlk j)
    have hlive : ∃ j, pend j = some .idle := by
      have hcard := at_most_d_dead_p1 I.hmap hdb
        (Finset.univ.filter fun j : Fin (d + 1) => (tRun G h b σ T).status j.succ = .dead)
        I.assigned I.hasgn_inj (fun j hj => by
          obtain ⟨u, p, h1, _, h3, h4, h5⟩ := hdeadw j (Finset.mem_filter.mp hj).2
          exact ⟨u, p, h1, h3, h4, h5⟩)
      by_contra hne
      have : (Finset.univ.filter fun j : Fin (d + 1) => (tRun G h b σ T).status j.succ = .dead) = Finset.univ :=
        Finset.filter_eq_self.mpr fun j _ => by
          rcases hall j with hd | ⟨req, hp⟩
          · exact hd
          · exact absurd ⟨j, by rw [hp, hidl j req hp]⟩ hne
      rw [this, Finset.card_univ, Fintype.card_fin] at hcard; omega
    rcases hidle with hn | hcov
    · obtain ⟨j, hj⟩ := hlive; exact hn j hj
    · have hmap := I.hmap; rw [hS] at hmap
      obtain ⟨u, p, hu, hnb, -⟩ := exists_unres_safe_edge hmap h2 (by change M.sz < _; omega)
      have ho := hcov _ hu
      rcases I.hout_cov (u, p) (by rw [hS]; exact ho) with hr | ⟨j, hj⟩
      · have h1 := (I.hrep_sub _ hr).2; rw [hS] at h1
        rw [show (secMap (G.degree h) (SecState.main M out lk pend nextJ)).isRes u p = false from mem_unres_isRes hu] at h1
        cases h1
      · rcases hall j with hd | ⟨req, hp⟩
        · obtain ⟨u', p', h1, _, _, _, h5⟩ := hdeadw j hd
          rw [hj] at h1; cases h1; exact hnb h5
        · have h1 := hs_idle_asgn (hhs j) (by rw [hS, ← hidl j req hp]; exact hp)
          rw [hj] at h1; cases h1
  · rw [hsec] at hS
    obtain ⟨hhere, req, a, so, ho, hp, -⟩ := hs_rcv (hhs j) (rcv := rcv) (by rw [hS]; simp [secRcvOf])
    rw [(hs.2.2 j).2.2.1, (hs.2.2 j).1] at hr
    refine hs_progress hp (fun snd hsnd => ?_) hr
    rcases ho with ⟨s, hw, h1⟩ | ⟨_, h1, _⟩
    · rw [h1] at hsnd; cases hsnd; exact ((hW j).2 hhere).2.1 _ a hw
    · rw [h1] at hsnd; cases hsnd
  · rw [hsec] at hS
    obtain ⟨hhere, rep, a, rcv, hw, -, hp⟩ := hs_snd (hhs j) (snd := snd) (by rw [hS]; simp [secSndOf])
    rw [(hs.2.2 j).2.2.2, (hs.2.2 j).2.1] at hr
    exact hs_progress hp (fun s hsnd => by cases hsnd; exact hr) (((hW j).2 hhere).2.2 rcv a hw)

end Announce

/-! ## Liveness, part 5: after the announcement every worker explores alone and stops, or dies -/

section Finish
open Classical

variable {V : Type*} [Fintype V] {d D : ℕ} {G : PortGraph V D} {h b : V}
  {σ : ℕ → Fin (d + 2) × Bool} {t : ℕ}

/-- A dead or stopped agent keeps its status and its node. -/
lemma terminal_step {i : Fin (d + 2)}
    (hi : (tRun G h b σ t).status i = .dead ∨ ∃ o, (tRun G h b σ t).status i = .done o) :
    (tRun G h b σ (t + 1)).status i = (tRun G h b σ t).status i ∧
    (tRun G h b σ (t + 1)).pos i = (tRun G h b σ t).pos i := by
  by_cases hs : σ t = (i, true)
  · have : tRun G h b σ (t + 1) = tRun G h b σ t := by
      change step (net G) b _ (tRun G h b σ t) (σ t) = _
      rw [hs]; rcases hi with hi | ⟨o, hi⟩ <;> simp [step, hi]
    rw [this]; exact ⟨rfl, rfl⟩
  · exact (step_other hs).2

lemma terminal_le {i : Fin (d + 2)}
    (hi : (tRun G h b σ t).status i = .dead ∨ ∃ o, (tRun G h b σ t).status i = .done o)
    {t' : ℕ} (ht : t ≤ t') :
    (tRun G h b σ t').status i = (tRun G h b σ t).status i ∧
    (tRun G h b σ t').pos i = (tRun G h b σ t).pos i := by
  induction t', ht using Nat.le_induction with
  | base => exact ⟨rfl, rfl⟩
  | succ t' _ ih =>
    have := terminal_step (G := G) (h := h) (b := b) (σ := σ) (t := t') (i := i) (by rw [ih.1]; exact hi)
    exact ⟨this.1.trans ih.1, this.2.trans ih.2⟩

/-- The announcement stays on the board at home. -/
lemma over_step (hhb : h ≠ b) (ho : getOver ((tRun G h b σ t).board h 0) = true) :
    getOver ((tRun G h b σ (t + 1)).board h 0) = true := by
  rcases teamInv_all G h b hhb σ t with ⟨hinv⟩
  have hdone : ∃ W, (tRun G h b σ t).status 0 = .done W := by
    rcases hinv.hsec_stat with h1 | h1
    · exact absurd h1.1 (by rw [ho]; decide)
    · obtain ⟨-, W, h2, -⟩ := h1; exact ⟨W, h2⟩
  suffices hb : (tRun G h b σ (t + 1)).board h 0 = (tRun G h b σ t).board h 0 by rw [hb]; exact ho
  have hid : ∀ i, σ t = (i, true) → ((tRun G h b σ t).status i = .dead ∨
      ∃ o, (tRun G h b σ t).status i = .done o) → tRun G h b σ (t + 1) = tRun G h b σ t := fun i hs hi => by
    change step (net G) b _ (tRun G h b σ t) (σ t) = _
    rw [hs]; rcases hi with hi | ⟨o, hi⟩ <;> simp [step, hi]
  rcases hs : σ t with ⟨i, fl⟩
  cases fl with
  | false =>
    have : tRun G h b σ (t + 1) = tRun G h b σ t := by
      change step (net G) b _ (tRun G h b σ t) (σ t) = _; rw [hs]; simp [step]
    rw [this]
  | true =>
    cases i using Fin.cases with
    | zero => rw [hid 0 hs (Or.inr hdone)]
    | succ j =>
      cases hst : (tRun G h b σ t).status j.succ with
      | here => exact (wrk_step hinv j hs hst).2.2.2 0 (Fin.succ_ne_zero j).symm
      | transit q => rw [(wrk_arrive j hs hst).2.1]
      | dead => rw [hid _ hs (Or.inl hst)]
      | done o => rw [hid _ hs (Or.inr ⟨o, hst⟩)]

/-- The next active step of an agent finds it in the same state. -/
lemma next_active (hσ : Fair σ) (i : Fin (d + 2)) (t : ℕ) :
    ∃ t', t ≤ t' ∧ σ t' = (i, true) ∧ (tRun G h b σ t').state i = (tRun G h b σ t).state i ∧
      (tRun G h b σ t').status i = (tRun G h b σ t).status i := by
  have hex := hσ i t
  obtain ⟨h1, h2⟩ := Nat.find_spec hex
  refine ⟨Nat.find hex, h1, h2, ?_⟩
  have key : ∀ k, t + k ≤ Nat.find hex → (tRun G h b σ (t + k)).state i = (tRun G h b σ t).state i ∧
      (tRun G h b σ (t + k)).status i = (tRun G h b σ t).status i := fun k => by
    induction k with
    | zero => exact fun _ => ⟨rfl, rfl⟩
    | succ k ih =>
      intro hk
      have hk' : t + k < Nat.find hex := by omega
      have hne : σ (t + k) ≠ (i, true) := fun e => Nat.find_min hex hk' ⟨by omega, e⟩
      obtain ⟨e1, e2, -⟩ := step_other (G := G) (h := h) (b := b) hne
      obtain ⟨e3, e4⟩ := ih (by omega)
      exact ⟨e1.trans e3, e2.trans e4⟩
  have := key (Nat.find hex - t) (by omega)
  rwa [Nat.add_sub_of_le h1] at this

/-- Work left before a worker is back at home, once the walk is announced. -/
def backM {D : ℕ} (w : WrkState D) (st : Status D) : ℕ :=
  if isWalk w then 2 * (walkM w + 1) + transitM st else 0

/-- After the announcement every worker dies or enters Phase 2. -/
lemma reach_phase2 (hhb : h ≠ b) (hσ : Fair σ) {T : ℕ}
    (ho : ∀ t, T ≤ t → getOver ((tRun G h b σ t).board h 0) = true) (j : Fin (d + 1)) :
    ∀ m t, T ≤ t → backM (cWrk (tRun G h b σ t) j) ((tRun G h b σ t).status j.succ) = m →
      ∃ t', (tRun G h b σ t').status j.succ = .dead ∨
        ∃ lst, (tRun G h b σ t').state j.succ = .wrk j (.phase2 lst) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro t ht hm
    obtain ⟨t', ht', hact, hs1, hs2⟩ := next_active (G := G) (h := h) (b := b) hσ j.succ t
    have hTt' : T ≤ t' := ht.trans ht'
    rcases teamInv_all G h b hhb σ t' with ⟨J⟩
    rcases teamInv_all G h b hhb σ (t' + 1) with ⟨J'⟩
    have hw : cWrk (tRun G h b σ t) j = J.wst j := by
      rw [← cWrk_eq J j]; unfold cWrk; rw [hs1]
    rw [hw, ← hs2] at hm
    by_cases hp2 : isPhase2 (J.wst j) = true
    · cases hww : J.wst j with
      | phase2 lst => exact ⟨t', Or.inr ⟨lst, by rw [← hww]; exact J.hwrk_st j⟩⟩
      | _ => rw [hww] at hp2; cases hp2
    have hwalk := J.hwalk j
    unfold WrkWalkInv at hwalk
    cases hst : (tRun G h b σ t').status j.succ with
    | dead => exact ⟨t', Or.inl hst⟩
    | done o =>
      rw [show (run (net G) b h (teamProto (Fintype.card V) d D) σ t').status j.succ = _ from hst] at hwalk
      exact absurd hwalk hp2
    | transit q =>
      rw [show (run (net G) b h (teamProto (Fintype.card V) d D) σ t').status j.succ = _ from hst] at hwalk
      obtain ⟨e1, -, e3⟩ := wrk_arrive j hact hst
      rcases e3 with e3 | e3
      · exact ⟨t' + 1, Or.inl e3⟩
      · have hwk : isWalk (J.wst j) = true := by
          rcases hwalk with h0 | ⟨-, h1, h2, -⟩
          · exact absurd h0 hp2
          · cases hww : J.wst j with
            | sendReq s a => exact absurd hww (h1 s a)
            | recvRep s a => exact absurd hww (h2 s a)
            | phase2 _ => rw [hww] at hp2; exact absurd rfl hp2
            | _ => rfl
        have ew : cWrk (tRun G h b σ (t' + 1)) j = J.wst j := by
          rw [← cWrk_eq J j]; unfold cWrk; rw [e1]
        refine ih _ ?_ (t' + 1) (by omega) rfl
        rw [ew, e3, ← hm, hst]; simp [backM, hwk, transitM]
    | here =>
      rw [show (run (net G) b h (teamProto (Fintype.card V) d D) σ t').status j.succ = _ from hst] at hwalk
      dsimp only at hwalk
      obtain ⟨eS, eT, -, -⟩ := wrk_step J j hact hst
      by_cases hwk : isWalk (J.wst j) = true
      · have ew : cWrk (tRun G h b σ (t' + 1)) j = (wrkAct (Fintype.card V) d D j (J.wst j)
            (viewOf (net G) (tRun G h b σ t') j.succ)).1 := by unfold cWrk; rw [eS]
        refine ih _ ?_ (t' + 1) (by omega) rfl
        rw [ew, ← hm, hst]
        rcases wrkAct_walk (Fintype.card V) j (J.wst j) hwk (viewOf (net G) (tRun G h b σ t') j.succ) with
          ⟨⟨s, a, hr⟩, -, -⟩ | ⟨hr, hlt, ha, -⟩
        · rw [hr]; have e0 : ∀ st : Status D, backM (WrkState.sendReq s a) st = 0 := fun _ => rfl; have e1 : backM (J.wst j) (.here : Status D) = 2 * (walkM (J.wst j) + 1) := by simp [backM, hwk, transitM]
          rw [e0, e1]; omega
        · rw [eT]
          rcases afterAct_go (net G) ((tRun G h b σ t').pos j.succ) ha with h1 | ⟨p, h1⟩ <;> rw [h1] <;>
            simp only [backM, hwk, hr, ↓reduceIte, transitM] <;> omega
      · refine ⟨t' + 1, Or.inr ⟨.init, ?_⟩⟩
        have hph : (tRun G h b σ t').pos j.succ = h := by
          cases hww : J.wst j with
          | sendReq s a => rw [hww] at hwalk; cases a <;> exact hwalk.1
          | recvRep s a => rw [hww] at hwalk; cases a <;> exact hwalk.1
          | phase2 _ => rw [hww] at hp2; exact absurd rfl hp2
          | _ => rw [hww] at hwk; exact absurd rfl hwk
        have hb : (viewOf (net G) (tRun G h b σ t') j.succ).board = (tRun G h b σ t').board h := by
          unfold viewOf; rw [hph]
        rw [eS]
        cases hww : J.wst j with
        | sendReq s a => simp [wrkAct, hb, ho t' hTt']
        | recvRep s a => simp [wrkAct, hb, ho t' hTt']
        | phase2 _ => rw [hww] at hp2; exact absurd rfl hp2
        | _ => rw [hww] at hwk; exact absurd rfl hwk

/-- **The team solves every instance**: in every fair execution some agent survives and every
survivor stops with a covering walk. -/
theorem team_solves (h2 : TwoConnected G) (hhb : h ≠ b) (hdb : G.degree b ≤ d)
    (hdn : d + 1 ≤ Fintype.card V) (hσ : Fair σ) :
    ∃ T, SolvedCover (net G) b (run (net G) b h (teamProto (Fintype.card V) d D) σ T) := by
  obtain ⟨T, hT⟩ := exists_over h2 hhb hdb hσ
  have ho : ∀ t, T ≤ t → getOver ((tRun G h b σ t).board h 0) = true := fun t ht => by
    induction t, ht using Nat.le_induction with
    | base => exact hT
    | succ t _ ih => exact over_step hhb ih
  have hall : ∀ j : Fin (d + 1), ∃ t, (tRun G h b σ t).status j.succ = .dead ∨
      ∃ o, (tRun G h b σ t).status j.succ = .done o ∧ CoversSafe (net G) b ((tRun G h b σ t).pos j.succ) o := by
    intro j
    obtain ⟨t₁, h1 | ⟨lst, h1⟩⟩ := reach_phase2 hhb hσ ho j _ T le_rfl rfl
    · exact ⟨t₁, Or.inl h1⟩
    · obtain ⟨t₀, -, hpos₀, hst₀, hstate₀, hlab₀, -⟩ := phase2_start G h b hhb σ j h1
      have hproj := phase2_proj h2 hhb hdn j σ t₀ hpos₀ hst₀ hstate₀ hlab₀ (team_own_all G h b hhb σ)
      obtain ⟨s, hs⟩ := (loneProto_spec h2 hhb (Nat.succ_pos d) hdn).2 (projSched j t₀ σ) (fair_projSched j t₀ hσ)
      obtain ⟨p1, p2, -⟩ := hproj s
      refine ⟨t₀ + s, ?_⟩
      rcases hs with hs | ⟨o, hs, hc⟩
      · exact Or.inl (p2.trans hs)
      · refine Or.inr ⟨o, p2.trans hs, ?_⟩
        rw [show (tRun G h b σ (t₀ + s)).pos j.succ = _ from p1]; exact hc
  choose S hS using hall
  obtain ⟨W, hW, hWc⟩ : ∃ W, (tRun G h b σ T).status 0 = .done W ∧ CoversSafe (net G) b h W := by
    rcases teamInv_all G h b hhb σ T with ⟨I⟩
    rcases I.hsec_stat with h1 | h1
    · exact absurd h1.1 (by rw [show getOver _ = true from hT]; decide)
    · exact h1.2
  have hTmax : ∃ T', T ≤ T' ∧ ∀ j, S j ≤ T' :=
    ⟨T + ∑ j, S j, Nat.le_add_right _ _, fun j =>
      (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans (Nat.le_add_left _ _)⟩
  obtain ⟨T', hTT', hST'⟩ := hTmax
  have h0 := terminal_le (G := G) (h := h) (b := b) (σ := σ) (i := 0) (Or.inr ⟨W, hW⟩) hTT'
  rcases teamInv_all G h b hhb σ T' with ⟨I'⟩
  refine ⟨T', ⟨0, ?_⟩, fun i hi => ?_⟩
  · unfold Alive; rw [show (run (net G) b h (teamProto (Fintype.card V) d D) σ T').status 0 = _ from h0.1.trans hW]
    intro hc; cases hc
  · cases i using Fin.cases with
    | zero => exact ⟨W, h0.1.trans hW, by rw [I'.hsec_pos]; exact hWc⟩
    | succ j =>
      rcases hS j with hd | ⟨o, hd, hc⟩
      · exact absurd ((terminal_le (Or.inl hd) (hST' j)).1.trans hd) hi
      · have h1 := terminal_le (Or.inr ⟨o, hd⟩) (hST' j)
        exact ⟨o, h1.1.trans hd, by
          rw [show (run (net G) b h (teamProto (Fintype.card V) d D) σ T').pos j.succ = _ from h1.2]; exact hc⟩

/-- Total number of moves of the team, at every instant. -/
theorem team_moves (h2 : TwoConnected G) (hhb : h ≠ b) (hdn : d + 1 ≤ Fintype.card V) (T : ℕ) :
    movesBefore (net G) b h (teamProto (Fintype.card V) d D) σ T ≤
      14 * Fintype.card V * ((∑ x : V, G.degree x) + Fintype.card V) := by
  have h1 := movesBefore_le_p1_add_p2 (net G) b h (Fintype.card V) σ T (team_own_all G h b hhb σ)
  have h3 := team_p1Moves_le G h b hhb σ T
  have h4 := team_p2Moves_le G h b h2 hhb hdn σ T
  have h5 := Nat.mul_le_mul_right (∑ x : V, G.degree x) hdn
  have h6 := Nat.mul_le_mul_right (Fintype.card V) hdn
  nlinarith

end Finish

/-- The statement of `large_graphs`, with `C = 56`, `F = d` and `τ₀ = teamTau0 d`. -/
theorem team_large_graphs : ∃ C : ℕ, ∀ d : ℕ, ∃ F τ₀ : ℕ, ∀ τ : ℕ, τ₀ ≤ τ →
    ∃ P : ℕ → (D : ℕ) → ProtoT .async D, ∀ w : GraphInst, maxDegree .arbitrary w ≤ d → F < w.n →
      CostBound axes_tokens (⟨P, d + 2, τ⟩ : KnownAlgo .async) w
        (C * (edges .arbitrary w * w.n) + C) := by
  classical
  refine ⟨56, fun d => ⟨d, teamTau0 d, fun τ hτ => ?_⟩⟩
  refine ⟨fun n D => compileDigits (teamRadix d) (encTeam D d) (decTeam D d) (teamProto n d D),
    fun w hw hF => ?_⟩
  have hd : ∀ x, w.G.degree x ≤ d := fun x =>
    (Finset.le_sup (f := w.G.degree) (Finset.mem_univ x)).trans hw
  change ∀ b, b ≠ w.h → ∀ σ : ℕ → Fin (d + 2) × Bool, Fair σ →
    ∃ T, SolvedCover (net w.G) b (run (net w.G) b w.h
        (tokenize .async τ (compileDigits (teamRadix d) (encTeam w.D d) (decTeam w.D d) (teamProto w.n d w.D))) σ T) ∧
      movesBefore (net w.G) b w.h
        (tokenize .async τ (compileDigits (teamRadix d) (encTeam w.D d) (decTeam w.D d) (teamProto w.n d w.D))) σ T ≤
        56 * (edges .arbitrary w * w.n) + 56
  intro b hb σ hσ
  have hcard : Fintype.card (Fin w.n) = w.n := Fintype.card_fin _
  have hdn : d + 1 ≤ Fintype.card (Fin w.n) := by rw [hcard]; exact hF
  have hrun := run_tokenize_digits (teamRadix d) τ (teamRadix_pos d) (encTeam w.D d) (decTeam w.D d)
    (decTeam_encTeam w.D d) (teamProto w.n d w.D) rfl teamOwner (teamProto_own_init w.n d w.D)
    (teamProto_own_act w.n d w.D) (teamProto_own_board w.n d w.D) (net w.G) b w.h σ
    (fun t i => by
      have := team_budget w.G w.h b w.twoConnected (Ne.symm hb) hdn σ t i
      rw [hcard] at this; exact this.trans hτ)
  obtain ⟨T, hT⟩ := team_solves w.twoConnected (Ne.symm hb) (hd b) hdn hσ
  have hm := team_moves (σ := σ) w.twoConnected (Ne.symm hb) hdn T
  rw [hcard] at hT hm
  refine ⟨T, ?_, ?_⟩
  · rw [hrun T]; exact hT
  · have hmv : movesBefore (net w.G) b w.h
        (tokenize .async τ (compileDigits (teamRadix d) (encTeam w.D d) (decTeam w.D d) (teamProto w.n d w.D))) σ T =
        movesBefore (net w.G) b w.h (teamProto w.n d w.D) σ T := by
      unfold movesBefore
      refine congrArg Finset.card (Finset.filter_congr fun t _ => ?_)
      rw [hrun t, hrun (t + 1)]; rfl
    rw [hmv]
    refine hm.trans ?_
    have hn := size_le_edges w
    have he : ∑ x, w.G.degree x ≤ 2 * edges .arbitrary w + 1 := by
      change _ ≤ 2 * ((∑ x, w.G.degree x) / 2) + 1; omega
    have h3 : 3 ≤ w.n := by simpa using w.twoConnected.1
    generalize edges .arbitrary w = m at *
    generalize ∑ x, w.G.degree x = E at *
    have h5 : E + w.n ≤ 4 * m := by omega
    calc 14 * w.n * (E + w.n) ≤ 14 * w.n * (4 * m) := Nat.mul_le_mul_left _ h5
      _ = 56 * (m * w.n) := by ring
      _ ≤ _ := Nat.le_add_right _ _

end MobilityMatters.Survey.BlackHoleSearch.TokensLargeGraphs

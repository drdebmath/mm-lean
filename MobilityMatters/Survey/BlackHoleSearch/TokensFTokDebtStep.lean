module

public import MobilityMatters.Survey.BlackHoleSearch.TokensFTokDebtExec
public import MobilityMatters.Survey.BlackHoleSearch.TokensFReach
public import MobilityMatters.Survey.BlackHoleSearch.TokensProtocolFDang1

@[expose] public section

/-!
# Token matching `TokDebt` for `dobrevProtocolF`: node and arrival steps (hub #3381 split)

Source: Dobrev, Flocchini, Královič, Santoro, *Exploring an unknown dangerous graph using tokens*, TCS 472 (2013) 28–45: Alg. 1–7 (pp. 32–37), R1 (p. 32), R4 (p. 35). Contract approved on #3381
(11 Dec 2026). From `ledger_execF`, `r4autoF_bad` (with `TokensProtocolFDang1.dobrevF_dang1_port0`
for `hd`), the guard `holdReply` (an illegal operation leaves the state unchanged), and
`TokensFReach.movesInvF_reachable` (`AgOKB` at the agent's next computation point). Hand trace of
each `BadInv` clause: contract note on #3381 (part 2/2).

Proof. A node or arrival step of agent `i` at node `z` reads the memory `m0` of `i`; after
`arrive` the memory `m1` satisfies `LedgerPre` (flags and hand from `BadInv`, the view clause at
`P` from `matchP`, `AgOKB` from `movesInvF_reachable`, carried ≤ 1 from `carry_le_one`). R4 does
not fire (`r4autoF_bad`), so the reply is `execF` on `m1`, whose result satisfies `LedgerRes`
(`ledger_execF`); an illegal operation is replaced by `holdReply`, which keeps the state. The
typed operation (`convOp`) then satisfies `StepOK` (`reply_ok`; a port take on a port `≥ D` is
excluded because a cautious-step frame on top is `cs1`, no operation, or `cs2 l` with `l` below
the degree, `csTop_take`). `badInv_compute` does the hand trace per operation (none / centre put
/ centre take / port put / port take) on the cards of `debtors` and `claimers`; the `grab0`
departure uses `claimers ⊆ debtors` (a claimer has no cautious-step frame on top, by the stack
grammar: `claimInd_of_csTop`) with `count` and `centres`.

| source | Lean name | status |
|---|---|---|
| node and arrival steps | `tokDebt_step` | PROVED |
| p. 30 (one carried token), any protocol | `carry_le_one` (helper `tokenChange_carry`) | PROVED |
| one reply of `dobrevProtocolF` against the ledger contract | `reply_ok` (helpers `StepOK`, `stepOK_act`, `execF_ne_ctl`, `csTop_take`) | PROVED |
| hand trace of the five `BadInv` clauses | `badInv_compute`, `step_core` (helpers `card_swap`, `card_le_of_imp`, `card_le_succ`, `card_pred`, `sum_upd`, `centre_upd`, `centre_port`, `centre_two`, `claimInd_of_csTop`, `arrive_fields`, `flags_congr`, `csTop_congr`, `claimInd_congr`) | PROVED |
-/

namespace MobilityMatters.Survey.BlackHoleSearch.TokensProtocolFTokDebt
open MobilityMatters.Assemble.BlackHole
open MobilityMatters.Papers.BlackHoleModel hiding Protocol
open TokenPlaces TokensProtocolImplementation TokensProtocolFaithful TokensFMovesInv

/-! ## Carried tokens (p. 30: an agent never carries more than one token) -/

/-- A single token move `TokenChange i x` of agent `i` at node `x` keeps the carried-token bound
`∀ j, carry j ≤ 1`: `keep` leaves the resources unchanged, and `put`/`take` overwrite only agent
`i`'s carried count (`replace`), setting it to `0` (a put needs one carried token) or to `1` (a
take needs an empty hand). `h` is the move, `hr` the bound before it. Used by `carry_le_one` for
the `node` and `arrival` steps. -/
theorem tokenChange_carry {w : GraphInst} {k : ℕ} {i : Fin k} {x : Fin w.n}
    {r s : Resources w k} (h : TokenChange i x r s) (hr : ∀ j, r.carry j ≤ 1) :
    ∀ j, s.carry j ≤ 1 := by
  cases h with
  | keep => exact hr
  | put p _ _ =>
    intro j
    by_cases hj : j = i
    · subst hj; simp [replace]
    · simp [replace, Function.update_of_ne hj, hr j]
  | take p _ _ _ =>
    intro j
    by_cases hj : j = i
    · subst hj; simp [replace]
    · simp [replace, Function.update_of_ne hj, hr j]

/-- Every reachable configuration carries at most one token per agent (p. 30: an agent never
holds more than one token). Induction on `Reachable`: the initial configuration carries nothing,
`delay` leaves the state unchanged, `node` and `arrival` move resources by one `TokenChange`
(`tokenChange_carry`), and a `death` zeroes the dead agent's carried count (`destroy`). `h` is an
execution of an arbitrary protocol; no property of the protocol is used. Called by `tokDebt_step`
(`hcar`), which passes `hcar i` on to `step_core`. -/
theorem carry_le_one {w : GraphInst} {b : Fin w.n} {P : TokenPlaces.Protocol w} {k : ℕ}
    {c : Configuration w k} (h : Reachable b P c) : ∀ j, c.resources.carry j ≤ 1 := by
  induction h with
  | initial => intro j; simp [initial]
  | @next c d i death hr hs ih =>
    cases hs with
    | delay => exact ih
    | node _ r _ _ change => rw [compute_resources]; exact tokenChange_carry change ih
    | arrival _ p tail transit fifo safe r _ change =>
      rw [compute_resources]; exact tokenChange_carry change ih
    | death _ p tail transit fifo black =>
      intro j
      simp only [destroy, Function.update_apply]
      split
      · exact Nat.zero_le _
      · exact ih j

/-! ## Memory facts -/

/-- `arrive v m` keeps four fields of a memory: its stack `stk`, the two neighbour flags `sr1`,
`sr2` and `dang1` are the ones of `m`. The first three are the fields that `FlagsBad`, `csTop`
and `claimInd` read, so `flags_congr`, `csTop_congr` and
`claimInd_congr` carry the memory clauses across `arrive`; used in `reply_ok` and `step_core`. -/
theorem arrive_fields (v : NView) (m : Mem) :
    (arrive v m).stk = m.stk ∧ (arrive v m).sr1 = m.sr1 ∧ (arrive v m).sr2 = m.sr2 ∧
      (arrive v m).dang1 = m.dang1 := by
  unfold arrive
  split
  · exact ⟨rfl, rfl, rfl, rfl⟩
  · split <;> exact ⟨rfl, rfl, rfl, rfl⟩

/-- Two memories that agree on `sr1`, `sr2` and `stk` (the only fields `FlagsBad` reads) have the
same flags clause `FlagsBad x`. `h1`, `h2`, `h3` are those equalities, in that order. Used to pass
the clause across a memory update that keeps those three fields (`stepOK_act`, and `step_core`
across `arrive`). -/
theorem flags_congr {x : ℕ} {M M2 : Mem} (h1 : M2.sr1 = M.sr1) (h2 : M2.sr2 = M.sr2)
    (h3 : M2.stk = M.stk) (h : FlagsBad x M) : FlagsBad x M2 := by
  unfold FlagsBad; rw [h1, h2, h3]; exact h

/-- `csTop` reads only the stack: memories with equal stacks have the same `csTop`. -/
theorem csTop_congr {M M2 : Mem} (h3 : M2.stk = M.stk) : csTop M2 = csTop M := by
  unfold csTop; rw [h3]

/-- `claimInd` reads only the stack: memories with equal stacks have the same `claimInd`. -/
theorem claimInd_congr {M M2 : Mem} (h3 : M2.stk = M.stk) : claimInd M2 = claimInd M := by
  unfold claimInd; rw [h3]

/-- A cautious-step frame on top sits on `ini1`, `exStart` or `bChk` (grammar `IsCi`): no
Verify frame below it and no `grab1` on top. -/
theorem claimInd_of_csTop (m : Mem) (hg : TokensInterpreterGoodIni.Good m.stk)
    (h : csTop m = true) : claimInd m = 0 := by
  unfold csTop at h
  unfold claimInd
  rcases hs : m.stk with _ | ⟨f, r⟩
  · rw [hs] at h; simp at h
  · rw [hs] at h hg
    cases f
    case cs1 l ini =>
      simp only [TokensInterpreterGoodIni.Good, TokensInterpreterGoodIni.Ctx,
        TokensInterpreterGoodIni.IsCi] at hg
      rcases hg with ⟨-, x, rfl⟩ | ⟨-, ⟨u, l', rfl⟩ | ⟨j, rfl⟩⟩ <;> simp [depFr]
    case cs2 l ini =>
      simp only [TokensInterpreterGoodIni.Good, TokensInterpreterGoodIni.Ctx,
        TokensInterpreterGoodIni.IsCi] at hg
      rcases hg with ⟨-, x, rfl⟩ | ⟨-, ⟨u, l', rfl⟩ | ⟨j, rfl⟩⟩ <;> simp [depFr]
    all_goals simp at h

/-! ## Cards and sums -/

/-- Card bookkeeping for two finite sets that agree off a single index `i`
(`h : ∀ j, j ≠ i → (j ∈ T ↔ j ∈ S)`): their cards differ only by the membership of `i`, that is
`T.card + [i ∈ S] = S.card + [i ∈ T]`. Proof: erasing `i` gives the same set on both sides, and
the card is recovered by `Finset.card_erase_add_one`. The common core of the three corollaries
below; used in `badInv_compute` for the cards of `debtors` and `claimers`. -/
theorem card_swap {k : ℕ} (S T : Finset (Fin k)) (i : Fin k)
    (h : ∀ j, j ≠ i → (j ∈ T ↔ j ∈ S)) :
    T.card + (if i ∈ S then 1 else 0) = S.card + (if i ∈ T then 1 else 0) := by
  have he : T.erase i = S.erase i := by
    ext j
    by_cases hj : j = i
    · subst hj; simp
    · simp [hj, h j hj]
  have h1 : (T.erase i).card + (if i ∈ T then 1 else 0) = T.card := by
    split_ifs with hT
    · exact Finset.card_erase_add_one hT
    · simp [Finset.erase_eq_of_notMem hT]
  have h2 : (S.erase i).card + (if i ∈ S then 1 else 0) = S.card := by
    split_ifs with hS
    · exact Finset.card_erase_add_one hS
    · simp [Finset.erase_eq_of_notMem hS]
  rw [he] at h1
  omega

/-- If `T` agrees with `S` off `i` and meets `S` at `i` whenever it contains `i`, then
`T.card ≤ S.card` (`card_swap` plus a case split on the two memberships). Used for the card
clauses of `debtors` and `claimers` in the operations that keep or shrink the set. -/
theorem card_le_of_imp {k : ℕ} {S T : Finset (Fin k)} {i : Fin k}
    (h : ∀ j, j ≠ i → (j ∈ T ↔ j ∈ S)) (himp : i ∈ T → i ∈ S) : T.card ≤ S.card := by
  have := card_swap S T i h
  by_cases hT : i ∈ T
  · simp only [hT, himp hT, ↓reduceIte] at this; omega
  · by_cases hS : i ∈ S
    · simp only [hT, hS, ↓reduceIte] at this; omega
    · simp only [hT, hS, ↓reduceIte] at this; omega

/-- If `T` agrees with `S` off a single index `i`, then `T.card ≤ S.card + 1`: the possible
exception at `i` raises the card by at most one. Used for the set clauses of the operations that
only add the computing agent to `debtors` or `claimers`. -/
theorem card_le_succ {k : ℕ} {S T : Finset (Fin k)} {i : Fin k}
    (h : ∀ j, j ≠ i → (j ∈ T ↔ j ∈ S)) : T.card ≤ S.card + 1 := by
  have := card_swap S T i h
  by_cases hT : i ∈ T <;> by_cases hS : i ∈ S
  · simp only [hT, hS, ↓reduceIte] at this; omega
  · simp only [hT, hS, ↓reduceIte] at this; omega
  · simp only [hT, hS, ↓reduceIte] at this; omega
  · simp only [hT, hS, ↓reduceIte] at this; omega

/-- If `T` agrees with `S` off `i`, `i ∈ S` and `i ∉ T`, then `S` has exactly one element more:
`T.card + 1 = S.card`. Used in `badInv_compute` when a centre take removes the agent from
`debtors` or `claimers`. -/
theorem card_pred {k : ℕ} {S T : Finset (Fin k)} {i : Fin k}
    (h : ∀ j, j ≠ i → (j ∈ T ↔ j ∈ S)) (hS : i ∈ S) (hT : i ∉ T) : T.card + 1 = S.card := by
  have := card_swap S T i h
  simp only [hS, hT, ↓reduceIte] at this; omega

/-- Moving the value at a single index out of a sum: the sum over `Function.update g z a` plus
`g z` equals the sum over `g` plus `a` (`Finset.sum_update_of_mem` on `univ`). Used by
`centre_upd`. -/
theorem sum_upd {n : ℕ} (g : Fin n → ℕ) (z : Fin n) (a : ℕ) :
    (∑ y, Function.update g z a y) + g z = (∑ y, g y) + a := by
  rw [Finset.sum_update_of_mem (Finset.mem_univ z)]
  simp only [Finset.sdiff_singleton_eq_erase]
  have h := Finset.sum_erase_add Finset.univ g (Finset.mem_univ z)
  omega

/-- `sum_upd` for the centre places `(y, none)` of a token distribution: changing the count at the
centre of node `z` to `a` moves the sum of the centre counts by `a` minus the old count at `z`.
Used for the count clause `debtors.card ≤ centreTokens` in the centre-take and centre-put cases of
`badInv_compute`. -/
theorem centre_upd {w : GraphInst} (F : Fin w.n × Place w.D → ℕ) (z : Fin w.n) (a : ℕ) :
    (∑ y, Function.update F (z, none) a (y, none)) + F (z, none) = (∑ y, F (y, none)) + a := by
  have hs : (∑ y, Function.update F (z, none) a (y, none)) =
      ∑ y, Function.update (fun y => F (y, none)) z a y := by
    refine Finset.sum_congr rfl (fun y _ => ?_)
    by_cases hy : y = z
    · subst hy; simp
    · rw [Function.update_of_ne (by intro h; exact hy (Prod.mk.inj h).1),
        Function.update_of_ne hy]
  rw [hs]
  exact sum_upd (fun y => F (y, none)) z a

/-- Updating a port place `(z, some q)` leaves every centre place `(y, none)` unchanged, because
`some q ≠ none` (`Function.update_of_ne`). Used to see that port takes and port puts do not move
centre tokens. -/
theorem centre_port {w : GraphInst} (F : Fin w.n × Place w.D → ℕ) (z : Fin w.n) (q : Fin w.D)
    (a : ℕ) (y : Fin w.n) : Function.update F (z, some q) a (y, none) = F (y, none) :=
  Function.update_of_ne (by simp) _ _

/-- If every node other than the home base `w.h` and one further node `P ≠ w.h` has no centre
token (`hc`), the total `centreTokens` is the sum of the counts at `w.h` and at `P`
(`Finset.sum_eq_add`). `hc` is the `centres` clause of `BadInv` with `P = nb h (1 - x)` the
quasi-safe neighbour; used once in `badInv_compute` (`h4`, in a branch where no centre token
is put) to split `centreTokens` for the count bound. -/
theorem centre_two {w : GraphInst} {k : ℕ} (c : Configuration w k) (P : Fin w.n) (hP : P ≠ w.h)
    (hc : ∀ y, y ≠ w.h → y ≠ P → c.resources.places (y, none) = 0) :
    centreTokens c = c.resources.places (w.h, none) + c.resources.places (P, none) := by
  unfold centreTokens
  exact Finset.sum_eq_add w.h P hP.symm (fun y _ hy => hc y hy.1 hy.2)
    (fun h => absurd (Finset.mem_univ _) h) (fun h => absurd (Finset.mem_univ _) h)

/-! ## One reply against the ledger -/

/-- The ledger contract of one reply, at the level of the typed operation (`convOp`), against
the memory `m` after `arrive` and the new memory `M`; `car` is the carried count, `pl` the
centre tokens of the node. -/
def StepOK (w : GraphInst) (x : ℕ) (z : Fin w.n) (car pl : ℕ) (m M : Mem) :
    Option (Bool × Place w.D) → Prop
  | none => FlagsBad x M ∧
      (((car = 0 → csTop M = false → csTop m = false) ∧ claimInd M ≤ claimInd m) ∨
        (claimInd m = 0 ∧ z = w.h ∧ pl = 0 ∧ car = 0 ∧ csTop m = false ∧ csTop M = false))
  | some (true, none) => FlagsBad x M ∧ (z = w.h ∨ z = nb w w.h (1 - x)) ∧ csTop M = false ∧
      claimInd M ≤ claimInd m + (if z = nb w w.h (1 - x) then 1 else 0)
  | some (false, none) => FlagsBad x M ∧ csTop m = false ∧ claimInd M = 0 ∧
      (z = nb w w.h (1 - x) → claimInd m = 1)
  | some (true, some _) => FlagsBad x M ∧ csTop M = true ∧ claimInd M = 0
  | some (false, some _) => FlagsBad x M ∧ claimInd M = 0

/-- The interpreter `execF` never returns a control memory `.ctl m'`: a `.ctl` result is consumed
inside the run and the recursion continues on its state. Used by `reply_ok` to discard the `.ctl`
branch of the interpreter's result. -/
theorem execF_ne_ctl (N Δ : ℕ) (v : NView) : ∀ (f : ℕ) (m m' : Mem), execF N Δ v f m ≠ .ctl m'
  | 0, m, m' => by simp [execF]
  | f + 1, m, m' => by
    rcases hs : m.stk with _ | ⟨fr, rest⟩
    · simp [execF, hs]
    · simp only [execF, hs]
      rcases hr : step1F N Δ v { m with stk := rest } fr with ⟨o, a, wf, m''⟩ | m'' | ⟨g, m''⟩
      · simp
      · exact execF_ne_ctl N Δ v f m'' m'
      · simp

/-- A port take of a step starting with a cautious-step frame on top is `cs2 l` with `l` a
valid port (R1, `FPre`). -/
theorem csTop_take {w : GraphInst} {b z : Fin w.n} {e : Option ℕ} {m : Mem} (N Δ f : ℕ)
    (v : NView) (hA : AgOK w b z e m) (hc : csTop m = true) {o : Option (Bool × Option ℕ)}
    {a : GAct} {wf : List (Option ℕ)} {M : Mem} (h : execF N Δ v (f + 1) m = .act o a wf M)
    (q : ℕ) (ho : o = some (false, some q)) : q < w.G.degree z := by
  obtain ⟨-, -, -, -, -, φ, -, hS, -⟩ := hA
  unfold csTop at hc
  rcases hs : m.stk with _ | ⟨fr, rest⟩
  · rw [hs] at hc; simp at hc
  · rw [hs] at hc hS
    simp only [execF, hs] at h
    cases fr
    case cs1 l ini =>
      simp only [step1F, step1] at h
      have h1 := (Res.act.inj h).1
      rw [ho] at h1
      cases h1
    case cs2 l ini =>
      simp only [step1F, step1] at h
      have h1 := (Res.act.inj h).1
      rw [ho] at h1
      simp at h1
      subst h1
      simp only [StkOK, FPre] at hS
      exact hS.1.1
    all_goals simp at hc

/-- Transfer of the ledger contract from the reply memory `M` of `LedgerRes` (hypothesis `h`) to a
memory `M2` that agrees with it on `sr1`, `sr2` and `stk`, the fields the clauses read
(`flags_congr`, `csTop_congr`, `claimInd_congr`). `htake` excludes a port take on a port `≥ D`
while a cautious-step frame is on top: such a take starts with `cs2 l`, `l` a valid port
(`csTop_take`), so a `wait`/`go` reply with an out-of-range `take` has `csTop m = false`. The
conclusion is `StepOK` for the typed operation `convOp w.D o`. Used in `reply_ok`. -/
theorem stepOK_act {w : GraphInst} {x : ℕ} {z : Fin w.n} {u : NView} {m M M2 : Mem}
    {o : Option (Bool × Option ℕ)} {a : GAct} {wf : List (Option ℕ)}
    (h : LedgerRes w x z u m (.act o a wf M)) (h1 : M2.sr1 = M.sr1) (h2 : M2.sr2 = M.sr2)
    (h3 : M2.stk = M.stk)
    (htake : ∀ q, o = some (false, some q) → w.D ≤ q → csTop m = false) :
    StepOK w x z u.carried (tok u none) m M2 (convOp w.D o) := by
  have hcs : csTop M2 = csTop M := csTop_congr h3
  have hci : claimInd M2 = claimInd M := claimInd_congr h3
  rcases o with _ | ⟨_ | _, _ | q⟩ <;> simp only [LedgerRes] at h
  · obtain ⟨hf, hc, hr⟩ := h
    simp only [convOp, StepOK]
    refine ⟨flags_congr h1 h2 h3 hf, ?_⟩
    rcases hr with hr | ⟨h0, hz, ht, hcz, htc⟩
    · exact Or.inl ⟨fun hc0 htM => by rw [← hc hc0, ← hcs]; exact htM, by rw [hci]; exact hr⟩
    · exact Or.inr ⟨h0, hz, ht, hcz, htc, by rw [hcs, hc hcz]; exact htc⟩
  · obtain ⟨hf, ha, hb, hc⟩ := h
    simp only [convOp, convPlace, StepOK]
    exact ⟨flags_congr h1 h2 h3 hf, ha, by rw [hci]; exact hb, hc⟩
  · obtain ⟨hf, hb⟩ := h
    by_cases hq : q < w.D
    · simp only [convOp, convPlace, hq, ↓reduceDIte, StepOK]
      exact ⟨flags_congr h1 h2 h3 hf, by rw [hci]; exact hb⟩
    · simp only [convOp, convPlace, hq, ↓reduceDIte, StepOK]
      exact ⟨flags_congr h1 h2 h3 hf,
        Or.inl ⟨fun _ _ => htake q rfl (Nat.le_of_not_lt hq), by rw [hci, hb]; exact Nat.zero_le _⟩⟩
  · obtain ⟨hf, ha, hb, hc⟩ := h
    simp only [convOp, convPlace, StepOK]
    exact ⟨flags_congr h1 h2 h3 hf, ha, by rw [hcs]; exact hb, by rw [hci]; exact hc⟩
  · obtain ⟨hf, ha, hb⟩ := h
    by_cases hq : q < w.D
    · simp only [convOp, convPlace, hq, ↓reduceDIte, StepOK]
      exact ⟨flags_congr h1 h2 h3 hf, by rw [hcs]; exact ha, by rw [hci]; exact hb⟩
    · simp only [convOp, convPlace, hq, ↓reduceDIte, StepOK]
      refine ⟨flags_congr h1 h2 h3 hf, Or.inl ⟨fun _ htM => ?_, by rw [hci, hb]; exact Nat.zero_le _⟩⟩
      rw [hcs, ha] at htM
      exact absurd htM (by decide)

/-- **One reply** of `dobrevProtocolF` to the view `v` at node `z`: the reply to the state `s`
decodes to a memory `M` whose typed operation satisfies `StepOK`. Hypotheses: `hdec` recovers the
memory `m0` from `s`; `hpre` is the ledger contract `LedgerPre` at `arrive v m0` (flags `AgOKB`,
carried token, hand and stray centre token); `htr` is the trace of `m0` back to the home base;
`hd` is the dangling-port fact for a marked home base with an empty trace; `hfl` is the flag
clause of `m0`. R4 does not fire (`r4autoF_bad`), the interpreter run satisfies `LedgerRes`
(`ledger_execF`), a rejected operation keeps the state (`holdReply`) and an accepted one is
`StepOK` (`stepOK_act`). -/
theorem reply_ok (w : GraphInst) (b : Fin w.n) (x : ℕ) (s : ℕ) (v : LocalView w.D)
    (z : Fin w.n) (e : Option ℕ) (m0 : Mem) (hdec : Encodable.decode (α := Mem) s = some m0)
    (hpre : LedgerPre w b x z e (arrive (forget v) m0) (forget v))
    (htr : TokensProtocolTraceSound.TraceBack w b z (arrive (forget v) m0).trace)
    (hd : x = 0 → (arrive (forget v) m0).trace = [] → (arrive (forget v) m0).dang1 = true →
      0 < tok (forget v) (some 0))
    (hfl : FlagsBad x m0) :
    ∃ M, Encodable.decode (α := Mem) ((dobrevProtocolF w).rule s v).state = some M ∧
      StepOK w x z (forget v).carried (tok (forget v) none) (arrive (forget v) m0) M
        ((dobrevProtocolF w).rule s v).operation := by
  obtain ⟨ha1, -, -, -⟩ := arrive_fields (forget v) m0
  have hr4 := r4autoF_bad w b x z e _ _ hpre hd
  have hL := ledger_execF w b w.n (delta w) (forget v) x z e _ hpre htr
  have hA : AgOK w b z e (arrive (forget v) m0) := hpre.2.2.1.1
  have htake : ∀ (o : Option (Bool × Option ℕ)) a wf M',
      execF w.n (delta w) (forget v) 256 (arrive (forget v) m0) = .act o a wf M' →
      ∀ q, o = some (false, some q) → w.D ≤ q → csTop (arrive (forget v) m0) = false := by
    intro o a wf M' hx q hq hD
    by_contra hc
    have hc' : csTop (arrive (forget v) m0) = true := by simpa using hc
    have h1 := csTop_take w.n (delta w) 255 (forget v) hA hc' hx q hq
    have h2 := w.G.degree_le z
    omega
  simp only [dobrevProtocolF, ofGeneric, genRuleF]
  by_cases hg : opOK v (decorate w.D (coreRuleF w.n (delta w) s (forget v))).operation = true
  · rw [guard_passes _ _ _ hg]
    unfold coreRuleF
    rw [hdec]
    simp only
    rw [hr4]
    rcases hx : execF w.n (delta w) (forget v) 256 (arrive (forget v) m0) with
      ⟨o, a, wf, m'⟩ | m' | ⟨g, m'⟩
    · rw [hx] at hL
      have ht := htake o a wf m' hx
      cases a with
      | wait =>
        exact ⟨m', by simp [decorate, Encodable.encodek], stepOK_act hL rfl rfl rfl ht⟩
      | go p =>
        by_cases hp : p < (forget v).degree
        · simp only [hp, ↓reduceIte]
          exact ⟨{ m' with pending := some p }, by simp [decorate, Encodable.encodek],
            stepOK_act hL rfl rfl rfl ht⟩
        · simp only [hp, ↓reduceIte]
          exact ⟨m', by simp [decorate, Encodable.encodek], stepOK_act hL rfl rfl rfl ht⟩
    · exact absurd hx (execF_ne_ctl _ _ _ _ _ _)
    · rw [hx] at hL
      obtain ⟨hf, hci, hcs⟩ := hL
      refine ⟨m', by simp [decorate, Encodable.encodek], ?_⟩
      simp only [decorate, convOp, StepOK]
      exact ⟨hf, Or.inl ⟨fun hc0 htM => by rw [← hcs hc0]; exact htM, hci⟩⟩
  · have hg' : opOK v (decorate w.D (coreRuleF w.n (delta w) s (forget v))).operation = false := by
      simpa using hg
    obtain ⟨hs, hop, -⟩ := guard_fires_keeps_state s v _ hg'
    rw [hs, hop]
    refine ⟨m0, hdec, ?_⟩
    simp only [StepOK]
    refine ⟨hfl, Or.inl ⟨fun _ h => ?_, ?_⟩⟩
    · rw [csTop_congr ha1]; exact h
    · rw [claimInd_congr ha1]

/-! ## The hand trace -/

/-- **Hand trace** (contract #3381, part 2/2): one computation of agent `i` whose typed
operation and new memory satisfy `StepOK` keeps `BadInv`. -/
theorem badInv_compute (w : GraphInst) (b : Fin w.n) (x : ℕ) (hx : x ≤ 1) {k : ℕ}
    {c : Configuration w k} (H : BadInv w b x c) (c' : Configuration w k) (i : Fin k)
    (r : Resources w k) (R : Reply w) (hoth : ∀ j, j ≠ i → c'.agents.status j = c.agents.status j)
    (hsta : c'.agents.state = c.agents.state) (hi : c.agents.status i ≠ .dead)
    (hgood : ∀ j m, memOf c j = some m → TokensInterpreterGoodIni.Good m.stk)
    (m0 : Mem) (hm0 : memOf c i = some m0) (m : Mem) (hmc : csTop m = csTop m0)
    (hmi : claimInd m = claimInd m0)
    (hch : Chosen c.resources r i (c'.agents.pos i) R.operation)
    (M : Mem) (hM : Encodable.decode (α := Mem) R.state = some M)
    (hok : StepOK w x (c'.agents.pos i) (c.resources.carry i)
      (c.resources.places (c'.agents.pos i, none)) m M R.operation) :
    BadInv w b x (compute c' i r R) := by
  classical
  obtain ⟨hS, -, -, hSt⟩ := TokensProtocolTraceSound.compute_fields c' i r R
  have hdres : (compute c' i r R).resources = r := compute_resources c' i r R
  have hsti : (compute c' i r R).agents.status i ≠ .dead := by
    rw [hSt, Function.update_self]
    cases R.action <;> simp only [afterAct] <;> (try split) <;> simp
  generalize compute c' i r R = d at hS hSt hdres hsti ⊢
  generalize c'.agents.pos i = z at hch hok
  have hPh : nb w w.h (1 - x) ≠ w.h := nb_home_neG w (by omega)
  have hmemj : ∀ j, j ≠ i → memOf d j = memOf c j := fun j hj => by
    simp only [memOf, hS, Function.update_of_ne hj, hsta]
  have hmemi : memOf d i = some M := by
    simp only [memOf, hS, Function.update_self]; exact hM
  have hstj : ∀ j, j ≠ i → d.agents.status j = c.agents.status j := fun j hj => by
    rw [hSt, Function.update_of_ne hj, hoth j hj]
  have hrc : r = c.resources ∨ ∃ pl a bb, r = replace c.resources i (z, pl) a bb := by
    rcases hop : R.operation with _ | ⟨_ | _, pl⟩ <;> simp only [hop, Chosen] at hch
    · exact Or.inl hch
    · exact Or.inr ⟨pl, _, _, hch.2.2.2⟩
    · exact Or.inr ⟨pl, _, _, hch.2.2⟩
  have hcarj : ∀ j, j ≠ i → r.carry j = c.resources.carry j := by
    intro j hj
    rcases hrc with h | ⟨pl, a, bb, h⟩
    · rw [h]
    · subst h; simp [replace, Function.update_of_ne hj]
  have hdebj : ∀ j, j ≠ i → (j ∈ debtors d ↔ j ∈ debtors c) := fun j hj => by
    simp only [debtors, Finset.mem_filter, Finset.mem_univ, true_and, hstj j hj, hmemj j hj,
      hdres, hcarj j hj]
  have hclj : ∀ j, j ≠ i → (j ∈ claimers d ↔ j ∈ claimers c) := fun j hj => by
    simp only [claimers, Finset.mem_filter, Finset.mem_univ, true_and, hstj j hj, hmemj j hj]
  have hdebc : i ∈ debtors c ↔ c.resources.carry i = 0 ∧ csTop m = false := by
    simp [debtors, hm0, hi, hmc]
  have hdebd : i ∈ debtors d ↔ r.carry i = 0 ∧ csTop M = false := by
    simp [debtors, hmemi, hsti, hdres]
  have hclc : i ∈ claimers c ↔ claimInd m = 1 := by simp [claimers, hm0, hi, hmi]
  have hcld : i ∈ claimers d ↔ claimInd M = 1 := by simp [claimers, hmemi, hsti]
  have hcl_deb : claimers c ⊆ debtors c := by
    intro j hj
    have hh := H.hand j hj
    simp only [claimers, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    obtain ⟨hjd, mj, hmj, hcj⟩ := hj
    simp only [debtors, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨hjd, hh, fun m' hm' => ?_⟩
    rw [hmj] at hm'
    cases hm'
    cases hct : csTop mj
    · rfl
    · have := claimInd_of_csTop mj (hgood j mj hmj) hct
      omega
  have hcd : centreTokens d = ∑ y, r.places (y, none) := by unfold centreTokens; rw [hdres]
  have hcc : centreTokens c = ∑ y, c.resources.places (y, none) := rfl
  have hflags : FlagsBad x M → ∀ j mm, d.agents.status j ≠ .dead → memOf d j = some mm →
      FlagsBad x mm := by
    intro hfM j mm hjd hmm
    by_cases hj : j = i
    · rw [hj, hmemi] at hmm; cases hmm; exact hfM
    · rw [hmemj j hj] at hmm; rw [hstj j hj] at hjd; exact H.flags j mm hjd hmm
  have hhand : (claimInd M = 1 → r.carry i = 0) → ∀ j ∈ claimers d, d.resources.carry j = 0 := by
    intro hci j hj
    rw [hdres]
    by_cases hji : j = i
    · rw [hji] at hj ⊢; exact hci (hcld.1 hj)
    · rw [hcarj j hji]; exact H.hand j ((hclj j hji).1 hj)
  have hm1 := claimInd_le_oneG m
  have hM1 := claimInd_le_oneG M
  rcases hop : R.operation with _ | ⟨_ | _, _ | q⟩ <;> simp only [hop, Chosen] at hch <;>
    simp only [hop, StepOK] at hok
  · -- no operation
    obtain ⟨hfM, hok⟩ := hok
    have hcen : centreTokens d = centreTokens c := by rw [hcd, hch, hcc]
    have hPd : d.resources.places (nb w w.h (1 - x), none) =
        c.resources.places (nb w w.h (1 - x), none) := by rw [hdres, hch]
    rcases hok with ⟨himp, hcle⟩ | ⟨h0, hzh, hpl, hc0, htc, htM⟩
    · have h1 : (debtors d).card ≤ (debtors c).card := card_le_of_imp hdebj (fun h => by
        rw [hdebd, hch] at h; exact hdebc.2 ⟨h.1, himp h.1 h.2⟩)
      have h2 : (claimers d).card ≤ (claimers c).card := card_le_of_imp hclj (fun h => by
        have := hcld.1 h; exact hclc.2 (by omega))
      refine ⟨hflags hfM, fun y hy1 hy2 => by rw [hdres, hch]; exact H.centres y hy1 hy2,
        ?_, ?_, ?_⟩
      · rw [hcen]; exact h1.trans H.count
      · exact hhand (fun h => by rw [hch]; exact H.hand i (hclc.2 (by omega)))
      · rw [hPd]; exact h2.trans H.matchP
    · have h1 : (debtors d).card ≤ (debtors c).card :=
        card_le_of_imp hdebj (fun _ => hdebc.2 ⟨hc0, htc⟩)
      have h2 : (claimers d).card ≤ (claimers c).card + 1 := card_le_succ hclj
      have hni : i ∉ claimers c := fun h => by have := hclc.1 h; omega
      have hins : insert i (claimers c) ⊆ debtors c :=
        Finset.insert_subset (hdebc.2 ⟨hc0, htc⟩) hcl_deb
      have h3 := Finset.card_le_card hins
      rw [Finset.card_insert_of_notMem hni] at h3
      have h4 := centre_two c (nb w w.h (1 - x)) hPh H.centres
      have h5 : c.resources.places (w.h, none) = 0 := by rw [← hzh]; exact hpl
      have h6 := H.count
      refine ⟨hflags hfM, fun y hy1 hy2 => by rw [hdres, hch]; exact H.centres y hy1 hy2,
        ?_, ?_, ?_⟩
      · rw [hcen]; exact h1.trans H.count
      · exact hhand (fun _ => by rw [hch]; exact hc0)
      · rw [hPd]; omega
  · -- centre take
    obtain ⟨-, hc0, hpos, hr⟩ := hch
    obtain ⟨hfM, htc, hcM, hzP⟩ := hok
    have hrp : r.places = Function.update c.resources.places (z, none)
        (c.resources.places (z, none) - 1) := by subst hr; rfl
    have hri : r.carry i = 1 := by subst hr; simp [replace]
    have hcs := centre_upd c.resources.places z (c.resources.places (z, none) - 1)
    have hin : i ∈ debtors c := hdebc.2 ⟨hc0, htc⟩
    have hnd : i ∉ debtors d := fun h => by have := (hdebd.1 h).1; omega
    have hncl : i ∉ claimers d := fun h => by have := hcld.1 h; omega
    have h1 := card_pred hdebj hin hnd
    refine ⟨hflags hfM, ?_, ?_, hhand (fun h => by omega), ?_⟩
    · intro y hy1 hy2
      rw [hdres, hrp]
      by_cases hy : y = z
      · rw [hy, Function.update_self]
        rw [hy] at hy1 hy2
        have := H.centres z hy1 hy2
        omega
      · rw [Function.update_of_ne (by intro h; exact hy (Prod.mk.inj h).1)]
        exact H.centres y hy1 hy2
    · rw [hcd, hrp]
      have := H.count
      rw [hcc] at this
      omega
    · rw [hdres, hrp]
      by_cases hzp : z = nb w w.h (1 - x)
      · have hic : i ∈ claimers c := hclc.2 (hzP hzp)
        have h2 := card_pred hclj hic hncl
        have := H.matchP
        rw [← hzp, Function.update_self]
        rw [← hzp] at this
        omega
      · rw [Function.update_of_ne (by intro h; exact hzp (Prod.mk.inj h).1.symm)]
        exact (card_le_of_imp hclj (fun h => absurd h hncl)).trans H.matchP
  · -- port take
    obtain ⟨-, hc0, -, hr⟩ := hch
    obtain ⟨hfM, hcM⟩ := hok
    have hrp : r.places = Function.update c.resources.places (z, some q)
        (c.resources.places (z, some q) - 1) := by subst hr; rfl
    have hri : r.carry i = 1 := by subst hr; simp [replace]
    have hnd : i ∉ debtors d := fun h => by have := (hdebd.1 h).1; omega
    have hncl : i ∉ claimers d := fun h => by have := hcld.1 h; omega
    have hpn : ∀ y, r.places (y, none) = c.resources.places (y, none) := fun y => by
      rw [hrp]; exact centre_port _ _ _ _ _
    refine ⟨hflags hfM, fun y hy1 hy2 => by rw [hdres, hpn]; exact H.centres y hy1 hy2, ?_,
      hhand (fun h => by omega), ?_⟩
    · rw [hcd]; simp only [hpn]
      exact (card_le_of_imp hdebj (fun h => absurd h hnd)).trans H.count
    · rw [hdres, hpn]; exact (card_le_of_imp hclj (fun h => absurd h hncl)).trans H.matchP
  · -- centre put
    obtain ⟨-, hc1, hr⟩ := hch
    obtain ⟨hfM, hzw, htM, hcle⟩ := hok
    have hrp : r.places = Function.update c.resources.places (z, none)
        (c.resources.places (z, none) + 1) := by subst hr; rfl
    have hri : r.carry i = 0 := by subst hr; simp [replace]
    have hcs := centre_upd c.resources.places z (c.resources.places (z, none) + 1)
    have hm0' : claimInd m = 0 := by
      by_contra hne
      have := H.hand i (hclc.2 (by omega))
      omega
    have h1 := card_le_succ hdebj
    refine ⟨hflags hfM, ?_, ?_, hhand (fun _ => hri), ?_⟩
    · intro y hy1 hy2
      have hyz : y ≠ z := by rcases hzw with hz | hz <;> (rw [hz]; assumption)
      rw [hdres, hrp, Function.update_of_ne (by intro h; exact hyz (Prod.mk.inj h).1)]
      exact H.centres y hy1 hy2
    · rw [hcd, hrp]; have := H.count; rw [hcc] at this; omega
    · rw [hdres, hrp]
      by_cases hzp : z = nb w w.h (1 - x)
      · have h2 := H.matchP
        have h3 := card_le_succ hclj
        rw [← hzp, Function.update_self]
        rw [← hzp] at h2
        omega
      · simp only [hzp, ↓reduceIte] at hcle
        rw [Function.update_of_ne (by intro h; exact hzp (Prod.mk.inj h).1.symm)]
        exact (card_le_of_imp hclj (fun h => by have := hcld.1 h; omega)).trans H.matchP
  · -- port put
    obtain ⟨-, hc1, hr⟩ := hch
    obtain ⟨hfM, htM, hcM⟩ := hok
    have hrp : r.places = Function.update c.resources.places (z, some q)
        (c.resources.places (z, some q) + 1) := by subst hr; rfl
    have hnd : i ∉ debtors d := fun h => by
      have := (hdebd.1 h).2; rw [htM] at this; exact absurd this (by decide)
    have hncl : i ∉ claimers d := fun h => by have := hcld.1 h; omega
    have hpn : ∀ y, r.places (y, none) = c.resources.places (y, none) := fun y => by
      rw [hrp]; exact centre_port _ _ _ _ _
    refine ⟨hflags hfM, fun y hy1 hy2 => by rw [hdres, hpn]; exact H.centres y hy1 hy2, ?_,
      hhand (fun h => by omega), ?_⟩
    · rw [hcd]; simp only [hpn]
      exact (card_le_of_imp hdebj (fun h => absurd h hnd)).trans H.count
    · rw [hdres, hpn]; exact (card_le_of_imp hclj (fun h => absurd h hncl)).trans H.matchP

/-- One node or arrival computation of agent `i` (configuration `c'` before the computation:
`c` itself, or `delivered c b i p`). -/
theorem step_core (w : GraphInst) (b : Fin w.n) (x : ℕ) (hx : x ≤ 1)
    (hxb : nb w w.h x = b) {k : ℕ} {c : Configuration w k} (H : BadInv w b x c)
    (c' : Configuration w k) (i : Fin k) (r : Resources w k)
    (hres : c'.resources = c.resources)
    (hoth : ∀ j, j ≠ i → c'.agents.status j = c.agents.status j)
    (hsta : c'.agents.state = c.agents.state) (hi : c.agents.status i ≠ .dead)
    (hgood : ∀ j m, memOf c j = some m → TokensInterpreterGoodIni.Good m.stk)
    (hcar : c.resources.carry i ≤ 1) (m0 : Mem) (hm0 : memOf c i = some m0)
    (hA : AgOKB w b (c'.agents.pos i) ((c'.agents.entry i).map Fin.val)
      (arriveE ((c'.agents.entry i).map Fin.val) m0))
    (hT : TokensProtocolTraceSound.TraceBack w b (c'.agents.pos i)
      (arrive (forget (localView c' i)) m0).trace)
    (hdang : m0.dang1 = true → ∀ q : Fin w.D, q.val = 0 → w.G.nbr w.h q = b →
      0 < c.resources.places (w.h, some q))
    (hch : Chosen c.resources r i (c'.agents.pos i)
      ((dobrevProtocolF w).rule (c'.agents.state i) (localView c' i)).operation) :
    BadInv w b x
      (compute c' i r ((dobrevProtocolF w).rule (c'.agents.state i) (localView c' i))) := by
  classical
  have hdec : Encodable.decode (α := Mem) (c'.agents.state i) = some m0 := by
    rw [hsta]; exact hm0
  obtain ⟨ha1, ha2, ha3, ha4⟩ := arrive_fields (forget (localView c' i)) m0
  have harr : arrive (forget (localView c' i)) m0 =
      arriveE ((c'.agents.entry i).map Fin.val) m0 := arrive_eq_arriveE _ _
  have hfl0 : FlagsBad x m0 := H.flags i m0 hi hm0
  have hin : claimInd m0 = 1 → i ∈ claimers c := fun h1 => by
    simp only [claimers, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hi, m0, hm0, h1⟩
  have hpre : LedgerPre w b x (c'.agents.pos i) ((c'.agents.entry i).map Fin.val)
      (arrive (forget (localView c' i)) m0) (forget (localView c' i)) := by
    refine ⟨hx, hxb, by rw [harr]; exact hA, flags_congr ha2 ha3 ha1 hfl0, rfl, rfl, ?_, ?_, ?_⟩
    · show c'.resources.carry i ≤ 1
      rw [hres]; exact hcar
    · intro h1
      show c'.resources.carry i = 0
      rw [hres]
      exact H.hand i (hin (by rw [← claimInd_congr ha1]; exact h1))
    · intro hz h1
      show 0 < c'.resources.places (c'.agents.pos i, none)
      have hc := hin (by rw [← claimInd_congr ha1]; exact h1)
      have h2 := Finset.card_pos.2 ⟨i, hc⟩
      have h3 := H.matchP
      rw [hres, hz]
      omega
  have hd : x = 0 → (arrive (forget (localView c' i)) m0).trace = [] →
      (arrive (forget (localView c' i)) m0).dang1 = true →
      0 < tok (forget (localView c' i)) (some 0) := by
    intro hx0 htr hd1
    rw [ha4] at hd1
    have hzh : c'.agents.pos i = w.h := by rw [htr] at hT; exact hT
    have hD : 0 < w.D :=
      lt_of_lt_of_le (TokensProtocolFDang1.pos_degree_home w) (w.G.degree_le w.h)
    have hnb : w.G.nbr w.h ⟨0, hD⟩ = b := by rw [← hxb, hx0]; simp [nb, hD]
    rw [TokensProtocolFDang1.tok_forget0 _ ⟨0, hD⟩ rfl]
    show 0 < c'.resources.places (c'.agents.pos i, some ⟨0, hD⟩)
    rw [hres, hzh]
    exact hdang hd1 ⟨0, hD⟩ rfl hnb
  obtain ⟨M, hM, hok⟩ := reply_ok w b x (c'.agents.state i) (localView c' i) (c'.agents.pos i)
    ((c'.agents.entry i).map Fin.val) m0 hdec hpre hT hd hfl0
  have e1 : (forget (localView c' i)).carried = c.resources.carry i := by
    show c'.resources.carry i = _; rw [hres]
  have e2 : tok (forget (localView c' i)) none = c.resources.places (c'.agents.pos i, none) := by
    show c'.resources.places _ = _; rw [hres]
  rw [e1, e2] at hok
  exact badInv_compute w b x hx H c' i r _ hoth hsta hi hgood m0 hm0 _ (csTop_congr ha1)
    (claimInd_congr ha1) hch M hM hok

/-- **Node and arrival steps**: a single step of `dobrevProtocolF` from a reachable configuration
`c` that satisfies `TokDebt b` keeps `TokDebt b`, for `b = nb h x` with `b ≠ h` (Alg. 1-7, R1,
R4, pp. 32-37). `hc` supplies the interpreter grammar (`TokensFGood.dobrevF_states_good`), the
carried bound (`carry_le_one`), `AgOKB` and the trace to the home base (`movesInvF_reachable`,
`invF_reachable`, `dobrevF_trace_sound`); the `node` and `arrival` cases go through `step_core`
and `delay` is the hypothesis `h` itself. -/
theorem tokDebt_step (w : GraphInst) (b : Fin w.n) (hb : b ≠ w.h) {k : ℕ} {c d : Configuration w k}
    {i : Fin k} (hc : Reachable b (dobrevProtocolF w) c) (h : TokDebt w b c)
    (hs : Step b (dobrevProtocolF w) c d i false) : TokDebt w b d := by
  intro x hx hxb
  have H := h x hx hxb
  have hgood : ∀ j m, memOf c j = some m → TokensInterpreterGoodIni.Good m.stk :=
    fun j m hm => TokensFGood.dobrevF_states_good w b hc j m hm
  have hcar := carry_le_one hc
  have hmv := TokensFReach.movesInvF_reachable w b hb hc
  cases hs with
  | delay => exact H
  | node _ r en ch _ =>
    have hinv := TokensFTrace.invF_reachable w b hb hc i
    rw [en.1] at hinv
    obtain ⟨-, m0, hdec, -⟩ := hinv
    have hA := hmv i (c.agents.pos i) ((c.agents.entry i).map Fin.val)
      (arriveE ((c.agents.entry i).map Fin.val) m0) ⟨m0, hdec, Or.inl ⟨en.1, rfl, rfl, rfl⟩⟩
    have hT := (TokensFTrace.dobrevF_trace_sound w b hb hc i m0 hdec).1 en.1
    exact step_core w b x hx hxb H c i r rfl (fun _ _ => rfl) rfl (by rw [en.1]; simp) hgood
      (hcar i) m0 hdec hA hT
      (fun hd1 q hq h0 => TokensProtocolFDang1.dobrevF_dang1_port0 w b hb hc i m0 hdec hd1 q hq h0)
      ch
  | arrival _ p tail transit _ safe r ch _ =>
    obtain ⟨hpos', hent', hst', hsta'⟩ := TokensProtocolWaitsHome.delivered_fields c b i p safe
    have hinv := TokensFTrace.invF_reachable w b hb hc i
    rw [transit] at hinv
    obtain ⟨hxb', hlt, m0, hdec, hpd, hw⟩ := hinv
    have hz : (delivered c b i p).agents.pos i = w.G.nbr (c.agents.pos i) p := by
      rw [hpos', Function.update_self]
    have he : (delivered c b i p).agents.entry i = some (w.G.rev (c.agents.pos i) p) := by
      rw [hent', Function.update_self]
    have hA := hmv i (w.G.nbr (c.agents.pos i) p) (some (w.G.rev (c.agents.pos i) p).val)
      (arriveE (some (w.G.rev (c.agents.pos i) p).val) m0)
      ⟨m0, hdec, Or.inr ⟨p, transit, hlt, rfl, safe, rfl, rfl⟩⟩
    have hhere : TokensProtocolTraceSound.HereOK w b m0 (w.G.nbr (c.agents.pos i) p)
        (some (w.G.rev (c.agents.pos i) p)) := by
      unfold TokensProtocolTraceSound.HereOK
      rw [hpd]
      exact ⟨c.agents.pos i, p, rfl, hlt, hxb', hw, rfl, rfl⟩
    have hT := TokensProtocolTraceSound.arrive_ok w b m0 _ _
      (localView (delivered c b i p) i) he hhere
    refine step_core w b x hx hxb H (delivered c b i p) i r rfl
      (fun j hj => by rw [hst', Function.update_of_ne hj]) hsta' (by rw [transit]; simp) hgood
      (hcar i) m0 hdec ?_ ?_
      (fun hd1 q hq h0 => TokensProtocolFDang1.dobrevF_dang1_port0 w b hb hc i m0 hdec hd1 q hq h0)
      (by rwa [hz])
    · rw [hz, he]; exact hA
    · rwa [hz]

end MobilityMatters.Survey.BlackHoleSearch.TokensProtocolFTokDebt

module

public import MobilityMatters.Survey.Exploration.TreeLog.Lang

@[expose] public section

/-!
# `VERIFY(q)` as a program

Macros: `agrC a b` (the agreement of the walks back from step `a` and from step `b`, for `q`
steps, into `ok`), `muC` (the oracle on the step in `arg`, into `out`), and the checks.  Each
macro has a semantic lemma; `verify_spec` says the program ends with `bad = 0` exactly when the
oracle's pairing passes the checks (`ChecksA`, the checks read through the answers).
-/

namespace MobilityMatters.Survey.Exploration.TreeLog

open Function

/-! ## Variables -/

/-- The failure flag: `0` while every check performed so far has passed, set to `1` by a
`failC` whose condition is false. The specifications read `vBad = 0` as "no check failed". -/
abbrev vBad : Fin NV := 0
/-- The value of `tauO ans q`: the first step `k` with `agr ans q k k`, found by the first loop
of `tauC` (scanning `vK`) and stored here once `vOk = 1`. -/
abbrev vTau : Fin NV := 1
/-- The value of `tau'O ans q`: the first step `c ≠ tauO ans q` with `agr ans q (tauO ans q) c`,
found by the second loop of `tauC` (scanning `vC`) and stored here once `vOk = 1`. -/
abbrev vTau' : Fin NV := 2
/-- The current step `k`: the loop variable of the first loop of `tauC`, and the step whose
checks are being run by `kPart1` / `kPart2` and by the inner loop over `vC` in `cBody`. -/
abbrev vK : Fin NV := 3
/-- The current candidate step `c`: the loop variable of the second loop of `tauC`, and the
second step of the pair `(k, c)` checked by `cBody`. -/
abbrev vC : Fin NV := 4
/-- The loop variable `r` of the enclosure loop `.loop vR rBody`, ranging over the steps
strictly between `vLo` and `vHi`. -/
abbrev vR : Fin NV := 5
/-- The argument step for `muC` (and, inside `muBody`, for `agrC`): copied from `vK`, `vC`,
`vR` or `vMk` just before the oracle is evaluated. -/
abbrev vArg : Fin NV := 6
/-- The loop variable `j` of `muC`'s scan `.loop vJ muBody`, ranging over the candidate steps
whose agreement with `st vArg` is tested. -/
abbrev vJ : Fin NV := 7
/-- The loop variable of `agrC`: the number of steps already compared by `agrBody` when the
agreement of the walks back from `st a` and from `st b` is being checked. -/
abbrev vT : Fin NV := 8
/-- The agreement flag of `agrC`: set to `1` before the loop and to `0` by `agrBody` as soon as
the two compared answers differ, so at the end it is `bn (agrUp ans (st a) (st b) q)`. -/
abbrev vOk : Fin NV := 9
/-- The number of agreeing candidates seen so far by `muC`'s scan: reset to `0` before the loop
and incremented in `muBody` whenever `vOk = 1`; it is the first component of the `scan` triple
passed to `muSel`. -/
abbrev vCnt : Fin NV := 10
/-- The first agreeing candidate `j` seen by `muC`'s scan: reset to `0` before the loop and set
to `st vJ` in `muBody` when `st vCnt = 0`; it is the second component of the `scan` triple
passed to `muSel`. -/
abbrev vFst : Fin NV := 11
/-- The second agreeing candidate `j` seen by `muC`'s scan: reset to `0` before the loop and set
to `st vJ` in `muBody` when `st vCnt = 1`; it is the third component of the `scan` triple
passed to `muSel`. -/
abbrev vSnd : Fin NV := 12
/-- The result of `muC`: after the scan, assigned `muSel (st vArg) (st vTau) (st vTau')
(st vCnt, st vFst, st vSnd)`, so it holds the oracle's value `muO ans q (st vArg)` on the
argument step. -/
abbrev vOut : Fin NV := 13
/-- The first component (the degree) of the answer stored by the first `.qry` of a query pair,
for example the first query of `agrBody`, or the first query of `cBody`, `kPart1`, `kPart2`
or the final query of `verifyC`. -/
abbrev vD1 : Fin NV := 14
/-- The second component (the port) of the answer stored by the first `.qry` of a query pair,
paired with `vD1`. -/
abbrev vP1 : Fin NV := 15
/-- The first component (the degree) of the answer stored by the second `.qry` of a query pair,
for example the second query of `agrBody`, or the second query of `cBody` and `kPart1`. -/
abbrev vD2 : Fin NV := 16
/-- The second component (the port) of the answer stored by the second `.qry` of a query pair,
paired with `vD2`. -/
abbrev vP2 : Fin NV := 17
/-- The oracle's value on the current step `k`: copied from `vOut` after `muC` in `kPart1`, and
hence holding `muO ans q (st vK)` throughout the checks of `kBody` for that `k`. -/
abbrev vMk : Fin NV := 18
/-- The oracle's value on the current candidate step `c`: copied from `vOut` after `muC` in
`cBody`, and hence holding `muO ans q (st vC)` throughout that iteration. -/
abbrev vMc : Fin NV := 19
/-- The oracle's value on the current enclosure step `r`: copied from `vOut` after `muC` in
`rBody`, and hence holding `muO ans q (st vR)` for the enclosure check of that iteration. -/
abbrev vMr : Fin NV := 20
/-- The enclosure flag: set to `1` at the start of `kPart2`, then set to `0` by `rBody` as soon
as a step `r` fails the enclosure condition, so it stays `1` exactly when every step seen so far
encloses. In `cBody` it is first set to `1` exactly when `st vK < st vC ∧ st vC < st vMk`,
and the following `.loop vR rBody` may clear it. -/
abbrev vEnc : Fin NV := 21
/-- The scratch variable written (to `0`) by `skipC`, the no-op taken when a condition is false
in `whenC` and by the passing branch of a check, so the other variables are left unchanged.
Callers that must preserve their inputs therefore exclude `vZ`, as in the hypotheses of
`agrC_spec`. -/
abbrev vZ : Fin NV := 22
/-- The lower end of the enclosure range: set to `0` in `kPart2`, and copied from `vK` in `cBody`
before the `.loop vR rBody`, so `rBody` checks `st vLo < st vR` against the current lower end. -/
abbrev vLo : Fin NV := 23
/-- The upper end of the enclosure range: copied from `vK` in `kPart2`, and from `vC` in `cBody`
before the `.loop vR rBody`, so `rBody` checks `st vR < st vHi` against the current upper end. -/
abbrev vHi : Fin NV := 24

/-- Do nothing (write the scratch variable). -/
def skipC : Cmd := .asgn vZ (fun _ _ => 0)

/-- Set a variable to a constant. -/
def setC (x : Fin NV) (v : ℕ) : Cmd := .asgn x (fun _ _ => v)

/-- Copy a variable. -/
def cpC (x y : Fin NV) : Cmd := .asgn x (fun _ st => st y)

/-- `if c then c₁` -/
def whenC (c : ℕ → Store → Bool) (c₁ : Cmd) : Cmd := .ite c c₁ skipC

/-- Booleans as numbers. -/
def bn (b : Bool) : ℕ := if b then 1 else 0

/-- `bn b = 1` exactly when `b` is true: the numeric encoding `bn` sends true to `1` and false to `0`. -/
theorem bn_one {b : Bool} : bn b = 1 ↔ b = true := by cases b <;> simp [bn]

/-! ## Agreement -/

/-- The body of the agreement loop. -/
def agrBody (a b : Fin NV) : Cmd :=
  .seq (.qry vD1 vP1 (fun _ st => st a) (fun _ _ => 1) (fun _ st => st vT - 1))
    (.seq (.qry vD2 vP2 (fun _ st => st b + st vT - 2) (fun _ _ => 0) (fun _ _ => 0))
      (.ite (fun _ st => decide (st vD1 = st vD2 ∧ st vP1 = st vP2)) skipC (setC vOk 0)))

/-- **Agreement** of the walk back from step `st a` with the walk from step `st b`. -/
def agrC (a b : Fin NV) : Cmd := .seq (setC vOk 1) (.loop vT (agrBody a b))

/-- Updating a store at `x` leaves every other variable unchanged: if `y ≠ x`, then `update S x v y = S y`. -/
theorem upd_ne {x y : Fin NV} (h : y ≠ x) (S : Store) (v : ℕ) : update S x v y = S y :=
  update_of_ne h v S

/-- Specification of `agrC a b`: assuming `a` and `b` avoid the loop, flag and query variables used by the agreement loop and `vZ`, and `st a, st b ≤ q`, running `agrC a b` from `st` leaves `vOk` equal to `bn (agrUp ans (st a) (st b) q)`, i.e. `1` exactly when the walks back from those steps agree for `q` steps. -/
theorem agrC_spec (ans : Ans) (q : ℕ) (a b : Fin NV)
    (ha : a ≠ vT ∧ a ≠ vOk ∧ a ≠ vD1 ∧ a ≠ vP1 ∧ a ≠ vD2 ∧ a ≠ vP2 ∧ a ≠ vZ)
    (hb : b ≠ vT ∧ b ≠ vOk ∧ b ≠ vD1 ∧ b ≠ vP1 ∧ b ≠ vD2 ∧ b ≠ vP2 ∧ b ≠ vZ)
    (st : Store) (hA : st a ≤ q) (hB : st b ≤ q) :
    eval ans q (agrC a b) st vOk = bn (agrUp ans (st a) (st b) q) := by
  obtain ⟨ha1, ha2, ha3, ha4, ha5, ha6, ha7⟩ := ha
  obtain ⟨hb1, hb2, hb3, hb4, hb5, hb6, hb7⟩ := hb
  show update (loopIt (eval ans q (agrBody a b)) vT q (eval ans q (setC vOk 1) st)) vT (q + 1) vOk = _
  rw [upd_ne (by decide)]
  set S0 := eval ans q (setC vOk 1) st
  have hS0a : S0 a = st a := upd_ne ha2 _ _
  have hS0b : S0 b = st b := upd_ne hb2 _ _
  have hS0 : S0 vOk = 1 := by
    show update st vOk (min 1 (capq q)) vOk = 1
    rw [update_self, min_eq_left (by unfold capq; omega)]
  refine loopIt_inv _ vT (fun i S => S a = st a ∧ S b = st b ∧ S vOk = bn (agrUp ans (st a) (st b) i))
    S0 ⟨hS0a, hS0b, by rw [hS0]; rfl⟩ q ?_ |>.2.2
  rintro i hi S ⟨hSa, hSb, hSok⟩
  set S1 := update S vT (i + 1)
  have e1 : S1 a = st a := by show update S vT (i + 1) a = _; rw [upd_ne ha1, hSa]
  have e2 : S1 b = st b := by show update S vT (i + 1) b = _; rw [upd_ne hb1, hSb]
  have e3 : S1 vT = i + 1 := update_self _ _ _
  have e4 : S1 vOk = S vOk := upd_ne (by decide) _ _
  -- the two answers
  have hq1 : qans ans q (S1 a) 1 (S1 vT - 1) = ans (st a) 1 i := by
    unfold qans; rw [e1, e3, min_eq_left (by unfold capq; omega), Nat.add_sub_cancel,
      min_eq_left le_rfl, min_eq_left (by unfold capq; omega)]
  have hq2 : qans ans q (S1 b + S1 vT - 2) 0 0 = ans (st b + i - 1) 0 0 := by
    unfold qans; rw [e2, e3, min_eq_left (by unfold capq; omega), show st b + (i + 1) - 2 = st b + i - 1 by omega]
    rfl
  set S2 := eval ans q (.qry vD1 vP1 (fun _ st => st a) (fun _ _ => 1) (fun _ st => st vT - 1)) S1
  have f1 : S2 vD1 = (ans (st a) 1 i).1 := by
    show update (update S1 vD1 _) vP1 _ vD1 = _
    rw [upd_ne (by decide), update_self]; exact congrArg Prod.fst hq1
  have f2 : S2 vP1 = (ans (st a) 1 i).2 := by
    show update (update S1 vD1 _) vP1 _ vP1 = _
    rw [update_self]; exact congrArg Prod.snd hq1
  have f3 : ∀ y, y ≠ vD1 → y ≠ vP1 → S2 y = S1 y := by
    intro y h1 h2
    show update (update S1 vD1 _) vP1 _ y = _
    rw [upd_ne h2, upd_ne h1]
  have f4 : S2 b + S2 vT - 2 = S1 b + S1 vT - 2 := by
    rw [f3 b hb3 hb4, f3 vT (by decide) (by decide)]
  set S3 := eval ans q (.qry vD2 vP2 (fun _ st => st b + st vT - 2) (fun _ _ => 0) (fun _ _ => 0)) S2
  have g1 : S3 vD2 = (ans (st b + i - 1) 0 0).1 := by
    show update (update S2 vD2 _) vP2 _ vD2 = _
    rw [upd_ne (by decide), update_self]
    show (qans ans q (S2 b + S2 vT - 2) 0 0).1 = _
    rw [f4, hq2]
  have g2 : S3 vP2 = (ans (st b + i - 1) 0 0).2 := by
    show update (update S2 vD2 _) vP2 _ vP2 = _
    rw [update_self]
    show (qans ans q (S2 b + S2 vT - 2) 0 0).2 = _
    rw [f4, hq2]
  have g3 : ∀ y, y ≠ vD2 → y ≠ vP2 → S3 y = S2 y := by
    intro y h1 h2
    show update (update S2 vD2 _) vP2 _ y = _
    rw [upd_ne h2, upd_ne h1]
  have hD1 : S3 vD1 = (ans (st a) 1 i).1 := by rw [g3 _ (by decide) (by decide), f1]
  have hP1 : S3 vP1 = (ans (st a) 1 i).2 := by rw [g3 _ (by decide) (by decide), f2]
  have hok3 : S3 vOk = S vOk := by
    rw [g3 _ (by decide) (by decide), f3 _ (by decide) (by decide), e4]
  have ha3' : S3 a = st a := by rw [g3 _ ha5 ha6, f3 _ ha3 ha4, e1]
  have hb3' : S3 b = st b := by rw [g3 _ hb5 hb6, f3 _ hb3 hb4, e2]
  have hE : eval ans q (agrBody a b) S1 = eval ans q
      (.ite (fun _ st => decide (st vD1 = st vD2 ∧ st vP1 = st vP2)) skipC (setC vOk 0)) S3 := rfl
  rw [hE]
  simp only [eval, skipC, setC]
  have heq : (S3 vD1 = S3 vD2 ∧ S3 vP1 = S3 vP2) ↔ ans (st a) 1 i = ans (st b + i - 1) 0 0 := by
    rw [hD1, hP1, g1, g2, Prod.ext_iff]
  by_cases hc : ans (st a) 1 i = ans (st b + i - 1) 0 0
  · have : decide (S3 vD1 = S3 vD2 ∧ S3 vP1 = S3 vP2) = true := decide_eq_true (heq.2 hc)
    rw [if_pos this]
    refine ⟨by rw [upd_ne ha7, ha3'], by rw [upd_ne hb7, hb3'], ?_⟩
    rw [upd_ne (by decide), hok3, hSok]
    simp [agrUp, hc]
  · have : decide (S3 vD1 = S3 vD2 ∧ S3 vP1 = S3 vP2) = false :=
      decide_eq_false (fun h => hc (heq.1 h))
    rw [if_neg (by rw [this]; decide)]
    refine ⟨by rw [upd_ne ha2, ha3'], by rw [upd_ne hb2, hb3'], ?_⟩
    rw [update_self, min_eq_left (Nat.zero_le _)]
    simp [agrUp, hc, bn]

/-! ## The oracle -/

/-- Each component of `scan P i` — the count of indices `≤ i` satisfying `P`, and the first and second such indices — is at most `i`. -/
theorem scan_le (P : ℕ → Bool) : ∀ i, (scan P i).1 ≤ i ∧ (scan P i).2.1 ≤ i ∧ (scan P i).2.2 ≤ i := by
  intro i
  induction i with
  | zero => simp [scan]
  | succ i ih =>
    simp only [scan]
    split_ifs <;> (try dsimp only) <;> (try split_ifs) <;> omega

/-- `firstOf P i`, the first index `≤ i` satisfying `P` (or `0` if none), is at most `i`. -/
theorem firstOf_le (P : ℕ → Bool) : ∀ i, firstOf P i ≤ i := by
  intro i
  induction i with
  | zero => simp [firstOf]
  | succ i ih => simp only [firstOf]; split_ifs <;> omega

/-- `muSel k τ τ' r` is at most `B` whenever `τ`, `τ'`, and both candidate components `r.2.1` and `r.2.2` are at most `B`; `k` and the count `r.1` only select among those values or `0`. -/
theorem muSel_le (k τ τ' : ℕ) (r : ℕ × ℕ × ℕ) (B : ℕ) (h1 : τ ≤ B) (h2 : τ' ≤ B)
    (h3 : r.2.1 ≤ B) (h4 : r.2.2 ≤ B) : muSel k τ τ' r ≤ B := by
  unfold muSel; split_ifs <;> omega

/-- `tauO ans q`, the first step that is its own agreement candidate, is at most `q`, as it is `firstOf` scanned up to `q`. -/
theorem tauO_le (ans : Ans) (q : ℕ) : tauO ans q ≤ q := firstOf_le _ _
/-- `tau'O ans q`, the first step distinct from `tauO ans q` agreeing with it, is at most `q`, as it is `firstOf` scanned up to `q`. -/
theorem tau'O_le (ans : Ans) (q : ℕ) : tau'O ans q ≤ q := firstOf_le _ _

/-- The oracle `muO ans q k` is at most `q` for every `k`: it is `muSel` applied to `tauO`, `tau'O` and `scan` up to `q`, all bounded by `q`. -/
theorem muO_le (ans : Ans) (q k : ℕ) : muO ans q k ≤ q :=
  muSel_le _ _ _ _ _ (tauO_le ans q) (tau'O_le ans q) (scan_le _ q).2.1 (scan_le _ q).2.2

/-- The body of the candidate scan. -/
def muBody : Cmd :=
  .seq (agrC vArg vJ)
    (whenC (fun _ st => decide (st vOk = 1))
      (.seq (.asgn vFst (fun _ st => if st vCnt = 0 then st vJ else st vFst))
        (.seq (.asgn vSnd (fun _ st => if st vCnt = 1 then st vJ else st vSnd))
          (.asgn vCnt (fun _ st => st vCnt + 1)))))

/-- **The oracle** on the step in `arg`, into `out`. -/
def muC : Cmd :=
  .seq (setC vCnt 0) (.seq (setC vFst 0) (.seq (setC vSnd 0) (.seq (.loop vJ muBody)
    (.asgn vOut (fun _ st => muSel (st vArg) (st vTau) (st vTau') (st vCnt, st vFst, st vSnd))))))

/-- Running `setC x v` from `S` is exactly `update S x v` when the value fits the cap, `v ≤ capq q`, so the assignment's truncation by `capq q` does nothing. -/
theorem eval_setC (ans : Ans) (q : ℕ) (x : Fin NV) (v : ℕ) (hv : v ≤ capq q) (S : Store) :
    eval ans q (setC x v) S = update S x v := by
  show update S x (min v (capq q)) = _; rw [min_eq_left hv]

/-- Specification of `muC`: assuming `st vArg ≤ q` and that `vTau` and `vTau'` already hold `tauO ans q` and `tau'O ans q`, running `muC` from `st` leaves `vOut` equal to `muO ans q (st vArg)`, the oracle's value on the argument step. -/
theorem muC_spec (ans : Ans) (q : ℕ) (st : Store) (hA : st vArg ≤ q) (hτ : st vTau = tauO ans q)
    (hτ' : st vTau' = tau'O ans q) :
    eval ans q muC st vOut = muO ans q (st vArg) := by
  set P : ℕ → Bool := fun j => agr ans q (st vArg) j
  have hc0 : (0 : ℕ) ≤ capq q := Nat.zero_le _
  set S0 := eval ans q (setC vSnd 0) (eval ans q (setC vFst 0) (eval ans q (setC vCnt 0) st))
  have hS0 : S0 = update (update (update st vCnt 0) vFst 0) vSnd 0 := by
    simp only [S0, eval_setC ans q _ 0 hc0]
  have hinv := loopIt_inv (eval ans q muBody) vJ
    (fun i S => S vArg = st vArg ∧ S vTau = st vTau ∧ S vTau' = st vTau' ∧
      (S vCnt, S vFst, S vSnd) = scan P i) S0
    (by rw [hS0]; simp only [upd_ne (show vArg ≠ vSnd by decide), upd_ne (show vArg ≠ vFst by decide),
      upd_ne (show vArg ≠ vCnt by decide), upd_ne (show vTau ≠ vSnd by decide),
      upd_ne (show vTau ≠ vFst by decide), upd_ne (show vTau ≠ vCnt by decide),
      upd_ne (show vTau' ≠ vSnd by decide), upd_ne (show vTau' ≠ vFst by decide),
      upd_ne (show vTau' ≠ vCnt by decide), update_self, upd_ne (show vCnt ≠ vSnd by decide),
      upd_ne (show vCnt ≠ vFst by decide), upd_ne (show vFst ≠ vSnd by decide)]
        simp [scan]) q ?_
  · obtain ⟨h1, h2, h3, h4⟩ := hinv
    have hE : eval ans q muC st = update (update (loopIt (eval ans q muBody) vJ q S0) vJ (q + 1)) vOut
        (min (muSel (update (loopIt (eval ans q muBody) vJ q S0) vJ (q + 1) vArg)
          (update (loopIt (eval ans q muBody) vJ q S0) vJ (q + 1) vTau)
          (update (loopIt (eval ans q muBody) vJ q S0) vJ (q + 1) vTau')
          (update (loopIt (eval ans q muBody) vJ q S0) vJ (q + 1) vCnt,
           update (loopIt (eval ans q muBody) vJ q S0) vJ (q + 1) vFst,
           update (loopIt (eval ans q muBody) vJ q S0) vJ (q + 1) vSnd)) (capq q)) := rfl
    rw [hE, update_self, upd_ne (show vArg ≠ vJ by decide), upd_ne (show vTau ≠ vJ by decide),
      upd_ne (show vTau' ≠ vJ by decide), upd_ne (show vCnt ≠ vJ by decide),
      upd_ne (show vFst ≠ vJ by decide), upd_ne (show vSnd ≠ vJ by decide), h1, h2, h3, h4]
    rw [min_eq_left (le_trans (muSel_le _ _ _ _ q (by rw [hτ]; exact tauO_le _ _)
      (by rw [hτ']; exact tau'O_le _ _) (scan_le _ q).2.1 (scan_le _ q).2.2) (by unfold capq; omega))]
    unfold muO
    rw [hτ, hτ']
  · rintro i hi S ⟨h1, h2, h3, h4⟩
    set S1 := update S vJ (i + 1)
    have hS1J : S1 vJ = i + 1 := update_self _ _ _
    have hS1 : ∀ y, y ≠ vJ → S1 y = S y := fun y hy => upd_ne hy _ _
    have hag := agrC_spec ans q vArg vJ (by decide) (by decide) S1
      (by rw [hS1 _ (by decide), h1]; exact hA) (by rw [hS1J]; omega)
    rw [hS1 _ (by decide), h1, hS1J] at hag
    set S2 := eval ans q (agrC vArg vJ) S1
    have hS2 : ∀ y, writes (agrC vArg vJ) y = false → S2 y = S1 y :=
      fun y hy => eval_frame ans q _ y hy S1
    have e1 : S2 vArg = st vArg := by rw [hS2 _ (by decide), hS1 _ (by decide), h1]
    have e2 : S2 vTau = st vTau := by rw [hS2 _ (by decide), hS1 _ (by decide), h2]
    have e3 : S2 vTau' = st vTau' := by rw [hS2 _ (by decide), hS1 _ (by decide), h3]
    have e4 : S2 vCnt = S vCnt := by rw [hS2 _ (by decide), hS1 _ (by decide)]
    have e5 : S2 vFst = S vFst := by rw [hS2 _ (by decide), hS1 _ (by decide)]
    have e6 : S2 vSnd = S vSnd := by rw [hS2 _ (by decide), hS1 _ (by decide)]
    have e7 : S2 vJ = i + 1 := by rw [hS2 _ (by decide), hS1J]
    have hsc := scan_le P i
    rw [← h4] at hsc
    simp only at hsc
    have hE : eval ans q muBody S1 = eval ans q (whenC (fun _ st => decide (st vOk = 1))
      (.seq (.asgn vFst (fun _ st => if st vCnt = 0 then st vJ else st vFst))
        (.seq (.asgn vSnd (fun _ st => if st vCnt = 1 then st vJ else st vSnd))
          (.asgn vCnt (fun _ st => st vCnt + 1))))) S2 := rfl
    rw [hE]
    unfold whenC
    by_cases hP : P (i + 1) = true
    · have hok : decide (S2 vOk = 1) = true := by
        rw [decide_eq_true_eq, hag]; unfold bn; rw [if_pos (show agrUp ans (st vArg) (i + 1) q = true from hP)]
      simp only [eval, hok, ite_true]
      have m1 : min (if S2 vCnt = 0 then S2 vJ else S2 vFst) (capq q) =
          (if S2 vCnt = 0 then S2 vJ else S2 vFst) := min_eq_left (by unfold capq; split_ifs <;> omega)
      rw [m1]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [upd_ne (by decide), upd_ne (by decide), upd_ne (by decide), e1]
      · rw [upd_ne (by decide), upd_ne (by decide), upd_ne (by decide), e2]
      · rw [upd_ne (by decide), upd_ne (by decide), upd_ne (by decide), e3]
      · have hsc' : scan P (i + 1) = (S vCnt + 1, if S vCnt = 0 then i + 1 else S vFst,
            if S vCnt = 1 then i + 1 else S vSnd) := by
          simp only [scan, hP, ite_true]; rw [← h4]
        rw [hsc']
        simp (config := { decide := true }) only [update_apply, e4, e5, e6, e7, ↓reduceIte]
        refine Prod.ext (min_eq_left (by unfold capq; omega)) (Prod.ext rfl ?_)
        simp only
        rw [min_eq_left (by unfold capq; split_ifs <;> omega)]
    · have hok : decide (S2 vOk = 1) = false := by
        rw [decide_eq_false_iff_not, hag]; unfold bn; rw [if_neg (show ¬ agrUp ans (st vArg) (i + 1) q = true from hP)]; omega
      simp only [eval, hok, skipC]
      rw [if_neg (by decide)]
      refine ⟨by rw [upd_ne (by decide), e1], by rw [upd_ne (by decide), e2],
        by rw [upd_ne (by decide), e3], ?_⟩
      rw [upd_ne (by decide), upd_ne (by decide), upd_ne (by decide), e4, e5, e6, h4]
      show scan P i = scan P (i + 1)
      simp only [scan, Bool.not_eq_true] at hP ⊢
      rw [hP]; rfl

/-! ## Helpers -/

/-- A sequence of commands. -/
def seqL : List Cmd → Cmd
  | [] => skipC
  | c :: cs => .seq c (seqL cs)

/-- `x := w` unless the condition holds. -/
def failC (cond : ℕ → Store → Bool) (x : Fin NV) (w : ℕ) : Cmd := .ite cond skipC (setC x w)

/-- Evaluating `seqL (c :: cs)` runs `c` first and then the sequence `cs` from the resulting store, by definition of `seqL`. -/
theorem eval_cons (ans : Ans) (q : ℕ) (c : Cmd) (cs : List Cmd) (S : Store) :
    eval ans q (seqL (c :: cs)) S = eval ans q (seqL cs) (eval ans q c S) := rfl

/-- Evaluating `.seq c₁ c₂` runs `c₁` from `S` first and then runs `c₂` from the resulting store. -/
theorem eval_seq (ans : Ans) (q : ℕ) (c₁ c₂ : Cmd) (S : Store) :
    eval ans q (.seq c₁ c₂) S = eval ans q c₂ (eval ans q c₁ S) := rfl

/-- Evaluating `cpC x y` reads `S y` into `x` without clamping: the hypothesis `h : S y ≤ capq q`
says the stored value `S y` is already within the clamp `capq q`, so the result at `x` is `S y`. -/
theorem cpC_val (ans : Ans) (q : ℕ) (x y : Fin NV) (S : Store) (h : S y ≤ capq q) :
    eval ans q (cpC x y) S x = S y := by
  show update S x (min (S y) (capq q)) x = _
  rw [update_self, min_eq_left h]

/-- Evaluating `failC cond x w` leaves `x` unchanged when `cond q S` is true and sets it to `w`
when `cond q S` is false. The hypothesis `hx : x ≠ vZ` keeps the passing branch's `skipC`
(write of `vZ`) from touching `x`, and `hw : w ≤ capq q` keeps the failing branch's write of
`w` from being clamped. -/
theorem failC_val (ans : Ans) (q : ℕ) (cond : ℕ → Store → Bool) (x : Fin NV) (w : ℕ)
    (hx : x ≠ vZ) (hw : w ≤ capq q) (S : Store) :
    eval ans q (failC cond x w) S x = if cond q S then S x else w := by
  show (if cond q S then eval ans q skipC S else eval ans q (setC x w) S) x = _
  split_ifs
  · exact upd_ne hx _ _
  · rw [eval_setC ans q x w hw, update_self]

/-- Frame property for `eval`: if `h : writes c y = false`, then `c` does not write `y`, so
`eval ans q c S` still has value `S y` at `y`. This is `eval_frame` restated in the form used
throughout the file. -/
theorem frm (ans : Ans) (q : ℕ) (c : Cmd) (y : Fin NV) (h : writes c y = false) (S : Store) :
    eval ans q c S y = S y := eval_frame ans q c y h S

/-- **Loops computing a conjunction** in a flag. -/
theorem loop_all (ans : Ans) (q : ℕ) (body : Cmd) (x flag : Fin NV) (v : ℕ) (Fr : Store → Prop)
    (ok : ℕ → Prop) (st : Store) (hfl : flag ≠ x) (hFr0 : Fr st)
    (hstep : ∀ i < q, ∀ S, Fr S → Fr (eval ans q body (update S x (i + 1))) ∧
      (eval ans q body (update S x (i + 1)) flag = v ↔ S flag = v ∧ ok (i + 1))) :
    eval ans q (.loop x body) st flag = v ↔ st flag = v ∧ ∀ k, 1 ≤ k → k ≤ q → ok k := by
  show update (loopIt (eval ans q body) x q st) x (q + 1) flag = v ↔ _
  rw [upd_ne hfl]
  have := loopIt_inv (eval ans q body) x
    (fun i S => Fr S ∧ (S flag = v ↔ st flag = v ∧ ∀ k, 1 ≤ k → k ≤ i → ok k)) st
    ⟨hFr0, ⟨fun h => ⟨h, fun k h1 h2 => by omega⟩, fun h => h.1⟩⟩ q (by
      rintro i hi S ⟨hF, hS⟩
      obtain ⟨h1, h2⟩ := hstep i hi S hF
      refine ⟨h1, ?_⟩
      rw [h2, hS]
      constructor
      · rintro ⟨⟨h3, h4⟩, h5⟩
        refine ⟨h3, fun k hk1 hk2 => ?_⟩
        rcases Nat.lt_or_ge k (i + 1) with h | h
        · exact h4 k hk1 (by omega)
        · rw [show k = i + 1 by omega]; exact h5
      · rintro ⟨h3, h4⟩
        exact ⟨⟨h3, fun k hk1 hk2 => h4 k hk1 (by omega)⟩, h4 (i + 1) (by omega) le_rfl⟩)
  exact this.2

/-! ## `τ` and `τ'` -/

/-- One iteration of the first loop of `tauC`: run `agrC vK vK` for the current step `st vK`,
then, if the agreement flag `st vOk` is `1` and `vTau` has not been set yet (`st vTau = 0`),
copy `st vK` into `vTau`. The condition is read after `agrC vK vK`. -/
def tauBody : Cmd :=
  .seq (agrC vK vK) (whenC (fun _ st => decide (st vOk = 1 ∧ st vTau = 0)) (cpC vTau vK))

/-- One iteration of the second loop of `tauC`: run `agrC vTau vC` for the current candidate
`st vC` against the already-found `st vTau`, then, if the agreement flag `st vOk` is `1`,
`st vC ≠ st vTau`, and `vTau'` has not been set yet (`st vTau' = 0`), copy `st vC` into
`vTau'`. The condition is read after `agrC vTau vC`. -/
def tau'Body : Cmd :=
  .seq (agrC vTau vC)
    (whenC (fun _ st => decide (st vOk = 1 ∧ st vC ≠ st vTau ∧ st vTau' = 0)) (cpC vTau' vC))

/-- Computing `τ` and `τ'`. -/
def tauC : Cmd :=
  seqL [setC vTau 0, .loop vK tauBody, setC vTau' 0, .loop vC tau'Body]

/-- When the hypothesis `h : c q S = true` holds, `whenC c c₁` runs `c₁` from `S`. -/
theorem whenC_true (ans : Ans) (q : ℕ) (c : ℕ → Store → Bool) (c₁ : Cmd) (S : Store)
    (h : c q S = true) : eval ans q (whenC c c₁) S = eval ans q c₁ S := by
  show (if c q S then _ else _) = _; rw [if_pos h]

/-- When the hypothesis `h : c q S = false` holds, `whenC c c₁` takes the `skipC` branch instead
of `c₁`: the result is `S` with only the scratch variable `vZ` written, to `min 0 (capq q)`. -/
theorem whenC_false (ans : Ans) (q : ℕ) (c : ℕ → Store → Bool) (c₁ : Cmd) (S : Store)
    (h : c q S = false) : eval ans q (whenC c c₁) S = update S vZ (min 0 (capq q)) := by
  show (if c q S then _ else _) = _; rw [if_neg (by rw [h]; decide)]; rfl

/-- `tauC` computes both oracle values from any starting store `st`: it resets `vTau` and `vTau'`
to `0` before their respective loops, so the result is `eval ans q tauC st vTau = tauO ans q`
and `eval ans q tauC st vTau' = tau'O ans q`, independently of the values `st` initially holds
at those variables. -/
theorem tauC_spec (ans : Ans) (q : ℕ) (st : Store) :
    eval ans q tauC st vTau = tauO ans q ∧ eval ans q tauC st vTau' = tau'O ans q := by
  have hc0 : (0 : ℕ) ≤ capq q := Nat.zero_le _
  unfold tauC
  rw [eval_cons, eval_setC ans q _ 0 hc0]
  have hS0 : update st vTau 0 vTau = 0 := update_self _ _ _
  generalize update st vTau 0 = S0 at hS0
  -- the loop for `τ`
  set P : ℕ → Bool := fun i => agr ans q i i
  have hT : eval ans q (.loop vK tauBody) S0 vTau = tauO ans q := by
    show update (loopIt (eval ans q tauBody) vK q _) vK (q + 1) vTau = _
    rw [upd_ne (by decide)]
    refine loopIt_inv _ vK (fun i S => S vTau = firstOf P i) S0 hS0 q ?_
    intro i hi S hS
    have hag := agrC_spec ans q vK vK (by decide) (by decide) (update S vK (i + 1))
      (by rw [update_self]; omega) (by rw [update_self]; omega)
    rw [update_self] at hag
    have f1 : eval ans q (agrC vK vK) (update S vK (i + 1)) vTau = S vTau := by
      rw [frm ans q _ vTau (by decide), upd_ne (by decide)]
    have f2 : eval ans q (agrC vK vK) (update S vK (i + 1)) vK = i + 1 := by
      rw [frm ans q _ vK (by decide), update_self]
    unfold tauBody
    rw [eval_seq]
    generalize eval ans q (agrC vK vK) (update S vK (i + 1)) = S2 at hag f1 f2
    simp only [firstOf]
    rw [← hS]
    by_cases hc : S vTau = 0 ∧ P (i + 1) = true
    · rw [whenC_true _ _ _ _ _ (by
        rw [decide_eq_true_eq, hag, f1]; exact ⟨bn_one.2 hc.2, hc.1⟩),
        cpC_val _ _ _ _ _ (by rw [f2]; unfold capq; omega), f2, if_pos hc]
    · rw [whenC_false _ _ _ _ _ (by
        rw [decide_eq_false_iff_not, hag, f1]; rintro ⟨h1, h2⟩
        exact hc ⟨h2, bn_one.1 h1⟩),
        upd_ne (by decide), f1, if_neg hc]
  have hTle : eval ans q (.loop vK tauBody) S0 vTau ≤ q := by rw [hT]; exact tauO_le _ _
  rw [eval_cons, eval_cons, eval_setC ans q _ 0 hc0]
  have hU1 : update (eval ans q (.loop vK tauBody) S0) vTau' 0 vTau = tauO ans q := by
    rw [upd_ne (by decide), hT]
  have hU2 : update (eval ans q (.loop vK tauBody) S0) vTau' 0 vTau' = 0 := update_self _ _ _
  generalize update (eval ans q (.loop vK tauBody) S0) vTau' 0 = S1 at hU1 hU2
  set Q : ℕ → Bool := fun j => agr ans q (tauO ans q) j && decide (j ≠ tauO ans q)
  have hT' : eval ans q (.loop vC tau'Body) S1 vTau = tauO ans q ∧
      eval ans q (.loop vC tau'Body) S1 vTau' = tau'O ans q := by
    show update (loopIt (eval ans q tau'Body) vC q _) vC (q + 1) vTau = _ ∧
      update (loopIt (eval ans q tau'Body) vC q _) vC (q + 1) vTau' = _
    rw [upd_ne (by decide), upd_ne (by decide)]
    refine loopIt_inv _ vC (fun i S => S vTau = tauO ans q ∧ S vTau' = firstOf Q i) S1
      ⟨hU1, hU2⟩ q ?_
    rintro i hi S ⟨hS1, hS2⟩
    have hag := agrC_spec ans q vTau vC (by decide) (by decide) (update S vC (i + 1))
      (by rw [upd_ne (by decide), hS1]; exact tauO_le _ _) (by rw [update_self]; omega)
    rw [update_self, upd_ne (by decide), hS1] at hag
    have f1 : eval ans q (agrC vTau vC) (update S vC (i + 1)) vTau = tauO ans q := by
      rw [frm ans q _ vTau (by decide), upd_ne (by decide), hS1]
    have f2 : eval ans q (agrC vTau vC) (update S vC (i + 1)) vC = i + 1 := by
      rw [frm ans q _ vC (by decide), update_self]
    have f3 : eval ans q (agrC vTau vC) (update S vC (i + 1)) vTau' = S vTau' := by
      rw [frm ans q _ vTau' (by decide), upd_ne (by decide)]
    unfold tau'Body
    rw [eval_seq]
    generalize eval ans q (agrC vTau vC) (update S vC (i + 1)) = S2 at hag f1 f2 f3
    simp only [firstOf]
    rw [← hS2]
    by_cases hc : S vTau' = 0 ∧ Q (i + 1) = true
    · have hQ := hc.2
      simp only [Q, Bool.and_eq_true, decide_eq_true_eq] at hQ
      rw [whenC_true _ _ _ _ _ (by
        rw [decide_eq_true_eq, hag, f1, f2, f3]; exact ⟨bn_one.2 hQ.1, hQ.2, hc.1⟩)]
      refine ⟨by rw [frm ans q _ vTau (by decide), f1], ?_⟩
      rw [cpC_val _ _ _ _ _ (by rw [f2]; unfold capq; omega), f2, if_pos hc]
    · rw [whenC_false _ _ _ _ _ (by
        rw [decide_eq_false_iff_not, hag, f1, f2, f3]; rintro ⟨h1, h2, h3⟩
        refine hc ⟨h3, ?_⟩
        simp only [Q, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨bn_one.1 h1, h2⟩)]
      exact ⟨by rw [upd_ne (by decide), f1], by rw [upd_ne (by decide), f3, if_neg hc]⟩
  rw [eval_cons]
  exact ⟨by rw [frm ans q _ vTau (by decide)]; exact hT'.1,
    by rw [frm ans q _ vTau' (by decide)]; exact hT'.2⟩

/-! ## The checks -/

/-- The port left at time `i`, read through the answers. -/
def Pv (ans : Ans) (i : ℕ) : ℕ := (ans i 0 0).2

/-- The port entered at time `k`, read through the answers. -/
def Av (ans : Ans) (k : ℕ) : ℕ := ((ans k 0 0).2 + (ans k 0 0).1 - 1) % (ans k 0 0).1

/-- The hypothesis `hi : i ≤ capq q` makes the clamp on the first argument of `qans` inactive
(`min i (capq q) = i`); the clamps on the other two arguments give `min 0 1 = 0` and
`min 0 (capq q) = 0`. Hence `qans ans q i 0 0` is the unclamped answer `ans i 0 0`. -/
theorem qans_zero (ans : Ans) (q i : ℕ) (hi : i ≤ capq q) : qans ans q i 0 0 = ans i 0 0 := by
  unfold qans; rw [min_eq_left hi]; rfl

/-- The body of the enclosure loop: `enc := 0` if the step `r` opens strictly between `lo` and
`hi` and closes at or after `hi`. -/
def rBody : Cmd := seqL [cpC vArg vR, muC, cpC vMr vOut,
  failC (fun _ st => !decide (st vLo < st vR ∧ st vR < st vHi ∧ st vR < st vMr ∧ ¬ st vMr < st vHi))
    vEnc 0]

/-- One iteration of the enclosure loop, read at `vEnc`. The hypotheses `hτ : S vTau = tauO ans q`
and `hτ' : S vTau' = tau'O ans q` say the stored `τ` and `τ'` are the oracle's values, as
`muC` requires, and `hR : S vR ≤ q` bounds the current step `S vR` for the oracle evaluation.
`rBody` copies `S vR` into `vArg`, runs `muC`, copies its output into `vMr`, and then clears
`vEnc` to `0` exactly when `S vLo < S vR`, `S vR < S vHi`, `S vR < muO ans q (S vR)` and
`¬ muO ans q (S vR) < S vHi`; otherwise `vEnc` keeps its value `S vEnc`. -/
theorem rBody_spec (ans : Ans) (q : ℕ) (S : Store) (hτ : S vTau = tauO ans q)
    (hτ' : S vTau' = tau'O ans q) (hR : S vR ≤ q) :
    eval ans q rBody S vEnc = if (S vLo < S vR ∧ S vR < S vHi ∧ S vR < muO ans q (S vR) ∧
      ¬ muO ans q (S vR) < S vHi) then 0 else S vEnc := by
  unfold rBody
  rw [eval_cons]
  have a1 := cpC_val ans q vArg vR S (by unfold capq; omega)
  have a2 : ∀ y, writes (cpC vArg vR) y = false → eval ans q (cpC vArg vR) S y = S y :=
    fun y h => frm ans q _ y h S
  generalize eval ans q (cpC vArg vR) S = S1 at a1 a2
  rw [eval_cons]
  have b1 := muC_spec ans q S1 (by rw [a1]; exact hR) (by rw [a2 _ (by decide)]; exact hτ)
    (by rw [a2 _ (by decide)]; exact hτ')
  rw [a1] at b1
  have b2 : ∀ y, writes muC y = false → eval ans q muC S1 y = S1 y := fun y h => frm ans q _ y h S1
  generalize eval ans q muC S1 = S2 at b1 b2
  rw [eval_cons]
  have c1 := cpC_val ans q vMr vOut S2 (by rw [b1]; have := muO_le ans q (S vR); unfold capq; omega)
  rw [b1] at c1
  have c2 : ∀ y, writes (cpC vMr vOut) y = false → eval ans q (cpC vMr vOut) S2 y = S2 y :=
    fun y h => frm ans q _ y h S2
  generalize eval ans q (cpC vMr vOut) S2 = S3 at c1 c2
  rw [eval_cons]
  show eval ans q skipC _ vEnc = _
  rw [frm ans q skipC vEnc (by decide), failC_val ans q _ vEnc 0 (by decide) (Nat.zero_le _)]
  have e1 : S3 vLo = S vLo := by rw [c2 _ (by decide), b2 _ (by decide), a2 _ (by decide)]
  have e2 : S3 vHi = S vHi := by rw [c2 _ (by decide), b2 _ (by decide), a2 _ (by decide)]
  have e3 : S3 vR = S vR := by rw [c2 _ (by decide), b2 _ (by decide), a2 _ (by decide)]
  have e4 : S3 vEnc = S vEnc := by rw [c2 _ (by decide), b2 _ (by decide), a2 _ (by decide)]
  rw [e1, e2, e3, e4, c1]
  by_cases h : (S vLo < S vR ∧ S vR < S vHi ∧ S vR < muO ans q (S vR) ∧ ¬ muO ans q (S vR) < S vHi)
  · rw [if_pos h, if_neg (by simp only [Bool.not_eq_true', decide_eq_false_iff_not, not_not]; exact h)]
  · rw [if_neg h, if_pos (by simp only [Bool.not_eq_true', decide_eq_false_iff_not]; exact h)]

/-- **The enclosure loop.** -/
theorem rLoop_spec (ans : Ans) (q : ℕ) (S : Store) (hτ : S vTau = tauO ans q)
    (hτ' : S vTau' = tau'O ans q) :
    eval ans q (.loop vR rBody) S vEnc = 1 ↔ S vEnc = 1 ∧ ∀ r, 1 ≤ r → r ≤ q →
      ¬ (S vLo < r ∧ r < S vHi ∧ r < muO ans q r ∧ ¬ muO ans q r < S vHi) := by
  refine loop_all ans q rBody vR vEnc 1
    (fun T => T vTau = tauO ans q ∧ T vTau' = tau'O ans q ∧ T vLo = S vLo ∧ T vHi = S vHi)
    (fun r => ¬ (S vLo < r ∧ r < S vHi ∧ r < muO ans q r ∧ ¬ muO ans q r < S vHi)) S (by decide)
    ⟨hτ, hτ', rfl, rfl⟩ ?_
  rintro i hi T ⟨h1, h2, h3, h4⟩
  have u : ∀ y, y ≠ vR → update T vR (i + 1) y = T y := fun y hy => upd_ne hy _ _
  refine ⟨⟨by rw [frm ans q _ vTau (by decide), u _ (by decide), h1],
    by rw [frm ans q _ vTau' (by decide), u _ (by decide), h2],
    by rw [frm ans q _ vLo (by decide), u _ (by decide), h3],
    by rw [frm ans q _ vHi (by decide), u _ (by decide), h4]⟩, ?_⟩
  rw [rBody_spec ans q _ (by rw [u _ (by decide), h1]) (by rw [u _ (by decide), h2])
    (by rw [update_self]; omega)]
  rw [update_self, u _ (by decide), u _ (by decide), u _ (by decide), h3, h4]
  split_ifs with h
  · constructor
    · intro e; exact e.elim
    · rintro ⟨-, e⟩; exact absurd h e
  · exact ⟨fun e => ⟨e, h⟩, fun e => e.1⟩

theorem failC_bad (ans : Ans) (q : ℕ) (cond : ℕ → Store → Bool) (S : Store) :
    eval ans q (failC cond vBad 1) S vBad = 0 ↔ S vBad = 0 ∧ cond q S = true := by
  rw [failC_val ans q cond vBad 1 (by decide) (by unfold capq; omega)]
  split_ifs with h
  · exact ⟨fun e => ⟨e, h⟩, fun e => e.1⟩
  · simp [h]

/-- No step strictly between `lo` and `hi` opens there and closes at or after `hi`. -/
def EncR (μ : ℕ → ℕ) (q lo hi : ℕ) : Prop :=
  ∀ r, 1 ≤ r → r ≤ q → ¬ (lo < r ∧ r < hi ∧ r < μ r ∧ ¬ μ r < hi)

/-- The non-crossing check of `(k, c)`. -/
def C2 (μ : ℕ → ℕ) (k c : ℕ) : Prop := ¬ (k < c ∧ c < μ k ∧ μ k < μ c)

/-- The check (V3) of `(k, c)`. -/
def C3 (ans : Ans) (q : ℕ) (μ : ℕ → ℕ) (k c : ℕ) : Prop :=
  ¬ ((k < c ∧ c < μ k) ∧ EncR μ q k c ∧ c < μ c ∧ Pv ans (c - 1) = Av ans k)

def z0 : ℕ → Store → ℕ := fun _ _ => 0

/-- The body of the inner loop (over `c`). -/
def cBody : Cmd := seqL [cpC vArg vC, muC, cpC vMc vOut,
  failC (fun _ st => !decide (st vK < st vC ∧ st vC < st vMk ∧ st vMk < st vMc)) vBad 1,
  .asgn vEnc (fun _ st => if st vK < st vC ∧ st vC < st vMk then 1 else 0),
  cpC vLo vK, cpC vHi vC,
  .loop vR rBody,
  whenC (fun _ st => decide (st vEnc = 1 ∧ st vC < st vMc))
    (seqL [.qry vD1 vP1 (fun _ st => st vC - 1) z0 z0, .qry vD2 vP2 (fun _ st => st vK) z0 z0,
      failC (fun _ st => decide (st vP1 ≠ (st vP2 + st vD2 - 1) % st vD2)) vBad 1])]

theorem qry_vals (ans : Ans) (q : ℕ) (xd xp : Fin NV) (k : ℕ → Store → ℕ) (S : Store)
    (hne : xd ≠ xp) (hk : k q S ≤ capq q) :
    eval ans q (.qry xd xp k z0 z0) S xd = (ans (k q S) 0 0).1 ∧
      eval ans q (.qry xd xp k z0 z0) S xp = (ans (k q S) 0 0).2 := by
  show update (update S xd _) xp _ xd = _ ∧ update (update S xd _) xp _ xp = _
  rw [upd_ne hne, update_self, update_self]
  exact ⟨by rw [show z0 q S = 0 from rfl, qans_zero ans q _ hk],
    by rw [show z0 q S = 0 from rfl, qans_zero ans q _ hk]⟩

theorem cBody_spec (ans : Ans) (q : ℕ) (S : Store) (hτ : S vTau = tauO ans q)
    (hτ' : S vTau' = tau'O ans q) (hK : S vK ≤ q) (hMk : S vMk = muO ans q (S vK))
    (hC : S vC ≤ q) :
    eval ans q cBody S vBad = 0 ↔ S vBad = 0 ∧ C2 (muO ans q) (S vK) (S vC) ∧
      C3 ans q (muO ans q) (S vK) (S vC) := by
  set μ := muO ans q
  have hcap : ∀ x, x ≤ q → x ≤ capq q := fun x hx => by unfold capq; omega
  unfold cBody
  -- c1
  rw [eval_cons]
  have a1 := cpC_val ans q vArg vC S (hcap _ hC)
  have a2 : ∀ y, writes (cpC vArg vC) y = false → eval ans q (cpC vArg vC) S y = S y :=
    fun y h => frm ans q _ y h S
  generalize eval ans q (cpC vArg vC) S = S1 at a1 a2
  -- c2
  rw [eval_cons]
  have b1 := muC_spec ans q S1 (by rw [a1]; exact hC) (by rw [a2 _ (by decide)]; exact hτ)
    (by rw [a2 _ (by decide)]; exact hτ')
  rw [a1] at b1
  have b2 : ∀ y, writes muC y = false → eval ans q muC S1 y = S1 y := fun y h => frm ans q _ y h S1
  generalize eval ans q muC S1 = S2 at b1 b2
  -- c3
  rw [eval_cons]
  have c1 := cpC_val ans q vMc vOut S2 (by rw [b1]; exact hcap _ (muO_le _ _ _))
  rw [b1] at c1
  have c2 : ∀ y, writes (cpC vMc vOut) y = false → eval ans q (cpC vMc vOut) S2 y = S2 y :=
    fun y h => frm ans q _ y h S2
  generalize eval ans q (cpC vMc vOut) S2 = S3 at c1 c2
  have g : ∀ y, writes (cpC vArg vC) y = false → writes muC y = false →
      writes (cpC vMc vOut) y = false → S3 y = S y := fun y h1 h2 h3 => by
    rw [c2 y h3, b2 y h2, a2 y h1]
  have gK : S3 vK = S vK := g _ (by decide) (by decide) (by decide)
  have gC : S3 vC = S vC := g _ (by decide) (by decide) (by decide)
  have gMk : S3 vMk = S vMk := g _ (by decide) (by decide) (by decide)
  have gB : S3 vBad = S vBad := g _ (by decide) (by decide) (by decide)
  have gτ : S3 vTau = S vTau := g _ (by decide) (by decide) (by decide)
  have gτ' : S3 vTau' = S vTau' := g _ (by decide) (by decide) (by decide)
  -- c4: the non-crossing check
  rw [eval_cons]
  have d1 := failC_bad ans q (fun _ st => !decide (st vK < st vC ∧ st vC < st vMk ∧ st vMk < st vMc)) S3
  have d2 : ∀ y, writes (failC (fun _ st => !decide (st vK < st vC ∧ st vC < st vMk ∧
      st vMk < st vMc)) vBad 1) y = false → eval ans q (failC (fun _ st => !decide (st vK < st vC ∧
      st vC < st vMk ∧ st vMk < st vMc)) vBad 1) S3 y = S3 y := fun y h => frm ans q _ y h S3
  rw [gB, gK, gC, gMk, c1, hMk] at d1
  simp only [Bool.not_eq_true', decide_eq_false_iff_not] at d1
  generalize eval ans q (failC _ vBad 1) S3 = S4 at d1 d2
  have h4 : ∀ y, y ≠ vBad → y ≠ vZ → S4 y = S3 y := fun y h1 h2 => d2 y (by
    simp only [failC, writes, skipC, setC, Bool.or_eq_false_iff, decide_eq_false_iff_not]
    exact ⟨h2, h1⟩)
  -- c5: the enclosure flag
  rw [eval_cons]
  have e1 : eval ans q (.asgn vEnc (fun _ st => if st vK < st vC ∧ st vC < st vMk then 1 else 0)) S4 vEnc
      = if S vK < S vC ∧ S vC < μ (S vK) then 1 else 0 := by
    show update S4 vEnc (min (if S4 vK < S4 vC ∧ S4 vC < S4 vMk then 1 else 0) (capq q)) vEnc = _
    rw [update_self, min_eq_left (by split_ifs <;> unfold capq <;> omega),
      h4 _ (by decide) (by decide), h4 _ (by decide) (by decide), h4 _ (by decide) (by decide),
      gK, gC, gMk, hMk]
  have e2 : ∀ y, y ≠ vEnc → eval ans q (.asgn vEnc (fun _ st =>
      if st vK < st vC ∧ st vC < st vMk then 1 else 0)) S4 y = S4 y := fun y hy => upd_ne hy _ _
  generalize eval ans q (.asgn vEnc _) S4 = S5 at e1 e2
  -- c6, c7: the bounds of the enclosure loop
  rw [eval_cons, eval_cons]
  have f1 : eval ans q (cpC vHi vC) (eval ans q (cpC vLo vK) S5) vLo = S vK := by
    rw [frm ans q _ vLo (by decide), cpC_val ans q _ _ _ (by
      rw [e2 _ (by decide), h4 _ (by decide) (by decide), gK]; exact hcap _ hK),
      e2 _ (by decide), h4 _ (by decide) (by decide), gK]
  have f2 : eval ans q (cpC vHi vC) (eval ans q (cpC vLo vK) S5) vHi = S vC := by
    rw [cpC_val ans q _ _ _ (by
      rw [frm ans q _ vC (by decide), e2 _ (by decide), h4 _ (by decide) (by decide), gC]
      exact hcap _ hC), frm ans q _ vC (by decide), e2 _ (by decide), h4 _ (by decide) (by decide), gC]
  have f3 : ∀ y, y ≠ vLo → y ≠ vHi → eval ans q (cpC vHi vC) (eval ans q (cpC vLo vK) S5) y = S5 y :=
    fun y h1 h2 => by
      show update (update S5 vLo (min (S5 vK) (capq q))) vHi
        (min (update S5 vLo (min (S5 vK) (capq q)) vC) (capq q)) y = S5 y
      rw [upd_ne h2, upd_ne h1]
  generalize eval ans q (cpC vHi vC) (eval ans q (cpC vLo vK) S5) = S7 at f1 f2 f3
  have k1 : S7 vTau = tauO ans q := by
    rw [f3 _ (by decide) (by decide), e2 _ (by decide), h4 _ (by decide) (by decide), gτ, hτ]
  have k2 : S7 vTau' = tau'O ans q := by
    rw [f3 _ (by decide) (by decide), e2 _ (by decide), h4 _ (by decide) (by decide), gτ', hτ']
  have k3 : S7 vEnc = if S vK < S vC ∧ S vC < μ (S vK) then 1 else 0 := by
    rw [f3 _ (by decide) (by decide), e1]
  have k4 : S7 vBad = S4 vBad := by rw [f3 _ (by decide) (by decide), e2 _ (by decide)]
  have k5 : S7 vK = S vK := by
    rw [f3 _ (by decide) (by decide), e2 _ (by decide), h4 _ (by decide) (by decide), gK]
  have k6 : S7 vC = S vC := by
    rw [f3 _ (by decide) (by decide), e2 _ (by decide), h4 _ (by decide) (by decide), gC]
  have k7 : S7 vMc = μ (S vC) := by
    rw [f3 _ (by decide) (by decide), e2 _ (by decide), h4 _ (by decide) (by decide), c1]
  -- c8: the enclosure loop
  rw [eval_cons]
  have l1 := rLoop_spec ans q S7 k1 k2
  rw [f1, f2, k3] at l1
  have l2 : ∀ y, writes (.loop vR rBody) y = false → eval ans q (.loop vR rBody) S7 y = S7 y :=
    fun y h => frm ans q _ y h S7
  generalize eval ans q (.loop vR rBody) S7 = S8 at l1 l2
  have m1 : S8 vBad = S4 vBad := by rw [l2 _ (by decide), k4]
  have m2 : S8 vK = S vK := by rw [l2 _ (by decide), k5]
  have m3 : S8 vC = S vC := by rw [l2 _ (by decide), k6]
  have m4 : S8 vMc = μ (S vC) := by rw [l2 _ (by decide), k7]
  have hEnc : S8 vEnc = 1 ↔ (S vK < S vC ∧ S vC < μ (S vK)) ∧ EncR μ q (S vK) (S vC) := by
    rw [l1]; unfold EncR
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨?_, h2⟩
      by_contra hc; rw [if_neg hc] at h1; omega
    · rintro ⟨h1, h2⟩; exact ⟨by rw [if_pos h1], h2⟩
  -- c9: the port check
  rw [eval_cons]
  show eval ans q skipC _ vBad = 0 ↔ _
  rw [frm ans q skipC vBad (by decide)]
  have hd1 := d1
  by_cases hw : S8 vEnc = 1 ∧ S8 vC < S8 vMc
  · rw [whenC_true _ _ _ _ _ (decide_eq_true hw), eval_cons, eval_cons, eval_cons]
    show eval ans q skipC _ vBad = 0 ↔ _
    rw [frm ans q skipC vBad (by decide)]
    have q1 := qry_vals ans q vD1 vP1 (fun _ st => st vC - 1) S8 (by decide)
      (by show S8 vC - 1 ≤ capq q; rw [m3]; unfold capq; omega)
    have q1' : ∀ y, y ≠ vD1 → y ≠ vP1 → eval ans q (.qry vD1 vP1 (fun _ st => st vC - 1) z0 z0) S8 y = S8 y :=
      fun y h1 h2 => by
        show update (update S8 vD1 _) vP1 _ y = _
        rw [upd_ne h2, upd_ne h1]
    simp only [m3] at q1
    generalize eval ans q (.qry vD1 vP1 (fun _ st => st vC - 1) z0 z0) S8 = S9 at q1 q1'
    have q2 := qry_vals ans q vD2 vP2 (fun _ st => st vK) S9 (by decide)
      (by show S9 vK ≤ capq q; rw [q1' _ (by decide) (by decide), m2]; exact hcap _ hK)
    have q2' : ∀ y, y ≠ vD2 → y ≠ vP2 → eval ans q (.qry vD2 vP2 (fun _ st => st vK) z0 z0) S9 y = S9 y :=
      fun y h1 h2 => by
        show update (update S9 vD2 _) vP2 _ y = _
        rw [upd_ne h2, upd_ne h1]
    simp only [q1' _ (show vK ≠ vD1 by decide) (by decide), m2] at q2
    generalize eval ans q (.qry vD2 vP2 (fun _ st => st vK) z0 z0) S9 = S10 at q2 q2'
    rw [failC_bad, q2' _ (by decide) (by decide), q1' _ (by decide) (by decide), m1,
      q2' _ (by decide) (by decide), q2.1, q2.2]
    simp only [decide_eq_true_eq]
    have hP1 : S9 vP1 = Pv ans (S vC - 1) := q1.2
    rw [hP1]
    rw [d1]
    have hA : ((ans (S vK) 0 0).2 + (ans (S vK) 0 0).1 - 1) % (ans (S vK) 0 0).1 = Av ans (S vK) := rfl
    rw [hA]
    rw [hEnc, m3, m4] at hw
    unfold C2 C3
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨h1, h2, fun ⟨_, _, _, h⟩ => h3 h⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨⟨h1, h2⟩, fun h => h3 ⟨hw.1.1, hw.1.2, hw.2, h⟩⟩
  · rw [whenC_false _ _ _ _ _ (decide_eq_false hw), upd_ne (by decide), m1, d1]
    rw [hEnc, m3, m4] at hw
    unfold C3
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1, h2, fun ⟨h3, h4, h5, _⟩ => hw ⟨⟨h3, h4⟩, h5⟩⟩
    · rintro ⟨h1, h2, -⟩; exact ⟨h1, h2⟩

/-- The checks (V1, V2) of the step `k`. -/
def K1 (ans : Ans) (q : ℕ) (μ : ℕ → ℕ) (k : ℕ) : Prop :=
  (1 ≤ μ k ∧ μ k ≤ q ∧ μ k ≠ k) ∧ μ (μ k) = k ∧ (k < μ k → Pv ans (μ k - 1) = Av ans k)

/-- The check (V4) of the step `k`. -/
def K4 (ans : Ans) (q : ℕ) (μ : ℕ → ℕ) (k : ℕ) : Prop :=
  ¬ (1 < k ∧ k < μ k ∧ EncR μ q 0 k ∧ Pv ans (k - 1) = 0)

def kPart1 : Cmd := seqL [cpC vArg vK, muC, cpC vMk vOut,
  failC (fun q st => decide (1 ≤ st vMk ∧ st vMk ≤ q ∧ st vMk ≠ st vK)) vBad 1,
  cpC vArg vMk, muC,
  failC (fun _ st => decide (st vOut = st vK)) vBad 1,
  whenC (fun _ st => decide (st vK < st vMk))
    (seqL [.qry vD1 vP1 (fun _ st => st vMk - 1) z0 z0, .qry vD2 vP2 (fun _ st => st vK) z0 z0,
      failC (fun _ st => decide (st vP1 = (st vP2 + st vD2 - 1) % st vD2)) vBad 1])]

theorem kPart1_spec (ans : Ans) (q : ℕ) (S : Store) (hτ : S vTau = tauO ans q)
    (hτ' : S vTau' = tau'O ans q) (hK : S vK ≤ q) :
    (eval ans q kPart1 S vBad = 0 ↔ S vBad = 0 ∧ K1 ans q (muO ans q) (S vK)) ∧
      eval ans q kPart1 S vMk = muO ans q (S vK) := by
  set μ := muO ans q
  have hcap : ∀ x, x ≤ q → x ≤ capq q := fun x hx => by unfold capq; omega
  unfold kPart1
  rw [eval_cons]
  have a1 := cpC_val ans q vArg vK S (hcap _ hK)
  have a2 : ∀ y, writes (cpC vArg vK) y = false → eval ans q (cpC vArg vK) S y = S y :=
    fun y h => frm ans q _ y h S
  generalize eval ans q (cpC vArg vK) S = S1 at a1 a2
  rw [eval_cons]
  have b1 := muC_spec ans q S1 (by rw [a1]; exact hK) (by rw [a2 _ (by decide)]; exact hτ)
    (by rw [a2 _ (by decide)]; exact hτ')
  rw [a1] at b1
  have b2 : ∀ y, writes muC y = false → eval ans q muC S1 y = S1 y := fun y h => frm ans q _ y h S1
  generalize eval ans q muC S1 = S2 at b1 b2
  rw [eval_cons]
  have c1 := cpC_val ans q vMk vOut S2 (by rw [b1]; exact hcap _ (muO_le _ _ _))
  rw [b1] at c1
  have c2 : ∀ y, writes (cpC vMk vOut) y = false → eval ans q (cpC vMk vOut) S2 y = S2 y :=
    fun y h => frm ans q _ y h S2
  generalize eval ans q (cpC vMk vOut) S2 = S3 at c1 c2
  have g : ∀ y, writes (cpC vArg vK) y = false → writes muC y = false →
      writes (cpC vMk vOut) y = false → S3 y = S y := fun y h1 h2 h3 => by
    rw [c2 y h3, b2 y h2, a2 y h1]
  have gK : S3 vK = S vK := g _ (by decide) (by decide) (by decide)
  have gB : S3 vBad = S vBad := g _ (by decide) (by decide) (by decide)
  have gτ : S3 vTau = S vTau := g _ (by decide) (by decide) (by decide)
  have gτ' : S3 vTau' = S vTau' := g _ (by decide) (by decide) (by decide)
  -- the range check
  rw [eval_cons]
  have d1 := failC_bad ans q (fun q st => decide (1 ≤ st vMk ∧ st vMk ≤ q ∧ st vMk ≠ st vK)) S3
  rw [gB, gK, c1] at d1
  simp only [decide_eq_true_eq] at d1
  have d2 : ∀ y, y ≠ vBad → y ≠ vZ → eval ans q (failC (fun q st => decide (1 ≤ st vMk ∧
      st vMk ≤ q ∧ st vMk ≠ st vK)) vBad 1) S3 y = S3 y := fun y h1 h2 => frm ans q _ y (by
    simp only [failC, writes, skipC, setC, Bool.or_eq_false_iff, decide_eq_false_iff_not]
    exact ⟨h2, h1⟩) S3
  generalize eval ans q (failC _ vBad 1) S3 = S4 at d1 d2
  -- the involution check
  rw [eval_cons]
  have e1 := cpC_val ans q vArg vMk S4 (by
    rw [d2 _ (by decide) (by decide), c1]; exact hcap _ (muO_le _ _ _))
  rw [d2 _ (by decide) (by decide), c1] at e1
  have e2 : ∀ y, y ≠ vArg → eval ans q (cpC vArg vMk) S4 y = S4 y := fun y hy => upd_ne hy _ _
  generalize eval ans q (cpC vArg vMk) S4 = S5 at e1 e2
  rw [eval_cons]
  have f1 := muC_spec ans q S5 (by rw [e1]; exact muO_le _ _ _)
    (by rw [e2 _ (by decide), d2 _ (by decide) (by decide), gτ, hτ])
    (by rw [e2 _ (by decide), d2 _ (by decide) (by decide), gτ', hτ'])
  rw [e1] at f1
  have f2 : ∀ y, writes muC y = false → eval ans q muC S5 y = S5 y := fun y h => frm ans q _ y h S5
  generalize eval ans q muC S5 = S6 at f1 f2
  have h6 : ∀ y, writes muC y = false → y ≠ vArg → y ≠ vBad → y ≠ vZ → S6 y = S3 y :=
    fun y h1 h2 h3 h4 => by rw [f2 y h1, e2 y h2, d2 y h3 h4]
  have hK6 : S6 vK = S vK := by rw [h6 _ (by decide) (by decide) (by decide) (by decide), gK]
  have hM6 : S6 vMk = μ (S vK) := by rw [h6 _ (by decide) (by decide) (by decide) (by decide), c1]
  have hB6 : S6 vBad = S4 vBad := by rw [f2 _ (by decide), e2 _ (by decide)]
  rw [eval_cons]
  have i1 := failC_bad ans q (fun _ st => decide (st vOut = st vK)) S6
  rw [hB6, f1, hK6] at i1
  simp only [decide_eq_true_eq] at i1
  have i2 : ∀ y, y ≠ vBad → y ≠ vZ → eval ans q (failC (fun _ st => decide (st vOut = st vK))
      vBad 1) S6 y = S6 y := fun y h1 h2 => frm ans q _ y (by
    simp only [failC, writes, skipC, setC, Bool.or_eq_false_iff, decide_eq_false_iff_not]
    exact ⟨h2, h1⟩) S6
  generalize eval ans q (failC _ vBad 1) S6 = S7 at i1 i2
  have hK7 : S7 vK = S vK := by rw [i2 _ (by decide) (by decide), hK6]
  have hM7 : S7 vMk = μ (S vK) := by rw [i2 _ (by decide) (by decide), hM6]
  -- the port check (V2)
  rw [eval_cons]
  show (eval ans q skipC _ vBad = 0 ↔ _) ∧ eval ans q skipC _ vMk = _
  rw [frm ans q skipC vBad (by decide), frm ans q skipC vMk (by decide)]
  have hkey : ∀ T, eval ans q (seqL [.qry vD1 vP1 (fun _ st => st vMk - 1) z0 z0,
      .qry vD2 vP2 (fun _ st => st vK) z0 z0,
      failC (fun _ st => decide (st vP1 = (st vP2 + st vD2 - 1) % st vD2)) vBad 1]) T vMk = T vMk :=
    fun T => frm ans q _ vMk (by decide) T
  unfold K1
  by_cases hw : S7 vK < S7 vMk
  · rw [whenC_true _ _ _ _ _ (decide_eq_true hw), hkey, hM7]
    refine ⟨?_, rfl⟩
    rw [eval_cons, eval_cons, eval_cons]
    show eval ans q skipC _ vBad = 0 ↔ _
    rw [frm ans q skipC vBad (by decide)]
    have q1 := qry_vals ans q vD1 vP1 (fun _ st => st vMk - 1) S7 (by decide)
      (by show S7 vMk - 1 ≤ capq q; rw [hM7]; have : μ (S vK) ≤ q := muO_le ans q (S vK); unfold capq; omega)
    have q1' : ∀ y, y ≠ vD1 → y ≠ vP1 →
        eval ans q (.qry vD1 vP1 (fun _ st => st vMk - 1) z0 z0) S7 y = S7 y :=
      fun y h1 h2 => by
        show update (update S7 vD1 _) vP1 _ y = _
        rw [upd_ne h2, upd_ne h1]
    simp only [hM7] at q1
    generalize eval ans q (.qry vD1 vP1 (fun _ st => st vMk - 1) z0 z0) S7 = S9 at q1 q1'
    have q2 := qry_vals ans q vD2 vP2 (fun _ st => st vK) S9 (by decide)
      (by show S9 vK ≤ capq q; rw [q1' _ (by decide) (by decide), hK7]; exact hcap _ hK)
    have q2' : ∀ y, y ≠ vD2 → y ≠ vP2 →
        eval ans q (.qry vD2 vP2 (fun _ st => st vK) z0 z0) S9 y = S9 y :=
      fun y h1 h2 => by
        show update (update S9 vD2 _) vP2 _ y = _
        rw [upd_ne h2, upd_ne h1]
    simp only [q1' _ (show vK ≠ vD1 by decide) (by decide), hK7] at q2
    generalize eval ans q (.qry vD2 vP2 (fun _ st => st vK) z0 z0) S9 = S10 at q2 q2'
    rw [failC_bad, q2' _ (by decide) (by decide), q1' _ (by decide) (by decide), i1,
      q2' _ (by decide) (by decide), q2.1, q2.2, d1]
    simp only [decide_eq_true_eq]
    have hP1 : S9 vP1 = Pv ans (μ (S vK) - 1) := q1.2
    rw [hP1]
    have hA : ((ans (S vK) 0 0).2 + (ans (S vK) 0 0).1 - 1) % (ans (S vK) 0 0).1 = Av ans (S vK) := rfl
    rw [hA]
    rw [hK7, hM7] at hw
    constructor
    · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
      exact ⟨h1, h2, h3, fun _ => h4⟩
    · rintro ⟨h1, h2, h3, h4⟩
      exact ⟨⟨⟨h1, h2⟩, h3⟩, h4 hw⟩
  · rw [whenC_false _ _ _ _ _ (decide_eq_false hw), upd_ne (by decide), upd_ne (by decide), hM7]
    refine ⟨?_, rfl⟩
    rw [i1, d1]
    rw [hK7, hM7] at hw
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨h1, h2, h3, fun h => absurd h hw⟩
    · rintro ⟨h1, h2, h3, -⟩
      exact ⟨⟨h1, h2⟩, h3⟩

def kPart2 : Cmd := seqL [setC vEnc 1, setC vLo 0, cpC vHi vK, .loop vR rBody,
  whenC (fun _ st => decide (1 < st vK ∧ st vK < st vMk ∧ st vEnc = 1))
    (seqL [.qry vD1 vP1 (fun _ st => st vK - 1) z0 z0, failC (fun _ st => decide (st vP1 ≠ 0)) vBad 1])]

theorem kPart2_spec (ans : Ans) (q : ℕ) (S : Store) (hτ : S vTau = tauO ans q)
    (hτ' : S vTau' = tau'O ans q) (hK : S vK ≤ q) (hMk : S vMk = muO ans q (S vK)) :
    eval ans q kPart2 S vBad = 0 ↔ S vBad = 0 ∧ K4 ans q (muO ans q) (S vK) := by
  set μ := muO ans q
  have hcap : ∀ x, x ≤ q → x ≤ capq q := fun x hx => by unfold capq; omega
  unfold kPart2
  rw [eval_cons, eval_cons, eval_cons, eval_setC ans q vEnc 1 (by unfold capq; omega),
    eval_setC ans q vLo 0 (Nat.zero_le _)]
  have a1 : eval ans q (cpC vHi vK) (update (update S vEnc 1) vLo 0) vHi = S vK := by
    rw [cpC_val _ _ _ _ _ (by rw [upd_ne (by decide), upd_ne (by decide)]; exact hcap _ hK),
      upd_ne (by decide), upd_ne (by decide)]
  have a2 : ∀ y, y ≠ vHi → y ≠ vLo → y ≠ vEnc →
      eval ans q (cpC vHi vK) (update (update S vEnc 1) vLo 0) y = S y := fun y h1 h2 h3 => by
    rw [frm ans q _ y (by simp only [cpC, writes, decide_eq_false_iff_not]; exact h1),
      upd_ne h2, upd_ne h3]
  have a3 : eval ans q (cpC vHi vK) (update (update S vEnc 1) vLo 0) vLo = 0 := by
    rw [frm ans q _ vLo (by decide), update_self]
  have a4 : eval ans q (cpC vHi vK) (update (update S vEnc 1) vLo 0) vEnc = 1 := by
    rw [frm ans q _ vEnc (by decide), upd_ne (by decide), update_self]
  generalize eval ans q (cpC vHi vK) (update (update S vEnc 1) vLo 0) = S3 at a1 a2 a3 a4
  rw [eval_cons]
  have l1 := rLoop_spec ans q S3 (by rw [a2 _ (by decide) (by decide) (by decide), hτ])
    (by rw [a2 _ (by decide) (by decide) (by decide), hτ'])
  rw [a1, a3, a4] at l1
  have l2 : ∀ y, writes (.loop vR rBody) y = false → eval ans q (.loop vR rBody) S3 y = S3 y :=
    fun y h => frm ans q _ y h S3
  generalize eval ans q (.loop vR rBody) S3 = S4 at l1 l2
  have m1 : S4 vBad = S vBad := by rw [l2 _ (by decide), a2 _ (by decide) (by decide) (by decide)]
  have m2 : S4 vK = S vK := by rw [l2 _ (by decide), a2 _ (by decide) (by decide) (by decide)]
  have m3 : S4 vMk = μ (S vK) := by
    rw [l2 _ (by decide), a2 _ (by decide) (by decide) (by decide), hMk]
  rw [eval_cons]
  show eval ans q skipC _ vBad = 0 ↔ _
  rw [frm ans q skipC vBad (by decide)]
  unfold K4
  have hl1 : S4 vEnc = 1 ↔ EncR μ q 0 (S vK) := by rw [l1]; unfold EncR; simp; rfl
  by_cases hw : 1 < S4 vK ∧ S4 vK < S4 vMk ∧ S4 vEnc = 1
  · rw [whenC_true _ _ _ _ _ (decide_eq_true hw), eval_cons, eval_cons]
    show eval ans q skipC _ vBad = 0 ↔ _
    rw [frm ans q skipC vBad (by decide)]
    have q1 := qry_vals ans q vD1 vP1 (fun _ st => st vK - 1) S4 (by decide)
      (by show S4 vK - 1 ≤ capq q; rw [m2]; unfold capq; omega)
    have q1' : ∀ y, y ≠ vD1 → y ≠ vP1 →
        eval ans q (.qry vD1 vP1 (fun _ st => st vK - 1) z0 z0) S4 y = S4 y :=
      fun y h1 h2 => by
        show update (update S4 vD1 _) vP1 _ y = _
        rw [upd_ne h2, upd_ne h1]
    simp only [m2] at q1
    generalize eval ans q (.qry vD1 vP1 (fun _ st => st vK - 1) z0 z0) S4 = S5 at q1 q1'
    rw [failC_bad, q1' _ (by decide) (by decide), m1, q1.2]
    simp only [decide_eq_true_eq]
    rw [m2, m3, hl1] at hw
    have : (ans (S vK - 1) 0 0).2 = Pv ans (S vK - 1) := rfl
    rw [this]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, fun ⟨_, _, _, h⟩ => h2 h⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, fun h => h2 ⟨hw.1, hw.2.1, hw.2.2, h⟩⟩
  · rw [whenC_false _ _ _ _ _ (decide_eq_false hw), upd_ne (by decide), m1]
    rw [m2, m3, hl1] at hw
    exact ⟨fun h => ⟨h, fun ⟨h1, h2, h3, _⟩ => hw ⟨h1, h2, h3⟩⟩, fun h => h.1⟩

/-- The body of the outer loop (over `k`). -/
def kBody : Cmd := seqL [kPart1, kPart2, .loop vC cBody]

theorem kBody_spec (ans : Ans) (q : ℕ) (S : Store) (hτ : S vTau = tauO ans q)
    (hτ' : S vTau' = tau'O ans q) (hK : S vK ≤ q) :
    eval ans q kBody S vBad = 0 ↔ S vBad = 0 ∧ K1 ans q (muO ans q) (S vK) ∧
      K4 ans q (muO ans q) (S vK) ∧ ∀ c, 1 ≤ c → c ≤ q →
        C2 (muO ans q) (S vK) c ∧ C3 ans q (muO ans q) (S vK) c := by
  unfold kBody
  rw [eval_cons]
  obtain ⟨p1, p2⟩ := kPart1_spec ans q S hτ hτ' hK
  have p3 : ∀ y, writes kPart1 y = false → eval ans q kPart1 S y = S y := fun y h => frm ans q _ y h S
  generalize eval ans q kPart1 S = S1 at p1 p2 p3
  rw [eval_cons]
  have r1 := kPart2_spec ans q S1 (by rw [p3 _ (by decide), hτ]) (by rw [p3 _ (by decide), hτ'])
    (by rw [p3 _ (by decide)]; exact hK) (by rw [p2, p3 _ (by decide)])
  rw [p3 vK (by decide), p1] at r1
  have r2 : ∀ y, writes kPart2 y = false → eval ans q kPart2 S1 y = S1 y := fun y h => frm ans q _ y h S1
  generalize eval ans q kPart2 S1 = S2 at r1 r2
  have hK2 : S2 vK = S vK := by rw [r2 _ (by decide), p3 _ (by decide)]
  rw [eval_cons]
  show eval ans q skipC _ vBad = 0 ↔ _
  rw [frm ans q skipC vBad (by decide)]
  rw [loop_all ans q cBody vC vBad 0
    (fun T => T vTau = tauO ans q ∧ T vTau' = tau'O ans q ∧ T vK = S vK ∧
      T vMk = muO ans q (S vK))
    (fun c => C2 (muO ans q) (S vK) c ∧ C3 ans q (muO ans q) (S vK) c) S2 (by decide)
    ⟨by rw [r2 _ (by decide), p3 _ (by decide), hτ], by rw [r2 _ (by decide), p3 _ (by decide), hτ'],
      hK2, by rw [r2 _ (by decide), p2]⟩ ?_, r1]
  · constructor
    · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩; exact ⟨h1, h2, h3, h4⟩
    · rintro ⟨h1, h2, h3, h4⟩; exact ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
  · rintro i hi T ⟨h1, h2, h3, h4⟩
    have u : ∀ y, y ≠ vC → update T vC (i + 1) y = T y := fun y hy => upd_ne hy _ _
    refine ⟨⟨by rw [frm ans q _ vTau (by decide), u _ (by decide), h1],
      by rw [frm ans q _ vTau' (by decide), u _ (by decide), h2],
      by rw [frm ans q _ vK (by decide), u _ (by decide), h3],
      by rw [frm ans q _ vMk (by decide), u _ (by decide), h4]⟩, ?_⟩
    rw [cBody_spec ans q _ (by rw [u _ (by decide), h1]) (by rw [u _ (by decide), h2])
      (by rw [u _ (by decide), h3]; exact hK) (by rw [u _ (by decide), u _ (by decide), h3, h4])
      (by rw [update_self]; omega)]
    rw [u _ (by decide), u _ (by decide), h3, update_self]

/-- **`VERIFY(q)`**: ends with `bad = 0` iff the oracle's pairing passes the checks. -/
def verifyC : Cmd := seqL [setC vBad 0, tauC, .loop vK kBody, .qry vD1 vP1 (fun q _ => q) z0 z0,
  failC (fun _ st => decide (st vP1 = 0)) vBad 1]

/-- The checks of the program. -/
def AllOk (ans : Ans) (q : ℕ) : Prop :=
  (∀ k, 1 ≤ k → k ≤ q → K1 ans q (muO ans q) k ∧ K4 ans q (muO ans q) k ∧
    ∀ c, 1 ≤ c → c ≤ q → C2 (muO ans q) k c ∧ C3 ans q (muO ans q) k c) ∧ Pv ans q = 0

theorem verify_spec (ans : Ans) (q : ℕ) (st : Store) :
    eval ans q verifyC st vBad = 0 ↔ AllOk ans q := by
  unfold verifyC
  rw [eval_cons, eval_setC _ _ _ _ (Nat.zero_le _)]
  have a0 : update st vBad 0 vBad = 0 := update_self _ _ _
  generalize update st vBad 0 = S0 at a0
  rw [eval_cons]
  obtain ⟨t1, t2⟩ := tauC_spec ans q S0
  have t3 : eval ans q tauC S0 vBad = 0 := by rw [frm ans q _ vBad (by decide), a0]
  generalize eval ans q tauC S0 = S1 at t1 t2 t3
  rw [eval_cons]
  have L := loop_all ans q kBody vK vBad 0
    (fun T => T vTau = tauO ans q ∧ T vTau' = tau'O ans q)
    (fun k => K1 ans q (muO ans q) k ∧ K4 ans q (muO ans q) k ∧ ∀ c, 1 ≤ c → c ≤ q →
      C2 (muO ans q) k c ∧ C3 ans q (muO ans q) k c) S1 (by decide) ⟨t1, t2⟩ (by
      rintro i hi T ⟨h1, h2⟩
      have u : ∀ y, y ≠ vK → update T vK (i + 1) y = T y := fun y hy => upd_ne hy _ _
      refine ⟨⟨by rw [frm ans q _ vTau (by decide), u _ (by decide), h1],
        by rw [frm ans q _ vTau' (by decide), u _ (by decide), h2]⟩, ?_⟩
      rw [kBody_spec ans q _ (by rw [u _ (by decide), h1]) (by rw [u _ (by decide), h2])
        (by rw [update_self]; omega), update_self, u _ (by decide)])
  rw [t3] at L
  generalize eval ans q (.loop vK kBody) S1 = S2 at L
  rw [eval_cons, eval_cons]
  show eval ans q skipC _ vBad = 0 ↔ _
  rw [frm ans q skipC vBad (by decide), failC_bad]
  have q1 := qry_vals ans q vD1 vP1 (fun q _ => q) S2 (by decide) (by unfold capq; omega)
  rw [frm ans q _ vBad (by decide), L, q1.2]
  unfold AllOk
  simp only [decide_eq_true_eq, true_and]
  rfl

/-! ## The checks through the answers -/

/-- The checks of `Sound`, read through the answers. -/
structure ChecksA (ans : Ans) (q : ℕ) (μ : ℕ → ℕ) : Prop where
  pairing : Pairing q μ
  v2 : ∀ k, 1 ≤ k → k ≤ q → k < μ k → Pv ans (μ k - 1) = Av ans k
  v3 : ∀ k c, 1 ≤ k → c ≤ q → IsEncl μ k c → c < μ c → Pv ans (c - 1) ≠ Av ans k
  v4 : ∀ c, 1 < c → c ≤ q → c < μ c → NoEncl μ c → Pv ans (c - 1) ≠ 0
  v5 : Pv ans q = 0

theorem allOk_iff (ans : Ans) (q : ℕ) : AllOk ans q ↔ ChecksA ans q (muO ans q) := by
  set μ := muO ans q
  unfold AllOk K1 K4 C2 C3 EncR
  constructor
  · rintro ⟨h, h5⟩
    refine ⟨⟨fun k h1 h2 => ⟨(h k h1 h2).1.1.1, (h k h1 h2).1.1.2.1⟩,
      fun k h1 h2 => (h k h1 h2).1.1.2.2, fun k h1 h2 => (h k h1 h2).1.2.1,
      fun k k' h1 h2 h3 h4 h5 => ((h k h1 (by omega)).2.2 k' (by omega) h2).1 ⟨h3, h4, h5⟩⟩,
      fun k h1 h2 h3 => (h k h1 h2).1.2.2 h3, fun k c h1 h2 hE h3 hP => ?_,
      fun c h1 h2 h3 hN hP => ?_, h5⟩
    · obtain ⟨hkc, hcμ, hin⟩ := hE
      exact ((h k h1 (by omega)).2.2 c (by omega) h2).2
        ⟨⟨hkc, hcμ⟩, fun r _ _ ⟨r1, r2, r3, r4⟩ => r4 (hin r r1 r2 r3), h3, hP⟩
    · exact (h c (by omega) h2).2.1 ⟨h1, h3, fun r r1 _ ⟨_, r2, r3, r4⟩ => r4 (hN r r1 r2 r3), hP⟩
  · rintro ⟨⟨hr, hne, hinv, hnc⟩, h2, h3, h4, h5⟩
    refine ⟨fun k h1 hk => ⟨⟨⟨(hr k h1 hk).1, (hr k h1 hk).2, hne k h1 hk⟩, hinv k h1 hk,
      fun h => h2 k h1 hk h⟩, fun ⟨c1, c2, c3, c4⟩ => h4 k c1 hk c2 (fun r r1 r2 r3 => ?_) c4,
      fun c hc1 hc2 => ⟨fun ⟨d1, d2, d3⟩ => hnc k c h1 hc2 d1 d2 d3,
        fun ⟨⟨e1, e2⟩, e3, e4, e5⟩ => h3 k c h1 hc2 ⟨e1, e2, fun i i1 i2 i3 => ?_⟩ e4 e5⟩⟩, h5⟩
    · by_contra hc
      exact c3 r r1 (by omega) ⟨by omega, r2, r3, hc⟩
    · by_contra hc
      exact e3 i (by omega) (by omega) ⟨i1, i2, i3, hc⟩

end MobilityMatters.Survey.Exploration.TreeLog

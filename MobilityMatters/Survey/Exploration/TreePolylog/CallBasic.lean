module

public import MobilityMatters.Survey.Exploration.TreePolylog.Seg

@[expose] public section

/-!
# The call lemma: definitions and the single transitions

Definitions used by the call/return simulation (`Call.lean`):

* `valN j w q`, `szN w q`: the value / size of the branch through the port number `q`;
* `InBr u c v`: `v` is the end of a non-backtracking walk starting `u →c`;
* `entries L`, `Bm j ob`: the number of stored entries in a list of frames, and its bound
  `2 (j − log₂(ob+1))` for a call whose outside has at least `ob` walks;
* `CallP j ob o K`: the configurations of a call of level `j` above the stack `K`;
* `RetOK`: what the return phase of a frame needs to get back to the base.
-/

namespace MobilityMatters.Survey.Exploration.TreePolylog

open MobilityMatters.Graphs.AgentsRound

variable {V : Type*} {D : ℕ} (G : PortGraph V D)

/-- The port number `q` as a port, when it is valid. -/
def pt (w : V) (q : ℕ) (hq : q < G.degree w) : Fin D :=
  ⟨q, lt_of_lt_of_le hq (G.degree_le w)⟩

/-- The value of the branch through the port number `q` (FAIL off the valid ports). -/
def valN (j : ℕ) (w : V) (q : ℕ) : Option ℕ :=
  if hq : q < G.degree w then val (G := G) j w (pt G w q hq) else none

/-- The size of the branch through the port number `q` (`0` off the valid ports). -/
noncomputable def szN (w : V) (q : ℕ) : ℕ∞ :=
  if hq : q < G.degree w then sz (G := G) w (pt G w q hq) else 0

/-- `v` is the end of a non-backtracking walk that starts at `u` through `c`. -/
inductive InBr : V → Fin D → V → Prop
  | here (u : V) (c : Fin D) : InBr u c (G.nbr u c)
  | there (u : V) (c q : Fin D) (v : V) :
      q ∈ oports G (G.nbr u c) (G.rev u c) → InBr (G.nbr u c) q v → InBr u c v

/-- The nodes of a branch. -/
def BrSet (u : V) (c : Fin D) : Set V := {v | InBr G u c v}

/-- The number of entries stored in a list of frames. -/
def entries (L : List Frame) : ℕ := (L.map (fun f => f.ent.length)).sum

/-- The bound on the entries of a call of level `j` whose outside has at least `ob` walks. -/
def Bm (j ob : ℕ) : ℕ := 2 * (j - Nat.log 2 (ob + 1))

/-- The configurations of a call of level `j` (outside `≥ ob`) above the stack `K`. -/
def CallP (j ob : ℕ) (o : Outer) (K : List Frame) (c : V × St) : Prop :=
  ∃ L : List Frame, c.2 = (o, L ++ K) ∧ entries L ≤ Bm j ob

/-- **The call lemma at level `j`** (the statement proved by induction in `Call.lean`). -/
def CallSpec (j : ℕ) : Prop :=
  ∀ (x : V) (p : Fin D), p.val < G.degree x → ∀ (ob : ℕ),
    (ob : ℕ∞) ≤ sz (G := G) (G.nbr x p) (G.rev x p) → ∀ (o : Outer) (K : List Frame),
      Seg G (CallP j ob o K) (if (val (G := G) j x p).isSome then BrSet G x p else ∅)
        (x, (o, newFrame j p.val :: K)) (x, recv (val (G := G) j x p) (o, K))

/-- The accumulators zeroed. -/
def zacc (f : Frame) : Frame := { f with S := 0, F := 0, fp := 0, mx := 0, mp := 0 }

/-- The parent port a recovery scan at `u`, excluding `h`, chooses. -/
def recPortN (j : ℕ) (u : V) (h : ℕ) : ℕ :=
  recPort (accAll (zacc (newFrame 0 0)) (valN G j u) (scanList (G.degree u) h 0))

/-- What a recovery decision does, at depth `d`, with entries `E`. -/
def RecChoice (j : ℕ) (u : V) (h : ℕ) (d : ℕ) (E : List (ℕ × ℕ)) (a' : ℕ)
    (E' : List (ℕ × ℕ)) : Prop :=
  match E with
  | (dd, pp) :: rest => if dd = d then a' = pp ∧ E' = rest else a' = recPortN G j u h ∧ E' = E
  | [] => a' = recPortN G j u h ∧ E' = []

/-- **What the return phase needs**, for a frame of level `j + 1` whose base is `x`: from depth
`i`, at `w`, with parent port `a` and entries `E`, every recovery on the way back chooses the right
port, and the heavy ports it excludes FAIL at level `j`. -/
def RetOK (j : ℕ) (x : V) : ℕ → V → Fin D → List (ℕ × ℕ) → Prop
  | 0, _, _, _ => False
  | 1, w, a, E => a.val < G.degree w ∧ G.nbr w a = x ∧ E = []
  | i + 2, w, a, E => a.val < G.degree w ∧
      val (G := G) j (G.nbr w a) (G.rev w a) = none ∧
      ∃ (a' : Fin D) (E' : List (ℕ × ℕ)), a'.val < G.degree (G.nbr w a) ∧
        RecChoice G j (G.nbr w a) (G.rev w a).val (i + 1) E a'.val E' ∧
        RetOK j x (i + 1) (G.nbr w a) a' E'

variable {G}

/-! ## Arithmetic of the entry bound -/

/-- The entry bound `Bm j ob = 2 * (j - Nat.log 2 (ob + 1))` collapses to `0` when the outside has at least `2 ^ j + 1` walks: then `ob + 1 = 2 ^ j + 2 ≥ 2 ^ j`, so `Nat.log 2 (ob + 1) ≥ j` and the truncated subtraction `j - Nat.log 2 (ob + 1)` is `0`. -/
theorem Bm_big (j : ℕ) : Bm j (2 ^ j + 1) = 0 := by
  unfold Bm
  have : j ≤ Nat.log 2 (2 ^ j + 1 + 1) :=
    Nat.le_log_of_pow_le (by norm_num) (by omega)
  omega

/-- **The telescoping inequality.** -/
theorem Bm_tele (j r ob obP : ℕ) (h1 : 2 ^ r * (ob + 1) ≤ obP + 1)
    (h2 : 1 ≤ r → 2 ^ r * (ob + 1) ≤ 2 ^ (j + 1)) :
    r + Bm j (obP + 1) ≤ Bm (j + 1) ob := by
  unfold Bm
  set L := Nat.log 2 (ob + 1)
  have hL : 2 ^ L ≤ ob + 1 := Nat.pow_log_le_self 2 (by omega)
  have hrl : r + L ≤ Nat.log 2 (obP + 1 + 1) := by
    apply Nat.le_log_of_pow_le (by norm_num)
    rw [pow_add]
    calc 2 ^ r * 2 ^ L ≤ 2 ^ r * (ob + 1) := Nat.mul_le_mul_left _ hL
      _ ≤ obP + 1 := h1
      _ ≤ obP + 1 + 1 := by omega
  rcases Nat.eq_zero_or_pos r with hr | hr
  · subst hr; omega
  · have h3 : r + L ≤ j + 1 := by
      have h4 : 2 ^ (r + L) ≤ 2 ^ (j + 1) := by
        rw [pow_add]
        calc 2 ^ r * 2 ^ L ≤ 2 ^ r * (ob + 1) := Nat.mul_le_mul_left _ hL
          _ ≤ 2 ^ (j + 1) := h2 hr
      exact (Nat.pow_le_pow_iff_right (by norm_num)).1 h4
    omega

/-- A positive level `r` fits inside the entry bound `Bm j ob = 2 * (j - Nat.log 2 (ob + 1))` when it is `1 ≤ r` and `2 ^ r * (ob + 1) ≤ 2 ^ j`: then `2 ^ (r + Nat.log 2 (ob + 1)) ≤ 2 ^ j`, so `r + Nat.log 2 (ob + 1) ≤ j` and `r ≤ j - Nat.log 2 (ob + 1) ≤ Bm j ob`. For `r = 0` the bound holds trivially, with no hypothesis needed. -/
theorem le_Bm_of (j r ob : ℕ) (h2 : 1 ≤ r → 2 ^ r * (ob + 1) ≤ 2 ^ j) : r ≤ Bm j ob := by
  unfold Bm
  rcases Nat.eq_zero_or_pos r with hr | hr
  · omega
  · set L := Nat.log 2 (ob + 1)
    have hL : 2 ^ L ≤ ob + 1 := Nat.pow_log_le_self 2 (by omega)
    have h4 : 2 ^ (r + L) ≤ 2 ^ j := by
      rw [pow_add]
      calc 2 ^ r * 2 ^ L ≤ 2 ^ r * (ob + 1) := Nat.mul_le_mul_left _ hL
        _ ≤ 2 ^ j := h2 hr
    have := (Nat.pow_le_pow_iff_right (by norm_num)).1 h4
    omega

/-! ## Entries -/

/-- The empty list of frames stores no entries: `entries` sums `f.ent.length` over the list, and the sum over `[]` is `0`. -/
@[simp] theorem entries_nil : entries [] = 0 := rfl

/-- Consing a frame `f` adds its own stored entries: `entries (f :: L) = f.ent.length + entries L`, since `entries` sums `f.ent.length` over the list. -/
theorem entries_cons (f : Frame) (L : List Frame) : entries (f :: L) = f.ent.length + entries L := by
  simp [entries]

/-- Appending frame lists adds their entry counts: `entries (L ++ L') = entries L + entries L'`, since `entries` sums `f.ent.length` over the list. -/
theorem entries_append (L L' : List Frame) : entries (L ++ L') = entries L + entries L' := by
  simp [entries]

/-- A call above `g :: K` is a call above `K`, when the entries fit. -/
theorem CallP.lift {j J ob ob' : ℕ} {o : Outer} {g : Frame} {K : List Frame}
    (h : g.ent.length + Bm j ob' ≤ Bm J ob) (c : V × St) (hc : CallP j ob' o (g :: K) c) :
    CallP J ob o K c := by
  obtain ⟨L, hL, he⟩ := hc
  refine ⟨L ++ [g], ?_, ?_⟩
  · rw [hL]; simp
  · rw [entries_append, entries_cons, entries_nil]; omega

/-- A configuration with one frame `f` above `K`. -/
theorem CallP.top {J ob : ℕ} {o : Outer} {f : Frame} {K : List Frame} {w : V}
    (h : f.ent.length ≤ Bm J ob) : CallP J ob o K (w, (o, f :: K)) :=
  ⟨[f], rfl, by simp [entries]; exact h⟩

/-! ## Single transitions -/

/-- Unfolding one step `Fs G (w, (o, f :: K))` of the machine at node `w` with top frame `f` above stack `K`: the step is `fstep (G.degree w) (rvAt G w) o f K`, whose first component is the port number to move through (applied with `moveAt G w`) and whose second component is the new state. -/
theorem Fs_frame (w : V) (o : Outer) (f : Frame) (K : List Frame) :
    Fs G (w, (o, f :: K)) = (moveAt G w (fstep (G.degree w) (rvAt G w) o f K).1,
      (fstep (G.degree w) (rvAt G w) o f K).2) := rfl

/-- The move `moveAt G w none` stays at `w`: a step whose first component is `none` chooses no port. -/
@[simp] theorem moveAt_none (w : V) : moveAt G w none = w := rfl

/-- With the hypothesis `hq : q < G.degree w`, the move `moveAt G w (some q)` goes through the port number `q`, i.e. to the neighbour `G.nbr w (pt G w q hq)`, where `pt G w q hq` is the port of number `q` at `w`. -/
theorem moveAt_some (w : V) (q : ℕ) (hq : q < G.degree w) :
    moveAt G w (some q) = G.nbr w (pt G w q hq) := by
  simp [moveAt, hq, pt]

/-- With the hypothesis `hq : q < G.degree w`, the arrival map `rvAt G w q` is the port number of the reverse port `G.rev w (pt G w q hq)`, where `pt G w q hq` is the port of number `q` at `w`. -/
theorem rvAt_eq (w : V) (q : ℕ) (hq : q < G.degree w) : rvAt G w q = (G.rev w (pt G w q hq)).val := by
  simp [rvAt, hq, pt]

/-- The `start` of a frame of positive level: through `p`. -/
theorem Fs_start (w : V) (o : Outer) (f : Frame) (K : List Frame) (p : ℕ) (hc : f.ctl = .start p)
    (hl : f.lvl ≠ 0) (hp : p < G.degree w) :
    Fs G (w, (o, f :: K)) = (G.nbr w (pt G w p hp),
      (o, { f with ctl := .arrive, d := 1, a := (G.rev w (pt G w p hp)).val, N := 0 } :: K)) := by
  rw [Fs_frame]
  simp only [fstep, hc, hl, ite_false]
  rw [moveAt_some _ _ hp, rvAt_eq _ _ hp]

/-- A level-`0` frame `f` in control state `.start p` (hypotheses `hc : f.ctl = .start p` and `hl : f.lvl = 0`, with `p` the port number it would start through) does not move: the step stays at `w` and returns `recv none (o, K)`, popping `f` off the stack `K` above the outer state `o`. No hypothesis on `p` is needed. -/
theorem Fs_start0 (w : V) (o : Outer) (f : Frame) (K : List Frame) (p : ℕ) (hc : f.ctl = .start p)
    (hl : f.lvl = 0) : Fs G (w, (o, f :: K)) = (w, recv none (o, K)) := by
  rw [Fs_frame]
  simp only [fstep, hc, hl, ite_true, moveAt_none]

/-- A frame `f` in control state `.arrive` (hypothesis `hc : f.ctl = .arrive`) does not move: the step stays at `w`, keeps `f` on top of the stack `K`, sets its control to `.scan false 0`, increments `f.N` by `1`, and zeroes the accumulators `S`, `F`, `fp`, `mx` and `mp`; all other fields of `f` are unchanged. -/
theorem Fs_arrive (w : V) (o : Outer) (f : Frame) (K : List Frame) (hc : f.ctl = .arrive) :
    Fs G (w, (o, f :: K)) = (w, (o,
      { f with ctl := .scan false 0, N := f.N + 1, S := 0, F := 0,
               fp := 0, mx := 0, mp := 0 } :: K)) := by
  rw [Fs_frame]
  simp only [fstep, hc, moveAt_none]

/-- A frame `f` in control state `.scan b i` (hypothesis `hc : f.ctl = .scan b i`) whose scan index has reached the end, `hi : G.degree w ≤ i`, does not move: the step stays at `w`, keeps `f` on top of the stack `K`, and changes only its control to `.recDecide` if `b` is true and to `.decide` otherwise; all other fields of `f` are unchanged. -/
theorem Fs_scan_end (w : V) (o : Outer) (f : Frame) (K : List Frame) (b : Bool) (i : ℕ)
    (hc : f.ctl = .scan b i) (hi : G.degree w ≤ i) :
    Fs G (w, (o, f :: K)) = (w, (o, { f with ctl := if b then .recDecide else .decide } :: K)) := by
  rw [Fs_frame]
  simp only [fstep, hc, hi, ite_true, moveAt_none]

theorem Fs_scan_skip (w : V) (o : Outer) (f : Frame) (K : List Frame) (b : Bool) (i : ℕ)
    (hc : f.ctl = .scan b i) (hi : i < G.degree w) (hex : i = (if b then f.h else f.a)) :
    Fs G (w, (o, f :: K)) = (w, (o, { f with ctl := .scan b (i + 1) } :: K)) := by
  rw [Fs_frame]
  have : ¬ G.degree w ≤ i := by omega
  simp only [fstep, hc, this, ite_false, ← hex, ite_true, moveAt_none]

theorem Fs_scan_call (w : V) (o : Outer) (f : Frame) (K : List Frame) (b : Bool) (i : ℕ)
    (hc : f.ctl = .scan b i) (hi : i < G.degree w) (hex : i ≠ (if b then f.h else f.a)) :
    Fs G (w, (o, f :: K)) =
      (w, (o, newFrame (f.lvl - 1) i :: { f with ctl := .wait b i } :: K)) := by
  rw [Fs_frame]
  have : ¬ G.degree w ≤ i := by omega
  simp only [fstep, hc, this, ite_false, hex, moveAt_none]

theorem Fs_decide (w : V) (o : Outer) (f : Frame) (K : List Frame) (hc : f.ctl = .decide) :
    Fs G (w, (o, f :: K)) = (w,
      if cap f.lvl < f.N + f.S then
        (o, { f with N := f.N + f.S, ctl := .retMove, res := none } :: K)
      else if f.F = 0 then
        (o, { f with N := f.N + f.S, ctl := .retMove, res := some (f.N + f.S) } :: K)
      else if 2 ≤ f.F then
        (o, { f with N := f.N + f.S, ctl := .retMove, res := none } :: K)
      else
        (o, newFrame (f.lvl - 1) f.a :: { f with N := f.N + f.S, h := f.fp, ctl := .vawait } :: K)) := by
  rw [Fs_frame]
  simp only [fstep, hc]
  split_ifs <;> rfl

theorem Fs_descend (w : V) (o : Outer) (f : Frame) (K : List Frame) (hc : f.ctl = .descend)
    (hh : f.h < G.degree w) :
    Fs G (w, (o, f :: K)) = (G.nbr w (pt G w f.h hh),
      (o, { f with ctl := .arrive, d := f.d + 1, a := (G.rev w (pt G w f.h hh)).val } :: K)) := by
  rw [Fs_frame]
  simp only [fstep, hc]
  rw [moveAt_some _ _ hh, rvAt_eq _ _ hh]

theorem Fs_retMove_last (w : V) (o : Outer) (f : Frame) (K : List Frame) (hc : f.ctl = .retMove)
    (hd : f.d ≤ 1) (ha : f.a < G.degree w) :
    Fs G (w, (o, f :: K)) = (G.nbr w (pt G w f.a ha), (o, { f with ctl := .fin, d := 0 } :: K)) := by
  rw [Fs_frame]
  simp only [fstep, hc, hd, ite_true]
  rw [moveAt_some _ _ ha]

theorem Fs_retMove (w : V) (o : Outer) (f : Frame) (K : List Frame) (hc : f.ctl = .retMove)
    (hd : 1 < f.d) (ha : f.a < G.degree w) :
    Fs G (w, (o, f :: K)) = (G.nbr w (pt G w f.a ha),
      (o, { f with ctl := .scan true 0, d := f.d - 1, h := (G.rev w (pt G w f.a ha)).val,
                   S := 0, F := 0, fp := 0, mx := 0, mp := 0 } :: K)) := by
  rw [Fs_frame]
  have : ¬ f.d ≤ 1 := by omega
  simp only [fstep, hc, this, ite_false]
  rw [moveAt_some _ _ ha, rvAt_eq _ _ ha]

theorem Fs_recDecide (w : V) (o : Outer) (f : Frame) (K : List Frame) (hc : f.ctl = .recDecide) :
    Fs G (w, (o, f :: K)) = (w, (o, recDec f :: K)) := by
  rw [Fs_frame]
  simp only [fstep, hc, moveAt_none]

theorem Fs_fin (w : V) (o : Outer) (f : Frame) (K : List Frame) (hc : f.ctl = .fin) :
    Fs G (w, (o, f :: K)) = (w, recv f.res (o, K)) := by
  rw [Fs_frame]
  simp only [fstep, hc, moveAt_none]

end MobilityMatters.Survey.Exploration.TreePolylog

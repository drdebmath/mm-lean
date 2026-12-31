module

public import MobilityMatters.Papers.BlackHoleTokensMapStepRead

@[expose] public section

/-!
# The steps that post an event: the tail and the chase (hub task 6936)

The constant-token protocol of `Papers/BlackHoleTokensMapProto.lean` and the invariant `InvD` of
`Papers/BlackHoleTokensMapInvDesign.lean` are **our own (repaired) program and invariant, not the
printed ones**; they follow [Flocchini2012PingPong] §4 (PDF pp. 19-23; Theorems 3 and 4, p. 22) and
[Dobrev2006Searching] §5 (PDF pp. 21-25; Lemma 5.2, p. 22; Algorithm 3, p. 23; Algorithm 4, p. 24).
This file proves two of the nine `Step` propositions of the design (hub task 6922, tasks 7 and 9).
No survey row is booked, and `safety_inv` is not proved here.

**Posting.**  Both steps append one event `(i, j)` to the global history, where `j` is the next new
step of the other route from a checkpoint `a` at which the agent `i` stands (`post`).  The black
hole is in the other part, so the event is valid (`phInvT_snoc`); the next phase starts at the
agent's node; the other agent lags behind afterwards.
* Chase: the agent stops exactly at the other's marker node (`read_mk`, `mk_read`).
* Tail: the batch is judged unread exactly when the other agent lags (`cond_lag`, `mk_read`).  The
  chain event needs `WalkerFirst`: the first new node of the other route is the node the walker is
  going to.  A third event in a row stops its owner (`chain_stops`).

| source | Lean | hypotheses | status |
|---|---|---|---|
| marker of the other agent (design (C), (D)) | `mk_ck`, `mk_safe`, `mk_read`, `read_mk` | clauses of `InvD` | PROVED |
| unread batch (design (D1)) | `cond_lag`, `own_of_lag` | clauses of `InvD` | PROVED |
| a third event in a row stops (B2) | `chain_stops` | `NoLoops G`, `TwoConnected G`, `PhInvT` | PROVED |
| the posting of an event | `post` | `NoLoops G`, `TwoConnected G`, clauses of `InvD` | PROVED |
| the tail | `stepTail : StepTail G h b` | `NoLoops G`, `TwoConnected G`; `WalkerFirst G h b` is the premise inside `StepTail` (proved in the design file, `walkerFirst`) | PROVED |
| the chase | `stepChase : StepChase G h b` | `NoLoops G`, `TwoConnected G` | PROVED |

`b ≠ h` is not used.
-/

namespace MobilityMatters.Papers.BlackHoleTokensMapStepPost

open MobilityMatters.Graphs.AgentsRound MobilityMatters.Papers.BlackHoleModel
open MobilityMatters.Papers.BlackHoleMapLogMoves MobilityMatters.Papers.BlackHoleTokensMapPhases
open MobilityMatters.Papers.BlackHoleTokensMapProto
open MobilityMatters.Papers.BlackHoleTokensMapInvDesign
open MobilityMatters.Papers.BlackHoleTokensMapStepRead
open MobilityMatters.Papers.BlackHoleRingTwoAgents (oth oth_ne oth_oth fin2_cases)

/-! ## Reading the marker and the start token -/

section Tokens

variable {W : Type} [DecidableEq W] {h : W}

lemma tok_le {s : St W} {x : W}
    (hmm : ∀ x c y d, s.m1 = some (x, c) → s.m2 = some (y, d) → x ≠ y) :
    tokAt s.m1 3 x + tokAt s.m2 3 x ≤ 3 := by
  rcases h1 : s.m1 with _ | ⟨y, c⟩ <;> rcases h2 : s.m2 with _ | ⟨z, d⟩ <;> simp only [tokAt]
  · omega
  · split_ifs <;> omega
  · split_ifs <;> omega
  · have := hmm _ _ _ _ h1 h2
    split_ifs with h3 h4
    · exact absurd (h3.trans h4.symm) this
    all_goals omega

/-- The marker code read at `x`. -/
lemma oT_own {s : St W} {x : W}
    (hmm : ∀ x c y d, s.m1 = some (x, c) → s.m2 = some (y, d) → x ≠ y) :
    oT (own h s x) = tokAt s.m1 3 x + tokAt s.m2 3 x := by
  have h1 := tok_le (x := x) hmm
  unfold oT own
  split_ifs <;> omega

/-- The start token read at `x`. -/
lemma oS_own {s : St W} {x : W}
    (hmm : ∀ x c y d, s.m1 = some (x, c) → s.m2 = some (y, d) → x ≠ y) :
    oS (own h s x) = if s.sput = true ∧ x = h then 1 else 0 := by
  have h1 := tok_le (x := x) hmm
  unfold oS own
  split_ifs <;> omega

/-- The marker code read at `x` is `0`, or the code of the marker that is there. -/
lemma oT_cases {s : St W} {x : W}
    (hmm : ∀ x c y d, s.m1 = some (x, c) → s.m2 = some (y, d) → x ≠ y) :
    oT (own h s x) = 0 ∨ (∃ c, s.m1 = some (x, c) ∧ oT (own h s x) = min c 3) ∨
      ∃ c, s.m2 = some (x, c) ∧ oT (own h s x) = min c 3 := by
  have h0 : ∀ o : Option (W × ℕ), tokAt o 3 x = 0 ∨ ∃ c, o = some (x, c) ∧
      tokAt o 3 x = min c 3 := by
    rintro (_ | ⟨y, c⟩)
    · exact Or.inl rfl
    · by_cases hy : y = x
      · subst hy; exact Or.inr ⟨c, rfl, by simp [tokAt]⟩
      · exact Or.inl (by simp [tokAt, hy])
  rw [oT_own hmm]
  rcases h0 s.m1 with h1 | ⟨c, h1, h1'⟩ <;> rcases h0 s.m2 with h2 | ⟨d, h2, h2'⟩
  · left; omega
  · right; right; exact ⟨d, h2, by omega⟩
  · right; left; exact ⟨c, h1, by omega⟩
  · exact absurd rfl (hmm _ _ _ _ h1 h2)

lemma code_pos (k : ℕ) : 1 ≤ code k := by unfold code; omega
lemma code_le (k : ℕ) : code k ≤ 3 := by unfold code; omega

/-- At marker `#1` its code is read. -/
lemma oT_m1 {s : St W} {x : W}
    (hmm : ∀ x c y d, s.m1 = some (x, c) → s.m2 = some (y, d) → x ≠ y) {k : ℕ}
    (h1 : s.m1 = some (x, code k)) : oT (own h s x) = code k := by
  have hk := code_le k
  have h2 : tokAt s.m2 3 x = 0 := by
    rcases h2 : s.m2 with _ | ⟨y, d⟩
    · rfl
    · simp [tokAt, (hmm _ _ _ _ h1 h2).symm]
  rw [oT_own hmm, h2, h1]
  simp [tokAt, hk]

end Tokens

variable {V : Type} [Fintype V] [DecidableEq V] {D : ℕ} {G : PortGraph V D} {h b : V}

/-! ## The marker node of the other agent -/

section Marker

variable {k : Fin 2} {s : St V} {st : Status D}

lemma mk_walk (hw : s.mode = .walk) (h3 : s.stg ≠ 3) : mk G h k s = s.a := by
  simp [mk, hw, h3]

lemma mk_zero (hw : s.mode ≠ .walk) : mk G h k s = 0 := by simp [mk, hw]

/-- The marker node is a checkpoint. -/
lemma mk_ck (hL : LiveOK G h b k s st) : isCk h (rt G h k s) (pt G h k s) (mk G h k s) := by
  by_cases hw : s.mode = .walk
  · have hW := hL.walk hw
    by_cases h3 : s.stg = 3
    · obtain ⟨j, hj⟩ := hW.ex (by omega)
      have hmk : mk G h k s = j + 1 := by simp [mk, hw, h3, hj]
      have hj' : nextNew h (rt G h k s) (pt G h k s) s.a = some j := hj
      rw [hmk]
      exact Or.inr ⟨by omega, (nextNew_isNew hj').2⟩
    · rw [mk_walk hw h3]; exact hW.ck
  · rw [mk_zero hw]; exact Or.inl rfl

/-- The route up to the marker node avoids the black hole. -/
lemma mk_safe (hL : LiveOK G h b k s st) (hok : PDOKw G h (phs G h s.hist))
    (hb : b ∈ (phs G h s.hist).U) : ∀ t ≤ mk G h k s, (rt G h k s).getD t h ≠ b := by
  by_cases hw : s.mode = .walk
  · exact (hL.walk hw).safe
  · intro t ht
    rw [mk_zero hw] at ht
    obtain rfl : t = 0 := by omega
    rw [rt, (hok.route k).first]
    intro he
    exact Finset.disjoint_left.mp hok.dEU (he ▸ hok.hs) hb

lemma phs_nil_s (hG : NoLoops G) (h2 : TwoConnected G) : (phs G h []).s = h :=
  (pd0_spec hG h2 (h := h)).hs

/-- **What is read at the marker node** of an agent that starts, walks or fetches. -/
lemma mk_read (hG : NoLoops G) (h2 : TwoConnected G)
    (hmm : ∀ x c y d, s.m1 = some (x, c) → s.m2 = some (y, d) → x ≠ y)
    (hL : LiveOK G h b k s st) (hok : PDOKw G h (phs G h s.hist))
    (hm : s.mode = .start ∨ s.mode = .walk ∨ s.mode = .fetch) {x : V}
    (hx : x = (rt G h k s).getD (mk G h k s) h) :
    oT (own h s x) = code s.hist.length ∨
      (s.hist = [] ∧ mk G h k s = 0 ∧ x = h ∧ oS (own h s x) = 0) := by
  have hr0 : (rt G h k s).getD 0 h = (phs G h s.hist).s := (hok.route k).first
  rcases hm with hm | hm | hm
  · have hS := hL.start hm
    have h0 : mk G h k s = 0 := mk_zero (by rw [hm]; decide)
    refine Or.inr ⟨hS.hist, h0, ?_, ?_⟩
    · rw [hx, h0, hr0, hS.hist, phs_nil_s hG h2]
    · rw [oS_own hmm]; simp [hS.sput]
  · left
    exact oT_m1 hmm (by rw [hx]; exact (hL.walk hm).m1)
  · left
    refine oT_m1 hmm ?_
    rw [hx, mk_zero (by rw [hm]; decide), hr0]
    exact (hL.fetch hm).1

/-- **The chaser stops only at the marker node.** -/
lemma read_mk
    (hmm : ∀ x c y d, s.m1 = some (x, c) → s.m2 = some (y, d) → x ≠ y)
    (hL : LiveOK G h b k s st) {a n : ℕ} {x : V} (ha : a ≤ mk G h k s)
    (hx : x = (rt G h k s).getD a h) (h0 : s.hist = [] → (rt G h k s).getD 0 h = h)
    (hc : oT (own h s x) = code n ∨ (s.hist = [] ∧ a = 0 ∧ oS (own h s x) = 0)) :
    a = mk G h k s := by
  by_cases hw : s.mode = .walk
  · have hW := hL.walk hw
    by_contra hne
    have hlt : a < mk G h k s := by omega
    rcases hc with hc | ⟨hn, ha0, hs0⟩
    · have hnew : ∀ j, a ≤ j → IsNew h (rt G h k s) (pt G h k s) j →
          (rt G h k s).getD (j + 1) h ≠ x := by
        intro j haj hj he
        exact hj.2.2 ((mem_take_getD (h := h)).mpr ⟨a, haj, by have := hj.1; omega,
          hx.symm.trans he.symm⟩)
      have hpos := code_pos n
      rcases oT_cases (h := h) (x := x) hmm with h3 | ⟨c, h3, -⟩ | ⟨c, h3, -⟩
      · omega
      · rw [hW.m1] at h3
        have he : (rt G h k s).getD (mk G h k s) h = x := (Prod.mk.inj (Option.some.inj h3)).1
        rcases mk_ck hL with h4 | ⟨h4, h5⟩
        · omega
        · refine hnew _ (by omega) h5 ?_
          rw [Nat.sub_add_cancel h4]; exact he
      · have h4 := hW.stg
        obtain h5 | h5 | h5 | h5 : s.stg = 0 ∨ s.stg = 1 ∨ s.stg = 2 ∨ s.stg = 3 := by omega
        · rw [(hW.s0 h5).1] at h3; cases h3
        · obtain ⟨j, hj⟩ := hW.ex (by omega)
          rw [(hW.s1 h5 j hj).1] at h3; cases h3
        · obtain ⟨j, hj⟩ := hW.ex (by omega)
          rw [(hW.s2 h5 j hj).1] at h3
          have hj' : nextNew h (rt G h k s) (pt G h k s) s.a = some j := hj
          have hn := nextNew_isNew hj'
          rw [mk_walk hw (by omega)] at hlt
          exact hnew j (by omega) hn.2 (Prod.mk.inj (Option.some.inj h3)).1
        · obtain ⟨j, hj⟩ := hW.ex (by omega)
          rw [(hW.s3 h5 j hj).1] at h3; cases h3
    · rw [oS_own hmm, ite_eq_left ⟨hL.sput (by rw [hw]; decide), by rw [hx, ha0, h0 hn]⟩] at hs0
      omega
  · rw [mk_zero hw] at ha ⊢
    omega

/-- **A batch that was read is not judged unread**: no marker of an agent with `K` events shows
the code of one or two events before. -/
lemma cond_lag (hmm : ∀ x c y d, s.m1 = some (x, c) → s.m2 = some (y, d) → x ≠ y)
    (hL : LiveOK G h b k s st) {n : ℕ} (hn : 1 ≤ n) (hn2 : n ≤ 2) (hle : n ≤ s.hist.length)
    {x : V} (hx : x = (phs G h s.hist).s) :
    ¬ (oT (own h s x) = code (s.hist.length - n) ∨ (x = h ∧ oS (own h s x) = 0)) := by
  have hms : s.mode ≠ .start := by
    intro hm
    rw [(hL.start hm).hist] at hle
    simp at hle
    omega
  rintro (hc | ⟨hxh, hs0⟩)
  · have hcode : code s.hist.length ≠ code (s.hist.length - n) := by unfold code; omega
    have hp := code_pos (s.hist.length - n)
    have hK := code_le s.hist.length
    have key : ∀ c, (s.m1 = some (x, c) ∨ s.m2 = some (x, c)) → c = code s.hist.length := by
      intro c h3
      rcases hm : s.mode with _ | _ | _ | _ | _ | _
      · exact absurd hm hms
      · have hW := hL.walk hm
        rcases h3 with h3 | h3
        · rw [hW.m1] at h3
          exact (Prod.mk.inj (Option.some.inj h3)).2.symm
        · have h4 := hW.stg
          obtain h5 | h5 | h5 | h5 : s.stg = 0 ∨ s.stg = 1 ∨ s.stg = 2 ∨ s.stg = 3 := by omega
          · rw [(hW.s0 h5).1] at h3; cases h3
          · obtain ⟨j, hj⟩ := hW.ex (by omega)
            rw [(hW.s1 h5 j hj).1] at h3; cases h3
          · obtain ⟨j, hj⟩ := hW.ex (by omega)
            rw [(hW.s2 h5 j hj).1] at h3
            exact (Prod.mk.inj (Option.some.inj h3)).2.symm
          · obtain ⟨j, hj⟩ := hW.ex (by omega)
            rw [(hW.s3 h5 j hj).1] at h3; cases h3
      · obtain ⟨f1, f2, f3⟩ := hL.fetch hm
        rcases h3 with h3 | h3
        · rw [f1] at h3
          exact (Prod.mk.inj (Option.some.inj h3)).2.symm
        · have h4 := (hL.det (Or.inl hm)).stg
          obtain h5 | h5 : s.stg = 0 ∨ s.stg = 1 := by omega
          · obtain ⟨f4, f5⟩ := f2 h5
            rw [h3] at f4
            exact absurd ((Option.some.inj f4).symm.trans hx) f5
          · rw [f3 h5] at h3; cases h3
      · obtain ⟨-, f1, f2⟩ := hL.far (Or.inl hm)
        rw [f1, f2] at h3; simp at h3
      · obtain ⟨-, f1, f2⟩ := hL.far (Or.inr (Or.inl hm))
        rw [f1, f2] at h3; simp at h3
      · obtain ⟨-, f1, f2⟩ := hL.far (Or.inr (Or.inr hm))
        rw [f1, f2] at h3; simp at h3
    rcases oT_cases (h := h) (x := x) hmm with h3 | ⟨c, h3, h4⟩ | ⟨c, h3, h4⟩
    · omega
    · rw [key c (Or.inl h3)] at h4; omega
    · rw [key c (Or.inr h3)] at h4; omega
  · rw [oS_own hmm, ite_eq_left ⟨hL.sput hms, hxh⟩] at hs0
    omega

end Marker

/-! ## Owner and reader -/

/-- The acting owner: the other agent is current, or lags. -/
lemma owner_sync {HG : List (Fin 2 × ℕ)} {i : Fin 2} {w s : St V} {sts : Status D}
    (hA : AgOK G h b HG i w s .here sts) : s.hist = HG ∨ Lag G h HG i w s .here sts := by
  rcases hA.sync with hs | hs | hs
  · exact Or.inl hs.1
  · exact Or.inr hs
  · exact absurd hs.2.1 here_not_done

/-- A reader with the whole history has read every batch. -/
lemma cur_of_full {HG : List (Fin 2 × ℕ)} {o : Fin 2} {s w : St V} {st stw : Status D}
    (hB : AgOK G h b HG o s w st stw) (hf : w.hist = HG) : w.rpar = (s.bcnt + 1) % 2 := by
  rcases hB.sync with hs | hs | hs
  · exact hs.2
  · have := hs.lt; rw [hf] at this; omega
  · have := hs.1; rw [hf] at this; omega

lemma last_ev {H : List (Fin 2 × ℕ)} (hne : H ≠ []) :
    H.getLast?.map Prod.fst = some (evAt H (H.length - 1)).1 := by
  obtain ⟨l, e, rfl⟩ : ∃ l e, H = l ++ [e] :=
    ⟨H.dropLast, H.getLast hne, (List.dropLast_append_getLast hne).symm⟩
  have : (l ++ [e]).length - 1 = l.length := by simp
  rw [this, evAt_snoc]
  simp

/-- All events that a lagging reader misses belong to the owner. -/
lemma lag_agent {HG : List (Fin 2 × ℕ)} {i : Fin 2} {w s : St V} {st sts : Status D}
    (hl : Lag G h HG i w s st sts) {k : ℕ} (h1 : s.hist.length ≤ k) (h3 : k < HG.length) :
    (evAt HG k).1 = i := by
  obtain ⟨j, g, -, hev, -, -, hy⟩ := hl.ev
  rcases Nat.eq_or_lt_of_le h1 with he | hlt
  · rw [← he, hev]
  · rw [(hy k hlt h3.le).2 h3]

/-- If the reader lags, the last event is the owner's. -/
lemma own_of_lag {HG : List (Fin 2 × ℕ)} {i : Fin 2} {w s : St V} {st sts : Status D}
    (hl : Lag G h HG i w s st sts) : OwnLast i w := by
  have hlt := hl.lt
  have hne : HG ≠ [] := by rintro rfl; simp at hlt
  rw [OwnLast, hl.full, last_ev hne, lag_agent hl (by omega) (by omega)]

/-! ## The result of an action -/

/-- **The clauses after an action** of the agent `i` (state `w`, other state `s`) with result `r`,
for the history of `r`, which may be longer. -/
def PostOK (G : PortGraph V D) (h b : V) (i : Fin 2) (w s : St V) (sts : Status D)
    (r : St V × Action D) : Prop :=
  PhInvT G h b r.1.hist ∧ AgOK G h b r.1.hist i r.1 s (afterAct (net G) w.cur r.2) sts ∧
    AgOK G h b r.1.hist (oth i) s r.1 sts (afterAct (net G) w.cur r.2)

/-- **From the clauses of the two agents to the invariant**, when the global history may grow. -/
lemma stepIf_post {A : Fin 2 → St V → Prop}
    (hA : ∀ (HG : List (Fin 2 × ℕ)) (i : Fin 2) (w s : St V) (sts : Status D),
      PhInvT G h b HG → AgOK G h b HG i w s .here sts → AgOK G h b HG (oth i) s w sts .here →
      A i w → PostOK G h b i w s sts (plan G h w (own h s w.cur))) : StepIf G h b A := by
  intro c i hI hst hAi
  obtain ⟨HG, hI⟩ := hI
  have hlay := BlackHoleTokensMapDiscipline.inv_step G h b c hI.lay (i, true)
  have hcur : (c.state i).cur = c.pos i := hI.lay.2.1 i hst
  have hoc : c.board (c.pos i) - own h (c.state i) (c.state i).cur =
      own h (c.state (oth i)) (c.state i).cur := by
    rw [hI.lay.1, hcur]
    have h01 : oth (0 : Fin 2) = 1 := by decide
    rcases fin2_cases i 0 with rfl | rfl
    · rw [h01]; omega
    · rw [oth_oth, h01]; omega
  have h1 := hI.ag i
  have h2 := hI.ag (oth i)
  rw [oth_oth] at h2
  rw [hst] at h1 h2
  obtain ⟨r1, r2, r3⟩ := hA HG i _ _ _ hI.ph h1 h2 hAi
  set r := plan G h (c.state i) (own h (c.state (oth i)) (c.state i).cur) with hr
  have hstate : (step (net G) b (proto G h) c (i, true)).state =
      Function.update c.state i r.1 := by
    simp only [step, hst, ↓reduceIte, actStep, proto, BlackHoleTokensMapProto.actF, viewOf, hoc]
    rfl
  have hstat : (step (net G) b (proto G h) c (i, true)).status =
      Function.update c.status i (afterAct (net G) (c.state i).cur r.2) := by
    simp only [step, hst, ↓reduceIte, actStep, proto, BlackHoleTokensMapProto.actF, viewOf, hcur]
    rw [hr, ← hoc, hcur]
  refine ⟨r.1.hist, r1, ⟨i, by rw [hstate, Function.update_self]⟩, hlay, fun k => ?_⟩
  rw [hstate, hstat]
  rcases fin2_cases k i with rfl | rfl
  · rw [Function.update_self, Function.update_self, Function.update_of_ne (oth_ne k),
      Function.update_of_ne (oth_ne k)]
    exact r2
  · rw [oth_oth, Function.update_self, Function.update_self, Function.update_of_ne (oth_ne i),
      Function.update_of_ne (oth_ne i)]
    exact r3

/-- **An action after the walk that posts nothing**: the history stays, and the batch stays or is
picked up after it was read. -/
lemma keepFar {i : Fin 2} {w s w' : St V} {sts st' : Status D}
    (hA : AgOK G h b w.hist i w s .here sts) (hB : AgOK G h b w.hist (oth i) s w sts .here)
    (hd : ¬ IsDone st') (hid : w'.id = w.id) (hh : w'.hist = w.hist) (hr : w'.rpar = w.rpar)
    (hc : w'.bcnt = w.bcnt) (hb : w'.bat = w.bat ∨ (w'.bat = none ∧ s.hist = w.hist))
    (hm1 : w'.m1 = none) (hL : LiveOK G h b i w' st')
    (hm : w'.mode = .recyc ∨ w'.mode = .chase → s.hist = w.hist)
    (hch : w'.mode = .chase → w'.a ≤ mk G h (oth i) s) (hmk : mk G h i w ≤ mk G h i w') :
    AgOK G h b w.hist i w' s st' sts ∧ AgOK G h b w.hist (oth i) s w' sts st' := by
  refine ⟨⟨hid.trans hA.id, by rw [hh], by rw [hr]; exact hA.rpar,
    (fun x c y d h1 => by rw [hm1] at h1; cases h1), fun x g hx => ?_, fun h1 => absurd h1 hd,
    fun _ => hL, fun _ _ => hh, fun _ => hm, fun _ => hch, ?_⟩,
    ⟨hB.id, hB.pre, hB.rpar, hB.mm, hB.bat, hB.done, hB.live, hB.full, fun _ _ => hh,
    fun h1 h3 => ?_, Or.inl ⟨hh, by rw [hr]; exact cur_of_full hB rfl⟩⟩⟩
  · rw [hc]
    rcases hb with hb | hb
    · exact hA.bat x g (hb.symm.trans hx)
    · rw [hb.1] at hx; cases hx
  · rcases hA.sync with hs | hs | hs
    · exact Or.inl (by rw [hc]; exact hs)
    · rcases hb with hb | hb
      · refine Or.inr (Or.inl ⟨hh, hs.lt, ?_, by rw [hc]; exact hs.par, hs.mode, hs.ndone,
          by rw [hb]; exact hs.ev⟩)
        rcases hs.le with hle | hle
        · exact Or.inl hle
        · exact absurd hle.2 here_not_done
      · have := hs.lt; rw [hb.2] at this; omega
    · exact absurd hs.2.1 here_not_done
  · have := hB.behind h1 h3
    rw [oth_oth] at this ⊢
    exact this.trans hmk

/-! ## The posting of an event -/

/-- The phase after an event: its last node and its unexplored set. -/
lemma snoc_y (hG : NoLoops G) (h2 : TwoConnected G) {H : List (Fin 2 × ℕ)}
    (hok : PDOKw G h (phs G h H)) {i : Fin 2} {j : ℕ}
    (hn : IsNew h ((phs G h H).route (oth i)) ((phs G h H).part (oth i)) j) :
    (phs G h (H ++ [(i, j)])).y = ((phs G h H).route (oth i)).getD (j + 1) h ∧
      (phs G h (H ++ [(i, j)])).U = nextU (phs G h H) (i, j) := by
  have hsp := nextT_spec hG h2 (P := pdT G h H) hok (e := (i, j)) hn
  have hph : phs G h (H ++ [(i, j)]) = (nextT G h (pdT G h H) (i, j)).ph := by
    unfold phs; rw [pdT_snoc]
  rw [hph]
  exact ⟨hsp.hy, hsp.hU⟩

lemma pkT_append {H : List (Fin 2 × ℕ)} (l : List (Fin 2 × ℕ)) {k : ℕ} (hk : k ≤ H.length) :
    PkT G h (H ++ l) k = PkT G h H k := by
  unfold PkT; rw [tokenTakeAppend H l hk]

/-- **A third event in a row stops its owner**: after a chain event the walker's part is one node,
which the next event of the same agent leaves as the only unexplored one. -/
lemma chain_stops (hG : NoLoops G) (h2 : TwoConnected G) {H : List (Fin 2 × ℕ)}
    (hP : PhInvT G h b H) (hU : 2 ≤ (phs G h H).U.card) {i : Fin 2} {j : ℕ}
    (hn : IsNew h ((phs G h H).route (oth i)) ((phs G h H).part (oth i)) j)
    (hlen : 2 ≤ H.length) (h1 : (evAt H (H.length - 1)).1 = i)
    (h3 : (evAt H (H.length - 2)).1 = i) : (phs G h (H ++ [(i, j)])).U.card ≤ 1 := by
  have hOld := (hP H.length le_rfl).1
  rw [pkT_length] at hOld
  have hne : H ≠ [] := by rintro rfl; simp at hlen
  have hlast := pdT_last (G := G) (h := h) hne
  rw [h1] at hlast
  have hch : (pdT G h H).chain = true := by
    obtain ⟨H0, e, rfl⟩ : ∃ l e, H = l ++ [e] :=
      ⟨H.dropLast, H.getLast hne, (List.dropLast_append_getLast hne).symm⟩
    simp only [List.length_append, List.length_singleton] at hlen h1 h3
    have hne0 : H0 ≠ [] := by rintro rfl; simp at hlen
    rw [show H0.length + 1 - 1 = H0.length by omega, evAt_snoc] at h1
    rw [show H0.length + 1 - 2 = H0.length - 1 by omega, evAt_append [e] (by omega)] at h3
    rw [pdT_snoc]
    change decide ((pdT G h H0).last = some e.1) = true
    rw [pdT_last hne0, h3, h1]
    simp
  obtain ⟨o, ho, hsingle⟩ := hOld.chainPart hU hch
  have hoi : oth o = i := Option.some.inj (ho.symm.trans hlast)
  have ho' : oth i = o := by rw [← hoi, oth_oth]
  have hok := hOld.ok hU
  rw [(snoc_y hG h2 hok hn).2]
  calc (nextU (phs G h H) (i, j)).card
      ≤ ((phs G h H).part (oth i)).card := Finset.card_le_card Finset.sdiff_subset
    _ = 1 := by
      rw [ho']
      change ((pdT G h H).ph.part o).card = 1
      rw [hsingle, Finset.card_singleton]

/-- **The posting of an event** `(i, j)`: the agent `i` (state `t` with the new batch, value `g`)
is at the checkpoint `a` of the other route, `j` is the next new step from there; the other agent
(state `s`) then lags (`hev`). -/
theorem post (hG : NoLoops G) (h2 : TwoConnected G) {i : Fin 2} {w s t : St V} {sts : Status D}
    (hP : PhInvT G h b w.hist)
    (hA : AgOK G h b w.hist i w s .here sts) (hB : AgOK G h b w.hist (oth i) s w sts .here)
    (hbP : b ∉ (phs G h w.hist).part i)
    (tid : t.id = i) (t1 : t.m1 = none) (t2 : t.m2 = none) (tsp : t.sput = true)
    (tr : t.rpar = w.rpar) (tc : t.cur = w.cur) {g : ℕ} (tb : t.bat = some (w.cur, g))
    (tg : 1 ≤ t.bcnt ∧ 1 ≤ g ∧ g ≤ 4 ∧ (g - 1) / 2 = (t.bcnt + 1) % 2) {a j : ℕ}
    (hck : isCk h ((phs G h w.hist).route (oth i)) ((phs G h w.hist).part (oth i)) a)
    (hj : nextNew h ((phs G h w.hist).route (oth i)) ((phs G h w.hist).part (oth i)) a = some j)
    (hcur : w.cur = ((phs G h w.hist).route (oth i)).getD a h)
    (hsafe : ∀ u ≤ a, ((phs G h w.hist).route (oth i)).getD u h ≠ b)
    (hsm : s.mode = .start ∨ s.mode = .walk ∨ s.mode = .fetch) (hnd : ¬ IsDone sts)
    (hown : 2 ≤ (phs G h (w.hist ++ [(i, j)])).U.card → sig g ≤ w.hist.length + 1 ∧
      t.bcode = code (w.hist.length + 1 - sig g) ∧ w.hist.length + 1 ≤ s.hist.length + 2)
    (hle : w.hist.length + 1 ≤ s.hist.length + 3) (hpar : s.rpar = t.bcnt % 2)
    (hev : ∃ j', nextNew h (rt G h (oth i) s) (pt G h (oth i) s) (mk G h (oth i) s) = some j' ∧
      evAt (w.hist ++ [(i, j)]) s.hist.length = (i, j') ∧
      w.cur = (rt G h (oth i) s).getD (mk G h (oth i) s) h ∧
      sig g = min 2 ((w.hist ++ [(i, j)]).length - s.hist.length) ∧
      ∀ k, s.hist.length < k → k ≤ (w.hist ++ [(i, j)]).length →
        (PkT G h (w.hist ++ [(i, j)]) k).ph.y = (rt G h (oth i) s).getD (j' + 1) h ∧
        (k < (w.hist ++ [(i, j)]).length → evAt (w.hist ++ [(i, j)]) k =
          (i, (nextNew h ((PkT G h (w.hist ++ [(i, j)]) k).ph.route (oth i))
            ((PkT G h (w.hist ++ [(i, j)]) k).ph.part (oth i)) 0).getD 0))) :
    PostOK G h b i w s sts (BlackHoleTokensMapProto.begin G h t (w.hist ++ [(i, j)]) none) := by
  have hLw := hA.live here_not_done
  have hbn : w.cur ≠ b := by rw [hcur]; exact hsafe a le_rfl
  obtain ⟨hok, hbU⟩ := phase_ok hP hA.pre hLw.big
  have hbo : b ∈ (phs G h w.hist).part (oth i) := by
    rw [U_oth _ i, Finset.mem_union] at hbU
    exact hbU.resolve_left hbP
  have hn := nextNew_isNew hj
  have hsj := walk_safe (i := oth i) hP hA.pre hLw.big hsafe hj
  have hP' : PhInvT G h b (w.hist ++ [(i, j)]) :=
    phInvT_snoc hG h2 hP hLw.big (e := (i, j)) ⟨hn.2, hsj, hbo⟩
  have hs' : (phs G h (w.hist ++ [(i, j)])).s = w.cur := by
    have := (phase_snoc hG h2 (i := oth i) (H := w.hist) hP' (by rw [oth_oth]) hck hj).1
    rw [oth_oth] at this
    rw [this, hcur]
  have hspre := hB.pre
  generalize hH : w.hist ++ [(i, j)] = H' at *
  have hlen : H'.length = w.hist.length + 1 := by rw [← hH]; simp
  have hpre' : s.hist <+: H' := by rw [← hH]; exact hspre.trans (List.prefix_append _ _)
  have hsl := hspre.length_le
  have hrest : ∀ (t' : St V) (st' : Status D), t'.id = i → t'.hist = H' → t'.rpar = t.rpar →
      t'.bat = t.bat → t'.bcnt = t.bcnt → t'.m2 = none →
      (IsDone st' ∧ (phs G h H').U.card ≤ 1 ∨
        ¬ IsDone st' ∧ 2 ≤ (phs G h H').U.card ∧ LiveOK G h b i t' st' ∧ t'.mode = .walk) →
      AgOK G h b H' i t' s st' sts ∧ AgOK G h b H' (oth i) s t' sts st' := by
    intro t' st' hid hh hr hb hc hm2 hor
    have hfar : ¬ IsDone st' → ¬ (t'.mode = .tail ∨ t'.mode = .recyc ∨ t'.mode = .chase) := by
      intro hd
      rcases hor with hor | hor
      · exact absurd hor.1 hd
      · rw [hor.2.2.2]; simp
    have hsfar : ¬ (s.mode = .tail ∨ s.mode = .recyc ∨ s.mode = .chase) := by
      rcases hsm with hm | hm | hm <;> rw [hm] <;> simp
    refine ⟨⟨hid, by rw [hh], by rw [hr, tr]; exact hA.rpar,
      (fun x c y d _ h3 => by rw [hm2] at h3; cases h3), fun x g' hx => ?_, fun hd => ⟨hh, ?_⟩,
      fun hd => ?_, fun hd hm => absurd hm (hfar hd), fun hd hm => absurd (Or.inr hm) (hfar hd),
      fun hd hm => absurd (Or.inr (Or.inr hm)) (hfar hd),
      Or.inr (Or.inl ⟨hh, by omega, ?_, by rw [hc]; exact hpar, hsm, hnd, ?_⟩)⟩,
      ⟨hB.id, hpre', hB.rpar, hB.mm, hB.bat, fun hd => absurd hd hnd, hB.live,
      fun _ hm => absurd hm hsfar, fun _ hm => absurd (Or.inr hm) hsfar,
      fun _ hm => absurd (Or.inr (Or.inr hm)) hsfar,
      Or.inl ⟨hh, by rw [hr, tr]; exact cur_of_full hB rfl⟩⟩⟩
    · rw [hb, tb] at hx
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hx)
      rw [hc]; exact tg
    · rcases hor with hor | hor
      · exact hor.2
      · exact absurd hd hor.1
    · rcases hor with hor | hor
      · exact absurd hor.1 hd
      · exact hor.2.2.1
    · rcases hor with hor | hor
      · by_cases h4 : H'.length ≤ s.hist.length + 2
        · exact Or.inl h4
        · exact Or.inr ⟨by omega, hor.1⟩
      · have := (hown hor.2.1).2.2
        exact Or.inl (by omega)
    · obtain ⟨j', a1, a2, a3, a4, a5⟩ := hev
      exact ⟨j', g, a1, a2, by rw [hb, tb, ← a3], a4, a5⟩
  unfold BlackHoleTokensMapProto.begin
  by_cases hU : (phs G h H').U.card ≤ 1
  · rw [ite_eq_left hU]
    exact ⟨hP', hrest _ _ tid rfl rfl rfl rfl t2 (Or.inl ⟨⟨_, rfl⟩, hU⟩)⟩
  · rw [ite_eq_right hU]
    have hU2 : 2 ≤ (phs G h H').U.card := by omega
    obtain ⟨hok', -⟩ := phase_ok hP' List.prefix_rfl hU2
    have hsm1 : ∀ c, setM1 { t with hist := H' } c =
        { t with hist := H', m1 := some (t.cur, c) } := fun c => ite_eq_left (Or.inl t1)
    have hr0 : ((phs G h H').route i).getD 0 h = w.cur := by rw [(hok'.route i).first, hs']
    obtain ⟨o1, o2, -⟩ := hown hU2
    dsimp only
    rw [hsm1]
    refine ⟨hP', hrest _ _ tid rfl rfl rfl rfl t2 (Or.inr ⟨here_not_done, hU2, ?_, rfl⟩)⟩
    refine ⟨hU2, fun hd => (by cases hd), fun hc => absurd (tc.symm.trans hc) hbn,
      fun hm => (by cases hm), fun _ => tsp, fun _ _ => ⟨g, ?_, ?_, ?_⟩, fun x g' hx => ?_,
      fun _ => ?_, fun hm => by simp at hm,
      fun hm => by simp at hm, fun hm => by simp at hm, fun hm => by simp at hm,
      fun hm => by simp at hm, fun hm => by simp at hm⟩
    · change t.bat = _
      rw [tb, hs']
    · change sig g ≤ H'.length
      omega
    · change t.bcode = code (H'.length - sig g)
      rw [hlen]; exact o2
    · change t.bat = _ at hx
      rw [tb] at hx
      obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj hx)
      change w.cur ∈ (phs G h H').E
      rw [← hs']; exact hok'.hs
    · refine ⟨Nat.zero_le _, (hok'.route i).pos, Or.inl rfl, ?_, fun hs => absurd rfl hs, ?_,
        fun _ => ⟨t2, ?_, fun _ => rfl, fun j _ => Nat.zero_le _⟩, fun hs => by simp at hs,
        fun hs => by simp at hs, fun hs => by simp at hs⟩
      · simp only [mk, rt, reduceIte]
        rw [ite_eq_right (by decide), hr0, tc]
      · intro u hu
        simp only [mk, reduceIte] at hu
        rw [ite_eq_right (by decide)] at hu
        obtain rfl : u = 0 := by omega
        simp only [rt]
        rw [hr0]; exact hbn
      · simp only [rt]
        rw [hr0, tc]

/-! ## The chase -/

open Classical in
lemma chaseAct_some {w : St V} {oc j : ℕ}
    (hj : nextNew h ((phs G h w.hist).route (oth w.id)) ((phs G h w.hist).part (oth w.id)) w.a =
      some j) :
    chaseAct G h w oc =
      if isCk h ((phs G h w.hist).route (oth w.id)) ((phs G h w.hist).part (oth w.id)) w.a ∧
        (oT oc = code w.hist.length ∨ (w.hist = [] ∧ w.a = 0 ∧ oS oc = 0)) then
        postNew G h w (w.id, j)
      else if w.a + 1 < ((phs G h w.hist).route (oth w.id)).length then
        goto G { w with a := w.a + 1 } (((phs G h w.hist).route (oth w.id)).getD (w.a + 1) h)
      else (w, .wait) := by
  unfold chaseAct
  simp only [hj]

/-- **The chase preserves the invariant.** -/
theorem stepChase (hG : NoLoops G) (h2 : TwoConnected G) : StepChase G h b := by
  refine stepIf_post ?_
  intro HG i w s sts hP hA hB hm
  have hid := hA.id
  subst hid
  have hf := hA.full here_not_done (Or.inr (Or.inr hm))
  subst hf
  have hL := hA.live here_not_done
  have hsH := hA.both here_not_done (Or.inr hm)
  have hbe := hA.behind here_not_done hm
  obtain ⟨hbP, hm1, hm2⟩ := hL.far (Or.inr (Or.inr hm))
  obtain ⟨hbat, hal, hc0⟩ := hL.chase hm
  obtain ⟨hok, hbU⟩ := phase_ok hP hA.pre hL.big
  simp only [rt, pt] at hbP hal hc0
  have hbo : b ∈ (phs G h w.hist).part (oth w.id) := by
    have := hbU
    rw [U_oth _ w.id, Finset.mem_union] at this
    exact this.resolve_left hbP
  have hnd : ¬ IsDone sts := by
    intro hd
    have h1 := (hB.done hd).2
    have h3 := hL.big
    omega
  have hLs := hB.live hnd
  have hrs : rt G h (oth w.id) s = (phs G h w.hist).route (oth w.id) := by rw [rt, hsH]
  have hps : pt G h (oth w.id) s = (phs G h w.hist).part (oth w.id) := by rw [pt, hsH]
  have hsm : s.mode = .start ∨ s.mode = .walk ∨ s.mode = .fetch := by
    have hfar : ¬ (s.mode = .tail ∨ s.mode = .recyc ∨ s.mode = .chase) := by
      intro hh
      exact (hLs.far hh).1 (by rw [hps]; exact hbo)
    rcases hms : s.mode with _ | _ | _ | _ | _ | _ <;> simp [hms] at hfar ⊢
  have hoks : PDOKw G h (phs G h s.hist) := by rw [hsH]; exact hok
  have hsafeM := mk_safe hLs hoks (by rw [hsH]; exact hbU)
  have hckM := mk_ck hLs
  rw [hrs] at hsafeM hckM
  rw [hps] at hckM
  have hsafe : ∀ u ≤ w.a, ((phs G h w.hist).route (oth w.id)).getD u h ≠ b :=
    fun u hu => hsafeM u (hu.trans hbe)
  have hsp := hL.sput (by rw [hm]; decide)
  have hpl : plan G h w (own h s w.cur) = chaseAct G h w (own h s w.cur) := by
    unfold plan; rw [hm]
  rw [hpl]
  rcases hj : nextNew h ((phs G h w.hist).route (oth w.id)) ((phs G h w.hist).part (oth w.id)) w.a
    with _ | j
  · exact absurd hbo (part_safe hok hbU hsafe hj)
  rw [chaseAct_some hj]
  have hn := nextNew_isNew hj
  have hsync : s.rpar = (w.bcnt + 1) % 2 := cur_of_full hA hsH
  by_cases hc : isCk h ((phs G h w.hist).route (oth w.id)) ((phs G h w.hist).part (oth w.id)) w.a ∧
      (oT (own h s w.cur) = code w.hist.length ∨
        (w.hist = [] ∧ w.a = 0 ∧ oS (own h s w.cur) = 0))
  · -- the marker of the other agent: post
    rw [ite_eq_left hc]
    obtain ⟨hck, hc⟩ := hc
    have hamk : w.a = mk G h (oth w.id) s := by
      refine read_mk (x := w.cur) hB.mm hLs (n := w.hist.length) hbe (by rw [hrs]; exact hc0) ?_
        (by rw [hsH]; exact hc)
      intro hnil
      rw [rt, (hoks.route _).first, hnil, phs_nil_s hG h2]
    have hsb : setBat w (1 + 2 * (w.bcnt % 2)) =
        { w with bat := some (w.cur, 1 + 2 * (w.bcnt % 2)) } := ite_eq_left (Or.inl hbat)
    unfold postNew
    rw [hsb]
    have hsig : sig (1 + 2 * (w.bcnt % 2)) = 1 := by unfold sig; omega
    have hlen : (w.hist ++ [(w.id, j)]).length = w.hist.length + 1 := by simp
    have hsl : s.hist.length = w.hist.length := by rw [hsH]
    refine post
      (t := { w with
        bat := some (w.cur, 1 + 2 * (w.bcnt % 2))
        bcnt := w.bcnt + 1
        bcode := code w.hist.length }) hG h2 hP hA hB hbP rfl hm1 hm2 hsp rfl rfl rfl
      ⟨Nat.le_add_left _ _, by omega, by omega, ?_⟩ hck hj hc0 hsafe hsm hnd
      (fun _ => ⟨by omega, ?_, by omega⟩) (by omega) hsync
      ⟨j, by rw [hrs, hps, ← hamk]; exact hj, by rw [hsH, evAt_snoc],
        by rw [hrs, ← hamk]; exact hc0, by omega, fun k h3 h4 => ⟨?_, fun h5 => by omega⟩⟩
    · change _ = (w.bcnt + 1 + 1) % 2
      omega
    · change code w.hist.length = _
      rw [hsig, Nat.add_sub_cancel]
    · obtain rfl : k = (w.hist ++ [(w.id, j)]).length := by omega
      rw [pkT_length, hrs]
      exact (snoc_y hG h2 hok hn.2).1
  · -- go on along the other route
    rw [ite_eq_right hc]
    have hlt : w.a + 1 < ((phs G h w.hist).route (oth w.id)).length := by
      have := hn.1; have := hn.2.1; omega
    rw [ite_eq_left hlt]
    have hamk : w.a < mk G h (oth w.id) s := by
      refine lt_of_le_of_ne hbe (fun he => hc ⟨by rw [he]; exact hckM, ?_⟩)
      have := mk_read (x := w.cur) hG h2 hB.mm hLs hoks hsm (by rw [hrs, ← he]; exact hc0)
      rw [hsH] at this
      rcases this with h3 | ⟨h3, h4, -, h5⟩
      · exact Or.inl h3
      · exact Or.inr ⟨h3, he.trans h4, h5⟩
    have hadj : Adj G w.cur (((phs G h w.hist).route (oth w.id)).getD (w.a + 1) h) := by
      rw [hc0]; exact (hok.route _).adj _ hlt
    obtain ⟨p, h1, h3⟩ := goto_adj (t := { w with a := w.a + 1 }) rfl hadj
    unfold PostOK
    rw [h1, h3]
    change PhInvT G h b w.hist ∧ AgOK G h b w.hist _ _ _ _ _ ∧ AgOK G h b w.hist _ _ _ _ _
    refine ⟨hP, keepFar hA hB (transit_not_done p) rfl rfl rfl rfl (Or.inl rfl) hm1 ?_
      (fun _ => hsH) (fun _ => hamk) ?_⟩
    · refine ⟨hL.big, fun hd => (by cases hd), fun hc => absurd hc (hsafeM _ hamk),
        fun hm' => by simp [hm] at hm', hL.sput, hL.own, hL.batE, fun hm' => by simp [hm] at hm',
        fun hm' => by simp [hm] at hm', fun hm' => by simp [hm] at hm', fun _ => ⟨hbP, hm1, hm2⟩,
        fun hm' => by simp [hm] at hm', fun hm' => by simp [hm] at hm', fun _ => ⟨hbat, hlt, rfl⟩⟩
    · rw [mk_zero (by rw [hm]; decide)]; exact Nat.zero_le _

/-! ## The tail -/

/-- `ePath` is a path when there is one: in a connected set. -/
lemma ePath_spec {X : Finset V} {x y : V} (hx : x ∈ X) (hr : Rch G X x y) :
    IsPathIn G h X x y (ePath G h X x y) := by
  classical
  have hex : ∃ l, IsPathIn G h X x y l := by
    obtain ⟨m, hn, hh, hl, hc, hX⟩ := exists_simple hx hr
    have hpos : 1 ≤ m.length := by
      rcases m with _ | ⟨c, m⟩
      · cases hh
      · simp
    refine ⟨m, hpos, ?_, ?_, ?_, ?_, ?_⟩
    · rw [List.getD_eq_getElem?_getD, ← List.head?_eq_getElem?, hh]; rfl
    · rw [List.getD_eq_getElem?_getD, ← List.getLast?_eq_getElem?, hl]; rfl
    · intro t ht
      rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ ht]
      exact List.isChain_iff_getElem.mp hc t ht
    · intro t ht
      exact hX _ (getD_mem ht)
    · exact hn.length_le_card
  unfold ePath
  rw [dite_eq_left hex]
  exact Classical.choose_spec hex

lemma preChase_none {w : St V} {oc : ℕ} (hb : w.bat = none) :
    preChase G h w oc = ({ w with mode := .chase, a := 0 }, .wait) := by
  unfold preChase
  split
  · rfl
  · rename_i h1; rw [hb] at h1; cases h1

lemma postChain_eq {w : St V} {g : ℕ} {x : V} (hb : w.bat = some (x, g)) (e : Fin 2 × ℕ) :
    postChain G h w e = BlackHoleTokensMapProto.begin G h
      (setBat w (if g % 2 = 1 then g + 1 else g)) (w.hist ++ [e]) none := by
  unfold postChain
  simp only [hb]

open Classical in
lemma preChase_some {w : St V} {oc g : ℕ} {x : V} (hb : w.bat = some (x, g)) :
    preChase G h w oc =
      if w.hist.getLast?.map Prod.fst = some w.id ∧ x = w.cur then
        if oT oc = w.bcode ∨ (x = h ∧ oS oc = 0) then
          BlackHoleTokensMapProto.begin G h (setBat w (if g % 2 = 1 then g + 1 else g))
            (w.hist ++ [(w.id, ((nextNew h ((phs G h w.hist).route (oth w.id))
              ((phs G h w.hist).part (oth w.id)) 0).getD 0))]) none
        else ({ dropBat w with mode := .chase, a := 0 }, .wait)
      else if x = w.cur then ({ dropBat w with mode := .chase, a := 0 }, .wait)
      else ({ w with
        mode := .recyc
        dpath := ePath G h (phs G h w.hist).E w.cur x
        stg := 0
        off := 0 }, .wait) := by
  unfold preChase
  split
  · rename_i h1; rw [hb] at h1; cases h1
  · rename_i x' g' h1
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hb.symm.trans h1))
    rw [postChain_eq hb]

/-- **From the tail to the chase**, when the other agent has the whole history. -/
lemma toChase {i : Fin 2} {w s w' : St V} {sts : Status D} (hP : PhInvT G h b w.hist)
    (hA : AgOK G h b w.hist i w s .here sts) (hB : AgOK G h b w.hist (oth i) s w sts .here)
    (hm : w.mode = .tail) (hcur : w.cur = (phs G h w.hist).s) (hsH : s.hist = w.hist)
    (h1 : w'.id = w.id) (h3 : w'.hist = w.hist) (h4 : w'.rpar = w.rpar) (h5 : w'.bcnt = w.bcnt)
    (h6 : w'.bat = none) (h7 : w'.m1 = w.m1) (h8 : w'.m2 = w.m2) (h9 : w'.sput = w.sput)
    (h10 : w'.cur = w.cur) (h11 : w'.mode = .chase) (h12 : w'.a = 0) :
    PostOK G h b i w s sts (w', .wait) := by
  have hL := hA.live here_not_done
  have hbn : w.cur ≠ b := fun hh => (hL.atb hh).2.2 rfl
  obtain ⟨hbP, hm1, hm2⟩ := hL.far (Or.inl hm)
  obtain ⟨hok, -⟩ := phase_ok hP hA.pre hL.big
  unfold PostOK
  simp only [h3]
  refine ⟨hP, keepFar hA hB here_not_done h1 h3 h4 h5 (Or.inr ⟨h6, hsH⟩) (h7.trans hm1) ?_
    (fun _ => hsH) (fun _ => by rw [h12]; exact Nat.zero_le _) ?_⟩
  · refine ⟨by rw [h3]; exact hL.big, fun hd => (by cases hd),
      fun hc => absurd (h10.symm.trans hc) hbn,
      fun hm' => by simp [h11] at hm', fun _ => h9.trans (hL.sput (by rw [hm]; decide)),
      fun _ hm' => by simp [h11] at hm', fun x g hx => (by rw [h6] at hx; cases hx),
      fun hm' => by simp [h11] at hm', fun hm' => by simp [h11] at hm',
      fun hm' => by simp [h11] at hm', fun _ => ⟨?_, h7.trans hm1, h8.trans hm2⟩,
      fun hm' => by simp [h11] at hm', fun hm' => by simp [h11] at hm', fun _ => ⟨h6, ?_, ?_⟩⟩
    · rw [pt, h3]; exact hbP
    · rw [rt, h3, h12]; exact (hok.route _).pos
    · rw [rt, h3, h12, h10, (hok.route _).first, hcur]
  · rw [mk_zero (by rw [hm]; decide)]; exact Nat.zero_le _

/-- **The chain event preserves the invariant.** -/
theorem tailChain (hG : NoLoops G) (h2 : TwoConnected G) (hW : WalkerFirst G h b) {w s : St V}
    {sts : Status D} (hP : PhInvT G h b w.hist)
    (hA : AgOK G h b w.hist w.id w s .here sts) (hB : AgOK G h b w.hist (oth w.id) s w sts .here)
    (hm : w.mode = .tail) (hcur : w.cur = (phs G h w.hist).s)
    (hl : Lag G h w.hist w.id w s .here sts) {g : ℕ} (hbat : w.bat = some (w.cur, g))
    (hsig : sig g ≤ w.hist.length) (hbc : w.bcode = code (w.hist.length - sig g)) :
    PostOK G h b w.id w s sts
      (BlackHoleTokensMapProto.begin G h (setBat w (if g % 2 = 1 then g + 1 else g))
        (w.hist ++ [(w.id, ((nextNew h ((phs G h w.hist).route (oth w.id))
          ((phs G h w.hist).part (oth w.id)) 0).getD 0))]) none) := by
  have hL := hA.live here_not_done
  obtain ⟨hbP, hm1, hm2⟩ := hL.far (Or.inl hm)
  obtain ⟨hok, hbU⟩ := phase_ok hP hA.pre hL.big
  simp only [pt] at hbP
  have hbo : b ∈ (phs G h w.hist).part (oth w.id) := by
    have := hbU
    rw [U_oth _ w.id, Finset.mem_union] at this
    exact this.resolve_left hbP
  have hr0 : ((phs G h w.hist).route (oth w.id)).getD 0 h = w.cur := by
    rw [(hok.route _).first, hcur]
  have hbn : w.cur ≠ b := fun hh => (hL.atb hh).2.2 rfl
  have hsafe : ∀ u ≤ 0, ((phs G h w.hist).route (oth w.id)).getD u h ≠ b := by
    intro u hu
    obtain rfl : u = 0 := by omega
    rw [hr0]; exact hbn
  rcases hj : nextNew h ((phs G h w.hist).route (oth w.id)) ((phs G h w.hist).part (oth w.id)) 0
    with _ | j
  · exact absurd hbo (part_safe hok hbU hsafe hj)
  rw [Option.getD_some]
  have hn := nextNew_isNew hj
  have hsb : ∀ g', setBat w g' = { w with bat := some (w.cur, g') } :=
    fun g' => ite_eq_left (Or.inr (by rw [hbat]; rfl))
  rw [hsb]
  have hlt := hl.lt
  have hle : w.hist.length ≤ s.hist.length + 2 := by
    rcases hl.le with hh | hh
    · exact hh
    · exact absurd hh.2 here_not_done
  obtain ⟨j', g0, e1, e2, e3, e4, e5⟩ := hl.ev
  obtain ⟨hx, rfl⟩ := Prod.mk.inj (Option.some.inj (hbat.symm.trans e3))
  obtain ⟨b1, b2, b3, b4⟩ := hA.bat _ _ hbat
  have hlen : (w.hist ++ [(w.id, j)]).length = w.hist.length + 1 := by simp
  have hy0 := (e5 w.hist.length hlt le_rfl).1
  rw [pkT_length] at hy0
  -- the first new node of the other route is the node the walker is going to
  have hfirst : ((phs G h w.hist).route (oth w.id)).getD (j + 1) h = (phs G h w.hist).y := by
    have hne : w.hist ≠ [] := by intro hh; rw [hh] at hlt; simp at hlt
    have hag := lag_agent hl (k := w.hist.length - 1) (by omega) (by omega)
    obtain ⟨H0, e, hHe⟩ : ∃ l e, w.hist = l ++ [e] :=
      ⟨w.hist.dropLast, w.hist.getLast hne, (List.dropLast_append_getLast hne).symm⟩
    have he : e.1 = w.id := by
      rw [← hag, hHe, show (H0 ++ [e]).length - 1 = H0.length by simp, evAt_snoc]
    have := hW H0 e (by rw [← hHe]; exact hP) (by rw [← hHe]; exact hL.big)
    rw [← hHe, he] at this
    exact this j hj
  refine post
    (t := { w with bat := some (w.cur, if g % 2 = 1 then g + 1 else g) })
    hG h2 hP hA hB hbP rfl hm1 hm2 (hL.sput (by rw [hm]; decide)) rfl rfl rfl
    ⟨b1, ?_, ?_, ?_⟩ (Or.inl rfl) hj hr0.symm hsafe hl.mode hl.ndone (fun hU => ?_) (by omega)
    hl.par ⟨j', e1, by rw [evAt_append _ hlt]; exact e2, hx, ?_, fun k h3 h4 => ?_⟩
  · split_ifs <;> omega
  · split_ifs <;> omega
  · change _ = (w.bcnt + 1) % 2
    split_ifs <;> omega
  · -- a third event in a row stops, so here it is the second one
    have hd : w.hist.length = s.hist.length + 1 := by
      by_contra hd
      have := chain_stops hG h2 hP hL.big hn.2 (by omega) (lag_agent hl (by omega) (by omega))
        (lag_agent hl (by omega) (by omega))
      omega
    have h1 : sig g = 1 := by omega
    have h3 : g % 2 = 1 := by unfold sig at h1; omega
    have h4 : sig (if g % 2 = 1 then g + 1 else g) = 2 := by
      rw [ite_eq_left h3]; unfold sig; omega
    refine ⟨by omega, ?_, by omega⟩
    change w.bcode = _
    rw [hbc, h1, h4]
    congr 1
  · rw [hlen]
    unfold sig at e4 ⊢
    split_ifs <;> omega
  · rcases Nat.lt_or_ge w.hist.length k with h5 | h5
    · obtain rfl : k = (w.hist ++ [(w.id, j)]).length := by omega
      refine ⟨?_, fun h6 => by omega⟩
      rw [pkT_length]
      exact ((snoc_y hG h2 hok hn.2).1.trans hfirst).trans hy0
    · rw [pkT_append _ h5]
      refine ⟨(e5 k h3 h5).1, fun _ => ?_⟩
      rcases Nat.eq_or_lt_of_le h5 with rfl | h6
      · have hj' : nextNew h ((pdT G h w.hist).ph.route (oth w.id))
            ((pdT G h w.hist).ph.part (oth w.id)) 0 = some j := hj
        rw [evAt_snoc, pkT_length, hj']
        rfl
      · rw [evAt_append _ h6]
        exact (e5 k h3 h5).2 h6

/-- **The tail preserves the invariant** (premise inside `StepTail`: `WalkerFirst`). -/
theorem stepTail (hG : NoLoops G) (h2 : TwoConnected G) : StepTail G h b := by
  intro hW
  refine stepIf_post ?_
  intro HG i w s sts hP hA hB hm
  have hid := hA.id
  subst hid
  have hf := hA.full here_not_done (Or.inl hm)
  subst hf
  have hL := hA.live here_not_done
  have hbn : w.cur ≠ b := fun hh => (hL.atb hh).2.2 rfl
  obtain ⟨hbP, hm1, hm2⟩ := hL.far (Or.inl hm)
  obtain ⟨hal, hc0⟩ := hL.tail hm
  obtain ⟨hok, hbU⟩ := phase_ok hP hA.pre hL.big
  simp only [rt, pt] at hbP hal hc0
  have hpl : plan G h w (own h s w.cur) = tailAct G h w (own h s w.cur) := by
    unfold plan; rw [hm]
  rw [hpl]
  unfold tailAct
  by_cases hlt : w.a + 1 < ((phs G h w.hist).route w.id).length
  · -- along the route
    rw [ite_eq_left hlt]
    have hyb : ((phs G h w.hist).route w.id).getD (w.a + 1) h ≠ b := by
      intro he
      rcases (hok.route w.id).sub _ hlt with h1 | h1 <;> rw [he] at h1
      · exact Finset.disjoint_left.mp hok.dEU h1 hbU
      · exact hbP h1
    have hadj : Adj G w.cur (((phs G h w.hist).route w.id).getD (w.a + 1) h) := by
      rw [hc0]; exact (hok.route _).adj _ hlt
    obtain ⟨p, h1, h3⟩ := goto_adj (t := { w with a := w.a + 1 }) rfl hadj
    unfold PostOK
    rw [h1, h3]
    change PhInvT G h b w.hist ∧ AgOK G h b w.hist _ _ _ _ _ ∧ AgOK G h b w.hist _ _ _ _ _
    refine ⟨hP, keepFar hA hB (transit_not_done p) rfl rfl rfl rfl (Or.inl rfl) hm1 ?_
      (fun hm' => by simp [hm] at hm') (fun hm' => by simp [hm] at hm') ?_⟩
    · refine ⟨hL.big, fun hd => (by cases hd), fun hc => absurd hc hyb,
        fun hm' => by simp [hm] at hm', hL.sput, hL.own, hL.batE, fun hm' => by simp [hm] at hm',
        fun hm' => by simp [hm] at hm', fun hm' => by simp [hm] at hm', fun _ => ⟨hbP, hm1, hm2⟩,
        fun _ => ⟨hlt, rfl⟩, fun hm' => by simp [hm] at hm', fun hm' => by simp [hm] at hm'⟩
    · rw [mk_zero (by rw [hm]; decide)]; exact Nat.zero_le _
  rw [ite_eq_right hlt]
  have hcur : w.cur = (phs G h w.hist).s := by
    rw [hc0, ← (hok.route w.id).last]
    congr 1; omega
  rcases hbat : w.bat with _ | ⟨x, g⟩
  · -- no batch is out
    rw [preChase_none hbat]
    have hsH : s.hist = w.hist := by
      rcases owner_sync hA with hs | hl
      · exact hs
      · obtain ⟨j, g, -, -, h1, -⟩ := hl.ev
        rw [hbat] at h1; cases h1
    exact toChase hP hA hB hm hcur hsH rfl rfl rfl rfl hbat rfl rfl rfl rfl rfl rfl
  rw [preChase_some hbat]
  have hdrop : x = w.cur → s.hist = w.hist →
      PostOK G h b w.id w s sts ({ dropBat w with mode := .chase, a := 0 }, .wait) := by
    intro hx hsH
    have hd : dropBat w = { w with bat := none } := ite_eq_left (by rw [hbat, hx]; rfl)
    rw [hd]
    exact toChase hP hA hB hm hcur hsH rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  by_cases ho : w.hist.getLast?.map Prod.fst = some w.id ∧ x = w.cur
  · rw [ite_eq_left ho]
    obtain ⟨ho, hx⟩ := ho
    obtain ⟨g', h1, hsig, hbc⟩ := hL.own ho (Or.inr (Or.inr hm))
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj (hbat.symm.trans h1))
    have hs12 : 1 ≤ sig g ∧ sig g ≤ 2 := by unfold sig; omega
    by_cases hc : oT (own h s w.cur) = w.bcode ∨ (x = h ∧ oS (own h s w.cur) = 0)
    · -- the batch is unread: the chain event
      rw [ite_eq_left hc]
      rcases owner_sync hA with hsH | hl
      · exfalso
        have hnd : ¬ IsDone sts := by
          intro hd
          have h1 := (hB.done hd).2
          have h3 := hL.big
          omega
        refine cond_lag hB.mm (hB.live hnd) hs12.1 hs12.2 (by rw [hsH]; exact hsig)
          (x := w.cur) (by rw [hsH]; exact hcur) ?_
        rw [hsH, ← hbc]
        rw [hx] at hc
        exact hc
      · exact tailChain hG h2 hW hP hA hB hm hcur hl (by rw [hbat, hx]) hsig hbc
    · -- the batch was read: pick it up
      rw [ite_eq_right hc]
      refine hdrop hx ?_
      rcases owner_sync hA with hsH | hl
      · exact hsH
      · exfalso
        obtain ⟨j, g', -, -, e3, e4, -⟩ := hl.ev
        obtain ⟨e5, rfl⟩ := Prod.mk.inj (Option.some.inj (hbat.symm.trans e3))
        have hLs := hB.live hl.ndone
        have hlt := hl.lt
        have hle : w.hist.length ≤ s.hist.length + 2 := by
          rcases hl.le with hh | hh
          · exact hh
          · exact absurd hh.2 here_not_done
        apply hc
        rcases mk_read (x := w.cur) hG h2 hB.mm hLs (phase_ok hP hB.pre hLs.big).1 hl.mode
          (hx.symm.trans e5) with h3 | ⟨-, -, h3, h4⟩
        · left
          rw [h3, hbc]
          congr 1; omega
        · exact Or.inr ⟨hx.trans h3, h4⟩
  · rw [ite_eq_right ho]
    have hno : ¬ OwnLast w.id w := by
      intro hown
      obtain ⟨g', h1, -⟩ := hL.own hown (Or.inr (Or.inr hm))
      rw [hbat] at h1
      exact ho ⟨hown, (Prod.mk.inj (Option.some.inj h1)).1.trans hcur.symm⟩
    have hsH : s.hist = w.hist := by
      rcases owner_sync hA with hsH | hl
      · exact hsH
      · exact absurd (own_of_lag hl) hno
    by_cases hx : x = w.cur
    · rw [ite_eq_left hx]
      exact hdrop hx hsH
    · -- fetch the read batch
      rw [ite_eq_right hx]
      have hcE : w.cur ∈ (phs G h w.hist).E := by rw [hcur]; exact hok.hs
      have hxE := hL.batE x g hbat
      have hI := ePath_spec (h := h) hcE (((hok.conn _ hcE).symm hok.hE).trans (hok.conn _ hxE))
      generalize ePath G h (phs G h w.hist).E w.cur x = l at hI
      have hl2 : 2 ≤ l.length := by
        by_contra hh
        have h1 : l.length - 1 = 0 := by omega
        have h3 := hI.last
        rw [h1, hI.first] at h3
        exact hx h3.symm
      change PhInvT G h b w.hist ∧ AgOK G h b w.hist _ _ _ _ _ ∧ AgOK G h b w.hist _ _ _ _ _
      refine ⟨hP, keepFar hA hB here_not_done rfl rfl rfl rfl (Or.inl rfl) hm1 ?_
        (fun _ => hsH) (fun hm' => by simp at hm') ?_⟩
      · refine ⟨hL.big, fun hd => (by cases hd), fun hc => absurd hc hbn,
          fun hm' => by simp at hm', fun _ => hL.sput (by rw [hm]; decide),
          fun h1 => absurd h1 hno, hL.batE, fun hm' => by simp at hm', fun _ => ?_,
          fun hm' => by simp at hm', fun _ => ⟨hbP, hm1, hm2⟩, fun hm' => by simp at hm',
          fun _ => ⟨hno, fun _ => ?_, fun hs => by simp at hs⟩, fun hm' => by simp at hm'⟩
        · refine ⟨hl2, hI.first.trans hcur, Nat.zero_le _, ?_, hI.first.symm, hI.adj, ?_⟩
          · change 0 + 1 + 0 ≤ l.length
            omega
          · intro y hy he
            obtain ⟨t, ht, hty⟩ := List.getElem_of_mem hy
            have h1 := hI.sub t ht
            rw [List.getD_eq_getElem _ _ ht, hty, he] at h1
            exact Finset.disjoint_left.mp hok.dEU h1 hbU
        · change w.bat.map Prod.fst = some (l.getD (l.length - 1) h)
          rw [hbat, hI.last]; rfl
      · rw [mk_zero (by rw [hm]; decide)]; exact Nat.zero_le _

end MobilityMatters.Papers.BlackHoleTokensMapStepPost

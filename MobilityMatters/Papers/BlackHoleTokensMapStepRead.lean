module

public import MobilityMatters.Papers.BlackHoleTokensMapInvDesign

@[expose] public section

/-!
# The steps where a reader adopts events (hub task 6934)

The constant-token protocol of `Papers/BlackHoleTokensMapProto.lean` and the invariant `InvD` of
`Papers/BlackHoleTokensMapInvDesign.lean` are **our own (repaired) program and invariant, not the
printed ones**; they follow [Flocchini2012PingPong] §4 (Theorem 3, PDF p. 22; the partition,
PDF p. 21) and [Dobrev2006Searching] §5 (Lemma 5.2, PDF p. 22; Algorithm 3, PDF p. 23; Algorithm 4,
PDF p. 24).  This file proves three of the nine `Step` propositions of the design (hub task 6922,
tasks 1, 2 and 4): the first action, and the stages 0 and 2 of the cautious walk.  No survey row is
booked, and `safety_inv` is not proved here: the other `Step` propositions and `WalkerFirst` remain.

**The reader.**  By `Sync` the reader is current, lagging or last.  Only a lagging reader finds a
fresh batch (`lag_of_fresh`), and at its marker node it always finds one (`fresh_of_lag`).  The
adopted history is a prefix of the global history, longer by `min 2 (missing events)`, and its phase
starts at the reader's marker node (`adopt_hist`).  So after `adopt` the reader has stopped with the
whole history, or is current, or is last (three events were missing and the owner has terminated).
Without a fresh batch the reader is not lagging when it leaves its marker node for the next one or
for the tail, so its marker position may change (`keep`).

| source | Lean | hypotheses | status |
|---|---|---|---|
| start and explored set after an event (design) | `phase_snoc` | `NoLoops G`, `TwoConnected G` | PROVED |
| no black hole before the next new step (design) | `route_safe`, `part_safe`, `walk_safe` | none on `G` | PROVED |
| when a batch is fresh (design (E)) | `lag_of_fresh`, `fresh_of_lag` | none on `G` | PROVED |
| adoption by a reader (cases of task 6922) | `adopt_hist`, `adopt_ag`, `adopt` | `NoLoops G`, `TwoConnected G` | PROVED |
| the first action | `stepStart : StepStart G h b` | `NoLoops G`, `TwoConnected G` | PROVED |
| walk, stage 0 | `stepWalk0 : StepWalk0 G h b` | `NoLoops G`, `TwoConnected G` | PROVED |
| walk, stage 2 | `stepWalk2 : StepWalk2 G h b` | `NoLoops G`, `TwoConnected G` | PROVED |

`WalkerFirst` and `b ≠ h` are not used.
-/

namespace MobilityMatters.Papers.BlackHoleTokensMapStepRead

open MobilityMatters.Graphs.AgentsRound MobilityMatters.Papers.BlackHoleModel
open MobilityMatters.Papers.BlackHoleMapLogMoves MobilityMatters.Papers.BlackHoleTokensMapPhases
open MobilityMatters.Papers.BlackHoleTokensMapProto
open MobilityMatters.Papers.BlackHoleTokensMapInvDesign
open MobilityMatters.Papers.BlackHoleRingTwoAgents (oth oth_ne oth_oth fin2_cases)

/-! ## New steps of a route -/

section Routes

variable {V : Type} {h : V}

/-- `nextNew` returns the least new step from `a` on. -/
lemma nextNew_min {r : List V} {Pt : Finset V} {a j t : ℕ} (hj : nextNew h r Pt a = some j)
    (ha : a ≤ t) (hn : IsNew h r Pt t) : j ≤ t := by
  classical
  unfold nextNew at hj
  rw [List.head?_eq_some_iff] at hj
  obtain ⟨tl, htl⟩ := hj
  have hmem : t ∈ j :: tl := by
    rw [← htl]
    simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]
    exact ⟨by have := hn.1; omega, ha, hn⟩
  have hsorted : (j :: tl).Pairwise (· < ·) := by
    rw [← htl]
    exact List.Pairwise.filter _ List.pairwise_lt_range
  rcases List.mem_cons.mp hmem with he | he
  · omega
  · exact ((List.pairwise_cons.mp hsorted).1 _ he).le

/-- If `nextNew` returns nothing, no step from `a` on is new. -/
lemma nextNew_none {r : List V} {Pt : Finset V} {a t : ℕ} (hj : nextNew h r Pt a = none)
    (ha : a ≤ t) : ¬ IsNew h r Pt t := by
  classical
  intro hn
  unfold nextNew at hj
  rw [List.head?_eq_none_iff, List.filter_eq_nil_iff] at hj
  exact hj t (List.mem_range.mpr (by have := hn.1; omega)) (by simpa using ⟨ha, hn⟩)

/-- From a checkpoint `a`, the marker position before the next new step is `a`. -/
lemma markPos_ck [Fintype V] [DecidableEq V] {r : List V} {Pt : Finset V} {a j : ℕ}
    (hck : isCk h r Pt a) (hj : nextNew h r Pt a = some j) : markPos h r Pt j = a := by
  have haj := (nextNew_isNew hj).1
  rcases Nat.lt_trichotomy (markPos h r Pt j) a with hlt | he | hgt
  · rcases hck with h0 | ⟨h1, hn⟩
    · omega
    · exact absurd hn (markPos_gap (j := j) (by omega) (by omega))
  · exact he
  · have hn := markPos_new (h := h) (r := r) (Pt := Pt) (j := j) (by omega)
    have := nextNew_min hj (by omega) hn
    have := markPos_le (h := h) r Pt j
    omega

/-- A node of the part that is not on the route up to `a` is entered by a new step from `a` on. -/
lemma first_new [Fintype V] [DecidableEq V] {r : List V} {Pt : Finset V} {a t : ℕ}
    (ht : t < r.length) (hm : r.getD t h ∈ Pt) (hs : ∀ u ≤ a, r.getD u h ≠ r.getD t h) :
    ∃ u, a ≤ u ∧ u + 1 ≤ t ∧ IsNew h r Pt u := by
  classical
  have hex : ∃ u, r.getD u h = r.getD t h := ⟨t, rfl⟩
  have hle : Nat.find hex ≤ t := Nat.find_min' hex rfl
  have hsp := Nat.find_spec hex
  have hgt : a < Nat.find hex := by
    by_contra hc
    exact hs _ (by omega) hsp
  have he : Nat.find hex - 1 + 1 = Nat.find hex := by omega
  refine ⟨Nat.find hex - 1, by omega, by omega, by omega, ?_, ?_⟩
  · rw [he, hsp]; exact hm
  · intro hx
    obtain ⟨v, hv, -, hve⟩ := (mem_take_getD (h := h)).mp hx
    rw [he, hsp] at hve
    exact Nat.find_min hex (by omega) hve

lemma seg_length (r : List V) (a j : ℕ) : (seg h r a j).length = j + 2 - a := by simp [seg]

lemma seg_getD (r : List V) {a j t : ℕ} (ht : t < j + 2 - a) :
    (seg h r a j).getD t h = r.getD (a + t) h := by
  simp [seg, List.getD_eq_getElem?_getD, List.getElem?_range ht]

end Routes

variable {V : Type} [Fintype V] [DecidableEq V] {D : ℕ} {G : PortGraph V D} {h b : V}

/-! ## The phases of prefixes -/

/-- One more event of the global history. -/
lemma snoc_prefix {H HG : List (Fin 2 × ℕ)} (hp : H <+: HG) (hlt : H.length < HG.length) :
    H ++ [evAt HG H.length] <+: HG := by
  obtain ⟨l, rfl⟩ := hp
  rcases l with _ | ⟨e, l⟩
  · simp at hlt
  · refine ⟨l, ?_⟩
    simp [evAt, List.getD_eq_getElem?_getD]

lemma pkT_prefix {H HG : List (Fin 2 × ℕ)} (hp : H <+: HG) :
    PkT G h HG H.length = pdT G h H := by
  obtain ⟨l, rfl⟩ := hp
  simp [PkT]

/-- The phase of a prefix with two unexplored nodes is well formed; `b` is unexplored. -/
lemma phase_ok {H HG : List (Fin 2 × ℕ)} (hP : PhInvT G h b HG) (hp : H <+: HG)
    (hU : 2 ≤ (phs G h H).U.card) : PDOKw G h (phs G h H) ∧ b ∈ (phs G h H).U := by
  have h0 := (hP H.length hp.length_le).1
  rw [pkT_prefix hp] at h0
  exact ⟨h0.ok hU, h0.bU⟩

/-- An event that a prefix misses is valid in the phase of the prefix. -/
lemma phase_ev {H HG : List (Fin 2 × ℕ)} (hP : PhInvT G h b HG) (hp : H <+: HG)
    (hlt : H.length < HG.length) :
    2 ≤ (phs G h H).U.card ∧ EvOK h b (phs G h H) (evAt HG H.length) := by
  have h0 := (hP H.length hp.length_le).2 hlt
  rwa [pkT_prefix hp] at h0

/-- **The start of the phase after an event** is the node of the checkpoint of the walker `i`, and
the explored set grows. -/
lemma phase_snoc (hG : NoLoops G) (h2 : TwoConnected G) {H HG : List (Fin 2 × ℕ)}
    (hP : PhInvT G h b HG) {i : Fin 2} {j a : ℕ} (hp : H ++ [(oth i, j)] <+: HG)
    (hck : isCk h ((phs G h H).route i) ((phs G h H).part i) a)
    (hj : nextNew h ((phs G h H).route i) ((phs G h H).part i) a = some j) :
    (phs G h (H ++ [(oth i, j)])).s = ((phs G h H).route i).getD a h ∧
      (phs G h H).E ⊆ (phs G h (H ++ [(oth i, j)])).E := by
  have hp0 : H <+: HG := (List.prefix_append _ _).trans hp
  have hlt : H.length < HG.length := by
    have := hp.length_le
    simp at this
    omega
  have hok := (phase_ok hP hp0 (phase_ev hP hp0 hlt).1).1
  have hnew := (nextNew_isNew hj).2
  have hsp := nextT_spec hG h2 (P := pdT G h H) hok (e := (oth i, j))
    (by simp only [oth_oth]; exact hnew)
  have hph : phs G h (H ++ [(oth i, j)]) = (nextT G h (pdT G h H) (oth i, j)).ph := by
    unfold phs; rw [pdT_snoc]
  rw [hph]
  refine ⟨?_, ?_⟩
  · rw [hsp.hs]
    simp only [nextS, oth_oth]
    exact congrArg (fun p => ((phs G h H).route i).getD p h) (markPos_ck hck hj)
  · rw [hsp.hE]
    intro x hx
    exact Finset.mem_union_left _ (Finset.mem_union_left _ hx)

/-- The nodes of a route before the next new step are not the black hole. -/
lemma route_safe {P : PD V} (hP : PDOKw G h P) (hb : b ∈ P.U) {i : Fin 2} {a t : ℕ}
    (ht : t < (P.route i).length) (hs : ∀ u ≤ a, (P.route i).getD u h ≠ b)
    (hn : ∀ u, a ≤ u → u + 1 ≤ t → ¬ IsNew h (P.route i) (P.part i) u) :
    (P.route i).getD t h ≠ b := by
  intro he
  rcases (hP.route i).sub t ht with hE | hPt
  · rw [he] at hE
    exact Finset.disjoint_left.mp hP.dEU hE hb
  · obtain ⟨u, h1, h3, h4⟩ := first_new ht hPt (fun u hu => by rw [he]; exact hs u hu)
    exact hn u h1 h3 h4

/-- After the last new step the black hole is not in the agent's part. -/
lemma part_safe {P : PD V} (hP : PDOKw G h P) (hb : b ∈ P.U) {i : Fin 2} {a : ℕ}
    (hs : ∀ u ≤ a, (P.route i).getD u h ≠ b)
    (hn : nextNew h (P.route i) (P.part i) a = none) : b ∉ P.part i := by
  intro hbP
  obtain ⟨t, ht, he⟩ := (hP.route i).cover b hbP
  exact route_safe hP hb ht hs (fun u hu _ => nextNew_none hn hu) he

/-! ## Reading the other agent's tokens -/

/-- The batch value read at `x`. -/
lemma oG_own {W : Type} [DecidableEq W] {h : W} {s : St W} {x : W}
    (hmm : ∀ x c y d, s.m1 = some (x, c) → s.m2 = some (y, d) → x ≠ y) :
    oG (own h s x) = tokAt s.bat 4 x := by
  have h1 : tokAt s.m1 3 x + tokAt s.m2 3 x ≤ 3 := by
    rcases h1 : s.m1 with _ | ⟨y, c⟩ <;> rcases h2 : s.m2 with _ | ⟨z, d⟩ <;> simp only [tokAt]
    · omega
    · split_ifs <;> omega
    · split_ifs <;> omega
    · have := hmm _ _ _ _ h1 h2
      split_ifs with h3 h4
      · exact absurd (h3.trans h4.symm) this
      all_goals omega
  unfold oG own
  split_ifs <;> omega

lemma here_not_done : ¬ IsDone (Status.here : Status D) := by rintro ⟨o, ho⟩; cases ho
lemma transit_not_done (p : Fin D) : ¬ IsDone (Status.transit p) := by rintro ⟨o, ho⟩; cases ho

/-- **A fresh batch is read only by a lagging reader.** -/
lemma lag_of_fresh {HG : List (Fin 2 × ℕ)} {o : Fin 2} {s w : St V} {st stw : Status D}
    (hB : AgOK G h b HG o s w st stw) {x : V} (hf : fresh w (own h s x)) :
    Lag G h HG o s w st stw := by
  have hne : w.rpar ≠ (s.bcnt + 1) % 2 := by
    obtain ⟨h1, h2⟩ := hf
    unfold pRead at h2
    rw [oG_own hB.mm] at h1 h2
    rcases hb : s.bat with _ | ⟨y, g⟩
    · simp [hb, tokAt] at h1
    · obtain ⟨-, -, h4, h5⟩ := hB.bat y g hb
      simp only [hb, tokAt] at h1 h2
      split_ifs at h1 h2 with hy
      · rw [Nat.min_eq_left h4, h5] at h2
        exact fun hh => h2 hh.symm
      · exact absurd rfl h1
  rcases hB.sync with hc | hl | hc
  · exact absurd hc.2 hne
  · exact hl
  · exact absurd hc.2.2.2.1 hne

/-- The data of a lagging reader `i`, with its own route. -/
lemma lag_data {HG : List (Fin 2 × ℕ)} {i : Fin 2} {s w : St V} {st stw : Status D}
    (hl : Lag G h HG (oth i) s w st stw) :
    ∃ j g, nextNew h ((phs G h w.hist).route i) ((phs G h w.hist).part i) (mk G h i w) = some j ∧
    evAt HG w.hist.length = (oth i, j) ∧
    s.bat = some (((phs G h w.hist).route i).getD (mk G h i w) h, g) ∧
    sig g = min 2 (HG.length - w.hist.length) ∧
    ∀ k, w.hist.length < k → k < HG.length →
      evAt HG k = (oth i, (nextNew h ((PkT G h HG k).ph.route i)
        ((PkT G h HG k).ph.part i) 0).getD 0) := by
  obtain ⟨j, g, h1, h2, h3, h4, h5⟩ := hl.ev
  simp only [oth_oth] at h1 h3 h5
  exact ⟨j, g, h1, h2, h3, h4, fun k hk hk' => (h5 k hk hk'.le).2 hk'⟩

/-- The values read by a lagging reader at its marker node. -/
lemma lag_read {HG : List (Fin 2 × ℕ)} {o : Fin 2} {s w : St V} {st stw : Status D}
    (hB : AgOK G h b HG o s w st stw) {x : V} {g : ℕ} (hbat : s.bat = some (x, g)) :
    oG (own h s x) = g ∧ nRead (own h s x) = sig g ∧ pRead (own h s x) = (s.bcnt + 1) % 2 := by
  obtain ⟨-, -, h4, h5⟩ := hB.bat x g hbat
  have h0 : oG (own h s x) = g := by
    rw [oG_own hB.mm, hbat]
    simp [tokAt, h4]
  exact ⟨h0, by rw [nRead, h0, sig], by rw [pRead, h0, h5]⟩

/-- **A lagging reader at its marker node finds the batch fresh.** -/
lemma fresh_of_lag {HG : List (Fin 2 × ℕ)} {i : Fin 2} {s w : St V} {st stw : Status D}
    (hB : AgOK G h b HG (oth i) s w st stw) (hl : Lag G h HG (oth i) s w st stw)
    (hcur : w.cur = ((phs G h w.hist).route i).getD (mk G h i w) h) :
    fresh w (own h s w.cur) := by
  obtain ⟨j, g, -, -, hbat, -, -⟩ := lag_data hl
  rw [← hcur] at hbat
  obtain ⟨h1, -, h3⟩ := lag_read hB hbat
  have := hB.bat _ _ hbat
  refine ⟨by omega, ?_⟩
  rw [h3, hl.par]
  omega

/-! ## The result of an action -/

/-- **The clauses after an action** of the agent `i` (state `w`, other state `s`) with result
  `r`. -/
def ResOK (G : PortGraph V D) (h b : V) (HG : List (Fin 2 × ℕ)) (i : Fin 2) (w s : St V)
    (sts : Status D) (r : St V × Action D) : Prop :=
  (w.hist = HG → r.1.hist = HG) ∧
    AgOK G h b HG i r.1 s (afterAct (net G) w.cur r.2) sts ∧
    AgOK G h b HG (oth i) s r.1 sts (afterAct (net G) w.cur r.2)

/-- **From the clauses of the two agents to the invariant of the configuration.** -/
lemma stepIf_of {A : Fin 2 → St V → Prop}
    (hA : ∀ (HG : List (Fin 2 × ℕ)) (i : Fin 2) (w s : St V) (sts : Status D),
      PhInvT G h b HG → AgOK G h b HG i w s .here sts → AgOK G h b HG (oth i) s w sts .here →
      A i w → ResOK G h b HG i w s sts (plan G h w (own h s w.cur))) : StepIf G h b A := by
  intro c i hI hst hAi
  obtain ⟨HG, hI⟩ := hI
  have hlay := BlackHoleTokensMapDiscipline.inv_step G h b c hI.lay (i, true)
  have hcur : (c.state i).cur = c.pos i := hI.lay.2.1 i hst
  have hoc : c.board (c.pos i) - own h (c.state i) (c.state i).cur =
      own h (c.state (oth i)) (c.state i).cur := by
    rw [hI.lay.1, hcur]
    rcases fin2_cases i 0 with rfl | rfl
    · have : oth (0 : Fin 2) = 1 := by decide
      rw [this]; omega
    · have : oth (0 : Fin 2) = 1 := by decide
      rw [oth_oth, this]; omega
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
  refine ⟨HG, hI.ph, ?_, hlay, fun k => ?_⟩
  · rw [hstate]
    obtain ⟨k, hk⟩ := hI.one
    by_cases hki : k = i
    · subst hki
      exact ⟨k, by rw [Function.update_self]; exact r1 hk⟩
    · exact ⟨k, by rw [Function.update_of_ne hki]; exact hk⟩
  · rw [hstate, hstat]
    rcases fin2_cases k i with rfl | rfl
    · rw [Function.update_self, Function.update_self, Function.update_of_ne (oth_ne k),
        Function.update_of_ne (oth_ne k)]
      exact r2
    · rw [oth_oth, Function.update_self, Function.update_self, Function.update_of_ne (oth_ne i),
        Function.update_of_ne (oth_ne i)]
      exact r3

/-- A move to a neighbour. -/
lemma goto_adj {t : St V} {x y : V} (hx : t.cur = x) (ha : Adj G x y) :
    ∃ p, (goto G t y).1 = { t with cur := y } ∧
      afterAct (net G) x (goto G t y).2 = .transit p := by
  subst hx
  obtain ⟨p, hp⟩ := portTo_some ha
  refine ⟨p, by simp [goto, hp], ?_⟩
  simp [goto, hp, afterAct, net, (portTo_spec hp).1]

/-- **An action without adoption**: history, batch and counters stay. -/
lemma keep {HG : List (Fin 2 × ℕ)} {i : Fin 2} {w s w' : St V} {sts st' : Status D}
    (hA : AgOK G h b HG i w s .here sts) (hB : AgOK G h b HG (oth i) s w sts .here)
    (hd : ¬ IsDone st') (hid : w'.id = w.id) (hh : w'.hist = w.hist) (hr : w'.rpar = w.rpar)
    (hb : w'.bat = w.bat) (hc : w'.bcnt = w.bcnt)
    (hmm : ∀ x c y d, w'.m1 = some (x, c) → w'.m2 = some (y, d) → x ≠ y)
    (hL : LiveOK G h b i w' st')
    (hm : w'.mode = .walk ∨ (w'.mode = .tail ∧ w.hist = HG))
    (hlag : Lag G h HG (oth i) s w sts .here → w'.mode = .walk ∧ mk G h i w' = mk G h i w)
    (hch : ¬ IsDone sts → s.mode = .chase → mk G h i w ≤ mk G h i w') :
    AgOK G h b HG i w' s st' sts ∧ AgOK G h b HG (oth i) s w' sts st' := by
  have hnr : ¬ (w'.mode = .recyc ∨ w'.mode = .chase) := by
    rcases hm with hm | ⟨hm, -⟩ <;> rw [hm] <;> simp
  refine ⟨⟨hid.trans hA.id, by rw [hh]; exact hA.pre, by rw [hr]; exact hA.rpar, hmm,
    by rw [hb, hc]; exact hA.bat, fun hh => absurd hh hd, fun _ => hL, fun _ hm' => ?_,
    fun _ hm' => absurd hm' hnr, fun _ hm' => absurd (Or.inr hm') hnr, ?_⟩,
    ⟨hB.id, hB.pre, hB.rpar, hB.mm, hB.bat, hB.done, hB.live, hB.full,
    fun h1 h3 => by rw [hh]; exact hB.both h1 h3, fun h1 h3 => ?_, ?_⟩⟩
  · rw [hh]
    rcases hm with hm | hm
    · rw [hm] at hm'; simp at hm'
    · exact hm.2
  · rcases hA.sync with hs | hs | hs
    · exact Or.inl (by rw [hc]; exact hs)
    · refine Or.inr (Or.inl ⟨by rw [hh]; exact hs.full, hs.lt, ?_, by rw [hc]; exact hs.par,
        hs.mode, hs.ndone, by rw [hb]; exact hs.ev⟩)
      rcases hs.le with hle | hle
      · exact Or.inl hle
      · exact absurd hle.2 here_not_done
    · exact absurd hs.2.1 here_not_done
  · have := hB.behind h1 h3
    rw [oth_oth] at this ⊢
    exact this.trans (hch h1 h3)
  · rcases hB.sync with hs | hs | hs
    · exact Or.inl (by rw [hh, hr]; exact hs)
    · obtain ⟨hw, hk⟩ := hlag hs
      refine Or.inr (Or.inl ⟨hs.full, by rw [hh]; exact hs.lt, by rw [hh]; exact hs.le,
        by rw [hr]; exact hs.par, Or.inr (Or.inl hw), hd, ?_⟩)
      have := hs.ev
      simp only [oth_oth, rt, pt, hh, hk] at this ⊢
      exact this
    · exact Or.inr (Or.inr ⟨by rw [hh]; exact hs.1, hs.2.1, hd, by rw [hr]; exact hs.2.2.2.1,
        by rw [hh]; exact hs.2.2.2.2⟩)

/-! ## The adoption -/

/-- **The adopted history**: one event, or two; it is a prefix of the global history, and its phase
starts at the marker node of the reader. -/
lemma adopt_hist (hG : NoLoops G) (h2 : TwoConnected G) {HG : List (Fin 2 × ℕ)}
    (hP : PhInvT G h b HG) {i : Fin 2} {w s : St V} {sts : Status D}
    (hA : AgOK G h b HG i w s .here sts) (hB : AgOK G h b HG (oth i) s w sts .here)
    (hl : Lag G h HG (oth i) s w sts .here) {t : St V} (tid : t.id = w.id)
    (thist : t.hist = w.hist) (ta : t.a = mk G h i w)
    (hcur : w.cur = ((phs G h w.hist).route i).getD (mk G h i w) h)
    (hck : isCk h ((phs G h w.hist).route i) ((phs G h w.hist).part i) (mk G h i w))
    (fp : Option (List V)) :
    ∃ H', readAdopt G h t (own h s w.cur) fp =
        begin G h { t with rpar := (s.bcnt + 1) % 2 } H' fp ∧ H' <+: HG ∧
      H'.length = w.hist.length + min 2 (HG.length - w.hist.length) ∧
      (phs G h H').s = w.cur ∧ (phs G h w.hist).E ⊆ (phs G h H').E ∧
      H'.getLast?.map Prod.fst = some (oth i) := by
  obtain ⟨j, g, hj, hev, hbat, hsig, hnext⟩ := lag_data hl
  rw [← hcur] at hbat
  obtain ⟨-, hn, hp⟩ := lag_read hB hbat
  have hlt := hl.lt
  have hp1 : w.hist ++ [(oth i, j)] <+: HG := by rw [← hev]; exact snoc_prefix hA.pre hlt
  obtain ⟨hs1, hE1⟩ := phase_snoc hG h2 hP hp1 hck hj
  have hbase : readAdopt G h t (own h s w.cur) fp =
      begin G h { t with rpar := (s.bcnt + 1) % 2 }
        (if sig g = 2 then (w.hist ++ [(oth i, j)]) ++ [(oth i,
          (nextNew h ((phs G h (w.hist ++ [(oth i, j)])).route i)
            ((phs G h (w.hist ++ [(oth i, j)])).part i) 0).getD 0)]
        else w.hist ++ [(oth i, j)]) fp := by
    unfold readAdopt
    dsimp only
    rw [tid, hA.id, thist, ta, hj, hp, hn, Option.getD_some]
  by_cases h2c : w.hist.length + 1 < HG.length
  · have hs2 : sig g = 2 := by omega
    rw [ite_eq_left hs2] at hbase
    have hlen1 : (w.hist ++ [(oth i, j)]).length = w.hist.length + 1 := by simp
    have he2 := hnext (w.hist.length + 1) (by omega) h2c
    rw [← hlen1, pkT_prefix hp1] at he2
    have hp2 := snoc_prefix hp1 (by omega)
    have hev2 := (phase_ev hP hp1 (by omega)).2.new
    rw [he2] at hp2 hev2
    simp only [oth_oth] at hev2
    obtain ⟨j2, hj2⟩ : ∃ j2, nextNew h ((phs G h (w.hist ++ [(oth i, j)])).route i)
        ((phs G h (w.hist ++ [(oth i, j)])).part i) 0 = some j2 := by
      rcases hx : nextNew h ((phs G h (w.hist ++ [(oth i, j)])).route i)
        ((phs G h (w.hist ++ [(oth i, j)])).part i) 0 with _ | j2
      · exact absurd hev2 (nextNew_none hx (Nat.zero_le _))
      · exact ⟨j2, rfl⟩
    have hj2' : nextNew h ((pdT G h (w.hist ++ [(oth i, j)])).ph.route i)
        ((pdT G h (w.hist ++ [(oth i, j)])).ph.part i) 0 = some j2 := hj2
    rw [hj2', Option.getD_some] at hp2
    rw [hj2, Option.getD_some] at hbase
    obtain ⟨hs3, hE3⟩ := phase_snoc hG h2 hP hp2 (Or.inl rfl) hj2
    have hok := (phase_ok hP hp1 (phase_ev hP hp1 (by omega)).1).1
    refine ⟨_, hbase, hp2, by simp; omega, ?_, hE1.trans hE3, by simp⟩
    rw [hs3, (hok.route i).first, hs1, hcur]
  · have hs2 : ¬ sig g = 2 := by omega
    rw [ite_eq_right hs2] at hbase
    exact ⟨_, hbase, hp1, by simp; omega, by rw [hs1, hcur], hE1, by simp⟩

/-- **The clauses that do not concern the mode, after an adoption**: the reader becomes current,
or last. -/
lemma adopt_ag {HG H' : List (Fin 2 × ℕ)} (hP : PhInvT G h b HG) {i : Fin 2} {w s w' : St V}
    {sts st' : Status D}
    (hA : AgOK G h b HG i w s .here sts) (hB : AgOK G h b HG (oth i) s w sts .here)
    (hl : Lag G h HG (oth i) s w sts .here) (hpre : H' <+: HG)
    (hlen : H'.length = w.hist.length + min 2 (HG.length - w.hist.length))
    (hid : w'.id = w.id) (hh : w'.hist = H') (hr : w'.rpar = (s.bcnt + 1) % 2)
    (hb : w'.bat = w.bat) (hc : w'.bcnt = w.bcnt)
    (hmm : ∀ x c y d, w'.m1 = some (x, c) → w'.m2 = some (y, d) → x ≠ y)
    (hdone : IsDone st' → (phs G h H').U.card ≤ 1)
    (hL : ¬ IsDone st' → LiveOK G h b i w' st' ∧ (w'.mode = .walk ∨ w'.mode = .fetch)) :
    AgOK G h b HG i w' s st' sts ∧ AgOK G h b HG (oth i) s w' sts st' := by
  have hlt := hl.lt
  have hwne : w.hist ≠ HG := fun hh => by rw [hh] at hlt; omega
  have hfull : IsDone st' → H' = HG := by
    intro hd
    by_contra hne
    have : H'.length < HG.length :=
      lt_of_le_of_ne hpre.length_le (fun hh => hne (hpre.eq_of_length hh))
    have := (phase_ev hP hpre this).1
    have := hdone hd
    omega
  have hmode : ¬ IsDone st' → ¬ (w'.mode = .tail ∨ w'.mode = .recyc ∨ w'.mode = .chase) := by
    intro hd
    rcases (hL hd).2 with hm | hm <;> rw [hm] <;> simp
  have hvac : ¬ IsDone sts → ¬ (s.mode = .recyc ∨ s.mode = .chase) :=
    fun hd hm => hwne (hB.both hd hm)
  refine ⟨⟨hid.trans hA.id, by rw [hh]; exact hpre, by rw [hr]; omega, hmm,
    by rw [hb, hc]; exact hA.bat, fun hd => ?_, fun hd => (hL hd).1,
    fun hd hm => absurd hm (hmode hd), fun hd hm => absurd (Or.inr hm) (hmode hd),
    fun hd hm => absurd (Or.inr (Or.inr hm)) (hmode hd), ?_⟩,
    ⟨hB.id, hB.pre, hB.rpar, hB.mm, hB.bat, hB.done, hB.live, hB.full,
    fun hd hm => absurd hm (hvac hd), fun hd hm => absurd (Or.inr hm) (hvac hd), ?_⟩⟩
  · have := hfull hd
    refine ⟨by rw [hh, this], ?_⟩
    rw [← this]; exact hdone hd
  · rcases hA.sync with hs | hs | hs
    · exact Or.inl (by rw [hc]; exact hs)
    · exact absurd hs.full hwne
    · exact absurd hs.2.1 here_not_done
  · by_cases he : H' = HG
    · exact Or.inl ⟨hh.trans he, hr⟩
    · have h1 : H'.length < HG.length :=
        lt_of_le_of_ne hpre.length_le (fun hh => he (hpre.eq_of_length hh))
      rcases hl.le with hle | ⟨hle, hd⟩
      · omega
      · refine Or.inr (Or.inr ⟨by rw [hh]; omega, hd, fun hx => he (hfull hx), hr, ?_⟩)
        obtain ⟨j, g, -, -, -, -, hnext⟩ := lag_data hl
        rw [hh, hnext H'.length (by omega) h1]

/-- **The adoption of events by the reader `i`** at its marker node.  A reader that is CURRENT or
  LAST
sees no fresh batch (`lag_of_fresh`), so the reader is LAGGING; it adopts one event or two, and then
stops, or is CURRENT, or is LAST (three missing events, the owner has terminated).  `t` is the state
that reads; `fp` is the way to marker `#2`, if it is out. -/
theorem adopt (hG : NoLoops G) (h2 : TwoConnected G) {HG : List (Fin 2 × ℕ)}
    (hP : PhInvT G h b HG) {i : Fin 2} {w s : St V} {sts : Status D}
    (hA : AgOK G h b HG i w s .here sts) (hB : AgOK G h b HG (oth i) s w sts .here)
    (hf : fresh w (own h s w.cur)) {t : St V} (tid : t.id = w.id)
    (thist : t.hist = w.hist) (tbat : t.bat = w.bat) (tbcnt : t.bcnt = w.bcnt)
    (tcur : t.cur = w.cur) (tm1 : t.m1.map Prod.fst = some t.cur) (tsp : t.sput = true)
    (ta : t.a = mk G h i w)
    (hcur : w.cur = ((phs G h w.hist).route i).getD (mk G h i w) h)
    (hck : isCk h ((phs G h w.hist).route i) ((phs G h w.hist).part i) (mk G h i w))
    {fp : Option (List V)}
    (hfp : (fp = none ∧ t.m2 = none) ∨
      ∃ j, nextNew h ((phs G h w.hist).route i) ((phs G h w.hist).part i) (mk G h i w) = some j ∧
        fp = some (seg h ((phs G h w.hist).route i) (mk G h i w) j) ∧
        t.m2.map Prod.fst = some (((phs G h w.hist).route i).getD (j + 1) h) ∧
        ((phs G h w.hist).route i).getD (j + 1) h ≠ b) :
    ResOK G h b HG i w s sts (readAdopt G h t (own h s w.cur) fp) := by
  have hl := lag_of_fresh hB hf
  have hlt := hl.lt
  have hwne : w.hist ≠ HG := fun hh => by rw [hh] at hlt; omega
  have hLw := hA.live here_not_done
  have hbn : w.cur ≠ b := fun hh => (hLw.atb hh).2.2 rfl
  obtain ⟨H', hrd, hpre, hlen, hs', hE', hlast⟩ :=
    adopt_hist hG h2 hP hA hB hl tid thist ta hcur hck fp
  rw [hrd]
  refine ⟨fun hh => absurd hh hwne, ?_⟩
  have hown : ∀ x : St V, x.hist = H' → ¬ OwnLast i x := by
    intro x hx ho
    rw [OwnLast, hx, hlast] at ho
    exact oth_ne i (Option.some.inj ho)
  have hevb := (phase_ev hP hA.pre hlt)
  have hokw := (phase_ok hP hA.pre hevb.1).1
  unfold BlackHoleTokensMapProto.begin
  by_cases hU : (phs G h H').U.card ≤ 1
  · rw [ite_eq_left hU]
    -- the reader stops
    refine adopt_ag hP hA hB hl hpre hlen tid rfl rfl tbat tbcnt ?_ (fun _ => hU)
      (fun hd => absurd ⟨_, rfl⟩ hd)
    intro x c y d h1 h3
    change t.m1 = _ at h1
    change t.m2 = _ at h3
    rcases hfp with ⟨-, h4⟩ | ⟨j, hj, -, h4, -⟩
    · rw [h4] at h3; cases h3
    · rw [h1] at tm1
      rw [h3] at h4
      simp only [Option.map_some, Option.some.injEq] at tm1 h4
      have hn := (nextNew_isNew hj)
      rw [tm1, h4, tcur, hcur]
      intro he
      exact hn.2.2.2 ((mem_take_getD (h := h)).mpr ⟨_, hn.1, by have := hn.2.1; omega, he⟩)
  · rw [ite_eq_right hU]
    have hU2 : 2 ≤ (phs G h H').U.card := by omega
    obtain ⟨hok', -⟩ := phase_ok hP hpre hU2
    have hsm : ∀ c, setM1 { t with rpar := (s.bcnt + 1) % 2, hist := H' } c =
        { t with rpar := (s.bcnt + 1) % 2, hist := H', m1 := some (t.cur, c) } := by
      intro c
      exact ite_eq_left (Or.inr tm1)
    have hr0 : ((phs G h H').route i).getD 0 h = w.cur := by rw [(hok'.route i).first, hs']
    have hbE : ∀ x g, w.bat = some (x, g) → x ∈ (phs G h H').E :=
      fun x g hx => hE' (hLw.batE x g hx)
    rcases hfp with ⟨rfl, hm2⟩ | ⟨j, hj, rfl, hm2, hyb⟩
    · -- marker `#2` is not out: a new walk
      dsimp only
      rw [hsm]
      refine adopt_ag hP hA hB hl hpre hlen tid rfl rfl tbat tbcnt ?_
        (fun hd => absurd hd here_not_done) (fun _ => ⟨?_, Or.inl rfl⟩)
      · intro x c y d _ h3
        change t.m2 = _ at h3
        rw [hm2] at h3; cases h3
      · refine ⟨hU2, fun hd => (by cases hd), fun hc => absurd (tcur.symm.trans hc) hbn,
          fun hm => (by cases hm), fun _ => tsp, fun ho => absurd ho (hown _ rfl),
          fun x g hx => hbE x g (tbat.symm.trans hx), fun _ => ?_, fun hm => by simp at hm,
          fun hm => by simp at hm, fun hm => by simp at hm, fun hm => by simp at hm,
          fun hm => by simp at hm, fun hm => by simp at hm⟩
        refine ⟨Nat.zero_le _, (hok'.route i).pos, Or.inl rfl, ?_, fun hs => absurd rfl hs, ?_,
          fun _ => ⟨hm2, ?_, fun _ => rfl, fun j _ => Nat.zero_le _⟩, fun hs => by simp at hs,
          fun hs => by simp at hs, fun hs => by simp at hs⟩
        · simp only [mk, rt, reduceIte]
          rw [ite_eq_right (by decide), hr0, tcur]
        · intro u hu
          simp only [mk, reduceIte] at hu
          rw [ite_eq_right (by decide)] at hu
          obtain rfl : u = 0 := by omega
          simp only [rt]
          rw [hr0]; exact hbn
        · simp only [rt]
          rw [hr0, tcur]
    · -- marker `#2` is out: the detour
      have hn := nextNew_isNew hj
      have hjl := hn.2.1
      have hseg : ∀ u, u < j + 2 - mk G h i w →
          (seg h ((phs G h w.hist).route i) (mk G h i w) j).getD u h =
            ((phs G h w.hist).route i).getD (mk G h i w + u) h := fun u hu => seg_getD _ hu
      have hlast' : (seg h ((phs G h w.hist).route i) (mk G h i w) j).getD
          ((seg h ((phs G h w.hist).route i) (mk G h i w) j).length - 1) h =
            ((phs G h w.hist).route i).getD (j + 1) h := by
        rw [seg_length, hseg _ (by omega)]
        congr 1; omega
      have hyne : ((phs G h w.hist).route i).getD (j + 1) h ≠ w.cur := by
        rw [hcur]
        intro he
        exact hn.2.2.2 ((mem_take_getD (h := h)).mpr ⟨_, hn.1, by omega, he.symm⟩)
      have hsafe : ∀ u ≤ j, ((phs G h w.hist).route i).getD u h ≠ b := by
        obtain ⟨j', g, hj', hev, -⟩ := lag_data hl
        have hjj : j' = j := Option.some.inj (hj'.symm.trans hj)
        subst hjj
        have := hevb.2.safe
        rw [hev] at this
        simpa only [oth_oth] using this
      dsimp only
      rw [hsm]
      refine adopt_ag hP hA hB hl hpre hlen tid rfl rfl tbat tbcnt ?_
        (fun hd => absurd hd here_not_done) (fun _ => ⟨?_, Or.inr rfl⟩)
      · intro x c y d h1 h3
        change t.m2 = _ at h3
        simp only [Option.some.injEq, Prod.mk.injEq] at h1
        rw [h3] at hm2
        simp only [Option.map_some, Option.some.injEq] at hm2
        rw [← h1.1, hm2, tcur]
        exact hyne.symm
      · refine ⟨hU2, fun hd => (by cases hd), fun hc => absurd (tcur.symm.trans hc) hbn,
          fun hm => (by cases hm), fun _ => tsp, fun ho => absurd ho (hown _ rfl),
          fun x g hx => hbE x g (tbat.symm.trans hx), fun hm => by simp at hm, fun _ => ?_,
          fun _ => ⟨?_, fun _ => ⟨?_, ?_⟩, fun hs => by simp at hs⟩, fun hm => by simp at hm,
          fun hm => by simp at hm, fun hm => by simp at hm, fun hm => by simp at hm⟩
        · refine ⟨?_, ?_, Nat.zero_le _, ?_, ?_, ?_, ?_⟩
          · simp only [seg_length]; omega
          · simp only
            rw [hseg 0 (by omega), Nat.add_zero, ← hcur, hs']
          · simp only [seg_length]; omega
          · simp only
            rw [hseg 0 (by omega), Nat.add_zero, ← hcur, tcur]
          · intro u hu
            simp only [seg_length] at hu ⊢
            rw [hseg u (by omega), hseg (u + 1) (by omega)]
            exact (hokw.route i).adj (mk G h i w + u) (by omega)
          · intro x hx
            simp only [seg, List.mem_map, List.mem_range] at hx
            obtain ⟨u, hu, rfl⟩ := hx
            by_cases hju : mk G h i w + u = j + 1
            · rw [hju]; exact hyb
            · exact hsafe _ (by omega)
        · simp only
          rw [hs', tcur]
        · simp only
          rw [hlast', hm2]
        · simp only
          rw [hlast', hs']; exact hyne

/-! ## The three steps -/

/-- **The first action preserves the invariant.** -/
theorem stepStart (hG : NoLoops G) (h2 : TwoConnected G) : StepStart G h b := by
  refine stepIf_of ?_
  intro HG i w s sts hP hA hB hm
  have hL := hA.live here_not_done
  have hS := hL.start hm
  have hbn : w.cur ≠ b := fun hh => (hL.atb hh).2.2 rfl
  have hmk : mk G h i w = 0 := by simp [mk, hm]
  obtain ⟨hok, -⟩ := phase_ok hP hA.pre hL.big
  have hs0 : (phs G h w.hist).s = h := by
    rw [hS.hist]; exact (pd0_spec hG h2 (h := h)).hs
  have hr0 : ((phs G h w.hist).route i).getD 0 h = h := by rw [(hok.route i).first, hs0]
  have hcur : w.cur = ((phs G h w.hist).route i).getD (mk G h i w) h := by
    rw [hmk, hr0, hS.cur]
  have ht : setM1 (putS h w) (code 0) = { w with sput := true, m1 := some (w.cur, code 0) } := by
    rw [putS, ite_eq_left hS.cur, setM1, ite_eq_left (Or.inl hS.m1)]
  have hpl : plan G h w (own h s w.cur) = startAct G h w (own h s w.cur) := by
    unfold plan; rw [hm]
  rw [hpl]
  unfold startAct
  rw [ht]
  split_ifs with hf
  · exact adopt hG h2 hP hA hB hf
      (t := { w with sput := true, m1 := some (w.cur, code 0) }) rfl rfl rfl rfl rfl rfl rfl
      (hS.a.trans hmk.symm) hcur (by rw [hmk]; exact Or.inl rfl) (Or.inl ⟨rfl, hS.m2⟩)
  · refine ⟨fun hh => hh, keep hA hB here_not_done rfl rfl rfl rfl rfl ?_ ?_ (Or.inl rfl)
      (fun hl => absurd (fresh_of_lag hB hl hcur) hf) (fun _ _ => by rw [hmk]; exact Nat.zero_le _)⟩
    · intro x c y d _ h3
      change w.m2 = _ at h3
      rw [hS.m2] at h3; cases h3
    · refine ⟨hL.big, fun hd => (by cases hd), fun hc => absurd hc hbn, fun hm => (by cases hm),
        fun _ => rfl, fun ho => ?_, hL.batE, fun _ => ?_, fun hm => by simp at hm,
        fun hm => by simp at hm, fun hm => by simp at hm, fun hm => by simp at hm,
        fun hm => by simp at hm, fun hm => by simp at hm⟩
      · simp [OwnLast, hS.hist] at ho
      · refine ⟨Nat.zero_le _, (hok.route i).pos, Or.inl rfl, ?_, fun hs => absurd rfl hs, ?_,
          fun _ => ⟨hS.m2, ?_, fun _ => rfl, fun j _ => Nat.zero_le _⟩, fun hs => by simp at hs,
          fun hs => by simp at hs, fun hs => by simp at hs⟩
        · simp only [mk, rt, reduceIte]
          rw [ite_eq_right (by decide), hr0, hS.cur, hS.hist]; rfl
        · intro u hu
          simp only [mk, reduceIte] at hu
          rw [ite_eq_right (by decide)] at hu
          obtain rfl : u = 0 := by omega
          simp only [rt]
          rw [hr0, ← hS.cur]; exact hbn
        · simp only [rt]
          rw [hr0, hS.cur]

/-- The nodes of the walker's route up to its next new step are not the black hole. -/
lemma walk_safe {HG : List (Fin 2 × ℕ)} (hP : PhInvT G h b HG) {i : Fin 2} {w : St V}
    (hpre : w.hist <+: HG) (hU : 2 ≤ (phs G h w.hist).U.card) {a : ℕ}
    (hs : ∀ u ≤ a, ((phs G h w.hist).route i).getD u h ≠ b) {j : ℕ}
    (hj : nextNew h ((phs G h w.hist).route i) ((phs G h w.hist).part i) a = some j) :
    ∀ u ≤ j, ((phs G h w.hist).route i).getD u h ≠ b := by
  intro u hu
  obtain ⟨hok, hb⟩ := phase_ok hP hpre hU
  refine route_safe hok hb (by have := (nextNew_isNew hj).2.1; omega) hs (fun v hv hv' hn => ?_)
  have := nextNew_min hj hv hn
  omega

/-- The cautious walk when no new step is left. -/
lemma walkAct_none {w : St V} {i : Fin 2} (hid : w.id = i) {oc : ℕ}
    (hj : nextNew h ((phs G h w.hist).route i) ((phs G h w.hist).part i) w.a = none) :
    walkAct G h w oc = if fresh w oc then readAdopt G h w oc none
      else ({ dropM1 w with mode := .tail }, .wait) := by
  subst hid
  unfold walkAct
  simp only [hj]

/-- The cautious walk in stage 0. -/
lemma walkAct_zero {w : St V} {i : Fin 2} (hid : w.id = i) (hst : w.stg = 0) {oc j : ℕ}
    (hj : nextNew h ((phs G h w.hist).route i) ((phs G h w.hist).part i) w.a = some j) :
    walkAct G h w oc = if w.off = 0 ∧ fresh w oc then readAdopt G h w oc none
      else if w.a + w.off < j then
        goto G { w with off := w.off + 1 } (((phs G h w.hist).route i).getD (w.a + w.off + 1) h)
      else goto G { w with stg := 1 } (((phs G h w.hist).route i).getD (j + 1) h) := by
  subst hid
  unfold walkAct
  simp only [hj]
  exact ite_eq_left hst

/-- The cautious walk in stage 2. -/
lemma walkAct_two {w : St V} {i : Fin 2} (hid : w.id = i) (hst : w.stg = 2) {oc j : ℕ}
    (hj : nextNew h ((phs G h w.hist).route i) ((phs G h w.hist).part i) w.a = some j) :
    walkAct G h w oc = if 0 < w.off then
        goto G { w with off := w.off - 1 } (((phs G h w.hist).route i).getD (w.a + w.off - 1) h)
      else if fresh w oc then readAdopt G h w oc (some (seg h ((phs G h w.hist).route i) w.a j))
      else if w.a = j then
        goto G { promote (dropM1 w) with a := j + 1, stg := 0, off := 0 }
          (((phs G h w.hist).route i).getD (j + 1) h)
      else goto G { promote (dropM1 w) with stg := 3, off := 1 }
        (((phs G h w.hist).route i).getD (w.a + 1) h) := by
  subst hid
  unfold walkAct
  simp only [hj]
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left hst]

/-- **Walk, stage 0, preserves the invariant.** -/
theorem stepWalk0 (hG : NoLoops G) (h2 : TwoConnected G) : StepWalk0 G h b := by
  refine stepIf_of ?_
  rintro HG i w s sts hP hA hB ⟨hm, hst⟩
  have hL := hA.live here_not_done
  have hW := hL.walk hm
  have hbn : w.cur ≠ b := fun hh => (hL.atb hh).2.2 rfl
  have hmk : mk G h i w = w.a := by simp [mk, hm, hst]
  obtain ⟨hok, hbU⟩ := phase_ok hP hA.pre hL.big
  obtain ⟨hm2, hc0, hoff, hle⟩ := hW.s0 hst
  have hsafe := hW.safe
  have hm1 := hW.m1
  have hck := hW.ck
  have halen := hW.alen
  rw [hmk] at hsafe hm1
  simp only [rt, pt, nxt] at hsafe hm1 hck halen hc0 hoff hle
  have hpl : plan G h w (own h s w.cur) = walkAct G h w (own h s w.cur) := by
    unfold plan; rw [hm]
  rw [hpl]
  rcases hj : nextNew h ((phs G h w.hist).route i) ((phs G h w.hist).part i) w.a with _ | j
  · -- no new step is left: the tail
    rw [walkAct_none hA.id hj]
    have ho := hoff hj
    rw [ho, Nat.add_zero] at hc0
    have hcur : w.cur = ((phs G h w.hist).route i).getD (mk G h i w) h := by rw [hmk, hc0]
    have hnl : ¬ Lag G h HG (oth i) s w sts .here := by
      intro hl
      obtain ⟨j, g, hj', -⟩ := lag_data hl
      rw [hmk, hj] at hj'; cases hj'
    have hbP := part_safe hok hbU hsafe hj
    rw [ite_eq_right (fun hf => hnl (lag_of_fresh hB hf))]
    have hfull : w.hist = HG := by
      rcases hB.sync with hs | hs | hs
      · exact hs.1
      · exact absurd hs hnl
      · have hev := (phase_ev hP hA.pre (by omega)).2.bpart
        rw [hs.2.2.2.2, oth_oth] at hev
        exact absurd hev hbP
    have hd1 : dropM1 w = { w with m1 := none } := by
      rw [dropM1, ite_eq_left (by rw [hm1, hc0]; rfl)]
    rw [hd1]
    refine ⟨fun hh => hh, keep hA hB here_not_done rfl rfl rfl rfl rfl ?_ ?_
      (Or.inr ⟨rfl, hfull⟩) (fun hl => absurd hl hnl) (fun hd hc => ?_)⟩
    · intro x c y d h1; cases h1
    · refine ⟨hL.big, fun hd => (by cases hd), fun hc => absurd hc hbn, fun hm => (by cases hm),
        fun _ => hL.sput (by rw [hm]; decide), fun ho _ => hL.own ho (Or.inl hm), hL.batE,
        fun hm => by simp at hm, fun hm => by simp at hm, fun hm => by simp at hm,
        fun _ => ⟨hbP, rfl, hm2⟩, fun _ => ⟨halen, hc0⟩, fun hm => by simp at hm,
        fun hm => by simp at hm⟩
    · -- the other agent does not chase: `b` would be in no part
      exfalso
      have hsf := hB.full hd (Or.inr (Or.inr hc))
      have hfar := ((hB.live hd).far (Or.inr (Or.inr hc))).1
      simp only [pt] at hfar
      rw [hsf, ← hfull] at hfar
      rw [U_oth _ i, Finset.mem_union] at hbU
      exact hbU.elim hbP hfar
  · rw [walkAct_zero hA.id hst hj]
    have hn := nextNew_isNew hj
    have hjl := hn.2.1
    have hle' := hle j hj
    have hsj := walk_safe hP hA.pre hL.big hsafe hj
    split_ifs with hf hlt
    · -- adoption
      obtain ⟨ho, hf⟩ := hf
      rw [ho, Nat.add_zero] at hc0
      exact adopt hG h2 hP hA hB hf rfl rfl rfl rfl rfl
        (by rw [hm1, hc0]; rfl) (hL.sput (by rw [hm]; decide)) hmk.symm (by rw [hmk, hc0])
        (by rw [hmk]; exact hck) (Or.inl ⟨rfl, hm2⟩)
    · -- towards the next new node
      have hadj : Adj G w.cur (((phs G h w.hist).route i).getD (w.a + w.off + 1) h) := by
        rw [hc0]; exact (hok.route i).adj _ (by omega)
      obtain ⟨p, h1, h3⟩ := goto_adj (t := { w with off := w.off + 1 }) rfl hadj
      unfold ResOK
      rw [h1, h3]
      have hmk' : ∀ (o : ℕ) (y : V), mk G h i { w with off := o, cur := y } = w.a := by
        intro o y; simp [mk, hm, hst]
      refine ⟨fun hh => hh, keep hA hB (transit_not_done p) rfl rfl rfl rfl rfl hA.mm ?_
        (Or.inl hm) (fun _ => ⟨hm, (hmk' _ _).trans hmk.symm⟩)
        (fun _ _ => (hmk.trans (hmk' _ _).symm).le)⟩
      refine ⟨hL.big, fun hd => (by cases hd), fun hc => absurd hc (hsj _ (by omega)),
        fun hm' => by simp [hm] at hm', hL.sput, hL.own, hL.batE, fun _ => ?_,
        fun hm' => by simp [hm] at hm', fun hm' => by simp [hm] at hm',
        fun hm' => by simp [hm] at hm', fun hm' => by simp [hm] at hm',
        fun hm' => by simp [hm] at hm', fun hm' => by simp [hm] at hm'⟩
      refine ⟨hW.stg, hW.alen, hW.ck, by rw [hmk']; exact hm1, fun hs => absurd hst hs,
        by rw [hmk']; exact hsafe, fun _ => ⟨hm2, rfl, fun hx => ?_, fun j' hj' => ?_⟩,
        fun hs => by simp [hst] at hs, fun hs => by simp [hst] at hs, fun hs => by simp [hst] at hs⟩
      · exact absurd (hj.symm.trans hx) (by simp)
      · have : j = j' := Option.some.inj (hj.symm.trans hj')
        subst this
        change w.a + (w.off + 1) ≤ j
        omega
    · -- into the next new node
      have haj : w.a + w.off = j := by omega
      have hadj : Adj G w.cur (((phs G h w.hist).route i).getD (j + 1) h) := by
        rw [hc0, haj]; exact (hok.route i).adj _ (by omega)
      obtain ⟨p, h1, h3⟩ := goto_adj (t := { w with stg := 1 }) rfl hadj
      unfold ResOK
      rw [h1, h3]
      have hmk' : ∀ (y : V), mk G h i { w with stg := 1, cur := y } = w.a := by
        intro y; simp [mk, hm]
      refine ⟨fun hh => hh, keep hA hB (transit_not_done p) rfl rfl rfl rfl rfl hA.mm ?_
        (Or.inl hm) (fun _ => ⟨hm, (hmk' _).trans hmk.symm⟩)
        (fun _ _ => (hmk.trans (hmk' _).symm).le)⟩
      refine ⟨hL.big, fun hd => (by cases hd), fun _ => ⟨hm, rfl, by simp⟩,
        fun hm' => by simp [hm] at hm', hL.sput, hL.own, hL.batE, fun _ => ?_,
        fun hm' => by simp [hm] at hm', fun hm' => by simp [hm] at hm',
        fun hm' => by simp [hm] at hm', fun hm' => by simp [hm] at hm',
        fun hm' => by simp [hm] at hm', fun hm' => by simp [hm] at hm'⟩
      refine ⟨by simp, hW.alen, hW.ck, by rw [hmk']; exact hm1, fun _ => ⟨j, hj⟩,
        by rw [hmk']; exact hsafe, fun hs => by simp at hs, fun _ j' hj' => ⟨hm2, ?_⟩,
        fun hs => by simp at hs, fun hs => by simp at hs⟩
      have : j = j' := Option.some.inj (hj.symm.trans hj')
      subst this
      rfl

/-- **Walk, stage 2, preserves the invariant.** -/
theorem stepWalk2 (hG : NoLoops G) (h2 : TwoConnected G) : StepWalk2 G h b := by
  refine stepIf_of ?_
  rintro HG i w s sts hP hA hB ⟨hm, hst⟩
  have hL := hA.live here_not_done
  have hW := hL.walk hm
  have hmk : mk G h i w = w.a := by simp [mk, hm, hst]
  obtain ⟨hok, hbU⟩ := phase_ok hP hA.pre hL.big
  obtain ⟨j, hj⟩ := hW.ex (by omega)
  obtain ⟨hm2, hyb, hle, hc0⟩ := hW.s2 hst j hj
  have hsafe := hW.safe
  have hm1 := hW.m1
  have hck := hW.ck
  rw [hmk] at hsafe hm1
  simp only [rt, pt, nxt] at hsafe hm1 hck hc0 hj hm2 hyb
  have hn := nextNew_isNew hj
  have hjl := hn.2.1
  have hsj := walk_safe hP hA.pre hL.big hsafe hj
  have hpl : plan G h w (own h s w.cur) = walkAct G h w (own h s w.cur) := by
    unfold plan; rw [hm]
  rw [hpl]
  rw [walkAct_two hA.id hst hj]
  by_cases hoff : 0 < w.off
  · -- on the way back to marker `#1`
    rw [ite_eq_left hoff]
    have hadj : Adj G w.cur (((phs G h w.hist).route i).getD (w.a + w.off - 1) h) := by
      rw [hc0]
      have := (hok.route i).adj (w.a + w.off - 1) (by omega)
      rw [show w.a + w.off - 1 + 1 = w.a + w.off by omega] at this
      exact adj_symm this
    obtain ⟨p, h1, h3⟩ := goto_adj (t := { w with off := w.off - 1 }) rfl hadj
    unfold ResOK
    rw [h1, h3]
    have hmk' : ∀ (o : ℕ) (y : V), mk G h i { w with off := o, cur := y } = w.a := by
      intro o y; simp [mk, hm, hst]
    refine ⟨fun hh => hh, keep hA hB (transit_not_done p) rfl rfl rfl rfl rfl hA.mm ?_
      (Or.inl hm) (fun _ => ⟨hm, (hmk' _ _).trans hmk.symm⟩)
        (fun _ _ => (hmk.trans (hmk' _ _).symm).le)⟩
    refine ⟨hL.big, fun hd => (by cases hd), fun hc => absurd hc (hsj _ (by omega)),
      fun hm' => by simp [hm] at hm', hL.sput, hL.own, hL.batE, fun _ => ?_,
      fun hm' => by simp [hm] at hm', fun hm' => by simp [hm] at hm',
      fun hm' => by simp [hm] at hm', fun hm' => by simp [hm] at hm',
      fun hm' => by simp [hm] at hm', fun hm' => by simp [hm] at hm'⟩
    refine ⟨hW.stg, hW.alen, hW.ck, by rw [hmk']; exact hm1, fun _ => ⟨j, hj⟩,
      by rw [hmk']; exact hsafe, fun hs => by simp [hst] at hs, fun hs => by simp [hst] at hs,
      fun _ j' hj' => ?_, fun hs => by simp [hst] at hs⟩
    have : j = j' := Option.some.inj (hj.symm.trans hj')
    subst this
    refine ⟨hm2, hyb, ?_, ?_⟩
    · change w.a + (w.off - 1) ≤ j
      omega
    · change _ = ((phs G h w.hist).route i).getD (w.a + (w.off - 1)) h
      rw [show w.a + (w.off - 1) = w.a + w.off - 1 by omega]
  · rw [ite_eq_right hoff]
    have ho : w.off = 0 := by omega
    rw [ho, Nat.add_zero] at hc0
    have hcur : w.cur = ((phs G h w.hist).route i).getD (mk G h i w) h := by rw [hmk, hc0]
    by_cases hf : fresh w (own h s w.cur)
    · -- adoption with marker `#2` out
      rw [ite_eq_left hf, ← hmk]
      refine adopt hG h2 hP hA hB hf rfl rfl rfl rfl rfl
        (by rw [hm1, hc0]; rfl) (hL.sput (by rw [hm]; decide)) hmk.symm hcur
        (by rw [hmk]; exact hck) (Or.inr ⟨j, by rw [hmk]; exact hj, rfl, by rw [hm2]; rfl, hyb⟩)
    · rw [ite_eq_right hf]
      have hnl : ¬ Lag G h HG (oth i) s w sts .here := fun hl => hf (fresh_of_lag hB hl hcur)
      have hpd : promote (dropM1 w) = { w with m1 := w.m2, m2 := none } := by
        rw [dropM1, ite_eq_left (by rw [hm1, hc0]; rfl), promote, ite_eq_left rfl]
      rw [hpd]
      by_cases haj : w.a = j
      · -- the new node is next to the marker node
        rw [ite_eq_left haj]
        have hadj : Adj G w.cur (((phs G h w.hist).route i).getD (j + 1) h) := by
          rw [hc0, haj]; exact (hok.route i).adj _ hjl
        obtain ⟨p, h1, h3⟩ := goto_adj
          (t := { w with m1 := w.m2, m2 := none, a := j + 1, stg := 0, off := 0 }) rfl hadj
        unfold ResOK
        rw [h1, h3]
        have hmk' : ∀ (y : V), mk G h i { w with
            m1 := w.m2, m2 := none, a := j + 1, stg := 0, off := 0, cur := y } = j + 1 := by
          intro y; simp [mk, hm]
        refine ⟨fun hh => hh, keep hA hB (transit_not_done p) rfl rfl rfl rfl rfl
          (fun x c y d _ hx => by cases hx) ?_ (Or.inl hm) (fun hl => absurd hl hnl)
          (fun _ _ =>
            (hmk.trans_le (show w.a ≤ j + 1 by omega)).trans (hmk' _).symm.le)⟩
        refine ⟨hL.big, fun hd => (by cases hd), fun hc => absurd hc hyb,
          fun hm' => by simp [hm] at hm', hL.sput, hL.own, hL.batE, fun _ => ?_,
          fun hm' => by simp [hm] at hm', fun hm' => by simp [hm] at hm',
          fun hm' => by simp [hm] at hm', fun hm' => by simp [hm] at hm',
          fun hm' => by simp [hm] at hm', fun hm' => by simp [hm] at hm'⟩
        refine ⟨by simp, hjl, Or.inr ⟨by simp, hn.2⟩, by rw [hmk']; exact hm2,
          fun hs => absurd rfl hs, ?_, fun _ => ⟨rfl, rfl, fun _ => rfl, fun j' hj' => ?_⟩,
          fun hs => by simp at hs, fun hs => by simp at hs, fun hs => by simp at hs⟩
        · rw [hmk']
          intro u hu
          rcases Nat.lt_or_ge j u with hu' | hu'
          · obtain rfl : u = j + 1 := by omega
            exact hyb
          · exact hsj u hu'
        · exact (nextNew_isNew hj').1
      · -- towards the new marker node
        rw [ite_eq_right haj]
        have hadj : Adj G w.cur (((phs G h w.hist).route i).getD (w.a + 1) h) := by
          rw [hc0]; exact (hok.route i).adj _ (by omega)
        obtain ⟨p, h1, h3⟩ := goto_adj
          (t := { w with m1 := w.m2, m2 := none, stg := 3, off := 1 }) rfl hadj
        unfold ResOK
        rw [h1, h3]
        have hmk' : ∀ (y : V), mk G h i { w with
            m1 := w.m2, m2 := none, stg := 3, off := 1, cur := y } = j + 1 := by
          intro y; simp [mk, hm, nxt, rt, pt, hj]
        refine ⟨fun hh => hh, keep hA hB (transit_not_done p) rfl rfl rfl rfl rfl
          (fun x c y d _ hx => by cases hx) ?_ (Or.inl hm) (fun hl => absurd hl hnl)
          (fun _ _ =>
            (hmk.trans_le (show w.a ≤ j + 1 by omega)).trans (hmk' _).symm.le)⟩
        refine ⟨hL.big, fun hd => (by cases hd), fun hc => absurd hc (hsj _ (by omega)),
          fun hm' => by simp [hm] at hm', hL.sput, hL.own, hL.batE, fun _ => ?_,
          fun hm' => by simp [hm] at hm', fun hm' => by simp [hm] at hm',
          fun hm' => by simp [hm] at hm', fun hm' => by simp [hm] at hm',
          fun hm' => by simp [hm] at hm', fun hm' => by simp [hm] at hm'⟩
        refine ⟨by simp, hW.alen, hW.ck, by rw [hmk']; exact hm2, fun _ => ⟨j, hj⟩, ?_,
          fun hs => by simp at hs, fun hs => by simp at hs, fun hs => by simp at hs,
          fun _ j' hj' => ?_⟩
        · rw [hmk']
          intro u hu
          rcases Nat.lt_or_ge j u with hu' | hu'
          · obtain rfl : u = j + 1 := by omega
            exact hyb
          · exact hsj u hu'
        · have : j = j' := Option.some.inj (hj.symm.trans hj')
          subst this
          refine ⟨rfl, le_rfl, ?_, rfl⟩
          change w.a + 1 ≤ j
          omega

end MobilityMatters.Papers.BlackHoleTokensMapStepRead

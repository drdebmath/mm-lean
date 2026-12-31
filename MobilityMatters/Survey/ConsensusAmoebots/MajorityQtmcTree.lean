module

public import MobilityMatters.Survey.ConsensusAmoebots.MajorityQtmc

@[expose] public section

/-!
# The repaired algorithm QTMC on the election trees: leaders, sum, potential, no deadlock

Hub task 6819.  Source: [DiLuna2026Consensus] (`DiLuna2026Consensus.pdf`), Lemmas 12 to 15 (pp. 28-31), for
the REPAIRED rule of `MajorityQtmc.lean` (ours; Theorem 16 is false for the rule as printed).

This file is about an abstract transition system: a forest of election trees with one or three leaders
(`Geo`), configurations `SState` (colours, targets of the leaders, children of leaders that are still
expanded) and the effective decisions `Geo.Ok` of leaders and non-leaders.

| Source | Lean name | Status |
|---|---|---|
| Structure of the subtree and leader phases (Lemma 12, p. 28, implicit) | `Geo.Good`, `Geo.Good.step` | PROVED for the repaired rule on trees |
| Decisions of all particles, leaders included, do not become stale (not treated in the source) | `Geo.Valid.persist` | PROVED for the repaired rule on trees |
| The represented values keep their sum (proof of Lemma 13, p. 28) | `total_ok` | PROVED for the repaired rule on trees |
| The verdict is the sign of the sum (Lemma 13, p. 28) | `final_total` | PROVED for the repaired rule on trees |
| Every effective decision lowers a potential of at most `k (24 (D + 1) + 49)`, `D` the depth (replaces the count of Lemma 14, p. 30) | `pot_ok`, `pot_bounds` | PROVED for the repaired rule on trees |
| No deadlock before the verdict (Lemma 14, p. 30, implicit) | `progress` | PROVED for the repaired rule on trees |

That the runs of `qtmc repaired` are runs of this system is the subject of `MajorityQtmcRun.lean`.

The potential counts for each particle whether it holds a value (`units`), whether it is a hole that has to
be filled from below (`holes`, weighted by the height), and its progress (`lw`).  A cancellation removes two
units and makes two holes; a switch moves a hole one level down.
-/

set_option linter.unusedSectionVars false

namespace MobilityMatters.Survey.ConsensusAmoebots.Qtmc

/-! ## The election trees with their leaders: all moves -/

/-- The colours that the first child that has not ended can have below a father of colour `f`. -/
def legal : Hue → Hue → Bool
  | _, .c _ => true
  | .p b, .p b' | .lp b, .p b' => b == b'
  | f, .C => f.isPass
  | f, .Cc => f.isCanc || f.isNull
  | .c _, .S _ | .l _, .S _ => true
  | f, .S _ => f.isNull
  | f, .n => !f.isCanc && !f.isEnd
  | _, _ => false

/-- The colours of a leader `x` and of a leader toward which `x` is expanded. -/
def pairOk : Hue → Hue → Bool
  | .lC, .l _ | .lC, .Cc | .ln, .Cc | .ln, .ln => true
  | _, _ => false

/-- A contracted leader of colour `c` starts to work with a child that represents `b'`. -/
def pickH (c : Hue) (b' : Bool) : Option (Option Hue) :=
  match c with
  | .ln => some none
  | .l b => some (some (if b = b' then .lp b else .lC))
  | _ => none

/-- A contracted leader of colour `c` starts to work with an ended child that represents `b'`. -/
def reopenH (c : Hue) (b' : Bool) : Option (Option Hue) :=
  match c with
  | .ln => some none
  | .l b => if b = b' then none else some (some .lC)
  | _ => none

/-- The answer of a leader of colour `c` to a leader of colour `xc` that is expanded toward it. -/
def ansH (xc c : Hue) : Option Hue :=
  match xc, c with
  | .lC, .l _ => some .Cc
  | .ln, .Cc => some .ln
  | _, _ => none

/-- The election trees with one leader, or three leaders in the cyclic order `nx`. -/
structure Geo (ι : Type) extends Forest ι where
  /-- a leader -/
  top : ι
  /-- there are three leaders -/
  tri : Bool
  /-- the next leader -/
  nx : ι → ι
  roots : ∀ y, par y = none ↔ y = top ∨ (tri = true ∧ (y = nx top ∨ y = nx (nx top)))
  cyc : tri = true → nx (nx (nx top)) = top ∧ nx top ≠ top ∧ nx (nx top) ≠ top ∧ nx (nx top) ≠ nx top

/-- A configuration: `out` marks the children of leaders that are still expanded. -/
structure SState (ι : Type) extends TState ι where
  /-- still expanded toward a leader -/
  out : ι → Bool

/-- A movement in a decision. -/
inductive DMv (ι : Type) where
  | stay | back | go (q : ι)

/-- A decision. -/
structure Dn (ι : Type) where
  /-- the new colour -/
  re : Option Hue
  /-- the movement -/
  mv : DMv ι

/-- The target after a movement. -/
def DMv.ptr {ι : Type} : DMv ι → Option ι → Option ι
  | .stay, p => p | .back, _ => none | .go q, _ => some q

/-- Whether a particle that was expanded is still so after the movement. -/
def DMv.keeps {ι : Type} : DMv ι → Bool | .back => false | _ => true

variable {ι : Type} [DecidableEq ι]

/-- A decision is carried out. -/
def SState.exec (s : SState ι) (u : ι) (δ : Dn ι) : SState ι :=
  ⟨⟨Function.update s.col u (δ.re.getD (s.col u)), Function.update s.ptr u (δ.mv.ptr (s.ptr u))⟩,
    Function.update s.out u (s.out u && δ.mv.keeps)⟩

variable (G : Geo ι)

/-- All leaders are contracted, none is `cl,e`, and all others are contracted to them and have ended. -/
structure Geo.Quiet (s : SState ι) : Prop where
  le : ∀ x, G.par x = none → (s.col x).isLe = false
  out : ∀ v, s.out v = false
  fin : ∀ v f, G.par v = some f → (s.col v).isEnd = true

/-- The leader `x` cannot operate with an ended child. -/
def Geo.ClearAt (s : SState ι) (x : ι) : Prop := ∀ q, G.par q = some x →
  opp (s.col x).ic (s.col q).ic = false ∧ (s.col x = .ln → s.col q = .En)

/-- No leader can operate with an ended child. -/
def Geo.Clear (s : SState ι) : Prop := ∀ x, G.par x = none → G.ClearAt s x

/-- **The effective decisions** of the particle `u` on the configuration `s`. -/
inductive Geo.Ok (s : SState ι) (u : ι) : Dn ι → Prop
  | node (a : Hue) (h : G.dec s.toTState u = some a) : Ok s u ⟨some a, .stay⟩
  | root (q : ι) (a : Hue) (b : Bool) (hr : G.par u = none) (hp : s.ptr u = some q)
      (h : rootH repaired (s.col u) (s.col q) = some (a, b)) : Ok s u ⟨some a, if b then .back else .stay⟩
  | back (h : s.out u = true) (hl : ∃ x, G.par x = none ∧ (s.col x).isLe = false) : Ok s u ⟨none, .back⟩
  | up (b : Bool) (h : s.col u = .le b) (hr : G.par u = none) : Ok s u ⟨some (.l b), .stay⟩
  | pick (q : ι) (b' : Bool) (a : Option Hue) (hr : G.par u = none) (hp : s.ptr u = none)
      (hi : ∀ x, s.ptr x ≠ some u) (hq : G.par q = some u) (ho : s.out q = false)
      (hc : s.col q = .c b') (ha : pickH (s.col u) b' = some a) : Ok s u ⟨a, .go q⟩
  | reopen (q : ι) (b' : Bool) (a : Option Hue) (hr : G.par u = none) (hp : s.ptr u = none)
      (hi : ∀ x, s.ptr x ≠ some u) (hq : G.par q = some u) (ho : s.out q = false)
      (hc : s.col q = .E b') (ha : reopenH (s.col u) b' = some a) : Ok s u ⟨a, .go q⟩
  | pair (a : ι) (b : Bool) (hr : G.par u = none) (hra : G.par a = none) (hau : a ≠ u)
      (hp : ∀ x, s.ptr x = none) (hQ : G.Quiet s) (hC : G.Clear s)
      (hc : s.col u = .l b) (hca : s.col a = .l (!b))
      (hth : ∀ y, G.par y = none → y ≠ u → y ≠ a → s.col y = .ln ∨ s.col y = .l (!b)) : Ok s u ⟨some .lC, .go a⟩
  | ans (x : ι) (a : Hue) (hr : G.par u = none) (hp : s.ptr x = some u)
      (h : ansH (s.col x) (s.col u) = some a) : Ok s u ⟨some a, .stay⟩

/-- **The invariant.** -/
structure Geo.Good (s : SState ι) : Prop where
  inv : G.toForest.Inv s.toTState
  /-- legal colours along each edge -/
  leg : ∀ v f, G.par v = some f → (s.col v).isEnd = false → legal (s.col f) (s.col v) = true
  /-- only leaders are expanded for work -/
  nptr : ∀ v f, G.par v = some f → s.ptr v = none
  /-- the colours of the leaders -/
  rk : ∀ x, G.par x = none → (s.col x).isLead = true ∨ s.col x = .Cc
  /-- a child of a leader works only if the leader is expanded toward it -/
  rw : ∀ v f, G.par v = some f → G.par f = none → s.ptr f ≠ some v →
    (s.col v).isEnd = true ∨ (s.col v).isOrd = true
  /-- a cancellation has a partner -/
  pc : ∀ v, (s.col v).isCanc = true → ∃ q, G.turn s.toTState v = some q ∧
    (s.col q = .Cc ∨ (s.col q).ic ≠ none)
  /-- a passing particle has a child -/
  pk : ∀ v b, s.col v = .p b → G.kids v ≠ []
  /-- contracted leaders -/
  rn : ∀ x, G.par x = none → s.ptr x = none → s.col x ≠ .lC ∧ ∀ b, s.col x ≠ .lp b
  /-- expanded leaders -/
  rs : ∀ x q, s.ptr x = some q → (s.col x).isLe = false ∧ s.col x ≠ .Cc
  /-- a leader is expanded toward a child or a leader -/
  rp : ∀ x q, s.ptr x = some q → (G.par q = some x ∧ s.out q = false) ∨
    (G.par q = none ∧ q ≠ x ∧ s.ptr q = none ∧ (∀ y, y ≠ x → s.ptr y = none) ∧ G.Quiet s ∧
      pairOk (s.col x) (s.col q) = true ∧ ∀ y, G.par y = none → y ≠ x → y ≠ q → G.ClearAt s y)
  rc : ∀ x, G.par x = none → s.col x = .Cc → ∃ y, s.ptr y = some x
  ot : ∀ v, s.out v = true → (∃ f, G.par v = some f ∧ G.par f = none) ∧ (s.col v).isOrd = true

variable {G} {s : SState ι} {u v f : ι} {δ : Dn ι}

theorem exec_col_self : (s.exec u δ).col u = δ.re.getD (s.col u) := Function.update_self ..
theorem exec_ptr_self : (s.exec u δ).ptr u = δ.mv.ptr (s.ptr u) := Function.update_self ..
theorem exec_out_self : (s.exec u δ).out u = (s.out u && δ.mv.keeps) := Function.update_self ..
theorem exec_col {x : ι} (h : x ≠ u) : (s.exec u δ).col x = s.col x := Function.update_of_ne h ..
theorem exec_ptr {x : ι} (h : x ≠ u) : (s.exec u δ).ptr x = s.ptr x := Function.update_of_ne h ..
theorem exec_out {x : ι} (h : x ≠ u) : (s.exec u δ).out x = s.out x := Function.update_of_ne h ..

theorem exec_re_none (h : δ.re = none) (x : ι) : (s.exec u δ).col x = s.col x := by
  by_cases hx : x = u
  · subst hx; rw [exec_col_self, h]; rfl
  · exact exec_col hx

theorem exec_stay (h : δ.mv = .stay) (x : ι) : (s.exec u δ).ptr x = s.ptr x ∧ (s.exec u δ).out x = s.out x := by
  by_cases hx : x = u
  · subst hx; rw [exec_ptr_self, exec_out_self, h]; simp [DMv.ptr, DMv.keeps]
  · exact ⟨exec_ptr hx, exec_out hx⟩

/-! ### Finite checks -/

theorem chk_leg_node : ∀ gc ∈ hues, ∀ fc ∈ hues, ∀ qc ∈ hues, qc.isEnd = false → legal fc qc = true →
    ((coreH repaired gc fc (.first qc)).all fun a => legal a qc) = true := by decide +kernel

theorem chk_leg_kid : ∀ fc ∈ hues, ∀ uc ∈ hues, uc.isEnd = true ∨ legal fc uc = true → ∀ s ∈ summs,
    ((coreH repaired fc uc s).all fun a => a.isEnd || legal fc a) = true := by decide +kernel

theorem chk_leg_root : ∀ c ∈ hues, ∀ qc ∈ hues, qc.isEnd = false → legal c qc = true →
    ((rootH repaired c qc).all fun x => legal x.1 qc) = true := by decide +kernel

theorem chk_node_kind : ∀ fc ∈ hues, ∀ uc ∈ hues, ∀ s ∈ summs,
    ((coreH repaired fc uc s).all fun a => !a.isOrd || uc == .n) = true := by decide +kernel

/-- `cp` is taken only above a child that has not ended. -/
theorem chk_pass : ∀ fc ∈ hues, ∀ uc ∈ hues, ∀ s ∈ summs, ∀ b,
    coreH repaired fc uc s = some (.p b) → ∃ h, s = .first h := by
  intro fc hf uc hu s hs b
  cases s with
  | first k => exact fun _ => ⟨k, rfl⟩
  | empty =>
    exact fun h => absurd h ((by decide +kernel :
      ∀ fc ∈ hues, ∀ uc ∈ hues, ∀ b, coreH repaired fc uc .empty ≠ some (.p b)) fc hf uc hu b)
  | ended a c =>
    exact fun h => absurd h ((by decide +kernel :
      ∀ fc ∈ hues, ∀ uc ∈ hues, ∀ a c, ∀ b, coreH repaired fc uc (.ended a c) ≠ some (.p b)) fc hf uc hu a c b)

/-- The first child at work has the other value, or some ended child has. -/
def partnerIn (b : Bool) : Summ → Bool
  | .first h => h == .c (!b)
  | .ended h0 h1 => if b then h0 else h1
  | .empty => false

/-- The partner of a new cancellation. -/
theorem chk_canc_new : ∀ fc ∈ hues, ∀ uc ∈ hues, ∀ s ∈ summs, coreH repaired fc uc s = some .C →
    fc.isPass = true ∧ fc.ic = uc.ic ∧ (uc.ic.any fun b => partnerIn b s) = true := by decide +kernel

theorem chk_root_canc : ∀ c ∈ hues, ∀ qc ∈ hues, ∀ x ∈ rootH repaired c qc,
    (x.1 = .lC → opp c.ic qc.ic = true ∧ x.2 = false) ∧ x.1.isLe = false ∧ x.1 ≠ .Cc ∧ x.1.isLead = true ∧
    (x.2 = true → x.1 ≠ .lC ∧ (∀ b, x.1 ≠ .lp b) ∧ (qc.isEnd = true ∨ qc = .ln)) := by decide +kernel

/-- What a partner of a cancellation does. -/
theorem chk_partner : ∀ fc ∈ hues, fc.isCanc = true → ∀ qc ∈ hues, qc.ic ≠ none → ∀ s ∈ summs,
    ∀ a ∈ coreH repaired fc qc s, a = .Cc ∨ qc.isPass = true ∨ qc.isS = true := by decide +kernel

/-- Below a father in a cancellation a `cC,c` waits. -/
theorem chk_partner' : ∀ fc ∈ hues, fc.isCanc = true → ∀ s ∈ summs, coreH repaired fc .Cc s = none := by
  decide +kernel

theorem chk_legal_canc : ∀ fc ∈ hues, fc.isCanc = true → ∀ qc ∈ hues, legal fc qc = true →
    qc.isPass = false ∧ qc.isS = false := by decide +kernel

theorem opp_ic {a b : Option Bool} (h : opp a b = true) : b ≠ none := by
  rintro rfl; cases a <;> simp [opp] at h

/-! ### Steps -/

theorem dec_par {a : Hue} (h : G.dec s.toTState u = some a) : ∃ f, G.par u = some f := by
  obtain ⟨f, h1, -⟩ := dec_iff.1 h
  exact ⟨f, h1⟩

omit [DecidableEq ι] in
theorem kid_ne (h : G.par v = some f) : v ≠ f := ne_father h

omit [DecidableEq ι] in
theorem root_kids (hG : G.Good s) (hr : G.par u = none) (hp : s.ptr u = none) (hv : G.par v = some u) :
    (s.col v).isEnd = true ∨ (s.col v).isOrd = true :=
  hG.rw v u hv hr (by rw [hp]; simp)

theorem ord_eq {h : Hue} (e : h.isOrd = true) : ∃ b, h = .c b := by
  cases h <;> simp_all [Hue.isOrd]

theorem legal_ord (f : Hue) {h : Hue} (e : h.isOrd = true) : legal f h = true := by
  obtain ⟨b, rfl⟩ := ord_eq e
  cases f <;> rfl

/-- An effective decision is a step on the trees, or a child of a leader contracts. -/
theorem ok_step (hG : G.Good s) (h : G.Ok s u δ) :
    (s.out u = true ∧ δ = ⟨none, .back⟩ ∧ (s.exec u δ).toTState = s.toTState) ∨
      G.toForest.Step s.toTState u (s.exec u δ).toTState := by
  have key : ∀ (a : Option Hue) (p : Option ι), G.par u = none → (∀ q, G.par q = some u → s.ptr u ≠ some q) →
      (a.getD (s.col u)).isEnd = false → G.toForest.Step s.toTState u
        ⟨Function.update s.col u (a.getD (s.col u)), Function.update s.ptr u p⟩ :=
    fun a p h1 h2 h3 => .free _ p h1 h2 h3
  have hlead : G.par u = none → (s.col u).isEnd = false := by
    intro hr
    rcases hG.rk u hr with h | h
    · cases hc : s.col u <;> simp_all [Hue.isLead, Hue.isEnd]
    · rw [h]; rfl
  cases h with
  | node a h =>
    refine Or.inr ?_
    have := Forest.Step.node (F := G.toForest) (s := s.toTState) a h
    simpa [SState.exec, DMv.ptr] using this
  | root q a b hr hp h =>
    refine Or.inr ?_
    rcases hG.rp u q hp with ⟨hq, -⟩ | ⟨hq, -⟩
    · have := Forest.Step.root (F := G.toForest) (s := s.toTState) q a b hr hp hq h
      cases b <;> simpa [SState.exec, DMv.ptr] using this
    · refine key (some a) _ hr ?_ (chk_root_end _ (mem_hues _) _ (mem_hues _) _ h)
      intro q' hq' e
      rw [hp] at e; cases e; rw [hq] at hq'; cases hq'
  | back h hl =>
    refine Or.inl ⟨h, rfl, ?_⟩
    obtain ⟨⟨f, hf, -⟩, -⟩ := hG.ot u h
    have h1 := hG.nptr u f hf
    simp only [SState.exec, Option.getD_none, DMv.ptr, Function.update_eq_self]
    rw [← h1, Function.update_eq_self]
  | up b h hr =>
    refine Or.inr (key (some (.l b)) _ hr ?_ rfl)
    intro q _ e
    have := (hG.rs u q e).1
    rw [h] at this; cases this
  | pick q b' a hr hp hi hq ho hc ha =>
    refine Or.inr (key a _ hr (by simp [hp]) ?_)
    unfold pickH at ha
    split at ha <;> cases ha
    · exact hlead hr
    · simp only [Option.getD_some]; split <;> rfl
  | reopen q b' a hr hp hi hq ho hc ha =>
    refine Or.inr (key a _ hr (by simp [hp]) ?_)
    unfold reopenH at ha
    split at ha
    · cases ha; exact hlead hr
    · split at ha <;> cases ha
      rfl
    · cases ha
  | pair a b hr hra hau hp hQ hC hc hca hth => exact Or.inr (key (some .lC) _ hr (by simp [hp]) rfl)
  | ans x a hr hp h =>
    refine Or.inr (key (some a) _ hr ?_ ?_)
    · intro q hq e
      rcases hG.rp x u hp with ⟨h1, -⟩ | ⟨-, -, h1, -⟩
      · rw [hr] at h1; cases h1
      · rw [h1] at e; cases e
    · unfold ansH at h
      split at h <;> cases h <;> rfl

omit [DecidableEq ι] in
theorem turn_root (hf : G.par f = none) : G.turn s.toTState f = s.ptr f := by
  simp only [Forest.turn, hf]

/-- In a quiet configuration only leaders act. -/
theorem quiet_dec (hG : G.Good s) (hQ : G.Quiet s) (h : ∀ f, G.par f = none → s.ptr f ≠ some u) :
    G.dec s.toTState u = none := by
  cases hd : G.dec s.toTState u with
  | none => rfl
  | some a =>
    exfalso
    obtain ⟨f, h1, h2, h3, h4⟩ := dec_iff.1 hd
    cases hf : G.par f with
    | none => rw [turn_root hf] at h3; exact h f hf h3
    | some g =>
      have he := hQ.fin u f h1
      obtain ⟨b, hb⟩ : ∃ b, s.col u = .E b := by cases hc : s.col u <;> simp_all [Hue.isEnd]
      have hfit := (fits_iff b).2 (hG.inv.endV u b hb)
      rw [hb] at h4
      have h5 := hQ.fin f g hf
      rcases chk_ended _ (mem_hues (s.col f)) b _ (mem_summs _) hfit (by rw [h4]; simp) with h6 | h6 <;>
        cases hc : s.col f <;> simp_all [Hue.isEnd, Hue.isNull, Hue.isCanc]

theorem dec_out {a : Hue} (hG : G.Good s) (h : G.dec s.toTState u = some a) : s.out u = false := by
  cases ho : s.out u with
  | false => rfl
  | true =>
    exfalso
    obtain ⟨⟨f, hf, hr⟩, -⟩ := hG.ot u ho
    obtain ⟨f', h1, -, h2, -⟩ := dec_iff.1 h
    rw [hf] at h1; cases h1
    rw [turn_root hr] at h2
    rcases hG.rp f u h2 with ⟨-, h3⟩ | ⟨h3, -⟩
    · rw [ho] at h3; cases h3
    · rw [hf] at h3; cases h3

theorem Geo.Good.node {a : Hue} (hG : G.Good s) (h : G.dec s.toTState u = some a) :
    G.Good (s.exec u ⟨some a, .stay⟩) := by
  have hst := (ok_step hG (.node a h)).resolve_left (fun h => by cases h.2.1)
  have hI := hG.inv.step hst
  have hou := dec_out hG h
  obtain ⟨f, hf, hne, ht, hc⟩ := dec_iff.1 h
  have hp : ∀ x, (s.exec u ⟨some a, .stay⟩).ptr x = s.ptr x := fun x => (exec_stay rfl x).1
  have ho : ∀ x, (s.exec u ⟨some a, .stay⟩).out x = s.out x := fun x => (exec_stay rfl x).2
  have hu : (s.exec u ⟨some a, .stay⟩).col u = a := exec_col_self
  have hx : ∀ x, x ≠ u → (s.exec u ⟨some a, .stay⟩).col x = s.col x := fun x h => exec_col h
  have hfu : f ≠ u := (ne_father hf).symm
  have hroot : ∀ x, G.par x = none → x ≠ u := by rintro x h1 rfl; rw [hf] at h1; cases h1
  have hkid : ∀ z ∈ G.kids u, z ≠ u := fun z hz => ne_father ((G.mem u z).1 hz)
  have hlg : (s.col u).isEnd = true ∨ legal (s.col f) (s.col u) = true := by
    cases he : (s.col u).isEnd with
    | true => exact Or.inl rfl
    | false => exact Or.inr (hG.leg u f hf he)
  have hfirst : (G.kids u).find? (fun z => !((s.exec u ⟨some a, .stay⟩).col z).isEnd) =
      (G.kids u).find? fun z => !(s.col z).isEnd := find_congr fun z hz => by rw [hx z (hkid z hz)]
  -- the partner of a cancellation answers
  have hcf : (s.col f).isCanc = true → a = .Cc ∧ G.turn (s.exec u ⟨some a, .stay⟩).toTState f = some u := by
    intro hcf
    obtain ⟨q, h1, h2⟩ := hG.pc f hcf
    obtain rfl : u = q := Option.some.inj (ht.symm.trans h1)
    have ha : a = .Cc := by
      rcases h2 with h2 | h2
      · rw [h2, chk_partner' _ (mem_hues _) hcf _ (mem_summs _)] at hc; cases hc
      · rcases chk_partner _ (mem_hues _) hcf _ (mem_hues _) h2 _ (mem_summs _) a hc with h3 | h3 | h3
        · exact h3
        all_goals
          exfalso
          rcases hlg with h4 | h4
          · cases hcu : s.col u <;> simp_all [Hue.isEnd, Hue.isPass, Hue.isS]
          · have := chk_legal_canc _ (mem_hues _) hcf _ (mem_hues _) h4
            simp_all
    refine ⟨ha, ?_⟩
    cases hg : G.par f with
    | none => rw [turn_root hg, hp, ← turn_root hg, ht]
    | some g =>
      have := hI.work u f g hf hg (by rw [show _ = a from hu, ha]; rfl) (by rw [show _ = a from hu, ha]; rfl)
      simp only [Forest.turn, hg]
      exact turnOf_first this
  refine ⟨hI, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v g hv he
    by_cases hvu : v = u
    · subst hvu
      rw [hf] at hv; cases hv
      rw [hu] at he ⊢
      rw [hx f hfu]
      have := chk_leg_kid _ (mem_hues _) _ (mem_hues _) hlg _ (mem_summs (summ ((G.kids v).map s.col)))
      rw [hc] at this
      simpa [he] using this
    · rw [hx v hvu] at he ⊢
      by_cases hgu : g = u
      · subst hgu
        rw [hu]
        cases hor : (s.col v).isOrd with
        | true => exact legal_ord a hor
        | false =>
          have h1 := hG.inv.work v g f hv hf he hor
          rw [summ_first h1] at hc
          have := chk_leg_node _ (mem_hues (s.col f)) _ (mem_hues (s.col g)) _ (mem_hues _) he (hG.leg v g hv he)
          rw [hc] at this
          simpa using this
      · rw [hx g hgu]; exact hG.leg v g hv he
  · intro v g hv; rw [hp]; exact hG.nptr v g hv
  · intro x h; rw [hx x (hroot x h)]; exact hG.rk x h
  · intro v g hv hg h1
    rw [hp] at h1
    have hvu : v ≠ u := by
      rintro rfl
      rw [hf] at hv; cases hv
      rw [turn_root hg] at ht
      exact h1 ht
    rw [hx v hvu]; exact hG.rw v g hv hg h1
  · intro v hv
    by_cases hvu : v = u
    · subst hvu
      rw [hu] at hv
      have haC : a = .C := by
        have := chk_plain _ (mem_hues _) _ (mem_hues _) _ (mem_summs _) a hc
        cases a <;> simp_all [Hue.isCanc, Hue.isLead]
      subst haC
      obtain ⟨h1, h2, h3⟩ := chk_canc_new _ (mem_hues _) _ (mem_hues _) _ (mem_summs _) hc
      obtain ⟨b, h4, h5⟩ : ∃ b, (s.col v).ic = some b ∧
          partnerIn b (summ ((G.kids v).map s.col)) = true := by
        cases hic : (s.col v).ic with
        | none => rw [hic] at h3; cases h3
        | some b => rw [hic] at h3; exact ⟨b, rfl, h3⟩
      cases hfd : (G.kids v).find? (fun z => !(s.col z).isEnd) with
      | some q =>
        have hq := List.mem_of_find?_eq_some hfd
        refine ⟨q, ?_, Or.inr ?_⟩
        · simp only [Forest.turn, hf]
          exact turnOf_first (hfirst.trans hfd)
        · rw [hx q (hkid q hq)]
          rw [summ_first hfd] at h5
          simp only [partnerIn, beq_iff_eq] at h5
          rw [h5]; simp [Hue.ic]
      | none =>
        by_cases hK : G.kids v = []
        · rw [hK] at h5; simp [summ, partnerIn] at h5
        rw [summ_ended hK hfd] at h5
        have hex : ∃ z ∈ G.kids v, s.col z = .E (!b) := by
          cases b <;> simpa [partnerIn] using h5
        obtain ⟨z, hz, hzc⟩ := hex
        have hgi : ((s.exec v ⟨some .C, .stay⟩).col f).ic = some b := by rw [hx f hfu, h2, h4]
        have hall : (G.kids v).all (fun z => ((s.exec v ⟨some .C, .stay⟩).col z).isEnd) = true := by
          rw [List.all_eq_true]
          intro y hy
          rw [hx y (hkid y hy)]; exact all_end hfd y hy
        have hturn : G.turn (s.exec v ⟨some .C, .stay⟩).toTState v =
            (G.kids v).find? fun z => opp (some b) ((s.exec v ⟨some .C, .stay⟩).col z).ic := by
          simp only [Forest.turn, hf, turnOf, hu, hgi]
          rw [ite_eq_left]
          simp only [Bool.and_eq_true]
          exact ⟨⟨rfl, rfl⟩, hall⟩
        cases hq : (G.kids v).find? fun z => opp (some b) ((s.exec v ⟨some .C, .stay⟩).col z).ic with
        | none =>
          have := List.find?_eq_none.1 hq z hz
          rw [hx z (hkid z hz), hzc] at this
          cases b <;> simp [opp, Hue.ic] at this
        | some q => exact ⟨q, hturn.trans hq, Or.inr (opp_ic (a := some b) (by simpa using List.find?_some hq))⟩
    · rw [hx v hvu] at hv
      by_cases hvf : v = f
      · subst hvf
        obtain ⟨rfl, h2⟩ := hcf hv
        exact ⟨u, h2, Or.inl hu⟩
      · obtain ⟨q, h1, h2⟩ := hG.pc v hv
        have hk : u ∉ G.kids v := fun h => hvf (Option.some.inj (((G.mem v u).1 h).symm.trans hf))
        refine ⟨q, (turn_keep hG.inv hst (Ne.symm hvu) hk).trans h1, ?_⟩
        have hqu : q ≠ u := by
          rintro rfl
          cases hg : G.par v with
          | none =>
            rw [turn_root hg] at h1
            rcases hG.rp v q h1 with ⟨h3, -⟩ | ⟨h3, -⟩
            · exact hk ((G.mem v q).2 h3)
            · rw [hf] at h3; cases h3
          | some g => exact hk (turn_par hg h1).1
        rw [hx q hqu]; exact h2
  · intro v b hv
    by_cases hvu : v = u
    · subst hvu
      rw [hu] at hv; subst hv
      obtain ⟨k, hk⟩ := chk_pass _ (mem_hues _) _ (mem_hues _) _ (mem_summs _) b hc
      intro hK
      rw [hK] at hk; cases hk
    · rw [hx v hvu] at hv; exact hG.pk v b hv
  · intro x h1 h2
    rw [hp] at h2; rw [hx x (hroot x h1)]; exact hG.rn x h1 h2
  · intro x q h1
    rw [hp] at h1
    have : x ≠ u := by rintro rfl; rw [hG.nptr x f hf] at h1; cases h1
    rw [hx x this]; exact hG.rs x q h1
  · intro x q h1
    rw [hp] at h1
    rcases hG.rp x q h1 with h2 | ⟨h2, h3, h4, h5, h6, -⟩
    · left; rw [ho]; exact h2
    · exfalso
      have := quiet_dec (u := u) hG h6 (by
        intro g hg h7
        by_cases hgx : g = x
        · subst hgx; rw [h1] at h7; cases h7; rw [hf] at h2; cases h2
        · rw [h5 g hgx] at h7; cases h7)
      rw [h] at this; cases this
  · intro x h1 h2
    rw [hx x (hroot x h1)] at h2
    obtain ⟨y, hy⟩ := hG.rc x h1 h2
    exact ⟨y, by rw [hp]; exact hy⟩
  · intro v h1
    rw [ho] at h1
    have : v ≠ u := by rintro rfl; rw [hou] at h1; cases h1
    rw [hx v this]; exact hG.ot v h1

omit [DecidableEq ι] in
theorem out_root (hG : G.Good s) (hr : G.par u = none) : s.out u = false := by
  cases ho : s.out u with
  | false => rfl
  | true =>
    obtain ⟨⟨f, hf, -⟩, -⟩ := hG.ot u ho
    rw [hr] at hf; cases hf

omit [DecidableEq ι] in
theorem Geo.Quiet.congr {s' : SState ι} (hQ : G.Quiet s) (h1 : ∀ v f, G.par v = some f → s'.col v = s.col v)
    (h2 : ∀ x, G.par x = none → (s'.col x).isLe = false) (h3 : ∀ v, s'.out v = s.out v) : G.Quiet s' :=
  ⟨h2, fun v => by rw [h3]; exact hQ.out v, fun v f h => by rw [h1 v f h]; exact hQ.fin v f h⟩

/-- A move of a leader keeps the invariant, under conditions on its new colour and target. -/
theorem Geo.Good.leader {s' : SState ι} {c' : Hue} {p' : Option ι} (hG : G.Good s) (hr : G.par u = none)
    (hcu : s'.col u = c') (hpu : s'.ptr u = p') (hcx : ∀ x, x ≠ u → s'.col x = s.col x)
    (hpx : ∀ x, x ≠ u → s'.ptr x = s.ptr x) (ho : ∀ x, s'.out x = s.out x)
    (hst : G.toForest.Step s.toTState u s'.toTState)
    (h1 : c'.isLead = true ∨ c' = .Cc) (h2 : p' = none → c' ≠ .lC ∧ ∀ b, c' ≠ .lp b)
    (h3 : ∀ q, p' = some q → c' ≠ .Cc)
    (h4 : ∀ v, G.par v = some u → p' ≠ some v → (s.col v).isEnd = true ∨ (s.col v).isOrd = true)
    (h5 : ∀ v, G.par v = some u → p' = some v → (s.col v).isEnd = false → legal c' (s.col v) = true)
    (h6 : c'.isCanc = true → ∃ q, p' = some q ∧ (s.col q = .Cc ∨ (s.col q).ic ≠ none))
    (h7 : c' = .Cc → ∃ y, y ≠ u ∧ s.ptr y = some u)
    (h8 : ∀ q, p' = some q → (G.par q = some u ∧ s.out q = false) ∨
      (G.par q = none ∧ q ≠ u ∧ s.ptr q = none ∧ (∀ y, y ≠ u → s.ptr y = none) ∧ G.Quiet s ∧
        pairOk c' (s.col q) = true ∧ ∀ y, G.par y = none → y ≠ u → y ≠ q → G.ClearAt s y))
    (h9 : ∀ x, x ≠ u → s.ptr x = some u → p' = none ∧ pairOk (s.col x) c' = true)
    (h10 : ∀ x q, x ≠ u → q ≠ u → s.ptr x = some q → G.par q = none → False)
    (h11 : ∀ x, x ≠ u → s.col x = .Cc → s.ptr u = some x → p' = some x)
    (h12 : c'.isLe = false) : G.Good s' := by
  have hI := hG.inv.step hst
  have hnr : ∀ v f, G.par v = some f → v ≠ u := by rintro v f h rfl; rw [hr] at h; cases h
  have hQ : G.Quiet s → G.Quiet s' := fun hQ => hQ.congr (fun v f h => hcx v (hnr v f h)) (fun x h => by
    by_cases hx : x = u
    · subst hx; rw [hcu]; exact h12
    · rw [hcx x hx]; exact hQ.le x h) ho
  have hCl : ∀ y, y ≠ u → G.ClearAt s y → G.ClearAt s' y := fun y hy h q hq => by
    rw [hcx y hy, hcx q (hnr q y hq)]; exact h q hq
  refine ⟨hI, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v g hv he
    rw [hcx v (hnr v g hv)] at he ⊢
    by_cases hg : g = u
    · subst hg
      rw [hcu]
      by_cases hpv : p' = some v
      · exact h5 v hv hpv he
      · rcases h4 v hv hpv with h | h
        · rw [he] at h; cases h
        · exact legal_ord _ h
    · rw [hcx g hg]; exact hG.leg v g hv he
  · intro v g hv; rw [hpx v (hnr v g hv)]; exact hG.nptr v g hv
  · intro x hx
    by_cases hxu : x = u
    · subst hxu; rw [hcu]; exact h1
    · rw [hcx x hxu]; exact hG.rk x hx
  · intro v g hv hg h
    rw [hcx v (hnr v g hv)]
    by_cases hgu : g = u
    · subst hgu; rw [hpu] at h; exact h4 v hv h
    · rw [hpx g hgu] at h; exact hG.rw v g hv hg h
  · intro v hv
    by_cases hvu : v = u
    · subst hvu
      rw [hcu] at hv
      obtain ⟨q, h, h'⟩ := h6 hv
      refine ⟨q, by rw [turn_root hr, hpu, h], ?_⟩
      have : q ≠ v := by
        rcases h8 q h with ⟨h, -⟩ | ⟨-, h, -⟩
        · exact hnr q v h
        · exact h
      rw [hcx q this]; exact h'
    · rw [hcx v hvu] at hv
      obtain ⟨q, h, h'⟩ := hG.pc v hv
      have hk : u ∉ G.kids v := fun h => by have := (G.mem v u).1 h; rw [hr] at this; cases this
      refine ⟨q, (turn_keep hG.inv hst (Ne.symm hvu) hk).trans h, ?_⟩
      by_cases hqu : q = u
      · subst hqu
        cases hg : G.par v with
        | some g => exact absurd (turn_par hg h).1 hk
        | none =>
          rw [turn_root hg] at h
          have h9 := (h9 v hvu h).2
          rw [hcu]
          cases hcv : s.col v <;> simp_all [Hue.isCanc, pairOk]
          · cases c' <;> simp_all [Hue.ic]
      · rw [hcx q hqu]; exact h'
  · intro v b hv
    by_cases hvu : v = u
    · subst hvu
      rw [hcu] at hv; subst hv
      rcases h1 with h1 | h1 <;> cases h1
    · rw [hcx v hvu] at hv; exact hG.pk v b hv
  · intro x hx h
    by_cases hxu : x = u
    · subst hxu; rw [hcu]; rw [hpu] at h; exact h2 h
    · rw [hpx x hxu] at h; rw [hcx x hxu]; exact hG.rn x hx h
  · intro x q h
    by_cases hxu : x = u
    · subst hxu; rw [hpu] at h; rw [hcu]; exact ⟨h12, h3 q h⟩
    · rw [hpx x hxu] at h; rw [hcx x hxu]; exact hG.rs x q h
  · intro x q h
    rw [ho]
    by_cases hxu : x = u
    · subst hxu
      rw [hpu] at h
      rcases h8 q h with h | ⟨a1, a2, a3, a4, a5, a6, a7⟩
      · exact Or.inl h
      · exact Or.inr ⟨a1, a2, by rw [hpx q a2]; exact a3, fun y hy => by rw [hpx y hy]; exact a4 y hy, hQ a5,
          by rw [hcu, hcx q a2]; exact a6, fun y b1 b2 b3 => hCl y b2 (a7 y b1 b2 b3)⟩
    · rw [hpx x hxu] at h
      rcases hG.rp x q h with h' | ⟨a1, a2, a3, a4, a5, a6, a7⟩
      · exact Or.inl h'
      · by_cases hqu : q = u
        · subst hqu
          obtain ⟨b1, b2⟩ := h9 x hxu h
          refine Or.inr ⟨a1, a2, hpu.trans b1, fun y hy => ?_, hQ a5, by rw [hcx x hxu, hcu]; exact b2,
            fun y b1 b2 b3 => hCl y b3 (a7 y b1 b2 b3)⟩
          by_cases hyq : y = q
          · subst hyq; exact hpu.trans b1
          · rw [hpx y hyq]; exact a4 y hy
        · exact (h10 x q hxu hqu h a1).elim
  · intro x hx h
    by_cases hxu : x = u
    · subst hxu
      rw [hcu] at h
      obtain ⟨y, hy, h'⟩ := h7 h
      exact ⟨y, by rw [hpx y hy]; exact h'⟩
    · rw [hcx x hxu] at h
      obtain ⟨y, hy⟩ := hG.rc x hx h
      by_cases hyu : y = u
      · subst hyu; exact ⟨y, by rw [hpu]; exact h11 x hxu h hy⟩
      · exact ⟨y, by rw [hpx y hyu]; exact hy⟩
  · intro v h
    rw [ho] at h
    have := hG.ot v h
    obtain ⟨f, hf, -⟩ := this.1
    rw [hcx v (hnr v f hf)]; exact this

omit [DecidableEq ι] in
theorem ptr_inj (hG : G.Good s) {x y : ι} (hr : G.par u = none) (hx : s.ptr x = some u) (hy : y ≠ x) :
    s.ptr y = none := by
  rcases hG.rp x u hx with ⟨h, -⟩ | ⟨-, -, -, h, -⟩
  · rw [hr] at h; cases h
  · exact h y hy

theorem chk_pair : ∀ xc ∈ hues, ∀ c ∈ hues, pairOk xc c = true →
    ((ansH xc c).all fun a => pairOk xc a && (a == .Cc || a == .ln)) = true ∧
    ((rootH repaired xc c).all fun x => (x.2 == true && x.1 == .ln) || (x.2 == false && pairOk x.1 c && xc == .lC && x.1 == .ln)) = true := by
  decide +kernel

/-- **The invariant is preserved by every effective decision.** -/
theorem Geo.Good.step (hG : G.Good s) (h : G.Ok s u δ) : G.Good (s.exec u δ) := by
  have hst := ok_step hG h
  have hroot : ∀ {c' : Hue} {p' : Option ι}, G.par u = none → δ.re.getD (s.col u) = c' →
      δ.mv.ptr (s.ptr u) = p' → (s.exec u δ).col u = c' ∧ (s.exec u δ).ptr u = p' ∧
      (∀ x, (s.exec u δ).out x = s.out x) ∧ G.toForest.Step s.toTState u (s.exec u δ).toTState := by
    intro c' p' hr h1 h2
    have ho := out_root hG hr
    refine ⟨exec_col_self.trans h1, exec_ptr_self.trans h2, fun x => ?_, ?_⟩
    · by_cases hx : x = u
      · subst hx; rw [exec_out_self, ho]; rfl
      · exact exec_out hx
    · rcases hst with ⟨h, -⟩ | h
      · rw [ho] at h; cases h
      · exact h
  cases h with
  | node a h => exact hG.node h
  | root q a b hr hp h =>
    obtain ⟨a1, a2, a3, a4⟩ := hroot hr rfl rfl
    obtain ⟨c1, c2, c3, c4, c5⟩ := chk_root_canc _ (mem_hues _) _ (mem_hues _) _ h
    simp only at c1 c2 c3 c4 c5
    have hrw : ∀ v, G.par v = some u → v ≠ q → (s.col v).isEnd = true ∨ (s.col v).isOrd = true := fun v hv hvq =>
      hG.rw v u hv hr (by rw [hp]; intro e; cases e; exact hvq rfl)
    have hcanc : a.isCanc = true → a = .lC := by cases a <;> simp_all [Hue.isCanc, Hue.isLead]
    rcases hG.rp u q hp with ⟨hq, hoq⟩ | ⟨hq, hqu, hpq, hall, hQ, hpk, hcl⟩
    · have hno : ∀ x, x ≠ u → s.ptr x ≠ some u := fun x hx e => by
        have := ptr_inj hG hr e hx.symm; rw [hp] at this; cases this
      have hno' : ∀ x q', x ≠ u → q' ≠ u → s.ptr x = some q' → G.par q' = none → False := fun x q' hx hq' e hn => by
        rcases hG.rp x q' e with ⟨h, -⟩ | ⟨-, -, -, h, -⟩
        · rw [hn] at h; cases h
        · have := h u hx.symm; rw [hp] at this; cases this
      cases b with
      | true =>
        have c5 := c5 rfl
        refine hG.leader (p' := none) hr a1 (a2.trans rfl) (fun x => exec_col) (fun x => exec_ptr) a3 a4 (Or.inl c4)
          (fun _ => ⟨c5.1, c5.2.1⟩) (fun _ h => by cases h) ?_ (fun _ _ h => by cases h)
          (fun h => absurd (hcanc h) c5.1) (fun h => absurd h c3) (fun _ h => by cases h)
          (fun x hx e => absurd e (hno x hx)) (fun x q' hx hq' e hn => hno' x q' hx hq' e hn) ?_ c2
        · intro v hv _
          by_cases hvq : v = q
          · subst hvq
            rcases c5.2.2 with h | h
            · exact Or.inl h
            · have := hG.inv.plain v u hv
              rw [h] at this; cases this
          · exact hrw v hv hvq
        · intro x hx h1 h2
          rw [hp] at h2; cases h2
          rcases c5.2.2 with h | h <;> rw [h1] at h <;> cases h
      | false =>
        have hp' : (DMv.stay : DMv ι).ptr (s.ptr u) = some q := hp
        refine hG.leader (p' := some q) hr a1 (a2.trans hp') (fun x => exec_col) (fun x => exec_ptr) a3 a4 (Or.inl c4)
          (fun h => by cases h) (fun _ _ => c3) ?_ ?_ ?_ (fun h => absurd h c3) ?_
          (fun x hx e => absurd e (hno x hx)) (fun x q' hx hq' e hn => hno' x q' hx hq' e hn) ?_ c2
        · intro v hv hne
          exact hrw v hv (fun e => hne (by rw [e]))
        · intro v hv e he
          cases e
          have := chk_leg_root _ (mem_hues (s.col u)) _ (mem_hues _) he (hG.leg _ u hv he)
          rw [h] at this
          simpa using this
        · intro h1
          refine ⟨q, rfl, Or.inr (opp_ic (c1 (hcanc h1)).1)⟩
        · intro q' e; cases e; exact Or.inl ⟨hq, hoq⟩
        · intro x hx h1 h2; rw [hp] at h2; exact h2
    · -- toward another leader
      have hck := (chk_pair _ (mem_hues _) _ (mem_hues _) hpk).2
      rw [h] at hck
      have hkids : ∀ v, G.par v = some u → (s.col v).isEnd = true ∨ (s.col v).isOrd = true :=
        fun v hv => Or.inl (hQ.fin v u hv)
      have hno : ∀ x, x ≠ u → s.ptr x ≠ some u := fun x hx e => by rw [hall x hx] at e; cases e
      cases b with
      | true =>
        have c5 := c5 rfl
        refine hG.leader (p' := none) hr a1 (a2.trans rfl) (fun x => exec_col) (fun x => exec_ptr) a3 a4 (Or.inl c4)
          (fun _ => ⟨c5.1, c5.2.1⟩) (fun _ h => by cases h) (fun v hv _ => hkids v hv) (fun _ _ h => by cases h)
          (fun h => absurd (hcanc h) c5.1) (fun h => absurd h c3) (fun _ h => by cases h)
          (fun x hx e => absurd e (hno x hx)) (fun x q' hx _ e _ => by rw [hall x hx] at e; cases e) ?_ c2
        intro x hx h1 h2
        rw [hp] at h2; cases h2
        rcases c5.2.2 with h | h <;> rw [h1] at h <;> cases h
      | false =>
        have hp' : (DMv.stay : DMv ι).ptr (s.ptr u) = some q := hp
        simp only [Option.all_some, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hck
        simp only [Bool.false_eq_true, false_and, true_and, false_or] at hck
        refine hG.leader (p' := some q) hr a1 (a2.trans hp') (fun x => exec_col) (fun x => exec_ptr) a3 a4 (Or.inl c4)
          (fun h => by cases h) (fun _ _ => c3) (fun v hv _ => hkids v hv)
          (fun v hv _ he => by rw [hQ.fin v u hv] at he; cases he) ?_ (fun h => absurd h c3) ?_
          (fun x hx e => absurd e (hno x hx)) (fun x q' hx _ e _ => by rw [hall x hx] at e; cases e) ?_ c2
        · intro h1; rw [hck.2] at h1; cases h1
        · intro q' e; cases e; exact Or.inr ⟨hq, hqu, hpq, hall, hQ, hck.1.1, hcl⟩
        · intro x hx h1 h2; rw [hp] at h2; exact h2
  | back h hl =>
    obtain ⟨⟨f, hf, -⟩, -⟩ := hG.ot u h
    have e : (s.exec u ⟨none, .back⟩).toTState = s.toTState := by
      have h1 := hG.nptr u f hf
      simp only [SState.exec, Option.getD_none, DMv.ptr, Function.update_eq_self]
      rw [← h1, Function.update_eq_self]
    have hc : ∀ x, (s.exec u ⟨none, .back⟩).col x = s.col x := exec_re_none rfl
    have hp : ∀ x, (s.exec u ⟨none, .back⟩).ptr x = s.ptr x := fun x => congrFun (congrArg TState.ptr e) x
    have ho : ∀ x, (s.exec u ⟨none, .back⟩).out x = true → s.out x = true := by
      intro x hx
      by_cases hxu : x = u
      · subst hxu; exact h
      · rw [exec_out hxu] at hx; exact hx
    have ho' : ∀ x, s.out x = false → (s.exec u ⟨none, .back⟩).out x = false := by
      intro x hx
      cases h' : (s.exec u ⟨none, .back⟩).out x with
      | false => rfl
      | true => rw [ho x h'] at hx; cases hx
    have hQ : G.Quiet s → G.Quiet (s.exec u ⟨none, .back⟩) := fun hQ =>
      ⟨fun x hx => by rw [hc]; exact hQ.le x hx, fun v => ho' v (hQ.out v), fun v f hv => by rw [hc]; exact hQ.fin v f hv⟩
    refine ⟨by rw [e]; exact hG.inv, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro v g hv; rw [hc, hc]; exact hG.leg v g hv
    · intro v g hv; rw [hp]; exact hG.nptr v g hv
    · intro x hx; rw [hc]; exact hG.rk x hx
    · intro v g hv hg; rw [hc, hp]; exact hG.rw v g hv hg
    · intro v; rw [e]; exact hG.pc v
    · intro v b; rw [hc]; exact hG.pk v b
    · intro x hx; rw [hp, hc]; exact hG.rn x hx
    · intro x q; rw [hp, hc]; exact hG.rs x q
    · intro x q hx
      rw [hp] at hx
      rcases hG.rp x q hx with ⟨h1, h2⟩ | ⟨h1, h2, h3, h4, h5, h6, h7⟩
      · exact Or.inl ⟨h1, ho' q h2⟩
      · exact Or.inr ⟨h1, h2, by rw [hp]; exact h3, fun y hy => by rw [hp]; exact h4 y hy, hQ h5, by rw [hc, hc]; exact h6,
          fun y b1 b2 b3 q' hq' => by rw [hc, hc]; exact h7 y b1 b2 b3 q' hq'⟩
    · intro x hx; rw [hc]; intro h1
      obtain ⟨y, hy⟩ := hG.rc x hx h1
      exact ⟨y, by rw [hp]; exact hy⟩
    · intro v hv; rw [hc]; exact hG.ot v (ho v hv)
  | up b h hr =>
    have hp : s.ptr u = none := by
      cases hp : s.ptr u with
      | none => rfl
      | some q => have := (hG.rs u q hp).1; rw [h] at this; cases this
    have hno : ∀ x q, s.ptr x = some q → G.par q = none → False := fun x q e hn => by
      rcases hG.rp x q e with ⟨h1, -⟩ | ⟨-, -, -, -, hQ, -⟩
      · rw [hn] at h1; cases h1
      · have := hQ.le u hr; rw [h] at this; cases this
    obtain ⟨a1, a2, a3, a4⟩ := hroot hr rfl rfl
    exact hG.leader (p' := none) hr a1 (a2.trans hp) (fun x => exec_col) (fun x => exec_ptr) a3 a4 (Or.inl rfl)
      (fun _ => ⟨by simp, by simp⟩) (fun _ h => by cases h) (fun v hv _ => root_kids hG hr hp hv)
      (fun _ _ h => by cases h) (fun h => by cases h) (fun h => by cases h) (fun _ h => by cases h)
      (fun x hx e => (hno x u e hr).elim) (fun x q _ _ e hn => hno x q e hn) (fun x _ _ h => by rw [hp] at h; cases h) rfl
  | pick q b' a hr hp hi hq ho hc ha =>
    obtain ⟨a1, a2, a3, a4⟩ := hroot hr rfl rfl
    have hno : ∀ x q', s.ptr x = some q' → G.par q' = none → False := fun x q' e hn => by
      rcases hG.rp x q' e with ⟨h1, -⟩ | ⟨-, -, -, -, hQ, -⟩
      · rw [hn] at h1; cases h1
      · have := hQ.fin q u hq; rw [hc] at this; cases this
    have hc' : (a.getD (s.col u)).isLead = true ∧ (a.getD (s.col u)).isLe = false := by
      unfold pickH at ha
      split at ha <;> cases ha
      · next h => rw [h]; exact ⟨rfl, rfl⟩
      · simp only [Option.getD_some]; split <;> exact ⟨rfl, rfl⟩
    refine hG.leader (p' := some q) hr a1 a2 (fun x => exec_col) (fun x => exec_ptr) a3 a4 (Or.inl hc'.1)
      (fun h => by cases h) (fun _ _ h => ?_) (fun v hv _ => root_kids hG hr hp hv) (fun v hv e _ => ?_)
      (fun _ => ⟨q, rfl, Or.inr (by rw [hc]; simp [Hue.ic])⟩) (fun h => ?_)
      (fun q' e => by cases e; exact Or.inl ⟨hq, ho⟩) (fun x hx e => absurd e (hi x))
      (fun x q' _ _ e hn => hno x q' e hn) (fun x _ _ h => by rw [hp] at h; cases h) hc'.2
    · have := hc'.1; rw [h] at this; cases this
    · cases e; rw [hc]; exact legal_ord _ rfl
    · have := hc'.1; rw [h] at this; cases this
  | reopen q b' a hr hp hi hq ho hc ha =>
    obtain ⟨a1, a2, a3, a4⟩ := hroot hr rfl rfl
    have hc' : (a.getD (s.col u)).isLead = true ∧ (a.getD (s.col u)).isLe = false := by
      unfold reopenH at ha
      split at ha
      · next h => cases ha; rw [show (none : Option Hue).getD (s.col u) = s.col u from rfl, h]; exact ⟨rfl, rfl⟩
      · split at ha <;> cases ha
        exact ⟨rfl, rfl⟩
      · cases ha
    refine hG.leader (p' := some q) hr a1 a2 (fun x => exec_col) (fun x => exec_ptr) a3 a4 (Or.inl hc'.1)
      (fun h => by cases h) (fun _ _ h => ?_) (fun v hv _ => root_kids hG hr hp hv) (fun v hv e h => ?_)
      (fun _ => ⟨q, rfl, Or.inr (by rw [hc]; simp [Hue.ic])⟩) (fun h => ?_)
      (fun q' e => by cases e; exact Or.inl ⟨hq, ho⟩) (fun x hx e => absurd e (hi x))
      (fun x q' _ _ e hn => ?_) (fun x _ _ h => by rw [hp] at h; cases h) hc'.2
    · have := hc'.1; rw [h] at this; cases this
    · cases e; rw [hc] at h; cases h
    · have := hc'.1; rw [h] at this; cases this
    · rcases hG.rp x q' e with ⟨h1, -⟩ | ⟨-, -, -, -, -, -, h1⟩
      · rw [hn] at h1; cases h1
      have h2 := h1 u hr (by rintro rfl; rw [hp] at e; cases e) (by rintro rfl; exact hi x e) q hq
      rw [hc] at h2
      unfold reopenH at ha
      split at ha
      · next h => have := h2.2 h; cases this
      · next b h =>
        rw [h] at h2
        have := h2.1
        cases b <;> cases b' <;> simp_all [opp, Hue.ic]
      · cases ha
  | pair a b hr hra hau hp hQ hC hc hca hth =>
    obtain ⟨a1, a2, a3, a4⟩ := hroot hr rfl rfl
    exact hG.leader (p' := some a) hr a1 a2 (fun x => exec_col) (fun x => exec_ptr) a3 a4 (Or.inl rfl)
      (fun h => by cases h) (fun _ _ h => by cases h) (fun v hv _ => root_kids hG hr (hp u) hv)
      (fun v hv e _ => by cases e; rw [hra] at hv; cases hv)
      (fun _ => ⟨a, rfl, Or.inr (by rw [hca]; simp [Hue.ic])⟩) (fun h => by cases h)
      (fun q' e => by cases e; exact Or.inr ⟨hra, hau, hp a, fun y _ => hp y, hQ, by rw [hca]; rfl,
        fun y h _ _ => hC y h⟩)
      (fun x _ e => by rw [hp] at e; cases e) (fun x _ _ _ e _ => by rw [hp] at e; cases e)
      (fun x _ _ h => by rw [hp] at h; cases h) rfl
  | ans x a hr hp h =>
    obtain ⟨a1, a2, a3, a4⟩ := hroot hr rfl rfl
    rcases hG.rp x u hp with ⟨h1, -⟩ | ⟨-, hux, hpu, hall, hQ, hpk, -⟩
    · rw [hr] at h1; cases h1
    have hck := (chk_pair _ (mem_hues _) _ (mem_hues _) hpk).1
    rw [h] at hck
    simp only [Option.all_some, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hck
    refine hG.leader (p' := none) hr a1 (a2.trans hpu) (fun x => exec_col) (fun x => exec_ptr) a3 a4 ?_ ?_
      (fun _ h => by cases h) (fun v hv _ => Or.inl (hQ.fin v u hv)) (fun _ _ h => by cases h) ?_
      (fun _ => ⟨x, hux.symm, hp⟩) (fun _ h => by cases h) ?_ (fun y q' hy hq' e _ => ?_)
      (fun x _ _ h => by rw [hpu] at h; cases h) ?_
    · rcases hck.2 with h | h <;> rw [show (some a).getD (s.col u) = a from rfl, h] <;> simp [Hue.isLead]
    · intro _; rcases hck.2 with h | h <;> rw [show (some a).getD (s.col u) = a from rfl, h] <;> simp
    · intro h1; rcases hck.2 with h | h <;> rw [show (some a).getD (s.col u) = a from rfl, h] at h1 <;> cases h1
    · intro y hy e
      by_cases hyx : y = x
      · subst hyx; exact ⟨rfl, hck.1⟩
      · rw [hall y hyx] at e; cases e
    · by_cases hyx : y = x
      · subst hyx; rw [hp] at e; cases e; exact hq' rfl
      · rw [hall y hyx] at e; cases e
    · rcases hck.2 with h | h <;> rw [show (some a).getD (s.col u) = a from rfl, h] <;> rfl

/-! ### Every pending decision stays good -/

/-- The leaders can take the decision `t`. -/
structure Geo.Final (G : Geo ι) (s : SState ι) (t : Hue) : Prop where
  quiet : G.Quiet s
  clear : G.Clear s
  ptr : ∀ x, s.ptr x = none
  dec : (∃ b, t = .T b ∧ (∃ x, G.par x = none ∧ s.col x = .l b) ∧
      ∀ x, G.par x = none → s.col x = .l b ∨ s.col x = .ln) ∨
    (t = .Tn ∧ ∀ x, G.par x = none → s.col x = .ln)

/-- The decisions that can be pending: nothing, an effective decision, an expansion that is prevented, or
the verdict. -/
inductive Geo.Valid (G : Geo ι) (s : SState ι) (u : ι) : Dn ι → Prop
  | nop : Valid G s u ⟨none, .stay⟩
  | ok {δ : Dn ι} (h : G.Ok s u δ) : Valid G s u δ
  | void (x : ι) (a : Option Hue) (b : Bool) (hr : G.par u = none) (hp : s.ptr x = some u)
      (hx : s.col x = .lC) (hu : s.col u = .l b) : Valid G s u ⟨a, .go x⟩
  | stuck (y : ι) (a : Option Hue) (b : Bool) (ht : G.tri = false) (hr : G.par u = none) (hy : s.out y = true)
      (hu : s.col u = .le b) : Valid G s u ⟨a, .go y⟩
  | fin (t : Hue) (hr : G.par u = none) (h : G.Final s t) : Valid G s u ⟨some t, .stay⟩

theorem final_no_ok {t : Hue} (hG : G.Good s) (hF : G.Final s t) : ¬ G.Ok s u δ := by
  intro h
  cases h with
  | node a h =>
    rw [quiet_dec hG hF.quiet (fun f _ => by rw [hF.ptr f]; simp)] at h; cases h
  | root q a b hr hp h => rw [hF.ptr] at hp; cases hp
  | back h hl => rw [hF.quiet.out] at h; cases h
  | up b h hr => have := hF.quiet.le u hr; rw [h] at this; cases this
  | pick q b' a hr hp hi hq ho hc ha => have := hF.quiet.fin q u hq; rw [hc] at this; cases this
  | reopen q b' a hr hp hi hq ho hc ha =>
    have h2 := hF.clear u hr q hq
    rw [hc] at h2
    unfold reopenH at ha
    split at ha
    · next h => have := h2.2 h; cases this
    · next b h => rw [h] at h2; have := h2.1; cases b <;> cases b' <;> simp_all [opp, Hue.ic]
    · cases ha
  | pair a b hr hra hau hp hQ hC hc hca hth =>
    rcases hF.dec with ⟨b', -, -, h⟩ | ⟨-, h⟩
    · have h1 := h u hr; have h2 := h a hra
      rw [hc] at h1; rw [hca] at h2
      cases b <;> cases b' <;> simp_all
    · have h1 := h u hr; rw [hc] at h1; cases h1
  | ans x a hr hp h => rw [hF.ptr] at hp; cases hp

theorem chk_ans_root : ∀ xc ∈ hues, ∀ c ∈ hues, ansH xc c ≠ none → rootH repaired xc c = none := by
  decide +kernel

omit [DecidableEq ι] in
theorem reopen_clear {q : ι} {b' : Bool} {a : Option Hue} (h : G.ClearAt s u) (hq : G.par q = some u)
    (hc : s.col q = .E b') (ha : reopenH (s.col u) b' = some a) : False := by
  have h2 := h q hq
  rw [hc] at h2
  unfold reopenH at ha
  split at ha
  · next h => have := h2.2 h; cases this
  · next b h => rw [h] at h2; have := h2.1; cases b <;> cases b' <;> simp_all [opp, Hue.ic]
  · cases ha

/-- A child of a contracted leader does not change, unless it contracts. -/
theorem kid_still {δ' : Dn ι} {q : ι} (hr : G.par u = none) (hp : s.ptr u = none) (hq : G.par q = some u)
    (ho : s.out q = false) (h : G.Ok s v δ') : v ≠ q := by
  rintro rfl
  cases h with
  | node a h =>
    obtain ⟨f, h1, -, h2, -⟩ := dec_iff.1 h
    rw [hq] at h1; cases h1
    rw [turn_root hr, hp] at h2; cases h2
  | back h hl => rw [ho] at h; cases h
  | up b h h1 | root _ _ _ h1 | pick _ _ _ h1 | reopen _ _ _ h1 | pair _ _ h1 | ans _ _ h1 =>
    rw [hq] at h1; cases h1

theorem step_same {δ' : Dn ι} {x : ι} (hx : x ≠ v) :
    (s.exec v δ').col x = s.col x ∧ (s.exec v δ').ptr x = s.ptr x ∧ (s.exec v δ').out x = s.out x :=
  ⟨exec_col hx, exec_ptr hx, exec_out hx⟩

/-- Another particle starts to point at a contracted leader only by `pair`. -/
theorem no_new_ptr {δ' : Dn ι} (hr : G.par u = none) (hi : ∀ x, s.ptr x ≠ some u) (h : G.Ok s v δ')
    (hn : ¬ (G.Quiet s ∧ G.Clear s)) : ∀ x, (s.exec v δ').ptr x ≠ some u := by
  intro x hx
  by_cases hxv : x = v
  · subst hxv
    rw [exec_ptr_self] at hx
    cases h with
    | node a h | ans _ a _ _ h | up b h => exact hi x hx
    | root q a b h1 h2 h => cases b; exacts [hi x hx, by cases hx]
    | back h hl => cases hx
    | pick q _ _ _ _ _ hq | reopen q _ _ _ _ _ hq => cases hx; rw [hr] at hq; cases hq
    | pair a b _ _ _ _ hQ hC => exact hn ⟨hQ, hC⟩
  · rw [exec_ptr hxv] at hx; exact hi x hx

/-- No leader takes `cl,e` again. -/
theorem le_keep {δ' : Dn ι} {x : ι} (h : G.Ok s v δ') (hx : G.par x = none)
    (hl : (s.col x).isLe = false) : ((s.exec v δ').col x).isLe = false := by
  by_cases hxv : x = v
  · subst hxv
    rw [exec_col_self]
    cases h with
    | node a h => obtain ⟨f, hf⟩ := dec_par h; rw [hx] at hf; cases hf
    | root q a b hr hp h => exact (chk_root_canc _ (mem_hues _) _ (mem_hues _) _ h).2.1
    | back h _ => exact hl
    | up b h hr => rfl
    | pick q b' a hr hp hi hq ho hc ha =>
      unfold pickH at ha
      split at ha <;> cases ha
      · exact hl
      · simp only [Option.getD_some]; split <;> rfl
    | reopen q b' a hr hp hi hq ho hc ha =>
      unfold reopenH at ha
      split at ha
      · cases ha; exact hl
      · split at ha <;> cases ha
        rfl
      · cases ha
    | pair => rfl
    | ans y a hr hp h => unfold ansH at h; split at h <;> cases h <;> rfl
  · rw [exec_col hxv]; exact hl

/-- **No stale decision**: what is pending stays good when another particle carries out its decision. -/
theorem Geo.Valid.persist {δ' : Dn ι} (hG : G.Good s) (h : G.Valid s u δ) (hv : G.Ok s v δ') (hvu : v ≠ u) :
    G.Valid (s.exec v δ') u δ := by
  have hu := step_same (s := s) (δ' := δ') hvu.symm
  cases h with
  | nop => exact .nop
  | fin t hr h => exact (final_no_ok hG h hv).elim
  | stuck y a b ht hr hy hu' =>
    have hyv : y ≠ v := by
      rintro rfl
      obtain ⟨⟨f, hf, -⟩, -⟩ := hG.ot y hy
      cases hv with
      | node a h => rw [dec_out hG h] at hy; cases hy
      | back h hl =>
        obtain ⟨x, hx, hl⟩ := hl
        have h1 := (G.roots x).1 hx; have h2 := (G.roots u).1 hr
        rw [ht] at h1 h2
        simp only [Bool.false_eq_true, false_and, or_false] at h1 h2
        rw [h1, ← h2, hu'] at hl; cases hl
      | up b h h1 | root _ _ _ h1 | pick _ _ _ h1 | reopen _ _ _ h1 | pair _ _ h1 | ans _ _ h1 =>
        rw [hf] at h1; cases h1
    exact .stuck y a b ht hr ((step_same hyv).2.2.trans hy) (hu.1.trans hu')
  | void x a b hr hp hx hu' =>
    have hxv : x ≠ v := by
      rintro rfl
      cases hv with
      | node a h => obtain ⟨f, hf⟩ := dec_par h; rw [hG.nptr x f hf] at hp; cases hp
      | root q a b' h1 h2 h => rw [hp] at h2; cases h2; rw [hx, hu'] at h; cases h
      | back h hl => obtain ⟨⟨f, hf, -⟩, -⟩ := hG.ot x h; rw [hG.nptr x f hf] at hp; cases hp
      | up b h => rw [hx] at h; cases h
      | pick _ _ _ _ h | reopen _ _ _ _ h => rw [hp] at h; cases h
      | pair _ _ _ _ _ h => rw [h] at hp; cases hp
      | ans y a h1 h2 h => rw [hx] at h; cases hy : s.col y <;> rw [hy] at h <;> cases h
    have hx' := step_same (s := s) (δ' := δ') hxv
    exact .void x a b hr (hx'.2.1.trans hp) (hx'.1.trans hx) (hu.1.trans hu')
  | ok h =>
    cases h with
    | node a h =>
      refine .ok (.node a ?_)
      rcases ok_step hG hv with ⟨-, -, e⟩ | hst
      · rw [e]; exact h
      · exact Qtmc.persist hG.inv h hst hvu
    | root q a b hr hp h =>
      have hqv : q ≠ v := by
        rintro rfl
        rcases hG.rp u q hp with ⟨hq, hoq⟩ | ⟨hq, hqu, hpq, hall, hQ, hpk, -⟩
        · cases hv with
          | node a' h' =>
            obtain ⟨f', h1, h2, -, h4⟩ := dec_iff.1 h'
            rw [hq] at h1; cases h1
            rw [chk_root _ (mem_hues (s.col u)) _ (mem_hues _) h2 (by rw [h]; simp) _ (mem_summs _)
              fun b hb => (fits_iff b).2 (hG.inv.endV q b hb)] at h4
            cases h4
          | back h hl => rw [hoq] at h; cases h
          | up b h h1 | root _ _ _ h1 | pick _ _ _ h1 | reopen _ _ _ h1 | pair _ _ h1 | ans _ _ h1 =>
            rw [hq] at h1; cases h1
        · cases hv with
          | node a' h' => obtain ⟨f, hf⟩ := dec_par h'; rw [hq] at hf; cases hf
          | back h hl => rw [hQ.out] at h; cases h
          | up b h h1 => have := hQ.le q hq; rw [h] at this; cases this
          | root _ _ _ _ h1 => rw [hpq] at h1; cases h1
          | pick _ _ _ _ _ h1 | reopen _ _ _ _ _ h1 => exact h1 u hp
          | pair _ _ _ _ _ h1 => rw [h1] at hp; cases hp
          | ans y a' _ h1 h2 =>
            have : y = u := by by_contra hy; rw [hall y hy] at h1; cases h1
            subst this
            rw [chk_ans_root _ (mem_hues _) _ (mem_hues _) (by rw [h2]; simp)] at h; cases h
      have hq' := step_same (s := s) (δ' := δ') hqv
      exact .ok (.root q a b hr (hu.2.1.trans hp) (by rw [hu.1, hq'.1]; exact h))
    | back h hl =>
      obtain ⟨x, hx, hl⟩ := hl
      exact .ok (.back (hu.2.2.trans h) ⟨x, hx, le_keep hv hx hl⟩)
    | up b h hr => exact .ok (.up b (hu.1.trans h) hr)
    | pick q b' a hr hp hi hq ho hc ha =>
      have hq' := step_same (s := s) (δ' := δ') (kid_still hr hp hq ho hv).symm
      refine .ok (.pick q b' a hr (hu.2.1.trans hp) (no_new_ptr hr hi hv ?_) hq (hq'.2.2.trans ho)
        (hq'.1.trans hc) (by rw [hu.1]; exact ha))
      rintro ⟨hQ, -⟩
      have := hQ.fin q u hq; rw [hc] at this; cases this
    | reopen q b' a hr hp hi hq ho hc ha =>
      have hq' := step_same (s := s) (δ' := δ') (kid_still hr hp hq ho hv).symm
      exact .ok (.reopen q b' a hr (hu.2.1.trans hp)
        (no_new_ptr hr hi hv (fun h => reopen_clear (h.2 u hr) hq hc ha)) hq (hq'.2.2.trans ho)
        (hq'.1.trans hc) (by rw [hu.1]; exact ha))
    | ans x a hr hp h =>
      have hxv : x ≠ v := by
        rintro rfl
        cases hv with
        | node a h => obtain ⟨f, hf⟩ := dec_par h; rw [hG.nptr x f hf] at hp; cases hp
        | root q a' b' h1 h2 h3 =>
          rw [hp] at h2; cases h2
          rw [chk_ans_root _ (mem_hues _) _ (mem_hues _) (by rw [h]; simp)] at h3; cases h3
        | back h hl => obtain ⟨⟨f, hf, -⟩, -⟩ := hG.ot x h; rw [hG.nptr x f hf] at hp; cases hp
        | up b h => have := (hG.rs x u hp).1; rw [h] at this; cases this
        | pick _ _ _ _ h | reopen _ _ _ _ h => rw [hp] at h; cases h
        | pair _ _ _ _ _ h => rw [h] at hp; cases hp
        | ans y a h1 h2 h3 =>
          rcases hG.rp y x h2 with ⟨h4, -⟩ | ⟨-, -, h4, -⟩
          · rw [h1] at h4; cases h4
          · rw [hp] at h4; cases h4
      have hx' := step_same (s := s) (δ' := δ') hxv
      exact .ok (.ans x a hr (hx'.2.1.trans hp) (by rw [hx'.1, hu.1]; exact h))
    | pair a b hr hra hau hp hQ hC hc hca hth =>
      cases hv with
      | node a' h => rw [quiet_dec hG hQ (fun f _ => by rw [hp f]; simp)] at h; cases h
      | root q a b hr hp' h => rw [hp] at hp'; cases hp'
      | back h hl => rw [hQ.out] at h; cases h
      | up b h hr => have := hQ.le v hr; rw [h] at this; cases this
      | pick q b' a hr hp hi hq ho hc ha => have := hQ.fin q v hq; rw [hc] at this; cases this
      | reopen q b' a hr hp hi hq ho hc ha => exact (reopen_clear (hC v hr) hq hc ha).elim
      | ans x a hr hp' h => rw [hp] at hp'; cases hp'
      | pair a' b1 h1 h2 h3 _ _ _ h4 h5 h6 =>
        have hva : v = a := by
          by_contra hva
          rcases hth v h1 hvu hva with h | h
          · rw [h4] at h; cases h
          · rw [h4] at h; cases h
            have : a' = u := by
              by_contra h7
              by_cases h8 : a' = a
              · subst h8; rw [hca] at h5; cases b <;> cases h5
              · rcases hth a' h2 h7 h8 with h9 | h9 <;> rw [h5] at h9 <;> cases b <;> cases h9
            subst this
            rcases h6 a hra (Ne.symm hva) hau with h9 | h9 <;> rw [hca] at h9 <;> cases b <;> cases h9
        subst hva
        rw [hca] at h4; cases h4
        have : a' = u := by
          by_contra h7
          rcases hth a' h2 h7 h3 with h9 | h9 <;> rw [h5] at h9 <;> cases b <;> cases h9
        subst this
        refine .void v _ b hr ?_ ?_ (hu.1.trans hc)
        · rw [exec_ptr_self]; rfl
        · rw [exec_col_self]; rfl

/-! ### Sums over the particles that change only locally -/

/-- Whether the father of `v` has no value and waits for a switch. -/
def Geo.nul (G : Geo ι) (s : SState ι) (v : ι) : Bool :=
  match G.par v with | none => false | some f => (s.col f).isNull

/-- The colour of the child, or leader, with which `v` operates. -/
def Geo.partner (G : Geo ι) (s : SState ι) (v : ι) : Option Hue := (G.turn s.toTState v).map s.col

/-- A quantity of a particle that depends on its colour `c`; for `cS,c` also on whether the father has a
value; for `cC` and for leaders also on the colour of the partner. -/
structure Geo.Loc (G : Geo ι) (g : ι → Hue → Bool → Option Hue → ℤ) : Prop where
  nul : ∀ v c n n' p, c.isS = false → g v c n p = g v c n' p
  par : ∀ v c n p p', G.par v ≠ none → c ≠ .C → g v c n p = g v c n p'
  ic : ∀ v n h b, h.ic = some b → g v .C n (some h) = g v .C n (some (.c b))

/-- The quantity of `v` in the configuration `s`. -/
def Geo.wt (G : Geo ι) (g : ι → Hue → Bool → Option Hue → ℤ) (s : SState ι) (v : ι) : ℤ :=
  g v (s.col v) (G.nul s v) (G.partner s v)

variable {g : ι → Hue → Bool → Option Hue → ℤ}

omit [DecidableEq ι] in
theorem wt_same {s' : SState ι} (hg : G.Loc g) (hc : s'.col v = s.col v)
    (hn : (s.col v).isS = true → G.nul s' v = G.nul s v)
    (hp : G.par v = none ∨ s.col v = .C → G.partner s' v = G.partner s v) : G.wt g s' v = G.wt g s v := by
  unfold Geo.wt
  rw [hc]
  have h1 : g v (s.col v) (G.nul s' v) (G.partner s' v) = g v (s.col v) (G.nul s v) (G.partner s' v) := by
    by_cases h : (s.col v).isS = true
    · rw [hn h]
    · exact hg.nul _ _ _ _ _ (by simpa using h)
  rw [h1]
  by_cases h : G.par v = none ∨ s.col v = .C
  · rw [hp h]
  · push Not at h
    exact hg.par _ _ _ _ _ h.1 h.2

omit [DecidableEq ι] in
theorem sum_local [Fintype ι] {A : Finset ι} {p p' : ι → ℤ} (h : ∀ v, v ∉ A → p' v = p v) :
    ∑ v, p' v = ∑ v, p v + ∑ v ∈ A, (p' v - p v) := by
  have : ∑ v, (p' v - p v) = ∑ v ∈ A, (p' v - p v) :=
    (Finset.sum_subset (Finset.subset_univ A) fun v _ hv => by rw [h v hv, sub_self]).symm
  rw [← this, Finset.sum_sub_distrib]
  ring

/-- The colour of a partner of the other value. -/
def othr (c : Hue) : Option Hue := c.ic.map fun b => .c (!b)

/-- The colour of the first child at work. -/
def Summ.hd : Summ → Option Hue | .first h => some h | _ => none

/-- The change of the child in a switch when its father goes from colour `c` to colour `a`. -/
def dS (g : ι → Hue → Bool → Option Hue → ℤ) (q : ι) (c a : Hue) : Option Hue → ℤ
  | some (.S b) => g q (.S b) a.isNull none - g q (.S b) c.isNull none
  | _ => 0

theorem dS_zero (g : ι → Hue → Bool → Option Hue → ℤ) (q : ι) (c a : Hue) {h : Hue} (hh : h.isS ≠ true) :
    dS g q c a (some h) = 0 := by
  cases h <;> first | rfl | exact absurd rfl hh

/-- What a new cancellation finds. -/
theorem node_C (h : G.dec s.toTState u = some .C) :
    ∃ q b, G.turn (s.exec u ⟨some .C, .stay⟩).toTState u = some q ∧ q ≠ u ∧ (s.col u).ic = some b ∧
      (s.col q).ic = some (!b) := by
  obtain ⟨f, hf, hne, ht, hc⟩ := dec_iff.1 h
  have hfu : f ≠ u := (ne_father hf).symm
  have hu : (s.exec u ⟨some .C, .stay⟩).col u = .C := exec_col_self
  have hx : ∀ x, x ≠ u → (s.exec u ⟨some .C, .stay⟩).col x = s.col x := fun x h => exec_col h
  have hkid : ∀ z ∈ G.kids u, z ≠ u := fun z hz => ne_father ((G.mem u z).1 hz)
  have hfirst : (G.kids u).find? (fun z => !((s.exec u ⟨some .C, .stay⟩).col z).isEnd) =
      (G.kids u).find? fun z => !(s.col z).isEnd := find_congr fun z hz => by rw [hx z (hkid z hz)]
  obtain ⟨h1, h2, h3⟩ := chk_canc_new _ (mem_hues _) _ (mem_hues _) _ (mem_summs _) hc
  obtain ⟨b, h4, h5⟩ : ∃ b, (s.col u).ic = some b ∧ partnerIn b (summ ((G.kids u).map s.col)) = true := by
    cases hic : (s.col u).ic with
    | none => rw [hic] at h3; cases h3
    | some b => rw [hic] at h3; exact ⟨b, rfl, h3⟩
  cases hfd : (G.kids u).find? (fun z => !(s.col z).isEnd) with
  | some q =>
    have hq := List.mem_of_find?_eq_some hfd
    refine ⟨q, b, ?_, hkid q hq, h4, ?_⟩
    · simp only [Forest.turn, hf]
      exact turnOf_first (hfirst.trans hfd)
    · rw [summ_first hfd] at h5
      simp only [partnerIn, beq_iff_eq] at h5
      rw [h5]; rfl
  | none =>
    by_cases hK : G.kids u = []
    · rw [hK] at h5; simp [summ, partnerIn] at h5
    rw [summ_ended hK hfd] at h5
    obtain ⟨z, hz, hzc⟩ : ∃ z ∈ G.kids u, s.col z = .E (!b) := by
      cases b <;> simpa [partnerIn] using h5
    have hgi : ((s.exec u ⟨some .C, .stay⟩).col f).ic = some b := by rw [hx f hfu, h2, h4]
    have hall : (G.kids u).all (fun z => ((s.exec u ⟨some .C, .stay⟩).col z).isEnd) = true := by
      rw [List.all_eq_true]
      intro y hy
      rw [hx y (hkid y hy)]; exact all_end hfd y hy
    have hturn : G.turn (s.exec u ⟨some .C, .stay⟩).toTState u =
        (G.kids u).find? fun z => opp (some b) ((s.exec u ⟨some .C, .stay⟩).col z).ic := by
      simp only [Forest.turn, hf, turnOf, hu, hgi]
      rw [ite_eq_left]
      simp only [Bool.and_eq_true]
      exact ⟨⟨rfl, rfl⟩, hall⟩
    cases hq : (G.kids u).find? fun z => opp (some b) ((s.exec u ⟨some .C, .stay⟩).col z).ic with
    | none =>
      have := List.find?_eq_none.1 hq z hz
      rw [hx z (hkid z hz), hzc] at this
      cases b <;> simp [opp, Hue.ic] at this
    | some q =>
      have hqk := hkid q (List.mem_of_find?_eq_some hq)
      refine ⟨q, b, hturn.trans hq, hqk, h4, ?_⟩
      have := List.find?_some hq
      rw [hx q hqk] at this
      cases hic : (s.col q).ic with
      | none => rw [hic] at this; simp [opp] at this
      | some b' => rw [hic] at this; cases b <;> cases b' <;> simp_all [opp]

omit [DecidableEq ι] in
theorem S_turn (hG : G.Good s) (hv : G.par v = some f) (hS : (s.col v).isS = true) :
    G.turn s.toTState f = some v ∧ (∀ g, G.par f = some g → (G.kids f).find? (fun z => !(s.col z).isEnd) = some v) := by
  have h1 : (s.col v).isEnd = false ∧ (s.col v).isOrd = false := by
    cases h : s.col v <;> simp_all [Hue.isS, Hue.isEnd, Hue.isOrd]
  cases hf : G.par f with
  | none =>
    refine ⟨?_, fun g h => by cases h⟩
    rw [turn_root hf]
    by_contra h
    rcases hG.rw v f hv hf h with h2 | h2 <;> simp_all
  | some g =>
    have := hG.inv.work v f g hv hf h1.1 h1.2
    exact ⟨by simp only [Forest.turn, hf]; exact turnOf_first this, fun _ _ => this⟩

omit [DecidableEq ι] in
theorem wt_child (hg : G.Loc g) {s' : SState ι} {b : Bool} (hv : G.par v = some u) (hcv : s.col v = .S b)
    (hcv' : s'.col v = .S b) : G.wt g s' v - G.wt g s v =
      dS g v (s.col u) (s'.col u) (some (.S b)) := by
  unfold Geo.wt dS
  rw [hcv, hcv']
  simp only [Geo.nul, hv]
  rw [hg.par v (.S b) _ (G.partner s' v) none (by rw [hv]; simp) (by simp),
    hg.par v (.S b) _ (G.partner s v) none (by rw [hv]; simp) (by simp)]

/-- **The change of a sum when a non-leader acts.** -/
theorem sum_node [Fintype ι] (hg : G.Loc g) (hG : G.Good s) {a : Hue} (h : G.dec s.toTState u = some a)
    (hf : G.par u = some f) : ∃ q, (∀ x, G.par q = some x → (summ ((G.kids u).map s.col)).hd ≠ none → x = u) ∧
    ((summ ((G.kids u).map s.col)).hd ≠ none → G.par q = some u) ∧
    ∑ v, G.wt g (s.exec u ⟨some a, .stay⟩) v = ∑ v, G.wt g s v +
      ((g u a (s.col f).isNull (othr (s.col u)) -
          g u (s.col u) (s.col f).isNull (summ ((G.kids u).map s.col)).hd) +
        (g f (s.col f) (G.nul s f) (some a) - g f (s.col f) (G.nul s f) (some (s.col u))) +
        dS g q (s.col u) a (summ ((G.kids u).map s.col)).hd) := by
  have hst := (ok_step hG (.node a h)).resolve_left (fun h => by cases h.2.1)
  have hG' := hG.node h
  obtain ⟨f', hf', hne, ht, hc⟩ := dec_iff.1 h
  rw [hf] at hf'; cases hf'
  have hp : ∀ x, (s.exec u ⟨some a, .stay⟩).ptr x = s.ptr x := fun x => (exec_stay rfl x).1
  have hu : (s.exec u ⟨some a, .stay⟩).col u = a := exec_col_self
  have hx : ∀ x, x ≠ u → (s.exec u ⟨some a, .stay⟩).col x = s.col x := fun x h => exec_col h
  have hfu : f ≠ u := (ne_father hf).symm
  have hkid : ∀ z ∈ G.kids u, z ≠ u := fun z hz => ne_father ((G.mem u z).1 hz)
  -- the other particles do not change, except the child in a switch
  have hsame : ∀ v, v ≠ u → v ≠ f → ¬ (G.par v = some u ∧ (s.col v).isS = true) →
      G.wt g (s.exec u ⟨some a, .stay⟩) v = G.wt g s v := by
    intro v hvu hvf hvS
    refine wt_same hg (hx v hvu) (fun hS => ?_) (fun hpv => ?_)
    · unfold Geo.nul
      cases hv : G.par v with
      | none => rfl
      | some x =>
        have : x ≠ u := by rintro rfl; exact hvS ⟨hv, hS⟩
        simp only [hx x this]
    · have hk : u ∉ G.kids v := fun h => hvf (Option.some.inj (((G.mem v u).1 h).symm.trans hf))
      unfold Geo.partner
      rw [turn_keep hG.inv hst (Ne.symm hvu) hk]
      cases ht' : G.turn s.toTState v with
      | none => rfl
      | some q =>
        have : q ≠ u := by
          rintro rfl
          cases hv : G.par v with
          | none =>
            rw [turn_root hv] at ht'
            rcases hG.rp v q ht' with ⟨h3, -⟩ | ⟨h3, -⟩
            · exact hk ((G.mem v q).2 h3)
            · rw [hf] at h3; cases h3
          | some y => exact hk (turn_par hv ht').1
        simp only [Option.map_some, hx q this]
  -- the father
  have hfa : G.wt g (s.exec u ⟨some a, .stay⟩) f - G.wt g s f =
      g f (s.col f) (G.nul s f) (some a) - g f (s.col f) (G.nul s f) (some (s.col u)) := by
    have hn : G.nul (s.exec u ⟨some a, .stay⟩) f = G.nul s f ∨ (s.col f).isS = false := by
      cases hgf : G.par f with
      | none => left; simp only [Geo.nul, hgf]
      | some y =>
        have : y ≠ u := by
          rintro rfl
          have h1 := G.depth_lt _ _ hf; have h2 := G.depth_lt _ _ hgf; omega
        left; simp only [Geo.nul, hgf, hx y this]
    have hn' : ∀ p, g f (s.col f) (G.nul (s.exec u ⟨some a, .stay⟩) f) p = g f (s.col f) (G.nul s f) p := by
      intro p
      rcases hn with h | h
      · rw [h]
      · exact hg.nul _ _ _ _ _ h
    have hps : G.partner s f = some (s.col u) := by unfold Geo.partner; rw [ht]; rfl
    unfold Geo.wt
    rw [hx f hfu, hn', hps]
    by_cases hr : G.par f = none
    · have : G.partner (s.exec u ⟨some a, .stay⟩) f = some a := by
        unfold Geo.partner
        rw [turn_root hr, hp, ← turn_root hr, ht]
        simp only [Option.map_some, hu]
      rw [this]
    · by_cases hC : s.col f = .C
      · obtain ⟨q, h1, h2⟩ := hG'.pc f (by rw [hx f hfu, hC]; rfl)
        have hac : a = .Cc := by
          obtain ⟨q', h1', h2'⟩ := hG.pc f (by rw [hC]; rfl)
          obtain rfl : u = q' := Option.some.inj (ht.symm.trans h1')
          have hcf : (s.col f).isCanc = true := by rw [hC]; rfl
          rcases h2' with h2 | h2
          · rw [h2, chk_partner' _ (mem_hues _) hcf _ (mem_summs _)] at hc; cases hc
          · rcases chk_partner _ (mem_hues _) hcf _ (mem_hues _) h2 _ (mem_summs _) a hc with h3 | h3 | h3
            · exact h3
            all_goals
              exfalso
              cases he : (s.col u).isEnd with
              | true => cases hcu : s.col u <;> simp_all [Hue.isEnd, Hue.isPass, Hue.isS]
              | false =>
                have := chk_legal_canc _ (mem_hues _) hcf _ (mem_hues _) (hG.leg u f hf he)
                simp_all
        obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 hr
        have := hG'.inv.work u f y hf hy (by rw [show _ = a from hu, hac]; rfl) (by rw [show _ = a from hu, hac]; rfl)
        have h3 : G.turn (s.exec u ⟨some a, .stay⟩).toTState f = some u := by
          simp only [Forest.turn, hy]; exact turnOf_first this
        unfold Geo.partner
        rw [h3]
        simp only [Option.map_some, hu]
      · rw [hg.par f _ _ (G.partner (s.exec u ⟨some a, .stay⟩) f) (some a) hr hC]
  -- the particle itself
  have hua : G.wt g (s.exec u ⟨some a, .stay⟩) u - G.wt g s u =
      g u a (s.col f).isNull (othr (s.col u)) -
        g u (s.col u) (s.col f).isNull (summ ((G.kids u).map s.col)).hd := by
    have hn : G.nul (s.exec u ⟨some a, .stay⟩) u = (s.col f).isNull := by simp only [Geo.nul, hf, hx f hfu]
    have hn' : G.nul s u = (s.col f).isNull := by simp only [Geo.nul, hf]
    have hr : G.par u ≠ none := by rw [hf]; simp
    unfold Geo.wt
    rw [hu, hn, hn']
    congr 1
    · by_cases haC : a = .C
      · subst haC
        obtain ⟨q, b, h1, h2, h3, h4⟩ := node_C h
        have : G.partner (s.exec u ⟨some .C, .stay⟩) u = some (s.col q) := by
          unfold Geo.partner; rw [h1]; simp only [Option.map_some, hx q h2]
        rw [this, hg.ic u _ _ _ h4, othr, h3]; rfl
      · exact hg.par _ _ _ _ _ hr haC
    · by_cases huC : s.col u = .C
      · cases hfd : (G.kids u).find? (fun z => !(s.col z).isEnd) with
        | some q =>
          rw [summ_first hfd]
          unfold Geo.partner
          have : G.turn s.toTState u = some q := by simp only [Forest.turn, hf]; exact turnOf_first hfd
          rw [this]; rfl
        | none =>
          exfalso
          rw [huC] at hc
          by_cases hK : G.kids u = []
          · rw [hK] at hc
            have := (by decide +kernel : ∀ fc ∈ hues, legal fc .C = true → coreH repaired fc .C .empty = none)
              _ (mem_hues (s.col f)) (by have := hG.leg u f hf (by rw [huC]; rfl); rwa [huC] at this)
            simp only [summ, List.map_nil, ite_true] at hc
            rw [this] at hc; cases hc
          · rw [summ_ended hK hfd] at hc
            have := (by decide +kernel : ∀ fc ∈ hues, legal fc .C = true → ∀ x y, coreH repaired fc .C (.ended x y) = none)
              _ (mem_hues (s.col f)) (by have := hG.leg u f hf (by rw [huC]; rfl); rwa [huC] at this)
            rw [this] at hc; cases hc
      · exact hg.par _ _ _ _ _ hr huC
  by_cases hSe : ∃ q, G.par q = some u ∧ (s.col q).isS = true
  · obtain ⟨q, hq, hqS⟩ := hSe
    have hqf := (S_turn hG hq hqS).2 f hf
    have hs1 := summ_first hqf
    obtain ⟨b, hb⟩ : ∃ b, s.col q = .S b := by cases h : s.col q <;> simp_all [Hue.isS]
    refine ⟨q, fun x h _ => by rw [hq] at h; cases h; rfl, fun _ => hq, ?_⟩
    have hqu : q ≠ u := ne_father hq
    have hqf' : q ≠ f := by
      rintro rfl
      have h1 := G.depth_lt _ _ hf; have h2 := G.depth_lt _ _ hq; omega
    rw [sum_local (A := {u, f, q}) (p := G.wt g s) fun v hv => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
      refine hsame v hv.1 hv.2.1 fun h => hv.2.2 ?_
      have := (S_turn hG h.1 h.2).1
      rw [(S_turn hG hq hqS).1] at this
      exact (Option.some.inj this).symm]
    rw [Finset.sum_insert (by simp [hfu.symm, hqu.symm]), Finset.sum_insert (by simp [hqf'.symm]),
      Finset.sum_singleton, hfa, hua, wt_child hg hq hb (by rw [hx q hqu, hb]), hu, hs1, hb]
    simp only [Summ.hd]
    ring
  · push Not at hSe
    have hno : ∀ q, dS g q (s.col u) a (summ ((G.kids u).map s.col)).hd = 0 := by
      intro q
      cases hfd : (G.kids u).find? (fun z => !(s.col z).isEnd) with
      | none =>
        by_cases hK : G.kids u = []
        · rw [hK]; rfl
        · rw [summ_ended hK hfd]; rfl
      | some z =>
        rw [summ_first hfd]
        have := hSe z ((G.mem u z).1 (List.mem_of_find?_eq_some hfd))
        simp only [Summ.hd]
        exact dS_zero _ _ _ _ this
    have hex : ∃ q, (summ ((G.kids u).map s.col)).hd ≠ none → G.par q = some u := by
      cases hfd : (G.kids u).find? (fun z => !(s.col z).isEnd) with
      | none =>
        refine ⟨u, fun h => absurd ?_ h⟩
        by_cases hK : G.kids u = []
        · rw [hK]; rfl
        · rw [summ_ended hK hfd]; rfl
      | some z => exact ⟨z, fun _ => (G.mem u z).1 (List.mem_of_find?_eq_some hfd)⟩
    obtain ⟨q, hq⟩ := hex
    refine ⟨q, fun x h h' => by rw [hq h'] at h; cases h; rfl, hq, ?_⟩
    rw [sum_local (A := {u, f}) (p := G.wt g s) fun v hv => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
      exact hsame v hv.1 hv.2 fun h => hSe v h.1 h.2]
    rw [Finset.sum_insert (by simp [hfu.symm]), Finset.sum_singleton, hfa, hua, hno]
    ring

/-- **The change of a sum when a leader moves** toward which nobody is expanded. -/
theorem sum_leader [Fintype ι] (hg : G.Loc g) (hG : G.Good s) {s' : SState ι} (hr : G.par u = none)
    (hcx : ∀ x, x ≠ u → s'.col x = s.col x) (hpx : ∀ x, x ≠ u → s'.ptr x = s.ptr x)
    (hst : G.toForest.Step s.toTState u s'.toTState)
    (hno : ∀ x, x ≠ u → s.ptr x ≠ some u) (hne : ∀ q, s'.ptr u = some q → q ≠ u) (hne0 : ∀ q, s.ptr u = some q → q ≠ u) :
    ∃ q, (∀ q', s.ptr u = some q' → q' = q) ∧ ∑ v, G.wt g s' v = ∑ v, G.wt g s v +
      ((g u (s'.col u) false ((s'.ptr u).map s.col) - g u (s.col u) false ((s.ptr u).map s.col)) +
        if G.par q = some u then dS g q (s.col u) (s'.col u) ((s.ptr u).map s.col) else 0) := by
  have hnr : ∀ v f, G.par v = some f → v ≠ u := by rintro v f h rfl; rw [hr] at h; cases h
  have hmap : ∀ p : Option ι, (∀ q, p = some q → q ≠ u) → p.map s'.col = p.map s.col := by
    intro p hp
    cases p with
    | none => rfl
    | some q => simp only [Option.map_some, hcx q (hp q rfl)]
  have hsame : ∀ v, v ≠ u → ¬ (G.par v = some u ∧ (s.col v).isS = true) → G.wt g s' v = G.wt g s v := by
    intro v hvu hvS
    refine wt_same hg (hcx v hvu) (fun hS => ?_) (fun hpv => ?_)
    · unfold Geo.nul
      cases hv : G.par v with
      | none => rfl
      | some x =>
        have : x ≠ u := by rintro rfl; exact hvS ⟨hv, hS⟩
        simp only [hcx x this]
    · have hk : u ∉ G.kids v := fun h => by have := (G.mem v u).1 h; rw [hr] at this; cases this
      unfold Geo.partner
      rw [turn_keep hG.inv hst (Ne.symm hvu) hk]
      refine hmap _ fun q ht' => ?_
      cases hv : G.par v with
      | none => rw [turn_root hv] at ht'; rintro rfl; exact hno v hvu ht'
      | some y => exact hnr q v ((G.mem v q).1 (turn_par hv ht').1)
  have hua : G.wt g s' u - G.wt g s u =
      g u (s'.col u) false ((s'.ptr u).map s.col) - g u (s.col u) false ((s.ptr u).map s.col) := by
    unfold Geo.wt
    have h1 : ∀ t : SState ι, G.nul t u = false := fun t => by simp only [Geo.nul, hr]
    have h2 : ∀ t : SState ι, G.partner t u = (t.ptr u).map t.col := fun t => by
      unfold Geo.partner; rw [turn_root hr]
    rw [h1, h1, h2, h2, hmap _ hne]
  have hkidS : ∀ v, G.par v = some u → (s.col v).isS = true → s.ptr u = some v := fun v h h' => by
    have := (S_turn hG h h').1; rwa [turn_root hr] at this
  by_cases hSe : ∃ q, G.par q = some u ∧ (s.col q).isS = true
  · obtain ⟨q, hq, hqS⟩ := hSe
    have hpq := hkidS q hq hqS
    obtain ⟨b, hb⟩ : ∃ b, s.col q = .S b := by cases h : s.col q <;> simp_all [Hue.isS]
    have hqu : q ≠ u := ne_father hq
    refine ⟨q, fun q' h => by rw [hpq] at h; cases h; rfl, ?_⟩
    rw [sum_local (A := {u, q}) (p := G.wt g s) fun v hv => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
      refine hsame v hv.1 fun h => hv.2 ?_
      have := hkidS v h.1 h.2
      rw [hpq] at this
      exact (Option.some.inj this).symm]
    rw [Finset.sum_insert (by simp [hqu.symm]), Finset.sum_singleton, hua,
      wt_child hg hq hb (by rw [hcx q hqu, hb]), hpq, ite_eq_left hq]
    simp only [Option.map_some, hb]
  · push Not at hSe
    obtain ⟨q, hq⟩ : ∃ q, ∀ q', s.ptr u = some q' → q' = q := by
      cases h : s.ptr u with
      | none => exact ⟨u, fun q' h => by cases h⟩
      | some q => exact ⟨q, fun q' h => by cases h; rfl⟩
    refine ⟨q, hq, ?_⟩
    rw [sum_local (A := {u}) (p := G.wt g s) fun v hv => by
      simp only [Finset.mem_singleton] at hv
      exact hsame v hv fun h => hSe v h.1 h.2]
    rw [Finset.sum_singleton, hua]
    have : (if G.par q = some u then dS g q (s.col u) (s'.col u) ((s.ptr u).map s.col) else 0) = 0 := by
      split
      · next h =>
        cases hp : s.ptr u with
        | none => rfl
        | some q' =>
          have := hq q' hp; subst this
          have := hSe q' h
          simp only [Option.map_some]
          exact dS_zero _ _ _ _ this
      · rfl
    rw [this, add_zero]

/-- The change of a sum when a leader answers another leader. -/
theorem sum_ans [Fintype ι] (hg : G.Loc g) (hG : G.Good s) {x : ι} {a : Hue} (hr : G.par u = none)
    (hp : s.ptr x = some u) (h : ansH (s.col x) (s.col u) = some a) :
    ∑ v, G.wt g (s.exec u ⟨some a, .stay⟩) v = ∑ v, G.wt g s v +
      ((g u a false none - g u (s.col u) false none) +
        (g x (s.col x) false (some a) - g x (s.col x) false (some (s.col u)))) := by
  have hst := (ok_step hG (.ans x a hr hp h)).resolve_left (fun h => by cases h.2.1)
  rcases hG.rp x u hp with ⟨h1, -⟩ | ⟨-, hux, hpu, hall, hQ, -⟩
  · rw [hr] at h1; cases h1
  have hrx : G.par x = none := by
    cases hx : G.par x with
    | none => rfl
    | some f => rw [hG.nptr x f hx] at hp; cases hp
  have hpp : ∀ v, (s.exec u ⟨some a, .stay⟩).ptr v = s.ptr v := fun v => (exec_stay rfl v).1
  have hu : (s.exec u ⟨some a, .stay⟩).col u = a := exec_col_self
  have hcx : ∀ v, v ≠ u → (s.exec u ⟨some a, .stay⟩).col v = s.col v := fun v h => exec_col h
  have hn : ∀ (t : SState ι) v, G.par v = none → G.nul t v = false := fun t v h => by simp only [Geo.nul, h]
  have hpt : ∀ (t : SState ι) v, G.par v = none → G.partner t v = (t.ptr v).map t.col := fun t v h => by
    unfold Geo.partner; rw [turn_root h]
  rw [sum_local (A := {u, x}) (p := G.wt g s) fun v hv => by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
    refine wt_same hg (hcx v hv.1) (fun hS => ?_) (fun hpv => ?_)
    · cases hv' : G.par v with
      | none => rw [hn _ v hv', hn _ v hv']
      | some y => have := hQ.fin v y hv'; cases h : s.col v <;> simp_all [Hue.isS, Hue.isEnd]
    · rcases hpv with h | h
      · rw [hpt _ v h, hpt _ v h, hpp, hall v hv.2]; rfl
      · cases hv' : G.par v with
        | none => have := hG.rk v hv'; rw [h] at this; simp [Hue.isLead] at this
        | some y => have := hQ.fin v y hv'; rw [h] at this; cases this]
  rw [Finset.sum_insert (by simp [hux]), Finset.sum_singleton]
  unfold Geo.wt
  rw [hu, hcx x hux.symm, hn _ u hr, hn _ x hrx, hn _ u hr, hn _ x hrx, hpt _ u hr, hpt _ u hr, hpt _ x hrx,
    hpt _ x hrx, hpp, hpp, hpu, hp]
  simp only [Option.map_some, Option.map_none, hu]

/-! ### The sum of the values -/

/-- The value of a Boolean as `-1` or `1`. -/
def sgn (b : Bool) : ℤ := if b then 1 else -1

/-- What a particle of colour `c` counts: its value; `0` for a child in a switch whose father has taken the
value; minus the value of the partner for the father in a cancellation. -/
def sv (c : Hue) (nul : Bool) (p : Option Hue) : ℤ :=
  match c with
  | .S b => if nul then sgn b else 0
  | .C | .lC => match p with
    | some h => match h.ic with | some b => -sgn b | none => 0
    | none => 0
  | c => match c.ic with | some b => sgn b | none => 0

/-- `sv` for the particle `v`. -/
def Geo.svG (G : Geo ι) (v : ι) (c : Hue) (nul : Bool) (p : Option Hue) : ℤ :=
  if c = .lC ∧ G.par v ≠ none then 0 else sv c nul p

omit [DecidableEq ι] in
theorem sv_loc : G.Loc G.svG where
  nul v c n n' p h := by unfold Geo.svG; cases c <;> first | rfl | cases h
  par v c n p p' hv h := by
    unfold Geo.svG
    cases c <;> first | rfl | exact absurd rfl h | simp [hv]
  ic v n h b hb := by simp only [Geo.svG, sv, hb]; rfl

/-- The sum of the values. -/
def Geo.total [Fintype ι] (G : Geo ι) (s : SState ι) : ℤ := ∑ v, G.wt G.svG s v

/-- The change of the child in a switch. -/
def dv (c a : Hue) : Option Hue → ℤ
  | some (.S b) => sv (.S b) a.isNull none - sv (.S b) c.isNull none
  | _ => 0

omit [DecidableEq ι] in
theorem dS_sv (q : ι) (c a : Hue) (p : Option Hue) : dS G.svG q c a p = dv c a p := by
  unfold dS dv
  split <;> simp [Geo.svG]

/-- A non-leader that acts does not change the sum. -/
theorem chk_sum : ∀ fc ∈ hues, ∀ uc ∈ hues, uc.isEnd = true ∨ legal fc uc = true → ∀ s ∈ summs,
    (s.hd.all fun h => legal uc h) = true → ((coreH repaired fc uc s).all fun a =>
      sv a fc.isNull (othr uc) - sv uc fc.isNull s.hd +
        (if fc = .S false ∨ fc = .S true then 0 else sv fc false (some a) - sv fc false (some uc)) +
        dv uc a s.hd == 0) = true := by decide +kernel

/-- A leader that operates with a child or another leader does not change the sum. -/
theorem chk_sum_root : ∀ c ∈ hues, ∀ qc ∈ hues, ((rootH repaired c qc).all fun x =>
      sv x.1 false (if x.2 then none else some qc) - sv c false (some qc) + dv c x.1 (some qc) == 0) = true := by
  decide +kernel

theorem chk_sum_ans : ∀ xc ∈ hues, ∀ c ∈ hues, ((ansH xc c).all fun a =>
      sv a false none - sv c false none + (sv xc false (some a) - sv xc false (some c)) == 0) = true := by
  decide +kernel

/-! ### The potential -/

/-- The weight of a particle: units, holes and progress.  `r` says whether it is a leader. -/
def lw (r : Bool) (c : Hue) (nul : Bool) (p : Option Hue) : ℤ × ℤ × ℤ :=
  if r then match c with
    | .le _ => (1, 0, 7)
    | .Cc => (0, 1, 5)
    | .lC => if p = some .Cc then (0, 1, 4) else (1, 0, 1)
    | .ln => match p with
      | none => (0, 1, 2)
      | some h => if h = .En ∨ h = .ln then (0, 1, 3) else (0, 1, 1)
    | .lp _ => if p.any Hue.isEnd then (1, 0, 4) else (1, 0, 2)
    | .l _ => if p = none then (1, 0, 3) else (1, 0, 5)
    | _ => (0, 0, 0)
  else match c with
    | .c _ => (1, 0, 6)
    | .p _ => (1, 0, 5)
    | .C => if p = some .Cc then (0, 1, 1) else (1, 0, 4)
    | .Cc => (0, 1, 1)
    | .n => (0, 1, 0)
    | .S _ => if nul then (1, 0, 0) else (0, 1, 1)
    | .E _ => (1, 0, 1)
    | _ => (0, 0, 0)

/-- The weights for trees of depth at most `D`. -/
def Geo.lwG (G : Geo ι) (D : ℕ) (v : ι) (c : Hue) (nul : Bool) (p : Option Hue) : ℤ :=
  let t := lw (G.par v).isNone c nul p
  (16 * ((D : ℤ) + 1) + 41) * t.1 + 8 * ((D : ℤ) + 1 - G.depth v) * t.2.1 + t.2.2

omit [DecidableEq ι] in
theorem lw_loc (D : ℕ) : G.Loc (G.lwG D) where
  nul v c n n' p h := by
    unfold Geo.lwG lw
    cases c <;> first | rfl | cases h
  par v c n p p' hv h := by
    have : (G.par v).isNone = false := by cases h : G.par v <;> simp_all
    unfold Geo.lwG lw
    rw [this]
    cases c <;> first | rfl | exact absurd rfl h
  ic v n h b hb := by
    have : h ≠ .Cc := by rintro rfl; cases hb
    unfold Geo.lwG lw
    simp [this]

/-- The potential. -/
def Geo.pot [Fintype ι] (G : Geo ι) (D : ℕ) (s : SState ι) : ℤ :=
  ∑ v, G.wt (G.lwG D) s v + ∑ v, if s.out v then 1 else 0

/-- The change `dU` of the units, `dH` of the holes and `r` of the rest makes the potential smaller. -/
def less (dU dH r : ℤ) : Bool := (dU ≤ -1 && dH ≤ 2 && r ≤ 40) || (dU == 0 && dH ≤ 0 && r < 0)

theorem less_arith {E e dU dH r : ℤ} (he : 0 ≤ e) (hE : e ≤ E) (h : less dU dH r = true) :
    (16 * E + 41) * dU + 8 * e * dH + r < 0 := by
  simp only [less, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  rcases h with ⟨⟨h1, h2⟩, h3⟩ | ⟨⟨h1, h2⟩, h3⟩
  · nlinarith [mul_nonneg he (by linarith : (0 : ℤ) ≤ 2 - dH), mul_nonneg (by linarith : (0 : ℤ) ≤ 16 * E + 41)
      (by linarith : (0 : ℤ) ≤ -1 - dU)]
  · subst h1; nlinarith [mul_nonneg he (by linarith : (0 : ℤ) ≤ -dH)]

/-- The weights of the child in a switch when its father goes from `c` to `a`. -/
def dw (c a : Hue) : Option Hue → ℤ × ℤ × ℤ
  | some (.S b) => lw false (.S b) a.isNull none - lw false (.S b) c.isNull none
  | _ => 0

/-- A child in a switch exists. -/
def isSw : Option Hue → Bool | some (.S _) => true | _ => false

/-- The test for a move of a non-leader below a father of colour `fc`, a leader if `r`. -/
def nodeLess (r : Bool) (fc uc a : Hue) (nf : Bool) (h : Option Hue) : Bool :=
  let x := lw false a fc.isNull (othr uc) - lw false uc fc.isNull h
  let y := lw r fc nf (some a) - lw r fc nf (some uc)
  let z := dw uc a h
  let dH := x.2.1 + y.2.1 + z.2.1
  less (x.1 + y.1 + z.1) dH
    (8 * (x.2.1 + 2 * y.2.1) + (x.2.2 + y.2.2 + z.2.2) + if isSw h then 8 * dH else 0)

/-- The colours that the father can have. -/
def fits' (r : Bool) (fc : Hue) : Bool := if r then fc.isLead || fc == .Cc else !fc.isLead

theorem chk_pot : ∀ fc ∈ hues, ∀ uc ∈ hues, uc.isEnd = true ∨ legal fc uc = true → ∀ s ∈ summs,
    (s.hd.all fun h => legal uc h) = true → (∀ b, uc = .E b → s.fits b = true) → ((coreH repaired fc uc s).all fun a =>
      decide (∀ r nf, fits' r fc = true → nodeLess r fc uc a nf s.hd = true)) = true := by decide +kernel

/-- The test for a leader that operates. -/
def rootLess (c a : Hue) (p p' : Option Hue) : Bool :=
  let x := lw true a false p' - lw true c false p
  let z := dw c a p
  let dH := x.2.1 + z.2.1
  less (x.1 + z.1) dH (8 * x.2.1 + (x.2.2 + z.2.2) + if isSw p then 8 * dH else 0)

theorem chk_pot_root : ∀ c ∈ hues, ∀ qc ∈ hues, c.isLead = true →
    qc.isEnd = true ∨ legal c qc = true ∨ pairOk c qc = true →
    ((rootH repaired c qc).all fun x => rootLess c x.1 (some qc) (if x.2 then none else some qc)) = true := by
  decide +kernel

theorem chk_pot_ans : ∀ xc ∈ hues, ∀ c ∈ hues, ((ansH xc c).all fun a =>
      let x := lw true a false none - lw true c false none
      let y := lw true xc false (some a) - lw true xc false (some c)
      (x.1 + y.1 ≤ -1 && x.2.1 ≤ 1 && y.2.1 ≤ 1 && x.2.2 + y.2.2 ≤ 40) ||
        (x.1 + y.1 == 0 && x.2.1 == 0 && y.2.1 == 0 && x.2.2 + y.2.2 < 0)) = true := by
  decide +kernel

section Change
variable [Fintype ι]

omit [Fintype ι] in
theorem hd_legal (hG : G.Good s) : ((summ ((G.kids u).map s.col)).hd.all fun h => legal (s.col u) h) = true := by
  cases hfd : (G.kids u).find? (fun z => !(s.col z).isEnd) with
  | none =>
    by_cases hK : G.kids u = []
    · rw [hK]; rfl
    · rw [summ_ended hK hfd]; rfl
  | some z =>
    rw [summ_first hfd]
    exact hG.leg z u ((G.mem u z).1 (List.mem_of_find?_eq_some hfd)) (by simpa using List.find?_some hfd)

omit [Fintype ι] in
theorem edge_legal (hG : G.Good s) (hf : G.par u = some f) :
    (s.col u).isEnd = true ∨ legal (s.col f) (s.col u) = true := by
  cases he : (s.col u).isEnd with
  | true => exact Or.inl rfl
  | false => exact Or.inr (hG.leg u f hf he)

omit [Fintype ι] in
theorem root_fits (hG : G.Good s) (f : ι) : fits' (G.par f).isNone (s.col f) = true := by
  cases hf : G.par f with
  | none => rcases hG.rk f hf with h | h <;> simp [fits', h]
  | some g => simp [fits', hG.inv.plain f g hf]

/-- The configuration after a move of a leader, as `sum_leader` needs it. -/
theorem leader_change (hg : G.Loc g) (hG : G.Good s) (hr : G.par u = none) (h : G.Ok s u δ)
    (hno : ∀ x, x ≠ u → s.ptr x ≠ some u) (hmv : ∀ q, δ.mv.ptr (s.ptr u) = some q → q ≠ u) :
    ∃ q, (∀ q', s.ptr u = some q' → q' = q) ∧ ∑ v, G.wt g (s.exec u δ) v = ∑ v, G.wt g s v +
      ((g u (δ.re.getD (s.col u)) false ((δ.mv.ptr (s.ptr u)).map s.col) -
          g u (s.col u) false ((s.ptr u).map s.col)) +
        if G.par q = some u then dS g q (s.col u) (δ.re.getD (s.col u)) ((s.ptr u).map s.col) else 0) := by
  have hst := (ok_step hG h).resolve_left (fun h => by rw [out_root hG hr] at h; cases h.1)
  have := sum_leader (s' := s.exec u δ) hg hG hr (fun x => exec_col) (fun x => exec_ptr) hst hno
    (by rw [exec_ptr_self]; exact hmv) (fun q hq => by
      rcases hG.rp u q hq with ⟨h, -⟩ | ⟨-, h, -⟩
      · exact ne_father h
      · exact h)
  rw [exec_col_self, exec_ptr_self] at this
  exact this

omit [Fintype ι] in
/-- Nobody is expanded toward a leader that moves, unless it answers. -/
theorem no_ptr (hG : G.Good s) (hr : G.par u = none) (hp : s.ptr u ≠ none) : ∀ x, x ≠ u → s.ptr x ≠ some u := by
  intro x hx e
  have := ptr_inj hG hr e hx.symm
  exact hp this

omit [Fintype ι] in
theorem up_no_ptr {b : Bool} (hG : G.Good s) (hr : G.par u = none) (h : s.col u = .le b) :
    s.ptr u = none ∧ ∀ x, s.ptr x ≠ some u := by
  constructor
  · cases hp : s.ptr u with
    | none => rfl
    | some q => have := (hG.rs u q hp).1; rw [h] at this; cases this
  · intro x e
    rcases hG.rp x u e with ⟨h1, -⟩ | ⟨-, -, -, -, hQ, -⟩
    · rw [hr] at h1; cases h1
    · have := hQ.le u hr; rw [h] at this; cases this

omit [Fintype ι] in
theorem root_isNone (hr : G.par u = none) : (G.par u).isNone = true := by rw [hr]; rfl

omit [Fintype ι] in
theorem back_same (hG : G.Good s) (h : s.out u = true) : (s.exec u ⟨none, .back⟩).toTState = s.toTState := by
  obtain ⟨⟨f, hf, -⟩, -⟩ := hG.ot u h
  have h1 := hG.nptr u f hf
  simp only [SState.exec, Option.getD_none, DMv.ptr, Function.update_eq_self]
  rw [← h1, Function.update_eq_self]

omit [Fintype ι] in
theorem wt_congr {s' : SState ι} (h : s'.toTState = s.toTState) : G.wt g s' = G.wt g s := by
  funext v
  unfold Geo.wt Geo.nul Geo.partner
  rw [h]

/-- **The sum of the values does not change.** -/
theorem total_ok (hG : G.Good s) (h : G.Ok s u δ) : G.total (s.exec u δ) = G.total s := by
  unfold Geo.total
  have hsr : ∀ c n p, G.par u = none → G.svG u c n p = sv c n p := fun c n p h => by simp [Geo.svG, h]
  cases h with
  | node a h =>
    obtain ⟨f, hf, -, -, hc⟩ := dec_iff.1 h
    obtain ⟨q, -, -, e⟩ := sum_node sv_loc hG h hf
    rw [e]
    have hck := chk_sum _ (mem_hues _) _ (mem_hues _) (edge_legal hG hf) _ (mem_summs _) (hd_legal hG)
    rw [hc] at hck
    simp only [Option.all_some, beq_iff_eq] at hck
    have hnl : s.col u ≠ .lC := fun h => by have := hG.inv.plain u f hf; rw [h] at this; cases this
    have hna : a ≠ .lC := fun h => by
      have := chk_plain _ (mem_hues _) _ (mem_hues _) _ (mem_summs _) a hc; rw [h] at this; cases this
    rw [dS_sv]
    have h1 : ∀ p, G.svG u a (s.col f).isNull p = sv a (s.col f).isNull p := fun p => by simp [Geo.svG, hna]
    have h2 : ∀ p, G.svG u (s.col u) (s.col f).isNull p = sv (s.col u) (s.col f).isNull p := fun p => by
      simp [Geo.svG, hnl]
    have h3 : ∀ p, G.svG f (s.col f) (G.nul s f) p = sv (s.col f) (G.nul s f) p := fun p => by
      unfold Geo.svG
      rw [ite_eq_right]
      rintro ⟨h, h'⟩
      obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 h'
      have := hG.inv.plain f y hy; rw [h] at this; cases this
    rw [h1, h2, h3, h3]
    have h4 : sv (s.col f) (G.nul s f) (some a) - sv (s.col f) (G.nul s f) (some (s.col u)) =
        if s.col f = .S false ∨ s.col f = .S true then 0
        else sv (s.col f) false (some a) - sv (s.col f) false (some (s.col u)) := by
      split
      · next h => rcases h with h | h <;> rw [h] <;> simp [sv]
      · next h =>
        cases hcf : s.col f <;> first | rfl | (rename_i b; exfalso; apply h; rw [hcf]; cases b <;> simp)
    rw [h4]
    linarith
  | root q a b hr hp h =>
    obtain ⟨q', hq', e⟩ := leader_change sv_loc hG hr (.root q a b hr hp h) (no_ptr hG hr (by rw [hp]; simp)) (by
      intro q' h1
      cases b
      · change s.ptr u = some q' at h1
        rcases hG.rp u q' h1 with ⟨h, -⟩ | ⟨-, h, -⟩
        · exact ne_father h
        · exact h
      · cases h1)
    obtain rfl := hq' q hp
    rw [e, hp, hsr _ _ _ hr, hsr _ _ _ hr, dS_sv]
    have hck := chk_sum_root (s.col u) (mem_hues _) (s.col q) (mem_hues _)
    rw [h] at hck
    simp only [Option.all_some, beq_iff_eq] at hck
    have h1 : ((if b = true then (DMv.back : DMv ι) else .stay).ptr (some q)).map s.col =
        if b = true then none else some (s.col q) := by cases b <;> rfl
    have h2 : (if G.par q = some u then dv (s.col u) ((some a).getD (s.col u)) ((some q).map s.col) else 0) =
        dv (s.col u) a (some (s.col q)) := by
      split
      · rfl
      · next h' =>
        rcases hG.rp u q hp with ⟨h3, -⟩ | ⟨-, -, -, -, -, h3, -⟩
        · exact absurd h3 h'
        · cases hq : s.col q <;> first | rfl | (rw [hq] at h3; cases hu : s.col u <;> rw [hu] at h3 <;> cases h3)
    rw [h1, h2]
    simp only [Option.getD_some, Option.map_some]
    linarith
  | back h hl => rw [wt_congr (back_same hG h)]
  | up b h hr =>
    obtain ⟨h1, h2⟩ := up_no_ptr hG hr h
    obtain ⟨q', -, e⟩ := leader_change sv_loc hG hr (.up b h hr) (fun x _ => h2 x) (by
      intro q h3; change s.ptr u = some q at h3; rw [h1] at h3; cases h3)
    rw [e, h1, h, hsr _ _ _ hr, hsr _ _ _ hr]
    simp [dS, sv, Hue.ic]
  | pick q b' a hr hp hi hq ho hc ha =>
    obtain ⟨q', -, e⟩ := leader_change sv_loc hG hr (.pick q b' a hr hp hi hq ho hc ha) (fun x _ => hi x)
      (fun q' h => by cases h; exact ne_father hq)
    rw [e, hp, hsr _ _ _ hr, hsr _ _ _ hr]
    simp only [DMv.ptr, Option.map_some, Option.map_none, hc]
    unfold pickH at ha
    split at ha <;> cases ha
    · next h => rw [h]; simp [dS, sv, Hue.ic]
    · next b h => rw [h]; cases b <;> cases b' <;> simp [dS, sv, Hue.ic, sgn]
  | reopen q b' a hr hp hi hq ho hc ha =>
    obtain ⟨q', -, e⟩ := leader_change sv_loc hG hr (.reopen q b' a hr hp hi hq ho hc ha) (fun x _ => hi x)
      (fun q' h => by cases h; exact ne_father hq)
    rw [e, hp, hsr _ _ _ hr, hsr _ _ _ hr]
    simp only [DMv.ptr, Option.map_some, Option.map_none, hc]
    unfold reopenH at ha
    split at ha
    · next h => cases ha; rw [h]; simp [dS, sv, Hue.ic]
    · next b h =>
      rw [h]
      split at ha <;> cases ha
      cases b <;> cases b' <;> simp_all [dS, sv, Hue.ic, sgn]
    · cases ha
  | pair a b hr hra hau hp hQ hC hc hca hth =>
    obtain ⟨q', -, e⟩ := leader_change sv_loc hG hr (.pair a b hr hra hau hp hQ hC hc hca hth)
      (fun x _ => by rw [hp]; simp) (fun q' h => by cases h; exact hau)
    rw [e, hp, hsr _ _ _ hr, hsr _ _ _ hr]
    simp only [DMv.ptr, Option.map_some, Option.map_none, hca, hc]
    cases b <;> simp [dS, sv, Hue.ic, sgn]
  | ans x a hr hp h =>
    rw [sum_ans sv_loc hG hr hp h]
    have hrx : G.par x = none := by
      cases hx : G.par x with
      | none => rfl
      | some f => rw [hG.nptr x f hx] at hp; cases hp
    have h1 : ∀ c n p, G.svG x c n p = sv c n p := fun c n p => by simp [Geo.svG, hrx]
    have hck := chk_sum_ans (s.col x) (mem_hues _) (s.col u) (mem_hues _)
    rw [h] at hck
    simp only [Option.all_some, beq_iff_eq] at hck
    rw [hsr _ _ _ hr, hsr _ _ _ hr, h1, h1]
    linarith


omit [DecidableEq ι] in
theorem lwG_eq (D : ℕ) (v : ι) (c : Hue) (n : Bool) (p : Option Hue) : G.lwG D v c n p =
    (16 * ((D : ℤ) + 1) + 41) * (lw (G.par v).isNone c n p).1 +
      8 * ((D : ℤ) + 1 - G.depth v) * (lw (G.par v).isNone c n p).2.1 + (lw (G.par v).isNone c n p).2.2 := rfl

theorem out_same {δ : Dn ι} (h : δ.mv.keeps = true) (v : ι) : (s.exec u δ).out v = s.out v := by
  by_cases hv : v = u
  · subst hv; rw [exec_out_self, h, Bool.and_true]
  · exact exec_out hv

/-- The potential after a move of a leader that is described by `rootLess`. -/
theorem pot_leader {D : ℕ} (hD : ∀ v, G.depth v ≤ D) (hG : G.Good s) (hr : G.par u = none) (h : G.Ok s u δ)
    (hno : ∀ x, x ≠ u → s.ptr x ≠ some u) (hmv : ∀ q, δ.mv.ptr (s.ptr u) = some q → q ≠ u)
    (hS : ∀ q b, s.ptr u = some q → s.col q = .S b → G.par q = some u)
    (hl : rootLess (s.col u) (δ.re.getD (s.col u)) ((s.ptr u).map s.col) ((δ.mv.ptr (s.ptr u)).map s.col) = true) :
    ∑ v, G.wt (G.lwG D) (s.exec u δ) v < ∑ v, G.wt (G.lwG D) s v := by
  obtain ⟨q, hq, e⟩ := leader_change (lw_loc D) hG hr h hno hmv
  rw [e, lwG_eq, lwG_eq, root_isNone hr]
  have h1 : (G.depth u : ℤ) ≤ D := by exact_mod_cast hD u
  by_cases hsw : ∃ b, (s.ptr u).map s.col = some (.S b)
  · obtain ⟨b, hb⟩ := hsw
    obtain ⟨q', hq', hqb⟩ := Option.map_eq_some_iff.1 hb
    obtain rfl := hq q' hq'
    have hpq := hS q' b hq' hqb
    have h2 : (G.depth q' : ℤ) = G.depth u + 1 := by exact_mod_cast G.depth_lt _ _ hpq
    have h3 : (G.depth q' : ℤ) ≤ D := by exact_mod_cast hD q'
    rw [ite_eq_left hpq, hb]
    rw [hb] at hl
    simp only [dS]
    rw [lwG_eq, lwG_eq, show (G.par q').isNone = false by rw [hpq]; rfl, h2]
    simp only [rootLess, isSw, dw, ite_true] at hl
    have := less_arith (E := (D : ℤ) + 1) (e := (D : ℤ) - G.depth u - 1) (by linarith) (by linarith) hl
    simp only [Prod.fst_sub, Prod.snd_sub] at this
    linarith
  · have hds : dS (G.lwG D) q (s.col u) (δ.re.getD (s.col u)) ((s.ptr u).map s.col) = 0 := by
      unfold dS; split
      · next b h => exact absurd ⟨b, h⟩ hsw
      · rfl
    have hdw : dw (s.col u) (δ.re.getD (s.col u)) ((s.ptr u).map s.col) = 0 := by
      unfold dw; split
      · next b h => exact absurd ⟨b, h⟩ hsw
      · rfl
    have hsw' : isSw ((s.ptr u).map s.col) = false := by
      unfold isSw; split
      · next b h => exact absurd ⟨b, h⟩ hsw
      · rfl
    simp only [rootLess, hdw, hsw'] at hl
    have := less_arith (E := (D : ℤ) + 1) (e := (D : ℤ) - G.depth u) (by linarith) (by linarith) hl
    simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_zero, Prod.snd_zero] at this
    rw [hds]
    split <;> · norm_num at this ⊢; linarith

/-- **The potential decreases.** -/
theorem pot_ok {D : ℕ} (hD : ∀ v, G.depth v ≤ D) (hG : G.Good s) (h : G.Ok s u δ) :
    G.pot D (s.exec u δ) < G.pot D s := by
  unfold Geo.pot
  have hout : ∀ v, (if (s.exec u δ).out v then (1 : ℤ) else 0) ≤ if s.out v then 1 else 0 := by
    intro v
    by_cases hv : v = u
    · subst hv; rw [exec_out_self]; cases s.out v <;> cases δ.mv.keeps <;> simp
    · rw [exec_out hv]
  have hout' := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => hout v
  by_cases hb : s.out u = true ∧ δ = ⟨none, .back⟩
  · obtain ⟨ho, rfl⟩ := hb
    rw [wt_congr (back_same hG ho)]
    have : ∑ v, (if (s.exec u ⟨none, .back⟩).out v then (1 : ℤ) else 0) < ∑ v, if s.out v then 1 else 0 := by
      refine Finset.sum_lt_sum (fun v _ => hout v) ⟨u, Finset.mem_univ _, ?_⟩
      rw [exec_out_self, ho]; simp [DMv.keeps]
    linarith
  suffices H : ∑ v, G.wt (G.lwG D) (s.exec u δ) v < ∑ v, G.wt (G.lwG D) s v by linarith
  have hkidS : ∀ q b, G.par u = none → s.ptr u = some q → s.col q = .S b → G.par q = some u := by
    intro q b hr hp hc
    rcases hG.rp u q hp with ⟨h3, -⟩ | ⟨h3, -⟩
    · exact h3
    · rcases hG.rk q h3 with h | h <;> rw [hc] at h <;> cases h
  cases h with
  | node a h =>
    obtain ⟨f, hf, -, -, hc⟩ := dec_iff.1 h
    obtain ⟨q, -, hq, e⟩ := sum_node (lw_loc D) hG h hf
    rw [e]
    have hE : ∀ b, s.col u = .E b → (summ ((G.kids u).map s.col)).fits b = true := fun b hb =>
      (fits_iff b).2 (hG.inv.endV u b hb)
    have hck := chk_pot _ (mem_hues _) _ (mem_hues _) (edge_legal hG hf) _ (mem_summs _) (hd_legal hG) hE
    rw [hc] at hck
    simp only [Option.all_some, decide_eq_true_eq] at hck
    have hck := hck _ (G.nul s f) (root_fits hG f)
    have d1 : (G.depth u : ℤ) = G.depth f + 1 := by exact_mod_cast G.depth_lt _ _ hf
    have d2 : (G.depth u : ℤ) ≤ D := by exact_mod_cast hD u
    generalize (summ ((G.kids u).map s.col)).hd = p at *
    rw [lwG_eq, lwG_eq, lwG_eq, lwG_eq, show (G.par u).isNone = false by rw [hf]; rfl, d1]
    by_cases hsw : ∃ b, p = some (.S b)
    · obtain ⟨b, rfl⟩ := hsw
      have hpq := hq (by simp)
      have d3 : (G.depth q : ℤ) = G.depth u + 1 := by exact_mod_cast G.depth_lt _ _ hpq
      have d4 : (G.depth q : ℤ) ≤ D := by exact_mod_cast hD q
      simp only [dS]
      rw [lwG_eq, lwG_eq, show (G.par q).isNone = false by rw [hpq]; rfl, d3, d1]
      simp only [nodeLess, isSw, dw, ite_true] at hck
      have := less_arith (E := (D : ℤ) + 1) (e := (D : ℤ) - G.depth f - 2) (by linarith) (by linarith) hck
      simp only [Prod.fst_sub, Prod.snd_sub] at this
      linarith
    · have hds : dS (G.lwG D) q (s.col u) a p = 0 := by
        unfold dS; split
        · next b => exact absurd ⟨_, rfl⟩ hsw
        · rfl
      have hdw : dw (s.col u) a p = 0 := by
        unfold dw; split
        · next b => exact absurd ⟨_, rfl⟩ hsw
        · rfl
      have hsw' : isSw p = false := by
        unfold isSw; split
        · next b => exact absurd ⟨_, rfl⟩ hsw
        · rfl
      simp only [nodeLess, hdw, hsw'] at hck
      have := less_arith (E := (D : ℤ) + 1) (e := (D : ℤ) - G.depth f - 1) (by linarith) (by linarith) hck
      simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_zero, Prod.snd_zero] at this
      rw [hds]
      norm_num at this ⊢
      linarith
  | root q a b hr hp h =>
    refine pot_leader hD hG hr (.root q a b hr hp h) (no_ptr hG hr (by rw [hp]; simp)) (by
      intro q' h1
      cases b
      · change s.ptr u = some q' at h1
        rcases hG.rp u q' h1 with ⟨h, -⟩ | ⟨-, h, -⟩
        · exact ne_father h
        · exact h
      · cases h1) (fun q b => hkidS q b hr) ?_
    have hl : (s.col u).isLead = true := (hG.rk u hr).resolve_right (hG.rs u q hp).2
    have hle : (s.col q).isEnd = true ∨ legal (s.col u) (s.col q) = true ∨ pairOk (s.col u) (s.col q) = true := by
      rcases hG.rp u q hp with ⟨h3, -⟩ | ⟨-, -, -, -, -, h3, -⟩
      · rcases edge_legal hG h3 with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h3)
    have hck := chk_pot_root (s.col u) (mem_hues _) (s.col q) (mem_hues _) hl hle
    rw [h] at hck
    rw [hp]
    cases b <;> exact hck
  | back h hl => exact absurd ⟨h, rfl⟩ hb
  | up b h hr =>
    obtain ⟨h1, h2⟩ := up_no_ptr hG hr h
    refine pot_leader hD hG hr (.up b h hr) (fun x _ => h2 x) (by
      intro q h3; change s.ptr u = some q at h3; rw [h1] at h3; cases h3) (fun q b => hkidS q b hr) ?_
    rw [h1, h]; cases b <;> rfl
  | pick q b' a hr hp hi hq ho hc ha =>
    refine pot_leader hD hG hr (.pick q b' a hr hp hi hq ho hc ha) (fun x _ => hi x)
      (fun q' h => by cases h; exact ne_father hq) (fun q b => hkidS q b hr) ?_
    rw [hp]
    simp only [DMv.ptr, Option.map_some, Option.map_none, hc]
    unfold pickH at ha
    split at ha <;> cases ha
    · next h => rw [h]; cases b' <;> decide
    · next b h => rw [h]; cases b <;> cases b' <;> decide
  | reopen q b' a hr hp hi hq ho hc ha =>
    refine pot_leader hD hG hr (.reopen q b' a hr hp hi hq ho hc ha) (fun x _ => hi x)
      (fun q' h => by cases h; exact ne_father hq) (fun q b => hkidS q b hr) ?_
    rw [hp]
    simp only [DMv.ptr, Option.map_some, Option.map_none, hc]
    unfold reopenH at ha
    split at ha
    · next h => cases ha; rw [h]; cases b' <;> decide
    · next b h =>
      rw [h]
      split at ha <;> cases ha
      cases b <;> cases b' <;> decide
    · cases ha
  | pair a b hr hra hau hp hQ hC hc hca hth =>
    refine pot_leader hD hG hr (.pair a b hr hra hau hp hQ hC hc hca hth)
      (fun x _ => by rw [hp]; simp) (fun q' h => by cases h; exact hau) (fun q b => hkidS q b hr) ?_
    rw [hp]
    simp only [DMv.ptr, Option.map_some, Option.map_none, hc, hca]
    cases b <;> decide
  | ans x a hr hp h =>
    rw [sum_ans (lw_loc D) hG hr hp h]
    have hrx : G.par x = none := by
      cases hx : G.par x with
      | none => rfl
      | some f => rw [hG.nptr x f hx] at hp; cases hp
    have hck := chk_pot_ans (s.col x) (mem_hues _) (s.col u) (mem_hues _)
    rw [h] at hck
    rw [lwG_eq, lwG_eq, lwG_eq, lwG_eq, root_isNone hr, root_isNone hrx]
    simp only [Option.all_some, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Prod.fst_sub,
      Prod.snd_sub] at hck
    have d1 : (G.depth u : ℤ) ≤ D := by exact_mod_cast hD u
    have d2 : (G.depth x : ℤ) ≤ D := by exact_mod_cast hD x
    have d3 : (0 : ℤ) ≤ G.depth u := by positivity
    have d4 : (0 : ℤ) ≤ G.depth x := by positivity
    generalize lw true a false none = A at *
    generalize lw true (s.col u) false none = B at *
    generalize lw true (s.col x) false (some a) = A' at *
    generalize lw true (s.col x) false (some (s.col u)) = B' at *
    rcases hck with ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ | ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
    · nlinarith [mul_nonneg (by linarith : (0 : ℤ) ≤ (D : ℤ) + 1 - G.depth u) (by linarith : (0 : ℤ) ≤ 1 - (A.2.1 - B.2.1)),
        mul_nonneg (by linarith : (0 : ℤ) ≤ (D : ℤ) + 1 - G.depth x) (by linarith : (0 : ℤ) ≤ 1 - (A'.2.1 - B'.2.1)),
        mul_nonneg (by linarith : (0 : ℤ) ≤ 16 * ((D : ℤ) + 1) + 41) (by linarith : (0 : ℤ) ≤ -1 - (A.1 - B.1 + (A'.1 - B'.1)))]
    · have e1 : A'.1 = B'.1 - (A.1 - B.1) := by linarith
      have e2 : A.2.1 = B.2.1 := by linarith
      have e3 : A'.2.1 = B'.2.1 := by linarith
      rw [e1, e2, e3]
      linarith

omit [Fintype ι] in
theorem lw_bounds (r : Bool) (c : Hue) (n : Bool) (p : Option Hue) : 0 ≤ (lw r c n p).1 ∧ (lw r c n p).1 ≤ 1 ∧
    0 ≤ (lw r c n p).2.1 ∧ (lw r c n p).2.1 ≤ 1 ∧ 0 ≤ (lw r c n p).2.2 ∧ (lw r c n p).2.2 ≤ 7 := by
  unfold lw
  cases r <;> cases c <;> simp only [ite_true, ite_false, Bool.false_eq_true] <;> (repeat' split) <;> norm_num

/-- The potential is at most linear in the number of particles times the depth. -/
theorem pot_bounds {D : ℕ} (hD : ∀ v, G.depth v ≤ D) (s : SState ι) :
    0 ≤ G.pot D s ∧ G.pot D s ≤ Fintype.card ι * (24 * ((D : ℤ) + 1) + 49) := by
  have key : ∀ v, 0 ≤ G.wt (G.lwG D) s v ∧ G.wt (G.lwG D) s v ≤ 24 * ((D : ℤ) + 1) + 48 := by
    intro v
    unfold Geo.wt
    rw [lwG_eq]
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := lw_bounds (G.par v).isNone (s.col v) (G.nul s v) (G.partner s v)
    generalize lw (G.par v).isNone (s.col v) (G.nul s v) (G.partner s v) = A at *
    have d1 : (G.depth v : ℤ) ≤ D := by exact_mod_cast hD v
    have d3 : (0 : ℤ) ≤ G.depth v := by positivity
    constructor
    · have := mul_nonneg (by linarith : (0 : ℤ) ≤ 16 * ((D : ℤ) + 1) + 41) h1
      have := mul_nonneg (by linarith : (0 : ℤ) ≤ 8 * ((D : ℤ) + 1 - G.depth v)) h3
      linarith
    · have := mul_nonneg (by linarith : (0 : ℤ) ≤ 16 * ((D : ℤ) + 1) + 41) (by linarith : (0 : ℤ) ≤ 1 - A.1)
      have := mul_nonneg (by linarith : (0 : ℤ) ≤ 8 * ((D : ℤ) + 1 - G.depth v)) (by linarith : (0 : ℤ) ≤ 1 - A.2.1)
      linarith
  have k2 : ∀ v, (0 : ℤ) ≤ (if s.out v then 1 else 0) ∧ (if s.out v then (1 : ℤ) else 0) ≤ 1 := by
    intro v; split <;> norm_num
  unfold Geo.pot
  constructor
  · exact add_nonneg (Finset.sum_nonneg fun v _ => (key v).1) (Finset.sum_nonneg fun v _ => (k2 v).1)
  · have h1 := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => (key v).2
    have h2 := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => (k2 v).2
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at h1 h2
    linarith

end Change

/-! ### The verdict -/

theorem ended_tree (hG : G.Good s) (hQ : G.Quiet s) (hC : G.Clear s) {P : Option Bool}
    (hr : ∀ x, G.par x = none → s.col x = .ln ∨ ∃ b, P = some b ∧ s.col x = .l b) : ∀ n v, G.depth v = n →
      (s.col v = .ln ∨ s.col v = .En ∨ ∃ b, P = some b ∧ (s.col v = .l b ∨ s.col v = .E b)) := by
  intro n
  induction n with
  | zero =>
    intro v hv
    cases h : G.par v with
    | none =>
      rcases hr v h with h | ⟨b, h1, h2⟩
      · exact Or.inl h
      · exact Or.inr (Or.inr ⟨b, h1, Or.inl h2⟩)
    | some f => have := G.depth_lt _ _ h; omega
  | succ n ih =>
    intro v hv
    cases h : G.par v with
    | none =>
      rcases hr v h with h | ⟨b, h1, h2⟩
      · exact Or.inl h
      · exact Or.inr (Or.inr ⟨b, h1, Or.inl h2⟩)
    | some f =>
      have h1 := G.depth_lt _ _ h
      have he := hQ.fin v f h
      have hk := (G.mem f v).2 h
      have hroot : ∀ c, s.col f = c → c.isLead = true → G.par f = none := by
        intro c hc hl
        cases hf : G.par f with
        | none => rfl
        | some g => have := hG.inv.plain f g hf; rw [hc, hl] at this; cases this
      rcases ih f (by omega) with h2 | h2 | ⟨b, h2, h3 | h3⟩
      · exact Or.inr (Or.inl ((hC f (hroot _ h2 rfl) v h).2 h2))
      · cases hf : G.par f with
        | none => rcases hr f hf with h4 | ⟨b, -, h4⟩ <;> rw [h2] at h4 <;> cases h4
        | some g => exact Or.inr (Or.inl (hG.inv.endN f g hf h2 v hk))
      · have := (hC f (hroot _ h3 rfl) v h).1
        rw [h3] at this
        obtain ⟨b', h4⟩ | h4 : (∃ b', s.col v = .E b') ∨ s.col v = .En := by
          cases hc : s.col v <;> simp_all [Hue.isEnd]
        · rw [h4] at this
          refine Or.inr (Or.inr ⟨b, h2, Or.inr ?_⟩)
          rw [h4]; cases b <;> cases b' <;> simp_all [opp, Hue.ic]
        · exact Or.inr (Or.inl h4)
      · rcases hG.inv.endV f b h3 v hk with h4 | h4
        · exact Or.inr (Or.inr ⟨b, h2, Or.inr h4⟩)
        · exact Or.inr (Or.inl h4)

/-- **The verdict is the sign of the sum.** -/
theorem final_total [Fintype ι] {t : Hue} (hG : G.Good s) (hF : G.Final s t) :
    (∃ b, t = .T b ∧ 0 < sgn b * G.total s) ∨ (t = .Tn ∧ G.total s = 0) := by
  have h0 : ∀ v, s.col v = .ln ∨ s.col v = .En → G.wt G.svG s v = 0 := by
    intro v h; unfold Geo.wt Geo.svG; rcases h with h | h <;> rw [h] <;> simp [sv, Hue.ic]
  have h1 : ∀ v b, s.col v = .l b ∨ s.col v = .E b → G.wt G.svG s v = sgn b := by
    intro v b h; unfold Geo.wt Geo.svG; rcases h with h | h <;> rw [h] <;> simp [sv, Hue.ic]
  rcases hF.dec with ⟨b, rfl, ⟨x, hx, hxb⟩, h⟩ | ⟨rfl, h⟩
  · refine Or.inl ⟨b, rfl, ?_⟩
    have key := ended_tree (P := some b) hG hF.quiet hF.clear fun x hx => by
      rcases h x hx with h | h
      · exact Or.inr ⟨b, rfl, h⟩
      · exact Or.inl h
    unfold Geo.total
    rw [Finset.mul_sum]
    refine Finset.sum_pos' (fun v _ => ?_) ⟨x, Finset.mem_univ _, ?_⟩
    · rcases key _ v rfl with h | h | ⟨b', h2, h3⟩
      · rw [h0 v (Or.inl h)]; simp
      · rw [h0 v (Or.inr h)]; simp
      · cases h2; rw [h1 v b h3]; cases b <;> simp [sgn]
    · rw [h1 x b (Or.inl hxb)]; cases b <;> simp [sgn]
  · refine Or.inr ⟨rfl, ?_⟩
    have key := ended_tree (P := none) hG hF.quiet hF.clear fun x hx => Or.inl (h x hx)
    refine Finset.sum_eq_zero fun v _ => ?_
    rcases key _ v rfl with h | h | ⟨b', h2, -⟩
    · exact h0 v (Or.inl h)
    · exact h0 v (Or.inr h)
    · cases h2

/-! ### No deadlock -/

/-- A father of colour `gc` waits for its child of colour `fc`. -/
def waits (gc : Hue) : Hue → Bool
  | .c b => gc.isCanc || gc.isNull || (gc.isPass && gc.ic == some b)
  | .S _ => match gc with | .c _ | .l _ => true | _ => false
  | .n => !gc.isCanc && !gc.isEnd
  | .C => gc.isPass
  | .p b => gc.isPass && gc.ic == some b
  | .Cc => gc.isNull
  | .E _ => gc.isCanc || gc.isNull
  | _ => false

theorem chk_w_root : ∀ rc ∈ hues, rc.isLead = true → rc.isLe = false → ∀ qc ∈ hues,
    qc.isEnd = true ∨ legal rc qc = true → (rc = .lC → qc = .Cc ∨ qc.ic ≠ none) →
    rootH repaired rc qc = none → waits rc qc = true := by decide +kernel

theorem chk_w_node : ∀ gc ∈ hues, ∀ fc ∈ hues, waits gc fc = true → ∀ qc ∈ hues, qc.isEnd = false →
    legal fc qc = true → (fc = .C → qc = .Cc ∨ qc.ic ≠ none) →
    coreH repaired gc fc (.first qc) = none → waits fc qc = true := by decide +kernel

/-- The summaries without a child at work. -/
def noWork : Summ → Bool | .first _ => false | _ => true

theorem chk_w_leaf : ∀ gc ∈ hues, ∀ fc ∈ hues, waits gc fc = true → ∀ s ∈ summs, noWork s = true →
    (∀ b, fc = .E b → s.fits b = true) → coreH repaired gc fc s = none →
    fc = .C ∨ (fc = .n ∧ s ≠ .empty ∧ s ≠ .ended false false) ∨ (s = .empty ∧ fc.isPass = true) := by decide +kernel

theorem chk_w_ended : ∀ b, ∀ s ∈ summs, s.fits b = true →
    coreH repaired .C (.E b) s ≠ none ∧ coreH repaired .n (.E b) s ≠ none := by decide +kernel

/-- Below a father that waits for its child somebody acts. -/
theorem descend {D : ℕ} (hD : ∀ v, G.depth v ≤ D) (hG : G.Good s) : ∀ n f g, D - G.depth f = n →
    G.par f = some g → G.turn s.toTState g = some f → waits (s.col g) (s.col f) = true →
    ∃ u a, G.dec s.toTState u = some a := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro f g hn hf ht hw
    cases hd : G.dec s.toTState f with
    | some a => exact ⟨f, a, hd⟩
    | none =>
      have hne : s.col f ≠ .En := by intro h; rw [h] at hw; cases hw
      have hc : coreH repaired (s.col g) (s.col f) (summ ((G.kids f).map s.col)) = none := by
        cases h : coreH repaired (s.col g) (s.col f) (summ ((G.kids f).map s.col)) with
        | none => rfl
        | some a => rw [dec_iff.2 ⟨g, hf, hne, ht, h⟩] at hd; cases hd
      cases hfd : (G.kids f).find? (fun z => !(s.col z).isEnd) with
      | some q =>
        have hq := (G.mem f q).1 (List.mem_of_find?_eq_some hfd)
        have hqe : (s.col q).isEnd = false := by simpa using List.find?_some hfd
        have htq : G.turn s.toTState f = some q := by simp only [Forest.turn, hf]; exact turnOf_first hfd
        rw [summ_first hfd] at hc
        have := chk_w_node _ (mem_hues _) _ (mem_hues _) hw _ (mem_hues _) hqe (hG.leg q f hq hqe) (fun h => by
          obtain ⟨q', h1, h2⟩ := hG.pc f (by rw [h]; rfl)
          rw [htq] at h1; cases h1; exact h2) hc
        have h1 := G.depth_lt _ _ hq
        have h2 := hD q
        exact ih (D - G.depth q) (by omega) q f rfl hq htq this
      | none =>
        have hnw : noWork (summ ((G.kids f).map s.col)) = true := by
          by_cases hK : G.kids f = []
          · rw [hK]; rfl
          · rw [summ_ended hK hfd]; rfl
        have hE : ∀ q b, G.par q = some f → s.col q = .E b → G.turn s.toTState f = some q →
            s.col f = .C ∨ s.col f = .n → ∃ u a, G.dec s.toTState u = some a := by
          intro q b hq hqb htq hfc
          have h1 := chk_w_ended b _ (mem_summs _) ((fits_iff b).2 (hG.inv.endV q b hqb))
          have h2 : coreH repaired (s.col f) (s.col q) (summ ((G.kids q).map s.col)) ≠ none := by
            rw [hqb]; rcases hfc with h | h <;> rw [h]
            · exact h1.1
            · exact h1.2
          obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.1 h2
          exact ⟨q, a, dec_iff.2 ⟨f, hq, by rw [hqb]; simp, htq, ha⟩⟩
        rcases chk_w_leaf _ (mem_hues _) _ (mem_hues _) hw _ (mem_summs _) hnw (fun b hb =>
          (fits_iff b).2 (hG.inv.endV f b hb)) hc with h | ⟨h, h1, h2⟩ | ⟨h1, h2⟩
        · obtain ⟨q, h1, h2⟩ := hG.pc f (by rw [h]; rfl)
          have hq := (turn_par hf h1).1
          have he := all_end hfd q hq
          rcases h2 with h2 | h2
          · rw [h2] at he; cases he
          · obtain ⟨b, hb⟩ : ∃ b, s.col q = .E b := by cases hc : s.col q <;> simp_all [Hue.isEnd, Hue.ic]
            exact hE q b ((G.mem f q).1 hq) hb h1 (Or.inl h)
        · have hK : G.kids f ≠ [] := by intro hK; rw [hK] at h1; exact h1 rfl
          have hex : ∃ z ∈ G.kids f, s.col z ≠ .En := by
            by_contra hno
            push Not at hno
            apply h2
            rw [summ_ended hK hfd]
            have : ∀ b, ((G.kids f).map s.col).any (· == .E b) = false := by
              intro b
              simp only [List.any_map, List.any_eq_false]
              intro z hz; simp [hno z hz]
            rw [this, this]
          obtain ⟨z, hz, hzn⟩ := hex
          cases hq : (G.kids f).find? (fun z => !(s.col z == .En)) with
          | none => have := List.find?_eq_none.1 hq z hz; simp [hzn] at this
          | some q =>
            have hqk := List.mem_of_find?_eq_some hq
            have hqn := List.find?_some hq
            have he := all_end hfd q hqk
            obtain ⟨b, hb⟩ : ∃ b, s.col q = .E b := by cases hc : s.col q <;> simp_all [Hue.isEnd]
            refine hE q b ((G.mem f q).1 hqk) hb ?_ (Or.inr h)
            simp only [Forest.turn, hf, turnOf, h, hfd]
            exact hq
        · exfalso
          have hK : G.kids f = [] := by
            by_contra hK; rw [summ_ended hK hfd] at h1; cases h1
          cases hcf : s.col f with
          | p b => exact hG.pk f b hcf hK
          | lp b => rw [hcf] at hw; cases hw
          | _ => rw [hcf] at h2; cases h2

/-- All leaders are contracted and have left `cl,e`, and all their children are contracted. -/
structure Geo.Rest (G : Geo ι) (s : SState ι) : Prop where
  ptr : ∀ x, s.ptr x = none
  le : ∀ x, G.par x = none → (s.col x).isLe = false
  out : ∀ v, s.out v = false

/-- Situations in which a Look of `u` certainly yields an effective decision. -/
inductive Geo.Must (G : Geo ι) (s : SState ι) (u : ι) : Prop
  | node (a : Hue) (h : G.dec s.toTState u = some a)
  | root (q : ι) (x : Hue × Bool) (hr : G.par u = none) (hp : s.ptr u = some q)
      (h : rootH repaired (s.col u) (s.col q) = some x)
  | back (h : s.out u = true) (hl : ∀ x, G.par x = none → (s.col x).isLe = false)
  | up (b : Bool) (h : s.col u = .le b) (hr : G.par u = none) (hp : ∀ x, s.ptr x = none)
  | ans (x : ι) (a : Hue) (hr : G.par u = none) (hp : s.ptr x = some u) (h : ansH (s.col x) (s.col u) = some a)
  | work (hR : G.Rest s) (hr : G.par u = none) (q : ι) (hq : G.par q = some u) (hc : (s.col q).isOrd = true)
  | reopen (hR : G.Rest s) (hr : G.par u = none) (hq : ∀ q, G.par q = some u → (s.col q).isEnd = true)
      (hc : ¬ G.ClearAt s u)
  | pair (hR : G.Rest s) (hQ : G.Quiet s) (hC : G.Clear s) (hr : G.par u = none) (a : ι) (b : Bool)
      (hra : G.par a = none) (hau : a ≠ u) (hc : s.col u = .l b) (hca : s.col a = .l (!b))
      (hth : ∀ y, G.par y = none → y ≠ u → y ≠ a → s.col y = .ln ∨ s.col y = .l (!b))

theorem chk_pair_act : ∀ xc ∈ hues, ∀ c ∈ hues, pairOk xc c = true →
    ansH xc c ≠ none ∨ rootH repaired xc c ≠ none := by decide +kernel

theorem third {α : Type} {a b c x y z w : α} (hx : x = a ∨ x = b ∨ x = c) (hy : y = a ∨ y = b ∨ y = c)
    (hz : z = a ∨ z = b ∨ z = c) (hw : w = a ∨ w = b ∨ w = c) (h : x ≠ y) (h1 : z ≠ x) (h2 : z ≠ y)
    (h3 : w ≠ x) (h4 : w ≠ y) : z = w := by
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;> first | exact absurd rfl h | skip
  all_goals
    rcases hz with rfl | rfl | rfl <;> first | exact absurd rfl h1 | exact absurd rfl h2 | skip
    rcases hw with rfl | rfl | rfl <;> first | exact absurd rfl h3 | exact absurd rfl h4 | rfl

omit [DecidableEq ι] in
theorem root3 {x : ι} (h : G.par x = none) : x = G.top ∨ x = G.nx G.top ∨ x = G.nx (G.nx G.top) := by
  rcases (G.roots x).1 h with h | ⟨-, h | h⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

/-- If all children of the leaders have ended, then all non-leaders have. -/
theorem quiet_of (hG : G.Good s) (hl : ∀ x, G.par x = none → (s.col x).isLe = false) (ho : ∀ v, s.out v = false)
    (hk : ∀ x q, G.par x = none → G.par q = some x → (s.col q).isEnd = true) : G.Quiet s := by
  refine ⟨hl, ho, ?_⟩
  have : ∀ n v f, G.depth v = n → G.par v = some f → (s.col v).isEnd = true := by
    intro n
    induction n with
    | zero => intro v f hv hf; have := G.depth_lt _ _ hf; omega
    | succ n ih =>
      intro v f hv hf
      have hd := G.depth_lt _ _ hf
      cases hg : G.par f with
      | none => exact hk f v hg hf
      | some g =>
        have h1 := ih f g (by omega) hg
        have hm := (G.mem f v).2 hf
        cases hc : s.col f <;> rw [hc] at h1 <;> try cases h1
        · rcases hG.inv.endV f _ hc v hm with h | h <;> rw [h] <;> rfl
        · rw [hG.inv.endN f g hg hc v hm]; rfl
  exact fun v f h => this _ v f rfl h

/-- The colours of contracted leaders. -/
theorem lead_col (hG : G.Good s) (hR : G.Rest s) (x : ι) (hx : G.par x = none) :
    s.col x = .ln ∨ ∃ b, s.col x = .l b := by
  have h1 := hG.rn x hx (hR.ptr x)
  have h2 := hR.le x hx
  rcases hG.rk x hx with h | h
  · cases hc : s.col x <;> simp_all [Hue.isLead, Hue.isLe]
  · obtain ⟨y, hy⟩ := hG.rc x hx h; rw [hR.ptr] at hy; cases hy

/-- When all is quiet, the leaders can decide or two of them cancel. -/
theorem lead_act (hR : G.Rest s) (hQ : G.Quiet s) (hC : G.Clear s)
    (hcol : ∀ x, G.par x = none → s.col x = .ln ∨ ∃ b, s.col x = .l b) :
    (∃ t, G.Final s t) ∨ ∃ u, G.Must s u := by
  have hp := hR.ptr
  by_cases h1 : ∃ x b, G.par x = none ∧ s.col x = .l b
  · obtain ⟨x, b, hx, hxb⟩ := h1
    by_cases h2 : ∃ y, G.par y = none ∧ s.col y = .l (!b)
    · right
      obtain ⟨y, hy, hyb⟩ := h2
      have hxy : x ≠ y := by rintro rfl; rw [hxb] at hyb; cases b <;> cases hyb
      -- a third leader
      have h3 : ∀ z, G.par z = none → z ≠ x → z ≠ y → ∀ z', G.par z' = none → z' ≠ x → z' ≠ y → z' = z := by
        intro z hz a1 a2 z' hz' a3 a4
        exact (third (root3 hx) (root3 hy) (root3 hz) (root3 hz') hxy a1 a2 a3 a4).symm
      by_cases h4 : ∃ z, G.par z = none ∧ z ≠ x ∧ z ≠ y ∧ s.col z = .l b
      · obtain ⟨z, hz, a1, a2, hzb⟩ := h4
        refine ⟨y, .pair hR hQ hC hy x (!b) hx hxy hyb (by rw [hxb]; simp) fun w hw b1 b2 => ?_⟩
        rw [h3 z hz a1 a2 w hw b2 b1, hzb]; simp
      · refine ⟨x, .pair hR hQ hC hx y b hy hxy.symm hxb hyb fun w hw b1 b2 => ?_⟩
        rcases hcol w hw with h | ⟨b', h⟩
        · exact Or.inl h
        · right
          by_cases hb : b' = b
          · subst hb; exact absurd ⟨w, hw, b1, b2, h⟩ h4
          · rw [h]; cases b <;> cases b' <;> simp_all
    · left
      refine ⟨.T b, hQ, hC, hp, Or.inl ⟨b, rfl, ⟨x, hx, hxb⟩, fun y hy => ?_⟩⟩
      rcases hcol y hy with h | ⟨b', h⟩
      · exact Or.inr h
      · left
        by_cases hb : b' = b
        · rw [h, hb]
        · exact absurd ⟨y, hy, by rw [h]; cases b <;> cases b' <;> simp_all⟩ h2
  · left
    exact ⟨.Tn, hQ, hC, hp, Or.inr ⟨rfl, fun y hy => (hcol y hy).resolve_right fun ⟨b, h⟩ => h1 ⟨y, b, hy, h⟩⟩⟩

/-- **No deadlock**: the leaders can decide, or somebody has an effective decision. -/
theorem progress {D : ℕ} (hD : ∀ v, G.depth v ≤ D) (hG : G.Good s) :
    (∃ t, G.Final s t) ∨ ∃ u, G.Must s u := by
  by_cases hp : ∃ x q, s.ptr x = some q
  · right
    obtain ⟨x, q, hp⟩ := hp
    have hrx : G.par x = none := by
      cases hx : G.par x with
      | none => rfl
      | some f => rw [hG.nptr x f hx] at hp; cases hp
    rcases hG.rp x q hp with ⟨hq, -⟩ | ⟨hq, -, -, -, -, hpk, -⟩
    · cases h : rootH repaired (s.col x) (s.col q) with
      | some y => exact ⟨x, .root q y hrx hp h⟩
      | none =>
        have hl := (hG.rk x hrx).resolve_right (hG.rs x q hp).2
        have hw := chk_w_root _ (mem_hues _) hl (hG.rs x q hp).1 _ (mem_hues _) (edge_legal hG hq) (fun h => by
          obtain ⟨q', h1, h2⟩ := hG.pc x (by rw [h]; rfl)
          rw [turn_root hrx, hp] at h1; cases h1; exact h2) h
        obtain ⟨u, a, h⟩ := descend hD hG _ q x rfl hq (by rw [turn_root hrx, hp]) hw
        exact ⟨u, .node a h⟩
    · rcases chk_pair_act _ (mem_hues _) _ (mem_hues _) hpk with h | h
      · obtain ⟨a, h⟩ := Option.ne_none_iff_exists'.1 h
        exact ⟨q, .ans x a hq hp h⟩
      · obtain ⟨a, h⟩ := Option.ne_none_iff_exists'.1 h
        exact ⟨x, .root q a hrx hp h⟩
  have hp : ∀ x, s.ptr x = none := fun x => by
    cases h : s.ptr x with
    | none => rfl
    | some q => exact absurd ⟨x, q, h⟩ hp
  by_cases hl : ∃ x, G.par x = none ∧ (s.col x).isLe = true
  · obtain ⟨x, hx, h⟩ := hl
    obtain ⟨b, hb⟩ : ∃ b, s.col x = .le b := by cases hc : s.col x <;> simp_all [Hue.isLe]
    exact Or.inr ⟨x, .up b hb hx hp⟩
  have hl : ∀ x, G.par x = none → (s.col x).isLe = false := fun x hx => by
    cases h : (s.col x).isLe with
    | false => rfl
    | true => exact absurd ⟨x, hx, h⟩ hl
  by_cases ho : ∃ v, s.out v = true
  · obtain ⟨v, hv⟩ := ho
    exact Or.inr ⟨v, .back hv hl⟩
  have ho : ∀ v, s.out v = false := fun v => by
    cases h : s.out v with
    | false => rfl
    | true => exact absurd ⟨v, h⟩ ho
  have hR : G.Rest s := ⟨hp, hl, ho⟩
  by_cases hk : ∃ x q, G.par x = none ∧ G.par q = some x ∧ (s.col q).isOrd = true
  · obtain ⟨x, q, hx, hq, h⟩ := hk
    exact Or.inr ⟨x, .work hR hx q hq h⟩
  have hk : ∀ x q, G.par x = none → G.par q = some x → (s.col q).isEnd = true := fun x q hx hq =>
    (root_kids hG hx (hp x) hq).resolve_right fun h => hk ⟨x, q, hx, hq, h⟩
  by_cases hC : ∃ x, G.par x = none ∧ ¬ G.ClearAt s x
  · obtain ⟨x, hx, h⟩ := hC
    exact Or.inr ⟨x, .reopen hR hx (fun q => hk x q hx) h⟩
  have hC : G.Clear s := fun x hx => by_contra fun h => hC ⟨x, hx, h⟩
  have hQ : G.Quiet s := quiet_of hG hl ho hk
  exact lead_act hR hQ hC (lead_col hG hR)

end MobilityMatters.Survey.ConsensusAmoebots.Qtmc

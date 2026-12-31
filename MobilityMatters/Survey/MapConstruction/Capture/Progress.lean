module

public import MobilityMatters.Survey.MapConstruction.Capture.Phase
public import Mathlib.Order.Prod.Lex.Basic

@[expose] public section

/-!
# Explore-and-Capture: every event keeps the invariant and lowers a rank

Hub task 6810.  `StepOK`: an event of an agent before COMPLETE-MAP keeps the invariant of `Phase.lean`
and changes nothing (a wait) or lowers the rank of the agent (phase, step, what is left of the walk).

| [Das2007Map] | Lean | status |
|---|---|---|
| Lemma 3.1, p.39 and Observation 6.1, p.46: the search in one phase, among agents in other phases | `step_start`, `step_look`, `step_try` | PROVED |
| p.45, STEP 2 | `step_tokw` | PROVED |
| pp.45-46, STEP 3 | `step_cmp`, `step_far`, `step_ret` | PROVED |
| p.46, a defeated agent writes DEFEATED and goes home | `step_dfw`, `step_home` | PROVED |
| all of them together | `step_ok`, `inv_init` | PROVED |
-/

namespace MobilityMatters.Survey.MapConstruction.Capture

open MergeTree

variable {n k : ℕ}

/-! ## The rank -/

/-- A program is a part of another. -/
inductive PSub : Prog → Prog → Prop where
  | go (p : ℕ) (P : Prog) : PSub P (.go p P)
  | put (s : Sym) (P : Prog) : PSub P (.put s P)
  | read (g : Finset Sym → Prop) (f : Finset Sym → Prog) (B : Finset Sym) : PSub (f B) (.read g f)

theorem PSub.wf : WellFounded PSub := ⟨fun P => by
  induction P with
  | stop m => exact ⟨_, fun Q h => nomatch h⟩
  | go p P ih => exact ⟨_, fun Q h => by cases h; exact ih⟩
  | put s P ih => exact ⟨_, fun Q h => by cases h; exact ih⟩
  | read g f ih => exact ⟨_, fun Q h => by cases h; exact ih _⟩⟩

/-- Phases left, step of the phase, what is left of the step. -/
abbrev R3 := ℕ ×ₗ ℕ ×ₗ ℕ

/-- An element of `R3`. -/
def r3 (a b c : ℕ) : R3 := toLex (a, toLex (b, c))

theorem r3_lt {a b c a' b' c' : ℕ} :
    r3 a b c < r3 a' b' c' ↔ a < a' ∨ a = a' ∧ (b < b' ∨ b = b' ∧ c < c') := by
  unfold r3; rw [Prod.Lex.toLex_lt_toLex, Prod.Lex.toLex_lt_toLex]

/-- The rank of a state, with at most `K` phases and `D` ports. -/
def rk (K D : ℕ) : St → Prog ⊕ R3
  | .start r => .inr (r3 (K + 1 - r) 9 0)
  | .look r st c acc => .inr (r3 (K + 1 - r) 8
      (3 * (D - np acc) + if st.head?.map Prod.fst = some c then 2 else 1))
  | .try r _ _ acc => .inr (r3 (K + 1 - r) 8 (3 * (D - np acc)))
  | .tokw r _ l => .inr (r3 (K + 1 - r) 7 l.length)
  | .cmp r _ _ l _ => .inr (r3 (K + 1 - r) 6 (3 * l.length))
  | .far r _ _ _ _ l _ => .inr (r3 (K + 1 - r) 6 (3 * l.length + 2))
  | .ret r _ _ _ _ l _ => .inr (r3 (K + 1 - r) 6 (3 * l.length + 1))
  | .dfw r t _ => .inr (r3 (K + 1 - r) 5 t.length)
  | .home l => .inr (r3 0 1 l.length)
  | .post P => .inl P

/-- The order of the ranks. -/
abbrev Rk : Prog ⊕ R3 → Prog ⊕ R3 → Prop := Sum.Lex PSub (· < ·)

theorem Rk.wf : WellFounded Rk := Sum.lex_wf PSub.wf wellFounded_lt

/-! ## What an event has to do -/

/-- An event of `i` before COMPLETE-MAP keeps the invariant, writes nothing for COMPLETE-MAP, and
changes nothing or lowers the rank; at the end the agent is passive at its homebase, or it is there
with a list of all nodes. -/
structure StepOK (G : MapGraph n) (home : Fin k → Fin n) (K : ℕ) (a a' : ACfg n k) (i : Fin k) :
    Prop where
  inv : Inv G home a'
  fin : ∀ v, (a'.bd v).fin = (a.bd v).fin
  rk : a' = a ∨ Rk (rk K (Fintype.card (Darts G)) (a'.st i)) (rk K (Fintype.card (Darts G)) (a.st i))
  post : ∀ P, a'.st i = .post P →
    (P = passive [] ∧ a'.loc i = home i ∧ (nodesOf (a'.gh i (a'.ph i))).length ≠ n ∧
      a'.mv i ≤ 7 * bud a' i (a'.ph i + 1)) ∨
    (P = complete ((a'.gh i (a'.ph i)).map (proj G)) ∧ a'.loc i = home i ∧
      Expl G home (home i) (a'.gh i (a'.ph i)) ∧ (nodesOf (a'.gh i (a'.ph i))).length = n ∧
      a'.mv i + 4 * dl (a'.gh i (a'.ph i)) ≤ 7 * bud a' i (a'.ph i + 1))

section steps

variable {G : MapGraph n} {home : Fin k → Fin n} {a : ACfg n k} {i : Fin k}

theorem Ext.of_eq {a a' : ACfg n k} (h1 : a'.bd = a.bd) (h2 : a'.gh = a.gh) (h3 : a'.br = a.br) :
    Ext a a' :=
  ⟨fun v => by rw [h1], fun v s h => by rw [h1]; exact h, fun j r κ h => by rw [h2]; exact h,
    fun j r d h => by rw [h3]; exact h⟩

/-- An event that changes no board and nothing recorded. -/
theorem Inv.quiet (h : Inv G home a) (h1 : (astep G home a i).bd = a.bd)
    (h2 : (astep G home a i).gh = a.gh) (h3 : (astep G home a i).br = a.br)
    (h4 : (astep G home a i).ph = a.ph)
    (hS : SInv G home a i ((astep G home a i).st i) ((astep G home a i).loc i)
      ((astep G home a i).ent i) ((astep G home a i).mv i)) : Inv G home (astep G home a i) := by
  have hE := Ext.of_eq h1 h2 h3
  refine h.upd i hE ?_ ((h.own i).mono hE (by rw [h2]) (by rw [h3]) (by rw [h4]))
    (hS.mono hE (by rw [h2]) (by rw [h3]) (by rw [h4]))
  exact h.glob.sym hE h2 h4 (fun v => by rw [h1]) (fun v => by rw [h1])
    fun v s hs => Or.inl (by rwa [h1] at hs)

theorem Ext.of_put {a a' : ACfg n k} {v : Fin n} {s : CSym}
    (h1 : a'.bd = Function.update a.bd v ((a.bd v).put s)) (h2 : a'.gh = a.gh)
    (h3 : ∀ j r d, a.br j r = some d → a'.br j r = some d) :
    Ext a a' ∧ (∀ u, (a'.bd u).mark = (a.bd u).mark) ∧
      (∀ u, (a'.bd u).isHome = (a.bd u).isHome) ∧ (∀ u, (a'.bd u).fin = (a.bd u).fin) ∧
      s ∈ (a'.bd v).sy ∧ ∀ u s', s' ∈ (a'.bd u).sy → s' ∈ (a.bd u).sy ∨ u = v ∧ s' = s := by
  have hu : ∀ u, u ≠ v → a'.bd u = a.bd u := fun u hu => by rw [h1, Function.update_of_ne hu]
  have hv : a'.bd v = (a.bd v).put s := by rw [h1, Function.update_self]
  have hm : ∀ u, (a'.bd u).mark = (a.bd u).mark := fun u => by
    by_cases h : u = v
    · subst h; rw [hv]; rfl
    · rw [hu u h]
  refine ⟨⟨fun u => (hm u).ge, fun u s' hs => ?_, fun j r κ h => by rw [h2]; exact h, h3⟩, hm,
    fun u => ?_, fun u => ?_, by rw [hv]; exact Finset.mem_insert_self _ _, fun u s' hs => ?_⟩
  · by_cases h : u = v
    · subst h; rw [hv]; exact Finset.mem_insert_of_mem hs
    · rw [hu u h]; exact hs
  · by_cases h : u = v
    · subst h; rw [hv]; rfl
    · rw [hu u h]
  · by_cases h : u = v
    · subst h; rw [hv]; rfl
    · rw [hu u h]
  · by_cases h : u = v
    · subst h; rw [hv] at hs
      rcases Finset.mem_insert.1 hs with h' | h'
      · exact Or.inr ⟨rfl, h'⟩
      · exact Or.inl h'
    · rw [hu u h] at hs; exact Or.inl hs

/-- An event that writes one symbol. -/
theorem Inv.put (h : Inv G home a) {s : CSym}
    (h1 : (astep G home a i).bd = Function.update a.bd (a.loc i) ((a.bd (a.loc i)).put s))
    (h2 : (astep G home a i).gh = a.gh) (h3 : (astep G home a i).br = a.br)
    (h4 : (astep G home a i).ph = a.ph) (hs : SymOK G a (a.loc i) s)
    (hS : Ext a (astep G home a i) → s ∈ ((astep G home a i).bd (a.loc i)).sy →
      SInv G home (astep G home a i) i ((astep G home a i).st i) ((astep G home a i).loc i)
      ((astep G home a i).ent i) ((astep G home a i).mv i)) : Inv G home (astep G home a i) := by
  obtain ⟨hE, hm, hh, -, hin, hold⟩ := Ext.of_put h1 h2 (fun j r d h => by rw [h3]; exact h)
  refine h.upd i hE ?_ ((h.own i).mono hE (by rw [h2]) (by rw [h3]) (by rw [h4])) (hS hE hin)
  refine h.glob.sym hE h2 h4 hm hh fun v s' hs' => (hold v s' hs').imp id ?_
  rintro ⟨rfl, rfl⟩
  cases s' with
  | tok r N H => simpa only [SymOK, In, h2] using hs
  | add r => simpa only [SymOK, h3] using hs
  | df r =>
    obtain ⟨j, h5, h6⟩ := hs
    exact ⟨j, hE.gh _ _ _ h5, by rw [h3]; exact h6.imp id (Hi.mono hE)⟩

/-- The move of an entry of a walk. -/
theorem dest_mvI (x : GItem n k) (hx : VK G x.2) (e : Option ℕ) :
    (dest G (src home x.2) e (mvI (proj G x))).1 = tgt G home x ∧
      (dest G (src home x.2) e (mvI (proj G x))).2.2 ≤ dl [x] := by
  obtain ⟨b, κ⟩ := x
  cases κ with
  | node v => cases b <;> simp [proj, mvI, dest, tgt]
  | hom v => cases b <;> simp [proj, mvI, dest, tgt]
  | dart d =>
    cases b with
    | false => simp [proj, mvI, dest, tgt]
    | true =>
      have := port_opp G hx
      simp [proj, mvI, dest, tgt, src, this]

theorem Reg.src_in {h e : Fin n} {g : List (GItem n k)} (hr : Reg G home h g e) {x : GItem n k}
    (hx : x ∈ g) : Key.node (src home x.2) ∈ keys g ∧ VK G x.2 := by
  have hx' : x.2 ∈ keys g := List.mem_map_of_mem hx
  obtain ⟨b, κ⟩ := x
  cases κ with
  | node v => exact ⟨hx', trivial⟩
  | hom j => exact ⟨(hr.hom j).1 hx', trivial⟩
  | dart d => exact ⟨(hr.valid d hx').2, (hr.valid d hx').1⟩

theorem dl_cons (x : GItem n k) (l : List (GItem n k)) : dl (x :: l) = dl [x] + dl l := by
  rw [← dl_append]; rfl

/-- The way back from the far end of the edge `d`. -/
theorem dest_back {d : Fin n × ℕ} (hd : d.2 < G.deg d.1) (e : Option ℕ) :
    dest G (opp G d).1 e (.go (opp G d).2) = (d.1, some d.2, 1) := by
  simp [dest, port_back G hd]

theorem dest_out {d : Fin n × ℕ} (hd : d.2 < G.deg d.1) (e : Option ℕ) :
    dest G d.1 e (.go d.2) = ((opp G d).1, some (opp G d).2, 1) := by
  simp [dest, port_opp G hd]

/-! ## EXPLORE -/

/-- The territory of `i` in its last phase grows, by a port or by a node. -/
theorem Inv.grow (h : Inv G home a) (X : List (GItem n k)) (hbr0 : a.br i (a.ph i) = none)
    (h1 : ∀ v, ((astep G home a i).bd v).sy = (a.bd v).sy ∧
      ((astep G home a i).bd v).isHome = (a.bd v).isHome)
    (h2 : (astep G home a i).gh = Function.update a.gh i
      (Function.update (a.gh i) (a.ph i) (a.gh i (a.ph i) ++ X)))
    (h3 : (astep G home a i).br = a.br) (h4 : (astep G home a i).ph = a.ph)
    (hmk : ∀ v, ((astep G home a i).bd v).mark = (a.bd v).mark ∨ (a.bd v).mark < a.ph i ∧
      ((astep G home a i).bd v).mark = a.ph i ∧ Key.node v ∈ keys X)
    (hnode : ∀ v, Key.node v ∈ keys X → (a.bd v).mark < a.ph i ∧
      ((astep G home a i).bd v).mark = a.ph i)
    (hdart : ∀ d, Key.dart d ∈ keys X → a.ph i ≤ ((astep G home a i).bd (opp G d).1).mark)
    (hnf : ¬ Full G (a.gh i (a.ph i)))
    (hS : SInv G home (astep G home a i) i ((astep G home a i).st i) ((astep G home a i).loc i)
      ((astep G home a i).ent i) ((astep G home a i).mv i)) : Inv G home (astep G home a i) := by
  have hgi : (astep G home a i).gh i (a.ph i) = a.gh i (a.ph i) ++ X := by rw [h2]; simp
  have hgo : ∀ j r, j ≠ i ∨ r ≠ a.ph i → (astep G home a i).gh j r = a.gh j r := by
    intro j r hc
    rw [h2]
    by_cases hj : j = i
    · subst hj; simp [hc.resolve_left (by simp)]
    · simp [hj]
  have hkey : ∀ κ, κ ∈ keys ((astep G home a i).gh i (a.ph i)) ↔
      κ ∈ keys (a.gh i (a.ph i)) ∨ κ ∈ keys X := by intro κ; rw [hgi]; simp [keys]
  have hE : Ext a (astep G home a i) := by
    refine ⟨fun v => ?_, fun v s hs => by rw [(h1 v).1]; exact hs, fun j r κ hκ => ?_,
      fun j r d hd => by rw [h3]; exact hd⟩
    · rcases hmk v with h' | ⟨h5, h6, -⟩
      · exact h'.ge
      · omega
    · by_cases hc : j ≠ i ∨ r ≠ a.ph i
      · rw [hgo j r hc]; exact hκ
      · push Not at hc
        obtain ⟨rfl, rfl⟩ := hc
        exact (hkey κ).2 (Or.inl hκ)
  have hO := h.own i
  refine h.upd i hE (h.glob.grow hE i (a.ph i) hO.one (by rw [h4]) (fun j => by rw [h4]) h3 hgo
    (fun v hv => ?_) (fun v => (h1 v).2) (fun v => (h1 v).1) (fun v hv => ?_) (fun d hd => ?_)
    fun _ _ => hnf) ⟨by rw [h4]; exact hO.one, fun r hr1 hr2 => ?_, fun r d hd => ?_,
      fun r hr => ?_⟩ hS
  · rcases hmk v with h' | ⟨-, h6, h7⟩
    · exact absurd h' hv
    · exact ⟨(hkey _).2 (Or.inr h7), h6⟩
  · exact ((hkey _).1 hv).imp id (hnode v)
  · exact ((hkey _).1 hd).imp id (hdart d)
  · rw [h4] at hr2
    obtain ⟨h5, h6⟩ := hO.past r hr1 hr2
    exact ⟨h5.mono hE (hgo _ _ (Or.inr (by omega))) Or.inl, h6.mono hE⟩
  · rw [h3] at hd
    have := (hO.bridge r d hd).1
    rw [this, hbr0] at hd
    cases hd
  · rw [h4] at hr
    have := hO.one
    rw [hgo _ _ (Or.inr (by omega))]
    exact hO.nil r hr

theorem step_look (h : Inv G home a) (K : ℕ) {r : ℕ} {st : List (ℕ × ℕ)}
    {c : ℕ} {acc : List Item} (hs : a.st i = .look r st c acc) :
    StepOK G home K a (astep G home a i) i := by
  have hS := h.st i
  rw [hs] at hS
  obtain ⟨rfl, hb, hl, hm⟩ := hS
  have hnp : np acc = dl (a.gh i (a.ph i)) := by rw [hl.acc_eq, np_proj]
  by_cases hc : c < G.deg (a.loc i)
  · by_cases hq : st.head?.map Prod.fst = some c
    · -- the port back to the parent is skipped
      have e : (astep G home a i).st i = .look (a.ph i) st (c + 1) acc ∧
          (astep G home a i).loc i = a.loc i ∧ (astep G home a i).mv i = a.mv i ∧
          (astep G home a i).bd = a.bd ∧ (astep G home a i).gh = a.gh ∧
          (astep G home a i).br = a.br ∧ (astep G home a i).ph = a.ph := by
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
          (cases st with
            | nil => simp at hq
            | cons x st =>
              have hq' : x.1 = c := by simpa using hq
              simp [astep, hs, cact, gx, gb, gp, hc, hq', dest])
      obtain ⟨e1, e2, e3, e4, e5, e6, e7⟩ := e
      refine ⟨h.quiet e4 e5 e6 e7 (by rw [e1, e2, e3]; exact ⟨rfl, hb, hl.skip hq, hm⟩),
        fun v => by rw [e4], Or.inr ?_, fun P hP => by rw [e1] at hP; cases hP⟩
      rw [e1, hs]
      refine .inr (r3_lt.2 (Or.inr ⟨rfl, Or.inr ⟨rfl, ?_⟩⟩))
      rw [ite_eq_left hq, ite_eq_right (by rw [hq]; simp)]
      omega
    · -- the port `c` is tried
      have hp := port_opp G (d := (a.loc i, c)) hc
      simp only at hp
      have e : (astep G home a i).st i = .try (a.ph i) st c acc ∧
          (astep G home a i).loc i = (opp G (a.loc i, c)).1 ∧
          (astep G home a i).ent i = some (opp G (a.loc i, c)).2 ∧
          (astep G home a i).mv i = a.mv i + 1 ∧
          (astep G home a i).bd = a.bd ∧ (astep G home a i).gh = a.gh ∧
          (astep G home a i).br = a.br ∧ (astep G home a i).ph = a.ph := by
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
          (cases st <;> simp_all [astep, cact, gx, gb, gp, dest])
      obtain ⟨e1, e2, e2', e3, e4, e5, e6, e7⟩ := e
      refine ⟨h.quiet e4 e5 e6 e7 ?_,
        fun v => by rw [e4], Or.inr ?_, fun P hP => by rw [e1] at hP; cases hP⟩
      · rw [e1, e2, e2', e3]
        exact ⟨rfl, hb, a.loc i, hl, hc, hq, rfl, rfl, by omega⟩
      · rw [e1, hs]
        refine .inr (r3_lt.2 (Or.inr ⟨rfl, Or.inr ⟨rfl, ?_⟩⟩))
        rw [ite_eq_right hq]; omega
  · cases st with
    | nil =>
      -- EXPLORE ends
      obtain ⟨hv, hx⟩ := hl.finish hc
      have hbud := bud_succ a i (a.ph i)
      have hacc := hl.acc_eq
      have e : (astep G home a i).st i = (if nodeCount acc = n then .post (complete acc)
          else .tokw (a.ph i) acc acc) ∧
          (astep G home a i).loc i = a.loc i ∧ (astep G home a i).mv i = a.mv i ∧
          (astep G home a i).bd = a.bd ∧ (astep G home a i).gh = a.gh ∧
          (astep G home a i).br = a.br ∧ (astep G home a i).ph = a.ph := by
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [astep, hs, cact, gx, gb, gp, hc, dest]
      obtain ⟨e1, e2, e3, e4, e5, e6, e7⟩ := e
      have hnc : nodeCount acc = (nodesOf (a.gh i (a.ph i))).length := by
        rw [hacc, nodeCount_proj]
      by_cases hn : nodeCount acc = n
      · rw [ite_eq_left hn] at e1
        refine ⟨h.quiet e4 e5 e6 e7 (by rw [e1]; exact Or.inr ⟨hx, hnc ▸ hn⟩), fun v => by rw [e4],
          Or.inr (by rw [e1, hs]; exact .sep _ _), fun P hP => Or.inr ?_⟩
        rw [e1] at hP
        cases hP
        rw [e7, e5, e2, e3, bud_congr (a := a) (by rw [e5])]
        exact ⟨by rw [hacc], hv, hx, hnc ▸ hn, by omega⟩
      · rw [ite_eq_right hn] at e1
        refine ⟨h.quiet e4 e5 e6 e7 ?_, fun v => by rw [e4], Or.inr ?_,
          fun P hP => by rw [e1] at hP; cases hP⟩
        · rw [e1, e2, e3]
          exact ⟨rfl, hb, hx, hnc ▸ hn, hacc, [], a.gh i (a.ph i), rfl, hacc, by
            rw [hv]; exact hx.reg.tour, by simp, by omega⟩
        · rw [e1, hs]
          exact .inr (r3_lt.2 (Or.inr ⟨rfl, Or.inl (by omega)⟩))
    | cons x st =>
      -- back to the parent
      obtain ⟨q, p⟩ := x
      obtain ⟨u, hp, hu, hnew, hl'⟩ := hl.pop hc
      have hqd : q < G.deg (a.loc i) := (G.exists_port _ _).1 (by rw [hp]; rfl)
      have ho : opp G (a.loc i, q) = (u, p) := opp_of_port G hp
      have e : (astep G home a i).st i = .look (a.ph i) st (p + 1) (acc ++ [.tree q p]) ∧
          (astep G home a i).loc i = u ∧ (astep G home a i).mv i = a.mv i + 1 ∧
          (astep G home a i).bd = a.bd ∧ (astep G home a i).gh = Function.update a.gh i
            (Function.update (a.gh i) (a.ph i) (a.gh i (a.ph i) ++ [(true, .dart (a.loc i, q))])) ∧
          (astep G home a i).br = a.br ∧ (astep G home a i).ph = a.ph := by
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [astep, hs, cact, gx, gb, gp, hc, dest, hp]
      obtain ⟨e1, e2, e3, e4, e5, e6, e7⟩ := e
      have hgi : (astep G home a i).gh i (a.ph i) =
          a.gh i (a.ph i) ++ [(true, .dart (a.loc i, q))] := by rw [e5]; simp
      have hbud : bud (astep G home a i) i (a.ph i) = bud a i (a.ph i) :=
        Finset.sum_congr rfl fun r hr => by
          rw [e5, Function.update_self, Function.update_of_ne (Finset.mem_range.1 hr).ne]
      refine ⟨h.grow _ hb (fun v => by rw [e4]; exact ⟨rfl, rfl⟩) e5 e6 e7
        (fun v => by rw [e4]; exact Or.inl rfl) (fun v hv => by simp [keys] at hv)
        (fun d hd => ?_) (fun hf => hnew (hf _ hqd hl.here)) ?_, fun v => by rw [e4], Or.inr ?_,
        fun P hP => by rw [e1] at hP; cases hP⟩
      · simp only [keys, List.map_cons, List.map_nil, List.mem_singleton, Key.dart.injEq] at hd
        subst hd
        rw [e4, ho]
        exact (h.glob.pos i _ u hu).2.2
      · rw [e1, e2, e3]
        simp only [SInv, e7, e6, hgi, hbud]
        exact ⟨trivial, hb, hl', by simp; omega⟩
      · have hdl := hl'.reg.dl_le
        rw [e1, hs]
        refine .inr (r3_lt.2 (Or.inr ⟨rfl, Or.inr ⟨rfl, ?_⟩⟩))
        rw [hl'.acc_eq, np_proj, hnp]
        simp only [dl_append, dl_dart, dl_nil] at hdl ⊢
        split_ifs <;> omega

theorem step_try (hinj : Function.Injective home) (h : Inv G home a) (K : ℕ) {r : ℕ}
    {st : List (ℕ × ℕ)} {c : ℕ} {acc : List Item} (hs : a.st i = .try r st c acc) :
    StepOK G home K a (astep G home a i) i := by
  have hS := h.st i
  rw [hs] at hS
  obtain ⟨rfl, hb, u, hl, hc, hq, hv, hent, hm⟩ := hS
  have hnp : np acc = dl (a.gh i (a.ph i)) := by rw [hl.acc_eq, np_proj]
  have hnew := (hl.pend_succ hc hq).1
  have hback := port_back G (d := (u, c)) hc
  have hoo := opp_opp G (d := (u, c)) hc
  have hoo' : opp G (a.loc i, (a.ent i).getD 0) = (u, c) := by rw [hv, hent]; exact hoo
  have hnf : ¬ Full G (a.gh i (a.ph i)) := fun hf => hnew (hf _ hc hl.here)
  have hone := (h.own i).one
  by_cases hmk : a.ph i ≤ (a.bd (a.loc i)).mark
  · -- the far end is taken
    have hl' := hl.out hc hq
    have e : (astep G home a i).st i =
          .look (a.ph i) st (c + 1) (acc ++ [.out c (opp G (u, c)).2]) ∧
        (astep G home a i).loc i = u ∧ (astep G home a i).mv i = a.mv i + 1 ∧
        (astep G home a i).bd = a.bd ∧ (astep G home a i).gh = Function.update a.gh i
          (Function.update (a.gh i) (a.ph i) (a.gh i (a.ph i) ++ [(false, .dart (u, c))])) ∧
        (astep G home a i).br = a.br ∧ (astep G home a i).ph = a.ph := by
      rw [← hv] at hback
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        simp [astep, hs, cact, gx, gb, gp, hmk, dest, hoo']
      · simp [hent]
      · simp [hent, hback]
      · simp [hent, hback]
    obtain ⟨e1, e2, e3, e4, e5, e6, e7⟩ := e
    have hgi : (astep G home a i).gh i (a.ph i) =
        a.gh i (a.ph i) ++ [(false, .dart (u, c))] := by rw [e5]; simp
    have hbud : bud (astep G home a i) i (a.ph i) = bud a i (a.ph i) :=
      Finset.sum_congr rfl fun r hr => by
        rw [e5, Function.update_self, Function.update_of_ne (Finset.mem_range.1 hr).ne]
    refine ⟨h.grow _ hb (fun v => by rw [e4]; exact ⟨rfl, rfl⟩) e5 e6 e7
      (fun v => by rw [e4]; exact Or.inl rfl) (fun v hv => by simp [keys] at hv)
      (fun d hd => ?_) hnf ?_, fun v => by rw [e4], Or.inr ?_,
      fun P hP => by rw [e1] at hP; cases hP⟩
    · simp only [keys, List.map_cons, List.map_nil, List.mem_singleton, Key.dart.injEq] at hd
      subst hd
      rw [e4, ← hv]
      exact hmk
    · rw [e1, e2, e3]
      simp only [SInv, e7, e6, hgi, hbud]
      exact ⟨trivial, hb, hl', by simp; omega⟩
    · have hdl := hl'.reg.dl_le
      rw [e1, hs]
      refine .inr (r3_lt.2 (Or.inr ⟨rfl, Or.inr ⟨rfl, ?_⟩⟩))
      rw [hl'.acc_eq, np_proj, hnp]
      simp only [dl_append, dl_dart, dl_nil] at hdl ⊢
      split_ifs <;> omega
  · -- the far end is free, or marked in a smaller phase
    have hfree : Key.node (opp G (u, c)).1 ∉ keys (a.gh i (a.ph i)) := fun h' => by
      rw [← hv] at h'; exact hmk (h.glob.pos i _ _ h').2.2
    have hl' := hl.push hinj hc hq hfree (a.bd (a.loc i)) (by rw [← hv]; exact h.glob.home _)
    rw [← hv] at hl'
    have e : (astep G home a i).st i = .look (a.ph i) (((opp G (u, c)).2, c) :: st) 0
          (acc ++ .tree c (opp G (u, c)).2 :: acc0 (a.bd (a.loc i))) ∧
        (astep G home a i).loc i = a.loc i ∧ (astep G home a i).mv i = a.mv i ∧
        (astep G home a i).bd =
          Function.update a.bd (a.loc i) { a.bd (a.loc i) with mark := a.ph i } ∧
        (astep G home a i).gh = Function.update a.gh i (Function.update (a.gh i) (a.ph i)
          (a.gh i (a.ph i) ++ (true, .dart (u, c)) :: newL home (a.loc i))) ∧
        (astep G home a i).br = a.br ∧ (astep G home a i).ph = a.ph := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        simp [astep, hs, cact, gx, gb, gp, hmk, dest, hoo', newL]
      simp [hent]
    obtain ⟨e1, e2, e3, e4, e5, e6, e7⟩ := e
    have hgi : (astep G home a i).gh i (a.ph i) =
        a.gh i (a.ph i) ++ (true, .dart (u, c)) :: newL home (a.loc i) := by rw [e5]; simp
    have hbud : bud (astep G home a i) i (a.ph i) = bud a i (a.ph i) :=
      Finset.sum_congr rfl fun r hr => by
        rw [e5, Function.update_self, Function.update_of_ne (Finset.mem_range.1 hr).ne]
    have hbd : ∀ w, w ≠ a.loc i → (astep G home a i).bd w = a.bd w := fun w hw => by
      rw [e4, Function.update_of_ne hw]
    have hbv : (astep G home a i).bd (a.loc i) = { a.bd (a.loc i) with mark := a.ph i } := by
      rw [e4, Function.update_self]
    have hXn : ∀ w, Key.node w ∈ keys (((true, .dart (u, c)) : GItem n k) :: newL home (a.loc i))
        ↔ w = a.loc i := by
      intro w
      simp only [keys, List.map_cons, List.mem_cons, reduceCtorEq, false_or]
      rw [mem_newL hinj]; simp
    refine ⟨h.grow _ hb (fun w => ?_) e5 e6 e7 (fun w => ?_) (fun w hw => ?_) (fun d hd => ?_) hnf
      ?_, fun w => ?_, Or.inr ?_, fun P hP => by rw [e1] at hP; cases hP⟩
    · by_cases hw : w = a.loc i
      · subst hw; rw [hbv]; exact ⟨rfl, rfl⟩
      · rw [hbd w hw]; exact ⟨rfl, rfl⟩
    · by_cases hw : w = a.loc i
      · subst hw; rw [hbv]; exact Or.inr ⟨not_le.1 hmk, rfl, (hXn _).2 rfl⟩
      · rw [hbd w hw]; exact Or.inl rfl
    · rw [(hXn w).1 hw, hbv]; exact ⟨not_le.1 hmk, rfl⟩
    · simp only [keys, List.map_cons, List.mem_cons, Key.dart.injEq] at hd
      rcases hd with rfl | hd
      · rw [← hv, hbv]
      · rcases (mem_newL hinj _ _).1 hd with h' | ⟨_, _, h'⟩ <;> cases h'
    · rw [e1, e2, e3]
      simp only [SInv, e7, e6, hgi, hbud]
      refine ⟨trivial, hb, hl', ?_⟩
      rw [dl_append, dl_dart, dl_newL]; omega
    · by_cases hw : w = a.loc i
      · subst hw; rw [hbv]
      · rw [hbd w hw]
    · have hdl := hl'.reg.dl_le
      rw [e1, hs]
      refine .inr (r3_lt.2 (Or.inr ⟨rfl, Or.inr ⟨rfl, ?_⟩⟩))
      rw [hl'.acc_eq, np_proj, hnp]
      rw [dl_append, dl_dart, dl_newL] at hdl ⊢
      split_ifs <;> omega

/-- The begin of a phase; an agent whose homebase is taken becomes passive (our repair). -/
theorem step_start (hinj : Function.Injective home) (h : Inv G home a) (K : ℕ) {r : ℕ}
    (hs : a.st i = .start r) : StepOK G home K a (astep G home a i) i := by
  have hS := h.st i
  rw [hs] at hS
  obtain ⟨rfl, hv, hold, hbeat, hb, hm⟩ := hS
  have hO := h.own i
  by_cases hmk : a.ph i + 1 ≤ (a.bd (a.loc i)).mark
  · have e : (astep G home a i).st i = .post (passive []) ∧
        (astep G home a i).loc i = a.loc i ∧ (astep G home a i).mv i = a.mv i ∧
        (astep G home a i).bd = a.bd ∧ (astep G home a i).gh = a.gh ∧
        (astep G home a i).br = a.br ∧ (astep G home a i).ph = a.ph := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [astep, hs, cact, gx, gb, gp, hmk, dest]
    obtain ⟨e1, e2, e3, e4, e5, e6, e7⟩ := e
    refine ⟨h.quiet e4 e5 e6 e7 (by rw [e1]; exact Or.inl (hold.mono (Ext.of_eq rfl rfl rfl) rfl
        fun _ => Or.inl ⟨_, hmk⟩)), fun v => by rw [e4],
      Or.inr (by rw [e1, hs]; exact .sep _ _), fun P hP => Or.inl ?_⟩
    rw [e1] at hP
    cases hP
    rw [e7, e5, e2, e3, bud_congr (a := a) (by rw [e5])]
    exact ⟨rfl, hv, hold.mid.ne, hm⟩
  · have hnil := hO.nil (a.ph i + 1) (Or.inr (by omega))
    have e : (astep G home a i).st i = .look (a.ph i + 1) [] 0 (acc0 (a.bd (a.loc i))) ∧
        (astep G home a i).loc i = a.loc i ∧ (astep G home a i).mv i = a.mv i ∧
        (astep G home a i).bd =
          Function.update a.bd (a.loc i) { a.bd (a.loc i) with mark := a.ph i + 1 } ∧
        (astep G home a i).gh = Function.update a.gh i (Function.update (a.gh i) (a.ph i + 1)
          (newL home (a.loc i))) ∧
        (astep G home a i).br = a.br ∧
        (astep G home a i).ph = Function.update a.ph i (a.ph i + 1) := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        simp [astep, hs, cact, gx, gb, gp, hmk, dest, newL, hnil]
    obtain ⟨e1, e2, e3, e4, e5, e6, e7⟩ := e
    have hpi : (astep G home a i).ph i = a.ph i + 1 := by rw [e7]; simp
    have hgi : (astep G home a i).gh i (a.ph i + 1) = newL home (a.loc i) := by rw [e5]; simp
    have hgo : ∀ j r, j ≠ i ∨ r ≠ a.ph i + 1 → (astep G home a i).gh j r = a.gh j r := by
      intro j r hc
      rw [e5]
      by_cases hj : j = i
      · subst hj; simp [hc.resolve_left (by simp)]
      · simp [hj]
    have hbud : bud (astep G home a i) i (a.ph i + 1) = bud a i (a.ph i + 1) :=
      Finset.sum_congr rfl fun r hr => by
        rw [hgo _ _ (Or.inr (Finset.mem_range.1 hr).ne)]
    have hbd : ∀ w, w ≠ a.loc i → (astep G home a i).bd w = a.bd w := fun w hw => by
      rw [e4, Function.update_of_ne hw]
    have hbv : (astep G home a i).bd (a.loc i) = { a.bd (a.loc i) with mark := a.ph i + 1 } := by
      rw [e4, Function.update_self]
    have hN : ∀ w, In (astep G home a i) i (a.ph i + 1) w ↔ w = a.loc i := by
      intro w; unfold In; rw [hgi, mem_newL hinj]; simp
    have hE : Ext a (astep G home a i) := by
      refine ⟨fun w => ?_, fun w s hs => ?_, fun j r κ hκ => ?_, fun j r d hd => by rw [e6]; exact hd⟩
      · by_cases hw : w = a.loc i
        · subst hw; rw [hbv]; exact (not_le.1 hmk).le
        · rw [hbd w hw]
      · by_cases hw : w = a.loc i
        · subst hw; rw [hbv]; exact hs
        · rw [hbd w hw]; exact hs
      · by_cases hc : j ≠ i ∨ r ≠ a.ph i + 1
        · rw [hgo j r hc]; exact hκ
        · push Not at hc
          obtain ⟨rfl, rfl⟩ := hc
          rw [hnil] at hκ; simp [keys] at hκ
    refine ⟨h.upd i hE (h.glob.grow hE i (a.ph i + 1) (by omega) hpi.ge (fun j => ?_) e6 hgo
      (fun w hw => ?_) (fun w => ?_) (fun w => ?_) (fun w hw => ?_) (fun d hd => ?_)
      fun w hw => ?_) ⟨by omega, fun r hr1 hr2 => ?_, fun r d hd => ?_, fun r hr => ?_⟩ ?_,
      fun w => ?_, Or.inr ?_, fun P hP => by rw [e1] at hP; cases hP⟩
    · rw [e7]
      by_cases hj : j = i
      · subst hj; simp
      · simp [hj]
    · by_cases hw' : w = a.loc i
      · subst hw'; exact ⟨(hN _).2 rfl, by rw [hbv]⟩
      · rw [hbd w hw'] at hw; exact absurd rfl hw
    · by_cases hw' : w = a.loc i
      · subst hw'; rw [hbv]
      · rw [hbd w hw']
    · by_cases hw' : w = a.loc i
      · subst hw'; rw [hbv]
      · rw [hbd w hw']
    · rw [(hN w).1 hw, hbv]; exact Or.inr ⟨not_le.1 hmk, rfl⟩
    · rw [hgi] at hd
      rcases (mem_newL hinj _ _).1 hd with h' | ⟨_, _, h'⟩ <;> cases h'
    · unfold In at hw; rw [hnil] at hw; simp [keys] at hw
    · rw [hpi] at hr2
      have hg' := hgo i r (Or.inr (by omega))
      by_cases hr : r = a.ph i
      · subst hr; exact ⟨hold.mono hE hg' Or.inl, hbeat.mono hE⟩
      · obtain ⟨h5, h6⟩ := hO.past r hr1 (by omega)
        exact ⟨h5.mono hE hg' Or.inl, h6.mono hE⟩
    · rw [e6] at hd
      have := (hO.bridge r d hd).1
      rw [this, hb] at hd
      cases hd
    · rw [hpi] at hr
      rw [hgo _ _ (Or.inr (by omega))]
      exact hO.nil r (by omega)
    · rw [e1, e2, e3]
      simp only [SInv, hpi, e6, hgi, hbud]
      refine ⟨trivial, ?_, ?_, by omega⟩
      · cases hx : a.br i (a.ph i + 1) with
        | none => rfl
        | some d => have := (hO.bridge _ _ hx).1; omega
      · rw [← hv]; exact look_init hinj _ _ (h.glob.home _)
    · by_cases hw : w = a.loc i
      · subst hw; rw [hbv]
      · rw [hbd w hw]
    · rw [e1, hs]
      exact .inr (r3_lt.2 (Or.inr ⟨rfl, Or.inl (by omega)⟩))

/-! ## The Token -/

theorem step_tokw (h : Inv G home a) (K : ℕ) {r : ℕ} {L l : List Item}
    (hs : a.st i = .tokw r L l) : StepOK G home K a (astep G home a i) i := by
  have hS := h.st i
  rw [hs] at hS
  obtain ⟨rfl, hb, hx, hne, hL, g₁, g₂, hg, hl, ht, htk, hm⟩ := hS
  have hbs := bud_succ a i (a.ph i)
  have hc1 : nodeCount L = (cnt (a.gh i (a.ph i))).1 := by rw [hL, nodeCount_proj]; rfl
  have hc2 : homeCount L = (cnt (a.gh i (a.ph i))).2 := by rw [hL, homeCount_proj]; rfl
  have hin : In a i (a.ph i) (a.loc i) := by
    cases g₂ with
    | nil => rw [show a.loc i = home i from ht]; exact hx.reg.base
    | cons x g₂ => rw [← ht.1]; exact (hx.reg.src_in (by rw [hg]; simp)).1
  have hsym : SymOK G a (a.loc i) (.tok (a.ph i) (nodeCount L) (homeCount L)) :=
    ⟨i, hin, hx.full, by rw [hc1, hc2]⟩
  cases g₂ with
  | nil =>
    subst hl
    have e : (astep G home a i).st i = .cmp (a.ph i) L [] L false ∧
        (astep G home a i).loc i = a.loc i ∧ (astep G home a i).mv i = a.mv i ∧
        (astep G home a i).bd = Function.update a.bd (a.loc i)
          ((a.bd (a.loc i)).put (.tok (a.ph i) (nodeCount L) (homeCount L))) ∧
        (astep G home a i).gh = a.gh ∧
        (astep G home a i).br = a.br ∧ (astep G home a i).ph = a.ph := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [astep, hs, cact, gx, gb, gp, dest]
    obtain ⟨e1, e2, e3, e4, e5, e6, e7⟩ := e
    have hv : a.loc i = home i := ht
    refine ⟨h.put e4 e5 e6 e7 hsym fun hE hput => ?_, (Ext.of_put e4 e5 (fun j r d h => by
      rw [e6]; exact h)).2.2.2.1, Or.inr ?_, fun P hP => by rw [e1] at hP; cases hP⟩
    · rw [e1, e2, e3]
      simp only [SInv, e7, e6, e5, bud_congr (show (astep G home a i).gh i = a.gh i by rw [e5])]
      refine ⟨trivial, hb, ⟨by rw [e5]; exact hx, by rw [e5]; exact hne, fun u hu => ?_⟩, hL, by simp,
        [], a.gh i (a.ph i), rfl, rfl, hL, by rw [hv]; exact hx.reg.tour, by simp, ?_⟩
      · unfold In at hu
        rw [e5] at hu ⊢
        obtain ⟨x, h1, h2⟩ := List.mem_map.1 hu
        have := hE.sy _ _ (htk x (by rw [hg, List.append_nil] at h1; exact h1))
        rw [h2] at this
        exact this
      · simp only [dl_nil] at hm; omega
    · rw [e1, hs]
      exact .inr (r3_lt.2 (Or.inr ⟨rfl, Or.inl (by omega)⟩))
  | cons x g₂ =>
    subst hl
    obtain ⟨hv, ht⟩ := ht
    have hxg : x ∈ a.gh i (a.ph i) := by rw [hg]; simp
    obtain ⟨hd1, hd2⟩ := dest_mvI (G := G) (home := home) x (hx.reg.src_in hxg).2 (a.ent i)
    rw [hv] at hd1 hd2
    have e : (astep G home a i).st i = .tokw (a.ph i) L (g₂.map (proj G)) ∧
        (astep G home a i).loc i = tgt G home x ∧ (astep G home a i).mv i ≤ a.mv i + dl [x] ∧
        (astep G home a i).bd = Function.update a.bd (a.loc i)
          ((a.bd (a.loc i)).put (.tok (a.ph i) (nodeCount L) (homeCount L))) ∧
        (astep G home a i).gh = a.gh ∧
        (astep G home a i).br = a.br ∧ (astep G home a i).ph = a.ph := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [astep, hs, cact, gx, gb, gp, hd1, hd2]
    obtain ⟨e1, e2, e3, e4, e5, e6, e7⟩ := e
    refine ⟨h.put e4 e5 e6 e7 hsym fun hE hput => ?_, (Ext.of_put e4 e5 (fun j r d h => by
      rw [e6]; exact h)).2.2.2.1, Or.inr ?_, fun P hP => by rw [e1] at hP; cases hP⟩
    · rw [e1, e2]
      simp only [SInv, e7, e6, e5, bud_congr (show (astep G home a i).gh i = a.gh i by rw [e5])]
      refine ⟨trivial, hb, hx, hne, hL, g₁ ++ [x], g₂, by rw [hg]; simp, rfl, ht, fun y hy => ?_, ?_⟩
      · rcases List.mem_append.1 hy with hy | hy
        · exact hE.sy _ _ (htk y hy)
        · rw [List.mem_singleton.1 hy, hv]
          unfold Tk; rw [← hc1, ← hc2]; exact hput
      · rw [dl_cons] at hm; omega
    · rw [e1, hs]
      exact .inr (r3_lt.2 (Or.inr ⟨rfl, Or.inr ⟨rfl, by simp⟩⟩))

/-! ## STEP 3 -/

theorem step_cmp (h : Inv G home a) (K : ℕ) (hK : a.ph i ≤ K) {r : ℕ} {L pre l : List Item}
    {w : Bool} (hs : a.st i = .cmp r L pre l w) : StepOK G home K a (astep G home a i) i := by
  have hS := h.st i
  rw [hs] at hS
  obtain ⟨rfl, hb, hmid, hL, hw, g₁, g₂, hg, hpre, hl, ht, hpr, hm⟩ := hS
  cases g₂ with
  | nil =>
    subst hl
    have hv : a.loc i = home i := ht
    rw [List.append_nil] at hg
    have e : (astep G home a i).st i =
          (if w = true then .start (a.ph i + 1) else .post (passive [])) ∧
        (astep G home a i).loc i = a.loc i ∧ (astep G home a i).mv i = a.mv i ∧
        (astep G home a i).bd = a.bd ∧ (astep G home a i).gh = a.gh ∧
        (astep G home a i).br = a.br ∧ (astep G home a i).ph = a.ph := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [astep, hs, cact, gx, gb, gp, dest]
    obtain ⟨e1, e2, e3, e4, e5, e6, e7⟩ := e
    have hold : ∀ W : Prop, (w = true → W) → Old G home a i (a.ph i) W := fun W hW =>
      ⟨hmid, Or.inr fun d hd => (hpr d (by rw [← hg]; exact hd)).mono (Ext.of_eq rfl rfl rfl)
        fun h => Or.inl (hW h)⟩
    by_cases hw' : w = true
    · rw [ite_eq_left hw'] at e1
      refine ⟨h.quiet e4 e5 e6 e7 ?_, fun v => by rw [e4], Or.inr ?_,
        fun P hP => by rw [e1] at hP; cases hP⟩
      · rw [e1, e2, e3]
        exact ⟨rfl, hv, hold _ fun _ => trivial, hw hw', hb, by omega⟩
      · rw [e1, hs]
        exact .inr (r3_lt.2 (Or.inl (by omega)))
    · rw [ite_eq_right hw'] at e1
      refine ⟨h.quiet e4 e5 e6 e7 (by rw [e1]; exact Or.inl (hold _ fun h => absurd h hw')),
        fun v => by rw [e4], Or.inr (by rw [e1, hs]; exact .sep _ _), fun P hP => Or.inl ?_⟩
      rw [e1] at hP
      cases hP
      rw [e7, e5, e2, e3, bud_congr (a := a) (by rw [e5])]
      exact ⟨rfl, hv, hmid.ne, by omega⟩
  | cons x g₂ =>
    subst hl
    obtain ⟨hv, ht⟩ := ht
    have hxg : x ∈ a.gh i (a.ph i) := by rw [hg]; simp
    have hval := (hmid.expl.reg.src_in hxg).2
    by_cases ho : ∃ d, x = (false, .dart d)
    · obtain ⟨d, rfl⟩ := ho
      have hv : d.1 = a.loc i := hv
      have hd := dest_out (G := G) (d := d) hval (a.ent i)
      rw [hv] at hd
      have e : (astep G home a i).st i =
            .far (a.ph i) L pre d.2 (opp G d).2 (g₂.map (proj G)) w ∧
          (astep G home a i).loc i = (opp G d).1 ∧ (astep G home a i).mv i = a.mv i + 1 ∧
          (astep G home a i).bd = a.bd ∧ (astep G home a i).gh = a.gh ∧
          (astep G home a i).br = a.br ∧ (astep G home a i).ph = a.ph := by
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [astep, hs, cact, gx, gb, gp, hd, proj]
      obtain ⟨e1, e2, e3, e4, e5, e6, e7⟩ := e
      refine ⟨h.quiet e4 e5 e6 e7 ?_, fun v => by rw [e4], Or.inr ?_,
        fun P hP => by rw [e1] at hP; cases hP⟩
      · rw [e1, e2, e3]
        exact ⟨rfl, hb, hmid, hL, hw, g₁, d, g₂, hg, hpre, rfl, rfl, rfl, rfl, ht, hpr, by
          rw [dl_dart] at hm; omega⟩
      · rw [e1, hs]
        exact .inr (r3_lt.2 (Or.inr ⟨rfl, Or.inr ⟨rfl, by simp; omega⟩⟩))
    · obtain ⟨hd1, hd2⟩ := dest_mvI (G := G) (home := home) x hval (a.ent i)
      rw [hv] at hd1 hd2
      have hc : cact n (.cmp (a.ph i) L pre (proj G x :: g₂.map (proj G)) w) (G.deg (a.loc i))
          (a.bd (a.loc i)) (a.ent i) =
          (.cmp (a.ph i) L (pre ++ [proj G x]) (g₂.map (proj G)) w, a.bd (a.loc i),
            mvI (proj G x)) := by
        obtain ⟨b, κ⟩ := x
        cases κ with
        | node v => cases b <;> rfl
        | hom v => cases b <;> rfl
        | dart d =>
          cases b with
          | false => exact absurd ⟨d, rfl⟩ ho
          | true => rfl
      have e : (astep G home a i).st i =
            .cmp (a.ph i) L (pre ++ [proj G x]) (g₂.map (proj G)) w ∧
          (astep G home a i).loc i = tgt G home x ∧ (astep G home a i).mv i ≤ a.mv i + dl [x] ∧
          (astep G home a i).bd = a.bd ∧ (astep G home a i).gh = a.gh ∧
          (astep G home a i).br = a.br ∧ (astep G home a i).ph = a.ph := by
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
          simp only [astep, hs, List.map_cons, hc, gx, gb, gp, Function.update_self,
            Function.update_eq_self, List.append_nil, hd1]
        omega
      obtain ⟨e1, e2, e3, e4, e5, e6, e7⟩ := e
      refine ⟨h.quiet e4 e5 e6 e7 ?_, fun v => by rw [e4], Or.inr ?_,
        fun P hP => by rw [e1] at hP; cases hP⟩
      · rw [e1, e2]
        refine ⟨rfl, hb, hmid, hL, hw, g₁ ++ [x], g₂, by rw [hg]; simp, by simp [hpre], rfl, ht,
          fun d hd => ?_, by rw [dl_cons] at hm; omega⟩
        rcases List.mem_append.1 hd with hd | hd
        · exact hpr d hd
        · exact absurd ⟨d, (List.mem_singleton.1 hd).symm⟩ ho
      · rw [e1, hs]
        exact .inr (r3_lt.2 (Or.inr ⟨rfl, Or.inr ⟨rfl, by simp⟩⟩))

theorem step_ret (h : Inv G home a) (K : ℕ) {r : ℕ} {L pre l : List Item} {p q : ℕ}
    {w : Bool} (hs : a.st i = .ret r L pre p q l w) : StepOK G home K a (astep G home a i) i := by
  classical
  have hS := h.st i
  rw [hs] at hS
  obtain ⟨rfl, hb, hmid, hL, hw, g₁, d, g₂, hg, hpre, hl, rfl, rfl, hv, ht, hpr,
    ⟨x, hx1, hx2, hx3⟩, hm⟩ := hS
  have hdg : (false, Key.dart d) ∈ a.gh i (a.ph i) := by rw [hg]; simp
  have hval : d.2 < G.deg d.1 := (hmid.expl.reg.src_in hdg).2
  have hind : In a i (a.ph i) d.1 := (hmid.expl.reg.src_in hdg).1
  have e : (astep G home a i).st i = .cmp (a.ph i) L (pre ++ [.out d.2 (opp G d).2]) l
        (w || decide (CSym.add (a.ph i) ∈ (a.bd (a.loc i)).sy)) ∧
      (astep G home a i).loc i = a.loc i ∧ (astep G home a i).mv i = a.mv i ∧
      (astep G home a i).bd = a.bd ∧ (astep G home a i).gh = a.gh ∧
      (astep G home a i).br = a.br ∧ (astep G home a i).ph = a.ph := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [astep, hs, cact, gx, gb, gp, dest]
  obtain ⟨e1, e2, e3, e4, e5, e6, e7⟩ := e
  refine ⟨h.quiet e4 e5 e6 e7 ?_, fun v => by rw [e4], Or.inr ?_,
    fun P hP => by rw [e1] at hP; cases hP⟩
  · rw [e1, e2, e3]
    refine ⟨rfl, hb, hmid, hL, fun hw' => ?_, g₁ ++ [(false, .dart d)], g₂, by rw [hg]; simp,
      by simp [hpre, proj], hl, by rw [hv]; exact ht, fun d' hd' => ?_, hm⟩
    · rw [Bool.or_eq_true, decide_eq_true_eq] at hw'
      rcases hw' with hw' | hw'
      · exact hw hw'
      · obtain ⟨j, d', h1, h2⟩ := h.glob.add _ _ hw'
        exact ⟨j, d', h1, by rw [h2, hv]; exact hind⟩
    · rcases List.mem_append.1 hd' with hd' | hd'
      · exact (hpr d' hd').mono (Ext.of_eq rfl rfl rfl) fun h => Or.inl (by simp [h])
      · simp only [List.mem_singleton, Prod.mk.injEq, Key.dart.injEq, true_and] at hd'
        subst hd'
        refine ⟨x, hx1, hx2, fun h1 => ⟨hx3 h1, ?_⟩⟩
        obtain ⟨j, h2, ⟨d₂, h3⟩ | h3⟩ := h.glob.df _ _ (hx3 h1)
        · by_cases hd₂ : d₂ = opp G d'
          · left
            have h4 := ((h.own j).bridge _ _ h3).2.2.2
            rw [hd₂, opp_opp G hval] at h4
            rw [Bool.or_eq_true, decide_eq_true_eq, hv]
            exact Or.inr h4
          · exact Or.inr (Or.inr ⟨j, d₂, h2, h3, hd₂⟩)
        · exact Or.inr (Or.inl h3)
  · rw [e1, hs]
    exact .inr (r3_lt.2 (Or.inr ⟨rfl, Or.inr ⟨rfl, by omega⟩⟩))

/-- An agent that is defeated, or sees a higher mark, begins to write DEFEATED. -/
theorem dfw_begin {a' : ACfg n k} (hp : a'.ph i = a.ph i)
    (hgh : a'.gh i = a.gh i) (hmid : Mid G home a' i (a.ph i))
    (hwhy : (∃ d, a'.br i (a.ph i) = some d) ∨ Hi a' (a.ph i))
    {g₁ g₂ : List (GItem n k)} {d : Fin n × ℕ} {m : ℕ} {e : Option ℕ}
    (hg : a.gh i (a.ph i) = g₁ ++ (false, Key.dart d) :: g₂) (ht : Tour G home d.1 g₂ (home i))
    (hm : m + 2 * dl g₂ + 2 * dl (a.gh i (a.ph i)) ≤ 7 * bud a i (a.ph i + 1)) :
    SInv G home a' i (.dfw (a.ph i) (g₂.map (proj G) ++ g₁.map (proj G)) (g₂.map (proj G))) d.1 e
      m := by
  have hreg := hmid.expl.reg
  rw [hgh] at hreg
  have hdg : (false, Key.dart d) ∈ a.gh i (a.ph i) := by rw [hg]; simp
  have ht₁ : Tour G home (home i) g₁ d.1 := by
    have := hreg.tour
    rw [hg, tour_append] at this
    obtain ⟨m, h1, h2, -⟩ := this
    simp only [src] at h2
    rw [h2]; exact h1
  simp only [SInv, hp, hgh, In, bud_congr hgh]
  refine ⟨trivial, hmid, hwhy, g₂ ++ g₁, g₂, d.1, by simp, rfl,
    (tour_append G home).2 ⟨_, ht, ht₁⟩, ht, (hreg.src_in hdg).1, fun x hx => ?_, fun x hx => ?_,
    fun u hu => Or.inr ?_, ?_⟩
  · rw [hg]; rcases List.mem_append.1 hx with hx | hx <;> simp [hx]
  · rw [hg]; simp [hx]
  · obtain ⟨x, h1, h2⟩ := List.mem_map.1 hu
    rw [hg] at h1
    rcases List.mem_append.1 h1 with h1 | h1
    · exact Or.inr ⟨x, by simp [h1], by rw [h2]; rfl⟩
    · rcases List.mem_cons.1 h1 with rfl | h1
      · cases h2
      · exact Or.inr ⟨x, by simp [h1], by rw [h2]; rfl⟩
  · rw [hg, dl_append, dl_dart] at hm
    rw [dl_append]
    omega

theorem step_far (h : Inv G home a) (K : ℕ) {r : ℕ} {L pre l : List Item} {p q : ℕ}
    {w : Bool} (hs : a.st i = .far r L pre p q l w) : StepOK G home K a (astep G home a i) i := by
  classical
  have hS := h.st i
  rw [hs] at hS
  obtain ⟨rfl, hb, hmid, hL, hw, g₁, d, g₂, hg, hpre, hl, rfl, rfl, hv, ht, hpr, hm⟩ := hS
  have hdg : (false, Key.dart d) ∈ a.gh i (a.ph i) := by rw [hg]; simp
  have hval : d.2 < G.deg d.1 := (hmid.expl.reg.src_in hdg).2
  have hcL : cntI L = cnt (a.gh i (a.ph i)) := by rw [hL, cntI_proj]
  have hd := dest_back (G := G) hval (a.ent i)
  rw [← hv] at hd
  have hoo : opp G (a.loc i, (opp G d).2) = d := by rw [hv]; exact opp_opp G hval
  by_cases ht1 : HasTok (a.ph i) (a.bd (a.loc i)).sy
  · have hx := getT_mem ht1
    set x := getT (a.ph i) (a.bd (a.loc i)).sy with hxdef
    by_cases ht2 : ltTok (cntI L) x
    · -- defeated
      have e : (astep G home a i).st i = .dfw (a.ph i) (l ++ pre) l ∧
          (astep G home a i).loc i = d.1 ∧ (astep G home a i).mv i = a.mv i + 1 ∧
          (astep G home a i).bd = Function.update a.bd (a.loc i)
            ((a.bd (a.loc i)).put (.add (a.ph i))) ∧ (astep G home a i).gh = a.gh ∧
          (astep G home a i).br = Function.update a.br i
            (Function.update (a.br i) (a.ph i) (some d)) ∧ (astep G home a i).ph = a.ph := by
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
          simp [astep, hs, cact, gx, gb, gp, ht1, ← hxdef, ht2, hd, hoo]
      obtain ⟨e1, e2, e3, e4, e5, e6, e7⟩ := e
      have hbi : (astep G home a i).br i (a.ph i) = some d := by rw [e6]; simp
      have hbo : ∀ j r, j ≠ i ∨ r ≠ a.ph i → (astep G home a i).br j r = a.br j r := by
        intro j r hc
        rw [e6]
        by_cases hj : j = i
        · subst hj; simp [hc.resolve_left (by simp)]
        · simp [hj]
      have hbr : ∀ j r d', a.br j r = some d' → (astep G home a i).br j r = some d' := by
        intro j r d' h'
        rw [hbo j r, h']
        by_contra hc
        push Not at hc
        obtain ⟨rfl, rfl⟩ := hc
        rw [hb] at h'; cases h'
      obtain ⟨hE, hmk, hh, hf, hin, hsy⟩ := Ext.of_put e4 e5 hbr
      have hO := h.own i
      have hlt : ltTok (cnt (a.gh i (a.ph i))) x := by rw [← hcL]; exact ht2
      refine ⟨h.upd i hE (h.glob.sym hE e5 e7 hmk hh fun u s hs' => (hsy u s hs').imp id ?_)
        ⟨by rw [e7]; exact hO.one, fun r h1 h2 => ?_, fun r d' hd' => ?_, fun r hr => ?_⟩ ?_, hf,
        Or.inr ?_, fun P hP => by rw [e1] at hP; cases hP⟩
      · rintro ⟨rfl, rfl⟩
        exact ⟨i, d, hbi, hv.symm⟩
      · rw [e7] at h2
        obtain ⟨h3, h4⟩ := hO.past r h1 h2
        exact ⟨h3.mono hE (by rw [e5]) Or.inl, h4.mono hE⟩
      · by_cases hr : r = a.ph i
        · subst hr
          rw [hbi] at hd'
          cases hd'
          rw [e7, e5]
          exact ⟨rfl, hdg, ⟨x, by rw [← hv]; exact hE.sy _ _ hx, hlt⟩, by rw [← hv]; exact hin⟩
        · rw [hbo i r (Or.inr hr)] at hd'
          exact absurd (hO.bridge r d' hd').1 hr
      · rw [e7] at hr; rw [e5]; exact hO.nil r hr
      · rw [e1, e2, e3, hl, hpre]
        exact dfw_begin (by rw [e7]) (by rw [e5]) (hmid.mono hE (by rw [e5])) (Or.inl ⟨d, hbi⟩)
          hg ht (by omega)
      · rw [e1, hs]
        exact .inr (r3_lt.2 (Or.inr ⟨rfl, Or.inl (by omega)⟩))
    · by_cases ht3 : ltTok x (cntI L) ∧ CSym.df (a.ph i) ∉ (a.bd (a.loc i)).sy
      · -- it waits for DEFEATED
        have e : astep G home a i = a := by
          cases a
          simp only [astep] at *
          simp [hs, cact, gx, gb, gp, dest, ht1, ← hxdef, ht2, ht3]
        rw [e]
        exact ⟨h, fun _ => rfl, Or.inl rfl, fun P hP => by rw [hs] at hP; cases hP⟩
      · -- back
        have e : (astep G home a i).st i = .ret (a.ph i) L pre d.2 (opp G d).2 l w ∧
            (astep G home a i).loc i = d.1 ∧ (astep G home a i).mv i = a.mv i + 1 ∧
            (astep G home a i).bd = a.bd ∧ (astep G home a i).gh = a.gh ∧
            (astep G home a i).br = a.br ∧ (astep G home a i).ph = a.ph := by
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
            simp only [astep, hs, cact, gx, gb, gp, ht1, ← hxdef, ht2, ht3, hd, ite_true, ite_false,
              Function.update_self, Function.update_eq_self, List.append_nil, and_false]
        obtain ⟨e1, e2, e3, e4, e5, e6, e7⟩ := e
        refine ⟨h.quiet e4 e5 e6 e7 ?_, fun v => by rw [e4], Or.inr ?_,
          fun P hP => by rw [e1] at hP; cases hP⟩
        · rw [e1, e2, e3]
          rw [hcL] at ht2 ht3
          refine ⟨rfl, hb, hmid, hL, hw, g₁, d, g₂, hg, hpre, hl, rfl, rfl, rfl, ht, hpr,
            ⟨x, by rw [← hv]; exact hx, ht2, fun h1 => ?_⟩, by omega⟩
          by_contra h2
          rw [← hv] at h2
          exact ht3 ⟨h1, h2⟩
        · rw [e1, hs]
          exact .inr (r3_lt.2 (Or.inr ⟨rfl, Or.inr ⟨rfl, by omega⟩⟩))
  · by_cases ht2 : a.ph i < (a.bd (a.loc i)).mark
    · -- a mark of a higher phase
      have e : (astep G home a i).st i = .dfw (a.ph i) (l ++ pre) l ∧
          (astep G home a i).loc i = d.1 ∧ (astep G home a i).mv i = a.mv i + 1 ∧
          (astep G home a i).bd = a.bd ∧ (astep G home a i).gh = a.gh ∧
          (astep G home a i).br = a.br ∧ (astep G home a i).ph = a.ph := by
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
          simp [astep, hs, cact, gx, gb, gp, ht1, ht2, hd]
      obtain ⟨e1, e2, e3, e4, e5, e6, e7⟩ := e
      refine ⟨h.quiet e4 e5 e6 e7 ?_, fun v => by rw [e4], Or.inr ?_,
        fun P hP => by rw [e1] at hP; cases hP⟩
      · rw [e1, e2, e3, hl, hpre]
        exact dfw_begin rfl rfl hmid (Or.inr ⟨_, ht2⟩) hg ht (by omega)
      · rw [e1, hs]
        exact .inr (r3_lt.2 (Or.inr ⟨rfl, Or.inl (by omega)⟩))
    · -- it waits for a Token
      have e : astep G home a i = a := by
        cases a
        simp only [astep] at *
        simp [hs, cact, gx, gb, gp, dest, ht1, ht2]
      rw [e]
      exact ⟨h, fun _ => rfl, Or.inl rfl, fun P hP => by rw [hs] at hP; cases hP⟩

/-! ## The defeated agents -/

theorem step_dfw (h : Inv G home a) (K : ℕ) (hK : a.ph i ≤ K) {r : ℕ} {t l : List Item}
    (hs : a.st i = .dfw r t l) : StepOK G home K a (astep G home a i) i := by
  have hS := h.st i
  rw [hs] at hS
  obtain ⟨rfl, hmid, hwhy, g₁, g₂, w, hl₁, hl₂, ht₁, ht₂, hw, hin₁, hin₂, hcov, hm⟩ := hS
  cases g₁ with
  | nil =>
    subst hl₁
    have hv : a.loc i = w := ht₁
    have e : (astep G home a i).st i = .home l ∧
        (astep G home a i).loc i = a.loc i ∧ (astep G home a i).mv i = a.mv i ∧
        (astep G home a i).bd = Function.update a.bd (a.loc i)
          ((a.bd (a.loc i)).put (.df (a.ph i))) ∧ (astep G home a i).gh = a.gh ∧
        (astep G home a i).br = a.br ∧ (astep G home a i).ph = a.ph := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [astep, hs, cact, gx, gb, gp, dest]
    obtain ⟨e1, e2, e3, e4, e5, e6, e7⟩ := e
    refine ⟨h.put e4 e5 e6 e7 ⟨i, by rw [hv]; exact hw, hwhy⟩ fun hE hput => ?_,
      (Ext.of_put e4 e5 (fun j r d h => by rw [e6]; exact h)).2.2.2.1, Or.inr ?_,
      fun P hP => by rw [e1] at hP; cases hP⟩
    · rw [e1, e2, e3]
      simp only [SInv, e7, bud_congr (show (astep G home a i).gh i = a.gh i by rw [e5])]
      refine ⟨⟨hmid.mono hE (by rw [e5]), Or.inl fun u hu => ?_⟩, g₂, hl₂, by rw [hv]; exact ht₂,
        fun x hx => (hmid.expl.reg.src_in (hin₂ x hx)).2, by simpa using hm⟩
      unfold In at hu; rw [e5] at hu
      rcases hcov u hu with h1 | rfl | ⟨x, h1, -⟩
      · exact hE.sy _ _ h1
      · rw [← hv]; exact hput
      · simp at h1
    · rw [e1, hs]
      exact .inr (r3_lt.2 (Or.inl (by omega)))
  | cons x g₁ =>
    subst hl₁
    obtain ⟨hv, ht₁⟩ := ht₁
    have hxg := hin₁ x (by simp)
    obtain ⟨hx1, hx2⟩ := hmid.expl.reg.src_in hxg
    obtain ⟨hd1, hd2⟩ := dest_mvI (G := G) (home := home) x hx2 (a.ent i)
    rw [hv] at hd1 hd2 hx1
    have e : (astep G home a i).st i = .dfw (a.ph i) (g₁.map (proj G)) l ∧
        (astep G home a i).loc i = tgt G home x ∧ (astep G home a i).mv i ≤ a.mv i + dl [x] ∧
        (astep G home a i).bd = Function.update a.bd (a.loc i)
          ((a.bd (a.loc i)).put (.df (a.ph i))) ∧ (astep G home a i).gh = a.gh ∧
        (astep G home a i).br = a.br ∧ (astep G home a i).ph = a.ph := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [astep, hs, cact, gx, gb, gp, hd1, hd2]
    obtain ⟨e1, e2, e3, e4, e5, e6, e7⟩ := e
    refine ⟨h.put e4 e5 e6 e7 ⟨i, hx1, hwhy⟩ fun hE hput => ?_,
      (Ext.of_put e4 e5 (fun j r d h => by rw [e6]; exact h)).2.2.2.1, Or.inr ?_,
      fun P hP => by rw [e1] at hP; cases hP⟩
    · rw [e1, e2]
      simp only [SInv, e7, e6, e5, In,
        bud_congr (show (astep G home a i).gh i = a.gh i by rw [e5])]
      refine ⟨trivial, hmid.mono hE (by rw [e5]), hwhy.imp id (Hi.mono hE), g₁, g₂, w, rfl, hl₂, ht₁,
        ht₂, hw, fun y hy => hin₁ y (by simp [hy]), hin₂, fun u hu => ?_, ?_⟩
      · rcases hcov u hu with h1 | h1 | ⟨y, h1, h2⟩
        · exact Or.inl (hE.sy _ _ h1)
        · exact Or.inr (Or.inl h1)
        · rcases List.mem_cons.1 h1 with rfl | h1
          · left; rw [← h2, hv]; exact hput
          · exact Or.inr (Or.inr ⟨y, h1, h2⟩)
      · rw [dl_cons] at hm; omega
    · rw [e1, hs]
      exact .inr (r3_lt.2 (Or.inr ⟨rfl, Or.inr ⟨rfl, by simp⟩⟩))

theorem step_home (h : Inv G home a) (K : ℕ) {l : List Item}
    (hs : a.st i = .home l) : StepOK G home K a (astep G home a i) i := by
  have hS := h.st i
  rw [hs] at hS
  obtain ⟨hold, g₂, hl, ht, hval, hm⟩ := hS
  cases g₂ with
  | nil =>
    subst hl
    have hv : a.loc i = home i := ht
    have e : (astep G home a i).st i = .post (passive []) ∧
        (astep G home a i).loc i = a.loc i ∧ (astep G home a i).mv i = a.mv i ∧
        (astep G home a i).bd = a.bd ∧ (astep G home a i).gh = a.gh ∧
        (astep G home a i).br = a.br ∧ (astep G home a i).ph = a.ph := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [astep, hs, cact, gx, gb, gp, dest]
    obtain ⟨e1, e2, e3, e4, e5, e6, e7⟩ := e
    refine ⟨h.quiet e4 e5 e6 e7 (by rw [e1]; exact Or.inl hold), fun v => by rw [e4],
      Or.inr (by rw [e1, hs]; exact .sep _ _), fun P hP => Or.inl ?_⟩
    rw [e1] at hP
    cases hP
    rw [e7, e5, e2, e3, bud_congr (a := a) (by rw [e5])]
    exact ⟨rfl, hv, hold.mid.ne, by simpa using hm⟩
  | cons x g₂ =>
    subst hl
    obtain ⟨hv, ht⟩ := ht
    obtain ⟨hd1, hd2⟩ := dest_mvI (G := G) (home := home) x (hval x (by simp)) (a.ent i)
    rw [hv] at hd1 hd2
    have e : (astep G home a i).st i = .home (g₂.map (proj G)) ∧
        (astep G home a i).loc i = tgt G home x ∧ (astep G home a i).mv i ≤ a.mv i + dl [x] ∧
        (astep G home a i).bd = a.bd ∧ (astep G home a i).gh = a.gh ∧
        (astep G home a i).br = a.br ∧ (astep G home a i).ph = a.ph := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [astep, hs, cact, gx, gb, gp, hd1, hd2]
    obtain ⟨e1, e2, e3, e4, e5, e6, e7⟩ := e
    refine ⟨h.quiet e4 e5 e6 e7 ?_, fun v => by rw [e4], Or.inr ?_,
      fun P hP => by rw [e1] at hP; cases hP⟩
    · rw [e1, e2]
      exact ⟨hold, g₂, rfl, ht, fun y hy => hval y (by simp [hy]), by
        rw [dl_cons] at hm; omega⟩
    · rw [e1, hs]
      exact .inr (r3_lt.2 (Or.inr ⟨rfl, Or.inr ⟨rfl, by simp⟩⟩))

/-- **Every event before COMPLETE-MAP** keeps the invariant and changes nothing or lowers the
rank. -/
theorem step_ok (hinj : Function.Injective home) (h : Inv G home a) (K : ℕ) (hK : a.ph i ≤ K)
    (hn : ∀ P, a.st i ≠ .post P) : StepOK G home K a (astep G home a i) i := by
  cases hs : a.st i with
  | start r => exact step_start hinj h K hs
  | look r st c acc => exact step_look h K hs
  | «try» r st c acc => exact step_try hinj h K hs
  | tokw r L l => exact step_tokw h K hs
  | cmp r L pre l w => exact step_cmp h K hK hs
  | far r L pre p q l w => exact step_far h K hs
  | ret r L pre p q l w => exact step_ret h K hs
  | dfw r t l => exact step_dfw h K hK hs
  | home l => exact step_home h K hs
  | post P => exact absurd hs (hn P)

end steps

/-- The invariant holds at the start: all homebases are marked, phase 1 has begun. -/
theorem inv_init {G : MapGraph n} {home : Fin k → Fin n} (hinj : Function.Injective home) :
    Inv G home (ainit home) := by
  classical
  have hg : ∀ j r, (ainit home).gh j r = if r = 1 then newL home (home j) else [] := fun j r => rfl
  have hin : ∀ j r v, In (ainit home) j r v ↔ r = 1 ∧ v = home j := by
    intro j r v
    unfold In; rw [hg]
    split_ifs with hr
    · rw [mem_newL hinj]; simp [hr]
    · simp [keys, hr]
  have hnd : ∀ j r d, Key.dart d ∉ keys ((ainit home).gh j r) := by
    intro j r d hd
    rw [hg] at hd
    split_ifs at hd
    · rcases (mem_newL hinj _ _).1 hd with h' | ⟨_, _, h'⟩ <;> cases h'
    · simp [keys] at hd
  have hbd : ∀ v, (ainit home).bd v = if ∃ i, home i = v then ⟨1, true, ∅, ∅⟩ else
    ⟨0, false, ∅, ∅⟩ := fun v => rfl
  have hsy : ∀ v s, s ∉ ((ainit home).bd v).sy := by
    intro v s hs; rw [hbd] at hs; split_ifs at hs <;> simp at hs
  refine ⟨⟨fun j r v hv => ?_, fun r v i j h1 h2 => ?_, fun v hv => ?_,
    fun j r d hd => (hnd j r d hd).elim, fun v r x hx => (hsy _ _ hx).elim,
    fun v r hx => (hsy _ _ hx).elim, fun v r hx => (hsy _ _ hx).elim, fun v => ?_⟩, fun j =>
    ⟨le_rfl, fun r h1 h2 => ?_, fun r d hd => ?_, fun r hr => ?_⟩, fun j => ?_⟩
  · obtain ⟨rfl, rfl⟩ := (hin _ _ _).1 hv
    refine ⟨le_rfl, le_rfl, ?_⟩
    rw [hbd, ite_eq_left ⟨j, rfl⟩]
  · exact hinj (((hin _ _ _).1 h1).2.symm.trans ((hin _ _ _).1 h2).2)
  · rw [hbd] at hv ⊢
    split_ifs at hv ⊢ with hc
    · obtain ⟨j, rfl⟩ := hc; exact ⟨j, (hin _ _ _).2 ⟨rfl, rfl⟩⟩
    · simp at hv
  · rw [hbd]; split_ifs with hc <;> simp [hc]
  · have : (ainit home).ph j = 1 := rfl
    omega
  · cases hd
  · have : (ainit home).ph j = 1 := rfl
    rw [hg, ite_eq_right (by omega)]
  · have hl := look_init (G := G) hinj (home j) ⟨1, true, ∅, ∅⟩ (by simp)
    exact ⟨rfl, rfl, hl, Nat.zero_le _⟩

end MobilityMatters.Survey.MapConstruction.Capture

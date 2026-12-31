module

public import MobilityMatters.Survey.Dispersion.IDDFSRun

@[expose] public section

/-!
# Asvl: the abstract DFS of one leader (11 Nov 2026)

The DFS that a leader of Asvl performs at one level (paper Lemma 5), as an abstract machine on the
port graph, with no run in it.  A state `DSt` holds the **stack** (head = the node of the leader),
the **tree** `tr` (nodes visited in this level), for each node its **entry port** `e` (the rotor
start), its **scan count** `cnt` (ports probed so far: `e+1, …, e+cnt`), its **parent** `par` and
the parent's port `yp` leading to it.  The **rotor** of a node is `(e + cnt) % deg`; it is the
`last` field of the node's minion in the run (`proof/dispersion-next-rows.md` §9.8).

One probe from the head `h` goes through `q = (e h + cnt h + 1) % deg h` to `w = nb h q`, arriving
by `a = rv h q`; the run then does one of three things, and the machine follows:
* `w` not in the tree: **push** (`inv_push`);
* `w` in the tree and the minion of `w` does not point back by `a` (or `w = h`, a self-loop):
  **bounce**, only the scan count rises (`inv_inc`, `self_ok`);
* the minion of `w` points back by `a`: then `w` is the parent and `h` is finished
  (`enter_class`), **pop** (`inv_pop`).

Facts proved: the invariant `Inv` is kept by the three moves; **closure** (`closure`, `tr_univ`):
a stack reduced to one node whose ports are all probed makes the tree closed under adjacency, hence
the whole graph; **counting** (`F_le_deg`, `F_le_sq`): the number of probes `F` is at most
`Σ_{tr} deg` and at most `|tr|²`.
-/

namespace MobilityMatters.Survey.Dispersion.Asvl

open Classical
open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Survey.Dispersion.IDDFS (nb rv nb_back rv_rv nb_inj padj_nb)
open MobilityMatters.Survey.Dispersion.UniformRotor (PAdj)

variable {n D : ℕ}

/-- A state of the abstract DFS. -/
structure DSt (n : ℕ) where
  stk : List (Fin n)
  tr : Finset (Fin n)
  e : Fin n → ℕ
  cnt : Fin n → ℕ
  par : Fin n → Fin n
  yp : Fin n → ℕ

/-! ## Arithmetic of the rotor -/

theorem mod_inj {e d j j' : ℕ} (h1 : 1 ≤ j) (h2 : j ≤ d) (h1' : 1 ≤ j') (h2' : j' ≤ d)
    (h : (e + j) % d = (e + j') % d) : j = j' := by
  have h' : j % d = j' % d := Nat.ModEq.add_left_cancel' e h
  have key : ∀ x, 1 ≤ x → x ≤ d → x % d = if x = d then 0 else x := by
    intro x hx1 hx2
    split_ifs with hx
    · subst hx; exact Nat.mod_self _
    · exact Nat.mod_eq_of_lt (lt_of_le_of_ne hx2 hx)
  rw [key j h1 h2, key j' h1' h2'] at h'
  split_ifs at h' <;> omega

theorem mod_ne_of_lt {e d j c : ℕ} (h1 : 1 ≤ j) (hjc : j < c) (hc : c ≤ d) :
    (e + j) % d ≠ (e + c) % d := fun h => by
  have := mod_inj h1 (by omega) (by omega) hc h; omega

theorem mod_full {e d : ℕ} (he : e < d) : (e + d) % d = e := by
  rw [Nat.add_mod_right, Nat.mod_eq_of_lt he]

/-- Every port is reached by one of the offsets `1, …, d`. -/
theorem mod_surj {e d p : ℕ} (he : e < d) (hp : p < d) : ∃ j, 1 ≤ j ∧ j ≤ d ∧ (e + j) % d = p := by
  by_cases h : e < p
  · exact ⟨p - e, by omega, by omega, by rw [show e + (p - e) = p by omega, Nat.mod_eq_of_lt hp]⟩
  · refine ⟨p + d - e, by omega, by omega, ?_⟩
    rw [show e + (p + d - e) = p + d by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hp]

theorem mod_eq_self {e d c : ℕ} (he : e < d) (hc1 : 1 ≤ c) (hc : c ≤ d) (h : (e + c) % d = e) :
    c = d := by
  have : (e + c) % d = (e + d) % d := by rw [h, mod_full he]
  exact mod_inj hc1 hc (by omega) le_rfl this

namespace DSt

variable (G : PortGraph (Fin n) D) (A : DSt n)

/-- The rotor of a node. -/
def rho (v : Fin n) : ℕ := (A.e v + A.cnt v) % G.degree v

/-- The port of the next probe from `h`. -/
def pq (h : Fin n) : ℕ := (A.e h + A.cnt h + 1) % G.degree h

/-- A link of the stack: `c` sits on `p`, `p`'s rotor points to `c`, `c` is still open. -/
def Link (c p : Fin n) : Prop :=
  A.par c = p ∧ A.yp c = A.rho G p ∧ 1 ≤ A.cnt p ∧ A.cnt c < G.degree c ∧
    nb G p (A.yp c) = c ∧ rv G p (A.yp c) = A.e c

/-- The links along the stack. -/
def SChain : List (Fin n) → Prop
  | [] => True
  | [_] => True
  | c :: p :: rest => A.Link G c p ∧ SChain (p :: rest)

/-- What a finished node keeps: its parent in the tree, reached by a probed port. -/
def FinD (v : Fin n) : Prop :=
  A.par v ∈ A.tr ∧ A.yp v < G.degree (A.par v) ∧ nb G (A.par v) (A.yp v) = v ∧
    rv G (A.par v) (A.yp v) = A.e v ∧
    ∃ j, 1 ≤ j ∧ j ≤ A.cnt (A.par v) ∧ A.yp v = (A.e (A.par v) + j) % G.degree (A.par v)

/-- One rotor step inside the tree, from a node other than the head `h`. -/
def Step (h v u : Fin n) : Prop := v ∈ A.tr ∧ v ≠ h ∧ u = nb G v (A.rho G v)

/-- **Every tree node reaches the head** by following the rotors. -/
def Reach : Prop :=
  ∀ h rest, A.stk = h :: rest → ∀ v ∈ A.tr, Relation.ReflTransGen (A.Step G h) v h

/-- **The invariant of the abstract DFS.** -/
structure Inv : Prop where
  nodup : A.stk.Nodup
  ne : A.stk ≠ []
  stk_tr : ∀ v ∈ A.stk, v ∈ A.tr
  e_lt : ∀ v ∈ A.tr, A.e v < G.degree v
  cnt_le : ∀ v ∈ A.tr, A.cnt v ≤ G.degree v
  probe : ∀ v ∈ A.tr, ∀ j, 1 ≤ j → j ≤ A.cnt v → nb G v ((A.e v + j) % G.degree v) ∈ A.tr
  fin : ∀ v ∈ A.tr, v ∉ A.stk → A.cnt v = G.degree v ∧ A.FinD G v
  chain : A.SChain G A.stk
  reach : A.Reach G

/-- The number of probes so far. -/
def F : ℕ := ∑ v ∈ A.tr, A.cnt v

/-! ## The moves -/

/-- One more probe from `h`. -/
def inc (h : Fin n) : DSt n := { A with cnt := Function.update A.cnt h (A.cnt h + 1) }

/-- Push the node `w`, entered from `h` by the port `q` and arriving by `a`. -/
def push (w : Fin n) (a : ℕ) (h : Fin n) (q : ℕ) : DSt n where
  stk := w :: A.stk
  tr := insert w A.tr
  e := Function.update A.e w a
  cnt := Function.update A.cnt w 0
  par := Function.update A.par w h
  yp := Function.update A.yp w q

/-- Pop the head. -/
def pop : DSt n := { A with stk := A.stk.tail }

/-- The state at the start of a level: one node, entry port `p`. -/
def init (u : Fin n) (p : ℕ) : DSt n where
  stk := [u]
  tr := {u}
  e := fun _ => p
  cnt := fun _ => 0
  par := fun _ => u
  yp := fun _ => 0

variable {G A}

/-! ## Congruence -/

/-- Two states agree on the node data of `v`. -/
def Agree (A B : DSt n) (v : Fin n) : Prop :=
  A.e v = B.e v ∧ A.cnt v = B.cnt v ∧ A.par v = B.par v ∧ A.yp v = B.yp v

theorem link_congr {A B : DSt n} {c p : Fin n} (hc : Agree A B c) (hp : Agree A B p)
    (h : A.Link G c p) : B.Link G c p := by
  obtain ⟨c1, c2, c3, c4⟩ := hc
  obtain ⟨p1, p2, p3, p4⟩ := hp
  obtain ⟨l1, l2, l3, l4, l5, l6⟩ := h
  refine ⟨by rw [← c3, l1], ?_, by rw [← p2]; exact l3, by rw [← c2]; exact l4,
    by rw [← c4]; exact l5, by rw [← c4, ← c1]; exact l6⟩
  rw [← c4, l2]; unfold rho; rw [p1, p2]

theorem schain_congr {A B : DSt n} : ∀ {l : List (Fin n)}, (∀ v ∈ l, Agree A B v) →
    A.SChain G l → B.SChain G l
  | [], _, _ => trivial
  | [_], _, _ => trivial
  | c :: p :: rest, hag, h => by
    obtain ⟨h1, h2⟩ := h
    refine ⟨link_congr (hag c (by simp)) (hag p (by simp)) h1, ?_⟩
    exact schain_congr (fun v hv => hag v (List.mem_cons_of_mem _ hv)) h2

theorem agree_inc {h v : Fin n} (hv : v ≠ h) : Agree A (A.inc h) v := by
  refine ⟨rfl, ?_, rfl, rfl⟩
  simp [inc, Function.update_of_ne hv]

theorem agree_push {w v : Fin n} {a : ℕ} {h : Fin n} {q : ℕ} (hv : v ≠ w) :
    Agree A (A.push w a h q) v := by
  simp [Agree, push, Function.update_of_ne hv]

@[simp] theorem inc_stk (h : Fin n) : (A.inc h).stk = A.stk := rfl
@[simp] theorem inc_tr (h : Fin n) : (A.inc h).tr = A.tr := rfl
@[simp] theorem inc_e (h : Fin n) : (A.inc h).e = A.e := rfl
@[simp] theorem inc_par (h : Fin n) : (A.inc h).par = A.par := rfl
@[simp] theorem inc_yp (h : Fin n) : (A.inc h).yp = A.yp := rfl
theorem inc_cnt_self (h : Fin n) : (A.inc h).cnt h = A.cnt h + 1 := by simp [inc]
theorem inc_cnt_ne {h v : Fin n} (hv : v ≠ h) : (A.inc h).cnt v = A.cnt v := by
  simp [inc, Function.update_of_ne hv]
theorem inc_cnt_ge (h v : Fin n) : A.cnt v ≤ (A.inc h).cnt v := by
  by_cases hv : v = h
  · subst hv; rw [inc_cnt_self]; omega
  · rw [inc_cnt_ne hv]

theorem rho_inc_self (h : Fin n) : (A.inc h).rho G h = A.pq G h := by
  unfold rho pq; rw [inc_cnt_self, inc_e]; ring_nf

theorem rho_inc_ne {h v : Fin n} (hv : v ≠ h) : (A.inc h).rho G v = A.rho G v := by
  unfold rho; rw [inc_cnt_ne hv, inc_e]

/-! ## Basic facts -/

theorem pos_deg (hI : A.Inv G) {v : Fin n} (hv : v ∈ A.tr) : 0 < G.degree v :=
  lt_of_le_of_lt (Nat.zero_le _) (hI.e_lt v hv)

theorem pq_lt (hI : A.Inv G) {h : Fin n} (hh : h ∈ A.tr) : A.pq G h < G.degree h :=
  Nat.mod_lt _ (pos_deg hI hh)

theorem rho_lt (hI : A.Inv G) {h : Fin n} (hh : h ∈ A.tr) : A.rho G h < G.degree h :=
  Nat.mod_lt _ (pos_deg hI hh)

theorem head_tr (hI : A.Inv G) {h : Fin n} {rest : List (Fin n)} (hs : A.stk = h :: rest) :
    h ∈ A.tr := hI.stk_tr h (by rw [hs]; simp)

theorem head_link (hI : A.Inv G) {h p : Fin n} {rest : List (Fin n)}
    (hs : A.stk = h :: p :: rest) : A.Link G h p := by
  have := hI.chain; rw [hs] at this; exact this.1

/-- In a chain, a node that is not the head has a predecessor linked to it. -/
theorem schain_pred : ∀ {l : List (Fin n)} {x w : Fin n}, A.SChain G (x :: l) → w ∈ l →
    ∃ c, A.Link G c w ∧ (c = x → l.head? = some w)
  | [], _, _, _, hw => by simp at hw
  | p :: rest, x, w, h, hw => by
    obtain ⟨h1, h2⟩ := h
    rcases List.mem_cons.mp hw with rfl | hw'
    · exact ⟨x, h1, fun _ => rfl⟩
    · obtain ⟨c, hc, hcx⟩ := schain_pred h2 hw'
      refine ⟨c, hc, fun hcx' => ?_⟩
      -- `c = x`: then `x` would be `p`'s predecessor's twin; use the parent field
      subst hcx'
      have e1 : A.par c = p := h1.1
      have e2 : A.par c = w := hc.1
      rw [e1] at e2
      subst e2
      rfl

/-- After the probe from the head: the parent is the target when the scan is complete. -/
theorem back_target (hI : A.Inv G) {h p : Fin n} {rest : List (Fin n)}
    (hs : A.stk = h :: p :: rest) (heq : A.cnt h + 1 = G.degree h) :
    nb G h (A.pq G h) = p ∧ rv G h (A.pq G h) = A.rho G p := by
  have hL := head_link hI hs
  obtain ⟨-, l2, -, -, l5, l6⟩ := hL
  have hhtr := head_tr hI hs
  have hptr : p ∈ A.tr := hI.stk_tr p (by rw [hs]; simp)
  have hq : A.pq G h = A.e h := by
    unfold pq; rw [show A.e h + A.cnt h + 1 = A.e h + G.degree h by omega]
    exact mod_full (hI.e_lt h hhtr)
  have hy : A.yp h < G.degree p := by rw [l2]; exact rho_lt hI hptr
  have hb := nb_back G p hy
  rw [l5] at hb
  rw [hq, ← l6]
  refine ⟨hb.1, ?_⟩
  have := rv_rv G p hy
  rw [l5] at this
  rw [this, l2]

/-! ## The three moves keep the invariant -/

theorem schain_inc {h : Fin n} : ∀ {l : List (Fin n)}, h ∉ l → A.SChain G l →
    (A.inc h).SChain G l := fun hl hc =>
  schain_congr (fun v hv => agree_inc (fun e => hl (e ▸ hv))) hc

/-- The chain after one more probe from the head. -/
theorem schain_inc_head {h : Fin n} {rest : List (Fin n)} (hhr : h ∉ rest)
    (hch : A.SChain G (h :: rest)) (hc : rest = [] ∨ A.cnt h + 1 < G.degree h) :
    (A.inc h).SChain G (h :: rest) := by
  cases rest with
  | nil => trivial
  | cons p rest' =>
    obtain ⟨hL, hrest⟩ := hch
    have hph : p ≠ h := fun e => hhr (by rw [e]; simp)
    refine ⟨?_, schain_inc hhr hrest⟩
    obtain ⟨l1, l2, l3, l4, l5, l6⟩ := hL
    refine ⟨l1, by rw [inc_yp, l2, rho_inc_ne hph], by rw [inc_cnt_ne hph]; exact l3, ?_, l5, l6⟩
    rw [inc_cnt_self]
    rcases hc with h0 | h0
    · cases h0
    · exact h0

theorem rho_push_ne {w v : Fin n} {a : ℕ} {h : Fin n} {q : ℕ} (hv : v ≠ w) :
    (A.push w a h q).rho G v = A.rho G v := by
  simp [rho, push, Function.update_of_ne hv]

theorem rho_push_self {w : Fin n} {a : ℕ} {h : Fin n} {q : ℕ} (ha : a < G.degree w) :
    (A.push w a h q).rho G w = a := by
  simp [rho, push, Nat.mod_eq_of_lt ha]

theorem rho_pop (v : Fin n) : A.pop.rho G v = A.rho G v := rfl

/-! ## The reach invariant -/

theorem reach_inc (hR : A.Reach G) {h : Fin n} {rest : List (Fin n)} (hs : A.stk = h :: rest) :
    (A.inc h).Reach G := by
  intro h' rest' hs' v hv
  rw [inc_stk, hs] at hs'
  have hh : h = h' := (List.cons.inj hs').1
  subst hh
  refine Relation.ReflTransGen.mono ?_ _ _ (hR h rest hs v hv)
  rintro x y ⟨hx, hxh, hy⟩
  exact ⟨hx, hxh, by rw [hy, rho_inc_ne hxh]⟩

theorem reach_pop (hR : A.Reach G) {h p : Fin n} {rest : List (Fin n)}
    (hs : A.stk = h :: p :: rest) (hhtr : h ∈ A.tr) (hstep : nb G h ((A.inc h).rho G h) = p)
    (hph : p ≠ h) : ((A.inc h).pop).Reach G := by
  intro h' rest' hs' v hv
  have hst : ((A.inc h).pop).stk = p :: rest := by simp [pop, hs]
  rw [hst] at hs'
  have hh : p = h' := (List.cons.inj hs').1
  subst hh
  have key : ∀ x, Relation.ReflTransGen (A.Step G h) x h →
      Relation.ReflTransGen (((A.inc h).pop).Step G p) x p := by
    intro x hx
    refine Relation.ReflTransGen.head_induction_on hx ?_ ?_
    · exact Relation.ReflTransGen.single ⟨hhtr, hph.symm, hstep.symm⟩
    · intro a c hac _ ih
      by_cases hap : a = p
      · rw [hap]
      · obtain ⟨ha, hah, hc⟩ := hac
        exact Relation.ReflTransGen.head ⟨ha, hap, by rw [hc, rho_pop, rho_inc_ne hah]⟩ ih
  exact key v (hR h (p :: rest) hs v hv)

theorem reach_push (hR : A.Reach G) {h : Fin n} {rest : List (Fin n)} (hs : A.stk = h :: rest)
    (hhtr : h ∈ A.tr) {q a : ℕ} {w : Fin n} (hq : q = A.pq G h) (hwd : w = nb G h q)
    (hw : w ∉ A.tr) : ((A.inc h).push w a h q).Reach G := by
  intro h' rest' hs' v hv
  have hst : ((A.inc h).push w a h q).stk = w :: h :: rest := by simp [push, hs]
  rw [hst] at hs'
  have hh : w = h' := (List.cons.inj hs').1
  subst hh
  have hwh : w ≠ h := fun e => hw (e ▸ hhtr)
  simp only [push, inc_tr, Finset.mem_insert] at hv
  rcases hv with rfl | hv
  · exact Relation.ReflTransGen.refl
  · have h1 : Relation.ReflTransGen (((A.inc h).push w a h q).Step G w) v h := by
      refine Relation.ReflTransGen.mono ?_ _ _ (hR h rest hs v hv)
      rintro x y ⟨hx, hxh, hy⟩
      have hxw : x ≠ w := fun e => hw (e ▸ hx)
      exact ⟨by simp [push, hx], hxw, by rw [hy, rho_push_ne hxw, rho_inc_ne hxh]⟩
    refine h1.tail ⟨by simp [push, hhtr], hwh.symm, ?_⟩
    rw [rho_push_ne hwh.symm, rho_inc_self, ← hq]; exact hwd

theorem reach_init (G : PortGraph (Fin n) D) (u : Fin n) (p : ℕ) : (init u p).Reach G := by
  intro h rest hs v hv
  have h1 : u = h := (List.cons.inj (show [u] = h :: rest from hs)).1
  have h2 : v = u := by simpa [init] using hv
  rw [h2, h1]

/-- **Bounce** (or a self-loop): only the scan count of the head rises. -/
theorem inv_inc (hI : A.Inv G) {h : Fin n} {rest : List (Fin n)} (hs : A.stk = h :: rest)
    (hlt : A.cnt h < G.degree h) (hw : nb G h (A.pq G h) ∈ A.tr)
    (hc : rest = [] ∨ A.cnt h + 1 < G.degree h) : (A.inc h).Inv G := by
  have hhtr := head_tr hI hs
  have hnd := hI.nodup; rw [hs] at hnd
  have hhr : h ∉ rest := (List.nodup_cons.mp hnd).1
  refine ⟨hI.nodup, hI.ne, hI.stk_tr, hI.e_lt, ?_, ?_, ?_, ?_, reach_inc hI.reach hs⟩
  · intro v hv
    by_cases hvh : v = h
    · subst hvh; rw [inc_cnt_self]; omega
    · rw [inc_cnt_ne hvh]; exact hI.cnt_le v hv
  · intro v hv j hj1 hj2
    simp only [inc_e, inc_tr]
    by_cases hvh : v = h
    · subst hvh
      rw [inc_cnt_self] at hj2
      rcases Nat.lt_or_ge j (A.cnt v + 1) with hj | hj
      · exact hI.probe v hv j hj1 (by omega)
      · rw [show j = A.cnt v + 1 by omega, ← add_assoc]; exact hw
    · rw [inc_cnt_ne hvh] at hj2; exact hI.probe v hv j hj1 hj2
  · intro v hv hvs
    have hvh : v ≠ h := fun e => hvs (by rw [inc_stk, hs, e]; simp)
    obtain ⟨f1, f2, f3, f4, f5, j, hj1, hj2, hj3⟩ := hI.fin v hv hvs
    refine ⟨by rw [inc_cnt_ne hvh]; exact f1, f2, f3, f4, f5, j, hj1,
      le_trans hj2 (inc_cnt_ge h _), hj3⟩
  · show (A.inc h).SChain G (A.inc h).stk
    rw [inc_stk, hs]
    have hch := hI.chain; rw [hs] at hch
    exact schain_inc_head hhr hch hc

/-- **Pop**: the head is finished and the leader enters the parent. -/
theorem inv_pop (hI : A.Inv G) {h p : Fin n} {rest : List (Fin n)}
    (hs : A.stk = h :: p :: rest) (heq : A.cnt h + 1 = G.degree h) :
    ((A.inc h).pop).Inv G ∧ ((A.inc h).pop).stk = p :: rest := by
  have hhtr := head_tr hI hs
  have hnd := hI.nodup; rw [hs] at hnd
  have hhr : h ∉ p :: rest := (List.nodup_cons.mp hnd).1
  have hph : p ≠ h := fun e => hhr (by rw [e]; simp)
  have hL := head_link hI hs
  have hbt := back_target hI hs heq
  have hptr : p ∈ A.tr := hI.stk_tr p (by rw [hs]; simp)
  have hstk : ((A.inc h).pop).stk = p :: rest := by simp [pop, hs]
  refine ⟨⟨?_, ?_, ?_, hI.e_lt, ?_, ?_, ?_, ?_,
    reach_pop hI.reach hs hhtr (by rw [rho_inc_self]; exact hbt.1) hph⟩, hstk⟩
  · rw [hstk]; exact (List.nodup_cons.mp hnd).2
  · rw [hstk]; simp
  · intro v hv; rw [hstk] at hv; exact hI.stk_tr v (by rw [hs]; exact List.mem_cons_of_mem _ hv)
  · intro v hv
    show (A.inc h).cnt v ≤ _
    by_cases hvh : v = h
    · subst hvh; rw [inc_cnt_self]; omega
    · rw [inc_cnt_ne hvh]; exact hI.cnt_le v hv
  · intro v hv j hj1 hj2
    show nb G v (((A.inc h).e v + j) % G.degree v) ∈ A.tr
    change j ≤ (A.inc h).cnt v at hj2
    rw [inc_e]
    by_cases hvh : v = h
    · subst hvh
      rw [inc_cnt_self] at hj2
      rcases Nat.lt_or_ge j (A.cnt v + 1) with hj | hj
      · exact hI.probe v hv j hj1 (by omega)
      · rw [show j = A.cnt v + 1 by omega, ← add_assoc]
        change nb G v (A.pq G v) ∈ A.tr
        rw [hbt.1]; exact hptr
    · rw [inc_cnt_ne hvh] at hj2; exact hI.probe v hv j hj1 hj2
  · intro v hv hvs
    change v ∈ A.tr at hv
    rw [hstk] at hvs
    show (A.inc h).cnt v = _ ∧ (A.inc h).FinD G v
    by_cases hvh : v = h
    · subst hvh
      obtain ⟨l1, l2, l3, l4, l5, l6⟩ := hL
      refine ⟨by rw [inc_cnt_self]; exact heq, ?_⟩
      refine ⟨by rw [inc_par, l1]; exact hptr, ?_, by rw [inc_par, inc_yp, l1]; exact l5,
        by rw [inc_par, inc_yp, l1, inc_e]; exact l6, A.cnt p, l3, ?_, ?_⟩
      · rw [inc_par, inc_yp, l1, l2]; exact rho_lt hI hptr
      · rw [inc_par, l1, inc_cnt_ne hph]
      · rw [inc_par, inc_yp, l1, l2, inc_e]; rfl
    · have hvs' : v ∉ A.stk := by rw [hs]; simp [hvh, hvs]
      obtain ⟨f1, f2, f3, f4, f5, j, hj1, hj2, hj3⟩ := hI.fin v hv hvs'
      exact ⟨by rw [inc_cnt_ne hvh]; exact f1, f2, f3, f4, f5, j, hj1,
        le_trans hj2 (inc_cnt_ge h _), hj3⟩
  · show ((A.inc h).pop).SChain G ((A.inc h).pop).stk
    rw [hstk]
    have hc := hI.chain; rw [hs] at hc
    exact schain_congr (A := A.inc h) (B := (A.inc h).pop) (fun v _ => ⟨rfl, rfl, rfl, rfl⟩)
      (schain_inc hhr hc.2)

/-- **Push**: the target is new. -/
theorem inv_push (hI : A.Inv G) {h : Fin n} {rest : List (Fin n)} (hs : A.stk = h :: rest)
    (hlt : A.cnt h < G.degree h) {q a : ℕ} {w : Fin n} (hq : q = A.pq G h) (hwd : w = nb G h q)
    (had : a = rv G h q) (hw : w ∉ A.tr) : ((A.inc h).push w a h q).Inv G := by
  have hhtr := head_tr hI hs
  have hqlt : q < G.degree h := hq ▸ pq_lt hI hhtr
  have hwb := nb_back G h hqlt
  rw [← hwd, ← had] at hwb
  have hwh : w ≠ h := fun e => hw (e ▸ hhtr)
  have hws : w ∉ A.stk := fun e => hw (hI.stk_tr w e)
  have hnd := hI.nodup; rw [hs] at hnd
  have hch := hI.chain; rw [hs] at hch
  have hc : rest = [] ∨ A.cnt h + 1 < G.degree h := by
    cases rest with
    | nil => exact Or.inl rfl
    | cons p rest' =>
      right
      by_contra hne
      have hbt := back_target hI hs (by omega)
      apply hw
      rw [hwd, hq, hbt.1]
      exact hI.stk_tr p (by rw [hs]; simp)
  have hpw : ∀ v, v ∈ A.tr → v ≠ w := fun v hv e => hw (e ▸ hv)
  have hB : (A.inc h).SChain G (h :: rest) := schain_inc_head (List.nodup_cons.mp hnd).1 hch hc
  refine ⟨?_, by simp [push], ?_, ?_, ?_, ?_, ?_, ?_, reach_push hI.reach hs hhtr hq hwd hw⟩
  · show (w :: A.stk).Nodup
    exact List.nodup_cons.mpr ⟨hws, hI.nodup⟩
  · intro v hv
    simp only [push, inc_stk, inc_tr, List.mem_cons, Finset.mem_insert] at hv ⊢
    rcases hv with rfl | hv
    · left; rfl
    · right; exact hI.stk_tr v hv
  · intro v hv
    simp only [push, inc_tr, Finset.mem_insert] at hv
    rcases hv with rfl | hv
    · simp only [push, Function.update_self]; exact hwb.2
    · simp only [push, Function.update_of_ne (hpw v hv), inc_e]; exact hI.e_lt v hv
  · intro v hv
    simp only [push, inc_tr, Finset.mem_insert] at hv
    rcases hv with rfl | hv
    · simp [push]
    · simp only [push, Function.update_of_ne (hpw v hv)]
      by_cases hvh : v = h
      · subst hvh; rw [inc_cnt_self]; omega
      · rw [inc_cnt_ne hvh]; exact hI.cnt_le v hv
  · intro v hv j hj1 hj2
    simp only [push, inc_tr, Finset.mem_insert] at hv ⊢
    rcases hv with rfl | hv
    · simp [push] at hj2; omega
    · simp only [push, Function.update_of_ne (hpw v hv), inc_e] at hj2 ⊢
      by_cases hvh : v = h
      · subst hvh
        rw [inc_cnt_self] at hj2
        rcases Nat.lt_or_ge j (A.cnt v + 1) with hj | hj
        · right; exact hI.probe v hv j hj1 (by omega)
        · left; rw [show j = A.cnt v + 1 by omega, ← add_assoc, hwd, hq]; rfl
      · rw [inc_cnt_ne hvh] at hj2; right; exact hI.probe v hv j hj1 hj2
  · intro v hv hvs
    simp only [push, inc_tr, inc_stk, Finset.mem_insert, List.mem_cons, not_or] at hv hvs
    obtain ⟨hvw, hvs⟩ := hvs
    rcases hv with rfl | hv
    · exact absurd rfl hvw
    have hvh : v ≠ h := fun e => hvs (by rw [hs, e]; simp)
    obtain ⟨f1, f2, f3, f4, f5, j, hj1, hj2, hj3⟩ := hI.fin v hv hvs
    have hpv : A.par v ≠ w := hpw _ f2
    simp only [push, FinD, Function.update_of_ne hvw, Function.update_of_ne hpv, inc_e, inc_par,
      inc_yp, inc_tr, Finset.mem_insert, inc_cnt_ne hvh]
    exact ⟨f1, Or.inr f2, f3, f4, f5, j, hj1, le_trans hj2 (inc_cnt_ge h _), hj3⟩
  · show ((A.inc h).push w a h q).SChain G (w :: A.stk)
    rw [hs]
    refine ⟨?_, ?_⟩
    · refine ⟨by simp [push], ?_, ?_, ?_, ?_, ?_⟩
      · simp only [push, Function.update_self]
        unfold rho
        simp only [Function.update_of_ne hwh.symm, inc_e, inc_cnt_self]
        rw [hq]; unfold pq; ring_nf
      · simp only [push, Function.update_of_ne hwh.symm, inc_cnt_self]; omega
      · simp only [push, Function.update_self]; have := hwb.2; omega
      · simp only [push, Function.update_self]; exact hwd.symm
      · simp only [push, Function.update_self]; exact had.symm
    · exact schain_congr (fun v hv => agree_push (fun e => hws (by rw [hs, ← e]; exact hv))) hB

/-- **The target of a probe that the run enters is the parent**: if the target `w ≠ h` is in the
tree and its rotor is the arrival port, then `w` is the next node of the stack and the scan of `h`
is complete. -/
theorem enter_class (hI : A.Inv G) {h : Fin n} {rest : List (Fin n)} (hs : A.stk = h :: rest)
    (hlt : A.cnt h < G.degree h) (hwt : nb G h (A.pq G h) ∈ A.tr) (hwh : nb G h (A.pq G h) ≠ h)
    (hρ : A.rho G (nb G h (A.pq G h)) = rv G h (A.pq G h)) :
    ∃ rest', rest = nb G h (A.pq G h) :: rest' ∧ A.cnt h + 1 = G.degree h := by
  set q := A.pq G h with hqdef
  set w := nb G h q with hwdef
  have hhtr := head_tr hI hs
  have hqlt : q < G.degree h := pq_lt hI hhtr
  have hb := nb_back G h hqlt
  have hrr := rv_rv G h hqlt
  rw [← hwdef] at hb hrr
  by_cases hws : w ∈ A.stk
  · -- on the stack: its predecessor is `h`
    have hwr : w ∈ rest := by
      rw [hs] at hws; rcases List.mem_cons.mp hws with e | e
      · exact absurd e hwh
      · exact e
    have hch := hI.chain; rw [hs] at hch
    obtain ⟨c, hc, hcx⟩ := schain_pred hch hwr
    obtain ⟨l1, l2, l3, l4, l5, l6⟩ := hc
    have hyc : A.yp c = rv G h q := by rw [l2, hρ]
    have hch' : c = h := by
      calc c = nb G w (A.yp c) := l5.symm
        _ = nb G w (rv G h q) := by rw [hyc]
        _ = h := hb.1
    obtain ⟨rest', hr⟩ : ∃ rest', rest = w :: rest' := by
      have := hcx hch'
      cases rest with
      | nil => simp at this
      | cons x r => simp at this; exact ⟨r, by rw [this]⟩
    refine ⟨rest', hr, ?_⟩
    have hqe : q = A.e h := by
      calc q = rv G w (rv G h q) := hrr.symm
        _ = rv G w (A.yp c) := by rw [hyc]
        _ = A.e c := l6
        _ = A.e h := by rw [hch']
    have he := hI.e_lt h hhtr
    have h1 : (A.e h + (A.cnt h + 1)) % G.degree h = A.e h := by
      rw [← add_assoc]; show A.pq G h = A.e h; exact hqe
    exact mod_eq_self he (by omega) (by omega) h1
  · -- finished: its rotor is its entry port, which leads back to `h`; a second probe of a port
    exfalso
    obtain ⟨f1, f2, f3, f4, f5, j, hj1, hj2, hj3⟩ := hI.fin w hwt hws
    have hρe : A.rho G w = A.e w := by
      unfold rho; rw [f1, Nat.add_mod_right, Nat.mod_eq_of_lt (hI.e_lt w hwt)]
    have hew : A.e w = rv G h q := by rw [← hρe, hρ]
    have hbp := nb_back G (A.par w) f3
    rw [f4, f5, hew, hb.1] at hbp
    have hph : A.par w = h := hbp.1.symm
    have hrp := rv_rv G (A.par w) f3
    rw [f4, f5, hew, hrr] at hrp
    rw [hph] at hj2 hj3
    have : (A.e h + j) % G.degree h = (A.e h + (A.cnt h + 1)) % G.degree h := by
      rw [← hj3, ← hrp]; show A.pq G h = _; unfold pq; ring_nf
    exact mod_ne_of_lt hj1 (by omega) (by omega) this

/-- A self-loop probe never closes the scan of a node with a parent. -/
theorem self_ok (hI : A.Inv G) {h : Fin n} {rest : List (Fin n)} (hs : A.stk = h :: rest)
    (hlt : A.cnt h < G.degree h) (hself : nb G h (A.pq G h) = h) :
    rest = [] ∨ A.cnt h + 1 < G.degree h := by
  cases rest with
  | nil => exact Or.inl rfl
  | cons p rest' =>
    right
    by_contra hne
    have hbt := back_target hI hs (by omega)
    have hnd := hI.nodup; rw [hs] at hnd
    apply (List.nodup_cons.mp hnd).1
    rw [← hself, hbt.1]; simp

/-! ## Closure and counting -/

/-- **Closure**: a stack of one node whose ports are all probed leaves no port out of the tree. -/
theorem closure (hI : A.Inv G) {r : Fin n} (hs : A.stk = [r]) (heq : A.cnt r = G.degree r) :
    ∀ v ∈ A.tr, ∀ p, p < G.degree v → nb G v p ∈ A.tr := by
  intro v hv p hp
  have hcv : A.cnt v = G.degree v := by
    by_cases hvr : v = r
    · rw [hvr]; exact heq
    · exact (hI.fin v hv (by rw [hs]; simp [hvr])).1
  obtain ⟨j, hj1, hj2, hj3⟩ := mod_surj (hI.e_lt v hv) hp
  rw [← hj3]; exact hI.probe v hv j hj1 (by omega)

/-- With a connected graph, the closed tree is the whole graph. -/
theorem tr_univ (hconn : ∀ u v, Relation.ReflTransGen (PAdj G) u v) {u : Fin n} (hu : u ∈ A.tr)
    (hcl : ∀ v ∈ A.tr, ∀ p, p < G.degree v → nb G v p ∈ A.tr) : ∀ v, v ∈ A.tr := by
  intro v
  induction hconn u v with
  | refl => exact hu
  | tail _ hab ih =>
    obtain ⟨q, hq, rfl⟩ := padj_nb hab
    exact hcl _ ih q hq

/-- The probes of a node lead to distinct nodes of the tree. -/
theorem cnt_le_card (hI : A.Inv G) {v : Fin n} (hv : v ∈ A.tr) : A.cnt v ≤ A.tr.card := by
  have hpos := pos_deg hI hv
  have hc := hI.cnt_le v hv
  have := Finset.card_le_card_of_injOn (s := Finset.Icc 1 (A.cnt v)) (t := A.tr)
    (fun j => nb G v ((A.e v + j) % G.degree v)) ?_ ?_
  · simpa using this
  · intro j hj
    simp only [Finset.coe_Icc, Set.mem_Icc] at hj
    exact hI.probe v hv j hj.1 hj.2
  · intro j hj j' hj' hjj
    simp only [Finset.coe_Icc, Set.mem_Icc] at hj hj'
    have := nb_inj G v (Nat.mod_lt _ hpos) (Nat.mod_lt _ hpos) hjj
    exact mod_inj hj.1 (by omega) hj'.1 (by omega) this

theorem F_le_deg (hI : A.Inv G) : A.F ≤ ∑ v ∈ A.tr, G.degree v :=
  Finset.sum_le_sum fun v hv => hI.cnt_le v hv

theorem F_le_sq (hI : A.Inv G) : A.F ≤ A.tr.card * A.tr.card := by
  calc A.F ≤ ∑ _v ∈ A.tr, A.tr.card := Finset.sum_le_sum fun v hv => cnt_le_card hI hv
    _ = A.tr.card * A.tr.card := by rw [Finset.sum_const, smul_eq_mul]

theorem F_inc {h : Fin n} (hh : h ∈ A.tr) : (A.inc h).F = A.F + 1 := by
  unfold F
  rw [inc_tr, ← Finset.add_sum_erase _ _ hh, ← Finset.add_sum_erase _ _ hh, inc_cnt_self,
    Finset.sum_congr rfl (fun v hv => inc_cnt_ne (Finset.ne_of_mem_erase hv))]
  ring

theorem F_push {w : Fin n} {a : ℕ} {h : Fin n} {q : ℕ} (hw : w ∉ A.tr) :
    (A.push w a h q).F = A.F := by
  unfold F
  simp only [push]
  rw [Finset.sum_insert hw, Function.update_self, zero_add]
  exact Finset.sum_congr rfl (fun v hv => Function.update_of_ne (fun e => hw (by rw [← e]; exact hv)) _ _)

theorem F_pop : A.pop.F = A.F := rfl

theorem inv_init (G : PortGraph (Fin n) D) {u : Fin n} {p : ℕ} (hp : p < G.degree u) :
    (init u p).Inv G := by
  refine ⟨by simp [init], by simp [init], by simp [init], ?_, by simp [init], ?_, ?_, trivial,
    reach_init G u p⟩
  · intro v hv; simp [init] at hv; subst hv; exact hp
  · intro v hv j hj1 hj2; simp [init] at hj2; omega
  · intro v hv hvs; simp [init] at hv hvs; exact absurd hv hvs

end DSt

end MobilityMatters.Survey.Dispersion.Asvl

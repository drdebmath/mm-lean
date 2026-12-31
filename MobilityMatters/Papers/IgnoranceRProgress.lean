module

public import MobilityMatters.Papers.IgnoranceRCost
public import MobilityMatters.Papers.IgnoranceRSafety

@[expose] public section

/-!
# Ignorance-R: progress and termination (`proof/bhs-ignorance-repair.md`, §4.4–§4.5)

* **A potential** (`phi`): every agent has a rank that grows along its own events, and resets
  only when it takes a request or starts a cautious step, which the global part (requests
  taken, ports no longer unexplored, weighted more than any rank) pays for.  Every event either
  leaves the configuration unchanged or raises `phi` (`phi_step`), and `phi` is bounded
  (`phi_le`).
* **A quiet instant** (`exists_quiet`): under a fair schedule the configuration stops changing
  (if it is not quiet, some agent's event changes it, and fairness delivers that event while
  nothing else changes).
* **Lemma P** (`quiet_stopped`): in a quiet configuration every alive agent has stopped, at the
  home base, with a covering walk: otherwise the visited nodes would be closed under the links
  of `G − b`, hence all of `V − b` (2-connectivity), and the directory would be full.
* `ignoranceR_cost`: the theorem of §3.1 for one instance: a survivor, every survivor stopped
  with a covering walk, at most `8 n²` moves.
-/

namespace MobilityMatters.Papers.IgnoranceR

open MobilityMatters.Graphs.AgentsRound MobilityMatters.Papers.BlackHoleModel
open MobilityMatters.Assemble.BlackHole
open Classical

set_option linter.unusedSectionVars false

/-! ## The potential -/

section Phi

variable {V : Type*} {D k : ℕ} (G : PortGraph V D) (h : V) (n : ℕ)

/-- The progress of a walk with `ℓ` ports left, at a node or in transit. -/
def walkRank (L ℓ : ℕ) (here : Bool) : ℕ := 2 * (L - ℓ) + (if here then 1 else 0)

/-- The rank of an agent at a node (`here = true`) or in transit, by mode. -/
def modeRank (L : ℕ) (s : RState D) (here : Bool) : ℕ :=
  match s.mode with
  | .GO => walkRank L s.todo.length here
  | .OUT => if here then 1 else 0
  | .BACK => if here then 3 else 2
  | .BACKNEW => if here then 3 else 2
  | .REG => 4 + walkRank L s.todo.length here
  | .RET => 6 + 2 * L + walkRank L s.todo.length here
  | .X => 8 + 4 * L
  | .HOME => 9 + 4 * L + walkRank L s.todo.length here
  | .W => 11 + 6 * L

/-- The rank of an agent. -/
def rank (L : ℕ) (s : RState D) : Status D → ℕ
  | .here => modeRank L s true
  | .transit _ => modeRank L s false
  | .dead => 1
  | .done _ => 12 + 6 * L

/-- The requests taken. -/
def taken (d : List (Entry D)) : ℕ := (d.map (fun e => 2 - e.req)).sum

/-- **The potential** of a configuration. -/
noncomputable def phi [Fintype V] (c : Config V (RState D) (RBoard D) D k) : ℕ :=
  (∑ i, rank n (c.state i) (c.status i)) +
    (13 + 6 * n) * (taken (c.board h).dir + ∑ x, touched G x (c.board x))

end Phi

section PhiLemmas

variable {V : Type*} [Fintype V] {D k : ℕ} {G : PortGraph V D} {b h : V} {n : ℕ}
variable {c : Config V (RState D) (RBoard D) D k} {i : Fin k}

lemma walkRank_le (L ℓ : ℕ) (here : Bool) : walkRank L ℓ here ≤ 2 * L + 1 := by
  unfold walkRank; split_ifs <;> omega

lemma rank_le (L : ℕ) (s : RState D) (st : Status D) : rank L s st ≤ 12 + 6 * L := by
  have := walkRank_le L s.todo.length true
  have := walkRank_le L s.todo.length false
  cases st <;> simp only [rank, modeRank]
  · cases s.mode <;> simp only <;> (try split_ifs) <;> omega
  · cases s.mode <;> simp only <;> (try split_ifs) <;> omega
  · omega
  · omega

lemma taken_append_new (d : List (Entry D)) (f b : List (Fin D)) :
    taken (d ++ [⟨f, b, 2⟩]) = taken d := by
  simp [taken]

lemma taken_take {d : List (Entry D)} {j : ℕ} (hj : j < d.length) {e : Entry D}
    (hje : d[j] = e) (h1 : 0 < e.req) (h2 : e.req ≤ 2) :
    taken (d.set j { e with req := e.req - 1 }) = taken d + 1 := by
  have := sum_map_set (fun e : Entry D => 2 - e.req) d j hj { e with req := e.req - 1 }
  unfold taken
  rw [hje] at this
  simp only at this
  omega

lemma touched_setPort_le {x : V} {β : RBoard D} {p : Fin D} {st : PState}
    (hst : st ≠ .unexplored) : touched G x β ≤ touched G x (setPort β p st) := by
  apply Finset.card_le_card
  intro r hr
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, setPort_port] at hr ⊢
  refine ⟨hr.1, ?_⟩
  split_ifs
  · exact hst
  · exact hr.2

lemma touched_blank (x : V) : touched G x (blank D) = 0 := by
  simp [touched, blank]

lemma touched_homeInit (x : V) : touched G x (homeInit D) = 0 := by
  simp [touched, homeInit]

/-- The potential after an action of `i`. -/
lemma phi_actStep_of {s' : RState D} {nb : RBoard D} {a : Action D}
    (hr : (ignoranceR n D).act (c.state i) (viewOf (net G) c i) = (s', nb, a))
    (hs : c.status i = .here)
    (hc : rank n (c.state i) .here + (13 + 6 * n) * (taken (c.board h).dir +
        touched G (c.pos i) (c.board (c.pos i))) <
      rank n s' (afterAct (net G) (c.pos i) a) + (13 + 6 * n) *
        (taken (Function.update c.board (c.pos i) nb h).dir + touched G (c.pos i) nb)) :
    phi G h n c < phi G h n (actStep (net G) (ignoranceR n D) c i) := by
  unfold phi actStep
  rw [hr]
  dsimp only
  have h1 := sum_update_add (fun j => (c.state j, c.status j)) (fun _ q => rank n q.1 q.2) i
    (s', afterAct (net G) (c.pos i) a)
  have h1' : ∑ j, rank n (Function.update c.state i s' j)
      (Function.update c.status i (afterAct (net G) (c.pos i) a) j) =
      ∑ j, (fun _ q => rank n q.1 q.2) j (Function.update (fun j => (c.state j, c.status j)) i
        (s', afterAct (net G) (c.pos i) a) j) := by
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : j = i
    · subst hj; simp
    · simp [Function.update_of_ne hj]
  have h2 := sum_update_add c.board (fun y β => touched G y β) (c.pos i) nb
  simp only [hs] at h1
  rw [h1']
  nlinarith

lemma phi_actStep_silent {s' : RState D} {a : Action D}
    (hr : (ignoranceR n D).act (c.state i) (viewOf (net G) c i) = (s', c.board (c.pos i), a))
    (hs : c.status i = .here)
    (hc : rank n (c.state i) .here < rank n s' (afterAct (net G) (c.pos i) a)) :
    phi G h n c < phi G h n (actStep (net G) (ignoranceR n D) c i) := by
  refine phi_actStep_of hr hs ?_
  rw [Function.update_eq_self]
  omega

/-- An action that changes nothing. -/
lemma actStep_noop (hr : (ignoranceR n D).act (c.state i) (viewOf (net G) c i) =
      (c.state i, c.board (c.pos i), .wait)) (hs : c.status i = .here) :
    actStep (net G) (ignoranceR n D) c i = c := by
  unfold actStep
  rw [hr]
  dsimp only
  rw [Function.update_eq_self, Function.update_eq_self]
  have : Function.update c.status i (afterAct (net G) (c.pos i) .wait) = c.status := by
    rw [afterAct_wait, ← hs, Function.update_eq_self]
  rw [this]

end PhiLemmas

/-! ## Every event that changes the configuration raises the potential -/

section PhiRows

variable {V : Type*} [Fintype V] {D k : ℕ} {G : PortGraph V D} {b h : V} {n : ℕ}
variable {c : Config V (RState D) (RBoard D) D k} {i : Fin k}

lemma walkOK_len {x0 x : V} {path todo : List (Fin D)} {st : Status D}
    (hw : WalkOK G x0 path todo x st) : todo.length ≤ path.length := by
  rcases hw with ⟨-, pre, rfl, -⟩ | ⟨p, -, pre, rfl, -⟩ <;> simp <;> omega

/-- The paths of an agent on duty are shorter than `n`. -/
lemma Inv.len_lt (hn : n = Fintype.card V) (hI : Inv G b h c) {s : RState D}
    (hs : InDir (c.board h).dir s) : s.fwd.length < n ∧ s.bwd.length < n := by
  obtain ⟨-, -, -, -, h1, h2⟩ := hI.g.entry_of hs
  have := hI.g.dir_length_le
  omega

lemma walkRank_step {L : ℕ} {ts : List (Fin D)} {t : Fin D} (hL : (t :: ts).length ≤ L) :
    walkRank L (t :: ts).length true < walkRank L ts.length false := by
  simp only [walkRank, List.length_cons] at hL ⊢
  simp only [↓reduceIte, Bool.false_eq_true]
  omega

lemma phi_act_walk (hs : c.status i = .here) {t : Fin D} {ts : List (Fin D)}
    (ht : (c.state i).todo = t :: ts) (htd : t.val < G.degree (c.pos i))
    (hL : (t :: ts).length ≤ n)
    (hr : (ignoranceR n D).act (c.state i) (viewOf (net G) c i) =
      ({ c.state i with todo := ts }, c.board (c.pos i), .go t))
    (hmode : (c.state i).mode = .GO ∨ (c.state i).mode = .RET ∨ (c.state i).mode = .REG ∨
      (c.state i).mode = .HOME) :
    phi G h n c < phi G h n (actStep (net G) (ignoranceR n D) c i) := by
  refine phi_actStep_silent hr hs ?_
  rw [afterAct_go htd]
  have := walkRank_step (L := n) hL
  rw [← ht] at this
  rcases hmode with hm | hm | hm | hm <;> simp only [rank, modeRank, hm] <;> omega

lemma phi_act_W_vis (hn : n = Fintype.card V) (hI : Inv G b h c) (hs : c.status i = .here)
    (hm : (c.state i).mode = .W) (hv : (c.board (c.pos i)).visited = true)
    (hact : (c.board (c.pos i)).dir.length = n - 1 ∨ takeReq (c.board (c.pos i)).dir ≠ none) :
    phi G h n c < phi G h n (actStep (net G) (ignoranceR n D) c i) := by
  have hA := hI.ag i
  simp only [AgOK, hm, hs] at hA
  have hpos : c.pos i = h := hA.1
  rw [hpos] at hv hact
  have hrk : rank n (c.state i) .here = 11 + 6 * n := by simp [rank, modeRank, hm]
  by_cases hlen : (c.board h).dir.length = n - 1
  · refine phi_actStep_silent (s' := c.state i) (a := .stop (walkOf (c.board h).dir)) ?_ hs ?_
    · simp [ignoranceR, viewOf, actR, hm, hpos, hv, hlen]
    · rw [afterAct_stop, hrk]; simp [rank]
  · have hact' : takeReq (c.board h).dir ≠ none := hact.resolve_left hlen
    cases ht : takeReq (c.board h).dir with
    | none => exact absurd ht hact'
    | some r =>
      obtain ⟨e, d'⟩ := r
      obtain ⟨j₀, hj₀, hje, hreq, hd'⟩ := takeReq_some ht
      have heh : e ∈ (c.board h).dir := hje ▸ List.getElem_mem hj₀
      obtain ⟨-, -, -, -, -, -, hreq2⟩ := hI.g.entries e heh
      set s' : RState D := { c.state i with mode := .GO, fwd := e.fwd, bwd := e.bwd, todo := e.fwd }
      refine phi_actStep_of (s' := s') (nb := { c.board h with dir := d' }) (a := .wait) ?_ hs ?_
      · simp [ignoranceR, viewOf, actR, hm, hpos, hv, hlen, ht, s']
      · have h1 : taken (Function.update c.board (c.pos i) { c.board h with dir := d' } h).dir =
            taken (c.board h).dir + 1 := by
          rw [hpos, Function.update_self, hd']; exact taken_take hj₀ hje hreq hreq2
        have h2 : touched G (c.pos i) { c.board h with dir := d' } =
            touched G (c.pos i) (c.board (c.pos i)) := by
          rw [hpos]; rfl
        rw [h1, h2, hrk, afterAct_wait]
        have := rank_le n s' .here
        nlinarith

lemma actStep_W_wait (hI : Inv G b h c) (hs : c.status i = .here) (hm : (c.state i).mode = .W)
    (hv : (c.board (c.pos i)).visited = true)
    (hlen : (c.board (c.pos i)).dir.length ≠ n - 1) (ht : takeReq (c.board (c.pos i)).dir = none) :
    actStep (net G) (ignoranceR n D) c i = c := by
  refine actStep_noop ?_ hs
  simp [ignoranceR, viewOf, actR, hm, hv, hlen, ht]

lemma phi_act_W_unvis (hn : n = Fintype.card V) (hhb : h ≠ b) (hI : Inv G b h c)
    (hs : c.status i = .here) (hm : (c.state i).mode = .W) (hv' : (c.board h).visited = false) :
    phi G h n c < phi G h n (actStep (net G) (ignoranceR n D) c i) := by
  have hpos : c.pos i = h := by
    have hA := hI.ag i
    simp only [AgOK, hm] at hA
    exact hA.1
  set c₁ : Config V (RState D) (RBoard D) D k :=
    { c with board := Function.update c.board h (homeInit D) } with hc₁
  have heq : actStep (net G) (ignoranceR n D) c i = actStep (net G) (ignoranceR n D) c₁ i := by
    have hr : (ignoranceR n D).act (c.state i) (viewOf (net G) c i) =
        (ignoranceR n D).act (c₁.state i) (viewOf (net G) c₁ i) := by
      simp only [ignoranceR, viewOf, c₁, hpos, Function.update_self]
      exact actR_W_unvisited hm hv' _ _
    unfold actStep
    rw [← hr]
    simp [c₁, hpos]
  have hphi : phi G h n c₁ = phi G h n c := by
    have hblank := hI.g.blank h hv'
    have h2 := sum_update_add c.board (fun y β => touched G y β) h (homeInit D)
    simp only [phi, c₁, Function.update_self]
    rw [hblank, touched_blank, touched_homeInit] at h2
    rw [hblank]
    have h3 : taken (homeInit D).dir = 0 := by simp [homeInit, taken]
    have h4 : taken (blank D).dir = 0 := by simp [blank, taken]
    rw [h3, h4]
    have h5 : ∑ x, touched G x (Function.update c.board h (homeInit D) x) =
        ∑ x, touched G x (c.board x) := by omega
    rw [h5]
  have hI₁ := inv_homeInit hhb hI hv'
  have h1 := phi_act_W_vis hn hI₁ hs hm (by simp [c₁, hpos, homeInit])
    (Or.inr (by simp [c₁, hpos, homeInit, takeReq]))
  rw [heq, ← hphi]; exact h1

lemma phi_act_W (hn : n = Fintype.card V) (hhb : h ≠ b) (hI : Inv G b h c)
    (hs : c.status i = .here) (hm : (c.state i).mode = .W) :
    actStep (net G) (ignoranceR n D) c i = c ∨
      phi G h n c < phi G h n (actStep (net G) (ignoranceR n D) c i) := by
  have hpos : c.pos i = h := by
    have hA := hI.ag i
    simp only [AgOK, hm] at hA
    exact hA.1
  by_cases hv : (c.board h).visited = true
  · by_cases hact : (c.board (c.pos i)).dir.length = n - 1 ∨
        takeReq (c.board (c.pos i)).dir ≠ none
    · exact Or.inr (phi_act_W_vis hn hI hs hm (hpos ▸ hv) hact)
    · push Not at hact
      exact Or.inl (actStep_W_wait hI hs hm (hpos ▸ hv) hact.1 hact.2)
  · exact Or.inr (phi_act_W_unvis hn hhb hI hs hm (by simpa using hv))

lemma phi_act_GO (hn : n = Fintype.card V) (hI : Inv G b h c) (hs : c.status i = .here)
    (hm : (c.state i).mode = .GO) :
    phi G h n c < phi G h n (actStep (net G) (ignoranceR n D) c i) := by
  have hA := hI.ag i
  simp only [AgOK, hm, hs] at hA
  obtain ⟨hin, hw⟩ := hA
  obtain ⟨u, hsf, -, -⟩ := hI.g.entry_of hin
  have hlen := hI.len_lt hn hin
  have hwl := walkOK_len hw
  cases ht : (c.state i).todo with
  | cons t ts =>
    rw [ht] at hw hwl
    obtain ⟨htd, -⟩ := walkOK_next hsf hw
    exact phi_act_walk hs ht htd (by omega) (by simp [ignoranceR, viewOf, actR, hm, ht]) (Or.inl hm)
  | nil =>
    refine phi_actStep_silent (s' := { c.state i with mode := .X }) (a := .wait) ?_ hs ?_
    · simp [ignoranceR, viewOf, actR, hm, ht]
    · have := walkRank_le n 0 true
      simp only [rank, modeRank, hm, ht, afterAct_wait, List.length_nil] at this ⊢
      omega

lemma phi_act_RET (hn : n = Fintype.card V) (hI : Inv G b h c) (hs : c.status i = .here)
    (hm : (c.state i).mode = .RET) :
    phi G h n c < phi G h n (actStep (net G) (ignoranceR n D) c i) := by
  have hA := hI.ag i
  simp only [AgOK, hm, hs] at hA
  obtain ⟨hin, hw⟩ := hA
  obtain ⟨u, hsf, -, -⟩ := hI.g.entry_of hin
  have hlen := hI.len_lt hn hin
  have hwl := walkOK_len hw
  cases ht : (c.state i).todo with
  | cons t ts =>
    rw [ht] at hw hwl
    obtain ⟨htd, -⟩ := walkOK_next hsf hw
    exact phi_act_walk hs ht htd (by omega) (by simp [ignoranceR, viewOf, actR, hm, ht])
      (Or.inr (Or.inl hm))
  | nil =>
    refine phi_actStep_silent (s' := { c.state i with mode := .X }) (a := .wait) ?_ hs ?_
    · simp [ignoranceR, viewOf, actR, hm, ht]
    · have := walkRank_le n 0 true
      simp only [rank, modeRank, hm, ht, afterAct_wait, List.length_nil] at this ⊢
      omega

lemma phi_act_X (hI : Inv G b h c) (hs : c.status i = .here) (hm : (c.state i).mode = .X) :
    phi G h n c < phi G h n (actStep (net G) (ignoranceR n D) c i) := by
  have hrk : rank n (c.state i) .here = 8 + 4 * n := by simp [rank, modeRank, hm]
  cases hp : firstUnexp (G.degree (c.pos i)) (c.board (c.pos i)).port with
  | none =>
    refine phi_actStep_silent (s' := { c.state i with mode := .HOME, todo := (c.state i).bwd })
      (a := .wait) ?_ hs ?_
    · simp [ignoranceR, viewOf, actR, hm, hp]
    · rw [hrk]; simp only [rank, modeRank, afterAct_wait, walkRank]; omega
  | some p =>
    obtain ⟨hpd, hpu⟩ := firstUnexp_some hp
    refine phi_actStep_of (s' := { c.state i with mode := .OUT, p := some p })
      (nb := setPort (c.board (c.pos i)) p .dangerous) (a := .go p) ?_ hs ?_
    · simp [ignoranceR, viewOf, actR, hm, hp]
    · rw [afterAct_go hpd, update_dir_of (by simp), touched_setPort_new hpd hpu (by simp), hrk]
      simp only [rank, modeRank, Bool.false_eq_true, ↓reduceIte]
      nlinarith

lemma phi_act_OUT (hI : Inv G b h c) (hs : c.status i = .here) (hm : (c.state i).mode = .OUT) :
    phi G h n c < phi G h n (actStep (net G) (ignoranceR n D) c i) := by
  have hg := hI.g
  have hA := hI.ag i
  simp only [AgOK, hm, hs] at hA
  obtain ⟨hin, p, u, hp, hf, hpu, hst⟩ := hA
  have hrk : rank n (c.state i) .here = 1 := by simp [rank, modeRank, hm]
  rcases hst with ⟨h1, -⟩ | ⟨-, hpos, hen⟩ | ⟨h3, -⟩
  · cases h1
  · have hq : (G.rev u p).val < G.degree (c.pos i) := hpos ▸ G.rev_valid u p hpu
    by_cases hvv : (c.board (c.pos i)).visited = true
    · refine phi_actStep_of (s' := { c.state i with mode := .BACK })
        (nb := setPort (c.board (c.pos i)) (G.rev u p) .explored) (a := .go (G.rev u p)) ?_ hs ?_
      · simp [ignoranceR, viewOf, actR, hm, hen, hvv]
      · rw [afterAct_go hq, update_dir_of (by simp), hrk]
        have := touched_setPort_le (G := G) (x := c.pos i) (β := c.board (c.pos i))
          (p := G.rev u p) (st := .explored) (by simp)
        simp only [rank, modeRank, Bool.false_eq_true, ↓reduceIte]
        nlinarith
    · have hvv' : (c.board (c.pos i)).visited = false := by simpa using hvv
      refine phi_actStep_of (s' := { c.state i with mode := .BACKNEW, q := some (G.rev u p) })
        (nb := newBoard (G.rev u p)) (a := .go (G.rev u p)) ?_ hs ?_
      · simp [ignoranceR, viewOf, actR, hm, hen, hvv']
      · rw [afterAct_go hq, update_dir_of (by simp [newBoard, hg.blank _ hvv', blank]), hrk,
          hg.blank _ hvv', touched_blank]
        simp only [rank, modeRank, Bool.false_eq_true, ↓reduceIte]
        nlinarith
  · cases h3

lemma phi_act_BACK (hI : Inv G b h c) (hs : c.status i = .here) (hm : (c.state i).mode = .BACK) :
    phi G h n c < phi G h n (actStep (net G) (ignoranceR n D) c i) := by
  have hA := hI.ag i
  simp only [AgOK, hm, hs] at hA
  obtain ⟨-, p, u, hp, -, -, -, -, -⟩ := hA
  refine phi_actStep_of (s' := { c.state i with mode := .X })
    (nb := setPort (c.board (c.pos i)) p .explored) (a := .wait) ?_ hs ?_
  · simp [ignoranceR, viewOf, actR, hm, hp, markExplored]
  · rw [afterAct_wait, update_dir_of (by simp)]
    have := touched_setPort_le (G := G) (x := c.pos i) (β := c.board (c.pos i)) (p := p)
      (st := .explored) (by simp)
    simp only [rank, modeRank, hm, ↓reduceIte]
    nlinarith

lemma phi_act_BACKNEW (hI : Inv G b h c) (hs : c.status i = .here)
    (hm : (c.state i).mode = .BACKNEW) :
    phi G h n c < phi G h n (actStep (net G) (ignoranceR n D) c i) := by
  have hA := hI.ag i
  simp only [AgOK, hm, hs] at hA
  obtain ⟨-, p, u, hp, -, -, -, -, -, -⟩ := hA
  refine phi_actStep_of (s' := { c.state i with mode := .REG, todo := (c.state i).bwd })
    (nb := setPort (c.board (c.pos i)) p .explored) (a := .wait) ?_ hs ?_
  · simp [ignoranceR, viewOf, actR, hm, hp, markExplored]
  · rw [afterAct_wait, update_dir_of (by simp)]
    have := touched_setPort_le (G := G) (x := c.pos i) (β := c.board (c.pos i)) (p := p)
      (st := .explored) (by simp)
    simp only [rank, modeRank, hm, ↓reduceIte, walkRank]
    nlinarith

lemma phi_act_REG (hn : n = Fintype.card V) (hI : Inv G b h c) (hs : c.status i = .here)
    (hm : (c.state i).mode = .REG) :
    phi G h n c < phi G h n (actStep (net G) (ignoranceR n D) c i) := by
  have hg := hI.g
  have hA := hI.ag i
  simp only [AgOK, hm, hs] at hA
  obtain ⟨hin, p, u, hp, hf, hpu, hnb, hvis, hq, hw⟩ := hA
  obtain ⟨u', hsf, hsb, -⟩ := hg.entry_of hin
  have hu : u' = u := safeP_unique hsf hf
  subst hu
  have hlen := hI.len_lt hn hin
  have hwl := walkOK_len hw
  cases ht : (c.state i).todo with
  | cons t ts =>
    rw [ht] at hw hwl
    obtain ⟨htd, -⟩ := walkOK_next hsb hw
    exact phi_act_walk hs ht htd (by omega) (by simp [ignoranceR, viewOf, actR, hm, ht])
      (Or.inr (Or.inr (Or.inl hm)))
  | nil =>
    rw [ht] at hw
    have hposh : c.pos i = h := (safeP_unique hsb (walkOK_done hw)).symm
    refine phi_actStep_of (s' := { c.state i with mode := .RET, todo := (c.state i).fwd })
      (nb := { c.board (c.pos i) with dir := (c.board (c.pos i)).dir ++ [newEntry (c.state i)] })
      (a := .wait) ?_ hs ?_
    · simp [ignoranceR, viewOf, actR, hm, ht]
    · have h1 : taken (Function.update c.board (c.pos i)
          { c.board (c.pos i) with dir := (c.board (c.pos i)).dir ++ [newEntry (c.state i)] } h).dir =
          taken (c.board h).dir := by
        rw [hposh, Function.update_self]; exact taken_append_new _ _ _
      have h2 : touched G (c.pos i)
          { c.board (c.pos i) with dir := (c.board (c.pos i)).dir ++ [newEntry (c.state i)] } =
          touched G (c.pos i) (c.board (c.pos i)) := rfl
      rw [h1, h2, afterAct_wait]
      simp only [rank, modeRank, hm, ht, walkRank, ↓reduceIte, List.length_nil]
      omega

lemma phi_act_HOME (hn : n = Fintype.card V) (hI : Inv G b h c) (hs : c.status i = .here)
    (hm : (c.state i).mode = .HOME) :
    phi G h n c < phi G h n (actStep (net G) (ignoranceR n D) c i) := by
  have hg := hI.g
  have hA := hI.ag i
  simp only [AgOK, hm, hs] at hA
  obtain ⟨hin, u, hf, -, hw⟩ := hA
  obtain ⟨u', hsf, hsb, -⟩ := hg.entry_of hin
  have hu : u' = u := safeP_unique hsf hf
  subst hu
  have hlen := hI.len_lt hn hin
  have hwl := walkOK_len hw
  cases ht : (c.state i).todo with
  | cons t ts =>
    rw [ht] at hw hwl
    obtain ⟨htd, -⟩ := walkOK_next hsb hw
    exact phi_act_walk hs ht htd (by omega) (by simp [ignoranceR, viewOf, actR, hm, ht])
      (Or.inr (Or.inr (Or.inr hm)))
  | nil =>
    refine phi_actStep_silent (s' := { c.state i with mode := .W }) (a := .wait) ?_ hs ?_
    · simp [ignoranceR, viewOf, actR, hm, ht]
    · simp only [rank, modeRank, hm, ht, afterAct_wait, walkRank, List.length_nil, ↓reduceIte]
      omega

/-- An arrival raises the potential. -/
lemma phi_arrive (hhb : h ≠ b) (hI : Inv G b h c) {p : Fin D} (hs : c.status i = .transit p) :
    phi G h n c < phi G h n (arriveStep (net G) b c i p) := by
  -- the mode of an agent in transit is neither `W` nor `X`
  have hmode : (c.state i).mode ≠ .W ∧ (c.state i).mode ≠ .X := by
    have hA := hI.ag i
    rw [hs] at hA
    constructor <;> intro hm <;> simp [AgOK, hm] at hA
  have hlt : rank n (c.state i) (.transit p) < rank n (c.state i) .here := by
    cases hm : (c.state i).mode <;> simp [hm] at hmode <;>
      simp only [rank, modeRank, hm, walkRank, ↓reduceIte, Bool.false_eq_true] <;> omega
  have hsum : ∀ x : Status D, ∑ j, rank n (c.state j) (Function.update c.status i x j) +
      rank n (c.state i) (c.status i) = ∑ j, rank n (c.state j) (c.status j) +
        rank n (c.state i) x :=
    fun x => sum_update_add c.status (fun j y => rank n (c.state j) y) i x
  have hI' := inv_arrive hI hs
  unfold phi
  unfold arriveStep at hI' ⊢
  split_ifs with hb
  · dsimp only
    rw [ite_cond_eq_true _ _ (eq_true hb)] at hI'
    have hd := (hI'.dead_info (i := i) (by simp)).1
    simp only at hd
    have hlt' : rank n (c.state i) (.transit p) < rank n (c.state i) .dead := by
      simp [rank, modeRank, hd]
    have := hsum .dead
    rw [hs] at this
    omega
  · dsimp only
    have := hsum .here
    rw [hs] at this
    omega

/-- **Every event either changes nothing or raises the potential.** -/
theorem phi_step (hn : n = Fintype.card V) (hhb : h ≠ b) (hI : Inv G b h c) (e : Fin k × Bool) :
    step (net G) b (ignoranceR n D) c e = c ∨
      phi G h n c < phi G h n (step (net G) b (ignoranceR n D) c e) := by
  obtain ⟨i, x⟩ := e
  cases x with
  | false => left; simp
  | true =>
    cases hs : c.status i with
    | here =>
      rw [step_here _ _ _ c i hs]
      cases hm : (c.state i).mode
      · exact phi_act_W hn hhb hI hs hm
      · exact Or.inr (phi_act_GO hn hI hs hm)
      · exact Or.inr (phi_act_X hI hs hm)
      · exact Or.inr (phi_act_OUT hI hs hm)
      · exact Or.inr (phi_act_BACK hI hs hm)
      · exact Or.inr (phi_act_BACKNEW hI hs hm)
      · exact Or.inr (phi_act_REG hn hI hs hm)
      · exact Or.inr (phi_act_RET hn hI hs hm)
      · exact Or.inr (phi_act_HOME hn hI hs hm)
    | transit p => rw [step_transit _ _ _ c i p hs]; exact Or.inr (phi_arrive hhb hI hs)
    | dead => left; exact step_dead _ _ _ c i hs
    | done o => left; exact step_done _ _ _ c i o hs

end PhiRows

/-! ## The potential is bounded; a quiet instant -/

section Quiet

variable {V : Type*} [Fintype V] {D k : ℕ} {G : PortGraph V D} {b h : V} {n : ℕ}

/-- **The potential is bounded** on the configurations that satisfy the invariant. -/
lemma phi_le (hn : n = Fintype.card V) {c : Config V (RState D) (RBoard D) D k}
    (hI : Inv G b h c) :
    phi G h n c ≤ k * (12 + 6 * n) + (13 + 6 * n) * (2 * n + n * D) := by
  have h1 : ∑ i, rank n (c.state i) (c.status i) ≤ k * (12 + 6 * n) := by
    have := Finset.sum_le_card_nsmul (Finset.univ : Finset (Fin k))
      (fun i => rank n (c.state i) (c.status i)) (12 + 6 * n) (fun i _ => rank_le n _ _)
    simpa using this
  have h2 : taken (c.board h).dir ≤ 2 * n := by
    have hm := hI.g.dir_length_le
    have := List.sum_le_length_nsmul ((c.board h).dir.map (fun e => 2 - e.req)) 2
      (fun x hx => by obtain ⟨e, -, rfl⟩ := List.mem_map.mp hx; omega)
    simp only [List.length_map, smul_eq_mul] at this
    unfold taken
    omega
  have h3 : ∑ x, touched G x (c.board x) ≤ n * D := by
    have := Finset.sum_le_card_nsmul (Finset.univ : Finset V)
      (fun x => touched G x (c.board x)) D (fun x _ => by
        unfold touched
        exact (Finset.card_filter_le _ _).trans (by simp))
    rw [Finset.card_univ, ← hn, smul_eq_mul] at this
    exact this
  unfold phi
  have h4 : (13 + 6 * n) * (taken (c.board h).dir + ∑ x, touched G x (c.board x)) ≤
      (13 + 6 * n) * (2 * n + n * D) := Nat.mul_le_mul_left _ (by omega)
  omega

/-- A configuration is **quiet** when no event changes it. -/
def Quiet (G : PortGraph V D) (b : V) (n : ℕ) (c : Config V (RState D) (RBoard D) D k) : Prop :=
  ∀ i, step (net G) b (ignoranceR n D) c (i, true) = c

lemma phi_mono (hn : n = Fintype.card V) (hhb : h ≠ b) (σ : ℕ → Fin k × Bool) {t t' : ℕ}
    (htt : t ≤ t') : phi G h n (run (net G) b h (ignoranceR n D) σ t) ≤
      phi G h n (run (net G) b h (ignoranceR n D) σ t') := by
  induction htt with
  | refl => exact le_rfl
  | step _ ih =>
    refine ih.trans ?_
    rcases phi_step hn hhb (inv_run (G := G) hn hhb σ _) (σ _) with h1 | h1
    · exact le_of_eq (congrArg (phi G h n) h1).symm
    · exact h1.le

/-- **Under a fair schedule the configuration becomes quiet.** -/
theorem exists_quiet (hn : n = Fintype.card V) (hhb : h ≠ b) (σ : ℕ → Fin k × Bool)
    (hσ : Fair σ) : ∃ T, Quiet G b n (run (net G) b h (ignoranceR n D) σ T) := by
  by_contra hno
  push Not at hno
  -- if the configuration is not quiet, it changes later
  have hchange : ∀ t, ∃ s, t ≤ s ∧ run (net G) b h (ignoranceR n D) σ (s + 1) ≠ run (net G) b h (ignoranceR n D) σ s := by
    intro t
    by_contra hall
    push Not at hall
    have hconst : ∀ s, t ≤ s → run (net G) b h (ignoranceR n D) σ s = run (net G) b h (ignoranceR n D) σ t := by
      intro s hs
      induction hs with
      | refl => rfl
      | step hts ih => rw [hall _ hts]; exact ih
    obtain ⟨i, hi⟩ : ∃ i, step (net G) b (ignoranceR n D) (run (net G) b h (ignoranceR n D) σ t) (i, true) ≠ run (net G) b h (ignoranceR n D) σ t := by
      have := hno t
      unfold Quiet at this
      push Not at this
      exact this
    obtain ⟨t', ht', hσt⟩ := hσ i t
    have h1 : run (net G) b h (ignoranceR n D) σ (t' + 1) = step (net G) b (ignoranceR n D) (run (net G) b h (ignoranceR n D) σ t') (σ t') := rfl
    rw [hσt, hconst t' ht'] at h1
    rw [hconst (t' + 1) (by omega)] at h1
    exact hi h1.symm
  -- so the potential grows without bound
  have hgrow : ∀ m, ∃ t, m ≤ phi G h n (run (net G) b h (ignoranceR n D) σ t) := by
    intro m
    induction m with
    | zero => exact ⟨0, Nat.zero_le _⟩
    | succ m ih =>
      obtain ⟨t, ht⟩ := ih
      obtain ⟨s, hts, hs⟩ := hchange t
      have h1 : run (net G) b h (ignoranceR n D) σ (s + 1) = step (net G) b (ignoranceR n D) (run (net G) b h (ignoranceR n D) σ s) (σ s) := rfl
      rcases phi_step hn hhb (inv_run (G := G) hn hhb σ s) (σ s) with h2 | h2
      · exact absurd (h1.trans h2) hs
      · refine ⟨s + 1, ?_⟩
        rw [h1]
        have := phi_mono (G := G) hn hhb σ hts
        omega
  obtain ⟨t, ht⟩ := hgrow (k * (12 + 6 * n) + (13 + 6 * n) * (2 * n + n * D) + 1)
  have := phi_le hn (inv_run (G := G) hn hhb σ t)
  omega

end Quiet

/-! ## Lemma P: in a quiet configuration every survivor has stopped with a covering walk -/

section LemmaP

variable {V : Type*} [Fintype V] {D k : ℕ} {G : PortGraph V D} {b h : V} {n : ℕ}
variable {c : Config V (RState D) (RBoard D) D k}

lemma GInv.length_ge {B : V → RBoard D} {S : Fin k → RState D} (hg : GInv G b h B S)
    (hall : ∀ y, y ≠ b → ∃ e ∈ (B h).dir, follow (net G) h e.fwd = some y) :
    Fintype.card V - 1 ≤ (B h).dir.length := by
  have hsub : ((Finset.univ : Finset V).erase b).image some ⊆
      ((B h).dir.map (fun e => follow (net G) h e.fwd)).toFinset := by
    intro o ho
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp ho
    obtain ⟨e, he, hf⟩ := hall y (Finset.ne_of_mem_erase hy)
    rw [List.mem_toFinset, List.mem_map]
    exact ⟨e, he, hf⟩
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ (Option.some_injective V),
    Finset.card_erase_of_mem (Finset.mem_univ b), Finset.card_univ] at h1
  have h2 := List.toFinset_card_le ((B h).dir.map (fun e => follow (net G) h e.fwd))
  rw [List.length_map] at h2
  omega

lemma AgOK.mode_of_done {B : V → RBoard D} {s : RState D} {pos : V} {out : List (Fin D)}
    {en : Option (Fin D)} (hA : AgOK G b h B s pos (.done out) en) :
    s.mode = .W ∧ pos = h ∧ CoversSafe (net G) b h out := by
  cases hm : s.mode <;> simp only [AgOK, hm] at hA
  · rcases hA with ⟨hp, h1⟩
    rcases h1 with h1 | ⟨o, ho, hc⟩
    · cases h1
    · cases ho; exact ⟨rfl, hp, hc⟩
  · rcases hA.2 with ⟨h1, -⟩ | ⟨q, h1, -⟩ <;> cases h1
  · cases hA.2.1
  · obtain ⟨-, p, u, -, -, -, hst⟩ := hA
    rcases hst with ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩ <;> cases h1
  · obtain ⟨-, p, u, -, -, -, -, -, hst⟩ := hA
    rcases hst with ⟨h1, -⟩ | ⟨h1, -⟩ <;> cases h1
  · obtain ⟨-, p, u, -, -, -, -, -, -, hst⟩ := hA
    rcases hst with ⟨h1, -⟩ | ⟨h1, -⟩ <;> cases h1
  · obtain ⟨-, p, u, -, -, -, -, -, -, hw⟩ := hA
    rcases hw with ⟨h1, -⟩ | ⟨q, h1, -⟩ <;> cases h1
  · rcases hA.2 with ⟨h1, -⟩ | ⟨q, h1, -⟩ <;> cases h1
  · obtain ⟨-, u, -, -, hw⟩ := hA
    rcases hw with ⟨h1, -⟩ | ⟨q, h1, -⟩ <;> cases h1

/-- In a quiet configuration, an agent that is neither dead nor stopped waits at the home base,
which is visited, with a directory that is not full and has no request left. -/
lemma quiet_waiting (hn : n = Fintype.card V) (hhb : h ≠ b) (hI : Inv G b h c)
    (hq : Quiet G b n c) {i : Fin k} (hd : c.status i ≠ .dead)
    (hdone : ∀ out, c.status i ≠ .done out) :
    c.status i = .here ∧ (c.state i).mode = .W ∧ (c.board h).visited = true ∧
      (c.board h).dir.length ≠ n - 1 ∧ takeReq (c.board h).dir = none := by
  have hqi := hq i
  have hne : phi G h n c < phi G h n (step (net G) b (ignoranceR n D) c (i, true)) →
      False := fun hlt => by rw [hqi] at hlt; exact lt_irrefl _ hlt
  cases hs : c.status i with
  | dead => exact absurd hs hd
  | done o => exact absurd hs (hdone o)
  | transit p =>
    exfalso
    exact hne (by rw [step_transit _ _ _ c i p hs]; exact phi_arrive hhb hI hs)
  | here =>
    have hst : step (net G) b (ignoranceR n D) c (i, true) =
        actStep (net G) (ignoranceR n D) c i := step_here _ _ _ c i hs
    have hne' : phi G h n c < phi G h n (actStep (net G) (ignoranceR n D) c i) → False :=
      fun hlt => hne (by rw [hst]; exact hlt)
    have hpos : (c.state i).mode = .W → c.pos i = h := fun hm => by
      have hA := hI.ag i
      simp only [AgOK, hm] at hA
      exact hA.1
    cases hm : (c.state i).mode
    · have hph := hpos hm
      by_cases hv : (c.board h).visited = true
      · by_cases hact : (c.board (c.pos i)).dir.length = n - 1 ∨
            takeReq (c.board (c.pos i)).dir ≠ none
        · exact absurd (phi_act_W_vis hn hI hs hm (hph ▸ hv) hact) hne'
        · push Not at hact
          rw [hph] at hact
          exact ⟨rfl, rfl, hv, hact.1, hact.2⟩
      · exact absurd (phi_act_W_unvis hn hhb hI hs hm (by simpa using hv)) hne'
    · exact absurd (phi_act_GO hn hI hs hm) hne'
    · exact absurd (phi_act_X hI hs hm) hne'
    · exact absurd (phi_act_OUT hI hs hm) hne'
    · exact absurd (phi_act_BACK hI hs hm) hne'
    · exact absurd (phi_act_BACKNEW hI hs hm) hne'
    · exact absurd (phi_act_REG hn hI hs hm) hne'
    · exact absurd (phi_act_RET hn hI hs hm) hne'
    · exact absurd (phi_act_HOME hn hI hs hm) hne'

/-- **Lemma P.** In a quiet configuration every alive agent has stopped, at the home base, with
a covering walk. -/
theorem quiet_stopped (hG2 : TwoConnected G) (hn : n = Fintype.card V) (hhb : h ≠ b)
    (hI : Inv G b h c) (hq : Quiet G b n c) (i : Fin k) (hi : Alive c i) :
    ∃ out, c.status i = .done out ∧ CoversSafe (net G) b (c.pos i) out := by
  by_cases hdone : ∃ out, c.status i = .done out
  · obtain ⟨out, hout⟩ := hdone
    have hA := hI.ag i
    rw [hout] at hA
    obtain ⟨-, hpos, hcov⟩ := hA.mode_of_done
    exact ⟨out, hout, hpos ▸ hcov⟩
  exfalso
  push Not at hdone
  obtain ⟨-, -, hhv, hlen, hnone⟩ := quiet_waiting hn hhb hI hq hi hdone
  have hg := hI.g
  have hreq0 := takeReq_none hnone
  -- every agent waits, has stopped, or is dead
  have hW : ∀ j, (c.state j).mode ≠ .W → c.status j = .dead := by
    intro j hj
    by_contra hd
    by_cases hdj : ∃ out, c.status j = .done out
    · obtain ⟨out, hout⟩ := hdj
      have hA := hI.ag j
      rw [hout] at hA
      exact hj hA.mode_of_done.1
    · push Not at hdj
      exact hj (quiet_waiting hn hhb hI hq hd hdj).2.1
  have hnotreg : ∀ j, ¬ Reg (c.state j).mode := by
    intro j hj
    have hd := hW j (reg_ne_W hj)
    rw [(hI.dead_info hd).1] at hj
    exact hj
  -- (i) the visited nodes are registered
  have hreg : ∀ x, (c.board x).visited = true →
      ∃ e ∈ (c.board h).dir, follow (net G) h e.fwd = some x := by
    intro x hx
    rcases hg.visReg x hx with h1 | ⟨j, hj, -⟩
    · exact h1
    · exact absurd hj (hnotreg j)
  -- the visited nodes are closed under the links that avoid `b`
  have hclosed : ∀ x, (c.board x).visited = true → ∀ p : Fin D, p.val < G.degree x →
      G.nbr x p ≠ b → (c.board (G.nbr x p)).visited = true := by
    intro x hx p hp hpb
    cases hport : (c.board x).port p with
    | explored => exact (hg.explored x p hp hport).2
    | dangerous =>
      exfalso
      obtain ⟨j, hj, hfj, hpj⟩ := hg.dang x p hp hport
      have hd := hW j (pend_ne_W hj)
      obtain ⟨-, p', hp', hf', -, hb'⟩ := hI.dead_info hd
      rw [hpj] at hp'
      cases hp'
      rw [hfj] at hf'
      cases hf'
      exact hpb hb'
    | unexplored =>
      exfalso
      obtain ⟨e, he, hfe⟩ := hreg x hx
      have hu : HasUnexp G h c.board e := ⟨x, hfe, p, hp, hport⟩
      rcases hg.reqs e he hu with h1 | ⟨h1, -⟩ | ⟨-, j₁, j₂, h12, hj₁, hj₂⟩
      · rw [hreq0 e he] at h1; cases h1
      · rw [hreq0 e he] at h1; cases h1
      · have hd₁ := hW j₁ hj₁.1
        have hd₂ := hW j₂ hj₂.1
        obtain ⟨hm₁, p₁, hp₁, hf₁, hpd₁, hb₁⟩ := hI.dead_info hd₁
        obtain ⟨hm₂, p₂, hp₂, hf₂, hpd₂, hb₂⟩ := hI.dead_info hd₂
        have hx₁ : c.pos j₁ = x := by
          rw [hj₁.2, hfe] at hf₁; exact (Option.some.inj hf₁).symm
        have hx₂ : c.pos j₂ = x := by
          rw [hj₂.2, hfe] at hf₂; exact (Option.some.inj hf₂).symm
        rw [hx₁] at hpd₁ hb₁
        rw [hx₂] at hpd₂ hb₂
        have hp12 : p₁ = p₂ := by
          by_contra hne
          exact G.nbr_inj x p₁ p₂ hpd₁ hpd₂ hne (hb₁.trans hb₂.symm)
        refine hg.pendUniq j₁ j₂ h12 (by rw [hm₁]; trivial) (by rw [hm₂]; trivial) ?_ ?_
        · rw [hj₁.2, hj₂.2]
        · rw [hp₁, hp₂, hp12]
  -- (iv) so every node other than `b` is visited (2-connectivity)
  have hreach : ∀ y, Relation.ReflTransGen (fun a c' => a ≠ b ∧ c' ≠ b ∧ Adj G a c') h y →
      (c.board y).visited = true := by
    intro y hpath
    induction hpath with
    | refl => exact hhv
    | tail _ hst ih =>
      obtain ⟨-, hcb, p, hp, rfl⟩ := hst
      exact hclosed _ ih p hp hcb
  have hall : ∀ y, y ≠ b → (c.board y).visited = true :=
    fun y hy => hreach y (hG2.2 b h y hhb hy)
  -- (v) and the directory is full
  have hfull : Fintype.card V - 1 ≤ (c.board h).dir.length :=
    hg.length_ge (fun y hy => hreg y (hall y hy))
  have := hg.dir_length_le
  omega

end LemmaP

/-! ## The theorem for one instance -/

section Main

variable {V : Type*} [Fintype V] {D k : ℕ} {G : PortGraph V D} {b h : V}

/-- **Ignorance-R on one instance** (`proof/bhs-ignorance-repair.md`, §3.1): on a simple
2-connected graph, with more agents than links of the black hole, every fair execution reaches
an instant at which some agent is alive and every alive agent has stopped with a walk that
avoids the black hole and passes through every other node, after at most `8 n²` moves. -/
theorem ignoranceR_cost (hG : NoLoops G) (hG2 : TwoConnected G) (hhb : h ≠ b)
    (hk : G.degree b < k) (σ : ℕ → Fin k × Bool) (hσ : Fair σ) :
    ∃ T, SolvedCover (net G) b (run (net G) b h (ignoranceR (Fintype.card V) D) σ T) ∧
      movesBefore (net G) b h (ignoranceR (Fintype.card V) D) σ T ≤ 8 * (Fintype.card V) ^ 2 := by
  obtain ⟨T, hT⟩ := exists_quiet (G := G) (h := h) rfl hhb σ hσ
  have hI := inv_run (G := G) (D := D) rfl hhb σ T
  refine ⟨T, ⟨hI.survivor hk, fun i hi => quiet_stopped hG2 rfl hhb hI hT i hi⟩, ?_⟩
  exact moves_le hG rfl hhb σ T

end Main

end MobilityMatters.Papers.IgnoranceR

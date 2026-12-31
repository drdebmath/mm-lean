module

public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.TraversalCertificateDefs
public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.TCTreeStep

@[expose] public section

/-!
# Runs of `rootedRule`: the traversal certificate, `OwnMode` I6a/I6b after one round (hub task 3741 split)

[Pattanayak2025OptimalAsync] Alg. 2-6, for `rootedRule`: the owner of the head of a DFS-mode member
after one round.  Piece of `TC.mode_succ` (`Run/TCModeSucc.lean`), from the 20-clause certificate
`TC.Cert` (`Run/TraversalCertificateDefs.lean`).  Restubbed after the third extension ruling of
14 Dec 19:44: `h.deck : TC.DecKindOk R t` excludes the wrong `DEC` kinds of the #3843 fragment (a
DFS-mode member holds kind `1`/`2`/`3`/`6`; a kind `4`/`5` record has `dmode ≠ 0`), and its
preservation `TC.deck_succ` is part of this piece.

| source | Lean name | status |
|---|---|---|
| [Pattanayak2025OptimalAsync] Alg. 2-6, for `rootedRule`: `OwnMode` I6a and I6b hold at round `t + 1` | `TC.mode_head_succ` | PROVED (from `TC.Cert` at round `t`, after the start phase) |
| the same: `TC.DecKindOk` holds at round `t + 1` | `TC.deck_succ` | PROVED (from `TC.Cert` at round `t`) |
| (helpers) the shapes of one step of a member for head, mode and record kind (`TC.MhM`), of a scout walk (`TC.mh_walk`), the five outcomes of one round for a member at `t + 1` (`TC.MhR`) | `TC.mh_step`, `TC.mh_walk`, `TC.mh_settled`, `TC.mh_run`, `TC.mh_case_*`, ... | PROVED |

Proof.  A member at `t + 1` is in one of five cases (`TC.mh_run`): (1) it kept its light and node
(idle, or a step that changes nothing); (2) it was a settled owner that vacates: a helper with
`head` its own label, `mode 0`, stage `DEC`, a `decideDfs` kind, not designated, so it owns itself
with home its node (I1); (3) a quiet step: no move, `head` and `mode` kept, stage `2` neither before
nor after (stage `0 → 1`, `1 → 3`, a decision, the forward designation, the self-acknowledgement,
the kind-`1` execution); (4) a scout step that keeps its base: a walk back pops its top port and
moves through it, a push records the reverse port `revN q` of the port `q` it leaves by (`q` a port
of the node, the stack has room by `OwnScout` I7), so `TC.backTo` ends at the same node
(`PortGraph.rev_spec`); (5) an arrival through `dport` with `head := dhead`, `mode := dmode`.
In (1), (3), (4) the owner given by I6a at `t` stays a tree agent with the same home
(`TC.tree_keep`); I6b follows from I6b at `t`, except at stage `0 → 1`, where the owner is
co-located, and a co-located designated forward owner would have a visited home (I6a/I6b of the owner
and `HomesOk`).  In (5) a DFS-mode arrival needs `dmode = 0`, so the member was in DFS mode
(`DecKindOk`: a kind `4`/`5` record has `dmode ≠ 0`) with a record of kind `2` or `3`
(`DecKindOk`); I10 gives the tree agent of label `dhead` at the target, and its stage-`3` alternative
is excluded by `DecSyncOk` S4, since the member executes only after its owner acknowledged
(`TC.Acked`).  For `TC.deck_succ`, a new `DEC` record is a `decideDfs` record in a DFS-mode member or
a vacating owner, or a `decideRet` record (kind `4` with `mode' = 1`, `5` with `mode' = 2`, or `6`)
in a Retrace-mode member; other `DEC` records are kept with their mode.

Model: fair SSYNC atomic LCM (engine finding A1), co-located lights only.
-/

namespace MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run

open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.Dispersion.AsyncLinearTimeSpec
open MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Rule

/-! ## One step -/

theorem TC.mh_ite_pos {α : Sort*} {c : Prop} {_ : Decidable c} (h : c) (a b : α) :
    (if c then a else b) = a := by simp [h]

theorem TC.mh_ite_neg {α : Sort*} {c : Prop} {_ : Decidable c} (h : ¬ c) (a b : α) :
    (if c then a else b) = b := by simp [h]

def TC.SEq (a b : Reg) : Prop := a.s1 = b.s1 ∧ a.s2 = b.s2 ∧ a.s3 = b.s3 ∧ a.s4 = b.s4 ∧ a.s5 = b.s5

theorem TC.mh_getS_eq {a b : Reg} (h : TC.SEq a b) (j : ℕ) : getS a j = getS b j := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  rcases j with _ | _ | _ | _ | _ | _ | j <;> simp [getS, h1, h2, h3, h4, h5]

theorem TC.mh_getS_setS_same (r : Reg) (m x : ℕ) (h1 : 1 ≤ m) (h5 : m ≤ 5) :
    getS (setS r m x) m = x := by
  rcases (by omega : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5) with rfl | rfl | rfl | rfl | rfl <;> rfl

theorem TC.mh_getS_setS_ne (r : Reg) (m x j : ℕ) (h : j ≠ m) : getS (setS r m x) j = getS r j := by
  rcases m with _ | _ | _ | _ | _ | _ | m <;> rcases j with _ | _ | _ | _ | _ | _ | j <;>
    simp_all [getS, setS]

theorem TC.mh_SEq_setS {a b : Reg} (h : TC.SEq a b) (m x : ℕ) : TC.SEq (setS a m x) (setS b m x) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  unfold setS; split <;> exact ⟨by simp [*], by simp [*], by simp [*], by simp [*], by simp [*]⟩

theorem TC.mh_setS_head (r : Reg) (i q : ℕ) : (setS r i q).head = r.head := by
  unfold setS; split <;> rfl

theorem TC.mh_setS_mode (r : Reg) (i q : ℕ) : (setS r i q).mode = r.mode := by
  unfold setS; split <;> rfl

theorem TC.mh_setS_stage (r : Reg) (i q : ℕ) : (setS r i q).stage = r.stage := by
  unfold setS; split <;> rfl

theorem TC.mh_getS_le {r : Reg} {B : ℕ} (h : ∀ x ∈ r.toList, x ≤ B) (j : ℕ) : getS r j ≤ B := by
  rcases j with _ | _ | _ | _ | _ | _ | j <;> simp only [getS] <;>
    first | omega | exact h _ (by simp [Reg.toList])

theorem TC.mh_fin {D k : ℕ} {r' r : Reg} (h : r' = finish D k r) :
    r'.mode = min r.mode (k + D + 8) ∧ r'.dmode = min r.dmode (k + D + 8) ∧
    r'.dhead = min r.dhead (k + D + 8) ∧ r'.slen = min r.slen (k + D + 8) ∧
    r'.s1 = min r.s1 (k + D + 8) ∧ r'.s2 = min r.s2 (k + D + 8) ∧ r'.s3 = min r.s3 (k + D + 8) ∧
    r'.s4 = min r.s4 (k + D + 8) ∧ r'.s5 = min r.s5 (k + D + 8) := by
  subst h
  cases r
  simp [finish, Reg.clamp, Reg.ofList, Reg.toList]

theorem TC.mh_getS_fin {D k : ℕ} {r' r : Reg} (h : r' = finish D k r) (j : ℕ) :
    getS r' j = min (getS r j) (k + D + 8) := by
  obtain ⟨-, -, -, -, h1, h2, h3, h4, h5⟩ := TC.mh_fin h
  rcases j with _ | _ | _ | _ | _ | _ | j <;> simp [getS, h1, h2, h3, h4, h5]

theorem TC.mh_backTo_congr {n D : ℕ} (G : MobilityMatters.Graphs.AgentsRound.PortGraph (Fin n) D)
    (r r' : Reg) : ∀ (m : ℕ) (v : Fin n), (∀ j, 1 ≤ j → j ≤ m → getS r j = getS r' j) →
      TC.backTo G r m v = TC.backTo G r' m v
  | 0, _, _ => rfl
  | m + 1, v, h => by
    simp only [TC.backTo]
    rw [h (m + 1) (by omega) le_rfl]
    exact TC.mh_backTo_congr G r r' m _ (fun j h1 h2 => h j h1 (by omega))

theorem TC.mh_rev {n D : ℕ} (G : MobilityMatters.Graphs.AgentsRound.PortGraph (Fin n) D) (v : Fin n)
    (q : ℕ) (hq : q < G.degree v) : TC.mvP G (TC.mvP G v q) (sh_revOf (G.rev v) q) = v := by
  have hD : q < D := lt_of_lt_of_le hq (G.degree_le v)
  have e1 : TC.mvP G v q = G.nbr v ⟨q, hD⟩ := by simp [TC.mvP, toAct, hD, stepTo]
  have e2 : sh_revOf (G.rev v) q = (G.rev v ⟨q, hD⟩).val := by simp [sh_revOf, hD]
  rw [e1, e2]
  have hD2 := (G.rev v ⟨q, hD⟩).isLt
  have e3 : TC.mvP G (G.nbr v ⟨q, hD⟩) (G.rev v ⟨q, hD⟩).val =
      G.nbr (G.nbr v ⟨q, hD⟩) (G.rev v ⟨q, hD⟩) := by
    simp [TC.mvP, toAct, hD2, stepTo]
  rw [e3]
  exact G.rev_spec v ⟨q, hD⟩ hq

/-- The kinds of a `DEC` record and its mode. -/
def TC.KOk (m dk dm : ℕ) : Prop :=
  (m = 0 → dk = 1 ∨ dk = 2 ∨ dk = 3 ∨ dk = 6) ∧ (m ≠ 0 → dk = 4 ∨ dk = 5 ∨ dk = 6) ∧
    ((dk = 4 ∨ dk = 5) → dm ≠ 0)

theorem TC.mh_kok_min {m dk dm B : ℕ} (hB : 8 ≤ B) (h : TC.KOk m dk dm) :
    TC.KOk (min m B) (min dk B) (min dm B) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun hm => ?_, fun hm => ?_, fun hk => ?_⟩
  · have := h1 (by omega); omega
  · have := h2 (by omega); omega
  · have := h3 (by omega); omega

theorem TC.mh_dfs_kind (deg : ℕ) (revN : ℕ → ℕ) (o : View) (ms : List View) (G : ℕ) :
    (decideDfs deg revN o ms G).kind = 1 ∨ (decideDfs deg revN o ms G).kind = 2 ∨
      (decideDfs deg revN o ms G).kind = 3 ∨ (decideDfs deg revN o ms G).kind = 6 := by
  unfold decideDfs
  dsimp only
  split_ifs <;> (try split) <;> (try split_ifs) <;> simp

theorem TC.mh_kok0 {m dk dm : ℕ} (hm : m = 0) (hk : dk = 1 ∨ dk = 2 ∨ dk = 3 ∨ dk = 6) :
    TC.KOk m dk dm :=
  ⟨fun _ => hk, fun h => absurd hm h, fun h => by omega⟩

theorem TC.mh_kok_ret (o : View) (ms : List View) (mode carry G : ℕ) (hm : mode ≠ 0) :
    TC.KOk mode (decideRet o ms mode carry G).kind (decideRet o ms mode carry G).mode' := by
  have : ((decideRet o ms mode carry G).kind = 4 ∧ (decideRet o ms mode carry G).mode' = 1) ∨
      ((decideRet o ms mode carry G).kind = 5 ∧ (decideRet o ms mode carry G).mode' = 2) ∨
      (decideRet o ms mode carry G).kind = 6 := by
    unfold decideRet
    dsimp only
    split_ifs <;> simp
  refine ⟨fun h => absurd h hm, fun _ => by omega, fun _ => by omega⟩

theorem TC.mh_oreg_head (deg : ℕ) (revN : ℕ → ℕ) (o : View) (ms : List View) (G : ℕ) :
    (decideDfs deg revN o ms G).oreg.head = o.r.head := by
  unfold decideDfs
  dsimp only
  split_ifs <;> (try split) <;> (try split_ifs) <;> rfl

theorem TC.mh_oreg_mode (deg : ℕ) (revN : ℕ → ℕ) (o : View) (ms : List View) (G : ℕ) :
    (decideDfs deg revN o ms G).oreg.mode = o.r.mode := by
  unfold decideDfs
  dsimp only
  split_ifs <;> (try split) <;> (try split_ifs) <;> rfl

theorem TC.mh_settled (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View)
    (h3 : (stepSettled deg revN me os).role = 3) :
    (stepSettled deg revN me os).reg.head = me.lab ∧ (stepSettled deg revN me os).reg.mode = 0 ∧
      (stepSettled deg revN me os).reg.stage = 4 ∧
      ((stepSettled deg revN me os).reg.dkind = 1 ∨ (stepSettled deg revN me os).reg.dkind = 2 ∨
        (stepSettled deg revN me os).reg.dkind = 3 ∨ (stepSettled deg revN me os).reg.dkind = 6) := by
  revert h3
  unfold stepSettled
  simp only []
  split
  · intro h; simp at h
  · split_ifs
    · intro _; exact ⟨rfl, rfl, rfl, TC.mh_dfs_kind _ _ _ _ _⟩
    · intro h; simp at h
    · intro h; simp at h

set_option maxHeartbeats 1000000 in
theorem TC.mh_walk (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View) (hst : me.r.stage = 2) :
    (walk deg revN me os).reg.head = me.r.head ∧ (walk deg revN me os).reg.mode = me.r.mode ∧
    (((walk deg revN me os).move = none ∧ (walk deg revN me os).reg = me.r) ∨
     ((walk deg revN me os).move = some (getS me.r me.r.slen) ∧
       (walk deg revN me os).reg.slen = me.r.slen - 1 ∧ TC.SEq (walk deg revN me os).reg me.r ∧
       ((walk deg revN me os).reg.stage = 2 ∨
         ((walk deg revN me os).reg.stage = 3 ∧ me.r.slen - 1 = 0))) ∨
     ∃ q, (walk deg revN me os).move = some q ∧ q < deg ∧
       (walk deg revN me os).reg.slen = me.r.slen + 1 ∧ (walk deg revN me os).reg.stage = 2 ∧
       TC.SEq (walk deg revN me os).reg (setS me.r (me.r.slen + 1) (revN q)) ∧
       (me.r.wph = 1 ∨ me.r.wph = 2 ∨ (me.r.wph = 3 ∧ me.r.fs = 1))) := by
  unfold walk
  simp only []
  repeat' split
  all_goals first
    | exact ⟨rfl, rfl, Or.inl ⟨rfl, rfl⟩⟩
    | exact ⟨rfl, rfl, Or.inr (Or.inl ⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl⟩, Or.inl hst⟩)⟩
    | exact ⟨rfl, rfl, Or.inr (Or.inl ⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl⟩,
        Or.inr ⟨rfl, beq_iff_eq.mp ‹(_ - 1 == 0) = true›⟩⟩)⟩
    | (refine ⟨?_, ?_, Or.inr (Or.inr ⟨_, rfl, by omega, ?_, ?_, ?_, by simp_all⟩)⟩ <;>
        first
          | (unfold TC.SEq; exact TC.mh_SEq_setS ⟨rfl, rfl, rfl, rfl, rfl⟩ _ _)
          | (simp [push, TC.mh_setS_head, TC.mh_setS_mode, TC.mh_setS_stage, hst]; done))
    | (refine ⟨?_, ?_, Or.inr (Or.inr ⟨_, rfl, by omega, ?_, ?_, ?_, by simp_all⟩)⟩ <;>
        first
          | (simp [push, TC.mh_setS_head, TC.mh_setS_mode, TC.mh_setS_stage, hst]; done)
          | (refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp only [push] <;> unfold setS <;> split <;> rfl))

theorem TC.mh_find_some {l : List View} {h : ℕ} {b : View → Bool} {o : View}
    (hf : l.find? (fun v => v.lab == h && b v) = some o) : o ∈ l ∧ o.lab = h ∧ b o = true := by
  have hm := List.mem_of_find?_eq_some hf
  have hq := List.find?_some hf
  simp only [Bool.and_eq_true, beq_iff_eq] at hq
  exact ⟨hm, hq.1, hq.2⟩

theorem TC.mh_find_none {l : List View} {h : ℕ} {b : View → Bool}
    (hf : l.find? (fun v => v.lab == h && b v) = none) : ∀ v ∈ l, ¬ (v.lab = h ∧ b v = true) := by
  intro v hv ⟨h1, h2⟩
  have := List.find?_eq_none.mp hf v hv
  simp [h1, h2] at this

/-- **The shapes of one step of a member**, for the head and the mode. -/
def TC.MhM (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View) (out : Out) : Prop :=
  out = ⟨me.role, me.r, none⟩ ∨
  (me.r.stage = 2 ∧ out = walk deg revN me os) ∨
  (out.role = me.role ∧ out.move = none ∧ out.reg.head = me.r.head ∧ out.reg.mode = me.r.mode ∧
    me.r.stage ≠ 2 ∧ out.reg.stage ≠ 2 ∧
    (out.reg.stage = 4 →
      (me.r.stage = 4 ∧ out.reg.dkind = me.r.dkind ∧ out.reg.dmode = me.r.dmode) ∨
        TC.KOk out.reg.mode out.reg.dkind out.reg.dmode) ∧
    (me.r.mode = 0 → me.r.stage = 0 → out.reg.stage ≠ 0 → ∃ v ∈ me :: os, v.lab = me.r.head)) ∨
  (me.r.stage = 1 ∧ 0 < me.r.job ∧
    out = ⟨me.role, { push me.r (revN me.r.jport) with stage := 2, wph := 1 }, some me.r.jport⟩) ∨
  out.role = 1 ∨
  (me.r.stage = 4 ∧ me.r.dkind ≠ 1 ∧ me.r.dkind ≠ 6 ∧ out.role = me.role ∧
    out.move = some me.r.dport ∧ out.reg.stage = 0 ∧ out.reg.head = me.r.dhead ∧
    out.reg.mode = me.r.dmode ∧
    (me.r.mode = 0 →
      (∃ o ∈ me :: os, o.lab = me.r.head ∧ (o.role == 1 || isMem o) = true ∧ o.r.tick = me.r.dtgt) ∨
      (∀ v ∈ me :: os, ¬ (v.lab = me.r.head ∧ (v.role == 1 || isMem v) = true))))

theorem TC.mh_own_some {me : View} {os : List View} {o : View}
    (hf : (me :: os).find? (fun v => v.lab == me.r.head && (v.role == 1 || isMem v)) = some o)
    (ht : (o.r.tick == me.r.dtgt) = true) :
    ∃ o ∈ me :: os, o.lab = me.r.head ∧ (o.role == 1 || isMem o) = true ∧ o.r.tick = me.r.dtgt := by
  obtain ⟨h1, h2, h3⟩ := TC.mh_find_some hf
  exact ⟨o, h1, h2, h3, beq_iff_eq.mp ht⟩

theorem TC.mh_exec (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View) (hs : me.r.stage = 4)
    (hown : me.r.mode = 0 →
      (∃ o ∈ me :: os, o.lab = me.r.head ∧ (o.role == 1 || isMem o) = true ∧ o.r.tick = me.r.dtgt) ∨
      (∀ v ∈ me :: os, ¬ (v.lab = me.r.head ∧ (v.role == 1 || isMem v) = true))) :
    TC.MhM deg revN me os (execute me) := by
  unfold TC.MhM execute
  simp only []
  split_ifs with h1 h6 hd
  · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, by omega, by simp, fun h => by simp at h,
      fun _ h => by omega⟩))
  · exact Or.inl rfl
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hs, by simpa using h1, by simpa using h6, rfl, rfl,
      rfl, rfl, rfl, hown⟩))))

theorem TC.mh_ack (deg deg' : ℕ) (revN revN' : ℕ → ℕ) (me : View) (os ms : List View) (G : ℕ)
    (hs : me.r.stage = 4) :
    TC.MhM deg revN me os ⟨me.role, (decideDfs deg' revN' me ms G).oreg, none⟩ := by
  have hd := sh_decRec_oreg deg' revN' me ms G
  simp only [decRec, List.cons.injEq] at hd
  have hst := TC.bs_decideDfs_oreg_stage deg' revN' me ms G
  unfold TC.MhM
  exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, TC.mh_oreg_head _ _ _ _ _, TC.mh_oreg_mode _ _ _ _ _,
    by omega, by dsimp only; omega, fun _ => Or.inl ⟨hs, hd.1, hd.2.2.2.2.2.2.1⟩,
    fun _ h => by omega⟩))

set_option maxHeartbeats 1000000 in
/-- Every step of a member has one of the shapes `TC.MhM`. -/
theorem TC.mh_step (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View) :
    TC.MhM deg revN me os (stepMember deg revN me os) := by
  by_cases h2 : me.r.stage = 2
  · simp only [stepMember, h2, beq_self_eq_true, ite_true]
    exact Or.inr (Or.inl ⟨h2, rfl⟩)
  by_cases h0 : me.r.mode = 0
  · rcases (by omega : me.r.stage = 0 ∨ me.r.stage = 1 ∨ me.r.stage = 3 ∨ me.r.stage = 4 ∨
        (me.r.stage ≠ 0 ∧ me.r.stage ≠ 1 ∧ me.r.stage ≠ 2 ∧ me.r.stage ≠ 3 ∧ me.r.stage ≠ 4))
      with hS | hS | hS | hS | hS
    rotate_left 4
    · simp only [stepMember, h0, beq_iff_eq, h2, ite_true, ite_false]
      split <;> first | (exfalso; omega) | exact Or.inl rfl
    all_goals simp only [stepMember, hS, h0, beq_self_eq_true, ite_true, Nat.reduceBEq,
      Bool.false_eq_true, ite_false]
    all_goals split
    all_goals (try split_ifs)
    all_goals first
        | (exfalso; omega)
        | exact Or.inl rfl
        | exact TC.mh_exec _ _ _ _ hS (fun _ => Or.inl (TC.mh_own_some ‹_› ‹_›))
        | exact TC.mh_exec _ _ _ _ hS (fun _ => Or.inr (TC.mh_find_none ‹_›))
        | exact TC.mh_ack _ _ _ _ _ _ _ _ hS
        | exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hS, ‹_›, rfl⟩)))
        | exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, by omega, (by decide : (4 : ℕ) ≠ 2),
            fun _ => Or.inr (TC.mh_kok0 h0 (TC.mh_dfs_kind _ _ _ _ _)), fun _ h => by omega⟩))
        | exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, by omega, (by decide : (1 : ℕ) ≠ 2),
            fun h => absurd h (by decide : (1 : ℕ) ≠ 4),
            fun _ _ _ => ⟨_, (TC.mh_find_some ‹_›).1, (TC.mh_find_some ‹_›).2.1⟩⟩))
        | exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, by omega, (by decide : (3 : ℕ) ≠ 2),
            fun h => absurd h (by decide : (3 : ℕ) ≠ 4), fun _ h => by omega⟩))
        | exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, h0.symm, by omega, (by decide : (3 : ℕ) ≠ 2),
            fun h => absurd h (by decide : (3 : ℕ) ≠ 4), fun _ h => by omega⟩))
  · simp only [stepMember, h2, h0, ite_false, beq_iff_eq]
    split
    · exact Or.inl rfl
    · split
      all_goals (try split_ifs)
      all_goals first
        | exact Or.inl rfl
        | exact TC.mh_exec _ _ _ _ ‹_› (fun h => absurd h h0)
        | exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, by omega, (by decide : (4 : ℕ) ≠ 2),
            fun _ => Or.inr (TC.mh_kok_ret _ _ _ _ _ h0), fun h => absurd h h0⟩))

/-! ## The run -/

theorem TC.mh_mem_os {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ)
    {i j : Fin k} (hne : j ≠ i) (hpos : R.pos t j = R.pos t i) :
    viewOf (R.lt t j) ∈ sh_osOf (coLights (R.pos t) (R.lt t) i) := by
  rw [mem_os]
  refine ⟨R.lt t j, ?_, rfl⟩
  unfold coLights
  exact Multiset.mem_map.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne, hpos⟩, rfl⟩

/-- A push of the reverse port keeps the end of the way back. -/
theorem TC.mh_push_base {n D : ℕ} (G : MobilityMatters.Graphs.AgentsRound.PortGraph (Fin n) D)
    (r r' : Reg) (m q : ℕ) (v : Fin n) (hq : q < G.degree v)
    (htop : getS r' (m + 1) = sh_revOf (G.rev v) q)
    (hlow : ∀ j, 1 ≤ j → j ≤ m → getS r' j = getS r j) :
    TC.backTo G r' (m + 1) (TC.mvP G v q) = TC.backTo G r m v := by
  show TC.backTo G r' m (TC.mvP G (TC.mvP G v q) (getS r' (m + 1))) = _
  rw [htop, TC.mh_rev G v q hq]
  exact TC.mh_backTo_congr G r' r m v hlow

/-- A pop keeps the end of the way back. -/
theorem TC.mh_ret_base {n D : ℕ} (G : MobilityMatters.Graphs.AgentsRound.PortGraph (Fin n) D)
    (r r' : Reg) (m : ℕ) (v : Fin n) (hlow : ∀ j, 1 ≤ j → j ≤ m → getS r' j = getS r j) :
    TC.backTo G r' m (TC.mvP G v (getS r (m + 1))) = TC.backTo G r (m + 1) v := by
  show _ = TC.backTo G r m (TC.mvP G v (getS r (m + 1)))
  exact TC.mh_backTo_congr G r' r m _ hlow

theorem TC.mh_le {r : Reg} {B : ℕ} (h : ∀ x ∈ r.toList, x ≤ B) :
    r.head ≤ B ∧ r.mode ≤ B ∧ r.dkind ≤ B ∧ r.dmode ≤ B ∧ r.dhead ≤ B ∧ r.slen ≤ B ∧ r.stage ≤ B := by
  refine ⟨h _ ?_, h _ ?_, h _ ?_, h _ ?_, h _ ?_, h _ ?_, h _ ?_⟩ <;> simp [Reg.toList]

theorem TC.mh_min_eq {x B c : ℕ} (hc : c < B) (h : min x B = c) : x = c := by omega

theorem TC.mh_min_ne {x B c : ℕ} (hc : c < B) (h : x ≠ c) : min x B ≠ c := by omega

/-- The five outcomes of one round for an agent that is a member at `t + 1`. -/
def TC.MhR {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ) (i : Fin k) :
    Prop :=
    (decode (R.lt (t + 1) i).reg = decode (R.lt t i).reg ∧
      (R.lt (t + 1) i).mem.data.val = (R.lt t i).mem.data.val ∧ R.pos (t + 1) i = R.pos t i) ∨
    ((R.lt t i).mem.data.val = 1 ∧ (R.lt (t + 1) i).mem.data.val = 3 ∧ R.pos (t + 1) i = R.pos t i ∧
      (decode (R.lt (t + 1) i).reg).head = R.lab i ∧ (decode (R.lt (t + 1) i).reg).mode = 0 ∧
      (decode (R.lt (t + 1) i).reg).stage = 4 ∧ (decode (R.lt (t + 1) i).reg).dnew ≠ R.lab i + 1 ∧
      TC.KOk 0 (decode (R.lt (t + 1) i).reg).dkind (decode (R.lt (t + 1) i).reg).dmode) ∨
    (IsMember R t i ∧ R.pos (t + 1) i = R.pos t i ∧
      (decode (R.lt (t + 1) i).reg).head = (decode (R.lt t i).reg).head ∧
      (decode (R.lt (t + 1) i).reg).mode = (decode (R.lt t i).reg).mode ∧
      (decode (R.lt t i).reg).stage ≠ 2 ∧ (decode (R.lt (t + 1) i).reg).stage ≠ 2 ∧
      ((decode (R.lt (t + 1) i).reg).stage = 4 →
        ((decode (R.lt t i).reg).stage = 4 ∧
          (decode (R.lt (t + 1) i).reg).dkind = (decode (R.lt t i).reg).dkind ∧
          (decode (R.lt (t + 1) i).reg).dmode = (decode (R.lt t i).reg).dmode) ∨
        TC.KOk (decode (R.lt (t + 1) i).reg).mode (decode (R.lt (t + 1) i).reg).dkind
          (decode (R.lt (t + 1) i).reg).dmode) ∧
      ((decode (R.lt t i).reg).mode = 0 → (decode (R.lt t i).reg).stage = 0 →
        (decode (R.lt (t + 1) i).reg).stage ≠ 0 →
        ∃ a, R.pos t a = R.pos t i ∧ R.lab a = (decode (R.lt t i).reg).head)) ∨
    (IsMember R t i ∧ (decode (R.lt (t + 1) i).reg).head = (decode (R.lt t i).reg).head ∧
      (decode (R.lt (t + 1) i).reg).mode = (decode (R.lt t i).reg).mode ∧
      (decode (R.lt t i).reg).stage ≠ 0 ∧ (decode (R.lt (t + 1) i).reg).stage ≠ 4 ∧
      TC.baseOf R (t + 1) i = TC.baseOf R t i) ∨
    (IsMember R t i ∧ (decode (R.lt t i).reg).stage = 4 ∧ (decode (R.lt t i).reg).dkind ≠ 1 ∧
      (decode (R.lt t i).reg).dkind ≠ 6 ∧ (decode (R.lt (t + 1) i).reg).stage = 0 ∧
      (decode (R.lt (t + 1) i).reg).head = (decode (R.lt t i).reg).dhead ∧
      ((decode (R.lt (t + 1) i).reg).mode = 0 → (decode (R.lt t i).reg).dmode = 0) ∧
      R.pos (t + 1) i = TC.mvP R.G (R.pos t i) (decode (R.lt t i).reg).dport ∧
      ((decode (R.lt t i).reg).mode = 0 → TC.Acked R t i))

set_option maxHeartbeats 1000000 in
/-- A scout on its walk keeps its base. -/
theorem TC.mh_case_walk {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ)
    (i : Fin k) (out : Out) (hkk : (decode (R.lt t i).reg).kk = k)
    (hsc : ∀ x ∈ (decode (R.lt t i).reg).toList, x ≤ k + D + 8)
    (hdec : decode (R.lt (t + 1) i).reg = finish D k out.reg)
    (hpos : R.pos (t + 1) i = stepTo R.G (R.pos t i) (toAct D out.move)) (hmt : IsMember R t i)
    (hs2 : (decode (R.lt t i).reg).stage = 2)
    (hI7 : ((decode (R.lt t i).reg).wph = 1 ∧ (decode (R.lt t i).reg).slen = 1 ∧
        (decode (R.lt t i).reg).fs = 0) ∨
      ((decode (R.lt t i).reg).wph = 2 ∧
        (((decode (R.lt t i).reg).fs = 1 ∧ (decode (R.lt t i).reg).slen = 2) ∨
          ((decode (R.lt t i).reg).fs = 2 ∧
            ((decode (R.lt t i).reg).slen = 3 ∨ (decode (R.lt t i).reg).slen = 4)))) ∨
      ((decode (R.lt t i).reg).wph = 3 ∧
        (((decode (R.lt t i).reg).fs = 1 ∧ (decode (R.lt t i).reg).slen = 3) ∨
          ((decode (R.lt t i).reg).fs = 2 ∧
            ((decode (R.lt t i).reg).slen = 4 ∨ (decode (R.lt t i).reg).slen = 5)))) ∨
      ((decode (R.lt t i).reg).wph = 4 ∧ 1 ≤ (decode (R.lt t i).reg).slen ∧
        (decode (R.lt t i).reg).slen ≤ 5))
    (me : View) (os : List View) (hme : me.r = decode (R.lt t i).reg)
    (hw : out = walk (R.G.degree (R.pos t i)) (sh_revOf (R.G.rev (R.pos t i))) me os) :
    TC.MhR R t i := by
  have hsl : 1 ≤ (decode (R.lt t i).reg).slen := by omega
  have hpush : ((decode (R.lt t i).reg).wph = 1 ∨ (decode (R.lt t i).reg).wph = 2 ∨
      ((decode (R.lt t i).reg).wph = 3 ∧ (decode (R.lt t i).reg).fs = 1)) →
      (decode (R.lt t i).reg).slen + 1 ≤ 5 := fun _ => by omega
  obtain ⟨bh, bm, -, -, -, bsl, -⟩ := TC.mh_le hsc
  obtain ⟨-, -, -, -, -, e_head, e_stage, -⟩ := TC.tk_fin hdec
  obtain ⟨e_mode, -, -, e_slen, -⟩ := TC.mh_fin hdec
  have hgs : ∀ j, getS (decode (R.lt (t + 1) i).reg) j = min (getS out.reg j) (k + D + 8) :=
    TC.mh_getS_fin hdec
  have hgB : ∀ j, getS (decode (R.lt t i).reg) j ≤ k + D + 8 := TC.mh_getS_le hsc
  have hW := TC.mh_walk (R.G.degree (R.pos t i)) (sh_revOf (R.G.rev (R.pos t i))) me os
    (by rw [hme]; exact hs2)
  rw [← hw, hme] at hW
  obtain ⟨wh, wm, hW⟩ := hW
  have eh : (decode (R.lt (t + 1) i).reg).head = (decode (R.lt t i).reg).head := by
    rw [e_head, wh]; exact min_eq_left bh
  have em : (decode (R.lt (t + 1) i).reg).mode = (decode (R.lt t i).reg).mode := by
    rw [e_mode, wm]; exact min_eq_left bm
  unfold TC.MhR
  rcases hW with ⟨hmv, hreg⟩ | ⟨hmv, hsl', hseq, hst'⟩ | ⟨q, hmv, hq, hsl', hst', hseq, hwph⟩
  · have e : decode (R.lt (t + 1) i).reg = decode (R.lt t i).reg := by
      rw [hdec, hreg]; exact TC.tk_fin_self hkk hsc
    refine Or.inr (Or.inr (Or.inr (Or.inl ⟨hmt, eh, em, by rw [hs2]; decide,
      by rw [e, hs2]; decide, ?_⟩)))
    unfold TC.baseOf
    rw [e, hpos, hmv]
    rfl
  · obtain ⟨m, hm'⟩ : ∃ m, (decode (R.lt t i).reg).slen = m + 1 :=
      ⟨(decode (R.lt t i).reg).slen - 1, by omega⟩
    have hp' : R.pos (t + 1) i = TC.mvP R.G (R.pos t i) (getS (decode (R.lt t i).reg) (m + 1)) := by
      rw [hpos, hmv, hm']; rfl
    have hlow : ∀ j, getS (decode (R.lt (t + 1) i).reg) j = getS (decode (R.lt t i).reg) j :=
      fun j => by rw [hgs, TC.mh_getS_eq hseq]; exact min_eq_left (hgB j)
    have hsl1 : (decode (R.lt (t + 1) i).reg).slen = m := by rw [e_slen, hsl']; omega
    have hstage : (decode (R.lt (t + 1) i).reg).stage = out.reg.stage := by
      rw [e_stage]; exact min_eq_left (by omega)
    refine Or.inr (Or.inr (Or.inr (Or.inl ⟨hmt, eh, em, by omega, by rw [hstage]; omega, ?_⟩)))
    unfold TC.baseOf
    rw [TC.mh_ite_pos hs2, hm', hp']
    split_ifs with hs2'
    · rw [hsl1]
      exact TC.mh_ret_base R.G _ _ m (R.pos t i) (fun j _ _ => hlow j)
    · have hm0 : m = 0 := by omega
      subst hm0
      rfl
  · have hp' : R.pos (t + 1) i = TC.mvP R.G (R.pos t i) q := by rw [hpos, hmv]; rfl
    have hs5 := hpush hwph
    have hstage : (decode (R.lt (t + 1) i).reg).stage = 2 := by rw [e_stage, hst']; omega
    have hsl1 : (decode (R.lt (t + 1) i).reg).slen = (decode (R.lt t i).reg).slen + 1 := by
      rw [e_slen, hsl']; omega
    have hqB : q ≤ k + D + 8 := by have := R.G.degree_le (R.pos t i); omega
    have htop : getS (decode (R.lt (t + 1) i).reg) ((decode (R.lt t i).reg).slen + 1) =
        sh_revOf (R.G.rev (R.pos t i)) q := by
      rw [hgs, TC.mh_getS_eq hseq, TC.mh_getS_setS_same _ _ _ (by omega) hs5,
        TC.tk_rev_min _ _ _ (by omega : D ≤ k + D + 8), min_eq_left hqB]
    have hlow : ∀ j, 1 ≤ j → j ≤ (decode (R.lt t i).reg).slen →
        getS (decode (R.lt (t + 1) i).reg) j = getS (decode (R.lt t i).reg) j := fun j _ hj => by
      rw [hgs, TC.mh_getS_eq hseq, TC.mh_getS_setS_ne _ _ _ _ (by omega)]
      exact min_eq_left (hgB j)
    refine Or.inr (Or.inr (Or.inr (Or.inl ⟨hmt, eh, em, by omega, by omega, ?_⟩)))
    unfold TC.baseOf
    rw [TC.mh_ite_pos hstage, TC.mh_ite_pos hs2, hsl1, hp']
    exact TC.mh_push_base R.G _ _ _ q (R.pos t i) hq htop hlow

set_option maxHeartbeats 1000000 in
/-- A scout leaving for its probe keeps its base. -/
theorem TC.mh_case_probe {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ)
    (i : Fin k) (out : Out)
    (hsc : ∀ x ∈ (decode (R.lt t i).reg).toList, x ≤ k + D + 8)
    (hdec : decode (R.lt (t + 1) i).reg = finish D k out.reg)
    (hpos : R.pos (t + 1) i = stepTo R.G (R.pos t i) (toAct D out.move)) (hmt : IsMember R t i)
    (hs1 : (decode (R.lt t i).reg).stage = 1) (hsl0 : (decode (R.lt t i).reg).slen = 0)
    (hq : (decode (R.lt t i).reg).jport < R.G.degree (R.pos t i)) (role : ℕ)
    (hk : out = ⟨role, { push (decode (R.lt t i).reg)
        (sh_revOf (R.G.rev (R.pos t i)) (decode (R.lt t i).reg).jport) with stage := 2, wph := 1 },
      some (decode (R.lt t i).reg).jport⟩) :
    TC.MhR R t i := by
  unfold TC.MhR TC.baseOf
  generalize hr : decode (R.lt t i).reg = r at *
  obtain ⟨bh, bm, -, -, -, -, -⟩ := TC.mh_le hsc
  obtain ⟨-, -, -, -, -, e_head, e_stage, -⟩ := TC.tk_fin hdec
  obtain ⟨e_mode, -, -, e_slen, -⟩ := TC.mh_fin hdec
  have hgs : ∀ j, getS (decode (R.lt (t + 1) i).reg) j = min (getS out.reg j) (k + D + 8) :=
    TC.mh_getS_fin hdec
  have o_head : out.reg.head = r.head := by
    rw [hk]; exact TC.mh_setS_head _ _ _
  have o_mode : out.reg.mode = r.mode := by
    rw [hk]; exact TC.mh_setS_mode _ _ _
  have o_stage : out.reg.stage = 2 := by rw [hk]
  have o_slen : out.reg.slen = 1 := by rw [hk]; show r.slen + 1 = 1; omega
  have o_s : getS out.reg 1 = sh_revOf (R.G.rev (R.pos t i)) r.jport := by
    rw [hk]
    show (setS r (r.slen + 1) (sh_revOf (R.G.rev (R.pos t i)) r.jport)).s1 = _
    rw [hsl0]
    rfl
  have hp' : R.pos (t + 1) i = TC.mvP R.G (R.pos t i) r.jport := by
    rw [hpos, hk]; rfl
  have hstage : (decode (R.lt (t + 1) i).reg).stage = 2 := by rw [e_stage, o_stage]; omega
  have hsl1 : (decode (R.lt (t + 1) i).reg).slen = 0 + 1 := by rw [e_slen, o_slen]; omega
  have hqB : r.jport ≤ k + D + 8 := by
    have := R.G.degree_le (R.pos t i); omega
  have htop : getS (decode (R.lt (t + 1) i).reg) (0 + 1) =
      sh_revOf (R.G.rev (R.pos t i)) r.jport := by
    rw [hgs, o_s, TC.tk_rev_min _ _ _ (by omega : D ≤ k + D + 8), min_eq_left hqB]
  refine Or.inr (Or.inr (Or.inr (Or.inl ⟨hmt, ?_, ?_, by omega, by omega, ?_⟩)))
  · rw [e_head, o_head]; exact min_eq_left bh
  · rw [e_mode, o_mode]; exact min_eq_left bm
  · rw [TC.mh_ite_pos hstage, TC.mh_ite_neg (by omega), hsl1, hp']
    exact TC.mh_push_base R.G r _ 0 _ (R.pos t i) hq htop (fun j h1 h2 => by omega)

set_option maxHeartbeats 1000000 in
/-- A quiet step: no move, head and mode kept. -/
theorem TC.mh_case_quiet {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ)
    (i : Fin k) (out : Out)
    (hsc : ∀ x ∈ (decode (R.lt t i).reg).toList, x ≤ k + D + 8)
    (hdec : decode (R.lt (t + 1) i).reg = finish D k out.reg)
    (hpos : R.pos (t + 1) i = stepTo R.G (R.pos t i) (toAct D out.move)) (hmt : IsMember R t i)
    (hmv : out.move = none) (hhd : out.reg.head = (decode (R.lt t i).reg).head)
    (hmo : out.reg.mode = (decode (R.lt t i).reg).mode) (hs2 : (decode (R.lt t i).reg).stage ≠ 2)
    (hs2' : out.reg.stage ≠ 2)
    (hs4 : out.reg.stage = 4 →
      ((decode (R.lt t i).reg).stage = 4 ∧ out.reg.dkind = (decode (R.lt t i).reg).dkind ∧
        out.reg.dmode = (decode (R.lt t i).reg).dmode) ∨
        TC.KOk out.reg.mode out.reg.dkind out.reg.dmode)
    (hex : (decode (R.lt t i).reg).mode = 0 → (decode (R.lt t i).reg).stage = 0 →
      out.reg.stage ≠ 0 → ∃ v ∈ (⟨R.lab i, (R.lt t i).mem.data.val, decode (R.lt t i).reg⟩ : View) ::
        sh_osOf (coLights (R.pos t) (R.lt t) i), v.lab = (decode (R.lt t i).reg).head) :
    TC.MhR R t i := by
  obtain ⟨bh, bm, bk, bdm, -, -, -⟩ := TC.mh_le hsc
  obtain ⟨-, -, -, -, -, e_head, e_stage, e_dkind, -⟩ := TC.tk_fin hdec
  obtain ⟨e_mode, e_dmode, -⟩ := TC.mh_fin hdec
  unfold TC.MhR
  refine Or.inr (Or.inr (Or.inl ⟨hmt, by rw [hpos, hmv]; rfl, ?_, ?_, hs2, ?_, ?_, ?_⟩))
  · rw [e_head, hhd]; exact min_eq_left bh
  · rw [e_mode, hmo]; exact min_eq_left bm
  · rw [e_stage]; exact TC.mh_min_ne (by omega) hs2'
  · intro h4
    rw [e_stage] at h4
    rcases hs4 (TC.mh_min_eq (by omega) h4) with ⟨a, b, c⟩ | hk
    · exact Or.inl ⟨a, by rw [e_dkind, b]; exact min_eq_left bk,
        by rw [e_dmode, c]; exact min_eq_left bdm⟩
    · right
      rw [e_mode, e_dkind, e_dmode]
      exact TC.mh_kok_min (by omega) hk
  · intro h0 hs0 hs'
    rw [e_stage] at hs'
    obtain ⟨v, hv, hvl⟩ := hex h0 hs0 (fun e => hs' (by rw [e]; exact Nat.zero_min _))
    rcases List.mem_cons.mp hv with rfl | hv'
    · exact ⟨i, rfl, hvl⟩
    · obtain ⟨a, -, hpa, rfl⟩ := TC.tk_os_mem R t i v hv'
      exact ⟨a, hpa, by rw [← hvl]; simp [viewOf, ARun.label_eq R t a]⟩

set_option maxHeartbeats 1000000 in
/-- An arrival through the recorded port. -/
theorem TC.mh_case_arrive {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ)
    (i : Fin k) (out : Out)
    (hsc : ∀ x ∈ (decode (R.lt t i).reg).toList, x ≤ k + D + 8)
    (hdec : decode (R.lt (t + 1) i).reg = finish D k out.reg)
    (hpos : R.pos (t + 1) i = stepTo R.G (R.pos t i) (toAct D out.move)) (hmt : IsMember R t i)
    (hs4 : (decode (R.lt t i).reg).stage = 4) (hk1 : (decode (R.lt t i).reg).dkind ≠ 1)
    (hk6 : (decode (R.lt t i).reg).dkind ≠ 6) (hmv : out.move = some (decode (R.lt t i).reg).dport)
    (hst0 : out.reg.stage = 0) (hhd : out.reg.head = (decode (R.lt t i).reg).dhead)
    (hmo : out.reg.mode = (decode (R.lt t i).reg).dmode)
    (hown : (decode (R.lt t i).reg).mode = 0 →
      (∃ o ∈ (⟨R.lab i, (R.lt t i).mem.data.val, decode (R.lt t i).reg⟩ : View) ::
          sh_osOf (coLights (R.pos t) (R.lt t) i),
        o.lab = (decode (R.lt t i).reg).head ∧ (o.role == 1 || isMem o) = true ∧
          o.r.tick = (decode (R.lt t i).reg).dtgt) ∨
      (∀ v ∈ (⟨R.lab i, (R.lt t i).mem.data.val, decode (R.lt t i).reg⟩ : View) ::
          sh_osOf (coLights (R.pos t) (R.lt t) i),
        ¬ (v.lab = (decode (R.lt t i).reg).head ∧ (v.role == 1 || isMem v) = true))) :
    TC.MhR R t i := by
  have hmt' : (R.lt t i).mem.data.val = 2 ∨ (R.lt t i).mem.data.val = 3 := hmt
  unfold TC.MhR TC.Acked
  generalize hr : decode (R.lt t i).reg = r at *
  obtain ⟨-, -, -, -, bdh, -, -⟩ := TC.mh_le hsc
  obtain ⟨-, -, -, -, -, e_head, e_stage, -⟩ := TC.tk_fin hdec
  obtain ⟨e_mode, -⟩ := TC.mh_fin hdec
  refine Or.inr (Or.inr (Or.inr (Or.inr ⟨hmt, hs4, hk1, hk6, ?_, ?_, ?_, ?_, ?_⟩)))
  · rw [e_stage, hst0]; exact Nat.zero_min _
  · rw [e_head, hhd]; exact min_eq_left bdh
  · intro h0; rw [e_mode, hmo] at h0; exact TC.mh_min_eq (by omega) h0
  · rw [hpos, hmv]; rfl
  · intro h0 o hpo hlo hro'
    rcases hown h0 with ⟨v, hv, hvl, hvr, hvt⟩ | hno
    · rcases List.mem_cons.mp hv with rfl | hv'
      · have e : o = i := R.hlab (hlo.trans hvl.symm)
        rw [e, hr]
        exact hvt
      · obtain ⟨a, -, hpa, rfl⟩ := TC.tk_os_mem R t i v hv'
        have hla : (viewOf (R.lt t a)).lab = R.lab a := by simp [viewOf, ARun.label_eq R t a]
        have e : a = o := R.hlab (by rw [← hla, hvl, hlo])
        rw [← e]
        exact hvt
    · exfalso
      by_cases hoi : o = i
      · rw [hoi] at hlo
        refine hno ⟨R.lab i, (R.lt t i).mem.data.val, r⟩ (List.mem_cons_self) ⟨hlo, ?_⟩
        simp only [isMem]
        rcases hmt' with h' | h' <;> simp [h']
      · have hv := TC.mh_mem_os R t hoi hpo
        refine hno _ (List.mem_cons.mpr (Or.inr hv)) ⟨?_, ?_⟩
        · rw [← hlo]; simp [viewOf, ARun.label_eq R t o]
        · simp only [viewOf, isMem]
          rcases hro' with h' | h' | h' <;> simp [h']

set_option maxHeartbeats 1000000 in
/-- A settled agent that becomes a member vacates as a helper owning its own node. -/
theorem TC.mh_case_settled {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    {t : ℕ} {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) (i : Fin k)
    (hm : IsMember R (t + 1) i) (out : Out)
    (hout : step (R.G.degree (R.pos t i)) (sh_revOf (R.G.rev (R.pos t i))) (viewOf (R.lt t i))
      (sh_osOf (coLights (R.pos t) (R.lt t) i)) = out)
    (hdec : decode (R.lt (t + 1) i).reg = finish D k out.reg)
    (hrol : (R.lt (t + 1) i).mem.data.val = out.role)
    (hpos : R.pos (t + 1) i = stepTo R.G (R.pos t i) (toAct D out.move))
    (hr1 : (R.lt t i).mem.data.val = 1) : TC.MhR R t i := by
  obtain ⟨-, -, -, -, -, e_head, e_stage, e_dkind, e_dnew, -⟩ := TC.tk_fin hdec
  obtain ⟨e_mode, e_dmode, -⟩ := TC.mh_fin hdec
  have hlabi : (viewOf (R.lt t i)).lab = R.lab i := by simp [viewOf, ARun.label_eq R t i]
  have hlk := R.hlabk i
  have hm1 : (R.lt (t + 1) i).mem.data.val = 2 ∨ (R.lt (t + 1) i).mem.data.val = 3 := hm
  have hstep : stepSettled (R.G.degree (R.pos t i)) (sh_revOf (R.G.rev (R.pos t i)))
      (viewOf (R.lt t i)) (sh_osOf (coLights (R.pos t) (R.lt t) i)) = out := by
    rw [← hout]; simp only [step, show (viewOf (R.lt t i)).role = 1 from hr1]
  have hS := TC.tk_settled (R.G.degree (R.pos t i)) (sh_revOf (R.G.rev (R.pos t i)))
    (viewOf (R.lt t i)) (sh_osOf (coLights (R.pos t) (R.lt t) i))
    (fun h0 => (h.root i (by rw [← hlabi]; exact h0)).2) (TC.bs_os_lab R t i)
  rw [hstep] at hS
  obtain ⟨hmv, -, hro⟩ := hS
  have h3 : out.role = 3 := by rcases hro with h' | ⟨h', _⟩ <;> omega
  have hdn : out.reg.dnew ≠ R.lab i + 1 := by
    rcases hro with h' | ⟨_, h'⟩
    · omega
    · rw [hlabi] at h'; exact h'
  have hSt := TC.mh_settled (R.G.degree (R.pos t i)) (sh_revOf (R.G.rev (R.pos t i)))
    (viewOf (R.lt t i)) (sh_osOf (coLights (R.pos t) (R.lt t) i)) (by rw [hstep]; exact h3)
  rw [hstep, hlabi] at hSt
  obtain ⟨hh, hmo, hst, hk⟩ := hSt
  unfold TC.MhR
  refine Or.inr (Or.inl ⟨hr1, by omega, by rw [hpos, hmv]; rfl, ?_, ?_, ?_, ?_, ?_⟩)
  · rw [e_head, hh]; omega
  · rw [e_mode, hmo]; omega
  · rw [e_stage, hst]; omega
  · rw [e_dnew]; omega
  · rw [e_dkind, e_dmode]
    exact TC.mh_kok0 rfl (by rcases hk with e | e | e | e <;> rw [e] <;> omega)

set_option maxHeartbeats 1000000 in
/-- **One round of a member at `t + 1`**: kept, a vacating owner, a quiet step, a scout step that
keeps its base, or an arrival through the recorded port. -/
theorem TC.mh_run {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    {t : ℕ} {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) (i : Fin k)
    (hm : IsMember R (t + 1) i) : TC.MhR R t i := by
  obtain ⟨hkk, hne, -, -⟩ := h.basic
  have hsc : ∀ x ∈ (decode (R.lt t i).reg).toList, x ≤ k + D + 8 := by
    have := sh_run_selfOk R t i
    rw [hkk i] at this
    exact this
  have hm1 : (R.lt (t + 1) i).mem.data.val = 2 ∨ (R.lt (t + 1) i).mem.data.val = 3 := hm
  by_cases ha : i ∈ R.act t
  swap
  · obtain ⟨hp, hl⟩ := R.hidle t i ha
    unfold TC.MhR
    exact Or.inl ⟨by rw [hl], by rw [hl], hp⟩
  obtain ⟨out, hout, hdec, hrol, hpos⟩ := TC.tk_bridge R t i ha (hkk i) (hne i)
  by_cases hr1 : (R.lt t i).mem.data.val = 1
  · exact TC.mh_case_settled R h i hm out hout hdec hrol hpos hr1
  have hmt : (R.lt t i).mem.data.val = 2 ∨ (R.lt t i).mem.data.val = 3 := by
    have := hne i
    have hlt : (R.lt t i).mem.data.val < 4 := (R.lt t i).mem.data.isLt
    omega
  have eV : viewOf (R.lt t i) = ⟨R.lab i, (R.lt t i).mem.data.val, decode (R.lt t i).reg⟩ := by
    simp [viewOf, ARun.label_eq R t i]
  have hstep : stepMember (R.G.degree (R.pos t i)) (sh_revOf (R.G.rev (R.pos t i)))
      (viewOf (R.lt t i)) (sh_osOf (coLights (R.pos t) (R.lt t) i)) = out := by
    rw [← hout]
    rcases hmt with h' | h'
    · simp only [step, show (viewOf (R.lt t i)).role = 2 from h']
    · simp only [step, show (viewOf (R.lt t i)).role = 3 from h']
  have hM := TC.mh_step (R.G.degree (R.pos t i)) (sh_revOf (R.G.rev (R.pos t i)))
    (viewOf (R.lt t i)) (sh_osOf (coLights (R.pos t) (R.lt t) i))
  rw [hstep, eV] at hM
  unfold TC.MhM at hM
  rcases hM with hk | ⟨hs2, hw⟩ | ⟨hro, hmv, hhd, hmo, hs2, hs2', hs4, hex⟩ | ⟨hs1, hjob, hk⟩ | hro1 |
    ⟨hs4, hk1, hk6, hro, hmv, hst0, hhd, hmo, hown⟩
  · rw [hk] at hdec hrol hpos
    unfold TC.MhR
    refine Or.inl ⟨?_, hrol, ?_⟩
    · rw [hdec]; exact TC.tk_fin_self (hkk i) hsc
    · rw [hpos]; rfl
  · exact TC.mh_case_walk R t i out (hkk i) hsc hdec hpos hmt hs2 (h.scout.2 i hmt hs2)
      ⟨R.lab i, (R.lt t i).mem.data.val, decode (R.lt t i).reg⟩
      (sh_osOf (coLights (R.pos t) (R.lt t) i)) rfl hw
  · exact TC.mh_case_quiet R t i out hsc hdec hpos hmt hmv hhd hmo hs2 hs2' hs4 hex
  · obtain ⟨hsl0, -, hjp⟩ := h.scout.1 i hmt hs1
    exact TC.mh_case_probe R t i out hsc hdec hpos hmt hs1 hsl0 (hjp hjob) _ hk
  · exfalso
    omega
  · exact TC.mh_case_arrive R t i out hsc hdec hpos hmt hs4 hk1 hk6 hmv hst0 hhd hmo hown

/-- **`OwnMode` I6a and I6b after one round**: from the certificate at round `t` (after the start
phase), every DFS-mode member at `t + 1` has an owner of its head that is a tree agent whose next
home is the member's base, and outside stage `0` that owner is settled or a helper. -/
theorem TC.mode_head_succ {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) {t0 t : ℕ} (hinit : InitState R t0) (ht : t0 ≤ t)
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) :
    (∀ i, IsMember R (t + 1) i → (decode (R.lt (t + 1) i).reg).mode = 0 → ∃ o,
      R.lab o = (decode (R.lt (t + 1) i).reg).head ∧ TC.TreeAg R (t + 1) o ∧
      TC.nextHome R (t + 1) home o = TC.baseOf R (t + 1) i) ∧
    (∀ i, IsMember R (t + 1) i → (decode (R.lt (t + 1) i).reg).mode = 0 →
      (decode (R.lt (t + 1) i).reg).stage ≠ 0 →
      ∀ o, R.lab o = (decode (R.lt (t + 1) i).reg).head →
        (R.lt (t + 1) o).mem.data.val = 1 ∨ (R.lt (t + 1) o).mem.data.val = 3) := by
  have keepA : ∀ i, IsMember R t i → (decode (R.lt t i).reg).mode = 0 →
      (decode (R.lt (t + 1) i).reg).head = (decode (R.lt t i).reg).head →
      TC.baseOf R (t + 1) i = TC.baseOf R t i → ∃ o,
        R.lab o = (decode (R.lt (t + 1) i).reg).head ∧ TC.TreeAg R (t + 1) o ∧
        TC.nextHome R (t + 1) home o = TC.baseOf R (t + 1) i := by
    intro i hmi hmo hh hb
    obtain ⟨o, hlo, hto, hho⟩ := h.mode.1 i hmi hmo
    obtain ⟨k1, -, -, -, -, -, k7, -⟩ := TC.tree_keep R hroot hinit ht h o hto
    exact ⟨o, hlo.trans hh.symm, k1, by rw [k7, hho, hb]⟩
  have keepB : ∀ i, IsMember R t i → (decode (R.lt t i).reg).mode = 0 →
      (decode (R.lt t i).reg).stage ≠ 0 → ∀ o, R.lab o = (decode (R.lt t i).reg).head →
      (R.lt (t + 1) o).mem.data.val = 1 ∨ (R.lt (t + 1) o).mem.data.val = 3 := by
    intro i hmi hmo hs o hlo
    have h13 := h.mode.2.1 i hmi hmo hs o hlo
    have hto : TC.TreeAg R t o := by
      rcases h13 with e | e
      · exact Or.inl e
      · exact Or.inr (Or.inl e)
    exact (TC.tree_keep R hroot hinit ht h o hto).2.1 h13
  have keepB0 : ∀ i, IsMember R t i → (decode (R.lt t i).reg).mode = 0 →
      (decode (R.lt t i).reg).stage = 0 →
      (∃ a, R.pos t a = R.pos t i ∧ R.lab a = (decode (R.lt t i).reg).head) →
      ∀ o, R.lab o = (decode (R.lt t i).reg).head →
      (R.lt (t + 1) o).mem.data.val = 1 ∨ (R.lt (t + 1) o).mem.data.val = 3 := by
    intro i hmi hmo hs ⟨a, hpa, hla⟩ o hlo
    obtain ⟨o', hlo', hto', hho'⟩ := h.mode.1 i hmi hmo
    have e1 : o' = o := R.hlab (hlo'.trans hlo.symm)
    have e2 : a = o := R.hlab (hla.trans hlo.symm)
    rw [e1] at hto' hho'
    rw [e2] at hpa
    have hbi : TC.baseOf R t i = R.pos t i := by unfold TC.baseOf; rw [TC.mh_ite_neg (by omega)]
    rcases hto' with h1 | h3 | hD
    · exact (TC.tree_keep R hroot hinit ht h o (Or.inl h1)).2.1 (Or.inl h1)
    · exact (TC.tree_keep R hroot hinit ht h o (Or.inr (Or.inl h3))).2.1 (Or.inr h3)
    · exfalso
      have hmo' := hD.1
      have hs4 := hD.2.1
      have hk2 := hD.2.2.1
      have hmode : (decode (R.lt t o).reg).mode = 0 := by
        by_contra hne
        have := (h.deck o hmo' hs4).2.1 hne
        omega
      obtain ⟨o2, hl2, -, hh2⟩ := h.mode.1 o hmo' hmode
      have hbo : TC.baseOf R t o = R.pos t o := by unfold TC.baseOf; rw [TC.mh_ite_neg (by omega)]
      have h13 := h.mode.2.1 o hmo' hmode (by omega) o2 hl2
      have hv := h.homes.2.1 o2 h13
      rw [hh2, hbo, hpa, ← hbi, ← hho'] at hv
      exact h.homes.2.2.2 o hD hv
  refine ⟨fun i hm hmode => ?_, fun i hm hmode hs o hlo => ?_⟩
  · rcases TC.mh_run R h i hm with ⟨hreg, hrl, hp⟩ | ⟨hr1, hr3, hp, hh, -, hs4, hdn, -⟩ |
      ⟨hmt, hp, hh, hmo, hs2, hs2', -, -⟩ | ⟨hmt, hh, hmo, -, -, hb⟩ |
      ⟨hmt, hs4, hk1, hk6, hs0, hh, hmo, hp, hack⟩
    · have hmt : IsMember R t i := by unfold IsMember; rw [← hrl]; exact hm
      have hb : TC.baseOf R (t + 1) i = TC.baseOf R t i := by unfold TC.baseOf; rw [hreg, hp]
      exact keepA i hmt (by rw [← hreg]; exact hmode) (by rw [hreg]) hb
    · refine ⟨i, hh.symm, Or.inr (Or.inl hr3), ?_⟩
      have hnP : ¬ TC.Pending R (t + 1) i := fun hP => hdn hP.2.2.1
      have hb : TC.baseOf R (t + 1) i = R.pos (t + 1) i := by
        unfold TC.baseOf; rw [TC.mh_ite_neg (by omega)]
      unfold TC.nextHome
      rw [TC.mh_ite_neg (by omega), TC.mh_ite_neg hnP, hb, hp]
      exact (h.tree.1 i hr1).symm
    · have hb : TC.baseOf R (t + 1) i = TC.baseOf R t i := by
        unfold TC.baseOf; rw [TC.mh_ite_neg hs2', TC.mh_ite_neg hs2, hp]
      exact keepA i hmt (by rw [← hmo]; exact hmode) hh hb
    · exact keepA i hmt (by rw [← hmo]; exact hmode) hh hb
    · have hdm : (decode (R.lt t i).reg).dmode = 0 := hmo hmode
      have hk := h.deck i hmt hs4
      have hmo0 : (decode (R.lt t i).reg).mode = 0 := by
        by_contra hne
        have h45 := hk.2.1 hne
        exact hk.2.2 (by omega) hdm
      have hk23 : (decode (R.lt t i).reg).dkind = 2 ∨ (decode (R.lt t i).reg).dkind = 3 := by
        have := hk.1 hmo0
        omega
      obtain ⟨a, hla, -, hor⟩ := h.mode.2.2.1 i hmt hmo0 hs4 hk23
      rcases hor with ⟨hta, hha⟩ | ⟨-, hr2, hs3, -, -⟩
      · obtain ⟨k1, -, -, -, -, -, k7, -⟩ := TC.tree_keep R hroot hinit ht h a hta
        have hb : TC.baseOf R (t + 1) i = R.pos (t + 1) i := by
          unfold TC.baseOf; rw [TC.mh_ite_neg (by omega)]
        exact ⟨a, by rw [hh, hla], k1, by rw [k7, hha, hb, hp]⟩
      · exfalso
        have hdfs : TC.DfsRec R t i := ⟨hmt, hs4, hmo0, by omega⟩
        have := (h.dsync.2 i hdfs (hack hmo0) a (Or.inl hr2) (by omega)).1
        omega
  · rcases TC.mh_run R h i hm with ⟨hreg, hrl, hp⟩ | ⟨-, hr3, -, hh, -⟩ |
      ⟨hmt, -, hh, hmo, -, -, -, hex⟩ | ⟨hmt, hh, hmo, hsn, -, -⟩ | ⟨-, -, -, -, hs0, -⟩
    · have hmt : IsMember R t i := by unfold IsMember; rw [← hrl]; exact hm
      rw [hreg] at hmode hs hlo
      exact keepB i hmt hmode hs o hlo
    · have e : o = i := R.hlab (hlo.trans hh)
      rw [e]
      exact Or.inr hr3
    · have hmode' : (decode (R.lt t i).reg).mode = 0 := by rw [← hmo]; exact hmode
      by_cases hs0 : (decode (R.lt t i).reg).stage = 0
      · exact keepB0 i hmt hmode' hs0 (hex hmode' hs0 hs) o (hlo.trans hh)
      · exact keepB i hmt hmode' hs0 o (hlo.trans hh)
    · exact keepB i hmt (by rw [← hmo]; exact hmode) hsn o (hlo.trans hh)
    · exact absurd hs0 hs

/-- **Record kinds in `DEC` after one round** (clause 19, ruling 14 Dec 19:44): new `DEC` records
come from `decideDfs` in a DFS-mode member (stage `3`) or a vacating owner (mode `0`), or from
`decideRet` in a Retrace-mode member (kind `4` with `mode' = 1`, `5` with `mode' = 2`, or `6`);
self-acknowledgement, idle members and the kind-`6` execution keep the record. -/
theorem TC.deck_succ {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) {t0 t : ℕ} (hinit : InitState R t0) (ht : t0 ≤ t)
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) :
    TC.DecKindOk R (t + 1) := by
  have _ := hroot
  have _ := hinit
  have _ := ht
  unfold TC.DecKindOk
  intro i hm hs4
  rcases TC.mh_run R h i hm with ⟨hreg, hrl, -⟩ | ⟨-, -, -, -, hmo, -, -, hk⟩ |
    ⟨hmt, -, -, hmo, -, -, h4, -⟩ | ⟨-, -, -, -, h4, -⟩ | ⟨-, -, -, -, h0, -⟩
  · have hmt : IsMember R t i := by unfold IsMember; rw [← hrl]; exact hm
    rw [hreg] at hs4 ⊢
    exact h.deck i hmt hs4
  · rw [hmo]
    exact hk
  · rcases h4 hs4 with ⟨hs4', hdk, hdm⟩ | hk
    · have := h.deck i hmt hs4'
      rw [hmo, hdk, hdm]
      exact this
    · exact hk
  · exact absurd hs4 h4
  · omega

end MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run

module

public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Rule

@[expose] public section

/-!
# Runs of `rootedRule`: the safety facts of the joint induction (hub task 3453 split)

`designated_unique` (#3453), `forward_target_free` (#3454) and `retrace_target_free` (#3455) close
only under one induction over rounds (finding of #3453, ruling 12 Dec 01:5x).  The induction is
run in `Run/SafetyUnique.lean` over three facts per round, stated here:

* `Agree R t`: all members (role `2`/`3`) in stage `DEC` (`4`) carry the same decision record
  `decRec` (`dkind, dport, dnew, dtgt, dG, dhead, dmode, dcarry`); at most one member is then
  designated (`dnew = label + 1`, labels injective);
* `FwdNever R t`: the target of a designated forward member (decision kind not `1, 4, 5, 6`)
  never held a settled (role `1`) agent at any round `s ≤ t` (it is unvisited);
* `RetFree R t`: no settled agent stands on the target of a designated retrace member (kinds `4`,
  `5`) at round `t`.

`Good R t` is their conjunction.  Each piece of the split proves one fact at round `t + 1` for one
kind of activation (a record kept, a fresh decision), assuming `Good` at every round `≤ t`.  This
file also holds the first piece, `agree_persist`.

| source | Lean name | status |
|---|---|---|
| (definition) decision record, the three facts | `decRec`, `Agree`, `FwdNever`, `RetFree`, `Good` | DEFINED |
| [Pattanayak2025OptimalAsync] Alg. 2/4/5/6, Lemma 8, for `rootedRule`: a member staying in stage `DEC` keeps its record | `agree_persist` | PROVED |
| (helper) the owner's acknowledgement `d.oreg` keeps the decision fields | `sh_decRec_oreg` | PROVED |
| (helper) one step of a stage-`DEC` member: settles, leaves `DEC`, or keeps the record | `sh_step_dec`, `sh_execute_cases` | PROVED |
| (helper) every written field is at most the light's own `kk + D + 8`, so `finish` does not clamp a kept record | `sh_rule_selfOk`, `sh_run_selfOk`, `sh_rule_keep` | PROVED |

Proof of `agree_persist`: an idle member keeps its light (`hidle`).  An activated member runs
`stepMember` in stage `4`: it waits (register unchanged), acknowledges as travelling owner
(`decideDfs .. me ms G).oreg`, which only updates home fields, `sh_decRec_oreg`), or executes;
`execute` keeps the register for the stop decision (`dkind = 6`) and otherwise writes role `1`
or stage `0`, excluded by the hypothesis at `t + 1`.  The written register is
`finish D kk out.reg` with `kk` the light's own team size (role `≠ 0`); `finish` clamps at
`kk + D + 8`, and every field of every light of the run is at most its own `kk + D + 8`
(`sh_run_selfOk`: true for `rootedInit`, and `finish` writes `kk` itself and clamps all fields to
`kk + D + 8`), so the decision record is unchanged.  No use of the start phase or of `hroot` is
needed (the bound is per light, not `kk = k`).

Checked before the split by a scratch simulator of `rootedRule` (1200 runs, graphs up to 12
nodes with self-loops, synchronous / random-subset / one-at-a-time schedules, rooted starts):
`Agree`, `FwdNever`, `RetFree` never violated.  Model: fair SSYNC atomic LCM (finding A1).
-/

namespace MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run

open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.Dispersion.AsyncLinearTimeSpec
open MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Rule

/-- The decision record of a register. -/
def decRec (r : Reg) : List ℕ :=
  [r.dkind, r.dport, r.dnew, r.dtgt, r.dG, r.dhead, r.dmode, r.dcarry]

/-- **Agreement**: all members in stage `DEC` carry the same decision record. -/
def Agree {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ) : Prop :=
  ∀ i j, ((R.lt t i).mem.data.val = 2 ∨ (R.lt t i).mem.data.val = 3) →
    (decode (R.lt t i).reg).stage = 4 →
    ((R.lt t j).mem.data.val = 2 ∨ (R.lt t j).mem.data.val = 3) →
    (decode (R.lt t j).reg).stage = 4 →
    decRec (decode (R.lt t i).reg) = decRec (decode (R.lt t j).reg)

/-- **Forward targets are unvisited**: the target of a designated forward member never held a
settled agent at a round `s ≤ t`. -/
def FwdNever {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ) : Prop :=
  ∀ i, ((R.lt t i).mem.data.val = 2 ∨ (R.lt t i).mem.data.val = 3) →
    (decode (R.lt t i).reg).stage = 4 → (decode (R.lt t i).reg).dkind ≠ 1 →
    (decode (R.lt t i).reg).dkind ≠ 6 → (decode (R.lt t i).reg).dkind ≠ 4 →
    (decode (R.lt t i).reg).dkind ≠ 5 → R.lab i + 1 = (decode (R.lt t i).reg).dnew →
    ∀ s ≤ t, ∀ j, (R.lt s j).mem.data.val = 1 →
      R.pos s j ≠ stepTo R.G (R.pos t i) (toAct D (some (decode (R.lt t i).reg).dport))

/-- **Retrace targets are free**: no settled agent stands on the target of a designated retrace
member. -/
def RetFree {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ) : Prop :=
  ∀ i, ((R.lt t i).mem.data.val = 2 ∨ (R.lt t i).mem.data.val = 3) →
    (decode (R.lt t i).reg).stage = 4 →
    ((decode (R.lt t i).reg).dkind = 4 ∨ (decode (R.lt t i).reg).dkind = 5) →
    R.lab i + 1 = (decode (R.lt t i).reg).dnew →
    ∀ j, (R.lt t j).mem.data.val = 1 →
      R.pos t j ≠ stepTo R.G (R.pos t i) (toAct D (some (decode (R.lt t i).reg).dport))

/-- The three facts at round `t`. -/
def Good {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ) : Prop :=
  Agree R t ∧ FwdNever R t ∧ RetFree R t

theorem sh_decRec_oreg (deg : ℕ) (revN : ℕ → ℕ) (o : View) (ms : List View) (G : ℕ) :
    decRec (decideDfs deg revN o ms G).oreg = decRec o.r := by
  unfold decideDfs
  dsimp only
  split_ifs <;> (try split) <;> (try split_ifs) <;> rfl

theorem sh_execute_cases (me : View) :
    (execute me).role = 1 ∨ (execute me).reg.stage = 0 ∨ (execute me).reg = me.r := by
  unfold execute
  dsimp only
  split_ifs <;> simp [homeOnly, clearDec, clearScout]

theorem sh_step_dec (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View)
    (hrole : me.role = 2 ∨ me.role = 3) (hst : me.r.stage = 4) :
    (step deg revN me os).role = 1 ∨ (step deg revN me os).reg.stage = 0 ∨
      decRec (step deg revN me os).reg = decRec me.r := by
  have hs : step deg revN me os = stepMember deg revN me os := by
    rcases hrole with h | h <;> simp [step, h]
  rw [hs]
  unfold stepMember
  dsimp only
  simp only [hst]
  split
  · simp at *
  · split
    · split <;> simp_all
      · split_ifs
        · exact Or.inr (Or.inr (sh_decRec_oreg _ _ _ _ _))
        · exact sh_execute_cases me |>.imp_right (Or.imp_right (fun h => by rw [h]))
        · simp
      · exact sh_execute_cases me |>.imp_right (Or.imp_right (fun h => by rw [h]))
    · split
      · simp
      · split <;> simp_all
        all_goals exact sh_execute_cases me |>.imp_right (Or.imp_right (fun h => by rw [h]))

theorem sh_decRec_clamp (B : ℕ) (r : Reg) :
    decRec (Reg.clamp B r) = (decRec r).map (fun x => min x B) := by
  cases r; simp [Reg.clamp, Reg.ofList, Reg.toList, decRec]

theorem sh_stage_clamp (B : ℕ) (r : Reg) : (Reg.clamp B r).stage = min r.stage B := by
  cases r; simp [Reg.clamp, Reg.ofList, Reg.toList]

/-- The co-located views in the canonical order, as `rootedRule` computes them. -/
abbrev sh_osOf {D : ℕ} (others : Multiset (AMem rootedDs D)) : List View :=
  ((others.map toKey).sort (· ≤ ·)).map fromKey

/-- The reverse ports as `rootedRule` reads them. -/
abbrev sh_revOf {D : ℕ} (rv : Fin D → Fin D) : ℕ → ℕ :=
  fun q => if h : q < D then (rv ⟨q, h⟩).val else 0

theorem sh_rule_reg {D deg : ℕ} (rv : Fin D → Fin D) (own : AMem rootedDs D)
    (others : Multiset (AMem rootedDs D)) :
    (rootedRule D deg rv own others).1.reg =
      encode (finish D (teamSize (viewOf own) (sh_osOf others))
        (step deg (sh_revOf rv) (viewOf own) (sh_osOf others)).reg) := by
  unfold rootedRule; with_reducible rfl

theorem sh_rule_role {D deg : ℕ} (rv : Fin D → Fin D) (own : AMem rootedDs D)
    (others : Multiset (AMem rootedDs D)) :
    (rootedRule D deg rv own others).1.mem.data =
      roleFin (step deg (sh_revOf rv) (viewOf own) (sh_osOf others)).role := by
  unfold rootedRule; with_reducible rfl

theorem sh_relabel_reg {D : ℕ} (x : AMem rootedDs D) (l : Option ℕ) :
    ({ x with label := l } : AMem rootedDs D).reg = x.reg := rfl

theorem sh_relabel_mem {D : ℕ} (x : AMem rootedDs D) (l : Option ℕ) :
    ({ x with label := l } : AMem rootedDs D).mem = x.mem := rfl

theorem sh_finish_selfOk (D t : ℕ) (r : Reg) :
    ∀ x ∈ (finish D t r).toList, x ≤ (finish D t r).kk + D + 8 := by
  intro x hx
  have h1 := Reg.toList_clamp_le _ _ x hx
  have h2 : (finish D t r).kk = t := by
    simp only [finish, Reg.clamp_kk]; omega
  rw [h2]; exact h1

/-- Every field of a register written by `rootedRule` is at most its own team size `+ D + 8`. -/
theorem sh_rule_selfOk {D deg : ℕ} {rv : Fin D → Fin D} {own : AMem rootedDs D}
    {others : Multiset (AMem rootedDs D)} :
    ∀ x ∈ (decode (rootedRule D deg rv own others).1.reg).toList,
      x ≤ (decode (rootedRule D deg rv own others).1.reg).kk + D + 8 := by
  rw [sh_rule_reg, decode_encode]
  exact sh_finish_selfOk _ _ _

theorem sh_init_selfOk (D : ℕ) (l : Option ℕ) :
    ∀ x ∈ (decode ({ rootedInit D with label := l } : AMem rootedDs D).reg).toList,
      x ≤ (decode ({ rootedInit D with label := l } : AMem rootedDs D).reg).kk + D + 8 := by
  have : ({ rootedInit D with label := l } : AMem rootedDs D).reg = encode {} := rfl
  rw [this, decode_encode]
  intro x hx
  simp [Reg.toList] at hx
  omega

/-- Along a run of `rootedRule`, every field of a register is at most its team size `+ D + 8`. -/
theorem sh_run_selfOk {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) :
    ∀ t i, ∀ x ∈ (decode (R.lt t i).reg).toList, x ≤ (decode (R.lt t i).reg).kk + D + 8 := by
  intro t
  induction t with
  | zero =>
    intro i
    rw [R.hlt0 i]
    exact sh_init_selfOk D _
  | succ t ih =>
    intro i
    by_cases hi : i ∈ R.act t
    · have h : (R.lt (t + 1) i).reg = (rootedRule D (R.G.degree (R.pos t i))
          (R.G.rev (R.pos t i)) (R.lt t i) (coLights (R.pos t) (R.lt t) i)).1.reg :=
        (congrArg (fun m : AMem rootedDs D => m.reg) (R.hact t i hi).2).trans (sh_relabel_reg _ _)
      rw [h]
      exact sh_rule_selfOk
    · rw [(R.hidle t i hi).2]
      exact ih i

theorem sh_decRec_kk (r : Reg) (x : ℕ) : decRec { r with kk := x } = decRec r := rfl

theorem sh_decRec_sub (r : Reg) : ∀ x ∈ decRec r, x ∈ r.toList := by
  intro x hx
  simp only [decRec, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [Reg.toList]

theorem sh_map_min_self (l : List ℕ) (B : ℕ) (h : ∀ x ∈ l, x ≤ B) :
    l.map (fun x => min x B) = l := by
  conv_rhs => rw [← List.map_id l]
  exact List.map_congr_left (fun x hx => min_eq_left (h x hx))

/-- One activation of a member in stage `DEC` that stays a member in stage `DEC` keeps its
decision record. -/
theorem sh_rule_keep {D deg : ℕ} {rv : Fin D → Fin D} (own : AMem rootedDs D)
    (others : Multiset (AMem rootedDs D))
    (hrole : own.mem.data.val = 2 ∨ own.mem.data.val = 3) (hst : (decode own.reg).stage = 4)
    (hself : ∀ x ∈ (decode own.reg).toList, x ≤ (decode own.reg).kk + D + 8)
    (hcur : ((rootedRule D deg rv own others).1.mem.data.val = 2 ∨
        (rootedRule D deg rv own others).1.mem.data.val = 3) ∧
      (decode (rootedRule D deg rv own others).1.reg).stage = 4) :
    decRec (decode (rootedRule D deg rv own others).1.reg) = decRec (decode own.reg) := by
  rw [sh_rule_role, sh_rule_reg, decode_encode] at hcur
  rw [sh_rule_reg, decode_encode]
  have hts : teamSize (viewOf own) (sh_osOf others) = (decode own.reg).kk := by
    have : (viewOf own).role ≠ 0 := by show own.mem.data.val ≠ 0; omega
    simp only [teamSize, this, beq_iff_eq, ite_false]
    rfl
  rw [hts] at hcur ⊢
  rcases sh_step_dec deg (sh_revOf rv) (viewOf own) (sh_osOf others) hrole hst with h | h | h
  · rw [h] at hcur
    simp [roleFin, rootedDs] at hcur
  · simp only [finish, sh_stage_clamp, h] at hcur
    omega
  · simp only [finish, sh_decRec_clamp]
    rw [sh_decRec_kk, h]
    exact sh_map_min_self _ _ (fun x hx => hself x (sh_decRec_sub _ x hx))

/-- **A kept record**: a member in stage `DEC` at rounds `t` and `t + 1` has the same decision
record at both (waiting, the owner's acknowledgement `d.oreg` and the stop decision keep it;
`finish` does not clamp it since `kk = k` after the start phase). -/
theorem agree_persist {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) (t : ℕ) (i : Fin k)
    (hprev : ((R.lt t i).mem.data.val = 2 ∨ (R.lt t i).mem.data.val = 3) ∧
      (decode (R.lt t i).reg).stage = 4)
    (hcur : ((R.lt (t + 1) i).mem.data.val = 2 ∨ (R.lt (t + 1) i).mem.data.val = 3) ∧
      (decode (R.lt (t + 1) i).reg).stage = 4) :
    decRec (decode (R.lt (t + 1) i).reg) = decRec (decode (R.lt t i).reg) := by
  -- the start phase and the rooted start are not needed: the bound used is per light
  clear hroot
  by_cases hi : i ∈ R.act t
  · have hreg : (R.lt (t + 1) i).reg = (rootedRule D (R.G.degree (R.pos t i))
        (R.G.rev (R.pos t i)) (R.lt t i) (coLights (R.pos t) (R.lt t) i)).1.reg :=
      (congrArg (fun m : AMem rootedDs D => m.reg) (R.hact t i hi).2).trans (sh_relabel_reg _ _)
    have hmem : (R.lt (t + 1) i).mem = (rootedRule D (R.G.degree (R.pos t i))
        (R.G.rev (R.pos t i)) (R.lt t i) (coLights (R.pos t) (R.lt t) i)).1.mem :=
      (congrArg (fun m : AMem rootedDs D => m.mem) (R.hact t i hi).2).trans (sh_relabel_mem _ _)
    rw [hreg, hmem] at hcur
    rw [hreg]
    exact sh_rule_keep _ _ hprev.1 hprev.2 (sh_run_selfOk R t i) hcur
  · rw [(R.hidle t i hi).2]

end MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run

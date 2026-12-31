module

public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.Barrier
public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.SafetyHist
public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.TraversalCertificate

@[expose] public section

/-!
# A vacating owner records a valid non-loop port

| source | Lean name | status |
|---|---|---|
| [Pattanayak2025OptimalAsync Thm 2 p. 19, Lemma 8, Alg. 2/4/5] (rule verification) | `macroMove_dfs_vacPort` | PROVED |
| (helper) a vacating decision has kind 2 or 3; DFS decision kinds are 1, 2, 3, 6 | `vacPort_kind`, `vacPort_kinds` | PROVED |
| (helper) the first group view `g0` is the light of a co-located member | `vacPort_member` | PROVED |
| (helper) the traversal certificate holds on every round after `t0` | `vacPort_cert` | PROVED |
| (helper) the members record is the owner pending decision (`TC.RecOk` M2, `DecCountOk`, `TC.ack_agree`) | `vacPort_agree` | PROVED |

Proof: the member `j` of `g0` records the owner decision (`vacPort_agree`); the decision vacates, so
its kind is 2 or 3, and `hprior` at round `t` for `j` gives the valid non-loop port at the owner node.
The hypotheses `hbasic`, `hgroup`, `howner` of the stub are not needed.

Piece of hub task 3632 (`macroMove_fresh_dfs`, Run/MacroMoveDfs.lean). Model: fair SSYNC atomic
LCM, co-located lights only.
-/

namespace MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run

open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.Dispersion.AsyncLinearTimeSpec
open MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Rule

/-- An owner vacates only on a forward or a backtrack decision (as `md_dfs_vac`). -/
theorem vacPort_kind (deg : ℕ) (revN : ℕ → ℕ) (o : View) (ms : List View) (G : ℕ)
    (h : (decideDfs deg revN o ms G).vac = true) :
    (decideDfs deg revN o ms G).kind = 2 ∨ (decideDfs deg revN o ms G).kind = 3 := by
  revert h
  unfold decideDfs
  dsimp only
  split_ifs <;> (try split) <;> (try split_ifs) <;> simp

open Classical in
/-- The first group view `g0` of a settled agent is the light of a co-located member `j`. -/
theorem vacPort_member {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ)
    (i : Fin k) (g0 : View)
    (hg0 : ((sh_osOf (coLights (R.pos t) (R.lt t) i)).filter (fun v => isMem v && v.r.mode == 0 && v.r.head == (viewOf (R.lt t i)).lab)).head? = some g0) :
    ∃ j, viewOf (R.lt t j) = g0 ∧ R.pos t j = R.pos t i ∧ IsMember R t j := by
  have hmem := List.mem_of_mem_head? hg0
  rw [List.mem_filter] at hmem
  obtain ⟨hos, hq⟩ := hmem
  obtain ⟨m, hm, hmv⟩ := mem_os.mp hos
  unfold coLights at hm
  obtain ⟨j, hj, rfl⟩ := Multiset.mem_map.mp hm
  rw [Finset.mem_val, Finset.mem_filter] at hj
  refine ⟨j, hmv, hj.2.2, ?_⟩
  have h1 : isMem g0 = true := by
    simp only [Bool.and_eq_true] at hq; exact hq.1.1
  rw [← hmv] at h1
  simpa [isMem, viewOf, IsMember] using h1

/-- The traversal certificate at every round after the start phase `t0` of the stub (the start
round of `TC.cert_all` is the first round with no fresh agent, so it is at most `t0`). -/
theorem vacPort_cert {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) {t0 : ℕ} (hinit : InitState R t0) {t : ℕ}
    (ht : t0 ≤ t) : ∃ home disc, TC.Cert R t home disc := by
  classical
  have hp0 : ∀ i, (R.lt t0 i).mem.data.val ≠ 0 := by
    intro i h0
    have hr := congrArg View.role (hinit.2 i)
    have hv : (viewOf (R.lt t0 i)).role = (R.lt t0 i).mem.data.val := rfl
    rw [hv, h0] at hr
    split_ifs at hr
  have hex : ∃ t, ∀ i, (R.lt t i).mem.data.val ≠ 0 := ⟨t0, hp0⟩
  have hbefore : ∀ s < Nat.find hex, ∃ j, (R.lt s j).mem.data.val = 0 := by
    intro s hs
    have := Nat.find_min hex hs
    push Not at this
    exact this
  have hpre : ∀ s ≤ Nat.find hex, Inv R s := fun s hs =>
    (inv_run R hroot s (fun u hu => hbefore u (by omega))).1
  have hinit' : InitState R (Nat.find hex) := by
    refine ⟨(hpre _ le_rfl).1, fun i => ?_⟩
    rcases (hpre _ le_rfl).2 i with h | h
    · exact absurd (congrArg View.role h) (Nat.find_spec hex i)
    · rw [h]; rfl
  have hle : Nat.find hex ≤ t := le_trans (Nat.find_min' hex hp0) ht
  clear ht
  induction t, hle using Nat.le_induction with
  | base => exact ⟨_, _, TC.cert_init R hroot hpre hinit'⟩
  | succ t ht' ih =>
    obtain ⟨home, disc, h⟩ := ih
    exact ⟨_, _, TC.cert_succ R hroot hinit' ht' h⟩

/-- The kinds of a DFS decision: `1`, `2`, `3` or the stop `6`. -/
theorem vacPort_kinds (deg : ℕ) (revN : ℕ → ℕ) (o : View) (ms : List View) (G : ℕ) :
    (decideDfs deg revN o ms G).kind = 1 ∨ (decideDfs deg revN o ms G).kind = 2 ∨
      (decideDfs deg revN o ms G).kind = 3 ∨ (decideDfs deg revN o ms G).kind = 6 := by
  generalize hd : decideDfs deg revN o ms G = d
  revert hd
  unfold decideDfs
  dsimp only
  split_ifs <;> (try split) <;> (try split_ifs) <;> intro hd <;> subst hd <;> simp

open Classical in
/-- **The owner's pending decision is the members' record** (`TC.RecOk` (M2) of the traversal
certificate, and the order independence `TC.ack_agree`): the member `j` of view `g0` records the
kind and the port of the decision the settled owner `i` computes from its group. -/
theorem vacPort_agree {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) {t0 : ℕ} (hinit : InitState R t0)
    {t : ℕ} (ht : t0 ≤ t)
    (i : Fin k) (hset : (R.lt t i).mem.data.val = 1) (g0 : View)
    (hg0 : ((sh_osOf (coLights (R.pos t) (R.lt t) i)).filter (fun v => isMem v && v.r.mode == 0 && v.r.head == (viewOf (R.lt t i)).lab)).head? = some g0)
    (hdecs : (((sh_osOf (coLights (R.pos t) (R.lt t) i)).filter (fun v => isMem v && v.r.mode == 0 && v.r.head == (viewOf (R.lt t i)).lab)).filter (fun v => v.r.stage == 4)).length = g0.r.gsz)
    (htick : (decode (R.lt t i).reg).tick ≠ g0.r.dtgt) (hg0st : g0.r.stage = 4)
    (j : Fin k) (hj : viewOf (R.lt t j) = g0) (hpos : R.pos t j = R.pos t i)
    (hjmem : IsMember R t j) (hj6 : (decode (R.lt t j).reg).dkind ≠ 6) :
    (decode (R.lt t j).reg).dkind = (decideDfs (R.G.degree (R.pos t i)) (sh_revOf (R.G.rev (R.pos t i))) (viewOf (R.lt t i))
      ((sh_osOf (coLights (R.pos t) (R.lt t) i)).filter (fun v => isMem v && v.r.mode == 0 && v.r.head == (viewOf (R.lt t i)).lab)) g0.r.gsz).kind ∧
    (decode (R.lt t j).reg).dport = (decideDfs (R.G.degree (R.pos t i)) (sh_revOf (R.G.rev (R.pos t i))) (viewOf (R.lt t i))
      ((sh_osOf (coLights (R.pos t) (R.lt t) i)).filter (fun v => isMem v && v.r.mode == 0 && v.r.head == (viewOf (R.lt t i)).lab)) g0.r.gsz).port := by
  obtain ⟨home, disc, h⟩ := vacPort_cert R hroot hinit ht
  have hjst : (decode (R.lt t j).reg).stage = 4 := by rw [← hg0st, ← hj]; rfl
  have hg0mem := List.mem_of_mem_head? hg0
  rw [List.mem_filter] at hg0mem
  have hq := hg0mem.2
  simp only [Bool.and_eq_true, beq_iff_eq] at hq
  have hlabi : (viewOf (R.lt t i)).lab = R.lab i := by simp [viewOf, ARun.label_eq R t i]
  have hjmode : (decode (R.lt t j).reg).mode = 0 := by rw [← hq.1.2, ← hj]; rfl
  have hjhead : (decode (R.lt t j).reg).head = R.lab i := by rw [← hlabi, ← hq.2, ← hj]; rfl
  have hjgsz : (decode (R.lt t j).reg).gsz = g0.r.gsz := by rw [← hj]; rfl
  have hjdtgt : (decode (R.lt t j).reg).dtgt = g0.r.dtgt := by rw [← hj]; rfl
  -- (M2): the record of `j` is the decision `i` recomputes from the members `j` reads
  have hrec := h.recd.2 j i hjmem hjst hjmode hpos.symm hjhead.symm (Or.inl hset)
    (by rw [hjdtgt]; exact htick)
  rw [hpos, hjgsz] at hrec
  generalize hX : decideDfs (R.G.degree (R.pos t i)) (sh_revOf (R.G.rev (R.pos t i)))
    (viewOf (R.lt t i)) (TC.msAt R t j) g0.r.gsz = X at hrec
  have hk : (decode (R.lt t j).reg).dkind = X.kind := congrArg Reg.dkind hrec
  have hp : (decode (R.lt t j).reg).dport = X.port := congrArg Reg.dport hrec
  -- `j` holds an unacknowledged DFS record
  have hdfs : TC.DfsRec R t j := by
    refine ⟨hjmem, hjst, hjmode, ?_⟩
    rw [hk]
    rcases hX ▸ vacPort_kinds (R.G.degree (R.pos t i)) (sh_revOf (R.G.rev (R.pos t i)))
      (viewOf (R.lt t i)) (TC.msAt R t j) g0.r.gsz with h1 | h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr h1)
    · exact absurd (hk.trans h1) hj6
  have hdt : ∀ a, IsMember R t a → (decode (R.lt t a).reg).stage = 4 →
      (decode (R.lt t a).reg).dtgt = g0.r.dtgt := by
    intro a ha hsa
    have he := congrArg (fun l => l.getD 3 0) (h.sync.1 a j ha hsa hjmem hjst)
    simp only [decRec] at he
    simpa [hjdtgt] using he
  have hnack : ∀ a, IsMember R t a → (decode (R.lt t a).reg).stage = 4 →
      R.pos t a = R.pos t i → (decode (R.lt t a).reg).head = R.lab i → ¬ TC.Acked R t a := by
    intro a ha hsa hpa hha hA
    exact htick ((hA i hpa.symm hha.symm (Or.inl hset)).trans (hdt a ha hsa))
  have hcount := (h.count j hdfs).2 (hnack j hjmem hjst hpos hjhead)
  rw [hjgsz] at hcount
  -- the stage-`DEC` group members that `i` sees are all the members
  have hS : (Finset.univ.filter (fun a => a ≠ i ∧ R.pos t a = R.pos t i ∧
      ((fun v : View => isMem v && v.r.mode == 0 && v.r.head == (viewOf (R.lt t i)).lab && v.r.stage == 4)
        (viewOf (R.lt t a))) = true)).card = g0.r.gsz := by
    rw [← hdecs, List.filter_filter, os_filter_length, TC.coLights_filter, Multiset.card_map,
      Finset.card_val]
    apply congrArg Finset.card
    apply Finset.filter_congr
    intro a _
    simp only [Bool.and_eq_true]
    exact and_congr_right fun _ => and_congr_right fun _ => and_comm
  have hsub : (Finset.univ.filter (fun a => a ≠ i ∧ R.pos t a = R.pos t i ∧
      ((fun v : View => isMem v && v.r.mode == 0 && v.r.head == (viewOf (R.lt t i)).lab && v.r.stage == 4)
        (viewOf (R.lt t a))) = true)) ⊆ Finset.univ.filter (fun a => IsMember R t a) := by
    intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true] at ha ⊢
    exact (TC.isMem_viewOf _).mp ha.2.2.1.1.1
  have heq := Finset.eq_of_subset_of_card_le hsub (by rw [hS, hcount])
  have hall : ∀ a, IsMember R t a → R.pos t a = R.pos t i ∧ (decode (R.lt t a).reg).mode = 0 ∧
      (decode (R.lt t a).reg).head = R.lab i ∧ (decode (R.lt t a).reg).stage = 4 := by
    intro a ha
    have hm : a ∈ Finset.univ.filter (fun a => IsMember R t a) := by simpa using ha
    rw [← heq] at hm
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true, beq_iff_eq] at hm
    refine ⟨hm.2.1, hm.2.2.1.1.2, ?_, hm.2.2.2⟩
    rw [← hlabi]; exact hm.2.2.1.2
  -- the members `j` reads are order-free
  have hgrp : ∀ a, R.pos t a = R.pos t j → ((R.lt t a).mem.data.val = 2 ∨ (R.lt t a).mem.data.val = 3) →
      (decode (R.lt t a).reg).mode = 0 ∧ (decode (R.lt t a).reg).head = R.lab i :=
    fun a _ ha => ⟨(hall a ha).2.1, (hall a ha).2.2.1⟩
  have member (v : View)
      (hv : v ∈ (viewOf (R.lt t j) :: sh_osOf (coLights (R.pos t) (R.lt t) j)).filter isMem) :
      ∃ a, IsMember R t a ∧ v = viewOf (R.lt t a) := by
    obtain ⟨hv, hm⟩ := List.mem_filter.mp hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact ⟨j, hjmem, rfl⟩
    have hco : v ∈ (coLights (R.pos t) (R.lt t) j).map viewOf := by
      rw [← TC.osOf_coe]; exact hv
    obtain ⟨m, hmem, rfl⟩ := Multiset.mem_map.mp hco
    unfold coLights at hmem
    obtain ⟨a, _, rfl⟩ := Multiset.mem_map.mp hmem
    exact ⟨a, (TC.isMem_viewOf _).mp hm, rfl⟩
  have back (v : Fin n) (q : ℕ) (hq : q < R.G.degree v) :
      TC.mvP R.G (TC.mvP R.G v q) (sh_revOf (R.G.rev v) q) = v := by
    have hd := lt_of_lt_of_le hq (R.G.degree_le v)
    let p : Fin D := ⟨q, hd⟩
    simp only [TC.mvP, toAct, sh_revOf, dite_eq_left hd, stepTo]
    rw [dite_eq_left (R.G.rev v p).isLt]
    exact R.G.rev_spec v p hq
  have anchor (a : Fin k) (ha : (R.lt t a).mem.data.val = 3)
      (hf : 2 ≤ (decode (R.lt t a).reg).fLab) :
      ∃ b, R.lab b + 2 = (decode (R.lt t a).reg).fLab ∧
        TC.mvP R.G (home b) (decode (R.lt t a).reg).aPort = home a := by
    obtain ⟨hq, hr, b, _, hl, hb⟩ := (h.anchors a (Or.inr ha)).1 hf
    exact ⟨b, hl, by rw [hb, hr]; exact back _ _ hq⟩
  have homei : R.pos t i = home i := h.tree.1 i hset
  have hok : TC.MsOk (R.G.degree (R.pos t i)) (sh_revOf (R.G.rev (R.pos t i))) (viewOf (R.lt t i))
      ((viewOf (R.lt t j) :: sh_osOf (coLights (R.pos t) (R.lt t) j)).filter isMem) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro a ha b hb hl
      obtain ⟨x, _, rfl⟩ := member a ha
      obtain ⟨y, _, rfl⟩ := member b hb
      simp only [viewOf, ARun.label_eq, Option.getD_some] at hl
      rw [R.hlab hl]
    · intro a ha b hb ra rb hf he hp'
      obtain ⟨x, _, rfl⟩ := member a ha
      obtain ⟨y, _, rfl⟩ := member b hb
      obtain ⟨u, hu, hux⟩ := anchor x ra hf
      obtain ⟨w, hw, hwy⟩ := anchor y rb (he ▸ hf)
      change (decode (R.lt t x).reg).fLab = (decode (R.lt t y).reg).fLab at he
      change (decode (R.lt t x).reg).aPort = (decode (R.lt t y).reg).aPort at hp'
      obtain rfl : u = w := R.hlab (by omega)
      rw [hp'] at hux
      rw [h.homes.1 x y (Or.inr (Or.inl ra)) (Or.inr (Or.inl rb)) (hux.symm.trans hwy)]
    · intro a ha b hb hj' he
      obtain ⟨x, hx, rfl⟩ := member a ha
      obtain ⟨y, hy, rfl⟩ := member b hb
      rw [h.jobs.1 x y hx hy hj' he]
    · intro a ha
      obtain ⟨x, hx, rfl⟩ := member a ha
      obtain ⟨hpx, hmx, hhx, hsx⟩ := hall x hx
      have jx := h.jobx x i hx hmx (Or.inr (Or.inr (Or.inr ⟨hsx, hnack x hx hsx hpx hhx⟩)))
        hhx.symm
      rw [← homei] at jx
      show (decode (R.lt t x).reg).job ≤ (probeOrder (R.G.degree (R.pos t i))
        (sh_revOf (R.G.rev (R.pos t i))) (decode (R.lt t i).reg)).length
      obtain ⟨jx1, jx2⟩ := jx
      by_cases hlt : (decode (R.lt t i).reg).ptr +
          (Finset.univ.filter (fun b => IsMember R t b ∧ R.lab b < R.lab x)).card <
          (probeOrder (R.G.degree (R.pos t i)) (sh_revOf (R.G.rev (R.pos t i)))
            (decode (R.lt t i).reg)).length
      · have := jx1 hlt; omega
      · have := jx2 (Nat.le_of_not_lt hlt); omega
  have hagree := TC.ack_agree R t j i hpos.symm hjmem hset hgrp (R.G.degree (R.pos t i))
    (sh_revOf (R.G.rev (R.pos t i))) g0.r.gsz hok
  have hXg : X = decideDfs (R.G.degree (R.pos t i)) (sh_revOf (R.G.rev (R.pos t i)))
      (viewOf (R.lt t i)) ((sh_osOf (coLights (R.pos t) (R.lt t) i)).filter
        (fun v => isMem v && v.r.mode == 0 && v.r.head == (viewOf (R.lt t i)).lab)) g0.r.gsz :=
    hX.symm.trans hagree.symm
  rw [← hXg]
  exact ⟨hk, hp⟩

open Classical in
theorem macroMove_dfs_vacPort {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) {t0 : ℕ} (hinit : InitState R t0)
    (hbasic : ∀ u, t0 ≤ u → ∀ i, (decode (R.lt u i).reg).kk = k ∧
      1 ≤ (R.lt u i).mem.data.val ∧ (R.lt u i).mem.data.val ≤ 3)
    (hgroup : ∀ u, t0 ≤ u → Barrier R u → ∃ G m, (Finset.univ.filter (fun i => IsMember R u i)).card = G ∧ m ≤ 2 ∧
        ∀ i j, IsMember R u i → IsMember R u j →
          (decode (R.lt u i).reg).gsz = G ∧ (decode (R.lt u i).reg).mode = m ∧
          (m = 0 → (decode (R.lt u i).reg).head = (decode (R.lt u j).reg).head) ∧
          (m ≠ 0 → (decode (R.lt u i).reg).carry = (decode (R.lt u j).reg).carry))
    (howner : ∀ u, t0 ≤ u →
      (Barrier R u → ∀ i, IsMember R u i → (decode (R.lt u i).reg).mode = 0 →
        ∃ o, R.lab o = (decode (R.lt u i).reg).head ∧ R.pos u o = R.pos u i ∧
          ((R.lt u o).mem.data.val = 1 ∨ IsMember R u o)) ∧
      (Barrier R u → ∀ i, IsMember R u i → (decode (R.lt u i).reg).mode ≠ 0 →
        ∃ o, R.pos u o = R.pos u i ∧ (R.lt u o).mem.data.val = 1))
    {t : ℕ} (ht : t0 ≤ t)
    (hprior : ∀ s, t0 ≤ s → s ≤ t → ∀ j, IsMember R s j →
      (decode (R.lt s j).reg).stage = 4 →
      (decode (R.lt s j).reg).dkind ≠ 6 ∧
      ((decode (R.lt s j).reg).dkind ∈ ({2, 3, 4, 5} : Finset ℕ) →
        ∃ hp : (decode (R.lt s j).reg).dport < D,
          (decode (R.lt s j).reg).dport < R.G.degree (R.pos s j) ∧
            R.G.nbr (R.pos s j) ⟨(decode (R.lt s j).reg).dport, hp⟩ ≠ R.pos s j))
    (i : Fin k) (hset : (R.lt t i).mem.data.val = 1) (g0 : View)
    (hg0 : ((sh_osOf (coLights (R.pos t) (R.lt t) i)).filter (fun v => isMem v && v.r.mode == 0 && v.r.head == (viewOf (R.lt t i)).lab)).head? = some g0)
    (hdecs : (((sh_osOf (coLights (R.pos t) (R.lt t) i)).filter (fun v => isMem v && v.r.mode == 0 && v.r.head == (viewOf (R.lt t i)).lab)).filter (fun v => v.r.stage == 4)).length = g0.r.gsz)
    (htick : (decode (R.lt t i).reg).tick ≠ g0.r.dtgt) (hg0st : g0.r.stage = 4)
    (hvac : (decideDfs (R.G.degree (R.pos t i)) (sh_revOf (R.G.rev (R.pos t i))) (viewOf (R.lt t i))
      ((sh_osOf (coLights (R.pos t) (R.lt t) i)).filter (fun v => isMem v && v.r.mode == 0 && v.r.head == (viewOf (R.lt t i)).lab)) g0.r.gsz).vac = true) :
    ∃ hp : (decideDfs (R.G.degree (R.pos t i)) (sh_revOf (R.G.rev (R.pos t i))) (viewOf (R.lt t i))
      ((sh_osOf (coLights (R.pos t) (R.lt t) i)).filter (fun v => isMem v && v.r.mode == 0 && v.r.head == (viewOf (R.lt t i)).lab)) g0.r.gsz).port < D,
      (decideDfs (R.G.degree (R.pos t i)) (sh_revOf (R.G.rev (R.pos t i))) (viewOf (R.lt t i))
      ((sh_osOf (coLights (R.pos t) (R.lt t) i)).filter (fun v => isMem v && v.r.mode == 0 && v.r.head == (viewOf (R.lt t i)).lab)) g0.r.gsz).port < R.G.degree (R.pos t i) ∧
        R.G.nbr (R.pos t i) ⟨(decideDfs (R.G.degree (R.pos t i)) (sh_revOf (R.G.rev (R.pos t i))) (viewOf (R.lt t i))
      ((sh_osOf (coLights (R.pos t) (R.lt t) i)).filter (fun v => isMem v && v.r.mode == 0 && v.r.head == (viewOf (R.lt t i)).lab)) g0.r.gsz).port, hp⟩ ≠ R.pos t i := by
  clear hbasic hgroup howner
  obtain ⟨j, hjv, hpos, hjmem⟩ := vacPort_member R t i g0 hg0
  have hjst : (decode (R.lt t j).reg).stage = 4 := by rw [← hg0st, ← hjv]; rfl
  obtain ⟨hk, hp⟩ := vacPort_agree R hroot hinit ht i hset g0 hg0 hdecs htick hg0st j hjv hpos hjmem
    (hprior t ht le_rfl j hjmem hjst).1
  have hin : (decode (R.lt t j).reg).dkind ∈ ({2, 3, 4, 5} : Finset ℕ) := by
    rw [hk]
    rcases vacPort_kind _ _ _ _ _ hvac with h | h <;> rw [h] <;> decide
  obtain ⟨hpD, hdeg, hne⟩ := (hprior t ht le_rfl j hjmem hjst).2 hin
  rw [hpos] at hdeg hne
  rw [← hp]
  exact ⟨hpD, hdeg, hne⟩

end MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run

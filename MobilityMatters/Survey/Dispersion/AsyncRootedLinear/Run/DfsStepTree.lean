module

public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.Barrier
public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.TraversalCertificate

@[expose] public section

/-!
# Runs of `rootedRule`: the parent records form a tree of fixed depths (hub task 3608 split)

After the start phase the root agent (label `0`, the minimum label, `stepInit`) is settled with
`par = 0`. An agent's `par` is written only in stage `RET` by the designated agent of a forward
decision (`par := o.lab + 1`, `o` the owner of the head, settled or a helper, i.e. settled
strictly earlier), while it is still unsettled (role `2`); after it settles (role `1`, `homeOnly`)
`par` is never written again (`withDec`, `clearScout`, `clearDec`, `homeOnly`, the `oreg` of
`decideDfs` keep it; roles `1`/`3` never return to `2`). Hence the depth of a label, fixed at the
round its agent settles, satisfies `ldep ℓ = ldep (par - 1) + 1` for every settled agent or helper
with `par > 0`, forever after.

| source | Lean name | status |
|---|---|---|
| [Pattanayak2025OptimalAsync] Alg. 2, 5 (the DFS tree `parent`), for `rootedRule` | `dfs_parDepth` | PROVED (from the traversal certificate `TC.cert_init`, `TC.cert_succ` of hub task 3722, sorry-free; it uses its clauses `BasicOk`, `OwnTree` I3, `DiscOk` and `RootOk`) |
| (helper) a settled agent or helper stays one and keeps `par` for one round | `pd_step` | PROVED (from `TC.Cert` at that round) |
| (helper) the chain of certificates `TC.cert_init`, `TC.cert_succ` from the first round without a fresh agent | `pdChain`, `pdChain_cert` | DEFINED / PROVED |
| (helper) depth along a parent map that decreases a stamp; depth of a label | `ptDepth`, `ptDepth_some`, `ptDepth_none`, `labDepth`, `labDepth_lab` | DEFINED / PROVED |

Proof: `par` of a settled agent or helper is frozen (`pd_step`, from `TC.ds_step`, the root fact
`TC.ds_root` and distinct labels), and so is its discovery stamp (`TC.nextDisc`). The parent named
by `par` is a settled agent or helper (`OwnTree` I3) of strictly smaller stamp (`DiscOk`), so the
depth is defined by well-founded recursion on the frozen stamps; the root has `par = 0`.

Model: fair SSYNC atomic LCM (finding A1), co-located lights only.
-/

namespace MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run

open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.Dispersion.AsyncLinearTimeSpec
open MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Rule

/-- Depth along a parent map `pa` that strictly decreases the stamp `δ`. -/
noncomputable def ptDepth {k : ℕ} (δ : Fin k → ℕ) (pa : Fin k → Option (Fin k))
    (h : ∀ c a, pa c = some a → δ a < δ c) (c : Fin k) : ℕ :=
  match hc : pa c with
  | none => 0
  | some a => ptDepth δ pa h a + 1
termination_by δ c
decreasing_by exact h _ _ hc

/-- Unfolding along a parent edge: if the parent record of `c` names `a`, then the depth of `c` is one more than the depth of `a`. -/
theorem ptDepth_some {k : ℕ} (δ : Fin k → ℕ) (pa : Fin k → Option (Fin k))
    (h : ∀ c a, pa c = some a → δ a < δ c) {c a : Fin k} (hc : pa c = some a) :
    ptDepth δ pa h c = ptDepth δ pa h a + 1 := by
  rw [ptDepth]
  split <;> simp_all

/-- A node with no parent record has depth `0`. -/
theorem ptDepth_none {k : ℕ} (δ : Fin k → ℕ) (pa : Fin k → Option (Fin k))
    (h : ∀ c a, pa c = some a → δ a < δ c) {c : Fin k} (hc : pa c = none) :
    ptDepth δ pa h c = 0 := by
  rw [ptDepth]
  split <;> simp_all

open Classical in
/-- The depth of a label: the depth of its agent, `0` for a label of no agent. -/
noncomputable def labDepth {k : ℕ} (lab : Fin k → ℕ) (f : Fin k → ℕ) (ℓ : ℕ) : ℕ :=
  if H : ∃ c, lab c = ℓ then f H.choose else 0

/-- For an injective labelling, the depth of the label of agent `c` is the depth of `c`. -/
theorem labDepth_lab {k : ℕ} {lab : Fin k → ℕ} (hl : Function.Injective lab) (f : Fin k → ℕ)
    (c : Fin k) : labDepth lab f (lab c) = f c := by
  have H : ∃ c', lab c' = lab c := ⟨c, rfl⟩
  rw [labDepth, dite_eq_left H, hl H.choose_spec]

/-- **One round**: a settled agent or helper stays one and keeps its parent record. -/
theorem pd_step {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    {t1 t : ℕ} (hinit : InitState R t1) (ht : t1 ≤ t) {home : Fin k → Fin n} {disc : Fin k → ℕ}
    (h : TC.Cert R t home disc) (c : Fin k) (hc : (R.lt t c).mem.data.val ≠ 2) :
    (R.lt (t + 1) c).mem.data.val ≠ 2 ∧
      (decode (R.lt (t + 1) c).reg).par = (decode (R.lt t c).reg).par := by
  obtain ⟨hkk, hne, -, -⟩ := h.basic
  have hroot0 := TC.ds_root R hinit t ht
  have h13 : (viewOf (R.lt t c)).role = 1 ∨ (viewOf (R.lt t c)).role = 3 := by
    have h0 := hne c
    have hlt : (R.lt t c).mem.data.val < 4 := (R.lt t c).mem.data.isLt
    show (R.lt t c).mem.data.val = 1 ∨ (R.lt t c).mem.data.val = 3
    omega
  by_cases ha : c ∈ R.act t
  · have e := (R.hact t c ha).2
    have hrole : 1 ≤ (viewOf (R.lt t c)).role ∧ (viewOf (R.lt t c)).role ≤ 3 := by omega
    have hlabi : (viewOf (R.lt t c)).lab = R.lab c := by
      simp [viewOf, ARun.label_eq R t c]
    have hro : (step (R.G.degree (R.pos t c)) (sh_revOf (R.G.rev (R.pos t c)))
        (viewOf (R.lt t c)) (sh_osOf (coLights (R.pos t) (R.lt t) c))).role = 1 ∨
        (step (R.G.degree (R.pos t c)) (sh_revOf (R.G.rev (R.pos t c)))
        (viewOf (R.lt t c)) (sh_osOf (coLights (R.pos t) (R.lt t) c))).role = 3 := by
      rcases h13 with h1 | h3
      · simp only [step, h1]; exact TC.bs_stepSettled_role _ _ _ _
      · simp only [step, h3]
        rcases TC.bs_stepMember_role (R.G.degree (R.pos t c)) (sh_revOf (R.G.rev (R.pos t c)))
          (viewOf (R.lt t c)) (sh_osOf (coLights (R.pos t) (R.lt t) c)) with h' | h'
        · exact Or.inl h'
        · exact Or.inr (h'.trans h3)
    have hDs := TC.ds_step (R.G.degree (R.pos t c)) (sh_revOf (R.G.rev (R.pos t c)))
      (viewOf (R.lt t c)) (sh_osOf (coLights (R.pos t) (R.lt t) c)) hrole.1 hrole.2
    have hreg := sh_rule_reg (deg := R.G.degree (R.pos t c)) (R.G.rev (R.pos t c)) (R.lt t c)
      (coLights (R.pos t) (R.lt t) c)
    have hmem := sh_rule_role (deg := R.G.degree (R.pos t c)) (R.G.rev (R.pos t c)) (R.lt t c)
      (coLights (R.pos t) (R.lt t) c)
    have hteam : teamSize (viewOf (R.lt t c)) (sh_osOf (coLights (R.pos t) (R.lt t) c)) = k := by
      have hn0 : ((viewOf (R.lt t c)).role == 0) = false := by
        simp only [beq_eq_false_iff_ne]; omega
      simp only [teamSize, hn0, Bool.false_eq_true, ↓reduceIte]
      exact hkk c
    rw [hteam] at hreg
    generalize step (R.G.degree (R.pos t c)) (sh_revOf (R.G.rev (R.pos t c)))
      (viewOf (R.lt t c)) (sh_osOf (coLights (R.pos t) (R.lt t) c)) = out at hDs hro hreg hmem
    have hdec : decode (R.lt (t + 1) c).reg = finish D k out.reg := by
      rw [e, sh_relabel_reg, hreg, decode_encode]
    have hrol : (R.lt (t + 1) c).mem.data.val = out.role := by
      rw [e, sh_relabel_mem, hmem]
      exact TC.bs_roleFin (by show out.role < 4; omega)
    have hpar' : (decode (R.lt (t + 1) c).reg).par = min out.reg.par (k + D + 8) := by
      rw [hdec]; simp [finish, TC.ds_clamp_par]
    have htr : TC.dsTree (viewOf (R.lt t c)).lab out.role out.reg := by
      rcases hro with h' | h'
      · exact Or.inl h'
      · exact Or.inr (Or.inl h')
    refine ⟨by rw [hrol]; omega, ?_⟩
    rcases hDs htr with ⟨-, hp⟩ | ⟨hm, -, -, -, h3lab⟩
    · have hparB : (decode (R.lt t c).reg).par ≤ k + D + 8 := by
        have := sh_run_selfOk R t c (decode (R.lt t c).reg).par (by simp [Reg.toList])
        rw [hkk c] at this; exact this
      rw [hpar', hp]; exact min_eq_left hparB
    · exfalso
      rcases h13 with h1 | h3
      · rcases hm with hm | hm <;> omega
      · rcases h3lab h3 with h0 | ⟨v, hv, _, hvl⟩
        · have := (hroot0 c (by rw [← hlabi]; exact h0)).1
          have h3' : (R.lt t c).mem.data.val = 3 := h3
          omega
        · exact TC.bs_os_lab R t c v hv hvl
  · have e := (R.hidle t c ha).2
    rw [e]; exact ⟨hc, rfl⟩

/-- The homes and stamps of the traversal certificate, round by round from `t1`. -/
noncomputable def pdChain {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t1 : ℕ) :
    ℕ → (Fin k → Fin n) × (Fin k → ℕ)
  | 0 => (fun i => R.pos t1 i, fun _ => 0)
  | m + 1 => (TC.nextHome R (t1 + m + 1) (pdChain R t1 m).1,
      TC.nextDisc R (t1 + m) (pdChain R t1 m).2)

/-- The homes and stamps built by `pdChain` form a traversal certificate `TC.Cert` in every round from `t1` on, starting from `TC.cert_init` and advancing by `TC.cert_succ`. -/
theorem pdChain_cert {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) {t1 : ℕ} (hpre : ∀ s ≤ t1, Inv R s)
    (hinit : InitState R t1) :
    ∀ m, TC.Cert R (t1 + m) (pdChain R t1 m).1 (pdChain R t1 m).2
  | 0 => TC.cert_init R hroot hpre hinit
  | m + 1 => TC.cert_succ R hroot hinit (Nat.le_add_right t1 m) (pdChain_cert R hroot hpre hinit m)

open Classical in
/-- The frozen stamp of an agent: its stamp at some round where it is not unsettled. -/
noncomputable def pdDelta {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t1 : ℕ)
    (c : Fin k) : ℕ :=
  if H : ∃ m, (R.lt (t1 + m) c).mem.data.val ≠ 2 then (pdChain R t1 H.choose).2 c else 0

open Classical in
/-- The parent agent named by the frozen `par` record. -/
noncomputable def pdPa {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t1 : ℕ)
    (c : Fin k) : Option (Fin k) :=
  if H : ∃ a m, (R.lt (t1 + m) c).mem.data.val ≠ 2 ∧ 0 < (decode (R.lt (t1 + m) c).reg).par ∧
      R.lab a + 1 = (decode (R.lt (t1 + m) c).reg).par then some H.choose else none

/-- **Depths of the DFS tree**: a ghost depth of labels, `0` at the root label `0`, one more than
the parent's for every agent that is not unsettled and has a parent record. -/
theorem dfs_parDepth {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) {t0 : ℕ} (hinit : InitState R t0) :
    ∃ ldep : ℕ → ℕ, ldep 0 = 0 ∧ ∀ t, t0 ≤ t → ∀ o, (R.lt t o).mem.data.val ≠ 2 →
      0 < (decode (R.lt t o).reg).par →
      ldep (R.lab o) = ldep ((decode (R.lt t o).reg).par - 1) + 1 := by
  classical
  -- the first round without a fresh agent, `t1 ≤ t0`
  have hw : ∀ i, (R.lt t0 i).mem.data.val ≠ 0 := by
    intro i h0
    have hr := congrArg View.role (hinit.2 i)
    have hv : (viewOf (R.lt t0 i)).role = (R.lt t0 i).mem.data.val := rfl
    rw [hv, h0] at hr
    split_ifs at hr
  have hex : ∃ t, ∀ i, (R.lt t i).mem.data.val ≠ 0 := ⟨t0, hw⟩
  have hbefore : ∀ s < Nat.find hex, ∃ j, (R.lt s j).mem.data.val = 0 := by
    intro s hs
    have := Nat.find_min hex hs
    push Not at this
    exact this
  have hpre0 : ∀ s ≤ Nat.find hex, Inv R s := fun s hs =>
    (inv_run R hroot s (fun u hu => hbefore u (by omega))).1
  have hinit0 : InitState R (Nat.find hex) := by
    refine ⟨(hpre0 _ le_rfl).1, fun i => ?_⟩
    rcases (hpre0 _ le_rfl).2 i with h | h
    · exact absurd (congrArg View.role h) (Nat.find_spec hex i)
    · rw [h]; rfl
  obtain ⟨t1, hpre, hinit1, ht10⟩ : ∃ t1, (∀ s ≤ t1, Inv R s) ∧ InitState R t1 ∧ t1 ≤ t0 :=
    ⟨Nat.find hex, hpre0, hinit0, Nat.find_min' hex hw⟩
  clear hbefore hpre0 hinit0
  have hC := pdChain_cert R hroot hpre hinit1
  have hnz : ∀ m c, (R.lt (t1 + m) c).mem.data.val ≠ 2 → TC.TreeAg R (t1 + m) c := by
    intro m c hc
    have h0 := (hC m).basic.2.1 c
    have hlt : (R.lt (t1 + m) c).mem.data.val < 4 := (R.lt (t1 + m) c).mem.data.isLt
    rcases (by omega : (R.lt (t1 + m) c).mem.data.val = 1 ∨ (R.lt (t1 + m) c).mem.data.val = 3)
      with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  -- settled agents and helpers stay so, with frozen `par` and stamp
  have hpers : ∀ c m, (R.lt (t1 + m) c).mem.data.val ≠ 2 → ∀ j,
      (R.lt (t1 + (m + j)) c).mem.data.val ≠ 2 ∧
      (decode (R.lt (t1 + (m + j)) c).reg).par = (decode (R.lt (t1 + m) c).reg).par ∧
      (pdChain R t1 (m + j)).2 c = (pdChain R t1 m).2 c := by
    intro c m hc j
    induction j with
    | zero => exact ⟨hc, rfl, rfl⟩
    | succ j ih =>
      obtain ⟨h2, hp, hd⟩ := ih
      have hs := pd_step R hinit1 (Nat.le_add_right t1 (m + j)) (hC (m + j)) c h2
      have hk : (pdChain R t1 (m + j + 1)).2 c = (pdChain R t1 (m + j)).2 c := by
        show TC.nextDisc R (t1 + (m + j)) (pdChain R t1 (m + j)).2 c = _
        simp only [TC.nextDisc, hnz (m + j) c h2, ite_true]
      exact ⟨hs.1, hs.2.trans hp, hk.trans hd⟩
  have hlater : ∀ c m m', m ≤ m' → (R.lt (t1 + m) c).mem.data.val ≠ 2 →
      (R.lt (t1 + m') c).mem.data.val ≠ 2 := by
    intro c m m' h hm
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
    exact (hpers c m hm j).1
  have hsame : ∀ c m m', (R.lt (t1 + m) c).mem.data.val ≠ 2 →
      (R.lt (t1 + m') c).mem.data.val ≠ 2 →
      (decode (R.lt (t1 + m') c).reg).par = (decode (R.lt (t1 + m) c).reg).par ∧
      (pdChain R t1 m').2 c = (pdChain R t1 m).2 c := by
    intro c m m' hm hm'
    rcases le_total m m' with h | h
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
      exact ⟨(hpers c m hm j).2.1, (hpers c m hm j).2.2⟩
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
      exact ⟨(hpers c m' hm' j).2.1.symm, (hpers c m' hm' j).2.2.symm⟩
  -- the parent of an agent has a smaller frozen stamp
  have hpa : ∀ c a, pdPa R t1 c = some a → pdDelta R t1 a < pdDelta R t1 c := by
    intro c a hca
    rw [pdPa] at hca
    split_ifs at hca with H
    have hca' := Option.some.inj hca
    have hs := H.choose_spec
    rw [hca'] at hs
    obtain ⟨m, hm2, hpos, hl⟩ := hs
    have Hc : ∃ m, (R.lt (t1 + m) c).mem.data.val ≠ 2 := ⟨m, hm2⟩
    have hmc := Hc.choose_spec
    have hcT : (R.lt (t1 + max m Hc.choose) c).mem.data.val ≠ 2 :=
      hlater c m _ (le_max_left _ _) hm2
    have hp1 := (hsame c m _ hm2 hcT).1
    have hd1 := (hsame c _ _ hmc hcT).2
    have hposT : 0 < (decode (R.lt (t1 + max m Hc.choose) c).reg).par := by omega
    obtain ⟨a', hal', hlt'⟩ := (hC (max m Hc.choose)).disc.2 c (hnz _ c hcT) hposT
    obtain ⟨a'', hal'', hrole'', -⟩ := (hC (max m Hc.choose)).tree.2.2.1 c (hnz _ c hcT) hposT
    have e1 : a' = a := R.hlab (by omega)
    have e2 : a'' = a := R.hlab (by omega)
    rw [e1] at hlt'
    rw [e2] at hrole''
    have haT : (R.lt (t1 + max m Hc.choose) a).mem.data.val ≠ 2 := by omega
    have Ha : ∃ m, (R.lt (t1 + m) a).mem.data.val ≠ 2 := ⟨_, haT⟩
    have hd2 := (hsame a _ _ Ha.choose_spec haT).2
    rw [pdDelta, pdDelta, dite_eq_left Ha, dite_eq_left Hc, ← hd2, ← hd1]
    exact hlt'
  have hA : ∀ m c, (R.lt (t1 + m) c).mem.data.val ≠ 2 → 0 < (decode (R.lt (t1 + m) c).reg).par →
      ∃ a, pdPa R t1 c = some a ∧ R.lab a + 1 = (decode (R.lt (t1 + m) c).reg).par := by
    intro m c hc hpos
    obtain ⟨a, hal, -, -⟩ := (hC m).tree.2.2.1 c (hnz m c hc) hpos
    have H : ∃ a m, (R.lt (t1 + m) c).mem.data.val ≠ 2 ∧
        0 < (decode (R.lt (t1 + m) c).reg).par ∧
        R.lab a + 1 = (decode (R.lt (t1 + m) c).reg).par := ⟨a, m, hc, hpos, hal⟩
    refine ⟨H.choose, by rw [pdPa, dite_eq_left H], ?_⟩
    obtain ⟨m', hm', -, hl'⟩ := H.choose_spec
    rw [hl']
    exact (hsame c m m' hc hm').1
  have hB : ∀ z, R.lab z = 0 → pdPa R t1 z = none := by
    intro z hz
    rw [pdPa, dite_eq_right]
    rintro ⟨a, m, -, hpos, -⟩
    have := (TC.ds_root R hinit1 (t1 + m) (by omega) z hz).2
    omega
  refine ⟨labDepth R.lab (ptDepth (pdDelta R t1) (pdPa R t1) hpa), ?_, ?_⟩
  · unfold labDepth
    split_ifs with H
    · exact ptDepth_none _ _ hpa (hB _ H.choose_spec)
    · rfl
  · intro t ht o ho hpos
    obtain ⟨m, rfl⟩ : ∃ m, t = t1 + m := ⟨t - t1, by omega⟩
    obtain ⟨a, hpa_o, hal⟩ := hA m o ho hpos
    rw [labDepth_lab R.hlab, ptDepth_some _ _ hpa hpa_o, ← hal, Nat.add_sub_cancel,
      labDepth_lab R.hlab]

end MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run

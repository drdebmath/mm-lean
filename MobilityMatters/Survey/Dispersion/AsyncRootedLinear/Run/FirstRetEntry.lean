module

public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.TraversalCertificate

@[expose] public section

/-!
# Runs of `rootedRule`: the first Retrace entry along the certificate (hub task 4004 split)

Consumed by `TC.first_ret` (`Run/ChildOrd.lean`, #4004), which supplies the ghost homes `H` and
stamps `Dc` of the certificate (`TC.coSeq`), the largest stamp of a designated forward member (clause 6
of `TC.ChildOrd`) and `TC.DesR`.

| source | Lean name | status |
|---|---|---|
| [Pattanayak2025OptimalAsync] Alg. 5/6, Thm 2 p. 19: the first Retrace entry | `TC.first_ret_J` | PROVED (from the hypotheses the consumer supplies: certificate, stamps, largest stamp of a designated forward member) |
| no barrier with all members in Retrace mode on `[t0, u0]` | `FR.norb` | PROVED |
| no Retrace decision before the first entry | `FR.nodec`, `FR.noret_succ` | PROVED |
| the phase invariant after a forward record with `dmode = 1` (start, one round) | `FR.trig`, `FR.case1` | PROVED |

Proof: induction on `[t0, u0 + 1]` of `FR.NR` (Retrace-mode members are in stage `0`) and of the phase
invariant `FR.P` (members probing, holding the forward record towards Retrace that designates `M`,
or in mode `1` at the home of `M`; `M` settled or designated with the largest stamp). The hypothesis
`hDR` is not needed.

Model: fair SSYNC atomic LCM (finding A1), co-located lights only.
-/

namespace MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run

open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.Dispersion.AsyncLinearTimeSpec
open MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Rule

/-! ## Helpers: classes of members during the phase -/

/-- A DFS-mode member in stages `1`-`3` (still probing or deciding). -/
abbrev FR.A {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ) (j : Fin k) :
    Prop :=
  (decode (R.lt t j).reg).mode = 0 ∧ (decode (R.lt t j).reg).stage ≠ 0 ∧
    (decode (R.lt t j).reg).stage ≠ 4

/-- A DFS-mode member holding a record that switches to Retrace (`dmode ≠ 0`). -/
abbrev FR.B {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ) (j : Fin k) :
    Prop :=
  (decode (R.lt t j).reg).mode = 0 ∧ (decode (R.lt t j).reg).stage = 4 ∧
    (decode (R.lt t j).reg).dmode ≠ 0

/-- A member in Retrace mode `1`, in stage `0`, at the home of the tree agent `M`. -/
abbrev FR.C {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ)
    (Hs : Fin k → Fin n) (M j : Fin k) : Prop :=
  (decode (R.lt t j).reg).mode = 1 ∧ (decode (R.lt t j).reg).stage = 0 ∧ TC.TreeAg R t M ∧
    R.pos t j = Hs M

/-- The phase has started: a member in Retrace mode or holding a record towards it. -/
abbrev FR.Ph {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ) : Prop :=
  ∃ j, IsMember R t j ∧ ((decode (R.lt t j).reg).mode ≠ 0 ∨ FR.B R t j)

/-- The phase invariant with designee `M`. -/
abbrev FR.P {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ)
    (Hs : Fin k → Fin n) (Ds : Fin k → ℕ) (M : Fin k) : Prop :=
  (∀ j, IsMember R t j → FR.A R t j ∨
      (FR.B R t j ∧ (decode (R.lt t j).reg).dnew = R.lab M + 1) ∨ FR.C R t Hs M j) ∧
  ((∃ j, IsMember R t j ∧ FR.C R t Hs M j) → ∀ j, IsMember R t j → ¬ FR.A R t j) ∧
  (TC.TreeAg R t M → ((R.lt t M).mem.data.val = 1 ∨ TC.DesigF R t M) ∧
    ∀ c, TC.TreeAg R t c → Ds c ≤ Ds M)

/-- No Retrace record: a member in Retrace mode is in stage `0`. -/
abbrev FR.NR {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ) : Prop :=
  ∀ j, IsMember R t j → (decode (R.lt t j).reg).mode ≠ 0 → (decode (R.lt t j).reg).stage = 0

/-- No barrier with every member in Retrace mode. -/
abbrev FR.NB {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ) : Prop :=
  ¬ (Barrier R t ∧ ∀ i, IsMember R t i → (decode (R.lt t i).reg).mode ≠ 0)

/-! ## Small facts -/

theorem FR.role {n D k : ℕ} {R : ARun rootedDs rootedRule rootedInit n D k} {t : ℕ}
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) (x : Fin k) :
    (R.lt t x).mem.data.val = 1 ∨ IsMember R t x := by
  have h0 := h.basic.2.1 x
  have hlt : (R.lt t x).mem.data.val < 4 := (R.lt t x).mem.data.isLt
  unfold IsMember; omega

theorem FR.memr {n D k : ℕ} {R : ARun rootedDs rootedRule rootedInit n D k} {t t' : ℕ}
    {x : Fin k} (hro : (R.lt t' x).mem.data.val = (R.lt t x).mem.data.val)
    (hx : IsMember R t x) : IsMember R t' x := by
  unfold IsMember at hx ⊢; rw [hro]; exact hx

theorem FR.dr {r r' : Reg} (e : decRec r = decRec r') :
    r.dkind = r'.dkind ∧ r.dnew = r'.dnew ∧ r.dmode = r'.dmode := by
  simp only [decRec, List.cons.injEq] at e
  exact ⟨e.1, e.2.2.1, e.2.2.2.2.2.2.1⟩

theorem FR.dw {r r' : Reg} {d : Dec} {B : ℕ}
    (e : decRec r' = (decRec (withDec r d)).map (fun x => min x B)) :
    r'.dkind = min d.kind B ∧ r'.dnew = min d.new B := by
  simp only [decRec, withDec, List.map_cons, List.map_nil, List.cons.injEq] at e
  exact ⟨e.1, e.2.2.1⟩

/-- A forward decision with an unsettled member among `ms` designates an unsettled member. -/
theorem FR.dd_new2 (deg : ℕ) (revN : ℕ → ℕ) (o : View) (ms : List View) (G : ℕ)
    (hk : (decideDfs deg revN o ms G).kind = 2) (hex : ∃ v ∈ ms, v.role = 2) :
    ∃ v ∈ ms, v.role = 2 ∧ (decideDfs deg revN o ms G).new = v.lab + 1 := by
  generalize hd : decideDfs deg revN o ms G = d at hk ⊢
  have e : d.kind = 2 → d.new = (((ms.filter (fun m : View => m.role == 2)).map (·.lab)).foldl min
        ((ms.filter (fun m : View => m.role == 2)).headD ⟨0, 0, {}⟩).lab) + 1 := by
    rw [← hd]
    unfold decideDfs
    dsimp only
    split_ifs <;> (try split) <;> (try split_ifs) <;> first | (intro _; rfl) | (intro hk; simp at hk)
  rw [e hk]
  obtain ⟨w, hw, hw2⟩ := hex
  have hwU : w ∈ ms.filter (fun m : View => m.role == 2) :=
    List.mem_filter.mpr ⟨hw, by simp [hw2]⟩
  generalize hU : ms.filter (fun m : View => m.role == 2) = U at hwU
  have hmem : ∀ v ∈ U, v ∈ ms ∧ v.role = 2 := by
    intro v hv; rw [← hU, List.mem_filter, beq_iff_eq] at hv; exact hv
  rcases U with _ | ⟨u, us⟩
  · simp at hwU
  · simp only [List.headD_cons, List.map_cons, List.foldl_cons, min_self]
    rcases TC.foldl_min_mem (us.map (·.lab)) u.lab with h | h
    · rw [h]; exact ⟨u, (hmem u (by simp)).1, (hmem u (by simp)).2, rfl⟩
    · obtain ⟨v, hv, hv'⟩ := List.mem_map.mp h
      exact ⟨v, (hmem v (by simp [hv])).1, (hmem v (by simp [hv])).2, by rw [hv']⟩

theorem FR.dw2 {r r' : Reg} {deg : ℕ} {revN : ℕ → ℕ} {o : View} {ms : List View} {G B : ℕ}
    (hB : 8 ≤ B)
    (e : decRec r' = (decRec (withDec r (decideDfs deg revN o ms G))).map (fun x => min x B))
    (hk : r'.dkind = 2) (hex : ∃ v ∈ ms, v.role = 2) :
    ∃ v ∈ ms, v.role = 2 ∧ r'.dnew = min (v.lab + 1) B := by
  obtain ⟨ek, en⟩ := FR.dw e
  have hdk : (decideDfs deg revN o ms G).kind = 2 := by omega
  obtain ⟨v, hv, hv2, hvn⟩ := FR.dd_new2 deg revN o ms G hdk hex
  exact ⟨v, hv, hv2, by rw [en, hvn]⟩

theorem FR.ms_mem {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ)
    {w y : Fin k} (hy : IsMember R t y) (hp : R.pos t y = R.pos t w) :
    viewOf (R.lt t y) ∈ TC.msAt R t w := by
  unfold TC.msAt
  refine List.mem_filter.mpr ⟨?_, (TC.isMem_viewOf _).mpr hy⟩
  by_cases hyw : y = w
  · subst hyw; exact List.mem_cons_self
  · exact List.mem_cons_of_mem _ (TC.mh_mem_os R t hyw hp)

theorem FR.ms_inv {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ)
    (w : Fin k) (v : View) (hv : v ∈ TC.msAt R t w) :
    ∃ a, R.pos t a = R.pos t w ∧ v = viewOf (R.lt t a) := by
  unfold TC.msAt at hv
  rcases List.mem_cons.mp (List.mem_of_mem_filter hv) with rfl | hv'
  · exact ⟨w, rfl, rfl⟩
  · obtain ⟨a, -, hpa, rfl⟩ := TC.tk_os_mem R t w v hv'
    exact ⟨a, hpa, rfl⟩

theorem FR.labOf {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ)
    (a : Fin k) : (viewOf (R.lt t a)).lab = R.lab a := by
  simp [viewOf, ARun.label_eq R t a]

/-- A member in stage `DEC` whose record is not acknowledged keeps it for one round. -/
theorem FR.keep4 {n D k : ℕ} {R : ARun rootedDs rootedRule rootedInit n D k} {s : ℕ}
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R s home disc) (x : Fin k)
    (hx : IsMember R s x) (h4 : (decode (R.lt s x).reg).stage = 4)
    (hm0 : (decode (R.lt s x).reg).mode = 0)
    (hna : (decode (R.lt s x).reg).dkind ≠ 6 → ¬ TC.Acked R s x) :
    IsMember R (s + 1) x ∧ (decode (R.lt (s + 1) x).reg).mode = (decode (R.lt s x).reg).mode ∧
      (decode (R.lt (s + 1) x).reg).stage = 4 ∧
      decRec (decode (R.lt (s + 1) x).reg) = decRec (decode (R.lt s x).reg) := by
  rcases TC.gc_run R h x hx with ⟨hro, -, hmo, -, -, hs4, hrec, -⟩ | ⟨-, hk6, hown, -⟩ |
    ⟨hS, -⟩ | ⟨hS, -⟩
  · exact ⟨FR.memr hro hx, hmo, hs4.mpr h4, hrec h4⟩
  · exact absurd (hown hm0) (hna hk6)
  · omega
  · omega

/-- A member of a record towards Retrace holds a DFS forward record with `dmode = 1`. -/
theorem FR.bdr {n D k : ℕ} {R : ARun rootedDs rootedRule rootedInit n D k} {s : ℕ}
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R s home disc) (b : Fin k)
    (hb : IsMember R s b) (hB : FR.B R s b) :
    TC.DfsRec R s b ∧ (decode (R.lt s b).reg).dkind = 2 ∧ (decode (R.lt s b).reg).dmode = 1 := by
  obtain ⟨h0, h4, hd⟩ := hB
  have h5 := h.shape.2.2.2.2.1 b hb h4 h0
  have hk2 : (decode (R.lt s b).reg).dkind = 2 := by
    by_contra hc; exact hd (h5.2.2 hc)
  exact ⟨⟨hb, h4, h0, Or.inr (Or.inl hk2)⟩, hk2, by omega⟩

/-! ## No Retrace decision before the first Retrace entry -/

open Classical in
/-- **No Retrace decision**: a Retrace-mode member in stage `0` does not find its whole group in
stages `0`/`4` at its node, unless the group is at a barrier with all members in Retrace mode. -/
theorem FR.nodec {n D k : ℕ} {R : ARun rootedDs rootedRule rootedInit n D k} {s : ℕ}
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R s home disc)
    (hnr : FR.NR R s) (hnb : FR.NB R s)
    (i : Fin k) (hi : IsMember R s i) (h0 : (decode (R.lt s i).reg).stage = 0)
    (hm : (decode (R.lt s i).reg).mode ≠ 0) (a : Fin k) (hpa : R.pos s a = R.pos s i)
    (ha1 : (R.lt s a).mem.data.val = 1)
    (hcnt : (Finset.univ.filter (fun j => R.pos s j = R.pos s i ∧ IsMember R s j ∧
        ((decode (R.lt s j).reg).stage = 0 ∨ (decode (R.lt s j).reg).stage = 4))).card =
      (decode (R.lt s i).reg).gsz) : False := by
  by_cases hex : ∃ g, IsMember R s g ∧ (decode (R.lt s g).reg).stage = 4
  · obtain ⟨g, hg, hg4⟩ := hex
    have hg0 : (decode (R.lt s g).reg).mode = 0 := by
      by_contra hc; have := hnr g hg hc; omega
    have hk := (h.deck g hg hg4).1 hg0
    have hk6 : (decode (R.lt s g).reg).dkind ≠ 6 := by
      intro e
      have := (h.stop g hg hg4 hg0 e i hi).1
      omega
    have hdr : TC.DfsRec R s g := ⟨hg, hg4, hg0, by omega⟩
    have hA : TC.Acked R s g := by
      intro o _ hlo _
      exact h.sync.2 g o hg hg4 hg0 (by omega) ⟨i, hi, by omega, by omega⟩ hlo
    obtain ⟨-, hgsz, hmd, -, -⟩ := h.dsync.2 g hdr hA i hi (by omega)
    have hk2 : (decode (R.lt s g).reg).dkind = 2 := by
      by_contra hc
      have := (h.shape.2.2.2.2.1 g hg hg4 hg0).2.2 hc
      omega
    have hpos4 := (h.dpos g hdr).1
    have hposN := (h.dpos g hdr).2 hA
    have htgt := h.tgt g hg hg4 (Or.inl hk2)
    have hpi : R.pos s i = TC.mvP R.G (R.pos s g) (decode (R.lt s g).reg).dport := by
      have := (hposN i hi (by omega)).1
      split_ifs at this with hk1
      · omega
      · exact this
    by_cases hdes : (decode (R.lt s g).reg).dnew = R.lab g + 1
    · have hDF : TC.DesigF R s g := ⟨hg, hg4, hk2, hdes⟩
      have hPd : TC.Pending R s g := ⟨hg, hg4, hdes, Or.inl hk2⟩
      have hhg := h.tree.2.1 g hPd
      have hha := h.tree.1 a ha1
      have := h.homes.1 a g (Or.inl ha1) (Or.inr (Or.inr hDF)) (by rw [← hha, hpa, hpi, hhg])
      subst this
      rcases hg with e | e <;> omega
    · have hcnt2 := (h.count g hdr).1 hA
      have hsub : (Finset.univ.filter (fun j => R.pos s j = R.pos s i ∧ IsMember R s j ∧
          ((decode (R.lt s j).reg).stage = 0 ∨ (decode (R.lt s j).reg).stage = 4))) ⊆
          Finset.univ.filter (fun j => IsMember R s j ∧ (decode (R.lt s j).reg).stage ≠ 4) := by
        intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        refine ⟨hj.2.1, fun e => ?_⟩
        have := hpos4 j hj.2.1 e
        exact htgt (by rw [← hpi, ← hj.1, this])
      have hgin : g ∈ Finset.univ.filter (fun j => IsMember R s j ∧
          (decode (R.lt s j).reg).stage = 4 ∧ (decode (R.lt s j).reg).dnew ≠ R.lab j + 1) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hg, hg4, hdes⟩
      have hpos1 := Finset.card_pos.mpr ⟨g, hgin⟩
      have hle := Finset.card_le_card hsub
      omega
  · have hex' : ∀ g, IsMember R s g → (decode (R.lt s g).reg).stage ≠ 4 :=
      fun g hg h4 => hex ⟨g, hg, h4⟩
    have hall := h.group.2.2.2 hex' i hi
    have hsub : (Finset.univ.filter (fun j => R.pos s j = R.pos s i ∧ IsMember R s j ∧
        ((decode (R.lt s j).reg).stage = 0 ∨ (decode (R.lt s j).reg).stage = 4))) ⊆
        Finset.univ.filter (fun j => IsMember R s j) := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      exact hj.2.1
    have heq := Finset.eq_of_subset_of_card_le hsub (by omega)
    have hin : ∀ j, IsMember R s j → R.pos s j = R.pos s i ∧ (decode (R.lt s j).reg).stage = 0 := by
      intro j hj
      have hj' : j ∈ Finset.univ.filter (fun j => IsMember R s j) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hj
      rw [← heq] at hj'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj'
      exact ⟨hj'.1, hj'.2.2.resolve_right (hex' j hj)⟩
    apply hnb
    refine ⟨⟨⟨i, hi⟩, fun x y hx hy => ⟨(hin x hx).1.trans (hin y hy).1.symm, (hin x hx).2⟩⟩,
      fun x hx => ?_⟩
    have := (h.group.1 x i hx hi (hex' x hx) (hex' i hi)).2.1
    rw [this]; exact hm

/-- `FR.NR` after one round. -/
theorem FR.noret_succ {n D k : ℕ} {R : ARun rootedDs rootedRule rootedInit n D k} {s : ℕ}
    {home home' : Fin k → Fin n} {disc disc' : Fin k → ℕ} (h : TC.Cert R s home disc)
    (h' : TC.Cert R (s + 1) home' disc') (hnr : FR.NR R s) (hnb : FR.NB R s) :
    FR.NR R (s + 1) := by
  intro x hx hm
  rcases h'.shape.2.2.2.2.2.1 x hx hm with e | e
  · exact e
  · exfalso
    rcases FR.role h x with hx1 | hxs
    · obtain ⟨-, hr⟩ := TC.gc_srun R h x hx1
      rcases hr with hr1 | ⟨-, -, hm0, -⟩
      · rcases hx with e' | e' <;> omega
      · exact hm hm0
    · rcases TC.gc_run R h x hxs with ⟨-, -, hmo, -, -, hs4, -⟩ | ⟨-, -, -, -, hex⟩ |
        ⟨-, h0, -, -, -, -, hmo, -⟩ | ⟨hS0, hm', -, -, -, -, -, -, -, a, hpa, ha1, hcnt, -⟩
      · have := hnr x hxs (by rw [← hmo]; exact hm)
        have := hs4.mp e; omega
      · rcases hex with ⟨-, -, -, h0, -⟩ | ⟨-, -, h1, -⟩ | ⟨-, -, -, -, h0, -⟩
        · omega
        · rcases hx with e' | e' <;> omega
        · omega
      · exact hm (by rw [hmo]; exact h0)
      · exact FR.nodec h hnr hnb x hxs hS0 hm' a hpa ha1 hcnt

/-- No barrier with all members in Retrace mode on `[t0, u0]`. -/
theorem FR.norb {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) {t0 u0 : ℕ}
    (hinit : InitState R t0)
    (hfirst : ∀ w, t0 ≤ w → w < u0 → ¬ (¬ Barrier R w ∧ Barrier R (w + 1) ∧
      ∀ i, IsMember R (w + 1) i → (decode (R.lt (w + 1) i).reg).mode ≠ 0))
    {H : ℕ → Fin k → Fin n} {Dc : ℕ → Fin k → ℕ}
    (hC : ∀ s, t0 ≤ s → s ≤ u0 + 1 → TC.Cert R s (H s) (Dc s)) :
    ∀ s, t0 ≤ s → s ≤ u0 → FR.NB R s := by
  intro s hs
  induction s, hs using Nat.le_induction with
  | base =>
    intro _ hb
    obtain ⟨⟨⟨i, hi⟩, -⟩, hall⟩ := hb
    apply hall i hi
    rcases TC.init_cases R hinit i with ⟨-, e, -⟩ | ⟨-, -, e⟩
    · rcases hi with e' | e' <;> omega
    · rw [e]
  | succ s hs ih =>
    intro hsu hb
    obtain ⟨hb, hall⟩ := hb
    by_cases hbs : Barrier R s
    · have h := hC s hs (by omega)
      obtain ⟨j, hj, hj0⟩ : ∃ j, IsMember R s j ∧ (decode (R.lt s j).reg).mode = 0 := by
        by_contra hc
        exact ih (by omega) ⟨hbs, fun i hi hm0 => hc ⟨i, hi, hm0⟩⟩
      have hs0 := (hbs.2 j j hj hj).2
      rcases TC.gc_run R h j hj with ⟨hro, -, hmo, -⟩ | ⟨h4, -⟩ | ⟨h3, -⟩ | ⟨-, hm, -⟩
      · exact hall j (FR.memr hro hj) (by rw [hmo]; exact hj0)
      · omega
      · omega
      · exact hm hj0
    · exact hfirst s hs (by omega) ⟨hbs, hb, hall⟩

/-! ## The phase invariant after one round -/

/-- Inside the phase, with a member in stages `1`-`3`, some record towards Retrace stays unexecuted
for one round. -/
theorem FR.bkeep {n D k : ℕ} {R : ARun rootedDs rootedRule rootedInit n D k} {s : ℕ}
    {Hs : Fin k → Fin n} {Ds : Fin k → ℕ} {M : Fin k} (h : TC.Cert R s Hs Ds)
    (hPM : FR.P R s Hs Ds M) (hP0 : FR.Ph R s) (y : Fin k) (hy : IsMember R s y)
    (hAy : FR.A R s y) :
    ∃ b, IsMember R s b ∧ FR.B R s b ∧ (decode (R.lt s b).reg).dnew = R.lab M + 1 ∧
      IsMember R (s + 1) b ∧ (decode (R.lt (s + 1) b).reg).stage = 4 ∧
      decRec (decode (R.lt (s + 1) b).reg) = decRec (decode (R.lt s b).reg) := by
  obtain ⟨j, hj, hj'⟩ := hP0
  rcases hPM.1 j hj with hA | ⟨hB, hn⟩ | hC
  · exfalso
    rcases hj' with hm | hB
    · exact hm hA.1
    · exact hA.2.2 hB.2.1
  · have hna : ¬ TC.Acked R s j := by
      intro hA
      have hdr := (FR.bdr h j hj hB).1
      have := (h.dsync.2 j hdr hA y hy hAy.2.2).1
      exact hAy.2.1 this
    obtain ⟨h1, -, h3, h4⟩ := FR.keep4 h j hj hB.2.1 hB.1 (fun _ => hna)
    exact ⟨j, hj, hB, hn, h1, h3, h4⟩
  · exact absurd hAy (hPM.2.1 ⟨j, hj, hC⟩ y hy)

/-- Inside the phase, a fresh tree agent is the designee `M`. -/
theorem FR.fresh {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) {t0 s : ℕ} (hinit : InitState R t0) (hts : t0 ≤ s)
    {Hs Hs' : Fin k → Fin n} {Ds Ds' : Fin k → ℕ} {M : Fin k} (h : TC.Cert R s Hs Ds)
    (h' : TC.Cert R (s + 1) Hs' Ds') (hnr : FR.NR R s) (hnb : FR.NB R s) (hP0 : FR.Ph R s)
    (hPM : FR.P R s Hs Ds M) (c : Fin k) (hc1 : TC.TreeAg R (s + 1) c)
    (hc0 : ¬ TC.TreeAg R s c) : c = M := by
  obtain ⟨hDF, -⟩ := TC.tree_fresh R hroot hinit hts h c hc1 hc0
  have hcs : IsMember R s c := by
    rcases FR.role h c with e | e
    · exact absurd (Or.inl e) hc0
    · exact e
  rcases TC.gc_run R h c hcs with ⟨hro, -, -, -, -, hs4, hrec, -⟩ | ⟨-, -, -, -, hex⟩ |
    ⟨hS3, hm0, -⟩ | ⟨hS0, hm, -, -, -, -, -, -, -, a, hpa, ha1, hcnt, -⟩
  · exfalso; apply hc0
    have h4 : (decode (R.lt s c).reg).stage = 4 := hs4.mp hDF.2.1
    obtain ⟨ek, en, -⟩ := FR.dr (hrec h4)
    exact Or.inr (Or.inr ⟨hcs, h4, by rw [← ek]; exact hDF.2.2.1, by rw [← en]; exact hDF.2.2.2⟩)
  · exfalso
    have h4 := hDF.2.1
    rcases hex with ⟨-, -, -, h0, -⟩ | ⟨-, -, h1, -⟩ | ⟨-, -, -, -, h0, -⟩
    · omega
    · rcases hDF.1 with e | e <;> omega
    · omega
  · obtain ⟨b, hb, -, hbn, hb1, hb4, hbr⟩ :=
      FR.bkeep h hPM hP0 c hcs ⟨hm0, by omega, by omega⟩
    have e := h'.sync.1 c b hDF.1 hDF.2.1 hb1 hb4
    rw [hbr] at e
    obtain ⟨-, en, -⟩ := FR.dr e
    have := hDF.2.2.2
    apply R.hlab; omega
  · exact (FR.nodec h hnr hnb c hcs hS0 hm a hpa ha1 hcnt).elim

/-- Inside the phase, one round of a member: its class one round later, with its origin. -/
theorem FR.cls_succ {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) {t0 s : ℕ} (hinit : InitState R t0) (hts : t0 ≤ s)
    {Hs Hs' : Fin k → Fin n} {Ds Ds' : Fin k → ℕ} {M : Fin k} (h : TC.Cert R s Hs Ds)
    (h' : TC.Cert R (s + 1) Hs' Ds') (hHs : Hs' = TC.nextHome R (s + 1) Hs)
    (hnr : FR.NR R s) (hnb : FR.NB R s) (hP0 : FR.Ph R s)
    (hPM : FR.P R s Hs Ds M) (x : Fin k) (hx : IsMember R (s + 1) x) :
    (FR.A R (s + 1) x ∧ IsMember R s x ∧ FR.A R s x) ∨
    (FR.B R (s + 1) x ∧ (decode (R.lt (s + 1) x).reg).dnew = R.lab M + 1) ∨
    (FR.C R (s + 1) Hs' M x ∧ IsMember R s x ∧
      (FR.C R s Hs M x ∨ (FR.B R s x ∧ TC.Acked R s x))) := by
  rcases FR.role h x with hx1 | hxs
  · obtain ⟨-, hr⟩ := TC.gc_srun R h x hx1
    rcases hr with hr1 | ⟨-, hs4, hm0, -, -, g, hg, -, hg0, -, hg4, -⟩
    · rcases hx with e | e <;> omega
    · rcases hPM.1 g hg with hA | ⟨hB, hn⟩ | hC
      · exact absurd hg4 hA.2.2
      · have hna : ¬ TC.Acked R s g := fun hA =>
          TC.gc_novac h g (FR.bdr h g hg hB).1 hA x hx1 hx
        obtain ⟨hg1, -, hg4', hgr⟩ := FR.keep4 h g hg hg4 hg0 (fun _ => hna)
        have e := h'.sync.1 x g hx hs4 hg1 hg4'
        rw [hgr] at e
        obtain ⟨-, en, ed⟩ := FR.dr e
        right; left
        exact ⟨⟨hm0, hs4, by rw [ed]; exact hB.2.2⟩, by rw [en]; exact hn⟩
      · have := hC.2.1; omega
  · rcases hPM.1 x hxs with hA | ⟨hB, hn⟩ | hC
    · rcases TC.gc_run R h x hxs with ⟨-, -, hmo, -, -, -, -, -, -, hns⟩ | ⟨h4, -⟩ |
        ⟨-, -, -, -, hst4, -, hmo, -⟩ | ⟨-, hm, -⟩
      · left
        exact ⟨⟨by rw [hmo]; exact hA.1, (hns hA.2.1 hA.2.2).1, (hns hA.2.1 hA.2.2).2⟩, hxs, hA⟩
      · exact absurd h4 hA.2.2
      · obtain ⟨b, -, hBb, hbn, hb1, hb4, hbr⟩ := FR.bkeep h hPM hP0 x hxs hA
        have e := h'.sync.1 x b hx hst4 hb1 hb4
        rw [hbr] at e
        obtain ⟨-, en, ed⟩ := FR.dr e
        right; left
        exact ⟨⟨by rw [hmo]; exact hA.1, hst4, by rw [ed]; exact hBb.2.2⟩, by rw [en]; exact hbn⟩
      · exact absurd hA.1 hm
    · obtain ⟨hdr, hk2, hd1⟩ := FR.bdr h x hxs hB
      rcases TC.gc_run R h x hxs with ⟨-, -, hmo, -, -, hs4, hrec, -⟩ | ⟨-, -, hown, -, hex⟩ |
        ⟨hS, -⟩ | ⟨hS, -⟩
      · right; left
        obtain ⟨-, en, ed⟩ := FR.dr (hrec hB.2.1)
        exact ⟨⟨by rw [hmo]; exact hB.1, hs4.mpr hB.2.1, by rw [ed]; exact hB.2.2⟩,
          by rw [en]; exact hn⟩
      · have hAk := hown hB.1
        rcases hex with ⟨hk1, -⟩ | ⟨-, -, h1, -⟩ | ⟨-, -, -, hpos, hst0, -, hmo, -⟩
        · omega
        · rcases hx with e | e <;> omega
        · right; right
          obtain ⟨a, -, hna, halt⟩ := h.mode.2.2.1 x hxs hB.1 hB.2.1 (Or.inl hk2)
          have haM : a = M := R.hlab (by have := hna hk2; omega)
          rw [haM] at halt
          rcases halt with ⟨hT, hha⟩ | ⟨-, hr2, ha3, -, -⟩
          · obtain ⟨hT', -, -, -, -, -, hnh, -⟩ := TC.tree_keep R hroot hinit hts h M hT
            refine ⟨⟨by rw [hmo]; exact hd1, hst0, hT', ?_⟩, hxs, Or.inr ⟨hB, hAk⟩⟩
            rw [hpos, hHs, hnh, hha]
          · exfalso
            have := (h.dsync.2 x hdr hAk M (Or.inl hr2) (by omega)).1
            omega
      · omega
      · omega
    · obtain ⟨hm1, hs0, hT, hp⟩ := hC
      rcases TC.gc_run R h x hxs with ⟨-, -, hmo, -, -, -, -, hmv, h0s, -⟩ | ⟨h4, -⟩ | ⟨h3, -⟩ |
        ⟨-, hm, -, -, -, -, -, -, -, a, hpa, ha1, hcnt, -⟩
      · obtain ⟨hT', -, -, -, -, -, hnh, -⟩ := TC.tree_keep R hroot hinit hts h M hT
        have hst : (decode (R.lt (s + 1) x).reg).stage = 0 := by
          rcases h0s hs0 with e | ⟨-, e, -⟩
          · exact e
          · omega
        have hpe : R.pos (s + 1) x = R.pos s x := by
          rcases hmv with e | ⟨e, -⟩
          · exact e
          · omega
        right; right
        refine ⟨⟨by rw [hmo]; exact hm1, hst, hT', ?_⟩, hxs, Or.inl ⟨hm1, hs0, hT, hp⟩⟩
        rw [hpe, hHs, hnh, hp]
      · omega
      · omega
      · exact (FR.nodec h hnr hnb x hxs hs0 hm a hpa ha1 hcnt).elim

/-- Inside the phase, the designee one round later: settled or designated, of largest stamp. -/
theorem FR.j3_succ {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) {t0 s : ℕ} (hinit : InitState R t0) (hts : t0 ≤ s)
    {Hs Hs' : Fin k → Fin n} {Ds Ds' : Fin k → ℕ} {M : Fin k} (h : TC.Cert R s Hs Ds)
    (h' : TC.Cert R (s + 1) Hs' Ds') (hDs : Ds' = TC.nextDisc R s Ds)
    (hmax' : ∀ c, TC.DesigF R (s + 1) c → ∀ c', TC.TreeAg R (s + 1) c' → Ds' c' ≤ Ds' c)
    (hnr : FR.NR R s) (hnb : FR.NB R s) (hP0 : FR.Ph R s)
    (hPM : FR.P R s Hs Ds M) :
    TC.TreeAg R (s + 1) M → ((R.lt (s + 1) M).mem.data.val = 1 ∨ TC.DesigF R (s + 1) M) ∧
      ∀ c, TC.TreeAg R (s + 1) c → Ds' c ≤ Ds' M := by
  intro hT1
  by_cases hT : TC.TreeAg R s M
  · obtain ⟨hst, hmx⟩ := hPM.2.2 hT
    refine ⟨?_, fun c hc => ?_⟩
    · rcases hst with hM1 | hDF
      · left
        obtain ⟨-, hr⟩ := TC.gc_srun R h M hM1
        rcases hr with hr1 | ⟨-, -, -, -, -, g, hg, hpg, hg0, -, hg4, -⟩
        · exact hr1
        · exfalso
          rcases hPM.1 g hg with hA | ⟨hB, hn⟩ | hC
          · exact hA.2.2 hg4
          · obtain ⟨-, hk2, -⟩ := FR.bdr h g hg hB
            obtain ⟨a, -, hna, halt⟩ := h.mode.2.2.1 g hg hg0 hg4 (Or.inl hk2)
            have haM : a = M := R.hlab (by have := hna hk2; omega)
            rw [haM] at halt
            rcases halt with ⟨-, hha⟩ | ⟨-, hr2, -⟩
            · have hpM := h.tree.1 M hM1
              exact h.tgt g hg hg4 (Or.inl hk2) (by rw [← hha, ← hpM, hpg])
            · omega
          · have := hC.2.1; omega
      · rcases TC.gc_run R h M hDF.1 with ⟨hro, -, -, -, -, hs4, hrec, -⟩ | ⟨-, -, -, -, hex⟩ |
          ⟨hS, -⟩ | ⟨hS, -⟩
        · right
          obtain ⟨ek, en, -⟩ := FR.dr (hrec hDF.2.1)
          exact ⟨FR.memr hro hDF.1, hs4.mpr hDF.2.1, by rw [ek]; exact hDF.2.2.1,
            by rw [en]; exact hDF.2.2.2⟩
        · rcases hex with ⟨hk1, -⟩ | ⟨-, -, h1, -⟩ | ⟨-, hn, -⟩
          · have := hDF.2.2.1; omega
          · left; exact h1
          · exact absurd hDF.2.2.2 hn
        · have := hDF.2.1; omega
        · have := hDF.2.1; omega
    · by_cases hc0 : TC.TreeAg R s c
      · have e1 : Ds' c = Ds c := by rw [hDs]; simp [TC.nextDisc, hc0]
        have e2 : Ds' M = Ds M := by rw [hDs]; simp [TC.nextDisc, hT]
        rw [e1, e2]; exact hmx c hc0
      · have := FR.fresh R hroot hinit hts h h' hnr hnb hP0 hPM c hc hc0
        rw [this] at hc0
        exact absurd hT hc0
  · obtain ⟨hDF, -⟩ := TC.tree_fresh R hroot hinit hts h M hT1 hT
    exact ⟨Or.inr hDF, fun c hc => hmax' M hDF c hc⟩

/-- Inside the phase, the invariant one round later. -/
theorem FR.case1 {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) {t0 s : ℕ} (hinit : InitState R t0) (hts : t0 ≤ s)
    {Hs Hs' : Fin k → Fin n} {Ds Ds' : Fin k → ℕ} {M : Fin k} (h : TC.Cert R s Hs Ds)
    (h' : TC.Cert R (s + 1) Hs' Ds') (hHs : Hs' = TC.nextHome R (s + 1) Hs)
    (hDs : Ds' = TC.nextDisc R s Ds)
    (hmax' : ∀ c, TC.DesigF R (s + 1) c → ∀ c', TC.TreeAg R (s + 1) c' → Ds' c' ≤ Ds' c)
    (hnr : FR.NR R s) (hnb : FR.NB R s) (hP0 : FR.Ph R s)
    (hPM : FR.P R s Hs Ds M) : FR.P R (s + 1) Hs' Ds' M := by
  have hcl := FR.cls_succ R hroot hinit hts h h' hHs hnr hnb hP0 hPM
  refine ⟨fun x hx => ?_, ?_, FR.j3_succ R hroot hinit hts h h' hDs hmax' hnr hnb hP0 hPM⟩
  · rcases hcl x hx with ⟨hA, -⟩ | hB | ⟨hC, -⟩
    · exact Or.inl hA
    · exact Or.inr (Or.inl hB)
    · exact Or.inr (Or.inr hC)
  · rintro ⟨y, hy, hCy⟩ x hx hAx
    have hxs : IsMember R s x ∧ FR.A R s x := by
      rcases hcl x hx with ⟨-, hxs, hAs⟩ | ⟨hB, -⟩ | ⟨hC, -⟩
      · exact ⟨hxs, hAs⟩
      · exact absurd hB.2.1 hAx.2.2
      · exact absurd hC.2.1 hAx.2.1
    rcases hcl y hy with ⟨hA, -⟩ | ⟨hB, -⟩ | ⟨-, hys, hprov⟩
    · have := hCy.1; have := hA.1; omega
    · have := hCy.1; have := hB.1; omega
    · rcases hprov with hCs | ⟨hBs, hAk⟩
      · exact hPM.2.1 ⟨y, hys, hCs⟩ x hxs.1 hxs.2
      · have := (h.dsync.2 y (FR.bdr h y hys hBs).1 hAk x hxs.1 hxs.2.2.2).1
        exact hxs.2.2.1 this

open Classical in
/-- The start of the phase: a fresh forward record towards Retrace. -/
theorem FR.trig {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) {t0 s : ℕ} (hinit : InitState R t0) (hts : t0 ≤ s)
    {Hs Hs' : Fin k → Fin n} {Ds Ds' : Fin k → ℕ} (h : TC.Cert R s Hs Ds)
    (h' : TC.Cert R (s + 1) Hs' Ds')
    (hmax' : ∀ c, TC.DesigF R (s + 1) c → ∀ c', TC.TreeAg R (s + 1) c' → Ds' c' ≤ Ds' c)
    (hP0 : ¬ FR.Ph R s) (hP1 : FR.Ph R (s + 1)) : ∃ M, FR.P R (s + 1) Hs' Ds' M := by
  have hm0 : ∀ j, IsMember R s j → (decode (R.lt s j).reg).mode = 0 := fun j hj => by
    by_contra hc; exact hP0 ⟨j, hj, Or.inl hc⟩
  have hnB : ∀ j, IsMember R s j → ¬ FR.B R s j := fun j hj hB => hP0 ⟨j, hj, Or.inr hB⟩
  have hm1 : ∀ x, IsMember R (s + 1) x → (decode (R.lt (s + 1) x).reg).mode = 0 := by
    intro x hx
    rcases FR.role h x with hx1 | hxs
    · obtain ⟨-, hr⟩ := TC.gc_srun R h x hx1
      rcases hr with hr1 | ⟨-, -, hm, -⟩
      · rcases hx with e | e <;> omega
      · exact hm
    · rcases TC.gc_run R h x hxs with ⟨-, -, hmo, -⟩ | ⟨h4, -, -, -, hex⟩ |
        ⟨-, -, -, -, -, -, hmo, -⟩ | ⟨-, hm, -⟩
      · rw [hmo]; exact hm0 x hxs
      · rcases hex with ⟨-, -, -, -, -, hmo, -⟩ | ⟨-, -, h1, -⟩ | ⟨-, -, -, -, -, -, hmo, -⟩
        · rw [hmo]; exact hm0 x hxs
        · rcases hx with e | e <;> omega
        · rw [hmo]; by_contra hc; exact hnB x hxs ⟨hm0 x hxs, h4, hc⟩
      · rw [hmo]; exact hm0 x hxs
      · exact absurd (hm0 x hxs) hm
  obtain ⟨j, hj1, hj'⟩ := hP1
  have hjB : FR.B R (s + 1) j := by
    rcases hj' with hm | hB
    · exact absurd (hm1 j hj1) hm
    · exact hB
  obtain ⟨hj0', hj4', hjd'⟩ := hjB
  rcases FR.role h j with hj1s | hjs
  · exfalso
    obtain ⟨-, hr⟩ := TC.gc_srun R h j hj1s
    rcases hr with hr1 | ⟨-, -, -, -, -, g, hg, -, hg0, -, hg4, -⟩
    · rcases hj1 with e | e <;> omega
    · have hna : (decode (R.lt s g).reg).dkind ≠ 6 → ¬ TC.Acked R s g := by
        intro hk6 hA
        have hk := (h.deck g hg hg4).1 hg0
        exact TC.gc_novac h g ⟨hg, hg4, hg0, by omega⟩ hA j hj1s hj1
      obtain ⟨hg1, -, hg4', hgr⟩ := FR.keep4 h g hg hg4 hg0 hna
      have e := h'.sync.1 j g hj1 hj4' hg1 hg4'
      rw [hgr] at e
      obtain ⟨-, -, ed⟩ := FR.dr e
      exact hnB g hg ⟨hg0, hg4, by rw [← ed]; exact hjd'⟩
  rcases TC.gc_run R h j hjs with ⟨-, -, -, -, -, hs4, hrec, -⟩ | ⟨-, -, -, -, hex⟩ |
    ⟨hj3, hj0, -, -, -, -, -, -, -, a, -, -, -, hcnt, hrec⟩ | ⟨-, hm, -⟩
  · exfalso
    have h4 := hs4.mp hj4'
    obtain ⟨-, -, ed⟩ := FR.dr (hrec h4)
    exact hnB j hjs ⟨hm0 j hjs, h4, by rw [← ed]; exact hjd'⟩
  · exfalso
    rcases hex with ⟨-, -, -, h0, -⟩ | ⟨-, -, h1, -⟩ | ⟨-, -, -, -, h0, -⟩
    · omega
    · rcases hj1 with e | e <;> omega
    · omega
  · obtain ⟨hall, hnA⟩ := TC.st_fresh0 R h j hjs hj0 hj3 hj4'
    have hno4 : ∀ b, IsMember R s b → (decode (R.lt s b).reg).stage ≠ 4 := by
      intro b hb hb4
      obtain ⟨hb1, -, hb4', hbr⟩ :=
        FR.keep4 h b hb hb4 (hall b hb).2.1 (fun _ => hnA b hb hb4)
      have e := h'.sync.1 j b hj1 hj4' hb1 hb4'
      rw [hbr] at e
      obtain ⟨-, -, ed⟩ := FR.dr e
      exact hnB b hb ⟨(hall b hb).2.1, hb4, by rw [← ed]; exact hjd'⟩
    have hall3 : ∀ b, IsMember R s b → (decode (R.lt s b).reg).stage = 3 := fun b hb => by
      have := (hall b hb).1; have := hno4 b hb; omega
    have hk2 : (decode (R.lt (s + 1) j).reg).dkind = 2 := by
      by_contra hc; exact hjd' ((h'.shape.2.2.2.2.1 j hj1 hj4' hj0').2.2 hc)
    obtain ⟨M, -, hnM, -⟩ := h'.mode.2.2.1 j hj1 hj0' hj4' (Or.inl hk2)
    have hnM' := hnM hk2
    refine ⟨M, fun x hx => ?_, fun hex => ?_, fun hT1 => ?_⟩
    · rcases FR.role h x with hx1s | hxs
      · exfalso
        obtain ⟨-, hr⟩ := TC.gc_srun R h x hx1s
        rcases hr with hr1 | ⟨h3, -⟩
        · rcases hx with e | e <;> omega
        · have := ((TC.st_vall R h x hx1s h3).2 j hjs).1; omega
      · rcases TC.gc_run R h x hxs with ⟨-, -, hmo, -, -, -, -, -, -, hns⟩ | ⟨h4, -⟩ |
          ⟨-, -, -, -, hst4, -, hmo, -⟩ | ⟨-, hm, -⟩
        · left
          have h3 := hall3 x hxs
          exact ⟨by rw [hmo]; exact hm0 x hxs, (hns (by omega) (by omega)).1,
            (hns (by omega) (by omega)).2⟩
        · exact absurd h4 (hno4 x hxs)
        · right; left
          have e := h'.sync.1 x j hx hst4 hj1 hj4'
          obtain ⟨-, en, ed⟩ := FR.dr e
          exact ⟨⟨by rw [hmo]; exact hm0 x hxs, hst4, by rw [ed]; exact hjd'⟩,
            by rw [en]; exact hnM'⟩
        · exact absurd (hm0 x hxs) hm
    · exfalso
      obtain ⟨y, hy, hCy⟩ := hex
      have := hm1 y hy
      have := hCy.1
      omega
    · by_cases hT : TC.TreeAg R s M
      · exfalso
        obtain ⟨y, hy2⟩ := h.uns.1 j hjs hj0 (by omega)
        have hym : IsMember R s y := Or.inl hy2
        have hpy : R.pos s y = R.pos s j := by
          have hsub : (Finset.univ.filter (fun z => R.pos s z = R.pos s j ∧ IsMember R s z ∧
              ((decode (R.lt s z).reg).stage = 3 ∨ (decode (R.lt s z).reg).stage = 4))) ⊆
              Finset.univ.filter (fun z => IsMember R s z) := by
            intro z hz
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
            exact hz.2.1
          have hc2 := h.group.2.2.2 hno4 j hjs
          have heq := Finset.eq_of_subset_of_card_le hsub (by omega)
          have hyin : y ∈ Finset.univ.filter (fun z => IsMember R s z) := by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hym
          rw [← heq] at hyin
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hyin
          exact hyin.1
        obtain ⟨v, hv, hv2, hvn⟩ := FR.dw2 (by omega) hrec hk2
          ⟨_, FR.ms_mem R s hym hpy, (hy2 : (viewOf (R.lt s y)).role = 2)⟩
        obtain ⟨y', -, rfl⟩ := FR.ms_inv R s j v hv
        rw [FR.labOf] at hvn
        have hlk := R.hlabk y'
        have hMy : M = y' := R.hlab (by omega)
        rw [hMy] at hT
        have hr2 : (R.lt s y').mem.data.val = 2 := hv2
        rcases hT with e | e | hDF
        · omega
        · omega
        · exact hno4 y' hDF.1 hDF.2.1
      · obtain ⟨hDF, -⟩ := TC.tree_fresh R hroot hinit hts h M hT1 hT
        exact ⟨Or.inr hDF, fun c hc => hmax' M hDF c hc⟩
  · exact absurd (hm0 j hjs) hm

/-- The invariant at the start: no member in Retrace mode, no phase. -/
theorem FR.base {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) {t0 : ℕ}
    (hinit : InitState R t0) : FR.NR R t0 ∧ ¬ FR.Ph R t0 := by
  have hm : ∀ j, IsMember R t0 j → (decode (R.lt t0 j).reg).mode = 0 ∧
      (decode (R.lt t0 j).reg).stage = 0 := by
    intro j hj
    rcases TC.init_cases R hinit j with ⟨-, e, -⟩ | ⟨-, -, e⟩
    · rcases hj with e' | e' <;> omega
    · rw [e]; exact ⟨rfl, rfl⟩
  refine ⟨fun j hj hm' => absurd (hm j hj).1 hm', fun ⟨j, hj, hj'⟩ => ?_⟩
  rcases hj' with h1 | hB
  · exact h1 (hm j hj).1
  · have := hB.2.1; have := (hm j hj).2; omega

/-- **The first Retrace entry, along given ghost homes and stamps** (subtask of #4004): along the
certificate on `[t0, u0 + 1]`, with designated forward members of largest stamp, at the first
Retrace entry every member is in mode `1` and stands with a settled agent of largest stamp. -/
theorem TC.first_ret_J {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) {t0 : ℕ} (hinit : InitState R t0) {u0 : ℕ}
    (hu0 : t0 ≤ u0)
    (hE0 : ¬ Barrier R u0 ∧ Barrier R (u0 + 1) ∧
      ∀ i, IsMember R (u0 + 1) i → (decode (R.lt (u0 + 1) i).reg).mode ≠ 0)
    (hfirst : ∀ w, t0 ≤ w → w < u0 → ¬ (¬ Barrier R w ∧ Barrier R (w + 1) ∧
      ∀ i, IsMember R (w + 1) i → (decode (R.lt (w + 1) i).reg).mode ≠ 0))
    (H : ℕ → Fin k → Fin n) (Dc : ℕ → Fin k → ℕ)
    (hC : ∀ s, t0 ≤ s → s ≤ u0 + 1 → TC.Cert R s (H s) (Dc s))
    (hmax : ∀ s, t0 ≤ s → s ≤ u0 + 1 → ∀ c, TC.DesigF R s c → ∀ c', TC.TreeAg R s c' →
      Dc s c' ≤ Dc s c)
    (hDR : ∀ s, t0 ≤ s → s ≤ u0 + 1 → ∀ c, TC.DesigF R s c → (R.lt s c).mem.data.val = 2)
    (hH : ∀ s, t0 ≤ s → s ≤ u0 → H (s + 1) = TC.nextHome R (s + 1) (H s))
    (hD : ∀ s, t0 ≤ s → s ≤ u0 → Dc (s + 1) = TC.nextDisc R s (Dc s)) :
    ∀ i, IsMember R (u0 + 1) i → (decode (R.lt (u0 + 1) i).reg).mode = 1 ∧
      ∃ m, (R.lt (u0 + 1) m).mem.data.val = 1 ∧ R.pos (u0 + 1) m = R.pos (u0 + 1) i ∧
        ∀ c, TC.TreeAg R (u0 + 1) c → Dc (u0 + 1) c ≤ Dc (u0 + 1) m := by
  have _ := hDR
  have hInv : ∀ s, t0 ≤ s → s ≤ u0 + 1 →
      FR.NR R s ∧ (FR.Ph R s → ∃ M, FR.P R s (H s) (Dc s) M) := by
    intro s hs
    induction s, hs using Nat.le_induction with
    | base =>
      intro _
      obtain ⟨h1, h2⟩ := FR.base R hinit
      exact ⟨h1, fun hp => absurd hp h2⟩
    | succ s hs ih =>
      intro hsu
      obtain ⟨hnr, hJ⟩ := ih (by omega)
      have h := hC s hs (by omega)
      have h' := hC (s + 1) (by omega) hsu
      have hnb := FR.norb R hinit hfirst hC s hs (by omega)
      have hmax' := hmax (s + 1) (by omega) hsu
      refine ⟨FR.noret_succ h h' hnr hnb, fun hP1 => ?_⟩
      by_cases hP0 : FR.Ph R s
      · obtain ⟨M, hPM⟩ := hJ hP0
        exact ⟨M, FR.case1 R hroot hinit hs h h' (hH s hs (by omega)) (hD s hs (by omega))
          hmax' hnr hnb hP0 hPM⟩
      · exact FR.trig R hroot hinit hs h h' hmax' hP0 hP1
  intro i hi
  obtain ⟨-, hJ⟩ := hInv (u0 + 1) (by omega) le_rfl
  have hm := hE0.2.2 i hi
  obtain ⟨M, hcls, -, hJ3⟩ := hJ ⟨i, hi, Or.inl hm⟩
  have hb := hE0.2.1
  rcases hcls i hi with hA | ⟨hB, -⟩ | ⟨hm1, -, hT, hp⟩
  · exact absurd hA.1 hm
  · exact absurd hB.1 hm
  · obtain ⟨hst, hmx⟩ := hJ3 hT
    have hM1 : (R.lt (u0 + 1) M).mem.data.val = 1 := by
      rcases hst with e | hDF
      · exact e
      · have := (hb.2 M M hDF.1 hDF.1).2; have := hDF.2.1; omega
    refine ⟨hm1, M, hM1, ?_, hmx⟩
    rw [(hC (u0 + 1) (by omega) le_rfl).tree.1 M hM1, hp]

end MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run

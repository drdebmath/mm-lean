module

public import MobilityMatters.Techniques.GraphDFS.IDDFSRun

@[expose] public section

/-!
# The ID-DFS walker: the depth-first search of one walker, and the time

Fix an agent `i` that never crashes.  At the rounds where it is in explore mode its DFS has the
invariant `EInv` (ghost data: the stack of nodes `h :: rest`, the visited settled agents `VS`,
their nodes `V`, and the scan counts `sc`):

* the bitmask of `i` holds exactly the labels of `VS`, all settled; the stack nodes are distinct
  nodes of `V`, linked by the parent ports of the register stack (`Chain`);
* the head `h` has probed its ports `< nx` (they lead to `V`), and `sc h = nx`; a stack node below
  the head has probed its ports up to the port towards its child, and `sc` is that port plus one;
* a node of `V` off the stack is **closed**: all its ports lead to `V`, and `sc = deg + 1`;
* `sc = 0` off `V`.

Each step (`EInv.step`) takes at most four rounds and raises `∑ sc` by one, or the walker
settles; `∑ sc ≤ ∑_{v ∈ V} (deg v + 1)` (`EInv.sum_le`).  A step with an empty stack and a
scanned root cannot happen: `V` would be closed, so it would hold all `n ≥ k` nodes, with at
most `k − 1` settled agents (`EInv.step`, case `root`).  Hence every agent that never crashes is
settled after `3 + 4 (B + 1)` rounds (`settled_by`), and the agents that never crash end on
distinct nodes and stay there (`disperses`).

Moved verbatim (same namespace, same names) on 18 Dec 2026 from `MobilityMatters/Survey/Dispersion/IDDFSInv.lean` (hub task 4674,
technique layer): more than one family uses it.
-/

namespace MobilityMatters.Survey.Dispersion.IDDFS

open Classical
open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Survey.Dispersion.UniformRotor (PAdj)

variable {n D k : ℕ}

/-! ## The stack -/

/-- The stack of nodes, linked by the parent ports of the register stack. -/
def Chain (G : PortGraph (Fin n) D) (V : Finset (Fin n)) (sc : Fin n → ℕ) :
    List (Fin n) → List ℕ → Prop
  | [_], [] => True
  | h :: g :: rest, p :: ps => p < G.degree h ∧ nb G h p = g ∧ sc g = rv G h p + 1 ∧
      (∀ q, q ≤ rv G h p → nb G g q ∈ V) ∧ Chain G V sc (g :: rest) ps
  | _, _ => False

/-- `Chain` is monotone in the visited set: if `V ⊆ V'` and `sc'` agrees with `sc` on the tail of
the stack `st` (every node below the head), then a `Chain G V sc st stk` is also a
`Chain G V' sc' st stk`.  Used in `EInv.step` to keep the chain after a push, and after a pop or a
come-back, where `V` is unchanged and one scan count is updated. -/
theorem chain_mono {G : PortGraph (Fin n) D} {V V' : Finset (Fin n)} {sc sc' : Fin n → ℕ}
    (hV : V ⊆ V') : ∀ (st : List (Fin n)) (stk : List ℕ), Chain G V sc st stk →
      (∀ v ∈ st.tail, sc' v = sc v) → Chain G V' sc' st stk
  | [_], [], _, _ => trivial
  | h :: g :: rest, p :: ps, ⟨h1, h2, h3, h4, h5⟩, hsc => by
    refine ⟨h1, h2, ?_, fun q hq => hV (h4 q hq), ?_⟩
    · rw [hsc g (by simp), h3]
    · exact chain_mono hV (g :: rest) ps h5 (fun v hv => hsc v (by simp at hv ⊢; tauto))
  | [], _, h, _ => by simp [Chain] at h
  | [_], _ :: _, h, _ => by simp [Chain] at h
  | _ :: _ :: _, [], h, _ => by simp [Chain] at h

/-- The scan count of a stack node below the head is at most its degree. -/
theorem chain_le {G : PortGraph (Fin n) D} {V : Finset (Fin n)} {sc : Fin n → ℕ} :
    ∀ (st : List (Fin n)) (stk : List ℕ), Chain G V sc st stk →
      ∀ v ∈ st.tail, sc v ≤ G.degree v
  | [_], [], _, v, hv => by simp at hv
  | h :: g :: rest, p :: ps, ⟨h1, h2, h3, _, h5⟩, v, hv => by
    simp only [List.tail_cons, List.mem_cons] at hv
    rcases hv with rfl | hv
    · rw [h3]; have := (nb_back G h h1).2; rw [h2] at this; omega
    · exact chain_le (g :: rest) ps h5 v (by simp [hv])
  | [], _, h, _, _ => by simp [Chain] at h
  | [_], _ :: _, h, _, _ => by simp [Chain] at h
  | _ :: _ :: _, [], h, _, _ => by simp [Chain] at h

/-- Raising one scan count by one raises the total `∑ sc` by one.  Used in `EInv.step` for the
increase of `∑ sc` at each probe, come-back and pop. -/
theorem sum_update_succ (c : Fin n → ℕ) (g : Fin n) :
    ∑ v, Function.update c g (c g + 1) v = ∑ v, c v + 1 := by
  rw [Finset.sum_update_of_mem (Finset.mem_univ g), ← Finset.add_sum_erase _ c (Finset.mem_univ g)]
  simp only [Finset.sdiff_singleton_eq_erase]
  omega

/-! ## The invariant at the explore rounds -/

namespace IRun

variable (R : IRun n D k)

/-- **The invariant of the DFS of `i` at an explore round `t`.** -/
structure EInv (i : Fin k) (t : ℕ) (rest : List (Fin n)) (VS : Finset (Fin k))
    (V : Finset (Fin n)) (sc : Fin n → ℕ) : Prop where
  nset : ¬ R.IsSet t i
  md : (R.rc t i).md = true
  vis : ∀ a, (R.rc t i).vis.testBit (R.lab a) = true ↔ a ∈ VS
  vsSet : ∀ a ∈ VS, R.IsSet t a
  hV : ∀ v, v ∈ V ↔ ∃ a ∈ VS, R.pos t a = v
  chain : Chain R.G V sc (R.pos t i :: rest) (R.rc t i).stk
  nodup : (R.pos t i :: rest).Nodup
  stV : ∀ v ∈ R.pos t i :: rest, v ∈ V
  hsc : sc (R.pos t i) = (R.rc t i).nx
  hnx : (R.rc t i).nx ≤ R.G.degree (R.pos t i)
  hscan : ∀ q, q < (R.rc t i).nx → nb R.G (R.pos t i) q ∈ V
  closed : ∀ v ∈ V, v ∉ R.pos t i :: rest →
    sc v = R.G.degree v + 1 ∧ ∀ q, q < R.G.degree v → nb R.G v q ∈ V
  off : ∀ v, v ∉ V → sc v = 0

variable {R}

/-- Two walker states with equal `core` agree on the fields `set`, `md`, `rp`, `nx`, `vis` and
`stk`.  Used in `EInv.step` and `init` to read these fields off the state after the probe rounds. -/
theorem core_fields {s s' : St} (h : core s = core s') :
    s.set = s'.set ∧ s.md = s'.md ∧ s.rp = s'.rp ∧ s.nx = s'.nx ∧ s.vis = s'.vis ∧
      s.stk = s'.stk := by
  cases s; cases s'
  simp only [core, St.mk.injEq] at h
  obtain ⟨h1, -, h3, h4, h5, h6, h7⟩ := h
  exact ⟨h1, h3, h4, h5, h6, h7⟩

/-- The visited agents stay where they are. -/
theorem vs_le {VS : Finset (Fin k)} {t : ℕ} (h : ∀ a ∈ VS, R.IsSet t a) {s : ℕ} (hs : t ≤ s) :
    ∀ a ∈ VS, R.IsSet s a ∧ R.pos s a = R.pos t a :=
  fun a ha => R.set_le (h a ha) s hs

/-- The node set `V` of the visited settled agents is unchanged at a later round `s ≥ t`, because
the settled agents stay where they are (`vs_le`).  Used in `EInv.step` to carry the field `hV`
of the invariant to the next explore round. -/
theorem hV_le {VS : Finset (Fin k)} {V : Finset (Fin n)} {t : ℕ} (h : ∀ a ∈ VS, R.IsSet t a)
    (hV : ∀ v, v ∈ V ↔ ∃ a ∈ VS, R.pos t a = v) {s : ℕ} (hs : t ≤ s) :
    ∀ v, v ∈ V ↔ ∃ a ∈ VS, R.pos s a = v := by
  intro v
  rw [hV v]
  constructor
  · rintro ⟨a, ha, rfl⟩; exact ⟨a, ha, ((vs_le h hs) a ha).2⟩
  · rintro ⟨a, ha, rfl⟩; exact ⟨a, ha, ((vs_le h hs) a ha).2.symm⟩

/-- `∑ sc` is at most `∑_{v ∈ V} (deg v + 1)`. -/
theorem EInv.sum_le {i : Fin k} {t : ℕ} {rest : List (Fin n)} {VS : Finset (Fin k)}
    {V : Finset (Fin n)} {sc : Fin n → ℕ} (hI : R.EInv i t rest VS V sc) :
    ∑ v, sc v ≤ ∑ v ∈ V, (R.G.degree v + 1) := by
  have h1 : ∑ v, sc v = ∑ v ∈ V, sc v := by
    rw [← Finset.sum_subset (Finset.subset_univ V)]
    intro v _ hv; exact hI.off v hv
  rw [h1]
  apply Finset.sum_le_sum
  intro v hv
  by_cases hst : v ∈ R.pos t i :: rest
  · simp only [List.mem_cons] at hst
    rcases hst with rfl | hst
    · rw [hI.hsc]; have := hI.hnx; omega
    · have := chain_le _ _ hI.chain v (by simpa using hst); omega
  · exact (hI.closed v hv hst).1.le

/-- `V` has at most `k − 1` nodes. -/
theorem EInv.card_le {i : Fin k} {t : ℕ} {rest : List (Fin n)} {VS : Finset (Fin k)}
    {V : Finset (Fin n)} {sc : Fin n → ℕ} (hI : R.EInv i t rest VS V sc) :
    V.card ≤ k - 1 := by
  have hsub : V ⊆ (VS.image (R.pos t)) := by
    intro v hv
    obtain ⟨a, ha, rfl⟩ := (hI.hV v).1 hv
    exact Finset.mem_image_of_mem _ ha
  have hVS : VS ⊆ Finset.univ.erase i := by
    intro a ha
    refine Finset.mem_erase.2 ⟨?_, Finset.mem_univ _⟩
    rintro rfl; exact hI.nset (hI.vsSet _ ha)
  have := (Finset.card_le_card hsub).trans (Finset.card_image_le)
  have h2 := Finset.card_le_card hVS
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at h2
  omega

/-! ## One step of the DFS -/

/-- **One step of the DFS**: within four rounds the walker settles, or it is at the next explore
round, with `∑ sc` raised by one. -/
theorem EInv.step {i : Fin k} (hi : i ∉ R.crashed) {t : ℕ} {rest : List (Fin n)}
    {VS : Finset (Fin k)} {V : Finset (Fin n)} {sc : Fin n → ℕ}
    (hI : R.EInv i t rest VS V sc) :
    ∃ t', t < t' ∧ t' ≤ t + 4 ∧ (R.IsSet t' i ∨ ∃ rest' VS' V' sc',
      R.EInv i t' rest' VS' V' sc' ∧ ∑ v, sc' v = ∑ v, sc v + 1) := by
  obtain ⟨h, hh⟩ : ∃ h, R.pos t i = h := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, R.rc t i = s := ⟨_, rfl⟩
  have Iset : s.set = false := by
    have := hI.nset; unfold IsSet at this; rw [hs] at this; simpa using this
  have Imd : s.md = true := by rw [← hs]; exact hI.md
  have Ivis : ∀ a, s.vis.testBit (R.lab a) = true ↔ a ∈ VS := by rw [← hs]; exact hI.vis
  have Ichain : Chain R.G V sc (h :: rest) s.stk := by rw [← hh, ← hs]; exact hI.chain
  have Inodup : (h :: rest).Nodup := by rw [← hh]; exact hI.nodup
  have IstV : ∀ v ∈ h :: rest, v ∈ V := by rw [← hh]; exact hI.stV
  have Ihsc : sc h = s.nx := by rw [← hh, ← hs]; exact hI.hsc
  have Ihnx : s.nx ≤ R.G.degree h := by rw [← hh, ← hs]; exact hI.hnx
  have Ihscan : ∀ q, q < s.nx → nb R.G h q ∈ V := by rw [← hh, ← hs]; exact hI.hscan
  have Iclosed : ∀ v ∈ V, v ∉ h :: rest →
      sc v = R.G.degree v + 1 ∧ ∀ q, q < R.G.degree v → nb R.G v q ∈ V := by
    rw [← hh]; exact hI.closed
  have hhV : h ∈ V := IstV h (by simp)
  have hhr : h ∉ rest := (List.nodup_cons.1 Inodup).1
  -- the settled agent of the head
  obtain ⟨a0, ha0, ha0p⟩ := (hI.hV h).1 hhV
  have ha0s : R.IsSet t a0 := hI.vsSet a0 ha0
  have ha0i : a0 ≠ i := by rintro rfl; exact hI.nset ha0s
  have hsl : sLab (obs R.lab (R.pos t) (R.rc t) i) = some (R.lab a0) :=
    R.sLab_obs ha0i (ha0p.trans hh.symm) ha0s
  obtain ⟨hp1, hr1⟩ := R.hstep t i (Or.inl hi)
  have hm1 : (R.lab i, R.rc t i).2.md = true := by simp [hs, Imd]
  have hset1 : (R.lab i, R.rc t i).2.set = false := by simp [hs, Iset]
  by_cases hn : s.nx < R.G.degree h
  · ---------------- probe the port `nx`
    have hn' : (R.lab i, R.rc t i).2.nx < R.G.degree (R.pos t i) := by simp [hs, hh, hn]
    rw [out, rule_probe hset1 hsl hm1 hn'] at hp1 hr1
    simp only [hs, hh] at hp1 hr1
    obtain ⟨u, hu⟩ : ∃ u, nb R.G h s.nx = u := ⟨_, rfl⟩
    have hp1' : R.pos (t + 1) i = u := by rw [hp1, ← hu]; rfl
    have hrr : rv R.G u (rv R.G h s.nx) = s.nx := by rw [← hu]; exact rv_rv R.G h hn
    have hns1 : ¬ R.IsSet (t + 1) i := by
      unfold IsSet; rw [hr1]; simp [flip, Iset]
    obtain ⟨r, hr1', hr2', hsame, hres⟩ := R.probe_res hi hns1
    have hpr : R.pos r i = u := ((hsame r hr1' le_rfl).1).trans hp1'
    obtain ⟨cs, cm, crp, cnx, cvis, cstk⟩ := core_fields (hsame r hr1' le_rfl).2
    rw [hr1] at cs cm crp cnx cvis cstk
    simp only [flip] at cs cm crp cnx cvis cstk
    rcases hres with hset' | ⟨a, hai, hap, has⟩
    · exact ⟨r + 1, by omega, by omega, Or.inl hset'⟩
    have hap' : R.pos r a = u := by rw [hap, hp1']
    have hrset : (R.lab i, R.rc r i).2.set = false := by simp [cs, Iset]
    have hrm : (R.lab i, R.rc r i).2.md = false := by simp [cm]
    have hsl' : sLab (obs R.lab (R.pos r) (R.rc r) i) = some (R.lab a) :=
      R.sLab_obs hai (hap'.trans hpr.symm) has
    have hvs := vs_le hI.vsSet (show t ≤ r + 1 by omega)
    have hVr := hV_le hI.vsSet hI.hV (show t ≤ r + 1 by omega)
    have hback := nb_back R.G h hn
    rw [hu] at hback
    obtain ⟨hp2, hr2⟩ := R.hstep r i (Or.inl hi)
    cases hv : (R.rc r i).vis.testBit (R.lab a)
    case true =>
      ---------------- a visited node: come back
      have haVS : a ∈ VS := (Ivis a).1 (by rw [← cvis]; exact hv)
      have hv' : (R.lab i, R.rc r i).2.vis.testBit (R.lab a) = true := hv
      have hrp : (R.lab i, R.rc r i).2.rp = some (rv R.G h s.nx) := crp
      rw [out, rule_back hrset hsl' hrm hv' hrp] at hp2 hr2
      have hpos2 : R.pos (r + 1) i = h := by
        rw [hp2]; show nb R.G (R.pos r i) _ = h; rw [hpr]; exact hback.1
      have huV : u ∈ V := (hI.hV u).2 ⟨a, haVS, by
        rw [← ((vs_le hI.vsSet (show t ≤ r by omega)) a haVS).2]; exact hap'⟩
      refine ⟨r + 1, by omega, by omega, Or.inr ⟨rest, VS, V, Function.update sc h (s.nx + 1),
        ?_, by rw [← Ihsc]; exact sum_update_succ sc h⟩⟩
      have hrc : R.rc (r + 1) i = { flip (R.rc r i) with md := true } := hr2
      refine
        { nset := by unfold IsSet; rw [hrc]; simp [flip, cs, Iset]
          md := by rw [hrc]
          vis := by intro b; rw [hrc]; simp only [flip]; rw [cvis]; exact Ivis b
          vsSet := fun b hb => (hvs b hb).1
          hV := hVr
          chain := by
            rw [hpos2, hrc]; simp only [flip]; rw [cstk]
            refine chain_mono le_rfl _ _ Ichain (fun v hv => ?_)
            simp only [List.tail_cons] at hv
            rw [Function.update_of_ne (by rintro rfl; exact hhr hv)]
          nodup := by rw [hpos2]; exact Inodup
          stV := by rw [hpos2]; exact IstV
          hsc := by rw [hpos2, hrc]; simp [flip, cnx]
          hnx := by rw [hpos2, hrc]; simp only [flip]; rw [cnx]; omega
          hscan := by
            rw [hpos2, hrc]; simp only [flip]; rw [cnx]
            intro q hq
            rcases Nat.lt_or_ge q s.nx with hq' | hq'
            · exact Ihscan q hq'
            · rw [show q = s.nx by omega, hu]; exact huV
          closed := by
            rw [hpos2]
            intro v hv hvs'
            rw [Function.update_of_ne (by rintro rfl; exact hvs' (by simp))]
            exact Iclosed v hv hvs'
          off := by
            intro v hv
            rw [Function.update_of_ne (by rintro rfl; exact hv hhV)]
            exact hI.off v hv }
    case false =>
      ---------------- a new node: push it
      have haVS : a ∉ VS := fun h' => by
        have := (Ivis a).2 h'; rw [cvis] at hv; rw [this] at hv; exact absurd hv (by decide)
      have hv' : (R.lab i, R.rc r i).2.vis.testBit (R.lab a) = false := hv
      rw [out, rule_new hrset hsl' hrm hv'] at hp2 hr2
      have hpos2 : R.pos (r + 1) i = u := by rw [hp2]; exact hpr
      have huV : u ∉ V := by
        intro huV
        obtain ⟨b, hb, hbp⟩ := (hI.hV u).1 huV
        have hbr := (vs_le hI.vsSet (show t ≤ r by omega)) b hb
        have := R.uniq r b a hbr.1 has (by rw [hbr.2, hbp, hap'])
        exact haVS (this ▸ hb)
      have hhu : h ≠ u := by rintro rfl; exact huV hhV
      have has1 := R.set_le has (r + 1) (by omega)
      have hrc : R.rc (r + 1) i = newRec (R.rc r i) (R.lab a) := hr2
      have hust : u ∉ h :: rest := fun h' => huV (IstV u h')
      refine ⟨r + 1, by omega, by omega, Or.inr ⟨h :: rest, insert a VS, insert u V,
        Function.update sc h (s.nx + 1), ?_, by rw [← Ihsc]; exact sum_update_succ sc h⟩⟩
      have hscu : Function.update sc h (s.nx + 1) u = 0 := by
        rw [Function.update_of_ne (Ne.symm hhu)]; exact hI.off u huV
      have hrb : rv R.G h s.nx < R.G.degree u := hback.2
      refine
        { nset := by unfold IsSet; rw [hrc]; simp [newRec, flip, cs, Iset]
          md := by rw [hrc]; rfl
          vis := by
            intro b
            rw [hrc]; simp only [newRec, flip]; rw [testBit_or_pow, cvis]
            simp only [Bool.or_eq_true, decide_eq_true_eq, Finset.mem_insert]
            rw [Ivis b]
            constructor
            · rintro (h1 | h1)
              · exact Or.inr h1
              · exact Or.inl (R.hlab h1).symm
            · rintro (rfl | h1)
              · exact Or.inr rfl
              · exact Or.inl h1
          vsSet := by
            intro b hb
            rcases Finset.mem_insert.1 hb with rfl | hb
            · exact has1.1
            · exact (hvs b hb).1
          hV := by
            intro v
            rw [Finset.mem_insert, hVr v]
            constructor
            · rintro (rfl | ⟨b, hb, hbv⟩)
              · exact ⟨a, Finset.mem_insert_self _ _, by rw [has1.2, hap']⟩
              · exact ⟨b, Finset.mem_insert_of_mem hb, hbv⟩
            · rintro ⟨b, hb, hbv⟩
              rcases Finset.mem_insert.1 hb with rfl | hb
              · left; rw [← hbv, has1.2, hap']
              · right; exact ⟨b, hb, hbv⟩
          chain := by
            rw [hpos2, hrc]
            simp only [newRec, flip]
            rw [crp, cstk]
            simp only [push]
            refine ⟨hrb, hback.1, ?_, ?_, ?_⟩
            · rw [Function.update_self, hrr]
            · intro q hq
              rw [hrr] at hq
              rcases Nat.lt_or_ge q s.nx with hq' | hq'
              · exact Finset.mem_insert_of_mem (Ihscan q hq')
              · rw [show q = s.nx by omega, hu]; exact Finset.mem_insert_self _ _
            · refine chain_mono (Finset.subset_insert _ _) _ _ Ichain (fun v hv => ?_)
              simp only [List.tail_cons] at hv
              rw [Function.update_of_ne (by rintro rfl; exact hhr hv)]
          nodup := by rw [hpos2]; exact List.nodup_cons.2 ⟨hust, Inodup⟩
          stV := by
            rw [hpos2]
            intro v hv
            rcases List.mem_cons.1 hv with rfl | hv
            · exact Finset.mem_insert_self _ _
            · exact Finset.mem_insert_of_mem (IstV v hv)
          hsc := by rw [hpos2, hrc]; simp only [newRec, flip]; exact hscu
          hnx := by rw [hrc]; simp [newRec, flip]
          hscan := by rw [hrc]; simp [newRec, flip]
          closed := by
            rw [hpos2]
            intro v hv hvs'
            have hvu : v ≠ u := by rintro rfl; exact hvs' (by simp)
            have hvh : v ≠ h := by rintro rfl; exact hvs' (by simp)
            have hvV : v ∈ V := (Finset.mem_insert.1 hv).resolve_left hvu
            have hvst : v ∉ h :: rest := fun h' => hvs' (List.mem_cons_of_mem _ h')
            rw [Function.update_of_ne hvh]
            obtain ⟨c1, c2⟩ := Iclosed v hvV hvst
            exact ⟨c1, fun q hq => Finset.mem_insert_of_mem (c2 q hq)⟩
          off := by
            intro v hv
            have hvV : v ∉ V := fun h' => hv (Finset.mem_insert_of_mem h')
            have hvh : v ≠ h := by rintro rfl; exact hvV hhV
            rw [Function.update_of_ne hvh]; exact hI.off v hvV }
  · ---------------- the head is scanned
    have hnxd : s.nx = R.G.degree h := by omega
    have hn' : ¬ (R.lab i, R.rc t i).2.nx < R.G.degree (R.pos t i) := by simp [hs, hh, hn]
    rcases hst : s.stk with _ | ⟨p, ps⟩
    · -- the root is scanned: `V` is closed, impossible
      exfalso
      have hch := Ichain
      rw [hst] at hch
      have hrest : rest = [] := by
        cases rest with
        | nil => rfl
        | cons g rest => simp [Chain] at hch
      have hcl : ∀ v ∈ V, ∀ q, q < R.G.degree v → nb R.G v q ∈ V := by
        intro v hv q hq
        by_cases hvh : v = h
        · subst hvh; exact Ihscan q (by omega)
        · exact (Iclosed v hv (by rw [hrest]; simpa using hvh)).2 q hq
      have hall : ∀ z, z ∈ V := by
        intro z
        have hr := R.hconn h z
        induction hr with
        | refl => exact hhV
        | tail _ hbc ih =>
          obtain ⟨q, hq, hqe⟩ := padj_nb hbc
          rw [← hqe]; exact hcl _ ih q hq
      have h1 : n ≤ V.card := by
        have := Finset.card_le_card (fun z (_ : z ∈ (Finset.univ : Finset (Fin n))) => hall z)
        simpa using this
      have h2 := hI.card_le
      have h3 := R.hkn
      have : 0 < k := Fin.pos i
      omega
    · -- pop
      have hch := Ichain
      rw [hst] at hch
      obtain ⟨g, rest', rfl⟩ : ∃ g rest', rest = g :: rest' := by
        cases rest with
        | nil => simp [Chain] at hch
        | cons g rest' => exact ⟨g, rest', rfl⟩
      obtain ⟨c1, c2, c3, c4, c5⟩ := hch
      have hst' : (R.lab i, R.rc t i).2.stk = p :: ps := by simp [hs, hst]
      rw [out, rule_pop hset1 hsl hm1 hn' hst'] at hp1 hr1
      simp only [hs, hh] at hp1 hr1
      have hpos1 : R.pos (t + 1) i = g := by rw [hp1]; exact c2
      have hrc : R.rc (t + 1) i = { flip s with stk := ps, nx := rv R.G h p + 1 } := hr1
      have hhg : h ∉ g :: rest' := (List.nodup_cons.1 Inodup).1
      have hgh : g ≠ h := by rintro rfl; exact hhg (by simp)
      have hvs := vs_le hI.vsSet (show t ≤ t + 1 by omega)
      have hVr := hV_le hI.vsSet hI.hV (show t ≤ t + 1 by omega)
      have hrv : rv R.G h p < R.G.degree g := by
        have := (nb_back R.G h c1).2; rw [c2] at this; exact this
      refine ⟨t + 1, by omega, by omega, Or.inr ⟨rest', VS, V,
        Function.update sc h (R.G.degree h + 1), ?_, ?_⟩⟩
      · refine
          { nset := by unfold IsSet; rw [hrc]; simp [flip, Iset]
            md := by rw [hrc]; simp [flip, Imd]
            vis := by intro b; rw [hrc]; exact Ivis b
            vsSet := fun b hb => (hvs b hb).1
            hV := hVr
            chain := by
              rw [hpos1, hrc]
              refine chain_mono le_rfl _ _ c5 (fun v hv => ?_)
              simp only [List.tail_cons] at hv
              rw [Function.update_of_ne (by rintro rfl; exact hhg (by simp [hv]))]
            nodup := by rw [hpos1]; exact (List.nodup_cons.1 Inodup).2
            stV := by rw [hpos1]; intro v hv; exact IstV v (List.mem_cons_of_mem _ hv)
            hsc := by rw [hpos1, hrc, Function.update_of_ne hgh, c3]
            hnx := by rw [hpos1, hrc]; simp only; omega
            hscan := by
              rw [hpos1, hrc]; intro q hq; exact c4 q (by simp only at hq; omega)
            closed := by
              rw [hpos1]
              intro v hv hvs'
              by_cases hvh : v = h
              · subst hvh
                rw [Function.update_self]
                exact ⟨rfl, fun q hq => Ihscan q (by omega)⟩
              · rw [Function.update_of_ne hvh]
                exact Iclosed v hv (by simpa [hvh] using hvs')
            off := by
              intro v hv
              rw [Function.update_of_ne (by rintro rfl; exact hv hhV)]; exact hI.off v hv }
      · rw [← hnxd, ← Ihsc]; exact sum_update_succ sc h

/-! ## The start, and the time -/

/-- **The start**: within three rounds an agent that never crashes is settled, or at its first
explore round, with `∑ sc = 0`. -/
theorem init {i : Fin k} (hi : i ∉ R.crashed) :
    ∃ t, t ≤ 3 ∧ (R.IsSet t i ∨ ∃ rest VS V sc, R.EInv i t rest VS V sc ∧ ∑ v, sc v = 0) := by
  have hns0 : ¬ R.IsSet 0 i := by unfold IsSet; rw [R.hinit i]; decide
  obtain ⟨r, -, hr2, hsame, hres⟩ := R.probe_res hi hns0
  rcases hres with hset' | ⟨a, hai, hap, has⟩
  · exact ⟨r + 1, by omega, Or.inl hset'⟩
  obtain ⟨cs, cm, crp, cnx, cvis, cstk⟩ := core_fields (hsame r (Nat.zero_le _) le_rfl).2
  rw [R.hinit i] at cs cm crp cnx cvis cstk
  have hpr : R.pos r i = R.pos 0 i := (hsame r (Nat.zero_le _) le_rfl).1
  have hrset : (R.rc r i).set = false := cs
  have hsl : sLab (obs R.lab (R.pos r) (R.rc r) i) = some (R.lab a) :=
    R.sLab_obs hai (hap.trans hpr.symm) has
  have hv : (R.rc r i).vis.testBit (R.lab a) = false := by rw [cvis]; simp
  obtain ⟨hp2, hr2⟩ := R.hstep r i (Or.inl hi)
  rw [out, rule_new (me := (R.lab i, R.rc r i)) hrset hsl cm hv] at hp2 hr2
  have hpos : R.pos (r + 1) i = R.pos 0 i := by rw [hp2]; exact hpr
  have hrc : R.rc (r + 1) i = newRec (R.rc r i) (R.lab a) := hr2
  have has1 := R.set_le has (r + 1) (by omega)
  refine ⟨r + 1, by omega, Or.inr ⟨[], {a}, {R.pos 0 i}, fun _ => 0, ?_, by simp⟩⟩
  refine
    { nset := by unfold IsSet; rw [hrc]; simp [newRec, flip, hrset]
      md := by rw [hrc]; rfl
      vis := by
        intro b
        rw [hrc]; simp only [newRec, flip]; rw [cvis, testBit_or_pow]
        simp only [Nat.zero_testBit, Bool.false_or, decide_eq_true_eq, Finset.mem_singleton]
        exact ⟨fun h => (R.hlab h).symm, fun h => h ▸ rfl⟩
      vsSet := by intro b hb; rw [Finset.mem_singleton.1 hb]; exact has1.1
      hV := by
        intro v
        simp only [Finset.mem_singleton, exists_eq_left]
        rw [has1.2, hap, eq_comm]
      chain := by
        rw [hrc]; simp only [newRec, flip]; rw [crp, cstk]; trivial
      nodup := by simp
      stV := by rw [hpos]; intro v hv; simpa using hv
      hsc := by rw [hrc]; rfl
      hnx := by rw [hrc]; simp [newRec, flip]
      hscan := by rw [hrc]; simp [newRec, flip]
      closed := by
        rw [hpos]; intro v hv hvs; simp at hv hvs; exact absurd hv hvs
      off := fun _ _ => rfl }

/-- **Every agent that never crashes is settled after `3 + 4 (B + 1)` rounds**, whenever `B`
bounds `∑ sc` at its explore rounds. -/
theorem settled_by {i : Fin k} (hi : i ∉ R.crashed) (B : ℕ)
    (hB : ∀ t rest VS V sc, R.EInv i t rest VS V sc → ∑ v, sc v ≤ B) :
    R.IsSet (3 + 4 * (B + 1)) i := by
  have reach : ∀ N, (∃ t, t ≤ 3 + 4 * N ∧ R.IsSet t i) ∨
      (∃ t rest VS V sc, t ≤ 3 + 4 * N ∧ R.EInv i t rest VS V sc ∧ N ≤ ∑ v, sc v) := by
    intro N
    induction N with
    | zero =>
      obtain ⟨t, ht, h | ⟨rest, VS, V, sc, hI, hsum⟩⟩ := R.init hi
      · exact Or.inl ⟨t, by omega, h⟩
      · exact Or.inr ⟨t, rest, VS, V, sc, by omega, hI, by omega⟩
    | succ N ih =>
      rcases ih with ⟨t, ht, h⟩ | ⟨t, rest, VS, V, sc, ht, hI, hN⟩
      · exact Or.inl ⟨t, by omega, h⟩
      · obtain ⟨t', h1, h2, h | ⟨rest', VS', V', sc', hI', hsum⟩⟩ := hI.step hi
        · exact Or.inl ⟨t', by omega, h⟩
        · exact Or.inr ⟨t', rest', VS', V', sc', by omega, hI', by omega⟩
  rcases reach (B + 1) with ⟨t, ht, h⟩ | ⟨t, rest, VS, V, sc, -, hI, hN⟩
  · exact (R.set_le h _ ht).1
  · have := hB t rest VS V sc hI; omega

/-- The bound in the degrees: `∑ sc ≤ ∑_v deg v + k`. -/
theorem sum_bound_deg {i : Fin k} {t : ℕ} {rest : List (Fin n)} {VS : Finset (Fin k)}
    {V : Finset (Fin n)} {sc : Fin n → ℕ} (hI : R.EInv i t rest VS V sc) :
    ∑ v, sc v ≤ ∑ v, R.G.degree v + k := by
  refine hI.sum_le.trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
  have h1 : ∑ v ∈ V, R.G.degree v ≤ ∑ v, R.G.degree v :=
    Finset.sum_le_sum_of_subset (Finset.subset_univ V)
  have h2 := hI.card_le
  omega

/-- The bound in the team: `∑ sc ≤ k (D + 1)`. -/
theorem sum_bound_team {i : Fin k} {t : ℕ} {rest : List (Fin n)} {VS : Finset (Fin k)}
    {V : Finset (Fin n)} {sc : Fin n → ℕ} (hI : R.EInv i t rest VS V sc) :
    ∑ v, sc v ≤ k * (D + 1) := by
  refine hI.sum_le.trans ?_
  have h1 : ∑ v ∈ V, (R.G.degree v + 1) ≤ ∑ v ∈ V, (D + 1) :=
    Finset.sum_le_sum (fun v _ => by have := R.G.degree_le v; omega)
  rw [Finset.sum_const, smul_eq_mul] at h1
  have h2 := hI.card_le
  have h3 : V.card * (D + 1) ≤ k * (D + 1) := Nat.mul_le_mul_right _ (by omega)
  omega

/-- **The agents that never crash end on distinct nodes and stay there**, from the round
`T = 3 + 4 (B + 1)` on. -/
theorem disperses (B : ℕ)
    (hB : ∀ i t rest VS V sc, R.EInv i t rest VS V sc → ∑ v, sc v ≤ B) :
    (∀ a b, a ∉ R.crashed → b ∉ R.crashed → a ≠ b →
      R.pos (3 + 4 * (B + 1)) a ≠ R.pos (3 + 4 * (B + 1)) b) ∧
    ∀ t, 3 + 4 * (B + 1) ≤ t → ∀ a, a ∉ R.crashed → R.pos t a = R.pos (3 + 4 * (B + 1)) a := by
  have hs : ∀ a, a ∉ R.crashed → R.IsSet (3 + 4 * (B + 1)) a :=
    fun a ha => R.settled_by ha B (hB a)
  refine ⟨fun a b ha hb hab hp => hab (R.uniq _ a b (hs a ha) (hs b hb) hp), ?_⟩
  intro t ht a ha
  exact (R.set_le (hs a ha) t ht).2

end IRun

end MobilityMatters.Survey.Dispersion.IDDFS

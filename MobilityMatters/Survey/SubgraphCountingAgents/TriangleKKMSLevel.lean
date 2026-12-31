module

public import MobilityMatters.Survey.SubgraphCountingAgents.TriangleKKMSInv
public import MobilityMatters.Survey.SubgraphCountingAgents.TriangleKKMSPointers
public import MobilityMatters.Survey.SubgraphCountingAgents.TriangleKKMSUnit

@[expose] public section

/-!
# Token-head rule, piece P8: levels are at most log2 (2n) (I5)

Piece P8 of the contract of hub task #2399 (version 2) for the rule `tkRule`, an **own variant** of
[Kshemkalyani2025NearLinear] Algorithms 1 to 7 with the probing of [Sudo2024NearLinear].  The
statements speak about the rest rounds `rest U = 9 U + 1`, before any token is in pass 3 (`Pre`)
unless they say otherwise.

| source | Lean name | status |
|---|---|---|
| own variant (rule of hub task #6919), piece P8 | `level_le` | PROVED |

**The argument** (own; the papers count the agents of a group).  A level `l` is paid for by
`2 ^ (l - 1)` agents.  The weight `Wt` of a round adds this price over all tokens (held or carried),
over the levels of the zombies and over the graves.  It is `k` at the start (`wt_zero`), and no slot
increases it: the probe changes none of these fields, slot 5 hands tokens over (`wt5`), slot 6
merges two tokens of one level or puts a dead one into a grave (`wt6`), slots 7 and 8 give a grave to one
zombie (`wt78`), and in slot 0 a token takes a zombie of its own level (`wt0`).  The largest group
has a token (`TokInv.max`), so `2 ^ (l - 1) ≤ k = n` for every level `l`.
-/

namespace MobilityMatters.Survey.SubgraphCountingAgents.TriangleKKMSLevel

open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.SubgraphCountingAgents.TriangleSpec
open MobilityMatters.Survey.SubgraphCountingAgents.TrianglePhases
open MobilityMatters.Survey.SubgraphCountingAgents.TriangleKKMSRule
open MobilityMatters.Survey.SubgraphCountingAgents.TriangleKKMSInv
open MobilityMatters.Survey.SubgraphCountingAgents.TriangleKKMSPointers
open MobilityMatters.Survey.SubgraphCountingAgents.TriangleKKMSUnit

variable {w : GraphAgentInstance} {k : ℕ}

/-! ## The weight of a record -/

/-- The price of a token of level `l`. -/
def wT (l : ℕ) : ℕ := 2 ^ (l - 1)

/-- The price of the level `l` of a zombie or of a grave; level 0 is free. -/
def wS (l : ℕ) : ℕ := if l = 0 then 0 else 2 ^ (l - 1)

/-- The weight of a settler: its token and its grave. -/
def ps (s : St) : ℕ := (if s.head = true then wT s.gl else 0) + wS s.grave

/-- The weight of an agent without a home: the token it carries and its level. -/
def pz (s : St) : ℕ := (if s.tk = true then wT s.tl else 0) + wS (if s.role = 0 then 1 else s.lvl)

/-- The weight of a record. -/
def phi (s : St) : ℕ := if s.role = 2 then ps s else pz s

/-- The weight of a round. -/
def Wt (R : PhaseRun tkRule w k) (t : ℕ) : ℕ := ∑ i, phi (rc R t i)

/-- A level costs at most the token of this level. -/
theorem wS_le (l : ℕ) : wS l ≤ wT l := by
  unfold wS wT
  split
  · exact Nat.zero_le _
  · exact le_rfl

/-- A token and a zombie of the same level pay for the next level. -/
theorem wT_succ (l : ℕ) : wT (l + 1) ≤ wT l + wS l := by
  unfold wS wT
  rcases l with _ | l
  · simp
  · simp only [Nat.add_sub_cancel, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      pow_succ]
    omega

/-- The larger of two levels costs at most both. -/
theorem wS_max (a b : ℕ) : wS (max a b) ≤ wS a + wS b := by
  rcases le_total a b with h | h
  · rw [max_eq_right h]; omega
  · rw [max_eq_left h]; omega

/-- The weight of a settler. -/
theorem phi_se {s : St} (h : s.role = 2) : phi s = ps s := by
  unfold phi; exact ite_eq_left h

/-- The weight of an agent without a home. -/
theorem phi_zo {s : St} (h : s.role ≤ 1) : phi s = pz s := by
  unfold phi; exact ite_eq_right (by omega)

/-- A weaker token changes nothing. -/
theorem receive_lt {deg : ℕ} {m : St} {l b : ℕ} {fw : Bool} {p pin : ℕ}
    (h : toLex (l, b) < toLex (m.gl, m.gb)) : receive deg m l b fw p pin = m := by
  have h1 : ¬ glt m.gl m.gb l b = true := fun h' => lt_asymm h (glt_iff.mp h')
  have h2 : ¬ (m.gl = l ∧ m.gb = b) := by
    rintro ⟨rfl, rfl⟩; exact lt_irrefl _ h
  unfold receive
  rw [ite_eq_right h1, ite_eq_right h2]

/-- An arriving token brings at most its price. -/
theorem ps_receive (deg : ℕ) (m : St) (l b : ℕ) (fw : Bool) (p pin : ℕ) :
    ps (receive deg m l b fw p pin) ≤ ps m + wT l := by
  unfold receive
  split
  · split
    · rename_i h
      have h1 : ps (capture m (l + 1) b 0) = wT (l + 1) := rfl
      have h2 : ps m = wT l + wS m.grave := by unfold ps; rw [ite_eq_left h.1, h.2]
      have := wT_succ l
      have := wS_le l
      omega
    · have h1 : ps (capture m l b pin) = wT l := rfl
      omega
  · split
    · rename_i h
      have h2 : wT m.gl + wS m.grave ≤ ps m + wT l := by unfold ps; rw [h.1]; omega
      split <;> exact h2
    · omega

/-! ## Sums over the nodes -/

/-- Two members of a set may exchange weight. -/
theorem sum_two {S : Finset (Fin k)} {f g : Fin k → ℕ} {a b : Fin k} (ha : a ∈ S) (hb : b ∈ S)
    (hab : a ≠ b) (h : f a + f b ≤ g a + g b) (hx : ∀ x ∈ S, x ≠ a → x ≠ b → f x ≤ g x) :
    ∑ x ∈ S, f x ≤ ∑ x ∈ S, g x := by
  have hb' : b ∈ S.erase a := Finset.mem_erase.mpr ⟨hab.symm, hb⟩
  rw [← Finset.add_sum_erase S f ha, ← Finset.add_sum_erase S g ha,
    ← Finset.add_sum_erase _ f hb', ← Finset.add_sum_erase _ g hb']
  have : ∑ x ∈ (S.erase a).erase b, f x ≤ ∑ x ∈ (S.erase a).erase b, g x :=
    Finset.sum_le_sum fun x hx' => by
      have h1 := Finset.mem_erase.mp hx'
      have h2 := Finset.mem_erase.mp h1.2
      exact hx x h2.2 h2.1 h1.1
  omega

/-- It is enough to compare the weights node by node. -/
theorem sum_nodes {n : ℕ} (pos : Fin k → Fin n) {f g : Fin k → ℕ}
    (h : ∀ i, ∑ x ∈ Finset.univ.filter (fun x => pos x = pos i), f x ≤
      ∑ x ∈ Finset.univ.filter (fun x => pos x = pos i), g x) : ∑ x, f x ≤ ∑ x, g x := by
  rw [← Finset.sum_fiberwise Finset.univ pos f, ← Finset.sum_fiberwise Finset.univ pos g]
  refine Finset.sum_le_sum fun v _ => ?_
  by_cases hv : ∃ i, pos i = v
  · obtain ⟨i, rfl⟩ := hv; exact h i
  · rw [Finset.sum_eq_zero fun x hx => absurd ⟨x, (Finset.mem_filter.mp hx).2⟩ hv]
    exact Nat.zero_le _

/-- Membership in the set of the agents of a node. -/
theorem mem_node {n : ℕ} {pos : Fin k → Fin n} {i x : Fin k} :
    x ∈ Finset.univ.filter (fun x => pos x = pos i) ↔ pos x = pos i := by simp

/-! ## The slots -/

/-- **Slot 5** hands tokens over. -/
theorem wt5 (R : PhaseRun tkRule w k) {t : ℕ} (hI : Inv R t) (h9 : t % 9 = 5) :
    Wt R (t + 1) ≤ Wt R t := by
  refine sum_nodes (R.pos t) fun i => ?_
  obtain ⟨j, hj, hji⟩ := hI.rest.host i
  rw [← hji]
  have hjr : (rc R t j).role = 2 := hj
  rcases slot5_node R hI h9 hj with ⟨h, -⟩ |
    ⟨p, fw, u, hh, -, -, ⟨z, hz, hzp, e1, -, h⟩ | ⟨hno, e, e1, -⟩⟩
  · refine Finset.sum_le_sum fun x hx => ?_
    rw [(h x (mem_node.mp hx)).1]
    exact le_rfl
  · have hzr : (rc R t z).role = 1 := hz
    have hjz : j ≠ z := by rintro rfl; omega
    refine sum_two (mem_node.mpr rfl) (mem_node.mpr hzp) hjz ?_ fun x hx hxj hxz => ?_
    · obtain ⟨e, e2, -⟩ := h z hz hzp
      rw [ite_eq_left rfl] at e2
      have a1 : phi (rc R (t + 1) j) = wS (rc R t j).grave := by
        rw [e1, phi_se (by exact hjr)]
        show (0 : ℕ) + wS (rc R t j).grave = _
        omega
      have a2 : phi (rc R (t + 1) z) = wT (rc R t j).gl + wS (rc R t z).lvl := by
        rw [e2, phi_zo (by exact hzr.le)]
        show wT (rc R t j).gl + wS (if (rc R t z).role = 0 then 1 else (rc R t z).lvl) = _
        rw [ite_eq_right (by omega)]
      have a3 : phi (rc R t j) = wT (rc R t j).gl + wS (rc R t j).grave := by
        rw [phi_se hjr]; unfold ps; rw [ite_eq_left hh]
      have a4 : wS (rc R t z).lvl ≤ phi (rc R t z) := by
        rw [phi_zo hzr.le]; unfold pz; rw [ite_eq_right (c := (rc R t z).role = 0) (by omega)]
        omega
      omega
    · have hxp := mem_node.mp hx
      have hxz' : Zo R t x := by
        rcases hI.rest.role x with h' | h'
        · exact absurd (hI.rest.inj x j h' hj hxp) hxj
        · exact h'
      obtain ⟨e, e2, -⟩ := h x hxz' hxp
      rw [ite_eq_right hxz] at e2
      rw [e2]
      exact le_rfl
  · refine Finset.sum_le_sum fun x hx => ?_
    have hxp := mem_node.mp hx
    obtain rfl : x = j := by
      rcases hI.rest.role x with h' | h'
      · exact hI.rest.inj x j h' hj hxp
      · exact absurd hxp (hno x h')
    rw [e1, phi_se hjr, phi_se (by exact hjr)]
    exact le_rfl

/-- **Slot 6**: tokens merge, or go into a grave. -/
theorem wt6 (R : PhaseRun tkRule w k) {T t : ℕ} (hG : Go R T t) (h9 : t % 9 = 6)
    (h2 : ∀ i, Se R T i ∨ Zo R T i) : Wt R (t + 1) ≤ Wt R t := by
  have hzo : ∀ x, Zo R T x → phi (rc R (t + 1) x) ≤ phi (rc R t x) := fun x hx => by
    have : (rc R t x).role ≤ 1 := by rw [hG.role]; exact le_of_eq hx
    rw [(slot6_zo R hG.clk h9 this).1]
    exact le_rfl
  have hr : ∀ x, Se R T x → (rc R t x).role = 2 := fun x hx => by rw [hG.role]; exact hx
  have hho : ∀ x, Se R T x → (rc R t x).away = false → Ho R t x := fun x hx h => ⟨hr x hx, h⟩
  have haw : ∀ x, Se R T x → (rc R t x).away = true →
      (rc R t x).head = true ∧ (rc R t x).tk = true ∧ (rc R t x).tl = (rc R t x).gl := by
    intro x hx ha
    obtain ⟨-, -, -, -, -, h | h⟩ := hG.se x hx
    · rw [ha] at h; simp at h
    · exact ⟨h.2.1, h.2.2.1, h.2.2.2.1⟩
  have hvis : ∀ x, Se R T x → (rc R t x).away = true → phi (rc R (t + 1) x) ≤ phi (rc R t x) := by
    intro x hx ha
    rcases (slot6_visitor R hG h9 hx ha).2 with ⟨-, e, e1⟩ | ⟨j, -, -, e, e1⟩
    · rw [e1, phi_se (hr x hx), phi_se (by exact hr x hx)]
      exact le_rfl
    · have a1 : phi (rc R t x) = wT (rc R t x).gl + wS (rc R t x).grave := by
        rw [phi_se (hr x hx)]; unfold ps; rw [ite_eq_left (haw x hx ha).1]
      rw [e1, a1, phi_se (by exact hr x hx)]
      show (0 : ℕ) + wS (if dies6 (al R t x) (ag R t j) = true then (rc R t x).gl
        else (rc R t x).grave) ≤ _
      have := wS_le (rc R t x).gl
      split <;> omega
  refine sum_nodes (R.pos t) fun i => ?_
  by_cases hs : ∃ s, Ho R t s ∧ R.pos t s = R.pos t i
  swap
  · refine Finset.sum_le_sum fun x hx => ?_
    have hxp := mem_node.mp hx
    rcases h2 x with h | h
    · cases ha : (rc R t x).away with
      | true => exact hvis x h ha
      | false => exact absurd ⟨x, hho x h ha, hxp⟩ hs
    · exact hzo x h
  obtain ⟨s, hs, hsi⟩ := hs
  rw [← hsi]
  have hsr : (rc R t s).role = 2 := hs.1
  have hoth : ∀ x, R.pos t x = R.pos t s → x ≠ s → phi (rc R (t + 1) x) ≤ phi (rc R t x) := by
    intro x hxp hxs
    rcases h2 x with h | h
    · cases ha : (rc R t x).away with
      | true => exact hvis x h ha
      | false => exact absurd (hG.ho_unique (hho x h ha) hs hxp) hxs
    · exact hzo x h
  have hsame : phi (rc R (t + 1) s) ≤ phi (rc R t s) →
      ∑ x ∈ Finset.univ.filter (fun x => R.pos t x = R.pos t s), phi (rc R (t + 1) x) ≤
        ∑ x ∈ Finset.univ.filter (fun x => R.pos t x = R.pos t s), phi (rc R t x) := fun h =>
    Finset.sum_le_sum fun x hx => by
      by_cases hxs : x = s
      · rw [hxs]; exact h
      · exact hoth x (mem_node.mp hx) hxs
  rcases (slot6_home R hG.clk h9 hs).2 with ⟨-, e1⟩ | ⟨b, hb, hba, hbt, hbp, -, e1⟩
  · exact hsame (by rw [e1]; exact le_rfl)
  by_cases hlt : toLex ((rc R t b).tl, (rc R t b).tb) < toLex ((rc R t s).gl, (rc R t s).gb)
  · exact hsame (by rw [e1, receive_lt (m := tick (rc R t s)) hlt]; exact le_rfl)
  have hbs : s ≠ b := by rintro rfl; rw [hs.2] at hba; simp at hba
  have hbT : Se R T b := by
    show (rc R T b).role = 2
    rw [← hG.role]; exact hb
  refine sum_two (mem_node.mpr rfl) (mem_node.mpr hbp) hbs ?_ fun x hx hxs _ =>
    hoth x (mem_node.mp hx) hxs
  have a1 : phi (rc R (t + 1) s) ≤ phi (rc R t s) + wT (rc R t b).gl := by
    have hk := (receive_keep (w.G.degree (R.pos t s)) (tick (rc R t s)) (rc R t b).tl
      (rc R t b).tb (rc R t b).tf (rc R t b).tp (rc R t b).entry).1
    rw [e1, phi_se (hk.trans hsr), phi_se hsr, ← (haw b hbT hba).2.2]
    exact ps_receive _ (tick (rc R t s)) _ _ _ _ _
  have a2 : phi (rc R t b) = wT (rc R t b).gl + wS (rc R t b).grave := by
    rw [phi_se hb]; unfold ps; rw [ite_eq_left (haw b hbT hba).1]
  have a3 : phi (rc R (t + 1) b) = wS (rc R t b).grave := by
    rcases (slot6_visitor R hG h9 hbT hba).2 with ⟨h, -⟩ | ⟨j, hj, hjp, e, e2⟩
    · exact absurd hbp.symm (h s hs)
    · obtain rfl : j = s := hG.ho_unique hj hs (hjp.trans hbp)
      have hd : ¬ dies6 (al R t b) (ag R t j) = true := by
        intro hd
        unfold dies6 at hd
        rw [Bool.and_eq_true] at hd
        have hd := hd.2
        cases hb6 : best6 (al R t b) with
        | none => rw [hb6] at hd; simp at hd
        | some y =>
          rw [hb6] at hd
          have hy : toLex (y.2.tl, y.2.tb) < toLex ((rc R t j).gl, (rc R t j).gb) := glt_iff.mp hd
          have hm : ag R t b ∈ (al R t b).filter fun a => awayS a && a.2.tk := by
            refine List.mem_filter.mpr ⟨(mem_al R).mpr ⟨b, rfl, rfl⟩, ?_⟩
            rw [Bool.and_eq_true]
            exact ⟨(awayS_ag R).mpr ⟨hb, hba⟩, hbt⟩
          exact hlt (lt_of_le_of_lt
            (pick_max (fun a => toLex (a.2.tl, a.2.tb)) tokGt_iff hb6 _ hm) hy)
      rw [e2, phi_se (by exact hb), ite_eq_right hd]
      show (0 : ℕ) + wS (rc R t b).grave = _
      omega
  omega

/-- The entry port has no weight. -/
theorem phi_step (R : PhaseRun tkRule w k) {t : ℕ} {i : Fin k} (hr : (rc R t i).role ≠ 3) :
    phi (rc R (t + 1) i) = phi (co R t i).1 := by
  rcases step_any R hr with ⟨e1, -⟩ | ⟨e, e1, -⟩
  · rw [e1]
  · rw [e1]; rfl

/-- **Slots 7 and 8**: one zombie takes the grave. -/
theorem wt78 (R : PhaseRun tkRule w k) {t : ℕ} {aw : Prop} (hM : Mid R t aw)
    (h9 : t % 9 = 7 ∨ t % 9 = 8) : Wt R (t + 1) ≤ Wt R t := by
  have h3 : ∀ x, (rc R t x).role ≠ 3 := fun x => by have := hM.role x; omega
  have hse : ∀ x, Se R t x → phi (rc R (t + 1) x) = (if (rc R t x).head = true then
      wT (rc R t x).gl else 0) + wS (if (rc R t x).head = false ∧ (al R t x).any isZ = true then 0
        else (rc R t x).grave) := by
    intro x hx
    have hc := co78 R hM h9 x
    unfold slot78 at hc
    rw [ite_eq_left ((isS_ag R).mpr hx), settle78_eq (hM.se x hx).2.1] at hc
    rw [phi_step R (h3 x), hc, phi_se (by exact hx)]
    rfl
  have hsle : ∀ x, Se R t x → phi (rc R (t + 1) x) ≤ phi (rc R t x) := by
    intro x hx
    rw [hse x hx, phi_se hx]
    unfold ps
    split <;> split <;> simp [wS]
  have hle : ∀ x, (rc R t x).role ≤ 1 ∨ Se R t x := fun x => by
    have := hM.role x; unfold Se; omega
  refine sum_nodes (R.pos t) fun i => ?_
  have hz : ∀ x, R.pos t x = R.pos t i → (rc R t x).role ≤ 1 →
      co R t x = match psi (al R t i) with
        | none => (tick (rc R t x), 0)
        | some s =>
          if s.2.head = true ∨ ((al R t i).filter isZ).any (fun a => a.2.tk) = true then
            (tick (rc R t x), 0)
          else ({ tick (rc R t x) with lvl := lvl78 (ag R t x) (al R t i) s },
            if (rc R t x).clk % 9 = 8 ∨ weak78 (al R t i) s = true then s.2.nxt else 0) := by
    intro x hxp hx
    have hc := co78 R hM h9 x
    unfold slot78 at hc
    rw [ite_eq_right (by rw [isS_ag]; unfold Se; omega), al_congr R hxp] at hc
    exact hc
  have hall : (∀ x, R.pos t x = R.pos t i → (rc R t x).role ≤ 1 →
      phi (rc R (t + 1) x) ≤ phi (rc R t x)) →
      ∑ x ∈ Finset.univ.filter (fun x => R.pos t x = R.pos t i), phi (rc R (t + 1) x) ≤
        ∑ x ∈ Finset.univ.filter (fun x => R.pos t x = R.pos t i), phi (rc R t x) := fun h =>
    Finset.sum_le_sum fun x hx => by
      rcases hle x with h' | h'
      · exact h x (mem_node.mp hx) h'
      · exact hsle x h'
  cases hps : psi (al R t i) with
  | none =>
    refine hall fun x hxp hx => ?_
    have hc := hz x hxp hx
    rw [hps] at hc
    rw [phi_step R (h3 x), hc]
    exact le_rfl
  | some s =>
    obtain ⟨j, hj, rfl, hh⟩ := psi_some R hps
    rw [hps] at hz
    dsimp only at hz
    by_cases hb : (ag R t j).2.head = true ∨
        ((al R t i).filter isZ).any (fun a => a.2.tk) = true
    · refine hall fun x hxp hx => ?_
      have hc := hz x hxp hx
      rw [ite_eq_left hb] at hc
      rw [phi_step R (h3 x), hc]
      exact le_rfl
    have hz := fun x hxp hx => (hz x hxp hx).trans (ite_eq_right hb)
    rw [not_or] at hb
    have hjh : (rc R t j).head = false := by simpa [ag] using hb.1
    cases hpk : pick labLt ((al R t i).filter isZ) with
    | none =>
      refine hall fun x hxp hx => ?_
      have : ag R t x ∈ (al R t i).filter isZ :=
        List.mem_filter.mpr ⟨(mem_al R).mpr ⟨x, hxp, rfl⟩, (isZ_ag R).mpr hx⟩
      rw [pick_none hpk] at this
      simp at this
    | some y =>
      have hy := List.mem_filter.mp (pick_mem hpk)
      obtain ⟨y, hyp, rfl⟩ := (mem_al R).mp hy.1
      have hyr := (isZ_ag R).mp hy.2
      have hjr : (rc R t j).role = 2 := hh.1
      have hjy : j ≠ y := by rintro rfl; omega
      refine sum_two (mem_node.mpr hj) (mem_node.mpr hyp) hjy ?_ fun x hx _ hxy => ?_
      · have a1 : phi (rc R (t + 1) j) = 0 := by
          have : (al R t j).any isZ = true :=
            List.any_eq_true.mpr ⟨ag R t y, (mem_al R).mpr ⟨y, hyp.trans hj.symm, rfl⟩, hy.2⟩
          rw [hse j hh.1]
          simp [hjh, this, wS]
        have a2 : phi (rc R t j) = wS (rc R t j).grave := by
          rw [phi_se hjr]; unfold ps; rw [hjh]; simp
        have hl : lvl78 (ag R t y) (al R t i) (ag R t j) =
            max (rc R t y).lvl (rc R t j).grave := by
          unfold lvl78; rw [hpk]; exact ite_eq_left rfl
        have a3 : phi (rc R (t + 1) y) ≤ phi (rc R t y) + wS (rc R t j).grave := by
          rw [phi_step R (h3 y), hz y hyp hyr, hl, phi_zo hyr, phi_zo (by exact hyr)]
          show (if (rc R t y).tk = true then wT (rc R t y).tl else 0) +
            wS (if (rc R t y).role = 0 then 1 else max (rc R t y).lvl (rc R t j).grave) ≤ _
          unfold pz
          have := wS_max (rc R t y).lvl (rc R t j).grave
          by_cases h0 : (rc R t y).role = 0
          · simp only [h0, ↓reduceIte]; omega
          · simp only [h0, ↓reduceIte]; omega
        omega
      · have hxp := mem_node.mp hx
        rcases hle x with h' | h'
        · have hl : lvl78 (ag R t x) (al R t i) (ag R t j) = (rc R t x).lvl := by
            unfold lvl78; rw [hpk]
            exact ite_eq_right fun h => hxy (ag_inj R (Option.some.inj h)).symm
          rw [phi_step R (h3 x), hz x hxp h', hl]
          exact le_rfl
        · exact hsle x h'

/-- The level after the comparison of slot 0 costs at most the weight before; the carrier of the
surviving token moreover gives the price of the token away. -/
theorem lev0_le (R : PhaseRun tkRule w k) {t : ℕ} {x : Fin k} (l : List Ag)
    (hx : (rc R t x).role ≤ 1) : wS (lev0 l (ag R t x)) ≤ phi (rc R t x) ∧
      ((rc R t x).tk = true → winner0 l (ag R t x) = true →
        wS (lev0 l (ag R t x)) + wT (rc R t x).tl ≤ phi (rc R t x)) := by
  have hp : phi (rc R t x) = (if (rc R t x).tk = true then wT (rc R t x).tl else 0) +
      wS (el (ag R t x)) := phi_zo hx
  have hl : lev0 l (ag R t x) = if (rc R t x).tk = true ∧ winner0 l (ag R t x) = false then
      max (el (ag R t x)) (rc R t x).tl else el (ag R t x) := rfl
  rw [hp, hl]
  constructor
  · have h1 := wS_max (el (ag R t x)) (rc R t x).tl
    have h2 := wS_le (rc R t x).tl
    split
    · rename_i h; rw [ite_eq_left h.1]; omega
    · omega
  · intro h1 h2
    rw [ite_eq_left h1, h2]
    simp only [Bool.true_eq_false, and_false, ↓reduceIte]
    omega

/-- **Slot 0, first half**: the settler of a node with the arrived token, and the levels of the
others, cost at most the weight of the node. -/
theorem wt0_own (R : PhaseRun tkRule w k) {t : ℕ} (hM : Mid R t True) {o : Fin k} {m : St}
    (N : Nod R t o m)
    (hC : (rc R t o).role = 0 ∨ (∃ j, Se R t j ∧ R.pos t j = R.pos t o) ∨
      ∃ z, Cy R t z ∧ R.pos t z = R.pos t o) :
    ∑ x ∈ Finset.univ.filter (fun x => R.pos t x = R.pos t o),
        (if x = o then ps m else wS (lev0 (al R t o) (ag R t x))) ≤
      ∑ x ∈ Finset.univ.filter (fun x => R.pos t x = R.pos t o), phi (rc R t x) := by
  have hoth : ∀ x, R.pos t x = R.pos t o → x ≠ o →
      (if x = o then ps m else wS (lev0 (al R t o) (ag R t x))) ≤ phi (rc R t x) := by
    intro x hxp hxo
    rw [ite_eq_right hxo]
    exact (lev0_le R _ (N.oth x hxp hxo).1).1
  have hone : ps m ≤ phi (rc R t o) →
      ∑ x ∈ Finset.univ.filter (fun x => R.pos t x = R.pos t o),
        (if x = o then ps m else wS (lev0 (al R t o) (ag R t x))) ≤
      ∑ x ∈ Finset.univ.filter (fun x => R.pos t x = R.pos t o), phi (rc R t x) := fun h =>
    Finset.sum_le_sum fun x hx => by
      by_cases hxo : x = o
      · rw [ite_eq_left hxo, hxo]; exact h
      · exact hoth x (mem_node.mp hx) hxo
  have htwo : ∀ b, R.pos t b = R.pos t o → b ≠ o → (rc R t b).tk = true →
      winner0 (al R t o) (ag R t b) = true → ps m ≤ phi (rc R t o) + wT (rc R t b).tl →
      ∑ x ∈ Finset.univ.filter (fun x => R.pos t x = R.pos t o),
        (if x = o then ps m else wS (lev0 (al R t o) (ag R t x))) ≤
      ∑ x ∈ Finset.univ.filter (fun x => R.pos t x = R.pos t o), phi (rc R t x) := by
    intro b hbp hbo hbt hw h
    refine sum_two (mem_node.mpr rfl) (mem_node.mpr hbp) hbo.symm ?_ fun x hx hxo _ =>
      hoth x (mem_node.mp hx) hxo
    rw [ite_eq_left rfl, ite_eq_right hbo]
    have := (lev0_le R (al R t o) (N.oth b hbp hbo).1).2 hbt hw
    omega
  have h := N.own
  unfold owner0 at h
  cases hps : psi (al R t o) with
  | some s =>
    obtain ⟨j, hj, rfl, hho⟩ := psi_some R hps
    rw [hps] at h
    rcases best0_spec R t o with ⟨hb0, -⟩ | ⟨b, hb0, hbp, hbr, hbt, -⟩
    · rw [hb0] at h
      have h := Option.some.inj h
      obtain rfl : j = o := R.hlab (congrArg Prod.fst h)
      obtain rfl : rc R t j = m := congrArg Prod.snd h
      exact hone (phi_se hho.1).ge
    · rw [hb0] at h
      have h := Option.some.inj h
      obtain rfl : j = o := R.hlab (congrArg Prod.fst h)
      have hm : receive (w.G.degree (R.pos t j)) (rc R t j) (rc R t b).tl (rc R t b).tb
        (rc R t b).tf (rc R t b).tp (rc R t b).entry = m := congrArg Prod.snd h
      by_cases hlt : toLex ((rc R t b).tl, (rc R t b).tb) < toLex ((rc R t j).gl, (rc R t j).gb)
      · rw [receive_lt hlt] at hm
        subst hm
        exact hone (phi_se hho.1).ge
      · have hjr : (rc R t j).role = 2 := hho.1
        refine htwo b hbp (by rintro rfl; omega) hbt ?_ ?_
        · unfold winner0
          rw [hb0]
          simp only [beq_self_eq_true, Bool.and_true]
          unfold alive0
          rw [hps]
          have : glt (rc R t b).tl (rc R t b).tb (rc R t j).gl (rc R t j).gb = false := by
            rw [← Bool.not_eq_true, glt_iff]; exact hlt
          show (!glt (rc R t b).tl (rc R t b).tb (rc R t j).gl (rc R t j).gb) = true
          rw [this]; rfl
        · rw [← hm, phi_se hjr]
          exact ps_receive _ _ _ _ _ _ _
  | none =>
    have hns : ∀ j, R.pos t j = R.pos t o → ¬ Se R t j := fun j hj hs =>
      psi_none R hps hj ⟨hs, hM.away trivial j hs⟩
    have hor : (rc R t o).role ≤ 1 := by
      have h1 := hM.role o
      have h2 := hns o rfl
      unfold Se at h2; omega
    rw [hps] at h
    dsimp only at h
    split at h
    · simp at h
    · have hm := congrArg Prod.snd (Option.some.inj h)
      dsimp only at hm
      rcases best0_spec R t o with ⟨hb0, hno⟩ | ⟨b, hb0, hbp, hbr, hbt, -⟩
      · rw [hb0] at hm
        have h1 : ps m = 1 := by rw [← hm]; rfl
        refine hone ?_
        rcases hC with h0 | ⟨j, hj, hjp⟩ | ⟨z, hz, hzp⟩
        · rw [h1, phi_zo hor]
          unfold pz
          rw [ite_eq_left h0]
          have : wS 1 = 1 := rfl
          omega
        · exact absurd hj (hns j hjp)
        · have := hz.2
          rw [hno z hzp hz.1] at this; simp at this
      · rw [hb0] at hm
        have h1 : ps m = wT (rc R t b).tl := by rw [← hm]; rfl
        by_cases hbo : b = o
        · subst hbo
          refine hone ?_
          rw [h1, phi_zo hor]
          unfold pz
          rw [ite_eq_left hbt]
          omega
        · refine htwo b hbp hbo hbt ?_ (by omega)
          unfold winner0
          rw [hb0]
          simp only [beq_self_eq_true, Bool.and_true]
          unfold alive0
          rw [hps]

/-- The end of a pass has no weight. -/
theorem ps_endpass (deg : ℕ) (m : St) : ps (endpass deg m) = ps m := by
  unfold endpass
  split
  · split <;> rfl
  · rfl

/-- **Slot 0**: a new settler pays with its level, and a token rises with a zombie of its level. -/
theorem wt0 (R : PhaseRun tkRule w k) {t : ℕ} (hM : Mid R t True) (h9 : t % 9 = 0)
    (hC : ∀ a, (rc R t a).role = 0 ∨ (∃ j, Se R t j ∧ R.pos t j = R.pos t a) ∨
      ∃ z, Cy R t z ∧ R.pos t z = R.pos t a) : Wt R (t + 1) ≤ Wt R t := by
  refine sum_nodes (R.pos t) fun i => ?_
  obtain ⟨o, m, hoi, N⟩ := exists_nod hM h9 i
  rw [← hoi]
  refine le_trans ?_ (wt0_own R hM N (hC o))
  have ho : phi (rc R (t + 1) o) = ps (levelup (mate0 (al R t o) (R.lab o, m)) m) := by
    rw [N.new, phi_se rfl]
    exact ps_endpass (w.G.degree (R.pos t o)) _
  have hx : ∀ x, R.pos t x = R.pos t o → x ≠ o → phi (rc R (t + 1) x) =
      wS (if (mate0 (al R t o) (R.lab o, m)).map Prod.fst = some (R.lab x) then 0
        else lev0 (al R t o) (ag R t x)) := by
    intro x hxp hxo
    rw [(N.oth x hxp hxo).2, phi_zo le_rfl]
    show (0 : ℕ) + wS _ = _
    rw [Nat.zero_add]
    rfl
  cases hmt : mate0 (al R t o) (R.lab o, m) with
  | none =>
    rw [hmt] at ho hx
    refine Finset.sum_le_sum fun x hx' => ?_
    by_cases hxo : x = o
    · rw [ite_eq_left hxo, hxo, ho]; exact le_rfl
    · rw [ite_eq_right hxo, hx x (mem_node.mp hx') hxo]
      simp
  | some a =>
    rw [hmt] at ho hx
    have hh : m.head = true :=
      mate0_head (l := al R t o) (p := (R.lab o, m)) (by rw [hmt]; simp)
    unfold mate0 at hmt
    rw [ite_eq_left (by exact hh)] at hmt
    have ha := List.mem_filter.mp (pick_mem hmt)
    obtain ⟨y, hyp, rfl⟩ := (mem_al R).mp ha.1
    have ha2 := ha.2
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at ha2
    have hyo : y ≠ o := by rintro rfl; exact ha2.1.2 rfl
    refine sum_two (mem_node.mpr rfl) (mem_node.mpr hyp) hyo.symm ?_ fun x hx' hxo hxy => ?_
    · rw [ite_eq_left rfl, ite_eq_right hyo, ho, hx y hyp hyo, ha2.2]
      have h1 : ps (levelup (some (ag R t y)) m) = wT (m.gl + 1) := rfl
      have h2 : ps m = wT m.gl + wS m.grave := by unfold ps; rw [ite_eq_left hh]
      have h3 : Option.map Prod.fst (some (ag R t y)) = some (R.lab y) := rfl
      have h4 : wS 0 = 0 := rfl
      have h5 := wT_succ m.gl
      rw [h1, h2, ite_eq_left h3, h4]
      show wT (m.gl + 1) + 0 ≤ wT m.gl + wS m.grave + wS m.gl
      omega
    · have h3 : ¬ Option.map Prod.fst (some (ag R t y)) = some (R.lab x) := fun h =>
        hxy (R.hlab (Option.some.inj h)).symm
      rw [ite_eq_right hxo, hx x (mem_node.mp hx') hxo, ite_eq_right h3]

/-! ## The runs -/

/-- The records at the start. -/
theorem rc_zero (R : PhaseRun tkRule w k) (h0 : Start R) (i : Fin k) : rc R 0 i = {} := by
  unfold rc; rw [h0 i]; exact dec_zero

/-- The weight at the start is the number of agents. -/
theorem wt_zero (R : PhaseRun tkRule w k) (h0 : Start R) : Wt R 0 = k := by
  have : ∀ i, phi (rc R 0 i) = 1 := fun i => by rw [rc_zero R h0 i]; rfl
  unfold Wt
  simp [this]

/-- **The weight never exceeds the number of agents** at a rest round. -/
theorem wt_rest (R : PhaseRun tkRule w k) (h0 : Start R) : ∀ {U : ℕ}, Pre R U → Wt R (rest U) ≤ k
  | 0, _ => (wt0 R (start_mid R h0) rfl fun a => Or.inl (by rw [rc_zero R h0 a])).trans
      (wt_zero R h0).le
  | U + 1, hU => by
    have ih := wt_rest R h0 (U := U) fun V hV => hU V (Nat.lt_succ_of_lt hV)
    obtain ⟨F, -, hf⟩ := fr_unit R h0 hU
    have h9 := F.h9
    have e0 : Wt R (rest U + 4) = Wt R (rest U) :=
      Finset.sum_congr rfl fun i _ => fr_get (hf i) phi fun _ => rfl
    have e1 := wt5 R F.inv h9
    have e2 := wt6 R F.go (by omega) F.inv.rest.role
    have e3 := wt78 R F.m2 (Or.inl (by omega))
    have e4 := wt78 R F.m3 (Or.inr (by omega))
    obtain ⟨r, hc⟩ := F.c4
    have e5 := wt0 R F.m4 (by omega) fun a => by
      by_cases ha : Se R (rest U + 4 + 1 + 1 + 1 + 1) a
      · exact Or.inr (Or.inl ⟨a, ha, rfl⟩)
      · rcases (hc.zo a ha).2 with ⟨j, h1, h2, -⟩ | ⟨z, h1, h2, -⟩
        · exact Or.inr (Or.inl ⟨j, h1, h2⟩)
        · exact Or.inr (Or.inr ⟨z, h1, h2⟩)
    rw [rest_succ]
    omega

/-- Levels are at least 1. -/
theorem one_le_gl (R : PhaseRun tkRule w k) (h0 : Start R) : ∀ {U : ℕ}, Pre R U → ∀ i,
    Se R (rest U) i → 1 ≤ (rc R (rest U) i).gl
  | 0, _, i, hi => by
    obtain ⟨m, N⟩ := nod_se (start_mid R h0) rfl hi
    have hs : ∀ j, Se R 0 j → (rc R 0 j).grave ≤ (rc R 0 j).gl := fun j _ => by
      rw [rc_zero R h0 j]
    have := (owner0_more R i hs N.own).2.2.2 fun x => by rw [rc_zero R h0 x]; exact ⟨rfl, rfl⟩
    exact this.trans N.res.2.2.1
  | U + 1, hU, i, hi => by
    have hU' : Pre R U := fun V hV => hU V (Nat.lt_succ_of_lt hV)
    rcases (rest_inv R h0 hU').role i with h | h
    · exact (one_le_gl R h0 hU' i h).trans (gl_mono (home_mono R h0 hU h).2.2)
    · obtain ⟨j, hj, -, hg, -⟩ := fill R h0 hU h hi
      exact (one_le_gl R h0 hU' j hj.1).trans (gl_mono hg)

/-- Levels are at least 1 and at most `log2 (2 n)`. -/
theorem level_le (R : PhaseRun tkRule w k) (h0 : Start R) {U : ℕ} (hU : Pre R U) {i : Fin k}
    (hi : Se R (rest U) i) :
    1 ≤ (rc R (rest U) i).gl ∧ 2 ^ (rc R (rest U) i).gl ≤ 2 * w.n := by
  refine ⟨one_le_gl R h0 hU i hi, ?_⟩
  have hI := inv_rest R h0 hU
  obtain ⟨x, hx, hg⟩ := hI.tok.max i hi
  have hx : Hd R (rest U) x := by
    rcases hx with h | h
    · exact h
    · have := (hI.rest.calm x).2.1
      rw [h.2] at this; simp at this
  rw [tg_se R hx.1] at hg
  have h1 : (rc R (rest U) i).gl ≤ (rc R (rest U) x).gl := gl_mono hg
  have h2 : phi (rc R (rest U) x) ≤ Wt R (rest U) :=
    Finset.single_le_sum (f := fun i => phi (rc R (rest U) i)) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ x)
  have h3 : wT (rc R (rest U) x).gl ≤ phi (rc R (rest U) x) := by
    rw [phi_se hx.1]; unfold ps; rw [ite_eq_left hx.2]; omega
  have h4 := wt_rest R h0 hU
  have h5 : 2 ^ (rc R (rest U) x).gl ≤ 2 * wT (rc R (rest U) x).gl := by
    unfold wT
    rw [← pow_succ']
    exact Nat.pow_le_pow_right (by omega) (by omega)
  have h6 := Nat.pow_le_pow_right (n := 2) (by omega) h1
  have h7 := R.hkn
  omega

end MobilityMatters.Survey.SubgraphCountingAgents.TriangleKKMSLevel

module

public import MobilityMatters.Survey.BlackHoleSearch.TokensProtocolImplementation

@[expose] public section

/-!
# Dobrev et al. (2013), Lemma 14 (p. 43), Grab-Token (Alg. 5, p. 36): tokens on links into the black hole and lost tokens are at most the doomed agents

Piece of hub #3255 (`TokensLivelockDepGrab.dobrev_grab_departures_stop`), which is proved from
this stub and its three siblings. Source: Dobrev, Flocchini, Kralovic, Santoro, TCS 472 (2013)
[Dobrev2013Tokens]. Protocol `TokensProtocolImplementation.dobrevProtocol w` (hub #16 as repaired
by #3112) in the native semantics of `TokenPlaces.lean`.

Proof: completely unconditional induction on `Reachable` (no dependency on unproved safety stubs)
for the accounting invariant `BhInv`:
1. every agent carries at most one token (`∀ j, c.resources.carry j ≤ 1`);
2. `c.resources.lost + ∑_{j in transit into Bh} carry j + ∑_{z into Bh} places (z.1, some z.2) ≤ |Doomed|`,
   where `Doomed` are agents that are dead or in transit on a link into `Bh`.

Every port put of `dobrevProtocol` comes from `cs0` and simultaneously departs through that valid
port (`dobrev_port_put_go`). Thus at a node or arrival step of a non-doomed agent `i`:
- if `i` does not enter a link into `Bh`, no Bh-port receives a token (`dobrev_port_put_go`),
  `lost` and the transit-into-Bh carry sum are unchanged, and `|Doomed|` does not shrink;
- if `i` enters a link into `Bh`, `|Doomed|` grows by `1`; either `i` puts a token on that port
  (so `places` grows by `1` and `carry i = 0`, total LHS `+1`) or it does not put on any Bh-port
  (so `places` on Bh-ports does not grow and `carry i ≤ 1`, total LHS `≤ +1`).
At `Step.death`, `i` moves from transit-into-Bh to dead (`|Doomed|` unchanged), and `carry i`
transfers identically from the transit-into-Bh carry sum into `lost` (LHS unchanged).

| Source | Lean name | Status |
|---|---|---|
| Lemma 9 (p. 40) and R1 (p. 32): a token on a link into Bh is the token of the agent that went over it (cautious step), so lost tokens plus Bh-port tokens are at most the dead agents plus those in transit into Bh | `dobrev_bh_port_tokens_le_doomed` | PROVED |
| R1 (p. 32): every port put of `dobrevProtocol` comes from `cs0` and departs through that valid port | `step1_port_put_go`, `exec_port_put_go`, `dobrev_port_put_go` | PROVED |
| Unconditional accounting invariant on reachable configurations | `BhInv`, `bhInv_comp`, `bhInv_reachable` | PROVED |
-/

namespace MobilityMatters.Survey.BlackHoleSearch.TokensLivelockGrabBhPorts
open MobilityMatters.Assemble.BlackHole
open MobilityMatters.Papers.BlackHoleModel hiding Protocol
open TokenPlaces TokensProtocolImplementation

/-! ## Every port put departs through that port (R1 / `cs0`) -/

/-- R1 (p. 32), one frame: the only frame of `step1` whose result puts a token on a port is
`cs0 l ini` (the cautious step, `TokensProtocolImplementation.lean:386`), and it moves through the
same port `l` in the same atomic step. Hence any `.act` result of `step1` with operation
`some (true, some l)` has action `.go l`. Used by `exec_port_put_go`. -/
theorem step1_port_put_go (N Δ : ℕ) (v : NView) (m : Mem) (fr : Fr) {l : ℕ} {a : GAct}
    {wf : List (Option ℕ)} {m' : Mem}
    (h : step1 N Δ v m fr = .act (some (true, some l)) a wf m') : a = .go l := by
  cases fr <;> simp only [step1] at h <;> (repeat' split at h) <;> simp_all
  obtain ⟨rfl, rfl, -, -⟩ := h
  rfl

/-- R1 (p. 32), through the interpreter: `exec` with any fuel `f` runs control frames until a
frame returns `.act`, so a port put `some (true, some l)` it returns comes from one `step1`
frame and, by `step1_port_put_go`, has action `.go l`. Induction on the fuel; fuel `0` and the
empty stack return no operation. -/
theorem exec_port_put_go (N Δ : ℕ) (v : NView) : ∀ (f : ℕ) (m : Mem) {l : ℕ} {a : GAct}
    {wf : List (Option ℕ)} {m' : Mem},
    exec N Δ v f m = .act (some (true, some l)) a wf m' → a = .go l
  | 0, _, _, _, _, _, h => by simp [exec] at h
  | f + 1, m, l, a, wf, m', h => by
    unfold exec at h
    rcases hs : m.stk with _ | ⟨fr, rest⟩
    · simp [hs] at h
    · rw [hs] at h
      dsimp only at h
      rcases hr : step1 N Δ v { m with stk := rest } fr with ⟨o, a0, wf0, m0⟩ | m0 | ⟨g, m0⟩
      · rw [hr] at h
        injection h with ho ha _ _
        subst ho ha
        exact step1_port_put_go N Δ v _ fr hr
      · rw [hr] at h
        exact exec_port_put_go N Δ v f m0 h
      · rw [hr] at h; cases h

/-- Typing at the port bound `D` does not change a port put: if `convOp D o` is the put on port
`p : Fin D`, then the natural-number operation `o` is the put on port `p.val`. Used by
`dobrev_port_put_go` to read the core rule's operation back from the typed reply. -/
theorem convOp_port_put {D : ℕ} {o : Option (Bool × Option ℕ)} {p : Fin D}
    (h : convOp D o = some (true, some p)) : o = some (true, some p.val) := by
  rcases o with _ | ⟨fl, _ | l⟩
  · simp [convOp] at h
  · simp [convOp, convPlace] at h
  · by_cases hl : l < D
    · simp only [convOp, convPlace, hl, ↓reduceDIte, Option.some.injEq, Prod.mk.injEq,
        Option.some.injEq] at h
      obtain ⟨rfl, hp⟩ := h
      rw [← hp]
    · simp [convOp, convPlace, hl] at h

/-- A port put requested by `dobrevProtocol` always moves through that valid port. -/
theorem dobrev_port_put_go (w : GraphInst) (s : ℕ) (v : LocalView w.D) (p : Fin w.D)
    (h : ((dobrevProtocol w).rule s v).operation = some (true, some p)) :
    ((dobrevProtocol w).rule s v).action = .go p ∧ p.val < v.degree := by
  have hpl : placeOK v (some p) = true := (dobrev_put_on_empty w s v (some p) h).2.2
  have hpdeg : p.val < v.degree := by simpa [placeOK] using hpl
  change (genRule w.n (delta w) w.D s v).operation = some (true, some p) at h
  change (genRule w.n (delta w) w.D s v).action = .go p ∧ p.val < v.degree
  refine ⟨?_, hpdeg⟩
  unfold genRule at h ⊢
  by_cases hok : opOK v (decorate w.D (coreRule w.n (delta w) s (forget v))).operation = true
  · rw [guard_passes _ _ _ hok] at h ⊢
    have hop : (coreRule w.n (delta w) s (forget v)).op = some (true, some p.val) :=
      convOp_port_put h
    unfold coreRule at hop ⊢
    cases hd : Encodable.decode (α := Mem) s with
    | none => rw [hd] at hop; simp at hop
    | some m0 =>
      rw [hd] at hop
      dsimp only at hop ⊢
      rcases hex : exec w.n (delta w) (forget v) 256 (r4auto (forget v) (arrive (forget v) m0)) with
        ⟨o, a, wf, m'⟩ | m' | ⟨g, m'⟩
      · rw [hex] at hop
        have ho : o = some (true, some p.val) := by
          cases a <;> simp only at hop <;> (try split_ifs at hop) <;> exact hop
        subst ho
        have ha : a = .go p.val := exec_port_put_go _ _ _ 256 _ hex
        subst ha
        have hpf : p.val < (forget v).degree := hpdeg
        simp [decorate, hpf, p.isLt]
      · rw [hex] at hop; simp at hop
      · rw [hex] at hop; simp at hop
  · have hok' : opOK v (decorate w.D (coreRule w.n (delta w) s (forget v))).operation = false := by
      simpa using hok
    rw [(guard_fires_keeps_state s v _ hok').2.1] at h
    cases h

/-! ## Unconditional accounting invariant `BhInv` -/

/-- Every agent carries at most one token, and `lost` + carried tokens of agents in transit into
`Bh` + tokens on Bh-ports is at most the number of doomed agents. -/
def BhInv (w : GraphInst) {k : ℕ} (b : Fin w.n) (c : Configuration w k) : Prop :=
  (∀ j, c.resources.carry j ≤ 1) ∧
  c.resources.lost +
      (∑ j ∈ Finset.univ.filter (fun j => ∃ p, c.agents.status j = .transit p ∧
          w.G.nbr (c.agents.pos j) p = b), c.resources.carry j) +
      (∑ z ∈ Finset.univ.filter (fun z : Fin w.n × Fin w.D => w.G.nbr z.1 z.2 = b),
        c.resources.places (z.1, some z.2)) ≤
    (Finset.univ.filter (fun j => c.agents.status j = .dead ∨
      ∃ p, c.agents.status j = .transit p ∧ w.G.nbr (c.agents.pos j) p = b)).card

/-- One computational step (node step or arrival step) of a non-doomed agent `i` preserves
`BhInv`. The step is described abstractly: `i` stands at `y` with view `v` of degree
`degree y` (`hdeg`), the resources change from `c.resources` to `r` by the operation that
`dobrevProtocol` chooses (`hch`, `htc`), `i` ends at `y` with status `afterAct` of the chosen
action, and every other agent keeps its position and status (`hother`). `hnd`: before the step
`i` is neither dead nor in transit on a link into `b`. If `i` enters a link into `b`, the
doomed count grows by one and the left-hand side by at most one (a put on that port leaves
`carry i = 0`); otherwise no port into `b` receives a token, since by `dobrev_port_put_go` a
port put would move `i` onto that link. -/
theorem bhInv_comp (w : GraphInst) (b : Fin w.n) {k : ℕ}
    {c d : Configuration w k} {i : Fin k} (ih : BhInv w b c)
    (y : Fin w.n) (s : ℕ) (v : LocalView w.D) (r : Resources w k)
    (hdeg : v.degree = w.G.degree y)
    (hch : Chosen c.resources r i y ((dobrevProtocol w).rule s v).operation)
    (htc : TokenChange i y c.resources r)
    (hres : d.resources = r)
    (hpos_i : d.agents.pos i = y)
    (hst_i : d.agents.status i = afterAct (net w.G) y ((dobrevProtocol w).rule s v).action)
    (hother : ∀ j, j ≠ i → d.agents.pos j = c.agents.pos j ∧ d.agents.status j = c.agents.status j)
    (hnd : ¬ (c.agents.status i = .dead ∨
      ∃ p, c.agents.status i = .transit p ∧ w.G.nbr (c.agents.pos i) p = b)) :
    BhInv w b d := by
  obtain ⟨hcle, hsum⟩ := ih
  have hrlost : r.lost = c.resources.lost := by
    cases htc <;> rfl
  have hrcar_ne : ∀ j, j ≠ i → r.carry j = c.resources.carry j := by
    intro j hji
    cases htc with
    | keep => rfl
    | put _ _ _ => simp [replace, Function.update_of_ne hji]
    | take _ _ _ _ => simp [replace, Function.update_of_ne hji]
  have hrcle : ∀ j, r.carry j ≤ 1 := by
    intro j
    by_cases hji : j = i
    · subst hji
      cases htc with
      | keep => exact hcle j
      | put _ _ _ => simp [replace]
      | take _ _ _ _ => simp [replace]
    · rw [hrcar_ne j hji]; exact hcle j
  let bhS := Finset.univ.filter (fun z : Fin w.n × Fin w.D => w.G.nbr z.1 z.2 = b)
  let tC := Finset.univ.filter (fun j : Fin k => ∃ p, c.agents.status j = .transit p ∧
    w.G.nbr (c.agents.pos j) p = b)
  let tD := Finset.univ.filter (fun j : Fin k => ∃ p, d.agents.status j = .transit p ∧
    w.G.nbr (d.agents.pos j) p = b)
  let dC := Finset.univ.filter (fun j : Fin k => c.agents.status j = .dead ∨
    ∃ p, c.agents.status j = .transit p ∧ w.G.nbr (c.agents.pos j) p = b)
  let dD := Finset.univ.filter (fun j : Fin k => d.agents.status j = .dead ∨
    ∃ p, d.agents.status j = .transit p ∧ w.G.nbr (d.agents.pos j) p = b)
  have hi_not_tC : i ∉ tC := by
    simp only [tC, Finset.mem_filter, Finset.mem_univ, true_and]
    exact fun h => hnd (Or.inr h)
  have hi_not_dC : i ∉ dC := by
    simp only [dC, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hnd
  have hsub_d : dC ⊆ dD := by
    intro j hj
    simp only [dC, dD, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    by_cases hji : j = i
    · subst hji; exact (hnd hj).elim
    · obtain ⟨hp, hs⟩ := hother j hji; rwa [hp, hs]
  have hcard_le : dC.card ≤ dD.card := Finset.card_le_card hsub_d
  have hcar_congr : ∑ j ∈ tC, r.carry j = ∑ j ∈ tC, c.resources.carry j := by
    apply Finset.sum_congr rfl
    intro j hj
    have hji : j ≠ i := fun heq => hi_not_tC (heq ▸ hj)
    exact hrcar_ne j hji
  refine ⟨fun j => hres ▸ hrcle j, ?_⟩
  rw [hres, hrlost]
  change c.resources.lost + (∑ j ∈ tD, r.carry j) + (∑ z ∈ bhS, r.places (z.1, some z.2)) ≤ dD.card
  -- Helper: bh-port places sum change under `hop`
  have hplaces_other :
      (¬ ∃ p : Fin w.D, ((dobrevProtocol w).rule s v).operation = some (true, some p) ∧
        w.G.nbr y p = b) →
      ∑ z ∈ bhS, r.places (z.1, some z.2) ≤ ∑ z ∈ bhS, c.resources.places (z.1, some z.2) := by
    intro hno
    rcases hop : ((dobrevProtocol w).rule s v).operation with _ | ⟨_ | _, pl⟩
    · rw [hop] at hch; have hr : r = c.resources := hch; rw [hr]
    · rw [hop] at hch; obtain ⟨_, _, _, rfl⟩ := hch
      apply Finset.sum_le_sum; intro z _
      by_cases hz : (z.1, some z.2) = (y, pl)
      · rw [hz]; simp only [replace, Function.update_self]; omega
      · simp only [replace, Function.update_of_ne hz, le_refl]
    · rw [hop] at hch; obtain ⟨_, _, rfl⟩ := hch
      rcases pl with _ | p
      · apply Finset.sum_le_sum; intro z _; simp [replace]
      · have hne_b : w.G.nbr y p ≠ b := fun hbh => hno ⟨p, hop, hbh⟩
        apply Finset.sum_le_sum; intro z hz
        simp only [bhS, Finset.mem_filter, Finset.mem_univ, true_and] at hz
        have hne : (z.1, some z.2) ≠ (y, some p) := by
          intro heq; injection heq with h1' h2'; injection h2' with h2''
          rw [h1', h2''] at hz; exact hne_b hz
        simp [replace, Function.update_of_ne hne]
  by_cases hi_tD : i ∈ tD
  · have htD_eq : tD = insert i tC := by
      ext j
      simp only [Finset.mem_insert, tC, tD, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hji : j = i
      · subst hji
        have hi' : ∃ p, d.agents.status j = .transit p ∧ w.G.nbr (d.agents.pos j) p = b := by
          simpa [tD] using hi_tD
        exact ⟨fun _ => Or.inl rfl, fun _ => hi'⟩
      · obtain ⟨hp, hs⟩ := hother j hji; simp [hji, hp, hs]
    have hdD_eq : dD = insert i dC := by
      ext j
      simp only [Finset.mem_insert, dC, dD, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hji : j = i
      · subst hji
        have hi' : ∃ p, d.agents.status j = .transit p ∧ w.G.nbr (d.agents.pos j) p = b := by
          simpa [tD] using hi_tD
        exact ⟨fun _ => Or.inl rfl, fun _ => Or.inr hi'⟩
      · obtain ⟨hp, hs⟩ := hother j hji; simp [hji, hp, hs]
    have hcar_eq : ∑ j ∈ tD, r.carry j = r.carry i + ∑ j ∈ tC, c.resources.carry j := by
      rw [htD_eq, Finset.sum_insert hi_not_tC, hcar_congr]
    have hcard_eq : dD.card = dC.card + 1 := by
      rw [hdD_eq, Finset.card_insert_of_notMem hi_not_dC]
    rw [hcar_eq, hcard_eq]
    by_cases hput : ∃ p : Fin w.D, ((dobrevProtocol w).rule s v).operation = some (true, some p) ∧
        w.G.nbr y p = b
    · obtain ⟨p, hop, hbh⟩ := hput
      rw [hop] at hch
      obtain ⟨_, _, rfl⟩ := hch
      have hci0 : (replace c.resources i (y, some p) (c.resources.places (y, some p) + 1) 0).carry i = 0 := by
        simp [replace]
      have hmem : (y, p) ∈ bhS := by simp [bhS, hbh]
      have hsum_eq : ∑ z ∈ bhS,
          (replace c.resources i (y, some p) (c.resources.places (y, some p) + 1) 0).places
            (z.1, some z.2) =
          (∑ z ∈ bhS, c.resources.places (z.1, some z.2)) + 1 := by
        have h1 : ∀ z ∈ bhS,
            (replace c.resources i (y, some p) (c.resources.places (y, some p) + 1) 0).places
              (z.1, some z.2) =
            c.resources.places (z.1, some z.2) + if z = (y, p) then 1 else 0 := by
          intro z _
          by_cases hz : z = (y, p)
          · subst hz; simp [replace]
          · have hne : (z.1, some z.2) ≠ (y, some p) := by
              intro heq; apply hz
              injection heq with h1' h2'; injection h2' with h2''
              exact Prod.ext h1' h2''
            simp [replace, Function.update_of_ne hne, hz]
        rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_ite_eq' bhS (y, p),
          ite_eq_left hmem]
      rw [hci0, hsum_eq]
      have hsum' : c.resources.lost + (∑ j ∈ tC, c.resources.carry j) +
          (∑ z ∈ bhS, c.resources.places (z.1, some z.2)) ≤ dC.card := hsum
      omega
    · have hpl_le := hplaces_other hput
      have hci_le := hrcle i
      have hsum' : c.resources.lost + (∑ j ∈ tC, c.resources.carry j) +
          (∑ z ∈ bhS, c.resources.places (z.1, some z.2)) ≤ dC.card := hsum
      omega
  · have htD_eq : tD = tC := by
      ext j
      simp only [tC, tD, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hji : j = i
      · subst hji
        have h1 : ¬ ∃ p, d.agents.status j = .transit p ∧ w.G.nbr (d.agents.pos j) p = b := by
          simpa [tD] using hi_tD
        have h2 : ¬ ∃ p, c.agents.status j = .transit p ∧ w.G.nbr (c.agents.pos j) p = b :=
          fun h => hnd (Or.inr h)
        simp [h1, h2]
      · obtain ⟨hp, hs⟩ := hother j hji; rw [hp, hs]
    have hno_put : ¬ ∃ p : Fin w.D, ((dobrevProtocol w).rule s v).operation = some (true, some p) ∧
        w.G.nbr y p = b := by
      rintro ⟨p, hop, hbh⟩
      obtain ⟨hact, hpv⟩ := dobrev_port_put_go w s v p hop
      have hpy : p.val < w.G.degree y := hdeg ▸ hpv
      have hsti' : d.agents.status i = .transit p := by
        rw [hst_i, hact]; simp [afterAct, net, hpy]
      apply hi_tD
      simp only [tD, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨p, hsti', hpos_i ▸ hbh⟩
    have hpl_le := hplaces_other hno_put
    rw [htD_eq, hcar_congr]
    have hsum' : c.resources.lost + (∑ j ∈ tC, c.resources.carry j) +
        (∑ z ∈ bhS, c.resources.places (z.1, some z.2)) ≤ dC.card := hsum
    omega

/-- `compute` does not change any agent's position (a move only sets the status to transit). -/
theorem compute_pos_eq {w : GraphInst} {k : ℕ} (c : Configuration w k) (i : Fin k)
    (r : Resources w k) (a : TokenPlaces.Reply w) : (compute c i r a).agents.pos = c.agents.pos := by
  unfold compute; split <;> (try split) <;> rfl

/-- `compute` sets the status of agent `i` to `afterAct` of the reply's action at its position
and leaves the other agents' statuses unchanged. -/
theorem compute_status_eq {w : GraphInst} {k : ℕ} (c : Configuration w k) (i : Fin k)
    (r : Resources w k) (a : TokenPlaces.Reply w) :
    (compute c i r a).agents.status =
      Function.update c.agents.status i (afterAct (net w.G) (c.agents.pos i) a.action) := by
  unfold compute; split <;> (try split) <;> rfl

/-- `BhInv` holds on every configuration reachable under `dobrevProtocol w`, for any team size
`k` and any black-hole position `b`. Induction on `Reachable`: the initial configuration has
nothing lost, no transit and no tokens on ports; `delay` changes nothing; `node` and `arrival`
steps use `bhInv_comp` (the acting agent is `here`, resp. arrives over a safe link); at `death`
the agent moves from transit into `b` to dead and its carried token moves into `lost`. -/
theorem bhInv_reachable (w : GraphInst) (b : Fin w.n) {k : ℕ}
    {c : Configuration w k} (h : Reachable b (dobrevProtocol w) c) : BhInv w b c := by
  induction h with
  | initial =>
    refine ⟨fun _ => by simp [initial], ?_⟩
    simp [initial]
  | @next c d i death _ hstep ih =>
    cases hstep with
    | delay => exact ih
    | node _ r en hch htc =>
      refine bhInv_comp w b ih (c.agents.pos i) (c.agents.state i) (localView c i) r rfl hch htc
        (compute_resources c i r _) (by rw [compute_pos_eq])
        (by rw [compute_status_eq, Function.update_self])
        (fun j hji => ⟨by rw [compute_pos_eq], by rw [compute_status_eq, Function.update_of_ne hji]⟩)
        (by
          rintro (hd | ⟨p, ht, _⟩)
          · rw [en.1] at hd; cases hd
          · rw [en.1] at ht; cases ht)
    | arrival _ q tail transit _ safe r hch htc =>
      have hpos := delivered_pos c b i q safe
      refine bhInv_comp w b ih (w.G.nbr (c.agents.pos i) q) ((delivered c b i q).agents.state i)
        (localView (delivered c b i q) i) r
        (by show w.G.degree ((delivered c b i q).agents.pos i) = _; rw [hpos])
        hch htc (compute_resources _ i r _)
        (by rw [compute_pos_eq, hpos])
        (by rw [compute_status_eq, Function.update_self, hpos])
        (fun j hji => ?_)
        (by
          rintro (hd | ⟨p, ht, hbh⟩)
          · rw [transit] at hd; cases hd
          · rw [transit] at ht; injection ht with hp; subst hp; exact safe hbh)
      have hdp : (delivered c b i q).agents.pos j = c.agents.pos j := by
        simp [delivered, MobilityMatters.Papers.BlackHoleModel.arriveStep,
          MobilityMatters.Papers.BlackHoleModel.net, safe, Function.update_of_ne hji]
      have hds : (delivered c b i q).agents.status j = c.agents.status j := by
        simp [delivered, MobilityMatters.Papers.BlackHoleModel.arriveStep,
          MobilityMatters.Papers.BlackHoleModel.net, safe, Function.update_of_ne hji]
      exact ⟨by rw [compute_pos_eq, hdp], by rw [compute_status_eq, Function.update_of_ne hji, hds]⟩
    | death _ p tail transit _ black =>
      obtain ⟨hcle, hsum⟩ := ih
      have hpos : ∀ j, (destroy c b i p).agents.pos j = c.agents.pos j := by
        intro j; simp [destroy, delivered, MobilityMatters.Papers.BlackHoleModel.arriveStep,
          MobilityMatters.Papers.BlackHoleModel.net, black]
      have hst_ne : ∀ j, j ≠ i → (destroy c b i p).agents.status j = c.agents.status j := by
        intro j hji; simp [destroy, delivered, MobilityMatters.Papers.BlackHoleModel.arriveStep,
          MobilityMatters.Papers.BlackHoleModel.net, black, Function.update_of_ne hji]
      have hst_i : (destroy c b i p).agents.status i = .dead := by
        simp [destroy, delivered, MobilityMatters.Papers.BlackHoleModel.arriveStep,
          MobilityMatters.Papers.BlackHoleModel.net, black]
      refine ⟨fun j => ?_, ?_⟩
      · by_cases hji : j = i
        · subst hji; simp [destroy]
        · simp only [destroy, Function.update_of_ne hji]; exact hcle j
      · let tC := Finset.univ.filter (fun j : Fin k => ∃ q, c.agents.status j = .transit q ∧
          w.G.nbr (c.agents.pos j) q = b)
        let tD := Finset.univ.filter (fun j : Fin k => ∃ q, (destroy c b i p).agents.status j = .transit q ∧
          w.G.nbr ((destroy c b i p).agents.pos j) q = b)
        have hi_not_tD : i ∉ tD := by
          simp only [tD, Finset.mem_filter, Finset.mem_univ, true_and, hst_i]
          rintro ⟨_, h, _⟩; cases h
        have htC_eq : tC = insert i tD := by
          ext j
          simp only [Finset.mem_insert, tC, tD, Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases hji : j = i
          · subst hji; exact ⟨fun _ => Or.inl rfl, fun _ => ⟨p, transit, black⟩⟩
          · rw [hst_ne j hji, hpos j]; simp [hji]
        have hcar_eq : ∑ j ∈ tD, (destroy c b i p).resources.carry j =
            ∑ j ∈ tD, c.resources.carry j := by
          apply Finset.sum_congr rfl
          intro j hj
          have hji : j ≠ i := fun heq => hi_not_tD (heq ▸ hj)
          simp [destroy, Function.update_of_ne hji]
        have hcar_split : ∑ j ∈ tC, c.resources.carry j =
            c.resources.carry i + ∑ j ∈ tD, (destroy c b i p).resources.carry j := by
          rw [htC_eq, Finset.sum_insert hi_not_tD, hcar_eq]
        have hd_eq : Finset.univ.filter (fun j : Fin k => (destroy c b i p).agents.status j = .dead ∨
            ∃ q, (destroy c b i p).agents.status j = .transit q ∧
              w.G.nbr ((destroy c b i p).agents.pos j) q = b) =
            Finset.univ.filter (fun j : Fin k => c.agents.status j = .dead ∨
              ∃ q, c.agents.status j = .transit q ∧ w.G.nbr (c.agents.pos j) q = b) := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases hji : j = i
          · subst hji
            exact ⟨fun _ => Or.inr ⟨p, transit, black⟩, fun _ => Or.inl hst_i⟩
          · rw [hst_ne j hji, hpos j]
        have hlost_eq : (destroy c b i p).resources.lost = c.resources.lost + c.resources.carry i := rfl
        have hpl_eq : (destroy c b i p).resources.places = c.resources.places := rfl
        rw [hd_eq, hlost_eq, hpl_eq]
        change c.resources.lost + c.resources.carry i +
            (∑ j ∈ tD, (destroy c b i p).resources.carry j) +
            (∑ z ∈ Finset.univ.filter (fun z : Fin w.n × Fin w.D => w.G.nbr z.1 z.2 = b),
              c.resources.places (z.1, some z.2)) ≤ _
        have hsum' : c.resources.lost + (∑ j ∈ tC, c.resources.carry j) +
            (∑ z ∈ Finset.univ.filter (fun z : Fin w.n × Fin w.D => w.G.nbr z.1 z.2 = b),
              c.resources.places (z.1, some z.2)) ≤ _ := hsum
        omega

/-- Lemma 9 (p. 40) and R1 (p. 32), accounting form: on every reachable configuration of
`dobrevProtocol w` with the paper's team of `delta w + 1` agents, lost tokens plus tokens on
ports leading into the black hole `b` are at most the agents that are dead or in transit on a
link into `b`. The second clause of `bhInv_reachable` with the carried-token sum dropped. The
hypothesis `hb : b ≠ w.h` (the black hole is not the homebase) is part of the stated interface
for hub #3255 and is not used by the proof. -/
theorem dobrev_bh_port_tokens_le_doomed (w : GraphInst) (b : Fin w.n) (hb : b ≠ w.h)
    {c : Configuration w (delta w + 1)} (h : Reachable b (dobrevProtocol w) c) :
    c.resources.lost +
        ∑ z ∈ Finset.univ.filter (fun z : Fin w.n × Fin w.D => w.G.nbr z.1 z.2 = b),
          c.resources.places (z.1, some z.2) ≤
      (Finset.univ.filter (fun j => c.agents.status j = .dead ∨
        ∃ p, c.agents.status j = .transit p ∧ w.G.nbr (c.agents.pos j) p = b)).card := by
  have _ := hb
  have hsum := (bhInv_reachable w b h).2
  omega

end MobilityMatters.Survey.BlackHoleSearch.TokensLivelockGrabBhPorts

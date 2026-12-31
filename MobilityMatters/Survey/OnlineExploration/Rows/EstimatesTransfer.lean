module

public import MobilityMatters.Survey.OnlineExploration.Rows.EstimatesPorts
public import MobilityMatters.Survey.OnlineExploration.Rows.EstimatesTargets

@[expose] public section

/-!
# Online exploration, variant `estimates`: finite games with components as nodes, a better bound for `49/20 ≤ ϑ < 27/10`

Hub task #7523, on row E2, `obligation_lb_Gehnen2025Graph_estimates_0`: no algorithm has a competitive ratio
below `min(ϑ, 2)` ([Gehnen2025Graph], Theorem 3, p. 7, and Remark 4, p. 9; `ϑ` is the paper's `α`; the problem is
Definition 2, p. 3).

**Result.**  For `49/20 ≤ ϑ < 27/10` no algorithm has a ratio below `transferStepBound ϑ`, which is above the best bound known before,
`EstimatesTargets.targetsBound`, on this whole range (`targetsBound_lt_transferStep`).  **Row E2 is not proved here**: it stays open for
`5/3 < ϑ < 941/251`.

| `ϑ` from | debt `D` | this file | known before |
|---|---|---|---|
| `49/20` | `621/1000` | `8661/5000 = 1.7322` | at most `√3 = 1.73205…` |
| `493/200` | `251/400` | `347/200 = 1.735` | `1.7321` |
| `5/2` | `1287/2000` | `1741/1000` | `26/15 = 1.7333…` |
| `51/20` | `1329/2000` | `1749/1000` | `1.7351` |
| `13/5` | `683/1000` | `439/250 = 1.756` | `87/50 = 1.74` |
| `53/20` | `1401/2000` | `141/80 = 1.7625` | `1.74` |

## The idea

`EstimatesPorts` builds two-port components with a *debt* `D`: the floor `b` misses `1 + S` times the offline tour by at most `D L`, where
`L` is the return price.  Here such components are nodes of a finite graph.

* *The price of `k` passes* (`transfer_debt`, item (2) of the brief).  A component that the robot passes `k` times from port to port pays
  at least `b + φ(k) L`, with `φ(0) = 1` and `φ(k) = k - 1` for `k ≥ 1` (`transferPhi`).  `ports_even_debt` has this for `k = 0` and
  `k = 2`.  The proof goes along the levels: a pass of a chain passes all its components, and a component whose doors are kept
  gets its passes from outside (`transfer_doors`).  The limit of the debt is the one of `ports_even_debt`, `(8 S - 4)/3` for `ϑ ≥ 2`.
* *The game* (`TransferHost`).  The robot sees plain nodes and ports.  A move goes along a link or passes a component; passes are free
  in the game and are paid by `φ`.  The value is `1 + S` at debt `D` (`TransferHost.Value`) if every play `l` has an offline play `P` that
  passes each component once, with `(1 + S) pay P + D ∑ L ≤ pay l + ∑ φ(passes of l) L`.
* *The transfer* (`transfer_value`, item (1)).  Put a scaled copy of the component into the place of each inner node.  The robot's walk
  gives a play, the excursions into a component are a valid family that covers it, and the offline tour of the component fits
  into the pass of `P`.  So a value of the game is a lower bound on the ratio of every online algorithm.
* *The certificates* (item (3)).  Five nodes, the inner ones being two components and one plain node, so seven numbers: `0` is the start,
  `1, 2` and `3, 4` are the ports, `5` is the plain node, `6` is the end.  The answers of the adversary are a table for all orders of
  first visits, as in `EstimatesMiddle`.  The check `transferCheck` guesses the cheapest way to every node, for each set of components
  already passed, and tests the guesses (`transfer_of_check`).  The kernel evaluates it (`decide +kernel`, about 15 s per game).

## Numerical search (not used in the proofs; about 15 CPU-minutes, local, so NOT upper limits)

The game above, with the price `φ` and a debt just above `(8 S - 4)/3`, all of which are proved here.

| `ϑ` | `D` | ratio found | known before |
|---|---|---|---|
| `2.4` | `0.594` | `1.7226` (no gain) | `1.7277` |
| `2.45` | `0.620` | `1.7325` | at most `1.7321` |
| `2.465` | `0.628` | `1.7352` | `1.7321` |
| `2.5` | `0.644` | `1.7413` | `1.7333` |
| `2.55` | `0.665` | `1.7493` | `1.7351` |
| `2.6` | `0.685` | `1.7566` | `1.74` |
| `2.65` | `0.702` | `1.7630` | `1.74` |

## Status

| source | Lean | status |
|---|---|---|
| (none) the price `(k - 1) L` of `k` passes, one level | `transfer_many`, `transfer_step` | PROVED (hypotheses of the step: `0 < s ≤ 1`, `s ≤ σ`, `0 ≤ r ≤ s`, `2 r ≤ σ`, `2 s - 1 < r (1 - s/2)`, `D s + S - s < D' (1 - s + r (1 - s/2))`, a component with `TransferPairDebt σ S D`) |
| (none) every debt above the limit, at this price | `transfer_debt`, `transfer_debt_half` | PROVED (hypotheses: those on `s`, `r`, `σ`, and `S - s < D (1 - 2 s + r (1 - s/2))`; for the second `1 ≤ σ`, `(8 S - 4)/3 < D`) |
| (none) the transfer for one explicit component | `transfer_component` | PROVED (hypotheses: `0 ≤ σ`, `0 ≤ 1 + S`, `0 < L₀`, `TransferPrice G b L₀`, `(1 + S) p ≤ b + D L₀`, some play exists, `H.Value S D`, the algorithm explores every instance, `1 + σ ≤ θ`) |
| (none) the transfer | `transfer_value` | PROVED (hypotheses: `0 ≤ σ`, `0 ≤ 1 + S`, `D < 1`, `TransferDebt σ S D`, some play exists, `H.Value S D`, the algorithm explores every instance, `1 + σ ≤ θ`) |
| (none) an instance that meets all of them | `transfer_nonvacuous` | PROVED |
| (none) from the check to a ratio | `transfer_meets`, `transfer_of_check` | PROVED (hypotheses: the table `C` has `7` numbers and is valid for `p/q ≥ 2`, `0 < q`, `L0, L1, N > 0`, `TransferTours Ts`, `Ts ≠ []`, the check succeeds, `D < 1`, `(8 (M/N - 1) - 4)/3 < D`, `D (L0 + L1) N ≤ B`; for the second also: the algorithm explores every instance, `p/q ≤ θ`) |
| [Gehnen2025Graph] Thm 3 p. 7 with the six values above for `min(ϑ, 2)` | `ratio_ge_transferA` … `ratio_ge_transferF`, `ratio_ge_transferStep` | PROVED (hypotheses: the algorithm explores every instance; `θ` at least the entry of the first table) |
| (none) the best bound so far on `model_estimates`, for all `ϑ ≥ 1` | `needsAt_transferBound`, `targetsBound_le_transferBound` | PROVED |
| [Gehnen2025Graph] Thm 3 p. 7, Remark 4 p. 9 for all `ϑ ≥ 1` (row E2) | none | STATED ONLY: open for `5/3 < ϑ < 941/251` |

## What is not covered

* The bound `min(ϑ, 2)` for `5/3 < ϑ < 941/251`, and a better bound than before outside `[49/20, 27/10)`.
* Games with more nodes or more components, and the limit of this method.
* Randomised algorithms.
-/

namespace MobilityMatters.Survey.OnlineExploration.EstimatesTransfer

open MobilityMatters.Formalization
open MobilityMatters.Assemble.WeightEstimates
open MobilityMatters.Survey.OnlineExploration.EstimatesLower
open MobilityMatters.Survey.OnlineExploration.EstimatesLevels
open MobilityMatters.Survey.OnlineExploration.EstimatesReturn
open MobilityMatters.Survey.OnlineExploration.EstimatesWide
open MobilityMatters.Survey.OnlineExploration.EstimatesShort
open MobilityMatters.Survey.OnlineExploration.EstimatesPorts

/-! ## Counting the passes of a component -/

section run

variable {α β : Type} (q : α → Option β) (π : β → Option Bool)

/-- The number of passes of a walk through a component: `q` reads the nodes of the component, `π` its two ports, `m` is the port
seen last since the walk entered the component.  A pass is a change of the port. -/
def transferRun : Option Bool → List α → ℕ
  | _, [] => 0
  | m, a :: l =>
    match q a with
    | none => transferRun none l
    | some x =>
      match π x with
      | none => transferRun m l
      | some c => (if m = some (!c) then 1 else 0) + transferRun (some c) l

variable {q π}

theorem transferRun_out {a : α} (h : q a = none) (m : Option Bool) (l : List α) :
    transferRun q π m (a :: l) = transferRun q π none l := by
  rw [transferRun, h]

theorem transferRun_in {a : α} {x : β} (h : q a = some x) (h' : π x = none) (m : Option Bool) (l : List α) :
    transferRun q π m (a :: l) = transferRun q π m l := by
  rw [transferRun, h]; simp only [h']

theorem transferRun_port {a : α} {x : β} {c : Bool} (h : q a = some x) (h' : π x = some c) (m : Option Bool) (l : List α) :
    transferRun q π m (a :: l) = (if m = some (!c) then 1 else 0) + transferRun q π (some c) l := by
  rw [transferRun, h]; simp only [h']

variable (π) in
/-- The passes of a list of excursions. -/
def transferSum (Es : List (List β)) : ℕ := (Es.map (transferRun some π none)).sum

theorem transferSum_cons (E : List β) (Es : List (List β)) :
    transferSum π (E :: Es) = transferRun some π none E + transferSum π Es := by
  simp [transferSum]

theorem transferSum_append (Es Fs : List (List β)) : transferSum π (Es ++ Fs) = transferSum π Es + transferSum π Fs := by
  simp [transferSum]

/-- The passes of a walk are the passes of its excursions into the component. -/
theorem transferRun_parts : ∀ (l : List α) (m : Option Bool),
    (l.head?.bind q = none → transferRun q π m l = transferSum π (parts q l)) ∧
      ∀ x, l.head?.bind q = some x → ∃ E Es, parts q l = (x :: E) :: Es ∧
        transferRun q π m l = transferRun some π m (x :: E) + transferSum π Es
  | [], m => ⟨fun _ => rfl, fun x h => by simp at h⟩
  | [a], m => by
    refine ⟨fun h => ?_, fun x h => ?_⟩
    · have h : q a = none := by simpa using h
      rw [transferRun_out h, parts_none h]; rfl
    · have h : q a = some x := by simpa using h
      refine ⟨[], [], parts_single h, ?_⟩
      cases h' : π x with
      | none => rw [transferRun_in h h', transferRun_in (q := some) rfl h']; rfl
      | some c => rw [transferRun_port h h', transferRun_port (q := some) rfl h']; rfl
  | a :: b :: l, m => by
    have ih := transferRun_parts (b :: l)
    have key : ∀ m, q b = none → transferRun q π m (b :: l) = transferSum π (parts q (b :: l)) :=
      fun m h => (ih m).1 (by simpa using h)
    refine ⟨fun h => ?_, fun x h => ?_⟩
    · have h : q a = none := by simpa using h
      rw [transferRun_out h, parts_none h]
      cases hb : q b with
      | none => exact key none hb
      | some y =>
        obtain ⟨E, Es, e1, e2⟩ := (ih none).2 y (by simpa using hb)
        rw [e2, e1, transferSum_cons]
    · have h : q a = some x := by simpa using h
      cases hb : q b with
      | none =>
        refine ⟨[], _, parts_some_none h hb l, ?_⟩
        cases h' : π x with
        | none => rw [transferRun_in h h', transferRun_in (q := some) rfl h', key _ hb]; simp [transferRun]
        | some c => rw [transferRun_port h h', transferRun_port (q := some) rfl h', key _ hb]; simp [transferRun]
      | some y =>
        obtain ⟨E, Es, e1, e2⟩ := parts_some_some h hb l
        refine ⟨y :: E, Es, e2, ?_⟩
        have k : ∀ m, transferRun q π m (b :: l) = transferRun some π m (y :: E) + transferSum π Es := by
          intro m
          obtain ⟨E', Es', e3, e4⟩ := (ih m).2 y (by simpa using hb)
          rw [e1] at e3
          simp only [List.cons.injEq, true_and] at e3
          rw [e4, ← e3.1, ← e3.2]
        cases h' : π x with
        | none => rw [transferRun_in h h', transferRun_in (q := some) rfl h', k]
        | some c => rw [transferRun_port h h', transferRun_port (q := some) rfl h', k, add_assoc]

/-- A walk that starts outside the component. -/
theorem transferRun_eq {l : List α} (h : l.head?.bind q = none) (m : Option Bool) :
    transferRun q π m l = transferSum π (parts q l) := (transferRun_parts l m).1 h

/-- Without a pass the last port is the first one. -/
theorem transferRun_zero : ∀ (l : List β) (a c : Bool) (x : β), transferRun some π (some a) l = 0 →
    l.getLast? = some x → π x = some c → a = c
  | [], _, _, _, _, h, _ => by simp at h
  | [y], a, c, x, h, h1, h2 => by
    obtain rfl : y = x := by simpa using h1
    rw [transferRun_port (q := some) rfl h2] at h
    revert h; cases a <;> cases c <;> simp
  | y :: z :: l, a, c, x, h, h1, h2 => by
    have h1 : (z :: l).getLast? = some x := by simpa using h1
    cases hy : π y with
    | none =>
      rw [transferRun_in (q := some) rfl hy] at h
      exact transferRun_zero (z :: l) a c x h h1 h2
    | some d =>
      rw [transferRun_port (q := some) rfl hy] at h
      have := transferRun_zero (z :: l) d c x (by omega) h1 h2
      subst this
      have h3 : (if some a = some (!d) then 1 else 0) = 0 := by omega
      revert h3; cases a <;> cases d <;> simp

end run

open Classical in
/-- Which port a node is. -/
noncomputable def transferPort {V : Type} (port : Bool → V) (x : V) : Option Bool :=
  if x = port false then some false else if x = port true then some true else none

theorem transferPort_port {V : Type} {port : Bool → V} (h : port false ≠ port true) (c : Bool) :
    transferPort port (port c) = some c := by
  unfold transferPort
  cases c
  · rw [ite_eq_left rfl]
  · rw [ite_eq_right h.symm, ite_eq_left rfl]

theorem transferPort_some {V : Type} {port : Bool → V} {x : V} {c : Bool} (h : transferPort port x = some c) : x = port c := by
  unfold transferPort at h
  split_ifs at h with h1 h2
  · obtain rfl : false = c := by simpa using h
    exact h1
  · obtain rfl : true = c := by simpa using h
    exact h2

theorem transferPort_none {V : Type} {port : Bool → V} (h : port false ≠ port true) {x : V} (hx : transferPort port x = none)
    (c : Bool) : x ≠ port c := by
  rintro rfl
  rw [transferPort_port h] at hx
  simp at hx

/-- **The passes of a family of excursions**: how often the robot goes from one port to the other inside the component. -/
noncomputable def transferPasses {V : Type} (port : Bool → V) (Es : List (List V)) : ℕ := transferSum (transferPort port) Es

/-- An excursion starts at its first port. -/
theorem transferRun_start {V : Type} {port : Bool → V} (h : port false ≠ port true) {E : List V} {c : Bool}
    (hE : E.head? = some (port c)) :
    transferRun some (transferPort port) none E = transferRun some (transferPort port) (some c) E := by
  match E, hE with
  | x :: l, hE =>
    obtain rfl : x = port c := by simpa using hE
    rw [transferRun_port (q := some) rfl (transferPort_port h c), transferRun_port (q := some) rfl (transferPort_port h c)]
    cases c <;> simp

/-- A family without a pass is even. -/
theorem transfer_zero_even {V : Type} {Adj : V → V → Prop} {port : Bool → V} (h : port false ≠ port true) {Es : List (List V)}
    (hV : Valid Adj port Es) (h0 : transferPasses port Es = 0) : PortsEvenFamily Es := by
  classical
  have key : ∀ E ∈ Es, E.head? = E.getLast? := by
    intro E hE
    obtain ⟨-, -, ⟨c, hc⟩, c', hc'⟩ := hV E hE
    have h1 : transferRun some (transferPort port) none E = 0 :=
      List.sum_eq_zero_iff.1 h0 _ (List.mem_map_of_mem hE)
    rw [transferRun_start h hc] at h1
    rw [hc, hc', transferRun_zero E c c' _ h1 hc' (transferPort_port h c')]
  unfold PortsEvenFamily
  rw [List.countP_eq_zero.2 (fun E hE => by simp [key E hE])]

/-! ## Repeated passes of a level -/

section level

variable {σ a p ω b s : ℝ} {G : Gadget σ a p ω} {K : ℕ} {Es : List (List (Bool ⊕ (Fin K × G.V)))}

theorem transfer_outer_ne : (Sum.inl false : Bool ⊕ (Fin K × G.V)) ≠ Sum.inl true := by simp

theorem transfer_outer_none (i : Fin K) (x : G.V) :
    transferPort (Sum.inl : Bool → Bool ⊕ (Fin K × G.V)) (Sum.inr (i, x)) = none := by
  simp [transferPort]

/-- Every pass of the level crosses every cut. -/
theorem transfer_cnt (hV : Valid (SAdj G.Adj G.port) Sum.inl Es) {l : ℕ} (hl : l ≤ K) :
    transferPasses Sum.inl Es ≤ cnt l Es := by
  classical
  have c0 : ∀ u : Bool ⊕ (Fin K × G.V), cnt l [[u]] = 0 := fun u => by simp [cnt, esum, stepSum]
  have c1 : ∀ (u v : Bool ⊕ (Fin K × G.V)) r, cnt l [u :: v :: r] = (if cross l u v then 1 else 0) + cnt l [v :: r] :=
    fun u v r => by simp [cnt, esum, stepSum]
  have core : ∀ (r : List (Bool ⊕ (Fin K × G.V))) (u) (c : Bool),
      transferRun some (transferPort Sum.inl) (some c) r ≤ cnt l [u :: r] + if c = decide (l < pos u) then 0 else 1 := by
    intro r
    induction r with
    | nil => intro u c; simp [transferRun]
    | cons v r ih =>
      intro u c
      rw [c1]
      have hc : cross l u v ↔ decide (l < pos u) ≠ decide (l < pos v) := by
        unfold cross
        by_cases h1 : l < pos u <;> by_cases h2 : l < pos v <;> simp [h1, h2] <;> omega
      rcases v with d | ⟨i, x⟩
      · rw [transferRun_port (q := some) rfl (transferPort_port transfer_outer_ne d)]
        have k := ih (Sum.inl d) d
        have hd : decide (l < pos (Sum.inl d : Bool ⊕ (Fin K × G.V))) = d := by
          cases d <;> simp [pos]; omega
        rw [hd] at k hc
        rw [ite_eq_left rfl] at k
        simp only [hc]
        generalize decide (l < pos u) = e
        revert k
        cases c <;> cases d <;> cases e <;> simp <;> omega
      · rw [transferRun_in (q := some) rfl (transfer_outer_none i x)]
        have k := ih (Sum.inr (i, x)) c
        simp only [hc]
        generalize decide (l < pos u) = e at *
        generalize decide (l < pos (Sum.inr (i, x) : Bool ⊕ (Fin K × G.V))) = f at *
        revert k
        cases c <;> cases e <;> cases f <;> simp <;> omega
  induction Es with
  | nil => simp [transferPasses, transferSum]
  | cons E Es ih =>
    have k := ih (ports_valid_tail hV)
    obtain ⟨-, -, ⟨c, hc⟩, -⟩ := hV E (by simp)
    unfold transferPasses at k ⊢
    rw [transferSum_cons, ports_cnt_cons]
    refine Nat.add_le_add ?_ k
    match E, hc with
    | u :: r, hc =>
      obtain rfl : u = Sum.inl c := by simpa using hc
      rw [transferRun_port (q := some) rfl (transferPort_port transfer_outer_ne c)]
      have k := core r (Sum.inl c) c
      have hd : decide (l < pos (Sum.inl c : Bool ⊕ (Fin K × G.V))) = c := by
        cases c <;> simp [pos]; omega
      rw [hd, ite_eq_left rfl] at k
      simpa using k

/-- **A component whose doors are kept is passed at least as often as the level.** -/
theorem transfer_doors {E : List (Bool ⊕ (Fin K × G.V))} (hV : Valid (SAdj G.Adj G.port) Sum.inl [E]) {j : ℕ} (hj : j < K)
    (hd : PortsDoors G j hj E) : transferPasses Sum.inl [E] ≤ transferPasses G.port (subs j [E]) := by
  classical
  obtain ⟨-, hE, ⟨c₀, hc₀⟩, -⟩ := hV E (by simp)
  let R : Bool ⊕ (Fin K × G.V) → Bool ⊕ (Fin K × G.V) → Prop := fun u v => SAdj G.Adj G.port u v ∧
      (cross j u v → u = Sum.inr (⟨j, hj⟩, G.port false) ∨ v = Sum.inr (⟨j, hj⟩, G.port false)) ∧
      (cross (j + 1) u v → u = Sum.inr (⟨j, hj⟩, G.port true) ∨ v = Sum.inr (⟨j, hj⟩, G.port true))
  have hR : E.IsChain R := chain_of_step _ (fun u v hs => by
    have h := hs.rel hE
    exact ⟨h, hd.1 u v hs h, hd.2 u v hs h⟩)
  have hp : ∀ c, pos (Sum.inr (⟨j, hj⟩, G.port c) : Bool ⊕ (Fin K × G.V)) = j + 1 := fun _ => rfl
  let St : Bool ⊕ (Fin K × G.V) → Option Bool → Bool → Prop := fun u m c =>
    (pos u ≤ j → c = false ∧ m = none) ∧ (j + 1 < pos u → c = true ∧ m = none) ∧
      (pos u = j + 1 → m = some c ∧ ∀ d, u = Sum.inr (⟨j, hj⟩, G.port d) → c = d)
  have core : ∀ (r : List (Bool ⊕ (Fin K × G.V))) (u), (u :: r).IsChain R → ∀ (e c : Bool) (m : Option Bool), St u m c →
      transferRun some (transferPort Sum.inl) (some e) r ≤
        transferRun (comp j) (transferPort G.port) m r + if e = c then 0 else 1 := by
    intro r
    induction r with
    | nil => intro u _ e c m _; simp [transferRun]
    | cons v r ih =>
      intro u hch e c m ⟨s1, s2, s3⟩
      obtain ⟨⟨r1, r2, r3⟩, hch'⟩ := List.isChain_cons_cons.1 hch
      have r1 := r1.pos
      -- leaving and entering
      have f1 : pos v ≤ j → c = false := by
        intro h
        rcases Nat.lt_or_ge j (pos u) with h' | h'
        · have hu : pos u = j + 1 := by omega
          rcases r2 (by unfold cross; omega) with h2 | h2
          · exact (s3 hu).2 _ h2
          · rw [h2, hp] at h; omega
        · exact (s1 h').1
      have f2 : j + 1 < pos v → c = true := by
        intro h
        rcases Nat.lt_or_ge (j + 1) (pos u) with h' | h'
        · exact (s2 h').1
        · have hu : pos u = j + 1 := by omega
          rcases r3 (by unfold cross; omega) with h2 | h2
          · exact (s3 hu).2 _ h2
          · rw [h2, hp] at h; omega
      have f3 : pos v = j + 1 → pos u ≠ j + 1 → v = Sum.inr (⟨j, hj⟩, G.port c) := by
        intro h h'
        rcases Nat.lt_or_ge j (pos u) with h2 | h2
        · rcases r3 (by unfold cross; omega) with h3 | h3
          · exact absurd (h3 ▸ hp true) h'
          · rw [(s2 (by omega)).1]; exact h3
        · rcases r2 (by unfold cross; omega) with h3 | h3
          · exact absurd (h3 ▸ hp false) h'
          · rw [(s1 h2).1]; exact h3
      rcases v with d | ⟨i, x⟩
      · have hcd : c = d := by
          cases d
          · exact f1 (by simp [pos])
          · exact f2 (by simp only [pos]; omega)
        subst hcd
        rw [transferRun_port (q := some) rfl (transferPort_port transfer_outer_ne c), transferRun_out (q := comp j) rfl]
        have k := ih _ hch' c c none (by
          refine ⟨fun h => ⟨?_, rfl⟩, fun h => ⟨?_, rfl⟩, fun h => ?_⟩
          · cases c
            · rfl
            · simp only [pos] at h; omega
          · cases c
            · simp only [pos] at h; omega
            · rfl
          · cases c <;> simp only [pos] at h <;> omega)
        rw [ite_eq_left rfl] at k
        revert k; cases c <;> cases e <;> simp <;> omega
      · rw [transferRun_in (q := some) rfl (transfer_outer_none i x)]
        have hpv : pos (Sum.inr (i, x) : Bool ⊕ (Fin K × G.V)) = i.val + 1 := rfl
        by_cases hij : i.val = j
        · have hcx : comp j (Sum.inr (i, x) : Bool ⊕ (Fin K × G.V)) = some x := by simp [comp, hij]
          have hi : i = ⟨j, hj⟩ := Fin.ext hij
          subst hi
          cases hx : transferPort G.port x with
          | none =>
            rw [transferRun_in hcx hx]
            have hx' := transferPort_none G.port_ne hx
            have hu : pos u = j + 1 := by
              by_contra hu
              have := f3 (by rw [hpv]) hu
              simp only [Sum.inr.injEq, Prod.mk.injEq, true_and] at this
              exact hx' _ this
            refine ih _ hch' e c m ⟨fun h => ?_, fun h => ?_, fun _ => ⟨(s3 hu).1, fun d hd => ?_⟩⟩
            · rw [hpv] at h; simp at h
            · rw [hpv] at h; simp at h
            · simp only [Sum.inr.injEq, Prod.mk.injEq, true_and] at hd
              exact absurd hd (hx' d)
          | some d =>
            rw [transferRun_port hcx hx]
            have hxd := transferPort_some hx
            have k := ih _ hch' e d (some d) ⟨fun h => by rw [hpv] at h; simp at h, fun h => by rw [hpv] at h; simp at h,
              fun _ => ⟨rfl, fun d' hd' => by
                simp only [Sum.inr.injEq, Prod.mk.injEq, true_and] at hd'
                have := transferPort_port G.port_ne d'
                rw [← hd', hx] at this
                simpa using this⟩⟩
            by_cases hu : pos u = j + 1
            · rw [(s3 hu).1]
              revert k; cases c <;> cases d <;> cases e <;> simp <;> omega
            · have := f3 (by rw [hpv]) hu
              simp only [Sum.inr.injEq, Prod.mk.injEq, true_and] at this
              have h2 := transferPort_port G.port_ne c
              rw [← this, hx] at h2
              obtain rfl : d = c := by simpa using h2
              omega
        · have hcx : comp j (Sum.inr (i, x) : Bool ⊕ (Fin K × G.V)) = none := by simp [comp, hij]
          rw [transferRun_out hcx]
          refine ih _ hch' e c none ⟨fun h => ⟨f1 h, rfl⟩, fun h => ⟨f2 h, rfl⟩, fun h => ?_⟩
          rw [hpv] at h; omega
  have e1 : subs j [E] = parts (comp j) E := by simp [subs]
  unfold transferPasses
  rw [e1, ← transferRun_eq (m := none) (by rw [hc₀]; rfl), transferSum_cons]
  match E, hc₀, hR with
  | u :: r, hc₀, hR =>
    obtain rfl : u = Sum.inl c₀ := by simpa using hc₀
    rw [transferRun_port (q := some) rfl (transferPort_port transfer_outer_ne c₀), transferRun_out (q := comp j) rfl]
    have k := core r _ hR c₀ c₀ none (by
      refine ⟨fun h => ⟨?_, rfl⟩, fun h => ⟨?_, rfl⟩, fun h => ?_⟩
      · cases c₀
        · rfl
        · simp only [pos] at h; omega
      · cases c₀
        · simp only [pos] at h; omega
        · rfl
      · cases c₀ <;> simp only [pos] at h <;> omega)
    simpa [transferSum] using k

/-- The same for a family of excursions. -/
theorem transfer_doors_all {j : ℕ} (hj : j < K) : ∀ Es : List (List (Bool ⊕ (Fin K × G.V))),
    Valid (SAdj G.Adj G.port) Sum.inl Es → (∀ E ∈ Es, PortsDoors G j hj E) →
      transferPasses Sum.inl Es ≤ transferPasses G.port (subs j Es)
  | [], _, _ => by simp [transferPasses, transferSum]
  | E :: Es, hV, hD => by
    have k1 := transfer_doors (ports_valid_one hV (E := E) (by simp)) hj (hD E (by simp))
    have k2 := transfer_doors_all hj Es (ports_valid_tail hV) (fun F hF => hD F (List.mem_cons_of_mem _ hF))
    rw [ports_subs_cons]
    unfold transferPasses at k1 k2 ⊢
    rw [transferSum_append, transferSum_cons]
    rw [transferSum_cons] at k1
    simp only [transferSum, List.map_nil, List.sum_nil, add_zero] at k1 k2 ⊢
    omega

variable (G) in
/-- Two or more passes pay the return price. -/
def TransferMany (b L : ℝ) : Prop :=
  ∀ Es, Valid G.Adj G.port Es → (∀ v, v ∈ Es.flatten) → 2 ≤ transferPasses G.port Es → b + L ≤ esum (G.W Es.flatten) Es

/-- **Repeated passes, with the gain of the components**: `n ≥ 2` passes pay `n` links per cut and `r (1 - s/2) ω` per
component. -/
theorem transfer_many {r : ℝ} {n : ℕ} (hF : WideFloor G b) (hs0 : 0 ≤ s) (h1 : s ≤ 1) (hr0 : 0 ≤ r) (hrs : r ≤ s)
    (hrσ : 2 * r ≤ σ) (hs : a + σ * ω = b + s * ω) (hω : 0 < ω) (hM : TransferMany G b (s * ω)) (hK : 0 < K)
    (hV : Valid (SAdj G.Adj G.port) Sum.inl Es) (hC : ∀ v, v ∈ Es.flatten) (hn : 2 ≤ n) (hp : n ≤ transferPasses Sum.inl Es) :
    K * (b + n * ω) + (K * (r * (1 - s / 2)) - 25) * ω ≤ esum (shortW G s Es.flatten) Es := by
  classical
  have h0 : 0 ≤ σ := by linarith
  have hr1 : r ≤ 1 := hrs.trans h1
  obtain ⟨M, hMK, hpay, hcard⟩ := ports_payers h0 hs0 h1 hs hω hK hV hC
  have hrω : 0 ≤ r * ω := by positivity
  have hrsω : r * ω ≤ s * ω := mul_le_mul_of_nonneg_right hrs hω.le
  have hA : ∀ j < K, 0 ≤ inside G Es j - b := fun j hj => sub_nonneg.2 (wide_inside hF hV hC hj)
  let d : ℕ → ℝ := fun l => shortDear G s l Es
  have hd0 : ∀ l, 0 ≤ d l := fun l => Nat.cast_nonneg _
  have hone : ∀ j < K, ∀ l, (l = j ∨ l = j + 1) → shortDear G s l Es ≠ 0 →
      r * ω ≤ inside G Es j - b + r * ω * (d j + d (j + 1)) := by
    intro j hj l hl h
    have k1 := hA j hj
    have k3 : 1 ≤ d l := by
      show (1 : ℝ) ≤ shortDear G s l Es
      exact_mod_cast Nat.one_le_iff_ne_zero.2 h
    have k2 : 1 ≤ d j + d (j + 1) := by
      have := hd0 j
      have := hd0 (j + 1)
      rcases hl with rfl | rfl <;> linarith
    nlinarith [mul_le_mul_of_nonneg_left k2 hrω]
  have hmain : ∀ j ∈ M, r * ω ≤ inside G Es j - b + r * ω * (d j + d (j + 1)) := by
    intro j hjM
    have hjK := Finset.mem_range.1 (hMK hjM)
    have hin : b + s * ω ≤ inside G Es j → r * ω ≤ inside G Es j - b + r * ω * (d j + d (j + 1)) := by
      intro h
      have := mul_nonneg hrω (add_nonneg (hd0 j) (hd0 (j + 1)))
      linarith
    rcases hpay j hjM with f | ⟨l, hl, h⟩
    · by_cases a1 : shortDear G s j Es = 0
      · by_cases b1 : shortDear G s (j + 1) Es = 0
        · refine hin (hM _ (subs_valid hV j) (subs_cover hC hjK) ?_)
          refine (hn.trans hp).trans (transfer_doors_all hjK Es hV (fun E hE => ?_))
          have hs : ∀ {u v}, Step E u v → Step Es.flatten u v := fun hs => by
            obtain ⟨A, B, e⟩ := List.append_of_mem hE
            exact List.IsInfix.trans hs ⟨A.flatten, B.flatten, by rw [e]; simp⟩
          refine ⟨fun u v hs' h1 h2 => ?_, fun u v hs' h1 h2 => ?_⟩
          · by_contra hn
            have := tally_pos (P := fun u v => ¬ ShortCheap G s j Es.flatten u v) (hs hs') h1 h2
              (fun h => hn ((h.2 j hjK f).1 rfl))
            unfold shortDear at a1; omega
          · by_contra hn
            have := tally_pos (P := fun u v => ¬ ShortCheap G s (j + 1) Es.flatten u v) (hs hs') h1 h2
              (fun h => hn ((h.2 j hjK f).2 rfl))
            unfold shortDear at b1; omega
        · exact hone j hjK _ (Or.inr rfl) b1
      · exact hone j hjK _ (Or.inl rfl) a1
    · by_cases z : shortDear G s l Es = 0
      · rw [z, Nat.cast_zero, mul_zero, add_zero] at h
        exact hin h
      · exact hone j hjK l hl z
  have s1 : (M.card : ℝ) * (r * ω) ≤ ∑ j ∈ Finset.range K, (inside G Es j - b + r * ω * (d j + d (j + 1))) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine (Finset.sum_le_sum hmain).trans (Finset.sum_le_sum_of_subset_of_nonneg hMK (fun j hj _ => ?_))
    exact add_nonneg (hA j (Finset.mem_range.1 hj)) (mul_nonneg hrω (add_nonneg (hd0 j) (hd0 (j + 1))))
  have s2 : ∑ j ∈ Finset.range K, (d j + d (j + 1)) ≤ 2 * ∑ l ∈ Finset.range (K + 1), d l := by
    rw [Finset.sum_add_distrib]
    have := Finset.sum_range_succ d K
    have := Finset.sum_range_succ' d K
    linarith [hd0 K, hd0 0]
  have s3 : ∑ l ∈ Finset.range (K + 1), (2 * (r * ω) * d l + n * ω) ≤
      ∑ l ∈ Finset.range (K + 1), (ω * cnt l Es + σ * ω * shortDear G s l Es) := by
    refine Finset.sum_le_sum (fun l hl => ?_)
    have k1 : (n : ℝ) ≤ cnt l Es := by
      exact_mod_cast hp.trans (transfer_cnt hV (Nat.lt_succ_iff.1 (Finset.mem_range.1 hl)))
    have k2 : 2 * (r * ω) * (shortDear G s l Es : ℝ) ≤ σ * ω * shortDear G s l Es :=
      mul_le_mul_of_nonneg_right (by nlinarith) (Nat.cast_nonneg _)
    have := mul_le_mul_of_nonneg_left k1 hω.le
    show 2 * (r * ω) * (shortDear G s l Es : ℝ) + n * ω ≤ _
    linarith
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at s3
  push_cast at s3
  have s5 := mul_le_mul_of_nonneg_right hcard hrω
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul] at s1
  have s6 := mul_le_mul_of_nonneg_left s2 hrω
  have s7 := mul_le_mul_of_nonneg_right hr1 hω.le
  have s8 : 0 ≤ (n : ℝ) * ω := by positivity
  rw [short_cost hK hV]
  linarith

end level

/-! ## Components with the price `k - 1` for `k` passes -/

/-- **The price of `k` passes**, in return prices: `1` if the component is visited without a pass, otherwise `k - 1`. -/
def transferPhi (k : ℕ) : ℝ := if k = 0 then 1 else k - 1

/-- Every covering family with `k` passes pays `transferPhi k` return prices above the floor. -/
def TransferPrice {σ a p ω : ℝ} (G : Gadget σ a p ω) (b L : ℝ) : Prop :=
  ∀ Es, Valid G.Adj G.port Es → (∀ v, v ∈ Es.flatten) →
    b + transferPhi (transferPasses G.port Es) * L ≤ esum (G.W Es.flatten) Es

/-- **Debt with the price of all passes**: as `PortsEvenDebt`, and `k` passes pay `(k - 1) L` more than the floor. -/
def TransferDebt (σ S D : ℝ) : Prop :=
  ∃ a p ω : ℝ, ∃ G : Gadget σ a p ω, ∃ b L : ℝ, 0 < L ∧ WideFloor G b ∧ PortsPair G b L ∧ PortsEven G b L ∧
    TransferPrice G b L ∧ (1 + S) * p ≤ b + D * L

/-- What one more level needs. -/
def TransferPairDebt (σ S D : ℝ) : Prop :=
  ∃ a p ω : ℝ, ∃ G : Gadget σ a p ω, ∃ b L : ℝ, 0 < L ∧ WideFloor G b ∧ PortsPair G b L ∧ TransferMany G b L ∧
    (1 + S) * p ≤ b + D * L

theorem TransferDebt.even {σ S D : ℝ} (h : TransferDebt σ S D) : PortsEvenDebt σ S D := by
  obtain ⟨a, p, ω, G, b, L, hL, hF, hP, hE, -, hd⟩ := h
  exact ⟨a, p, ω, G, b, L, hL, hF, hP, hE, hd⟩

theorem TransferDebt.pair {σ S D : ℝ} (h : TransferDebt σ S D) : TransferPairDebt σ S D := by
  obtain ⟨a, p, ω, G, b, L, hL, hF, hP, -, hT, hd⟩ := h
  refine ⟨a, p, ω, G, b, L, hL, hF, hP, fun Es hV hC h2 => le_trans ?_ (hT Es hV hC), hd⟩
  have k : (2 : ℝ) ≤ transferPasses G.port Es := by exact_mod_cast h2
  unfold transferPhi
  rw [ite_eq_right (by omega)]
  nlinarith

/-- **One level**: `ports_even_step` with the price of all passes. -/
theorem transfer_step {σ S D D' s r : ℝ} (hs0 : 0 < s) (h1 : s ≤ 1) (hsσ : s ≤ σ) (hr0 : 0 ≤ r) (hrs : r ≤ s)
    (hrσ : 2 * r ≤ σ) (hgap : 2 * s - 1 < r * (1 - s / 2)) (hD : D * s + (S - s) < D' * (1 - s + r * (1 - s / 2)))
    (h : TransferPairDebt σ S D) : TransferDebt σ S D' := by
  obtain ⟨a, p, w, G₀, b, L, hL, hF, hP, hT, hd⟩ := h
  obtain ⟨g, hg⟩ : ∃ g, g = r * (1 - s / 2) := ⟨_, rfl⟩
  have hgs : g ≤ s := by rw [hg]; nlinarith
  obtain ⟨t, ht0, hts, hst, htg⟩ : ∃ t, 0 ≤ t ∧ t ≤ s ∧ s + t ≤ σ ∧ g ≤ (s + t * (1 - s)) / 2 := by
    rcases le_total (2 * s) σ with h | h
    · exact ⟨s, hs0.le, le_rfl, by linarith, by rw [hg]; nlinarith⟩
    · refine ⟨σ - s, by linarith, by linarith, by linarith, ?_⟩
      rw [hg]
      nlinarith [mul_nonneg (by linarith : 0 ≤ σ - 2 * r) (by linarith : 0 ≤ 1 - s),
        mul_nonneg hs0.le (by linarith : 0 ≤ s - r)]
  obtain ⟨ω, hω'⟩ : ∃ ω, ω = L / s := ⟨_, rfl⟩
  have hω : 0 < ω := by rw [hω']; positivity
  have hLω : L = s * ω := by rw [hω']; field_simp
  have hle : s * ω ≤ σ * ω := mul_le_mul_of_nonneg_right hsσ hω.le
  let G := portsLabel G₀ hF hP.loop (b + s * ω - σ * ω) ω (by linarith) (by linarith)
  have hF' : WideFloor G b := hF
  have hP' : PortsPair G b (s * ω) := fun Es hV hC hE => le_trans (by linarith) (hP Es hV hC hE)
  have hT' : TransferMany G b (s * ω) := fun Es hV hC hE => le_trans (by linarith) (hT Es hV hC hE)
  have hL' : LoopPays G := fun Es hV hC hE => le_trans (by linarith) (hP.loop Es hV hC hE)
  have hs : (b + s * ω - σ * ω) + σ * ω = b + s * ω := by ring
  rw [← hg] at hgap hD
  have hδ : 0 < g - (2 * s - 1) := by linarith
  have hη : 0 < D' * (1 - s + g) - (D * s + (S - s)) := by linarith
  obtain ⟨K, hK⟩ := exists_nat_gt (max (25 / (g - (2 * s - 1)))
    ((1 + |S| + 25 * |D'|) / (D' * (1 - s + g) - (D * s + (S - s)))))
  have k1 := (le_max_left _ _).trans_lt hK
  have k2 := (le_max_right _ _).trans_lt hK
  have hK0 : (0 : ℝ) < K := (by positivity : (0 : ℝ) < 25 / (g - (2 * s - 1))).trans k1
  rw [div_lt_iff₀ hδ] at k1
  rw [div_lt_iff₀ hη] at k2
  have hKn : 0 < K := by exact_mod_cast hK0
  have hk : K * (2 * s - 1) + 11 ≤ K * ((s + t * (1 - s)) / 2) := by
    have := mul_le_mul_of_nonneg_left htg hK0.le
    linarith
  have hKs : 0 ≤ K * s := by positivity
  have hfull : ∀ Es : List (List (Bool ⊕ (Fin K × G.V))), Valid (SAdj G.Adj G.port) Sum.inl Es →
      (∀ v, v ∈ Es.flatten) → cnt 0 Es % 2 = 0 →
        K * (b + (1 + s) * ω) + (K * (1 - s + g) - 25) * ω ≤ esum (shortW G s Es.flatten) Es :=
    fun Es hV hC he => by rw [hg]; exact ports_full hF' hs0.le h1 hr0 hrs hrσ hs hω hP' hKn hV hC he
  have hany : ∀ Es : List (List (Bool ⊕ (Fin K × G.V))), Valid (SAdj G.Adj G.port) Sum.inl Es →
      (∀ v, v ∈ Es.flatten) → K * (b + (1 + s) * ω) ≤ esum (shortW G s Es.flatten) Es :=
    fun Es hV hC => short_any hF' (by linarith) hs0.le h1 hs hω hL' hKn hV hC
  refine ⟨_, _, _, shortGadget hω G hL' hF' hs hs0.le h1 ht0 hts hst hKn hk, K * (b + (1 + s) * ω),
    (K * (1 - s + g) - 25) * ω, mul_pos (by nlinarith) hω, hany, fun Es hV hC hE => ?_,
    fun Es hV hC hE => hfull Es hV hC (ports_cnt_even (Nat.zero_le _) hV hE), fun Es hV hC => ?_, ?_⟩
  · refine hfull Es hV hC ?_
    rcases hE with hl | hl
    · exact loop_even hV hC hl 0
    · exact ports_twice_even (Nat.zero_le _) hV hl
  · show K * (b + (1 + s) * ω) + transferPhi (transferPasses Sum.inl Es) * ((K * (1 - s + g) - 25) * ω) ≤
      esum (shortW G s Es.flatten) Es
    obtain ⟨n, hn⟩ : ∃ n, n = transferPasses Sum.inl Es := ⟨_, rfl⟩
    rw [← hn]
    unfold transferPhi
    rcases Nat.lt_or_ge n 2 with h2 | h2
    · by_cases h0 : n = 0
      · rw [ite_eq_left h0, one_mul]
        exact hfull Es hV hC (ports_cnt_even (Nat.zero_le _) hV (transfer_zero_even transfer_outer_ne hV (by omega)))
      · obtain rfl : n = 1 := by omega
        rw [ite_eq_right h0, Nat.cast_one, sub_self, zero_mul, add_zero]
        exact hany Es hV hC
    · rw [ite_eq_right (by omega)]
      refine le_trans ?_ (transfer_many hF' hs0.le h1 hr0 hrs hrσ hs hω hT' hKn hV hC h2 hn.le)
      rw [← hg]
      have k3 : (2 : ℝ) ≤ n := by exact_mod_cast h2
      have k4 : 0 ≤ K * ((n - 2) * (s - g)) := by
        have : 0 ≤ ((n : ℝ) - 2) * (s - g) := mul_nonneg (by linarith) (by linarith)
        positivity
      have k5 : 0 ≤ (K * (((n : ℝ) - 2) * (s - g)) + 25 * (n - 2)) * ω := by
        refine mul_nonneg ?_ hω.le
        linarith
      nlinarith
  · have e1 : K * ((1 + S) * p) ≤ K * (b + D * (s * ω)) := by
      rw [← hLω]; exact mul_le_mul_of_nonneg_left hd hK0.le
    have e2 : 1 + S + 25 * D' ≤ K * (D' * (1 - s + g) - (D * s + (S - s))) := by
      have := le_abs_self S
      have := le_abs_self D'
      linarith
    have e3 := mul_le_mul_of_nonneg_right e2 hω.le
    nlinarith

/-- **The single edge**: a round trip, a double pass, and every family with two passes or more pay `s`. -/
theorem transfer_base {σ S s : ℝ} (hs0 : 0 < s) (h1 : s ≤ 1) (hsσ : s ≤ σ) : TransferPairDebt σ S ((1 + S) / s) := by
  have hone : ∀ x y : Bool, (0 : ℝ) ≤ (fun _ _ => (1 : ℝ)) x y := fun _ _ => zero_le_one
  have h0 : ∀ Es : List (List Bool), 0 ≤ esum (fun _ _ => (1 : ℝ)) Es := esum_nonneg hone
  -- without a step every excursion stays at its node
  have hstay : ∀ Es : List (List Bool), Valid (fun x y => x ≠ y) id Es → ¬ 0 + s ≤ esum (fun _ _ => (1 : ℝ)) Es →
      ∀ E ∈ Es, ∃ x, E = [x] := by
    intro Es hV hn E hE
    match E, (hV E hE).1, hE with
    | [x], _, _ => exact ⟨x, rfl⟩
    | x :: y :: l, _, hE =>
      exfalso
      obtain ⟨A, B, rfl⟩ := List.append_of_mem hE
      have k1 := h0 A
      have k2 := h0 B
      have k3 := stepSum_nonneg hone (y :: l)
      rw [esum_append, esum_cons] at hn
      simp only [stepSum] at hn k1 k2 k3
      linarith
  have key : ∀ Es : List (List Bool), Valid (fun x y => x ≠ y) id Es → (∀ v, v ∈ Es.flatten) →
      (Loop Es ∨ PortsTwice Es) → 0 + s ≤ esum (fun _ _ => (1 : ℝ)) Es := by
    intro Es hV hC h
    by_contra hn
    have hst := hstay Es hV hn
    have hc : Es.IsChain (fun E F => E.getLast? = F.head?) := by
      rcases h with h | ⟨E, F, rfl, e1, -⟩
      · exact h.1
      · obtain ⟨x, rfl⟩ := hst E (by simp)
        exact List.isChain_cons_cons.2 ⟨e1, List.IsChain.singleton _⟩
    have a1 := ports_stay Es hc hst true (hC true)
    rw [ports_stay Es hc hst false (hC false)] at a1
    exact absurd a1 (by simp)
  have many : ∀ Es : List (List Bool), Valid (fun x y => x ≠ y) id Es → 2 ≤ transferPasses id Es →
      0 + s ≤ esum (fun _ _ => (1 : ℝ)) Es := by
    intro Es hV h
    by_contra hn
    have hst := hstay Es hV hn
    have : transferPasses id Es = 0 := by
      refine List.sum_eq_zero_iff.2 (fun n hn => ?_)
      obtain ⟨E, hE, rfl⟩ := List.mem_map.1 hn
      obtain ⟨x, rfl⟩ := hst E hE
      have hx : transferPort (id : Bool → Bool) x = some x := transferPort_port (port := id) (by decide) x
      rw [transferRun_port (q := some) rfl hx]
      simp [transferRun]
    omega
  refine ⟨s - σ, 1, 1, {
    V := Bool
    fin := inferInstance
    Adj := fun x y => x ≠ y
    adj_symm := fun _ _ h => h.symm
    adj_irrefl := fun _ h => h rfl
    port := id
    port_ne := by decide
    conn := ⟨[false, true], rfl, rfl, by simp, by decide⟩
    lo := fun _ _ => 1
    lo_symm := fun _ _ => rfl
    lo_pos := fun _ _ => one_pos
    W := fun _ _ _ => 1
    W_symm := fun _ _ _ => rfl
    lo_le := fun _ _ _ => le_rfl
    le_hi := fun _ _ _ => by linarith
    stable := fun _ _ _ _ _ _ => rfl
    any := fun Es _ _ => (sub_nonpos.2 hsσ).trans (h0 Es)
    closed := fun E hV hC hE => by
      have := key [E] hV (by simpa using hC) (Or.inl ⟨by simp, by simpa using hE⟩)
      rw [esum_cons, esum_nil, add_zero] at this
      linarith
    tour := fun _ _ _ => ⟨[false, true], rfl, rfl, by simp, by decide, by simp [stepSum]⟩ },
    0, s, hs0, fun Es _ _ => h0 Es, key, fun Es hV _ h => many Es hV h, ?_⟩
  have : (1 + S) / s * s = 1 + S := by field_simp
  linarith

/-- **The debt with the price of all passes**: the same limit as in `ports_even_debt`. -/
theorem transfer_debt {σ S D s r : ℝ} (hs0 : 0 < s) (h1 : s ≤ 1) (hsσ : s ≤ σ) (hr0 : 0 ≤ r) (hrs : r ≤ s)
    (hrσ : 2 * r ≤ σ) (hgap : 2 * s - 1 < r * (1 - s / 2)) (hD : S - s < D * (1 - 2 * s + r * (1 - s / 2))) :
    TransferDebt σ S D := by
  obtain ⟨D₁, hD₁, h⟩ := ports_limit (P := TransferPairDebt σ S) (transfer_base hs0 h1 hsσ) hs0 h1 hgap
    (fun _ _ hd h => (transfer_step hs0 h1 hsσ hr0 hrs hrσ hgap hd h).pair) hD
  exact transfer_step hs0 h1 hsσ hr0 hrs hrσ hgap hD₁ h

/-- For `ϑ ≥ 2` every debt above `(8 S - 4)/3` is reached, with the price `k - 1` for `k` passes. -/
theorem transfer_debt_half {σ S D : ℝ} (hσ : 1 ≤ σ) (hD : (8 * S - 4) / 3 < D) : TransferDebt σ S D :=
  transfer_debt (s := 1 / 2) (r := 1 / 2) (by norm_num) (by norm_num) (by linarith) (by norm_num) le_rfl (by linarith)
    (by norm_num) (by linarith)

/-! ## The finite game -/

/-- **A finite game with two-port components as nodes.**  `U` are the plain nodes, `I` the components; the robot sees the plain nodes
and the ports `(i, false)`, `(i, true)` of the components.  `W h` are the weights of the links when the plain nodes and ports were
visited in the order `h`; they lie in `[lo, (1 + σ) lo]` and a link at a visited node keeps its weight.  `L i` is the return price
of the component `i`.  No link joins the two ports of one component. -/
structure TransferHost (U I : Type) (σ : ℝ) where
  Adj : U ⊕ (I × Bool) → U ⊕ (I × Bool) → Prop
  adj_symm : ∀ x y, Adj x y → Adj y x
  adj_irrefl : ∀ x, ¬ Adj x x
  apart : ∀ i b c, ¬ Adj (Sum.inr (i, b)) (Sum.inr (i, c))
  lo : U ⊕ (I × Bool) → U ⊕ (I × Bool) → ℝ
  lo_symm : ∀ x y, lo x y = lo y x
  lo_pos : ∀ x y, Adj x y → 0 < lo x y
  W : List (U ⊕ (I × Bool)) → U ⊕ (I × Bool) → U ⊕ (I × Bool) → ℝ
  W_symm : ∀ h x y, W h x y = W h y x
  lo_le : ∀ h x y, Adj x y → lo x y ≤ W h x y
  le_hi : ∀ h x y, Adj x y → W h x y ≤ (1 + σ) * lo x y
  stable : ∀ h v x y, Adj x y → x ∈ h ∨ y ∈ h → W (h ++ [v]) x y = W h x y
  L : I → ℝ
  L_pos : ∀ i, 0 < L i
  s : U
  t : U
  s_ne_t : s ≠ t

section game

variable {U I : Type}

/-- A pass of the component `i`: from one port to the other. -/
def transferPass (i : I) (x y : U ⊕ (I × Bool)) : Prop := ∃ c, x = Sum.inr (i, c) ∧ y = Sum.inr (i, !c)

open Classical in
/-- How often a play passes the component `i`. -/
noncomputable def transferCount (i : I) (l : List (U ⊕ (I × Bool))) : ℕ :=
  stepSum (fun x y => if transferPass i x y then 1 else 0) l

variable {σ : ℝ} (H : TransferHost U I σ)

/-- A move: along a link, through a component, or none (the robot visits a component and comes back to the same port). -/
def TransferHost.Move (x y : U ⊕ (I × Bool)) : Prop := x = y ∨ H.Adj x y ∨ ∃ i, transferPass i x y

/-- **A play**: from `s` to `t` through all plain nodes and ports. -/
def TransferHost.Play (l : List (U ⊕ (I × Bool))) : Prop :=
  l.head? = some (Sum.inl H.s) ∧ l.getLast? = some (Sum.inl H.t) ∧ l.IsChain H.Move ∧ ∀ x, x ∈ l

open Classical in
/-- The weight of the links of a play `l`, when the links have the weights after `h`. -/
noncomputable def TransferHost.pay (h l : List (U ⊕ (I × Bool))) : ℝ :=
  stepSum (fun x y => if H.Adj x y then H.W h x y else 0) l

/-- **The adversary keeps the value `1 + S` at debt `D`**: for every play `l` there is an offline play `P` that passes every component
once, such that the links of `l` and the prices of its passes pay `1 + S` times the links of `P` and the debts. -/
def TransferHost.Value [Fintype I] (S D : ℝ) : Prop :=
  ∀ l, H.Play l → ∃ P, H.Play P ∧ (∀ i, transferCount i P = 1) ∧
    (1 + S) * H.pay l P + D * ∑ i, H.L i ≤ H.pay l l + ∑ i, transferPhi (transferCount i l) * H.L i

end game

/-! ## The graph with the components in place -/

theorem transfer_mul {α : Type} (r : ℝ) (f : α → α → ℝ) : ∀ l : List α, stepSum (fun x y => r * f x y) l = r * stepSum f l
  | [] => by simp [stepSum]
  | [_] => by simp [stepSum]
  | a :: b :: l => by
    have := transfer_mul r f (b :: l)
    simp only [stepSum] at this ⊢
    rw [this, mul_add]

theorem transfer_esum_mul {α : Type} (r : ℝ) (f : α → α → ℝ) (Es : List (List α)) :
    esum (fun x y => r * f x y) Es = r * esum f Es := by
  induction Es with
  | nil => simp [esum]
  | cons E Es ih => rw [esum_cons, esum_cons, ih, transfer_mul, mul_add]

theorem transfer_sum {α ι : Type} (s : Finset ι) (f : ι → α → α → ℝ) : ∀ l : List α,
    stepSum (fun x y => ∑ i ∈ s, f i x y) l = ∑ i ∈ s, stepSum (f i) l
  | [] => by simp [stepSum]
  | [_] => by simp [stepSum]
  | a :: b :: l => by
    have := transfer_sum s f (b :: l)
    simp only [stepSum] at this ⊢
    rw [this, Finset.sum_add_distrib]

section graph

variable {U I V : Type}

/-- The node of the graph at a plain node or port of the game. -/
def transferAt (port : Bool → V) : U ⊕ (I × Bool) → U ⊕ (I × V)
  | Sum.inl u => Sum.inl u
  | Sum.inr (i, c) => Sum.inr (i, port c)

/-- The plain node or port at a node of the graph. -/
noncomputable def transferRead (port : Bool → V) : U ⊕ (I × V) → Option (U ⊕ (I × Bool))
  | Sum.inl u => some (Sum.inl u)
  | Sum.inr (i, x) => (transferPort port x).map (fun c => Sum.inr (i, c))

open Classical in
/-- The node read in the component `i`. -/
noncomputable def transferComp (i : I) : U ⊕ (I × V) → Option V
  | Sum.inl _ => none
  | Sum.inr (j, x) => if j = i then some x else none

open Classical in
/-- The port of the component `i` at which the robot was last, if it is still in it. -/
noncomputable def transferMem (i : I) : U ⊕ (I × Bool) → Option Bool
  | Sum.inl _ => none
  | Sum.inr (j, c) => if j = i then some c else none

theorem transferRead_at {port : Bool → V} (h : port false ≠ port true) (x : U ⊕ (I × Bool)) :
    transferRead port (transferAt port x) = some x := by
  rcases x with u | ⟨i, c⟩
  · rfl
  · simp [transferRead, transferAt, transferPort_port h]

theorem transferRead_some {port : Bool → V} {u : U ⊕ (I × V)} {x : U ⊕ (I × Bool)} (h : transferRead port u = some x) :
    u = transferAt port x := by
  rcases u with u | ⟨i, y⟩
  · obtain rfl : Sum.inl u = x := by simpa [transferRead] using h
    rfl
  · obtain ⟨c, h1, rfl⟩ := Option.map_eq_some_iff.1 h
    rw [transferPort_some h1]; rfl

theorem transferComp_same (i : I) (x : V) : transferComp i (Sum.inr (i, x) : U ⊕ (I × V)) = some x := by
  simp [transferComp]

theorem transferComp_other {i j : I} (h : j ≠ i) (x : V) : transferComp i (Sum.inr (j, x) : U ⊕ (I × V)) = none := by
  simp [transferComp, h]

theorem transferComp_some {i : I} {u : U ⊕ (I × V)} {x : V} (h : transferComp i u = some x) : u = Sum.inr (i, x) := by
  rcases u with u | ⟨j, y⟩
  · simp [transferComp] at h
  · simp only [transferComp] at h
    split_ifs at h with h1
    obtain rfl : y = x := by simpa using h
    rw [h1]

variable {σ a p ω : ℝ} (H : TransferHost U I σ) (G : Gadget σ a p ω) (L₀ : ℝ)

/-- The links and edges of the graph. -/
def TransferAdj (u v : U ⊕ (I × G.V)) : Prop :=
  (∃ i x y, u = Sum.inr (i, x) ∧ v = Sum.inr (i, y) ∧ G.Adj x y) ∨
    ∃ x y, u = transferAt G.port x ∧ v = transferAt G.port y ∧ H.Adj x y

open Classical in
/-- The values `f` inside the components, scaled to the return prices of the game. -/
noncomputable def transferInner (f : I → G.V → G.V → ℝ) : U ⊕ (I × G.V) → U ⊕ (I × G.V) → ℝ
  | Sum.inr (i, x), Sum.inr (j, y) => if i = j then H.L i / L₀ * f i x y else 1
  | _, _ => 1

open Classical in
/-- The values `g` on the links and `f` inside the components. -/
noncomputable def transferGlue (g : U ⊕ (I × Bool) → U ⊕ (I × Bool) → ℝ) (f : I → G.V → G.V → ℝ) (u v : U ⊕ (I × G.V)) : ℝ :=
  match transferRead G.port u, transferRead G.port v with
  | some x, some y => if H.Adj x y then g x y else transferInner H G L₀ f u v
  | _, _ => transferInner H G L₀ f u v

/-- The true weights after the walk `h`. -/
noncomputable def transferW (h : List (U ⊕ (I × G.V))) : U ⊕ (I × G.V) → U ⊕ (I × G.V) → ℝ :=
  transferGlue H G L₀ (H.W (h.filterMap (transferRead G.port))) (fun i => G.W (h.filterMap (transferComp i)))

variable {H G L₀}

theorem transferGlue_link {g : U ⊕ (I × Bool) → U ⊕ (I × Bool) → ℝ} {f : I → G.V → G.V → ℝ} {x y : U ⊕ (I × Bool)}
    (h : H.Adj x y) : transferGlue H G L₀ g f (transferAt G.port x) (transferAt G.port y) = g x y := by
  unfold transferGlue
  rw [transferRead_at G.port_ne, transferRead_at G.port_ne]
  exact ite_eq_left h

theorem transferRead_apart (i : I) (x y : G.V) : ∀ m n, transferRead G.port (Sum.inr (i, x) : U ⊕ (I × G.V)) = some m →
    transferRead G.port (Sum.inr (i, y) : U ⊕ (I × G.V)) = some n → ¬ H.Adj m n := by
  intro m n h1 h2
  obtain ⟨c, -, rfl⟩ := Option.map_eq_some_iff.1 h1
  obtain ⟨d, -, rfl⟩ := Option.map_eq_some_iff.1 h2
  exact H.apart i c d

theorem transferGlue_of {g : U ⊕ (I × Bool) → U ⊕ (I × Bool) → ℝ} {f : I → G.V → G.V → ℝ} {u v : U ⊕ (I × G.V)}
    (h : ∀ m n, transferRead G.port u = some m → transferRead G.port v = some n → ¬ H.Adj m n) :
    transferGlue H G L₀ g f u v = transferInner H G L₀ f u v := by
  unfold transferGlue
  split
  · rename_i x y h1 h2
    exact ite_eq_right (h x y h1 h2)
  · rfl

theorem transferGlue_inner {g : U ⊕ (I × Bool) → U ⊕ (I × Bool) → ℝ} {f : I → G.V → G.V → ℝ} (i : I) (x y : G.V) :
    transferGlue H G L₀ g f (Sum.inr (i, x)) (Sum.inr (i, y)) = H.L i / L₀ * f i x y := by
  rw [transferGlue_of (transferRead_apart i x y)]
  simp [transferInner]

theorem transferGlue_symm {g : U ⊕ (I × Bool) → U ⊕ (I × Bool) → ℝ} {f : I → G.V → G.V → ℝ} (hg : ∀ x y, g x y = g y x)
    (hf : ∀ i x y, f i x y = f i y x) (u v : U ⊕ (I × G.V)) : transferGlue H G L₀ g f u v = transferGlue H G L₀ g f v u := by
  by_cases h : ∀ m n, transferRead G.port u = some m → transferRead G.port v = some n → ¬ H.Adj m n
  · rw [transferGlue_of h, transferGlue_of (fun m n h1 h2 h3 => h n m h2 h1 (H.adj_symm _ _ h3))]
    rcases u with u | ⟨i, x⟩ <;> rcases v with v | ⟨j, y⟩
    · rfl
    · rfl
    · rfl
    · by_cases h : i = j
      · subst h; simp [transferInner, hf i x y]
      · simp [transferInner, h, Ne.symm h]
  · push Not at h
    obtain ⟨m, n, h1, h2, h3⟩ := h
    rw [transferRead_some h1, transferRead_some h2, transferGlue_link h3, transferGlue_link (H.adj_symm _ _ h3), hg]

theorem TransferAdj.symm {u v : U ⊕ (I × G.V)} (h : TransferAdj H G u v) : TransferAdj H G v u := by
  rcases h with ⟨i, x, y, h1, h2, h⟩ | ⟨x, y, h1, h2, h⟩
  · exact Or.inl ⟨i, y, x, h2, h1, G.adj_symm _ _ h⟩
  · exact Or.inr ⟨y, x, h2, h1, H.adj_symm _ _ h⟩

theorem TransferAdj.irrefl (u : U ⊕ (I × G.V)) : ¬ TransferAdj H G u u := by
  rintro (⟨i, x, y, rfl, h2, h⟩ | ⟨x, y, rfl, h2, h⟩)
  · simp only [Sum.inr.injEq, Prod.mk.injEq, true_and] at h2
    exact G.adj_irrefl _ (h2 ▸ h)
  · have := congrArg (transferRead G.port) h2
    rw [transferRead_at G.port_ne, transferRead_at G.port_ne] at this
    exact H.adj_irrefl _ (Option.some.inj this ▸ h)

open Classical in
/-- The part of the weights on the links. -/
noncomputable def transferLink (H : TransferHost U I σ) (G : Gadget σ a p ω) (g : U ⊕ (I × Bool) → U ⊕ (I × Bool) → ℝ)
    (u v : U ⊕ (I × G.V)) : ℝ :=
  match transferRead G.port u, transferRead G.port v with
  | some x, some y => if H.Adj x y then g x y else 0
  | _, _ => 0

/-- The part of the weights in the component `i`. -/
noncomputable def transferPart (H : TransferHost U I σ) (G : Gadget σ a p ω) (L₀ : ℝ) (f : I → G.V → G.V → ℝ) (i : I)
    (u v : U ⊕ (I × G.V)) : ℝ :=
  match transferComp i u, transferComp i v with
  | some x, some y => H.L i / L₀ * f i x y
  | _, _ => 0

theorem transferLink_of {g : U ⊕ (I × Bool) → U ⊕ (I × Bool) → ℝ} {u v : U ⊕ (I × G.V)}
    (h : ∀ m n, transferRead G.port u = some m → transferRead G.port v = some n → ¬ H.Adj m n) :
    transferLink H G g u v = 0 := by
  unfold transferLink
  split
  · rename_i x y h1 h2
    exact ite_eq_right (h x y h1 h2)
  · rfl

open Classical in
theorem transferLink_at (g : U ⊕ (I × Bool) → U ⊕ (I × Bool) → ℝ) (x y : U ⊕ (I × Bool)) :
    transferLink H G g (transferAt G.port x) (transferAt G.port y) = if H.Adj x y then g x y else 0 := by
  unfold transferLink
  rw [transferRead_at G.port_ne, transferRead_at G.port_ne]

/-- A step is on a link or in one component. -/
theorem transfer_split [Fintype I] {g : U ⊕ (I × Bool) → U ⊕ (I × Bool) → ℝ} {f : I → G.V → G.V → ℝ} {u v : U ⊕ (I × G.V)}
    (h : TransferAdj H G u v) : transferGlue H G L₀ g f u v = transferLink H G g u v + ∑ i, transferPart H G L₀ f i u v := by
  classical
  rcases h with ⟨i, x, y, rfl, rfl, -⟩ | ⟨x, y, rfl, rfl, h⟩
  · have e1 : transferLink H G g (Sum.inr (i, x)) (Sum.inr (i, y)) = 0 := transferLink_of (transferRead_apart i x y)
    rw [transferGlue_inner, e1, zero_add, Finset.sum_eq_single i]
    · unfold transferPart; rw [transferComp_same, transferComp_same]
    · intro j _ hj
      unfold transferPart; rw [transferComp_other (Ne.symm hj)]
    · exact fun h => absurd (Finset.mem_univ i) h
  · rw [transferGlue_link h, Finset.sum_eq_zero, add_zero]
    · rw [transferLink_at, ite_eq_left h]
    · intro i _
      unfold transferPart
      cases h1 : transferComp i (transferAt G.port x) with
      | none => rfl
      | some x' =>
        cases h2 : transferComp i (transferAt G.port y) with
        | none => rfl
        | some y' =>
          exfalso
          rcases x with x | ⟨j, c⟩
          · simp [transferAt, transferComp] at h1
          rcases y with y | ⟨k, d⟩
          · simp [transferAt, transferComp] at h2
          have h1 := transferComp_some h1
          have h2 := transferComp_some h2
          simp only [transferAt, Sum.inr.injEq, Prod.mk.injEq] at h1 h2
          rw [h1.1, h2.1] at h
          exact H.apart _ _ _ h

/-! ## The play of a walk -/

/-- The robot at `u` was last at the plain node or port `m`. -/
def TransferOn (port : Bool → V) (u : U ⊕ (I × V)) (m : U ⊕ (I × Bool)) : Prop :=
  transferRead port u = some m ∨ (transferRead port u = none ∧ ∃ i x c, u = Sum.inr (i, x) ∧ m = Sum.inr (i, c))

theorem TransferOn.inner {port : Bool → V} {i : I} {x : V} {m : U ⊕ (I × Bool)} (h : TransferOn port (Sum.inr (i, x)) m) :
    ∃ c, m = Sum.inr (i, c) := by
  rcases h with h | ⟨-, j, y, c, h, rfl⟩
  · obtain ⟨c, -, rfl⟩ := Option.map_eq_some_iff.1 h
    exact ⟨c, rfl⟩
  · simp only [Sum.inr.injEq, Prod.mk.injEq] at h
    exact ⟨c, by rw [h.1]⟩

open Classical in
/-- **The walk plays the game**: the plain nodes and ports it visits are a play with the same weight on the links and the same passes. -/
theorem transfer_trace (h : List (U ⊕ (I × Bool))) : ∀ (r : List (U ⊕ (I × G.V))) (u) (m : U ⊕ (I × Bool)),
    (u :: r).IsChain (TransferAdj H G) → TransferOn G.port u m →
      stepSum (transferLink H G (H.W h)) (u :: r) = H.pay h (m :: r.filterMap (transferRead G.port)) ∧
      (m :: r.filterMap (transferRead G.port)).IsChain H.Move ∧
      ∀ i, transferCount i (m :: r.filterMap (transferRead G.port)) =
        transferRun (transferComp i) (transferPort G.port) (transferMem i m) r
  | [], u, m, _, _ => ⟨rfl, by simp, fun _ => rfl⟩
  | v :: r, u, m, hc, hm => by
    obtain ⟨h1, h2⟩ := List.isChain_cons_cons.1 hc
    cases hv : transferRead G.port v with
    | none =>
      -- the step stays in a component
      obtain ⟨i, x, y, rfl, rfl, -⟩ : ∃ i x y, u = Sum.inr (i, x) ∧ v = Sum.inr (i, y) ∧ G.Adj x y := by
        rcases h1 with h1 | ⟨x, y, -, rfl, -⟩
        · exact h1
        · rw [transferRead_at G.port_ne] at hv; simp at hv
      obtain ⟨c, rfl⟩ := hm.inner
      obtain ⟨k1, k2, k3⟩ := transfer_trace h r (Sum.inr (i, y)) (Sum.inr (i, c)) h2 (Or.inr ⟨hv, i, y, c, rfl, rfl⟩)
      rw [List.filterMap_cons_none hv]
      refine ⟨?_, k2, fun j => ?_⟩
      · rw [← k1]
        have : transferLink H G (H.W h) (Sum.inr (i, x)) (Sum.inr (i, y)) = 0 := transferLink_of (transferRead_apart i x y)
        simp only [stepSum]; rw [this, zero_add]
      · rw [k3 j]
        by_cases hij : i = j
        · subst hij
          have hy : transferPort G.port y = none := by simpa [transferRead] using hv
          rw [transferRun_in (transferComp_same i y) hy]
        · rw [transferRun_out (transferComp_other hij y)]
          simp [transferMem, hij]
    | some n =>
      obtain rfl := transferRead_some hv
      obtain ⟨k1, k2, k3⟩ := transfer_trace h r (transferAt G.port n) n h2 (Or.inl hv)
      rw [List.filterMap_cons_some hv]
      have hmove : H.Move m n ∧ transferLink H G (H.W h) u (transferAt G.port n) = if H.Adj m n then H.W h m n else 0 := by
        rcases h1 with ⟨i, x, y, rfl, e, -⟩ | ⟨x, y, rfl, e, h1⟩
        · obtain ⟨c, rfl⟩ := hm.inner
          rcases n with n | ⟨j, d⟩
          · simp [transferAt] at e
          · simp only [transferAt, Sum.inr.injEq, Prod.mk.injEq] at e
            obtain ⟨rfl, -⟩ := e
            refine ⟨?_, ?_⟩
            · by_cases hcd : c = d
              · exact Or.inl (by rw [hcd])
              · refine Or.inr (Or.inr ⟨j, c, rfl, ?_⟩)
                rw [(by decide : ∀ c d : Bool, ¬ c = d → d = !c) c d hcd]
            · rw [ite_eq_right (H.apart _ _ _)]
              exact transferLink_of (transferRead_apart j x (G.port d))
        · have e := congrArg (transferRead G.port) e
          rw [transferRead_at G.port_ne, transferRead_at G.port_ne] at e
          obtain rfl := Option.some.inj e
          obtain rfl : x = m := by
            rcases hm with hm | ⟨hm, -⟩
            · rw [transferRead_at G.port_ne] at hm; exact Option.some.inj hm
            · rw [transferRead_at G.port_ne] at hm; simp at hm
          refine ⟨Or.inr (Or.inl h1), ?_⟩
          exact transferLink_at _ _ _
      refine ⟨?_, List.isChain_cons_cons.2 ⟨hmove.1, k2⟩, fun i => ?_⟩
      · unfold TransferHost.pay at k1 ⊢
        simp only [stepSum] at k1 ⊢
        rw [hmove.2]
        congr 1
      · have k3 := k3 i
        unfold transferCount at k3 ⊢
        simp only [stepSum]
        rw [k3]
        rcases n with n | ⟨j, d⟩
        · rw [transferRun_out (q := transferComp i) (a := transferAt G.port (Sum.inl n)) rfl,
            ite_eq_right (by rintro ⟨c, -, h⟩; simp at h), zero_add]
          rfl
        · by_cases hij : j = i
          · subst hij
            rw [show transferAt G.port (Sum.inr (j, d) : U ⊕ (I × Bool)) = Sum.inr (j, G.port d) from rfl,
              transferRun_port (transferComp_same j (G.port d)) (transferPort_port G.port_ne d)]
            have e : transferMem j (Sum.inr (j, d) : U ⊕ (I × Bool)) = some d := by simp [transferMem]
            rw [e]
            congr 1
            refine if_congr ?_ rfl rfl
            constructor
            · rintro ⟨c, rfl, h⟩
              simp only [Sum.inr.injEq, Prod.mk.injEq, true_and] at h
              rw [h]; simp [transferMem]
            · intro h
              rcases m with m | ⟨k, c⟩
              · simp [transferMem] at h
              · simp only [transferMem] at h
                split_ifs at h with hk
                obtain rfl : c = !d := by simpa using h
                exact ⟨!d, by rw [hk], by simp⟩
          · rw [show transferAt G.port (Sum.inr (j, d) : U ⊕ (I × Bool)) = Sum.inr (j, G.port d) from rfl,
              transferRun_out (transferComp_other hij (G.port d)), ite_eq_right, zero_add]
            · simp [transferMem, hij]
            · rintro ⟨c, -, h⟩
              simp only [Sum.inr.injEq, Prod.mk.injEq] at h
              exact hij h.1

/-- The excursions of a walk into the component `i`. -/
theorem transfer_inner_valid (i : I) {w : List (U ⊕ (I × G.V))} (hw : w.IsChain (TransferAdj H G))
    (h1 : w.head? = some (Sum.inl H.s)) (h2 : w.getLast? = some (Sum.inl H.t)) :
    Valid G.Adj G.port (parts (transferComp i) w) := by
  have hport : ∀ {u v : U ⊕ (I × G.V)} {x : G.V}, TransferAdj H G u v → transferComp i u = some x → transferComp i v = none →
      ∃ c, x = G.port c := by
    intro u v x h hu hv
    have hu := transferComp_some hu
    rcases h with ⟨j, y, z, e1, e2, -⟩ | ⟨y, z, e1, -, -⟩
    · rw [hu] at e1
      simp only [Sum.inr.injEq, Prod.mk.injEq] at e1
      rw [e2, ← e1.1, transferComp_same] at hv; simp at hv
    · rw [hu] at e1
      rcases y with y | ⟨j, c⟩
      · simp [transferAt] at e1
      · simp only [transferAt, Sum.inr.injEq, Prod.mk.injEq] at e1
        exact ⟨c, e1.2⟩
  intro F hF
  have k1 := parts_valid (q := transferComp i) (R := TransferAdj H G) (R' := G.Adj) (S := fun x => ∃ c, x = G.port c) (by
      intro u v x y huv hx hy
      have hx := transferComp_some hx
      have hy := transferComp_some hy
      rcases huv with ⟨j, x', y', e1, e2, h⟩ | ⟨x', y', e1, e2, h⟩
      · rw [hx] at e1; rw [hy] at e2
        simp only [Sum.inr.injEq, Prod.mk.injEq] at e1 e2
        rw [e1.2, e2.2]; exact h
      · exfalso
        rw [hx] at e1; rw [hy] at e2
        rcases x' with x' | ⟨j, c⟩
        · simp [transferAt] at e1
        rcases y' with y' | ⟨k, d⟩
        · simp [transferAt] at e2
        simp only [transferAt, Sum.inr.injEq, Prod.mk.injEq] at e1 e2
        rw [← e1.1, ← e2.1] at h
        exact H.apart _ _ _ h) (fun u v x h hu hv => hport h hu hv) w hw
    (by intro a ha; rw [h2] at ha; obtain rfl := Option.some.inj ha; rfl) F hF
  have k2 := (parts_heads (q := transferComp i) (R := TransferAdj H G) (S := fun x => ∃ c, x = G.port c)
    (fun u v y h hu hv => hport h.symm hv hu) w hw).1 (by rw [h1]; rfl) F hF
  obtain ⟨g1, g2, z, g3, c, rfl⟩ := k1
  obtain ⟨z', g4, c', rfl⟩ := k2
  exact ⟨g1, g2, ⟨c', g4⟩, c, g3⟩

theorem transfer_cover (i : I) {w : List (U ⊕ (I × G.V))} (hC : ∀ v, v ∈ w) (x : G.V) :
    x ∈ (parts (transferComp i) w).flatten := by
  rw [parts_flatten, List.mem_filterMap]
  exact ⟨Sum.inr (i, x), hC _, transferComp_same i x⟩

/-- **What a walk pays**: the links of its play and the prices of its passes. -/
theorem transfer_cost [Fintype I] {b : ℝ} (hL : 0 < L₀) (hT : TransferPrice G b L₀) {w : List (U ⊕ (I × G.V))}
    (h1 : w.head? = some (Sum.inl H.s)) (h2 : w.getLast? = some (Sum.inl H.t)) (hw : w.IsChain (TransferAdj H G))
    (hC : ∀ v, v ∈ w) : H.Play (w.filterMap (transferRead G.port)) ∧
      H.pay (w.filterMap (transferRead G.port)) (w.filterMap (transferRead G.port)) +
        ∑ i, H.L i / L₀ * (b + transferPhi (transferCount i (w.filterMap (transferRead G.port))) * L₀) ≤
          stepSum (transferW H G L₀ w) w := by
  classical
  obtain ⟨r, rfl⟩ : ∃ r, w = Sum.inl H.s :: r := by
    match w, h1 with
    | u :: r, h1 =>
      obtain rfl : u = Sum.inl H.s := by simpa using h1
      exact ⟨r, rfl⟩
  have e0 : (Sum.inl H.s :: r : List (U ⊕ (I × G.V))).filterMap (transferRead G.port) =
      Sum.inl H.s :: r.filterMap (transferRead G.port) := List.filterMap_cons_some rfl
  obtain ⟨k1, k2, k3⟩ := transfer_trace (H := H) (G := G)
    ((Sum.inl H.s :: r : List (U ⊕ (I × G.V))).filterMap (transferRead G.port)) r (Sum.inl H.s) (Sum.inl H.s) hw (Or.inl rfl)
  rw [← e0] at k1 k2 k3
  refine ⟨⟨by rw [e0]; rfl, ?_, k2, fun x => List.mem_filterMap.2 ⟨_, hC _, transferRead_at G.port_ne x⟩⟩, ?_⟩
  · obtain ⟨g, hg⟩ := List.getLast?_eq_some_iff.1 h2
    have e2 : List.filterMap (transferRead G.port) [(Sum.inl H.t : U ⊕ (I × G.V))] = [Sum.inl H.t] := by simp [transferRead]
    rw [hg, List.filterMap_append, e2]
    simp
  · have e1 : stepSum (transferW H G L₀ (Sum.inl H.s :: r)) (Sum.inl H.s :: r) =
        stepSum (transferLink H G (H.W ((Sum.inl H.s :: r : List (U ⊕ (I × G.V))).filterMap (transferRead G.port))))
          (Sum.inl H.s :: r) + ∑ i, stepSum (transferPart H G L₀
            (fun i => G.W ((Sum.inl H.s :: r : List (U ⊕ (I × G.V))).filterMap (transferComp i))) i) (Sum.inl H.s :: r) := by
      rw [← transfer_sum, ← stepSum_add]
      exact stepSum_congr _ (fun u v hs => transfer_split (hs.rel hw))
    rw [e1, k1]
    refine add_le_add le_rfl (Finset.sum_le_sum (fun i _ => ?_))
    rw [stepSum_parts (q := transferComp i) (fun x y => H.L i / L₀ *
        G.W ((Sum.inl H.s :: r : List (U ⊕ (I × G.V))).filterMap (transferComp i)) x y)
      (fun u v x y hu hv => by unfold transferPart; rw [hu, hv])
      (fun u v h => by
        unfold transferPart
        rcases h with h | h
        · rw [h]
        · rw [h]; cases transferComp i u <;> rfl), transfer_esum_mul]
    have k4 := hT _ (transfer_inner_valid i hw h1 h2) (transfer_cover i hC)
    have k5 : transferPasses G.port (parts (transferComp i) (Sum.inl H.s :: r)) =
        transferCount i ((Sum.inl H.s :: r : List (U ⊕ (I × G.V))).filterMap (transferRead G.port)) := by
      rw [k3 i]
      unfold transferPasses
      rw [← transferRun_eq (m := none) (by rfl), transferRun_out (q := transferComp i) rfl]
      rfl
    rw [k5, parts_flatten] at k4
    exact mul_le_mul_of_nonneg_left k4 (div_pos (H.L_pos i) hL).le

open Classical in
/-- **An offline play becomes an offline walk**: each pass is replaced by a tour of the component. -/
theorem transfer_offline [Fintype I] {g : U ⊕ (I × Bool) → U ⊕ (I × Bool) → ℝ} {f : I → G.V → G.V → ℝ}
    (hf : ∀ i x y, f i x y = f i y x) {Q : I → List G.V} {q : I → ℝ}
    (hQ : ∀ i, (Q i).head? = some (G.port false) ∧ (Q i).getLast? = some (G.port true) ∧ (Q i).IsChain G.Adj ∧ ∀ v, v ∈ Q i)
    (hq : ∀ i, H.L i / L₀ * stepSum (f i) (Q i) ≤ q i) : ∀ (P : List (U ⊕ (I × Bool))) (x : U ⊕ (I × Bool)),
      (x :: P).IsChain H.Move → ∃ R : List (U ⊕ (I × G.V)), (transferAt G.port x :: R).IsChain (TransferAdj H G) ∧
        (∀ y, (x :: P).getLast? = some y → (transferAt G.port x :: R).getLast? = some (transferAt G.port y)) ∧
        (∀ y ∈ x :: P, transferAt G.port y ∈ transferAt G.port x :: R) ∧
        (∀ i, transferCount i (x :: P) ≠ 0 → ∀ v, Sum.inr (i, v) ∈ transferAt G.port x :: R) ∧
        stepSum (transferGlue H G L₀ g f) (transferAt G.port x :: R) ≤
          stepSum (fun x y => if H.Adj x y then g x y else 0) (x :: P) + ∑ i, transferCount i (x :: P) * q i
  | [], x, _ => ⟨[], by simp, by simp, by simp, fun i h => absurd rfl h, by simp [stepSum, transferCount]⟩
  | y :: P, x, hc => by
    obtain ⟨h1, h2⟩ := List.isChain_cons_cons.1 hc
    obtain ⟨R, r1, r2, r3, r4, r5⟩ := transfer_offline hf hQ hq P y h2
    have r2 : ∀ z, (x :: y :: P).getLast? = some z → (transferAt G.port y :: R).getLast? = some (transferAt G.port z) :=
      fun z hz => r2 z (by simpa using hz)
    have hcount : ∀ i, transferCount i (x :: y :: P) = (if transferPass i x y then 1 else 0) + transferCount i (y :: P) :=
      fun i => rfl
    rcases h1 with rfl | h1 | ⟨i, c, rfl, rfl⟩
    · -- no move
      have hn : ∀ i, ¬ transferPass i x x := by
        rintro i ⟨c, h, h'⟩
        rw [h] at h'
        simp at h'
      have hcount : ∀ i, transferCount i (x :: x :: P) = transferCount i (x :: P) := fun i => by
        rw [hcount, ite_eq_right (hn i), zero_add]
      refine ⟨R, r1, r2, fun z hz => r3 z (by simpa using hz), fun i hi => r4 i (by rwa [hcount] at hi), ?_⟩
      simp only [hcount]
      rw [stepSum]
      rw [ite_eq_right (H.adj_irrefl x), zero_add]
      exact r5
    · -- a link
      have hn : ∀ i, ¬ transferPass i x y := by
        rintro i ⟨c, rfl, rfl⟩
        exact H.apart _ _ _ h1
      have hcount : ∀ i, transferCount i (x :: y :: P) = transferCount i (y :: P) := fun i => by
        rw [hcount, ite_eq_right (hn i), zero_add]
      refine ⟨transferAt G.port y :: R, List.isChain_cons_cons.2 ⟨Or.inr ⟨x, y, rfl, rfl, h1⟩, r1⟩,
        fun z hz => by rw [List.getLast?_cons_cons]; exact r2 z hz, fun z hz => ?_,
        fun i hi v => List.mem_cons_of_mem _ (r4 i (by rwa [hcount] at hi) v), ?_⟩
      · rcases List.mem_cons.1 hz with rfl | hz
        · simp
        · exact List.mem_cons_of_mem _ (r3 z hz)
      · simp only [hcount]
        simp only [stepSum] at r5 ⊢
        rw [transferGlue_link h1, ite_eq_left h1]
        linarith
    · -- a pass
      obtain ⟨T, t1, t2, t3, t4, t5⟩ : ∃ T : List G.V, T.head? = some (G.port c) ∧ T.getLast? = some (G.port !c) ∧
          T.IsChain G.Adj ∧ (∀ v, v ∈ T) ∧ stepSum (f i) T = stepSum (f i) (Q i) := by
        obtain ⟨q1, q2, q3, q4⟩ := hQ i
        cases c
        · exact ⟨Q i, q1, q2, q3, q4, rfl⟩
        · refine ⟨(Q i).reverse, by rw [List.head?_reverse, q2], by rw [List.getLast?_reverse, q1]; rfl, ?_,
            fun v => List.mem_reverse.2 (q4 v), stepSum_reverse _ (hf i) _⟩
          rw [List.isChain_reverse]
          exact q3.imp (fun x y h => G.adj_symm _ _ h)
      obtain ⟨T, rfl⟩ : ∃ T', T = G.port c :: T' := by
        match T, t1 with
        | v :: T, t1 =>
          obtain rfl : v = G.port c := by simpa using t1
          exact ⟨T, rfl⟩
      obtain ⟨T₀, hT₀⟩ := List.getLast?_eq_some_iff.1 t2
      -- the tour in the graph
      let e : G.V → U ⊕ (I × G.V) := fun v => Sum.inr (i, v)
      have hmap : (G.port c :: T).map e = T₀.map e ++ [e (G.port !c)] := by rw [hT₀]; simp
      have hne : G.port c ≠ G.port !c := by
        cases c
        · exact G.port_ne
        · exact G.port_ne.symm
      obtain ⟨T₁, hT₁⟩ : ∃ T₁, T₀.map e = e (G.port c) :: T₁ := by
        cases hT : T₀ with
        | nil =>
          rw [hT] at hT₀
          simp only [List.nil_append, List.cons.injEq] at hT₀
          exact absurd hT₀.1 hne
        | cons v T₁ =>
          rw [hT] at hT₀
          simp only [List.cons_append, List.cons.injEq] at hT₀
          exact ⟨T₁.map e, by rw [hT₀.1]; rfl⟩
      have hchain : (T₀.map e ++ [e (G.port !c)]).IsChain (TransferAdj H G) := by
        rw [← hmap, List.isChain_map]
        exact t3.imp (fun x y h => Or.inl ⟨i, x, y, rfl, rfl, h⟩)
      have hcost : stepSum (transferGlue H G L₀ g f) (T₀.map e ++ [e (G.port !c)]) = H.L i / L₀ * stepSum (f i) (Q i) := by
        rw [← hmap, stepSum_map, ← t5, ← transfer_mul]
        exact stepSum_congr _ (fun x y _ => transferGlue_inner i x y)
      have hall : ∀ v, Sum.inr (i, v) ∈ T₀.map e ++ [e (G.port !c)] := fun v => by
        rw [← hmap]; exact List.mem_map_of_mem (f := e) (t4 v)
      have hsub : ∀ z ∈ T₀.map e ++ [e (G.port !c)], z ∈ T₀.map e ++ e (G.port !c) :: R := fun z hz => by
        rcases List.mem_append.1 hz with hz | hz
        · exact List.mem_append_left _ hz
        · exact List.mem_append_right _ (by rw [List.mem_singleton.1 hz]; simp)
      have key : transferAt G.port (Sum.inr (i, c)) :: (T₁ ++ e (G.port !c) :: R) = T₀.map e ++ e (G.port !c) :: R := by
        rw [hT₁]; rfl
      refine ⟨T₁ ++ e (G.port !c) :: R, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [key]
      · exact List.isChain_split.2 ⟨hchain, r1⟩
      · intro z hz
        rw [List.getLast?_append_of_ne_nil _ (by simp)]
        exact r2 z hz
      · intro z hz
        rcases List.mem_cons.1 hz with rfl | hz
        · exact hsub _ (hall _)
        · exact List.mem_append_right _ (r3 z hz)
      · intro j hj v
        by_cases hij : i = j
        · subst hij; exact hsub _ (hall v)
        · refine List.mem_append_right _ (r4 j ?_ v)
          rw [hcount, ite_eq_right, zero_add] at hj
          · exact hj
          · rintro ⟨d, h, -⟩
            simp only [Sum.inr.injEq, Prod.mk.injEq] at h
            exact hij h.1
      · rw [EstimatesLevels.stepSum_split, hcost]
        have s1 : ∑ j, (transferCount j (Sum.inr (i, c) :: Sum.inr (i, !c) :: P) : ℝ) * q j =
            q i + ∑ j, (transferCount j (Sum.inr (i, !c) :: P) : ℝ) * q j := by
          have : ∀ j, (transferCount j (Sum.inr (i, c) :: Sum.inr (i, !c) :: P) : ℝ) * q j =
              (if i = j then q j else 0) + (transferCount j (Sum.inr (i, !c) :: P) : ℝ) * q j := by
            intro j
            rw [hcount]
            by_cases hij : i = j
            · subst hij
              rw [ite_eq_left ⟨c, rfl, rfl⟩, ite_eq_left rfl]; push_cast; ring
            · rw [ite_eq_right, ite_eq_right hij, zero_add, zero_add]
              rintro ⟨d, h, -⟩
              simp only [Sum.inr.injEq, Prod.mk.injEq] at h
              exact hij h.1
          rw [Finset.sum_congr rfl (fun j _ => this j), Finset.sum_add_distrib, Finset.sum_ite_eq Finset.univ i,
            ite_eq_left (Finset.mem_univ i)]
        rw [s1]
        rw [stepSum, ite_eq_right (H.apart i c !c), zero_add]
        have := hq i
        have r5 : stepSum (transferGlue H G L₀ g f) (e (G.port !c) :: R) ≤ _ := r5
        linarith

end graph

/-! ## From walks to all algorithms -/

/-- **An adversary on a finite graph**: if every walk from `s` to `t` through all nodes pays `R` times some offline walk under the
weights it meets, then every algorithm that explores all instances has ratio at least `R` on an instance with `ϑ = θ`.  (As
`EstimatesExit.cell_instance`, but only the walks from `s` to `t` count.) -/
theorem transfer_instance (A : Algorithm) (hsol : ∀ I : Instance, Solves A I) {V : Type} [Fintype V] {Adj : V → V → Prop}
    (hsy : ∀ x y, Adj x y → Adj y x) (hir : ∀ x, ¬ Adj x x) {s t : V} (hst : s ≠ t)
    (hconn : ∃ P : List V, P.head? = some s ∧ P.getLast? = some t ∧ P.IsChain Adj ∧ ∀ v, v ∈ P)
    {lo : V → V → ℝ} (hlos : ∀ x y, lo x y = lo y x) (hlop : ∀ x y, Adj x y → 0 < lo x y) {W : List V → V → V → ℝ}
    (hWs : ∀ h x y, W h x y = W h y x) (hWl : ∀ h x y, Adj x y → lo x y ≤ W h x y) {θ R : ℝ}
    (hWh : ∀ h x y, Adj x y → W h x y ≤ θ * lo x y)
    (hstab : ∀ h v x y, Adj x y → x ∈ h ∨ y ∈ h → W (h ++ [v]) x y = W h x y) (hθ : 1 ≤ θ) (hR : 0 ≤ R)
    (hpay : ∀ w : List V, w.head? = some s → w.getLast? = some t → w.IsChain Adj → (∀ v, v ∈ w) →
      ∃ P : List V, P.head? = some s ∧ P.getLast? = some t ∧ P.IsChain Adj ∧ (∀ v, v ∈ P) ∧
        R * stepSum (W w) P ≤ stepSum (W w) w) :
    ∃ I : Instance, I.known.vartheta = θ ∧ R ≤ ratio A I := by
  classical
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let H : SimpleGraph (Fin (Fintype.card V)) :=
    { Adj := fun x y => Adj (e.symm x) (e.symm y)
      symm := ⟨fun x y h => hsy _ _ h⟩
      loopless := ⟨fun x h => hir _ h⟩ }
  have hAdj : ∀ x y, H.Adj x y ↔ Adj (e.symm x) (e.symm y) := fun _ _ => Iff.rfl
  have hmapChain : ∀ P : List V, P.IsChain Adj → (P.map e).IsChain H.Adj := by
    intro P hP
    rw [List.isChain_map]
    exact hP.imp (fun x y h => by rw [hAdj]; simpa using h)
  obtain ⟨P0, c1, c2, c3, c4⟩ := hconn
  obtain ⟨x0, y0, P1, rfl⟩ : ∃ x y l, P0 = x :: y :: l := by
    match P0, c1, c2 with
    | [], h, _ => simp at h
    | [x], h, h' =>
      simp at h h'
      exact absurd (h.symm.trans h') hst
    | x :: y :: l, _, _ => exact ⟨x, y, l, rfl⟩
  have hxy : Adj x0 y0 := (List.isChain_cons_cons.1 c3).1
  have hconn : H.Connected := by
    have hr : ∀ v, H.Reachable (e x0) v := fun v =>
      reachable_of_chain ((y0 :: P1).map e) (e x0) (hmapChain _ c3) v
        (List.mem_map.2 ⟨e.symm v, c4 _, by simp⟩)
    have : Nonempty (Fin (Fintype.card V)) := ⟨e x0⟩
    exact ⟨fun u v => (hr u).symm.trans (hr v)⟩
  let lo₁ : Sym2 (Fin (Fintype.card V)) → ℝ := Sym2.lift ⟨fun x y => lo (e.symm x) (e.symm y), fun x y => hlos _ _⟩
  let lo₂ : Sym2 (Fin (Fintype.card V)) → ℝ := fun q => if q ∈ H.edgeSet then lo₁ q else 1
  have hlo : ∀ x y, H.Adj x y → lo₂ s(x, y) = lo (e.symm x) (e.symm y) := fun x y h => ite_eq_left h
  have hlopos : ∀ q, 0 < lo₂ q := by
    intro q
    by_cases hq : q ∈ H.edgeSet
    · induction q with
      | h x y => rw [hlo x y hq]; exact hlop _ _ hq
    · show 0 < if q ∈ H.edgeSet then lo₁ q else 1
      rw [ite_eq_right hq]; exact one_pos
  let K : Known :=
    { n := Fintype.card V
      G := H
      connected := hconn
      lo := lo₂
      hi := fun q => θ * lo₂ q
      lo_pos := fun q _ => hlopos q
      lo_le_hi := fun q _ => by nlinarith [hlopos q]
      s := e s
      t := e t
      s_ne_t := fun h => hst (e.injective h) }
  have hvar : K.vartheta = θ := by
    have : Nonempty K.G.edgeSet :=
      ⟨⟨s(e x0, e y0), by
        show H.Adj (e x0) (e y0)
        rw [hAdj]; simpa using hxy⟩⟩
    have hc : ∀ q : K.G.edgeSet, K.hi q / K.lo q = θ := fun q => mul_div_cancel_right₀ θ (hlopos q).ne'
    simp only [Known.vartheta, hc, ciSup_const]
  let W₁ : List (Fin K.n) → Sym2 (Fin K.n) → ℝ := fun h =>
    Sym2.lift ⟨fun x y => W (h.map e.symm) (e.symm x) (e.symm y), fun x y => hWs _ _ _⟩
  let pol : List (Fin K.n) → Sym2 (Fin K.n) → ℝ := fun h q => if q ∈ K.G.edgeSet then W₁ h q else 1
  have hpol : ∀ h x y, K.G.Adj x y → pol h s(x, y) = W (h.map e.symm) (e.symm x) (e.symm y) := fun h x y hxy => ite_eq_left hxy
  have hmem : ∀ h, ∀ q ∈ K.G.edgeSet, K.lo q ≤ pol h q ∧ pol h q ≤ K.hi q := by
    intro h q hq
    induction q with
    | h x y =>
      rw [hpol h x y hq]
      show lo₂ s(x, y) ≤ _ ∧ _ ≤ θ * lo₂ s(x, y)
      rw [hlo x y hq]
      exact ⟨hWl _ _ _ hq, hWh _ _ _ hq⟩
  have hst' : ∀ h v q, (∃ x ∈ h, x ∈ q) → pol (h ++ [v]) q = pol h q := by
    intro h v q hq
    induction q with
    | h x y =>
      by_cases hadj : K.G.Adj x y
      · rw [hpol _ x y hadj, hpol _ x y hadj, List.map_append]
        refine hstab _ _ _ _ hadj ?_
        obtain ⟨z, hz, hzq⟩ := hq
        rcases Sym2.mem_iff.1 hzq with rfl | rfl
        · exact Or.inl (List.mem_map_of_mem hz)
        · exact Or.inr (List.mem_map_of_mem hz)
      · have : ¬ s(x, y) ∈ K.G.edgeSet := hadj
        simp only [pol, this, ite_false]
  obtain ⟨h, ⟨d1, d2⟩, d3, d4, d5⟩ := adaptive_instance A K pol hmem hst' hsol
  have hcost : ∀ l : List (Fin K.n), l.IsChain K.G.Adj →
      walkWeight (pol h) l = stepSum (W (h.map e.symm)) (l.map e.symm) := by
    intro l hl
    rw [← stepSum_eq_walkWeight, stepSum_map]
    exact stepSum_congr l (fun x y hs => hpol h x y (hs.rel hl))
  have hnn : ∀ l : List (Fin K.n), l.IsChain K.G.Adj → 0 ≤ walkWeight (pol h) l := by
    intro l hl
    rw [← stepSum_eq_walkWeight, ← stepSum_zero (M := ℝ) l]
    exact stepSum_le l (fun x y hs => (hlopos _).le.trans (hmem h s(x, y) (hs.rel hl)).1)
  obtain ⟨P, p1, p2, p3, p4, p5⟩ := hpay (h.map e.symm) (by rw [List.head?_map, d3]; simp [K]) (by
      rw [List.getLast?_map]
      cases hl : h.getLast? with
      | none =>
        have : h = [] := by simpa using hl
        rw [this] at d3; simp at d3
      | some z =>
        rw [List.getLastD_eq_getLast?, hl] at d1
        have d1 : z = e t := d1
        simp [d1]) (by rw [List.isChain_map]; exact d4) (fun v => List.mem_map.2 ⟨e v, d2 (e v), by simp⟩)
  have hopos : 0 < opt ⟨K, pol h, hmem h⟩ := by
    have : Nonempty (Fin K.n) := ⟨K.s⟩
    obtain ⟨⟨u, v⟩, hmin⟩ := Finite.exists_min (fun q : Fin K.n × Fin K.n => lo₂ s(q.1, q.2))
    refine (hlopos s(u, v)).trans_le (le_csInf ⟨_, K.tour, K.tour_spec, rfl⟩ ?_)
    rintro _ ⟨Q, ⟨q1, q2, q3, -⟩, rfl⟩
    match Q, q1, q2, q3 with
    | [], q1, _, _ => simp at q1
    | [x], q1, q2, _ =>
      simp at q1 q2
      exact absurd (q1.symm.trans q2) K.s_ne_t
    | x :: y :: l, _, _, q3 =>
      have q4 := List.isChain_cons_cons.1 q3
      have r1 : lo₂ s(x, y) ≤ pol h s(x, y) := (hmem h _ q4.1).1
      have r2 := hnn _ q4.2
      have r3 := hmin (x, y)
      show lo₂ s(u, v) ≤ pol h s(x, y) + walkWeight (pol h) (y :: l)
      simp only at r3
      linarith
  have hople : opt ⟨K, pol h, hmem h⟩ ≤ stepSum (W (h.map e.symm)) P := by
    have hP := hmapChain P p3
    have htour : IsTour K (P.map e) := by
      refine ⟨by rw [List.head?_map, p1]; rfl, by rw [List.getLast?_map, p2]; rfl, hP, fun v => ?_⟩
      have hv : e (e.symm v) = v := by simp
      exact hv ▸ List.mem_map_of_mem (f := e) (p4 (e.symm v))
    refine (csInf_le ⟨0, ?_⟩ ⟨P.map e, htour, rfl⟩ :
      opt ⟨K, pol h, hmem h⟩ ≤ walkWeight (pol h) (P.map e)).trans ?_
    · rintro _ ⟨Q, ⟨-, -, q3, -⟩, rfl⟩
      exact hnn Q q3
    · rw [hcost _ hP]
      simp [Function.comp_def]
  refine ⟨⟨K, pol h, hmem h⟩, hvar, ?_⟩
  unfold ratio
  rw [le_div_iff₀ hopos, d5, hcost h d4]
  linarith [mul_le_mul_of_nonneg_left hople hR]

/-- **The transfer, for one component.**  Let the adversary keep the value `1 + S` at debt `D` in a finite game (`H.Value S D`), in
which some play exists.  Let `G` be a component with floor `b` and return price `L₀` that has the price `transferPhi` of its passes and
whose floor misses `1 + S` times its offline tour by at most `D L₀`.  Then every algorithm that explores all instances has ratio at
least `1 + S` on an instance with `ϑ = θ`, for every `θ ≥ 1 + σ`. -/
theorem transfer_component {U I : Type} [Fintype U] [Fintype I] {σ S D θ a p ω b L₀ : ℝ} (H : TransferHost U I σ)
    (G : Gadget σ a p ω) (h0 : 0 ≤ σ) (hS : 0 ≤ 1 + S) (hL : 0 < L₀) (hT : TransferPrice G b L₀) (hd : (1 + S) * p ≤ b + D * L₀)
    (hplay : ∃ l, H.Play l) (hval : H.Value S D) (A : Algorithm) (hsol : ∀ I : Instance, Solves A I) (hθ : 1 + σ ≤ θ) :
    ∃ I : Instance, I.known.vartheta = θ ∧ 1 + S ≤ ratio A I := by
  classical
  have := G.fin
  have hc : ∀ i, 0 < H.L i / L₀ := fun i => div_pos (H.L_pos i) hL
  -- an offline play gives an offline walk
  have hwalk : ∀ (g : U ⊕ (I × Bool) → U ⊕ (I × Bool) → ℝ) (f : I → G.V → G.V → ℝ), (∀ i x y, f i x y = f i y x) →
      ∀ (Q : I → List G.V) (q : I → ℝ), (∀ i, (Q i).head? = some (G.port false) ∧ (Q i).getLast? = some (G.port true) ∧
        (Q i).IsChain G.Adj ∧ ∀ v, v ∈ Q i) → (∀ i, H.L i / L₀ * stepSum (f i) (Q i) ≤ q i) →
      ∀ P, H.Play P → (∀ i, transferCount i P = 1) → ∃ R : List (U ⊕ (I × G.V)), R.head? = some (Sum.inl H.s) ∧
        R.getLast? = some (Sum.inl H.t) ∧ R.IsChain (TransferAdj H G) ∧ (∀ v, v ∈ R) ∧
        stepSum (transferGlue H G L₀ g f) R ≤ stepSum (fun x y => if H.Adj x y then g x y else 0) P + ∑ i, q i := by
    intro g f hf Q q hQ hq P ⟨p1, p2, p3, p4⟩ hP
    obtain ⟨P', rfl⟩ : ∃ P', P = Sum.inl H.s :: P' := by
      match P, p1 with
      | u :: P', p1 =>
        obtain rfl : u = Sum.inl H.s := by simpa using p1
        exact ⟨P', rfl⟩
    obtain ⟨R, r1, r2, r3, r4, r5⟩ := transfer_offline (L₀ := L₀) (g := g) hf hQ hq P' _ p3
    refine ⟨_, rfl, r2 _ p2, r1, fun v => ?_, r5.trans (le_of_eq ?_)⟩
    · rcases v with u | ⟨i, x⟩
      · exact r3 _ (p4 (Sum.inl u))
      · exact r4 i (by rw [hP i]; exact one_ne_zero) x
    · congr 1
      exact Finset.sum_congr rfl (fun i _ => by rw [hP i, Nat.cast_one, one_mul])
  refine transfer_instance A hsol (V := U ⊕ (I × G.V)) (Adj := TransferAdj H G) (s := Sum.inl H.s) (t := Sum.inl H.t)
    (lo := transferGlue H G L₀ H.lo (fun _ => G.lo)) (W := transferW H G L₀) (fun _ _ h => h.symm) TransferAdj.irrefl
    (fun h => H.s_ne_t (Sum.inl.inj h)) ?_ (transferGlue_symm H.lo_symm (fun _ => G.lo_symm)) ?_
    (fun h => transferGlue_symm (H.W_symm _) (fun _ => G.W_symm _)) ?_ ?_ ?_ (by linarith) hS ?_
  · obtain ⟨l, hl⟩ := hplay
    obtain ⟨P, hP, hP1, -⟩ := hval l hl
    obtain ⟨Q, hQ⟩ := G.conn
    obtain ⟨R, r1, r2, r3, r4, -⟩ := hwalk (fun _ _ => 0) (fun _ _ _ => 0) (fun _ _ _ => rfl) (fun _ => Q) (fun _ => 0)
      (fun _ => hQ) (fun i => by rw [stepSum_zero, mul_zero]) P hP hP1
    exact ⟨R, r1, r2, r3, r4⟩
  · rintro u v (⟨i, x, y, rfl, rfl, h⟩ | ⟨x, y, rfl, rfl, h⟩)
    · rw [transferGlue_inner]; exact mul_pos (hc i) (G.lo_pos x y)
    · rw [transferGlue_link h]; exact H.lo_pos x y h
  · rintro w u v (⟨i, x, y, rfl, rfl, h⟩ | ⟨x, y, rfl, rfl, h⟩)
    · unfold transferW
      rw [transferGlue_inner, transferGlue_inner]; exact mul_le_mul_of_nonneg_left (G.lo_le _ x y) (hc i).le
    · unfold transferW
      rw [transferGlue_link h, transferGlue_link h]; exact H.lo_le _ x y h
  · rintro w u v (⟨i, x, y, rfl, rfl, h⟩ | ⟨x, y, rfl, rfl, h⟩)
    · unfold transferW
      rw [transferGlue_inner, transferGlue_inner]
      have k1 := mul_le_mul_of_nonneg_left (G.le_hi (w.filterMap (transferComp i)) x y) (hc i).le
      have k2 := mul_le_mul_of_nonneg_right hθ (mul_pos (hc i) (G.lo_pos x y)).le
      linarith
    · unfold transferW
      rw [transferGlue_link h, transferGlue_link h]
      exact (H.le_hi _ x y h).trans (mul_le_mul_of_nonneg_right hθ (H.lo_pos x y h).le)
  · rintro w v u u' (⟨i, x, y, rfl, rfl, h⟩ | ⟨x, y, rfl, rfl, h⟩) hm
    · unfold transferW
      rw [transferGlue_inner, transferGlue_inner, List.filterMap_append, W_append h]
      rcases hm with hm | hm
      · exact Or.inl (List.mem_filterMap.2 ⟨_, hm, transferComp_same i x⟩)
      · exact Or.inr (List.mem_filterMap.2 ⟨_, hm, transferComp_same i y⟩)
    · unfold transferW
      rw [transferGlue_link h, transferGlue_link h, List.filterMap_append]
      cases hv : transferRead G.port v with
      | none => rw [List.filterMap_cons_none hv, List.filterMap_nil, List.append_nil]
      | some n =>
        rw [List.filterMap_cons_some hv, List.filterMap_nil]
        refine H.stable _ _ _ _ h ?_
        rcases hm with hm | hm
        · exact Or.inl (List.mem_filterMap.2 ⟨_, hm, transferRead_at G.port_ne x⟩)
        · exact Or.inr (List.mem_filterMap.2 ⟨_, hm, transferRead_at G.port_ne y⟩)
  · intro w w1 w2 w3 w4
    obtain ⟨hpl, hcost⟩ := transfer_cost (H := H) hL hT w1 w2 w3 w4
    obtain ⟨P, hP, hP1, hle⟩ := hval _ hpl
    have htour : ∀ i, ∃ Q : List G.V, (Q.head? = some (G.port false) ∧ Q.getLast? = some (G.port true) ∧ Q.IsChain G.Adj ∧
        ∀ v, v ∈ Q) ∧ stepSum (G.W (w.filterMap (transferComp i))) Q ≤ p := by
      intro i
      obtain ⟨Q, q1, q2, q3, q4, q5⟩ := G.tour _ (transfer_inner_valid i w3 w1 w2) (transfer_cover i w4)
      rw [parts_flatten] at q5
      exact ⟨Q, ⟨q1, q2, q3, q4⟩, q5⟩
    choose Q hQ hQp using htour
    obtain ⟨R, r1, r2, r3, r4, r5⟩ := hwalk (H.W (w.filterMap (transferRead G.port)))
      (fun i => G.W (w.filterMap (transferComp i))) (fun _ => G.W_symm _) Q (fun i => H.L i / L₀ * p) hQ
      (fun i => mul_le_mul_of_nonneg_left (hQp i) (hc i).le) P hP hP1
    refine ⟨R, r1, r2, r3, r4, ?_⟩
    have k1 := mul_le_mul_of_nonneg_left r5 hS
    have k2 : ∑ i, H.L i / L₀ * ((1 + S) * p) ≤ ∑ i, H.L i / L₀ * (b + D * L₀) :=
      Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left hd (hc i).le)
    have k3 : (1 + S) * ∑ i, H.L i / L₀ * p = ∑ i, H.L i / L₀ * ((1 + S) * p) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun i _ => by ring)
    have k4 : ∑ i, H.L i / L₀ * (b + D * L₀) = ∑ i, H.L i / L₀ * b + D * ∑ i, H.L i := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun i _ => by field_simp)
    have k5 : ∑ i, H.L i / L₀ * (b + transferPhi (transferCount i (w.filterMap (transferRead G.port))) * L₀) =
        ∑ i, H.L i / L₀ * b + ∑ i, transferPhi (transferCount i (w.filterMap (transferRead G.port))) * H.L i := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun i _ => by field_simp)
    rw [mul_add, k3] at k1
    rw [k4] at k2
    rw [k5] at hcost
    change _ ≤ stepSum (transferW H G L₀ w) w
    have k1' : (1 + S) * stepSum (transferW H G L₀ w) R ≤ (1 + S) * H.pay (w.filterMap (transferRead G.port)) P +
        ∑ i, H.L i / L₀ * ((1 + S) * p) := k1
    linarith

/-- **The transfer**: a value `1 + S` of a finite game whose inner nodes are components of debt `D < 1` is a lower bound for the ratio
of every online strategy, for every `θ ≥ 1 + σ`.  The proof does not use `D < 1`.  It is asked
because for `D > 1` the debt predicates of `EstimatesPorts` say nothing (enlarge `L` and lower `b`; hub notes of #7518). -/
theorem transfer_value {U I : Type} [Fintype U] [Fintype I] {σ S D θ : ℝ} (H : TransferHost U I σ) (h0 : 0 ≤ σ) (hS : 0 ≤ 1 + S)
    (_hD : D < 1) (hG : TransferDebt σ S D) (hplay : ∃ l, H.Play l) (hval : H.Value S D) (A : Algorithm)
    (hsol : ∀ I : Instance, Solves A I) (hθ : 1 + σ ≤ θ) : ∃ I : Instance, I.known.vartheta = θ ∧ 1 + S ≤ ratio A I := by
  obtain ⟨a, p, ω, G, b, L, hL, -, -, -, hT, hd⟩ := hG
  exact transfer_component H G h0 hS hL hT hd hplay hval A hsol hθ

/-! ## A game with five nodes, two of them components -/

/-- The numbers of the plain nodes `0`, `5`, `6` and of the ports `1, 2` and `3, 4` of the two components. -/
def transferNum : Fin 3 ⊕ (Fin 2 × Bool) → ℕ
  | Sum.inl 0 => 0
  | Sum.inl 1 => 5
  | Sum.inl 2 => 6
  | Sum.inr (0, false) => 1
  | Sum.inr (0, true) => 2
  | Sum.inr (1, false) => 3
  | Sum.inr (1, true) => 4

/-- The plain node or port with a number. -/
def transferNode : ℕ → Fin 3 ⊕ (Fin 2 × Bool)
  | 0 => Sum.inl 0
  | 1 => Sum.inr (0, false)
  | 2 => Sum.inr (0, true)
  | 3 => Sum.inr (1, false)
  | 4 => Sum.inr (1, true)
  | 5 => Sum.inl 1
  | _ => Sum.inl 2

/-- The number of the other port of the same component; `7` for a plain node. -/
def transferPar : ℕ → ℕ
  | 1 => 2
  | 2 => 1
  | 3 => 4
  | 4 => 3
  | _ => 7

theorem transferNode_num : ∀ x, transferNode (transferNum x) = x := by decide
theorem transferNum_node : ∀ a < 7, transferNum (transferNode a) = a := by decide
theorem transferNum_lt : ∀ x, transferNum x < 7 := by decide
theorem transferNum_inj {x y : Fin 3 ⊕ (Fin 2 × Bool)} (h : transferNum x = transferNum y) : x = y := by
  rw [← transferNode_num x, h, transferNode_num]

instance (i : Fin 2) (x y : Fin 3 ⊕ (Fin 2 × Bool)) : Decidable (transferPass i x y) := by unfold transferPass; infer_instance

/-- All links but those between the two ports of one component. -/
def TransferFive (x y : Fin 3 ⊕ (Fin 2 × Bool)) : Prop := x ≠ y ∧ transferNum y ≠ transferPar (transferNum x)

instance (x y : Fin 3 ⊕ (Fin 2 × Bool)) : Decidable (TransferFive x y) := by unfold TransferFive; infer_instance

theorem transferFive_symm : ∀ x y, TransferFive x y → TransferFive y x := by decide
theorem transferFive_apart : ∀ i b c, ¬ TransferFive (Sum.inr (i, b)) (Sum.inr (i, c)) := by decide
theorem transferFive_pass : ∀ x y, transferNum y = transferPar (transferNum x) →
    ∃ i, transferPass i x y := by decide
theorem transferPass_num : ∀ i x y, transferPass i x y → transferNum y = transferPar (transferNum x) ∧
    (i = 0 → transferNum x ≤ 2) ∧ (i = 1 → 2 < transferNum x) := by decide
theorem transferPass_self : ∀ (i : Fin 2) (x : Fin 3 ⊕ (Fin 2 × Bool)), ¬ transferPass i x x := by decide
theorem transferPass_two : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
theorem transferPass_other : ∀ (i j : Fin 2) (x y : Fin 3 ⊕ (Fin 2 × Bool)), transferPass i x y → j ≠ i → ¬ transferPass j x y := by decide

/-- The order of the first visits. -/
def transferOrd (h : List (Fin 3 ⊕ (Fin 2 × Bool))) : List ℕ := h.foldl (fun o x => EstimatesLowerTwo.Game.push o (transferNum x)) []

theorem transferOrd_append (h : List (Fin 3 ⊕ (Fin 2 × Bool))) (v) :
    transferOrd (h ++ [v]) = EstimatesLowerTwo.Game.push (transferOrd h) (transferNum v) := by
  simp [transferOrd, List.foldl_append]

theorem mem_transferOrd (x : Fin 3 ⊕ (Fin 2 × Bool)) (h : List (Fin 3 ⊕ (Fin 2 × Bool))) :
    transferNum x ∈ transferOrd h ↔ x ∈ h := by
  induction h using List.reverseRecOn with
  | nil => simp [transferOrd]
  | append_singleton h v ih =>
    rw [transferOrd_append, EstimatesLowerTwo.Game.push, List.mem_append, List.mem_singleton]
    split_ifs with hv
    · rw [ih]
      refine ⟨Or.inl, ?_⟩
      rintro (h1 | rfl)
      · exact h1
      · exact ih.1 hv
    · rw [List.mem_append, ih, List.mem_singleton]
      exact or_congr Iff.rfl ⟨transferNum_inj, fun h => by rw [h]⟩

section five

open EstimatesMiddle

variable {C : Compact} {p q : ℕ}

theorem transfer_bounds (hn : C.n = 7) (hV : C.Valid p q) {a b : ℕ} (ha : a < 7) (hb : b < 7) :
    C.low a b = C.low b a ∧ C.high a b = C.high b a ∧
      (a ≠ b → 0 < C.low a b ∧ C.low a b ≤ C.high a b ∧ q * C.high a b ≤ p * C.low a b) := by
  have h := hV.2.1 ⟨a, by omega⟩ ⟨b, by omega⟩
  exact ⟨h.1, h.2.1, fun hab => h.2.2 (fun h => hab (congrArg Fin.val h))⟩

theorem transfer_wt_symm (hn : C.n = 7) (hV : C.Valid p q) (o : List ℕ) {a b : ℕ} (ha : a < 7) (hb : b < 7) :
    C.wt o a b = C.wt o b a := Compact.wt_symm hV o ⟨a, by omega⟩ ⟨b, by omega⟩

/-- The finite game of a table of answers `C` on seven numbers, with the return prices `L0`, `L1`. -/
noncomputable def transferHost (C : Compact) {p q : ℕ} (hn : C.n = 7) (hV : C.Valid p q) (hq : 0 < q) (L0 L1 : ℕ) (h0 : 0 < L0)
    (h1 : 0 < L1) : TransferHost (Fin 3) (Fin 2) ((p : ℝ) / q - 1) where
  Adj := TransferFive
  adj_symm := transferFive_symm
  adj_irrefl _ h := h.1 rfl
  apart := transferFive_apart
  lo x y := C.low (transferNum x) (transferNum y)
  lo_symm x y := by rw [(transfer_bounds hn hV (transferNum_lt x) (transferNum_lt y)).1]
  lo_pos x y h := by
    exact_mod_cast ((transfer_bounds hn hV (transferNum_lt x) (transferNum_lt y)).2.2 (fun h' => h.1 (transferNum_inj h'))).1
  W h x y := C.wt (transferOrd h) (transferNum x) (transferNum y)
  W_symm h x y := by rw [transfer_wt_symm hn hV _ (transferNum_lt x) (transferNum_lt y)]
  lo_le h x y hxy := by
    have k := (transfer_bounds hn hV (transferNum_lt x) (transferNum_lt y)).2.2 (fun h' => hxy.1 (transferNum_inj h'))
    unfold Compact.wt
    cases C.hit (List.range C.n) 0 (transferOrd h) (transferNum x) (transferNum y)
    · exact le_rfl
    · exact_mod_cast k.2.1
  le_hi h x y hxy := by
    have k := (transfer_bounds hn hV (transferNum_lt x) (transferNum_lt y)).2.2 (fun h' => hxy.1 (transferNum_inj h'))
    have hq' : (0 : ℝ) < q := Nat.cast_pos.2 hq
    have k1 : (C.low (transferNum x) (transferNum y) : ℝ) ≤ C.high (transferNum x) (transferNum y) := by exact_mod_cast k.2.1
    have k2 : (C.high (transferNum x) (transferNum y) : ℝ) ≤ (1 + ((p : ℝ) / q - 1)) * C.low (transferNum x) (transferNum y) := by
      have : (q : ℝ) * C.high (transferNum x) (transferNum y) ≤ p * C.low (transferNum x) (transferNum y) := by exact_mod_cast k.2.2
      rw [show (1 + ((p : ℝ) / q - 1)) * C.low (transferNum x) (transferNum y) =
        p * C.low (transferNum x) (transferNum y) / q by ring, le_div_iff₀ hq']
      linarith
    unfold Compact.wt
    cases C.hit (List.range C.n) 0 (transferOrd h) (transferNum x) (transferNum y)
    · exact k1.trans k2
    · exact k2
  stable h v x y _ hm := by
    rw [transferOrd_append, EstimatesLowerTwo.Game.push]
    split_ifs
    · rfl
    · rw [Compact.wt_append _ _ _ _ (hm.imp (mem_transferOrd x h).2 (mem_transferOrd y h).2)]
  L i := if i = 0 then L0 else L1
  L_pos i := by split_ifs <;> exact_mod_cast (by assumption)
  s := 0
  t := 2
  s_ne_t := by decide

/-! ### Tables of lower bounds -/

/-- **One move in the tables.**  `g a b v` bounds the paid weight at the number `v` from below, when `a` and `b` say whether the first
and the second component were passed; `g'` is the table after the move from `x` to `y` over a link of weight `w` or through a
component.  The first pass is free, each further one costs the return price. -/
def TransferStep (L0 L1 : ℕ) (g g' : Bool → Bool → ℕ → ℕ) (w x y : ℕ) : Prop :=
  ∀ a b, if y = transferPar x then
      (if x ≤ 2 then g' true b y ≤ g a b x + bif a then L0 else 0 else g' a true y ≤ g a b x + bif b then L1 else 0)
    else g' a b y ≤ g a b x + w

/-- The weight of the links of an offline play. -/
def transferTour (w : ℕ → ℕ → ℕ) (T : List ℕ) : ℕ := stepSum (fun a b => if a = b ∨ b = transferPar a then 0 else w a b) T

/-- **The adversary keeps the value `M / N` with debts `B / N`** after the first visits `o`, when `g` bounds the paid weight. -/
inductive TransferWins (C : Compact) (Ts : List (List ℕ)) (L0 L1 M N B : ℕ) : List ℕ → (Bool → Bool → ℕ → ℕ) → Prop
  | leaf {o : List ℕ} {g : Bool → Bool → ℕ → ℕ} (hc : ∀ x ∈ o, ∀ y ∈ o, x ≠ y → TransferStep L0 L1 g g (C.wt o x y) x y)
      (hall : ∀ x < 7, x ∈ o) (T : List ℕ) (hT : T ∈ Ts)
      (h : ∀ a b, M * transferTour (C.wt o) T + B ≤ N * (g a b 6 + (bif a then 0 else L0) + bif b then 0 else L1)) :
      TransferWins C Ts L0 L1 M N B o g
  | node {o : List ℕ} {g : Bool → Bool → ℕ → ℕ} (hc : ∀ x ∈ o, ∀ y ∈ o, x ≠ y → TransferStep L0 L1 g g (C.wt o x y) x y)
      (hex : ∃ x < 7, x ∉ o) (g' : ℕ → Bool → Bool → ℕ → ℕ)
      (h1 : ∀ x < 7, x ∉ o → ∀ y ∈ o, TransferStep L0 L1 g (g' x) (C.wt o y x) y x)
      (h2 : ∀ x < 7, x ∉ o → TransferWins C Ts L0 L1 M N B (o ++ [x]) (g' x)) : TransferWins C Ts L0 L1 M N B o g

theorem TransferWins.closed {Ts : List (List ℕ)} {L0 L1 M N B : ℕ} {o : List ℕ} {g : Bool → Bool → ℕ → ℕ}
    (h : TransferWins C Ts L0 L1 M N B o g) : ∀ x ∈ o, ∀ y ∈ o, x ≠ y → TransferStep L0 L1 g g (C.wt o x y) x y := by
  cases h <;> assumption

/-- A valid list of offline plays: from `0` to `6` through all numbers, each component passed once. -/
def TransferTours (Ts : List (List ℕ)) : Prop :=
  ∀ T ∈ Ts, T.head? = some 0 ∧ T.getLast? = some 6 ∧ (∀ a ∈ T, a < 7) ∧ (∀ a < 7, a ∈ T) ∧
    ∀ i : Fin 2, stepSum (fun a b => if transferPass i (transferNode a) (transferNode b) then 1 else 0) T = 1

instance (Ts : List (List ℕ)) : Decidable (TransferTours Ts) := by unfold TransferTours; infer_instance

section play

variable (hn : C.n = 7) (hV : C.Valid p q) (hq : 0 < q) {L0 L1 : ℕ} (h0 : 0 < L0) (h1 : 0 < L1)

/-- What a play has paid: its links, and the passes of each component but the first. -/
noncomputable def transferPaid (l : List (Fin 3 ⊕ (Fin 2 × Bool))) : ℝ :=
  (transferHost C hn hV hq L0 L1 h0 h1).pay l l + ((transferCount 0 l - 1 : ℕ) : ℝ) * L0 + ((transferCount 1 l - 1 : ℕ) : ℝ) * L1

/-- **Invariant**: after every beginning of a play some table that still wins bounds the paid weight. -/
theorem transfer_wins {Ts : List (List ℕ)} {M N B : ℕ} {g₀ : Bool → Bool → ℕ → ℕ} (hc : TransferWins C Ts L0 L1 M N B [0] g₀)
    (hg₀ : g₀ false false 0 = 0) (l : List (Fin 3 ⊕ (Fin 2 × Bool))) : l.head? = some (Sum.inl 0) →
    l.IsChain (transferHost C hn hV hq L0 L1 h0 h1).Move → ∃ g, TransferWins C Ts L0 L1 M N B (transferOrd l) g ∧
      ∃ u, l.getLast? = some u ∧ ((g (decide (transferCount 0 l ≠ 0)) (decide (transferCount 1 l ≠ 0)) (transferNum u) : ℕ) : ℝ) ≤
        transferPaid hn hV hq h0 h1 l := by
  classical
  induction l using List.reverseRecOn with
  | nil => intro h; simp at h
  | append_singleton l v ih =>
    intro hs hch
    rcases List.eq_nil_or_concat l with rfl | ⟨l', z, hz⟩
    · obtain rfl : v = Sum.inl 0 := by simpa using hs
      refine ⟨g₀, by simpa [transferOrd, EstimatesLowerTwo.Game.push, transferNum] using hc, Sum.inl 0, by simp, ?_⟩
      have : transferNum (Sum.inl 0) = 0 := rfl
      simp [transferPaid, TransferHost.pay, transferCount, stepSum, this, hg₀]
    · have hne : l ≠ [] := by rw [hz]; simp
      have hs' : l.head? = some (Sum.inl 0) := by rw [List.head?_append_of_ne_nil _ hne] at hs; exact hs
      rw [List.isChain_append] at hch
      obtain ⟨g, hf, u, hu, hg⟩ := ih hs' hch.1
      have hmv := hch.2.2 u (by simp [hu]) v (by simp)
      have hul : u ∈ l := List.mem_of_getLast? hu
      have hcount : ∀ i, transferCount i (l ++ [v]) = transferCount i l + if transferPass i u v then 1 else 0 := by
        intro i
        unfold transferCount
        rw [stepSum_append _ (y := v) (by rfl) l hu]
        simp only [stepSum, add_zero]
        congr 1
        split_ifs <;> rfl
      have hpay : (transferHost C hn hV hq L0 L1 h0 h1).pay (l ++ [v]) (l ++ [v]) =
          (transferHost C hn hV hq L0 L1 h0 h1).pay l l +
            if TransferFive u v then (C.wt (transferOrd l) (transferNum u) (transferNum v) : ℝ) else 0 := by
        have hstab : ∀ x y, x ∈ l → (if (transferHost C hn hV hq L0 L1 h0 h1).Adj x y then
            (transferHost C hn hV hq L0 L1 h0 h1).W (l ++ [v]) x y else 0) =
            if (transferHost C hn hV hq L0 L1 h0 h1).Adj x y then (transferHost C hn hV hq L0 L1 h0 h1).W l x y else 0 := by
          intro x y hx
          split_ifs with h
          · exact (transferHost C hn hV hq L0 L1 h0 h1).stable l v x y h (Or.inl hx)
          · rfl
        unfold TransferHost.pay
        rw [stepSum_append _ (y := v) (by rfl) l hu, hstab u v hul]
        simp only [stepSum, add_zero]
        congr 1
        · exact stepSum_congr l (fun x y hs => hstab x y (step_both hs).1)
        · exact if_congr Iff.rfl rfl rfl
      by_cases huv : u = v
      · -- no move
        subst huv
        have hc' : ∀ i, transferCount i (l ++ [u]) = transferCount i l := fun i => by
          rw [hcount, ite_eq_right (transferPass_self i u), add_zero]
        refine ⟨g, ?_, u, by simp, ?_⟩
        · rw [transferOrd_append, EstimatesLowerTwo.Game.push, ite_eq_left ((mem_transferOrd u l).2 hul)]; exact hf
        · unfold transferPaid at hg ⊢
          rw [hc', hc', hpay, ite_eq_right (fun h => h.1 rfl), add_zero]; exact hg
      · have hne' : transferNum u ≠ transferNum v := fun h => huv (transferNum_inj h)
        have huo := (mem_transferOrd u l).2 hul
        obtain ⟨g', hf', hst⟩ : ∃ g', TransferWins C Ts L0 L1 M N B (transferOrd (l ++ [v])) g' ∧
            TransferStep L0 L1 g g' (C.wt (transferOrd l) (transferNum u) (transferNum v)) (transferNum u) (transferNum v) := by
          rw [transferOrd_append, EstimatesLowerTwo.Game.push]
          by_cases hv : transferNum v ∈ transferOrd l
          · rw [ite_eq_left hv]
            exact ⟨g, hf, hf.closed _ huo _ hv hne'⟩
          · rw [ite_eq_right hv]
            cases hf with
            | leaf _ hall => exact absurd (hall _ (transferNum_lt v)) hv
            | node _ _ g' k1 k2 => exact ⟨g' _, k2 _ (transferNum_lt v) hv, k1 _ (transferNum_lt v) hv _ huo⟩
        refine ⟨g', hf', v, by simp, ?_⟩
        have hst := hst (decide (transferCount 0 l ≠ 0)) (decide (transferCount 1 l ≠ 0))
        by_cases hpar : transferNum v = transferPar (transferNum u)
        · obtain ⟨i, hi⟩ := transferFive_pass u v hpar
          rw [ite_eq_left hpar] at hst
          have hpay' := hpay
          rw [ite_eq_right (fun h => h.2 hpar), add_zero] at hpay'
          have hfee : ∀ n L : ℕ, ((n + 1 - 1 : ℕ) : ℝ) * L = ((n - 1 : ℕ) : ℝ) * L + ((bif decide (n ≠ 0) then L else 0 : ℕ) : ℝ) := by
            intro n L
            cases n with
            | zero => simp
            | succ n => simp; ring
          obtain ⟨-, i0, i1⟩ := transferPass_num i u v hi
          rcases transferPass_two i with rfl | rfl
          · rw [ite_eq_left (i0 rfl)] at hst
            have c0 : transferCount 0 (l ++ [v]) = transferCount 0 l + 1 := by rw [hcount, ite_eq_left hi]
            have c1 : transferCount 1 (l ++ [v]) = transferCount 1 l := by
              rw [hcount, ite_eq_right (transferPass_other 0 1 u v hi (by decide)), add_zero]
            unfold transferPaid at hg ⊢
            rw [c0, c1, hpay', hfee, decide_eq_true (Nat.succ_ne_zero _)]
            have hst := (Nat.cast_le (α := ℝ)).2 hst
            rw [Nat.cast_add] at hst
            linarith
          · rw [ite_eq_right (not_le.2 (i1 rfl))] at hst
            have c1 : transferCount 1 (l ++ [v]) = transferCount 1 l + 1 := by rw [hcount, ite_eq_left hi]
            have c0 : transferCount 0 (l ++ [v]) = transferCount 0 l := by
              rw [hcount, ite_eq_right (transferPass_other 1 0 u v hi (by decide)), add_zero]
            unfold transferPaid at hg ⊢
            rw [c0, c1, hpay', hfee, decide_eq_true (Nat.succ_ne_zero _)]
            have hst := (Nat.cast_le (α := ℝ)).2 hst
            rw [Nat.cast_add] at hst
            linarith
        · rw [ite_eq_right hpar] at hst
          have hc' : ∀ i, transferCount i (l ++ [v]) = transferCount i l := fun i => by
            rw [hcount, ite_eq_right (fun h => hpar (transferPass_num i u v h).1), add_zero]
          unfold transferPaid at hg ⊢
          have h5 : TransferFive u v := ⟨huv, hpar⟩
          rw [hc', hc', hpay, ite_eq_left h5]
          have hst := (Nat.cast_le (α := ℝ)).2 hst
          rw [Nat.cast_add] at hst
          linarith

theorem transfer_complete (x y : Fin 3 ⊕ (Fin 2 × Bool)) : (transferHost C hn hV hq L0 L1 h0 h1).Move x y := by
  by_cases h : x = y
  · exact Or.inl h
  · by_cases h' : transferNum y = transferPar (transferNum x)
    · exact Or.inr (Or.inr (transferFive_pass x y h'))
    · exact Or.inr (Or.inl ⟨h, h'⟩)

/-- A list of the table is an offline play. -/
theorem transfer_tour_play {T : List ℕ} {Ts : List (List ℕ)} (hTs : TransferTours Ts) (hT : T ∈ Ts) :
    (transferHost C hn hV hq L0 L1 h0 h1).Play (T.map transferNode) ∧ ∀ i, transferCount i (T.map transferNode) = 1 := by
  classical
  obtain ⟨t1, t2, t3, t4, t5⟩ := hTs T hT
  refine ⟨⟨by rw [List.head?_map, t1]; rfl, by rw [List.getLast?_map, t2]; rfl,
    chain_of_step _ (fun x y _ => transfer_complete hn hV hq h0 h1 x y), fun x => ?_⟩, fun i => ?_⟩
  · exact List.mem_map.2 ⟨transferNum x, t4 _ (transferNum_lt x), transferNode_num x⟩
  · unfold transferCount
    rw [stepSum_map]
    refine Eq.trans (stepSum_congr T (fun x y _ => ?_)) (t5 i)
    split_ifs <;> rfl

/-- **A winning table gives the value of the game.** -/
theorem transfer_five_value {Ts : List (List ℕ)} {M N B : ℕ} {g₀ : Bool → Bool → ℕ → ℕ} (hTs : TransferTours Ts) (hN : 0 < N)
    (hc : TransferWins C Ts L0 L1 M N B [0] g₀) (hg₀ : g₀ false false 0 = 0) {S D : ℝ} (hS : 1 + S = M / N)
    (hD : D * (L0 + L1) * N ≤ B) : (transferHost C hn hV hq L0 L1 h0 h1).Value S D := by
  classical
  intro l ⟨l1, l2, l3, l4⟩
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  obtain ⟨g, hf, u, hu, hg⟩ := transfer_wins hn hV hq h0 h1 hc hg₀ l l1 l3
  obtain rfl : u = Sum.inl 2 := by rw [l2] at hu; exact (Option.some.inj hu).symm
  obtain ⟨T, hT, hle⟩ : ∃ T ∈ Ts, ∀ a b, M * transferTour (C.wt (transferOrd l)) T + B ≤
      N * (g a b 6 + (bif a then 0 else L0) + bif b then 0 else L1) := by
    cases hf with
    | leaf _ _ T hT h => exact ⟨T, hT, h⟩
    | node _ hex =>
      obtain ⟨x, hx, hxo⟩ := hex
      rw [← transferNum_node x hx] at hxo
      exact absurd ((mem_transferOrd _ l).2 (l4 _)) hxo
  obtain ⟨hP, hP1⟩ := transfer_tour_play hn hV hq h0 h1 hTs hT
  refine ⟨T.map transferNode, hP, hP1, ?_⟩
  have hcost : (transferHost C hn hV hq L0 L1 h0 h1).pay l (T.map transferNode) = transferTour (C.wt (transferOrd l)) T := by
    have t3 := (hTs T hT).2.2.1
    have key : ∀ r : List ℕ, (∀ a ∈ r, a < 7) →
        (transferHost C hn hV hq L0 L1 h0 h1).pay l (r.map transferNode) = transferTour (C.wt (transferOrd l)) r := by
      intro r
      induction r with
      | nil => intro _; simp [TransferHost.pay, transferTour, stepSum]
      | cons a r ih =>
        intro h
        cases r with
        | nil => simp [TransferHost.pay, transferTour, stepSum]
        | cons b r =>
          have ih := ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
          have ha := h a (by simp)
          have hb := h b (by simp)
          unfold TransferHost.pay transferTour at ih ⊢
          simp only [List.map_cons, stepSum] at ih ⊢
          rw [ih, Nat.cast_add]
          congr 1
          have e2 : (transferHost C hn hV hq L0 L1 h0 h1).W l (transferNode a) (transferNode b) =
              (C.wt (transferOrd l) a b : ℝ) := by
            show (C.wt (transferOrd l) (transferNum (transferNode a)) (transferNum (transferNode b)) : ℝ) = _
            rw [transferNum_node a ha, transferNum_node b hb]
          rw [e2]
          have e : (transferHost C hn hV hq L0 L1 h0 h1).Adj (transferNode a) (transferNode b) ↔ ¬ (a = b ∨ b = transferPar a) := by
            show TransferFive _ _ ↔ _
            unfold TransferFive
            rw [transferNum_node a ha, transferNum_node b hb, not_or]
            refine and_congr (not_congr ⟨fun h => ?_, fun h => by rw [h]⟩) Iff.rfl
            rw [← transferNum_node a ha, h, transferNum_node b hb]
          by_cases h' : a = b ∨ b = transferPar a
          · rw [ite_eq_right (fun h => e.1 h h'), ite_eq_left h', Nat.cast_zero]
          · rw [ite_eq_left (e.2 h'), ite_eq_right h']
    exact key T t3
  have hphi : ∀ n L : ℕ, transferPhi n * (L : ℝ) = ((n - 1 : ℕ) : ℝ) * L + ((bif decide (n ≠ 0) then 0 else L : ℕ) : ℝ) := by
    intro n L
    unfold transferPhi
    cases n with
    | zero => simp
    | succ n => simp
  have hle := (Nat.cast_le (α := ℝ)).2 (hle (decide (transferCount 0 l ≠ 0)) (decide (transferCount 1 l ≠ 0)))
  push_cast only [Nat.cast_add, Nat.cast_mul] at hle
  have e0 : (transferHost C hn hV hq L0 L1 h0 h1).L 0 = L0 := rfl
  have e1 : (transferHost C hn hV hq L0 L1 h0 h1).L 1 = L1 := rfl
  rw [Fin.sum_univ_two, Fin.sum_univ_two, e0, e1, hphi, hphi, hcost, hS]
  have e6 : transferNum (Sum.inl 2) = 6 := rfl
  rw [e6] at hg
  unfold transferPaid at hg
  have k1 := mul_le_mul_of_nonneg_left hg hN'.le
  refine le_of_mul_le_mul_left ?_ hN'
  have k2 : (N : ℝ) * ((M : ℝ) / N * transferTour (C.wt (transferOrd l)) T + D * (L0 + L1)) =
      M * transferTour (C.wt (transferOrd l)) T + D * (L0 + L1) * N := by field_simp
  rw [k2]
  linarith

end play

/-! ### The check -/

/-- Constants for the guesses of the check: the numbers with `1` in all 32 places and in the four blocks of eight places, the top bits,
and the prices of a pass. -/
structure TransferConst where
  J : ℕ
  K : ℕ
  B0 : ℕ
  B1 : ℕ
  B2 : ℕ
  B3 : ℕ
  V0 : ℕ
  V1 : ℕ
  N0 : ℕ
  N1 : ℕ

/-- The entries of `G` at the number `x`, spread over the four blocks. -/
def transferSpread (k : TransferConst) (G x : ℕ) : ℕ :=
  Nat.add (Nat.add (Nat.mul (get G x) k.B0) (Nat.mul (get G (Nat.add 8 x)) k.B1))
    (Nat.add (Nat.mul (get G (Nat.add 16 x)) k.B2) (Nat.mul (get G (Nat.add 24 x)) k.B3))

/-- The entries of `G` at the number `x` after a first pass of its component. -/
def transferShift (k : TransferConst) (G x : ℕ) : ℕ :=
  bif Nat.ble x 2 then Nat.add (Nat.add (Nat.mul (get G x) k.B1) (Nat.mul (get G (Nat.add 16 x)) k.B3)) k.N0
  else Nat.add (Nat.add (Nat.mul (get G x) k.B2) (Nat.mul (get G (Nat.add 8 x)) k.B3)) k.N1

/-- The guessed distances from the new number `x`. -/
def transferRow (C : Compact) (c : Compact.Const) (k : TransferConst) (x : ℕ) : List Compact.Entry → ℕ → ℕ
  | [], v => v
  | e :: l, v => force (smin k.K v (Nat.add (bif Nat.beq x (transferPar e.p) then (bif Nat.ble x 2 then k.V0 else k.V1)
      else Nat.mul (C.ew c e x) k.J) e.d)) fun v => transferRow C c k x l v

/-- The guessed paid weights on arrival at `x`. -/
def transferArr (C : Compact) (c : Compact.Const) (k : TransferConst) (G x : ℕ) : List Compact.Entry → ℕ → ℕ
  | [], v => v
  | e :: l, v => force (bif Nat.beq x (transferPar e.p) then
        smin k.K (smin k.K v (transferShift k G e.p)) (Nat.add (transferSpread k G e.p) (bif Nat.ble x 2 then k.V0 else k.V1))
      else smin k.K v (Nat.add (transferSpread k G e.p) (Nat.mul (C.ew c e x) k.J))) fun v => transferArr C c k G x l v

/-- The old rows of guessed distances with the new row `d`. -/
def transferUpd (k : TransferConst) (d : ℕ) : List Compact.Entry → (List Compact.Entry → Bool) → Bool
  | [], F => F []
  | e :: l, F => force (smin k.K e.d (Nat.add (transferSpread k d e.p) d)) fun v =>
      transferUpd k d l fun l' => F (⟨e.p, e.m, v⟩ :: l')

/-- The row of the number `y`, or `0`. -/
def transferFind (y : ℕ) : List Compact.Entry → ℕ
  | [] => 0
  | e :: l => bif Nat.beq e.p y then e.d else transferFind y l

/-- The guessed weights after a first pass between the ports `x` and `y`. -/
def transferCross (k : TransferConst) (st : List Compact.Entry) (x y G : ℕ) : ℕ :=
  force (transferFind x st) fun a => force (transferFind y st) fun b =>
    bif Nat.beq a 0 || Nat.beq b 0 then G else
      force (smin k.K G (Nat.add (transferShift k G x) b)) fun G => smin k.K G (Nat.add (transferShift k G y) a)

/-- The check of one move. -/
def transferStep (L0 L1 G G' w x y : ℕ) : Bool :=
  bif Nat.beq y (transferPar x) then
    bif Nat.ble x 2 then
      force (get G' (Nat.add 8 y)) fun u => force (get G' (Nat.add 24 y)) fun v =>
        Nat.ble u (get G x) && Nat.ble u (Nat.add (get G (Nat.add 8 x)) L0) &&
        Nat.ble v (get G (Nat.add 16 x)) && Nat.ble v (Nat.add (get G (Nat.add 24 x)) L0)
    else
      force (get G' (Nat.add 16 y)) fun u => force (get G' (Nat.add 24 y)) fun v =>
        Nat.ble u (get G x) && Nat.ble u (Nat.add (get G (Nat.add 16 x)) L1) &&
        Nat.ble v (get G (Nat.add 8 x)) && Nat.ble v (Nat.add (get G (Nat.add 24 x)) L1)
  else
    Nat.ble (get G' y) (Nat.add (get G x) w) && Nat.ble (get G' (Nat.add 8 y)) (Nat.add (get G (Nat.add 8 x)) w) &&
    Nat.ble (get G' (Nat.add 16 y)) (Nat.add (get G (Nat.add 16 x)) w) &&
    Nat.ble (get G' (Nat.add 24 y)) (Nat.add (get G (Nat.add 24 x)) w)

/-- All moves between visited numbers. -/
def transferClos (C : Compact) (c : Compact.Const) (L0 L1 G : ℕ) : List Compact.Entry → Bool
  | [] => true
  | e :: l => (l.all fun e' => force (C.ew c e e'.p) fun w =>
      transferStep L0 L1 G G w e.p e'.p && transferStep L0 L1 G G w e'.p e.p) && transferClos C c L0 L1 G l

/-- The weight of an offline play. -/
def transferTourCost (C : Compact) (c : Compact.Const) (st : List Compact.Entry) : List ℕ → ℕ
  | a :: b :: l => Nat.add (bif Nat.beq a b || Nat.beq b (transferPar a) then 0 else C.look c st a b)
      (transferTourCost C c st (b :: l))
  | _ => 0

/-- **The check**: goes through all orders of first visits. -/
def transferScan (C : Compact) (c : Compact.Const) (k : TransferConst) (Ts : List (List ℕ)) (L0 L1 M N B : ℕ) :
    ℕ → List Compact.Entry → List ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _ => false
  | f + 1, st, u, r, G => transferClos C c L0 L1 G st &&
    match u with
    | [] =>
      match nth Ts (Nat.mod (Nat.shiftRight C.pick (Nat.mul 8 r)) 256) with
      | none => false
      | some T => force (Nat.add (Nat.mul M (transferTourCost C c st T)) B) fun z =>
        Nat.ble z (Nat.mul N (Nat.add (Nat.add (get G 6) L0) L1)) && Nat.ble z (Nat.mul N (Nat.add (get G 14) L1)) &&
        Nat.ble z (Nat.mul N (Nat.add (get G 22) L0)) && Nat.ble z (Nat.mul N (get G 30))
    | a :: u' => (a :: u').all fun x =>
      force (Compact.rnk (a :: u') r x) fun r' => force (C.mask (rem x (a :: u')).length r') fun m =>
      force (transferRow C c k x st (Nat.sub (Nat.mul 268435456 k.J) (Nat.mul (Nat.shiftLeft 268435456 (Nat.mul 32 x))
        (Nat.add 1 (Nat.add (Nat.pow 2 256) (Nat.add (Nat.pow 2 512) (Nat.pow 2 768))))))) fun d =>
      force (smin k.K (Nat.mul 268435456 k.J) (Nat.add (transferArr C c k G x st (Nat.mul 268435456 k.J)) d)) fun G₁ =>
      transferUpd k d st fun st' =>
        force (transferCross k (st' ++ [⟨x, m, d⟩]) 1 2 G₁) fun G₂ => force (transferCross k (st' ++ [⟨x, m, d⟩]) 3 4 G₂) fun G₃ =>
        force (transferCross k (st' ++ [⟨x, m, d⟩]) 1 2 G₃) fun G' =>
        (st.all fun e => force (C.ew c e x) fun w => transferStep L0 L1 G G' w e.p x) &&
        transferScan C c k Ts L0 L1 M N B f (st' ++ [⟨x, m, d⟩]) (rem x (a :: u')) r' G'

/-- The first table: nothing is paid at `0`. -/
def transferStart (J : ℕ) : ℕ := Nat.sub (Nat.mul 268435456 J) 268435456

/-- The first row of distances: `0` at the number `0` in all four blocks. -/
def transferStartRow (J : ℕ) : ℕ := Nat.sub (Nat.mul 268435456 J)
  (Nat.mul 268435456 (Nat.add 1 (Nat.add (Nat.pow 2 256) (Nat.add (Nat.pow 2 512) (Nat.pow 2 768)))))

/-- The whole check. -/
def transferCheck (C : Compact) (Ts : List (List ℕ)) (L0 L1 M N B : ℕ) : Bool :=
  force (pack C.lo) fun L => force (pack C.hi) fun H =>
  force (Nat.div (Nat.sub (Nat.pow 2 1024) 1) 4294967295) fun J =>
  force (Nat.mul 2147483648 J) fun K =>
  force (Nat.div (Nat.sub (Nat.pow 2 256) 1) 4294967295) fun B0 =>
  force (Nat.shiftLeft B0 256) fun B1 => force (Nat.shiftLeft B0 512) fun B2 => force (Nat.shiftLeft B0 768) fun B3 =>
  force (Nat.mul 268435456 (Nat.add B0 B2)) fun N0 => force (Nat.mul 268435456 (Nat.add B0 B1)) fun N1 =>
  force (Nat.add (Nat.mul L0 (Nat.add B1 B3)) N0) fun V0 => force (Nat.add (Nat.mul L1 (Nat.add B2 B3)) N1) fun V1 =>
  ((List.range 7).all fun x => (List.range 7).all fun y =>
    Nat.beq (get L (Nat.add (Nat.mul x 7) y)) (C.low x y) && Nat.beq (get H (Nat.add (Nat.mul x 7) y)) (C.high x y)) &&
  force (C.mask 6 0) fun m => force (transferStart J) fun G => force (transferStartRow J) fun d =>
  transferScan C ⟨L, H, J, K⟩ ⟨J, K, B0, B1, B2, B3, V0, V1, N0, N1⟩ Ts L0 L1 M N B 7 [⟨0, m, d⟩] [1, 2, 3, 4, 5, 6] 0 G

/-! ### Soundness of the check -/

/-- The table that a packed number stands for. -/
def transferTab (G : ℕ) (a b : Bool) (v : ℕ) : ℕ := get G ((bif b then 16 else 0) + (bif a then 8 else 0) + v)

theorem transferStep_spec {L0 L1 G G' w x y : ℕ} (h : transferStep L0 L1 G G' w x y = true) :
    TransferStep L0 L1 (transferTab G) (transferTab G') w x y := by
  unfold transferStep at h
  intro a b
  have e0 : ∀ G v, transferTab G false false v = get G v := fun G v => by simp [transferTab]
  have e1 : ∀ G v, transferTab G true false v = get G (Nat.add 8 v) := fun G v => by simp [transferTab]
  have e2 : ∀ G v, transferTab G false true v = get G (Nat.add 16 v) := fun G v => by simp [transferTab]
  have e3 : ∀ G v, transferTab G true true v = get G (Nat.add 24 v) := fun G v => by simp [transferTab]
  by_cases hy : y = transferPar x
  · rw [ite_eq_left hy]
    rw [show Nat.beq y (transferPar x) = true from by rw [hy]; exact Nat.beq_refl _, Bool.cond_true] at h
    by_cases hx : x ≤ 2
    · rw [ite_eq_left hx]
      rw [show Nat.ble x 2 = true from Nat.ble_eq_true_of_le hx, Bool.cond_true] at h
      simp only [force_eq, Bool.and_eq_true] at h
      obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
      cases a <;> cases b <;> simp only [e0, e1, e2, e3, Bool.cond_true, Bool.cond_false, add_zero]
      · exact Nat.le_of_ble_eq_true h1
      · exact Nat.le_of_ble_eq_true h3
      · exact Nat.le_of_ble_eq_true h2
      · exact Nat.le_of_ble_eq_true h4
    · rw [ite_eq_right hx]
      rw [show Nat.ble x 2 = false from by rw [Bool.eq_false_iff]; exact fun h => hx (Nat.le_of_ble_eq_true h),
        Bool.cond_false] at h
      simp only [force_eq, Bool.and_eq_true] at h
      obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
      cases a <;> cases b <;> simp only [e0, e1, e2, e3, Bool.cond_true, Bool.cond_false, add_zero]
      · exact Nat.le_of_ble_eq_true h1
      · exact Nat.le_of_ble_eq_true h2
      · exact Nat.le_of_ble_eq_true h3
      · exact Nat.le_of_ble_eq_true h4
  · rw [ite_eq_right hy]
    rw [show Nat.beq y (transferPar x) = false from by
      rw [Bool.eq_false_iff]; exact fun h => hy (Nat.eq_of_beq_eq_true h), Bool.cond_false] at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    cases a <;> cases b <;> simp only [e0, e1, e2, e3]
    · exact Nat.le_of_ble_eq_true h1
    · exact Nat.le_of_ble_eq_true h3
    · exact Nat.le_of_ble_eq_true h2
    · exact Nat.le_of_ble_eq_true h4

theorem transferUpd_spec (k : TransferConst) (d : ℕ) : ∀ (l : List Compact.Entry) (F : List Compact.Entry → Bool), ∃ l',
    transferUpd k d l F = F l' ∧ l'.map (fun e => (e.p, e.m)) = l.map (fun e => (e.p, e.m))
  | [], F => ⟨[], rfl, rfl⟩
  | e :: l, F => by
    simp only [transferUpd, force_eq]
    obtain ⟨l', h1, h2⟩ := transferUpd_spec k d l
      fun l' => F (⟨e.p, e.m, smin k.K e.d (Nat.add (transferSpread k d e.p) d)⟩ :: l')
    exact ⟨_, h1, by simp [h2]⟩

theorem transferClos_spec {c : Compact.Const} {w : ℕ → ℕ → ℕ} {L0 L1 G : ℕ} (hn : C.n = 7) :
    ∀ (l : List Compact.Entry) (S : List ℕ), Compact.Inv C c w S l → (∀ a ∈ Compact.ps l, a < 7 ∧ a ∉ S) → (Compact.ps l).Nodup →
      transferClos C c L0 L1 G l = true → (∀ a ∈ Compact.ps l, ∀ b ∈ Compact.ps l, w a b = w b a) →
      ∀ a ∈ Compact.ps l, ∀ b ∈ Compact.ps l, a ≠ b → TransferStep L0 L1 (transferTab G) (transferTab G) (w a b) a b
  | [], _, _, _, _, _, _, a, ha, _, _, _ => by simp [Compact.ps] at ha
  | e :: l, S, hi, h1, h2, h3, hs, a, ha, b, hb, hab => by
    simp only [transferClos, force_eq, Bool.and_eq_true, List.all_eq_true] at h3
    have h2' : e.p ∉ Compact.ps l ∧ (Compact.ps l).Nodup := List.nodup_cons.1 h2
    have key : ∀ y ∈ Compact.ps l, TransferStep L0 L1 (transferTab G) (transferTab G) (w e.p y) e.p y ∧
        TransferStep L0 L1 (transferTab G) (transferTab G) (w e.p y) y e.p := by
      intro y hy
      obtain ⟨e', he', rfl⟩ := List.mem_map.1 hy
      obtain ⟨k1, k2⟩ := h3.1 e' he'
      have k3 := h1 e'.p (List.mem_cons_of_mem _ hy)
      have k4 : C.ew c e e'.p = w e.p e'.p := hi.1 _ (by omega) (fun h => h2'.1 (h ▸ hy)) k3.2
      rw [k4] at k1 k2
      exact ⟨transferStep_spec k1, transferStep_spec k2⟩
    rcases List.mem_cons.1 (show a ∈ e.p :: Compact.ps l from ha) with rfl | ha'
    · rcases List.mem_cons.1 (show b ∈ e.p :: Compact.ps l from hb) with rfl | hb'
      · exact absurd rfl hab
      · exact (key b hb').1
    · rcases List.mem_cons.1 (show b ∈ e.p :: Compact.ps l from hb) with rfl | hb'
      · rw [hs a ha _ hb]; exact (key a ha').2
      · refine transferClos_spec hn l (e.p :: S) hi.2 (fun x hx => ⟨(h1 x (List.mem_cons_of_mem _ hx)).1, ?_⟩)
          h2'.2 h3.2 (fun x hx y hy => hs x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy)) a ha' b hb' hab
        simp only [List.mem_cons, not_or]
        exact ⟨fun h => h2'.1 (h ▸ hx), (h1 x (List.mem_cons_of_mem _ hx)).2⟩

theorem transferTourCost_eq {c : Compact.Const} {w : ℕ → ℕ → ℕ} {st : List Compact.Entry} (hn : C.n = 7)
    (hi : Compact.Inv C c w [] st) (hs : ∀ a b, a < 7 → b < 7 → w a b = w b a) (hall : ∀ x < 7, x ∈ Compact.ps st) :
    ∀ T : List ℕ, (∀ a ∈ T, a < 7) → transferTourCost C c st T = transferTour w T
  | [], _ => rfl
  | [_], _ => rfl
  | a :: b :: l, h => by
    have ih := transferTourCost_eq hn hi hs hall (b :: l) (fun x hx => h x (List.mem_cons_of_mem _ hx))
    have ha := h a (by simp)
    have hb := h b (by simp)
    unfold transferTour at ih ⊢
    simp only [transferTourCost, stepSum]
    rw [ih]
    refine congrArg (fun z : ℕ => z + stepSum (fun a b => if a = b ∨ b = transferPar a then 0 else w a b) (b :: l)) ?_
    by_cases h1 : a = b
    · subst h1; simp
    · have e1 : Nat.beq a b = false := by rw [Bool.eq_false_iff]; exact fun h => h1 (Nat.eq_of_beq_eq_true h)
      by_cases h2 : b = transferPar a
      · rw [ite_eq_left (Or.inr h2), show Nat.beq b (transferPar a) = true from by rw [h2]; exact Nat.beq_refl _]
        simp
      · have e2 : Nat.beq b (transferPar a) = false := by rw [Bool.eq_false_iff]; exact fun h => h2 (Nat.eq_of_beq_eq_true h)
        rw [ite_eq_right (not_or.2 ⟨h1, h2⟩), e1, e2]
        exact Compact.look_eq (by omega) (by omega) h1 (hs a b ha hb) st [] hi (by simp) (by simp) (hall _ ha)

/-- **The check gives the adversary's guarantee.** -/
theorem transfer_of_scan {c : Compact.Const} {k : TransferConst} {Ts : List (List ℕ)} {L0 L1 M N B : ℕ} (hn : C.n = 7)
    (hV : C.Valid p q) (hP : Compact.Packed C c) (hTs : TransferTours Ts) :
    ∀ (f : ℕ) (st : List Compact.Entry) (u : List ℕ) (r G : ℕ), Compact.Inv C c (C.wt (Compact.ps st)) [] st →
      (∀ a ∈ Compact.ps st, a < 7) → (Compact.ps st).Nodup → (∀ x, x ∈ u ↔ x < 7 ∧ x ∉ Compact.ps st) →
      Compact.after (List.range C.n) 0 (Compact.ps st) = (u, r) → transferScan C c k Ts L0 L1 M N B f st u r G = true →
      TransferWins C Ts L0 L1 M N B (Compact.ps st) (transferTab G)
  | 0, _, _, _, _, _, _, _, _, _, h => by simp [transferScan] at h
  | f + 1, st, u, r, G, hi, hlt, hnd, hu, haf, h => by
    unfold transferScan at h
    obtain ⟨hcl, h⟩ := Bool.and_eq_true_iff.1 h
    have hsy : ∀ (o : List ℕ) (a b : ℕ), a < 7 → b < 7 → C.wt o a b = C.wt o b a :=
      fun o a b ha hb => transfer_wt_symm hn hV o ha hb
    have hclosed := transferClos_spec hn st [] hi (fun a ha => ⟨hlt a ha, by simp⟩) hnd hcl
        fun a ha b hb => hsy _ a b (hlt a ha) (hlt b hb)
    cases u with
    | nil =>
      have hall : ∀ x < 7, x ∈ Compact.ps st := fun x hx => by
        by_contra hn
        have := (hu x).2 ⟨hx, hn⟩
        simp at this
      simp only at h
      split at h
      · simp at h
      · rename_i T hT
        have hT' := mem_of_nth T _ _ hT
        refine TransferWins.leaf hclosed hall T hT' ?_
        rw [force_eq, transferTourCost_eq hn hi (hsy _) hall T (hTs T hT').2.2.1] at h
        simp only [Bool.and_eq_true] at h
        obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
        intro a b
        cases a <;> cases b
        · exact Nat.le_of_ble_eq_true h1
        · exact Nat.le_of_ble_eq_true h3
        · exact Nat.le_of_ble_eq_true h2
        · exact Nat.le_of_ble_eq_true h4
    | cons a u' =>
      simp only [force_eq, List.all_eq_true] at h
      have key : ∀ x, x < 7 → x ∉ Compact.ps st → ∃ g' : Bool → Bool → ℕ → ℕ,
          (∀ b ∈ Compact.ps st, TransferStep L0 L1 (transferTab G) g' (C.wt (Compact.ps st) b x) b x) ∧
            TransferWins C Ts L0 L1 M N B (Compact.ps st ++ [x]) g' := by
        intro x hx hxo
        have h1 := h x ((hu x).2 ⟨hx, hxo⟩)
        revert h1
        generalize transferRow C c k x st _ = d
        generalize smin k.K _ _ = G₁
        generalize hm : C.mask (rem x (a :: u')).length (Compact.rnk (a :: u') r x) = m
        intro h1
        obtain ⟨st', e1, e2⟩ := transferUpd_spec k d st fun st' =>
          (st.all fun e => transferStep L0 L1 G (transferCross k (st' ++ [⟨x, m, d⟩]) 1 2 (transferCross k (st' ++ [⟨x, m, d⟩]) 3 4
            (transferCross k (st' ++ [⟨x, m, d⟩]) 1 2 G₁))) (C.ew c e x) e.p x) &&
          transferScan C c k Ts L0 L1 M N B f (st' ++ [⟨x, m, d⟩]) (rem x (a :: u')) (Compact.rnk (a :: u') r x)
            (transferCross k (st' ++ [⟨x, m, d⟩]) 1 2 (transferCross k (st' ++ [⟨x, m, d⟩]) 3 4
              (transferCross k (st' ++ [⟨x, m, d⟩]) 1 2 G₁)))
        rw [e1] at h1
        revert h1
        generalize transferCross k (st' ++ [⟨x, m, d⟩]) 1 2 _ = G'
        intro h1
        obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h1
        refine ⟨transferTab G', fun b hb => ?_, ?_⟩
        · obtain ⟨e, he, rfl⟩ := List.mem_map.1 hb
          have h3 := List.all_eq_true.1 h1 e he
          rw [Compact.inv_ew x (by omega) st [] hi (by simp) hxo e he] at h3
          exact transferStep_spec h3
        · have hps := Compact.ps_data e2
          have hpa : Compact.ps (st' ++ [⟨x, m, d⟩]) = Compact.ps st ++ [x] := by rw [← hps]; simp [Compact.ps]
          rw [← hpa]
          refine transfer_of_scan hn hV hP hTs f _ _ _ _ ?_ ?_ ?_ ?_ ?_ h2
          · rw [hpa]
            refine Compact.inv_append _ st' [] ?_ ?_
            · refine Compact.inv_data st st' [] e2 (Compact.inv_congr st [] (fun b hb y => ?_) hi)
              exact (Compact.wt_append _ _ _ _ (Or.inl hb)).symm
            · intro y hy hyx _ hyo
              rw [hps] at hyo
              refine Compact.ew_eq hP _ x _ _ y (by omega) hy ?_
              rw [Compact.hit_new x y _ _ _ hxo hyo, haf, ← hm]
          · rw [hpa]; intro b hb
            rcases List.mem_append.1 hb with hb | hb
            · exact hlt b hb
            · rw [List.mem_singleton.1 hb]; exact hx
          · rw [hpa]
            exact List.nodup_append.2 ⟨hnd, by simp, fun b hb d hd => by
              rw [List.mem_singleton.1 hd]; rintro rfl; exact hxo hb⟩
          · intro y
            rw [hpa, mem_rem, hu, List.mem_append, List.mem_singleton]
            tauto
          · rw [hpa, Compact.after_append, haf]
      have key' : ∀ x, ∃ g' : Bool → Bool → ℕ → ℕ, x < 7 → x ∉ Compact.ps st →
          (∀ b ∈ Compact.ps st, TransferStep L0 L1 (transferTab G) g' (C.wt (Compact.ps st) b x) b x) ∧
            TransferWins C Ts L0 L1 M N B (Compact.ps st ++ [x]) g' := by
        intro x
        by_cases hx : x < 7 ∧ x ∉ Compact.ps st
        · obtain ⟨g', hg⟩ := key x hx.1 hx.2
          exact ⟨g', fun _ _ => hg⟩
        · exact ⟨transferTab G, fun h1 h2 => absurd ⟨h1, h2⟩ hx⟩
      choose g' hg using key'
      exact TransferWins.node hclosed ⟨a, (hu a).1 (by simp)⟩ g' (fun x h1 h2 => (hg x h1 h2).1) fun x h1 h2 => (hg x h1 h2).2

/-- **From a check to a game that meets every hypothesis of `transfer_value`**, with `σ = p / q - 1`, `1 + S = M / N` and the components
of `transfer_debt_half`. -/
theorem transfer_meets {Ts : List (List ℕ)} {L0 L1 M N B : ℕ} {D : ℝ} (hn : C.n = 7) (hV : C.Valid p q) (hq : 0 < q)
    (hpq : 2 * q ≤ p) (h0 : 0 < L0) (h1 : 0 < L1) (hN : 0 < N) (hTs : TransferTours Ts) (hne : Ts ≠ [])
    (hc : transferCheck C Ts L0 L1 M N B = true) (hD1 : D < 1) (hD : (8 * ((M : ℝ) / N - 1) - 4) / 3 < D)
    (hB : D * (L0 + L1) * N ≤ B) :
    ∃ H : TransferHost (Fin 3) (Fin 2) ((p : ℝ) / q - 1), 0 ≤ (p : ℝ) / q - 1 ∧ 0 ≤ 1 + ((M : ℝ) / N - 1) ∧ D < 1 ∧
      TransferDebt ((p : ℝ) / q - 1) ((M : ℝ) / N - 1) D ∧ (∃ l, H.Play l) ∧ H.Value ((M : ℝ) / N - 1) D := by
  have hq' : (0 : ℝ) < q := Nat.cast_pos.2 hq
  have hσ : (2 : ℝ) ≤ (p : ℝ) / q := by rw [le_div_iff₀ hq']; exact_mod_cast hpq
  unfold transferCheck at hc
  simp only [force_eq] at hc
  obtain ⟨g1, g2⟩ := Bool.and_eq_true_iff.1 hc
  have hJ0 : transferTab (transferStart (Nat.div (Nat.sub (Nat.pow 2 1024) 1) 4294967295)) false false 0 = 0 := by decide +kernel
  revert g1 g2 hJ0
  generalize Nat.div (Nat.sub (Nat.pow 2 1024) 1) 4294967295 = J
  intro g1 g2 hJ0
  have hP : Compact.Packed C ⟨pack C.lo, pack C.hi, J, Nat.mul 2147483648 J⟩ := by
    intro x hx y hy
    have h3 := List.all_eq_true.1 (List.all_eq_true.1 g1 x (List.mem_range.2 (by omega))) y (List.mem_range.2 (by omega))
    obtain ⟨h4, h5⟩ := Bool.and_eq_true_iff.1 h3
    rw [hn]
    exact ⟨Nat.eq_of_beq_eq_true h4, Nat.eq_of_beq_eq_true h5⟩
  have hs0 : (Compact.after (List.range C.n) 0 [0]) = ([1, 2, 3, 4, 5, 6], 0) := by rw [hn]; decide
  have hw := transfer_of_scan (p := p) (q := q) hn hV hP hTs 7 _ _ _ _ ?_ ?_ ?_ ?_ ?_ g2
  · have hval := transfer_five_value (g₀ := transferTab (transferStart J)) (S := (M : ℝ) / N - 1) (D := D) hn hV hq h0 h1 hTs hN hw
      hJ0 (by ring) hB
    obtain ⟨T, hT⟩ := List.exists_mem_of_ne_nil _ hne
    exact ⟨transferHost C hn hV hq L0 L1 h0 h1, by linarith,
      by rw [add_sub_cancel]; exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _), hD1, transfer_debt_half (by linarith) hD,
      ⟨_, (transfer_tour_play hn hV hq h0 h1 hTs hT).1⟩, hval⟩
  · refine ⟨fun y hy hys _ => Compact.ew_eq hP _ 0 _ _ y (by omega) hy ?_, trivial⟩
    have h := Compact.hit_new (C := C) 0 y [] (List.range C.n) 0 (by simp) (by simp)
    have e2 : rem 0 (List.range C.n) = [1, 2, 3, 4, 5, 6] ∧ Compact.rnk (List.range C.n) 0 0 = 0 := by rw [hn]; decide
    simp only [Compact.after, e2.1, e2.2] at h
    exact h.symm
  · simp [Compact.ps]
  · simp [Compact.ps]
  · intro x
    simp only [Compact.ps, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false]
    omega
  · exact hs0

/-- **From a check to all algorithms.**  If the check of the value `M / N` with debts `B / N` succeeds, then for every `θ ≥ p / q ≥ 2`
every algorithm that explores all instances has ratio at least `M / N`. -/
theorem transfer_of_check {Ts : List (List ℕ)} {L0 L1 M N B : ℕ} {D : ℝ} (hn : C.n = 7) (hV : C.Valid p q) (hq : 0 < q)
    (hpq : 2 * q ≤ p) (h0 : 0 < L0) (h1 : 0 < L1) (hN : 0 < N) (hTs : TransferTours Ts) (hne : Ts ≠ [])
    (hc : transferCheck C Ts L0 L1 M N B = true) (hD1 : D < 1) (hD : (8 * ((M : ℝ) / N - 1) - 4) / 3 < D)
    (hB : D * (L0 + L1) * N ≤ B) (A : Algorithm) (hsol : ∀ I : Instance, Solves A I) (θ : ℝ) (hθ : (p : ℝ) / q ≤ θ) :
    ∃ I : Instance, I.known.vartheta = θ ∧ (M : ℝ) / N ≤ ratio A I := by
  obtain ⟨H, k1, k2, k3, k4, k5, k6⟩ := transfer_meets hn hV hq hpq h0 h1 hN hTs hne hc hD1 hD hB
  have := transfer_value (θ := θ) H k1 k2 k3 k4 k5 k6 A hsol (by linarith)
  rwa [add_sub_cancel] at this

end five

/-! ## The six games -/

section games

open EstimatesMiddle

def transferGameA : Compact where
  n := 7
  s := 0
  t := 6
  lo := [0, 125870, 95042, 193794, 95042, 109911, 92300,
    125870, 0, 1, 93686, 68506, 68506, 128247,
    95042, 1, 0, 68506, 99333, 93387, 131093,
    193794, 93686, 68506, 0, 1, 68506, 122013,
    95042, 68506, 99333, 1, 0, 90751, 131093,
    109911, 68506, 93387, 68506, 90751, 0, 122511,
    92300, 128247, 131093, 122013, 131093, 122511, 0]
  hi := [0, 125870, 95042, 474795, 95042, 109911, 226135,
    125870, 0, 1, 229530, 167839, 167839, 314205,
    95042, 1, 0, 167839, 243365, 228798, 321177,
    474795, 229530, 167839, 0, 1, 167839, 298931,
    95042, 167839, 243365, 1, 0, 222339, 321177,
    109911, 167839, 228798, 167839, 222339, 0, 300151,
    226135, 314205, 321177, 298931, 321177, 300151, 0]
  tab := []
  tours := []
  off := [1237, 517, 157, 37, 7, 1, 0]
  msk := digits [
    0xc289093030a09303030830184891830301a318b0a064691818448983030310b0586143060c0e2a60c182c40,
    0x8191241448810140d008240c81030a10a830298281840818188100c281582430250a83030830184081818801,
    0x81014488101840818184081804084080c89020140d0201881028188100c0c488100c85020240c83028150b02,
    0x4804021021020084080440808204040220104080840808204041020100000c4080804604041004084080c48,
    0x80440108012040210104080840808012040410100000c408080460404100000404204041020200000000404,
    0x104080840808012040410104080840208022040410000040420404102020000000040440804204021020084,
    0x4021008408044010802204021004000020000410202081004000024000420402102004000034080801204011,
    0x210310200400002000021020108100400002000022040101200400003408080160401100840804408080120,
    0x1000008040000240802204011020040000340804011020108000040440804204021020000040404104,
    0x20000210201081004000020000410202081000004042040410202000000004042040410202000004000020,
    0x8000000000000000000000000000800200000000208000000808200400002000000010000080400,
    0x2000000000080020000000000000000000000000002000800000000000000000000000000000000,
    0x8002000000002080000000082000000000000000000000000000000000000000000000000000000000000,
    0x8002000000a02080000008002000000000000000008002000000a0208000000800200000000000000,
    0x80020000000000,
    0x80000008000000000000000000008002000000200080000008082000000,
    0x800200000000000000000000200000000000000000800200000000208000000808200,
    0x880820000000000000000080020000002000800000880820000000000000000000000000000000000000000,
    0x8002000000000000000008002000000002080000000082000000000000000008002000000200080000,
    0x8000000800200000000000000000000000000000000000000000000000000000000000000000000000000,
    0x800000080020000000000000000000000000000000000000080020000000000000000080000000002,
    0x8002000000000000000000000000000000000000008002000,
    0x10000000000000000000000000000000000000000010000000000000000000000000000000000]
  pick := digits [
    0x606050505050000000000000100000000000101040403030303010101010101020201010000000001010000,
    0x707040407070202020207070707020705050505070705050505040404040404040404040101010105050505,
    0x202010100000000010100000404040405050404040407070404040403030707070707070707070707070707,
    0x8080303010101030b0b0b0b08080a0a0a0a0a0a080809090808000001010100040403030303010101010101,
    0x808080801010101010101010101010101010101010101010101010108080808080808080809080808080909,
    0x1010101011110a0a0a0a0a0a10100a0a0a0f0d0d0e0e0d0d040404040404040404040c0c0404040408080c0c,
    0x8080909080909090808080808080808080808080b0b0b0b08080b0b0b0b0000080808080808000001010101,
    0xb0b0b0b0b0b0b0b080810101010080808080808080800000000000008080808000008080808000808080808,
    0x13130a0a0a1312120e0e1212101010100f0f0a0a0a0a0a0a0f0f0a0a0a0f12120e0e12120b0b0b0b0b0b0b0b,
    0x1010101040401010c0c131313130a0a0a0a0a0a07070a0a0f0f0f0f0a0a0f0f1414141413130e0e0e0e120e,
    0x707020716160b0b0b0b1616161616160b0b0b0b0f0f101010100f0f15150101010101010101010101010101,
    0x707070707070707070707070707070702020707070702070707070707070707070407070707020202070707,
    0x20202020202020202020202020202020202020217170c0c0c0c0202020202020c0c0202020c070702020207,
    0x19190c0c1919190c080818180808080807070707070707070707070707070707070707070707070702020202,
    0x1616161611110f0f0f0f11110b0b0b0b0b0b0b0b0b0b0f0f0b0b0b0f08081818080808081919191919191919,
    0xb0b0b0b0b0b0b0b16160b0b0b0b1616161616160b0b0b0b0f0f101010100f0f161616161616161616161616,
    0x16160b0b0b0b1616161616160b0b0b0b]

/-- The offline plays used by `transferGameA`. -/
def transferToursA : List (List ℕ) :=
  [[0, 5, 1, 2, 3, 4, 6], [0, 4, 3, 2, 1, 5, 6], [0, 2, 1, 5, 3, 4, 6], [0, 2, 1, 5, 4, 3, 6], [0, 5, 1, 2, 4, 3, 6],
    [0, 4, 3, 2, 1, 5, 2, 6], [0, 2, 1, 5, 4, 3, 2, 6], [0, 4, 3, 5, 1, 2, 6], [0, 5, 4, 3, 2, 1, 6], [0, 2, 1, 3, 4, 5, 6],
    [0, 2, 1, 4, 3, 5, 6], [0, 4, 3, 2, 1, 5, 1, 6], [0, 5, 3, 4, 2, 1, 6], [0, 5, 2, 1, 3, 4, 6], [0, 4, 3, 1, 2, 5, 6],
    [0, 5, 3, 4, 1, 2, 6], [0, 5, 2, 1, 4, 3, 2, 6], [0, 5, 4, 3, 1, 2, 6], [0, 5, 2, 1, 4, 3, 6], [0, 4, 3, 5, 2, 1, 6],
    [0, 4, 3, 1, 2, 5, 1, 6], [0, 2, 1, 3, 4, 1, 5, 6], [0, 4, 3, 1, 5, 1, 2, 6], [0, 2, 1, 4, 3, 5, 1, 6], [0, 4, 3, 5, 3, 2, 1, 6],
    [0, 4, 3, 2, 5, 2, 1, 6]]

theorem transferGameA_valid : transferGameA.Valid 49 20 := by decide +kernel

theorem transferToursA_ok : TransferTours transferToursA := by decide +kernel

theorem transferGameA_check : transferCheck transferGameA transferToursA 30828 30828 17322 10000 382883760 = true := by
  decide +kernel

/-- **`8661/5000` for every `θ ≥ 49/20`** (debt `D = 621/1000`). -/
theorem ratio_ge_transferA (A : Algorithm) (hsol : ∀ I : Instance, Solves A I) (θ : ℝ) (hθ : 49 / 20 ≤ θ) :
    ∃ I : Instance, I.known.vartheta = θ ∧ 8661 / 5000 ≤ ratio A I := by
  obtain ⟨I, h1, h2⟩ := transfer_of_check (D := 621 / 1000) rfl transferGameA_valid (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) transferToursA_ok (by decide) transferGameA_check (by norm_num)
    (by norm_num) (by norm_num) A hsol θ (by push_cast; exact hθ)
  exact ⟨I, h1, le_trans (by norm_num) h2⟩

def transferGameB : Compact where
  n := 7
  s := 0
  t := 6
  lo := [0, 128702, 97392, 201294, 97392, 112954, 93449,
    128702, 0, 1, 84695, 69540, 69540, 123479,
    97392, 1, 0, 69540, 101876, 82658, 132959,
    201294, 84695, 69540, 0, 1, 69540, 123479,
    97392, 69540, 101876, 1, 0, 82658, 132959,
    112954, 69540, 82658, 69540, 82658, 0, 123990,
    93449, 123479, 132959, 123479, 132959, 123990, 0]
  hi := [0, 317250, 97392, 201294, 97392, 112954, 230351,
    317250, 0, 1, 208773, 171416, 171416, 304375,
    97392, 1, 0, 171416, 251124, 203751, 327743,
    201294, 208773, 171416, 0, 1, 171416, 304375,
    97392, 171416, 251124, 1, 0, 203751, 327743,
    112954, 171416, 203751, 171416, 203751, 0, 305635,
    230351, 304375, 327743, 304375, 327743, 305635, 0]
  tab := []
  tours := []
  off := [1237, 517, 157, 37, 7, 1, 0]
  msk := digits [
    0x28289113030a11303031010184891830301a318b0a064691818448983030310b0586143060a0e2a60c183042,
    0x8191241448810140d008240c81030a10a830a18281840818188100c281582430250a83030830184081818810,
    0x81014488101840818184081804084080c89020140d0201881028188100c0c488100c85020240c83028150b02,
    0x40804204020000084080440808024041020104080840808022041020100000c4080804204043004084080c48,
    0x80440108012040210104080840808012040410100000c408080460404100000404204041020200000000404,
    0x104080840808012040410104080804808022040410000040420404102020000000040440804204021020084,
    0x4021008408044010802204021004000020000410202081004000024080420402102004000034080801204011,
    0x210310200400002000021020108100400002000022040101200400003408080160401100840804408080120,
    0x1000008040000240802204011020040000340804011020108000040440804204021020000040404104,
    0x20000210201081004000020000410202081000004042040410202000000004042040410202000004000020,
    0x800200000020008000000008200400002000000010000080400,
    0x0,
    0x8002000000002080000000082000000000000000000000000000000000000000000000000000000000000,
    0x8002000000202080000008002000000000000000008002000000a0208000000800200000000000000,
    0x80020000000000,
    0x8000000000000000000000000000000202080000008002000000,
    0x800200000000000000000000200000000000000000800200000000208000000808200,
    0x80820000000000000000080020000002000800000880820000000000000000000000000000000000000000,
    0x8002000000000000000008002000000002080000000082000000000000000008002000000200080000,
    0x8000000800200000000000000000000000000000000000000000000000000000000000000000000000000,
    0x800000080020000000000000000000000000000000000000080020000000000000000080000000002,
    0x8002000000000000000000000000000000000000008002000,
    0x10000000000000000000000000000000000000000010000000000000000000000000000000000]
  pick := digits [
    0x404060606060505040401010101030303030101000000000000020200020202000000010000000000000000,
    0x909000009090909050500000000000006060606090906060606000009090707070708080808070706060606,
    0xc0c0b0b0a0a0a0a0b0b0a0a0000000000000000000009090000000004040909090909090909090909090909,
    0xf0f0d0d0b0b0b0d101010100f0f0707070707070f0f01010f0f0a0a0b0b0b0a0e0e0d0d0d0d0b0b0b0b0b0b,
    0xf0f0f0f0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0f0f0f0f0f0f0f0f0f010f0f0f0f0f01,
    0x606060604040606050505050606070709090505020202050e0e0e0e0e0e0e0e0e0e11110e0e0e0e0f0f1111,
    0xf0f01010f0101010f0f0f0f0f0f0f0f0f0f0f0f101010100f0f101010100a0a0f0f0f0f0f0f0a0a0b0b0b0b,
    0x10101010101010100f0f121212120f0f0f0f0f0f0f0f0a0a0a0a0a0a0f0f0f0f0a0a0f0f0f0f0a0f0f0f0f0f,
    0x1313070707130000000200000606060609090707070707070909070707090000020200001010101010101010,
    0xb0b0b0b0e0e0b0b111113131313070707070707151507070909090907070909141414141313020202020002,
    0x15150c1517171010101017171717171710101010090912121212090916160b0b0b0b0b0b0b0b0b0b0b0b0b0b,
    0x151515151515151515151515151515150c0c151515150c151515151515151515150e151515150c0c0c151515,
    0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c1818111111110c0c0c0c0c0c11110c0c0c1115150c0c0c15,
    0x121211111212120f0f0f19190f0f0f0f1515151515151515151515151515151515151515151515150c0c0c0c,
    0x1717171704041a1a1a1a0404101010101010101010100909101010090f0f19190f0f0f0f1212121212121212,
    0x1010101010101010171710101010171717171717101010100909121212120909171717171717171717171717,
    0x17171010101017171717171710101010]

/-- The offline plays used by `transferGameB`. -/
def transferToursB : List (List ℕ) :=
  [[0, 5, 2, 1, 4, 3, 6], [0, 2, 1, 3, 4, 5, 6], [0, 4, 3, 1, 2, 5, 6], [0, 5, 4, 1, 2, 3, 4, 6], [0, 5, 4, 3, 1, 2, 6],
    [0, 5, 2, 1, 3, 4, 6], [0, 5, 2, 1, 4, 3, 2, 6], [0, 2, 1, 4, 3, 5, 6], [0, 2, 1, 4, 3, 5, 3, 6], [0, 5, 3, 4, 1, 2, 6],
    [0, 5, 1, 2, 3, 4, 6], [0, 4, 3, 2, 1, 5, 6], [0, 2, 1, 5, 3, 4, 6], [0, 2, 1, 5, 4, 3, 6], [0, 5, 1, 2, 4, 3, 6],
    [0, 5, 4, 3, 2, 1, 6], [0, 4, 3, 2, 1, 5, 1, 6], [0, 5, 3, 4, 2, 1, 6], [0, 4, 3, 2, 5, 2, 1, 6], [0, 4, 3, 5, 2, 1, 6],
    [0, 4, 3, 1, 2, 5, 1, 6], [0, 4, 3, 5, 1, 2, 6], [0, 2, 1, 3, 4, 1, 5, 6], [0, 4, 3, 1, 5, 1, 2, 6], [0, 2, 1, 4, 3, 5, 1, 6],
    [0, 4, 3, 5, 3, 2, 1, 6], [0, 5, 2, 1, 3, 4, 1, 6]]

theorem transferGameB_valid : transferGameB.Valid 493 200 := by decide +kernel

theorem transferToursB_ok : TransferTours transferToursB := by decide +kernel

theorem transferGameB_check : transferCheck transferGameB transferToursB 32336 32336 1735 1000 40581680 = true := by
  decide +kernel

/-- **`347/200` for every `θ ≥ 493/200`** (debt `D = 251/400`). -/
theorem ratio_ge_transferB (A : Algorithm) (hsol : ∀ I : Instance, Solves A I) (θ : ℝ) (hθ : 493 / 200 ≤ θ) :
    ∃ I : Instance, I.known.vartheta = θ ∧ 347 / 200 ≤ ratio A I := by
  obtain ⟨I, h1, h2⟩ := transfer_of_check (D := 251 / 400) rfl transferGameB_valid (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) transferToursB_ok (by decide) transferGameB_check (by norm_num)
    (by norm_num) (by norm_num) A hsol θ (by push_cast; exact hθ)
  exact ⟨I, h1, le_trans (by norm_num) h2⟩

def transferGameC : Compact where
  n := 7
  s := 0
  t := 6
  lo := [0, 78887, 104035, 236095, 104035, 48575, 97100,
    78887, 0, 1, 92636, 72688, 72688, 128174,
    104035, 1, 0, 72688, 109032, 87226, 138714,
    236095, 92636, 72688, 0, 1, 72688, 128174,
    104035, 72688, 109032, 1, 0, 87226, 138714,
    48575, 72688, 87226, 72688, 87226, 0, 128720,
    97100, 128174, 138714, 128174, 138714, 128720, 0]
  hi := [0, 197217, 104035, 590237, 104035, 121437, 242750,
    197217, 0, 1, 231590, 181720, 181720, 320435,
    104035, 1, 0, 181720, 272580, 218065, 346785,
    590237, 231590, 181720, 0, 1, 181720, 320435,
    104035, 181720, 272580, 1, 0, 218065, 346785,
    121437, 181720, 218065, 181720, 218065, 0, 321800,
    242750, 320435, 346785, 320435, 346785, 321800, 0]
  tab := []
  tours := []
  off := [1237, 517, 157, 37, 7, 1, 0]
  msk := digits [
    0xc289112430291283030810184891830301a318b0a064691818448983030310b058614306090e2a60c183062,
    0x8191241448810140d008240c81030a10a830a18281840818188100c281582430250a83030830184081818801,
    0x81014488101840818184081804084080c89020140c4201881028180900c0c488100c85020240c83028150b02,
    0x40804204021020084080404808022040210104080840208022040410100000c4080804204041004084080c48,
    0x80440108012040210104080840808012040410100000c408080460404100000404204041020200000000404,
    0x104080840808012040410104080840808022040410000040420404102020000000040440804204021020084,
    0x4021008408044010802204021004000020000410202081004000024000420402102004000014080801204011,
    0x210310200400002000021020108100400002000022040101200400003408080160401100840804408080120,
    0x1000008040000240802204011020040000340804204020108000040440804204021020000040440804,
    0x20000210201081004000020000410202081000004042040410202000000004042040410202000004000020,
    0x20208000000000200000000000000000800200000020208000000808200400002000000010000080400,
    0x2000000000080020000000000000000000000000002020800000080020000000000000000080020,
    0x8002000000002080000000082000000000000000000000000000000000000000000000000000000000000,
    0x8002000000a02080000008002000000000000008008002000000a0208000000800200000000000000,
    0x80020000000000,
    0x8000000000000000000008000000000002080000008002000000,
    0x800200000000000000000000200000000000000000800200000000208000000008200,
    0x880820000000000000000080020000002000800000880820000000000000000000000000000000000000000,
    0x8002000000000000000008002000000002080000000082000000000000000008002000000200080000,
    0x8000000800200000000000000000000000000000000000000000000000000000000000000000000000000,
    0x800000080020000000000000000000000000000000000000080020000000000000000080000000002,
    0x8002000000000000000000000000000000000000008002000,
    0x10000000000000000000000000000000000000000010000000000000000000000000000000000]
  pick := digits [
    0x303050505050505030304040303020201010102000000000000010100010101000000010000000000000000,
    0x707000007070700000007070707070706060606070706060000000007070505070700000001000006060606,
    0xa0a090908080808090908080000000000000000000007070000000003030707070707070707070707070707,
    0xd0d0b0b0909090b0e0e0e0e0d0d0509050505050d0d04040d0d0808090909080c0c0b0b0b0b090909090909,
    0xd0d0d0d0909090909090909090909090909090909090909090909090d0d0d0d0d0d0d0d0d040d0d0d0d0404,
    0x606060603030606060002020606050507070202010101020c0c0c0c0c0c0c0c0c0c0f0f0c0c0c0c0d0d0f0f,
    0xd0d04040d0404040d0d0d0d0d0d0d0d0d0d0d0d0e0e0e0e0d0d0e0e0e0e08080d0d0d0d0d0d080809090909,
    0xe0e0e0e0e0e0e0e0d0d101010100d0d0d0d0d0d0d0d0808080808080d0d0d0d08080d0d0d0d080d0d0d0d0d,
    0x1111050505110000010100000606060607070505050505050707050505070000010100000e0e0e0e0e0e0e0e,
    0x90909090c0c09090f0f11111111050505050505131305050707070705050707121212121111010101010001,
    0x13130a1315150e0e0e0e1515151515150e0e0e0e070710101010070714140909090909090909090909090909,
    0x131313131313131313131313131313130a0a131313130a131313131313130a0a0a0a0a0a13130a0a0a131313,
    0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a16160f0f0f0f0a0a0a0a0a0a131313130a1313130a0a0a13,
    0x10100f0f1010100f0d0d17170d0d0d0d1313131313131313131313131313131313131313131313130a0a0a0a,
    0x1515151503031111111103030e0e0e0e0e0e0e0e0e0e07070e0e0e070d0d17170d0d0d0d1010101010101010,
    0xe0e0e0e0e0e0e0e15150e0e0e0e1515151515150e0e0e0e0707101010100707151515151515151515151515,
    0x15150e0e0e0e1515151515150e0e0e0e]

/-- The offline plays used by `transferGameC`. -/
def transferToursC : List (List ℕ) :=
  [[0, 5, 2, 1, 4, 3, 6], [0, 4, 3, 1, 2, 5, 6], [0, 5, 2, 1, 3, 4, 6], [0, 5, 4, 3, 1, 2, 6], [0, 2, 1, 3, 4, 5, 6],
    [0, 2, 1, 4, 3, 5, 6], [0, 5, 2, 1, 4, 3, 2, 6], [0, 5, 3, 4, 1, 2, 6], [0, 5, 1, 2, 3, 4, 6], [0, 4, 3, 2, 1, 5, 6],
    [0, 2, 1, 5, 3, 4, 6], [0, 2, 1, 5, 4, 3, 6], [0, 5, 1, 2, 4, 3, 6], [0, 5, 4, 3, 2, 1, 6], [0, 4, 3, 2, 1, 5, 1, 6],
    [0, 5, 3, 4, 2, 1, 6], [0, 4, 3, 2, 5, 2, 1, 6], [0, 4, 3, 5, 2, 1, 6], [0, 4, 3, 1, 2, 5, 1, 6], [0, 4, 3, 5, 1, 2, 6],
    [0, 2, 1, 3, 4, 1, 5, 6], [0, 4, 3, 1, 5, 1, 2, 6], [0, 2, 1, 4, 3, 5, 1, 6], [0, 4, 3, 5, 3, 2, 1, 6]]

theorem transferGameC_valid : transferGameC.Valid 5 2 := by decide +kernel

theorem transferToursC_ok : TransferTours transferToursC := by decide +kernel

theorem transferGameC_check : transferCheck transferGameC transferToursC 36344 36344 1741 1000 46774728 = true := by
  decide +kernel

/-- **`1741/1000` for every `θ ≥ 5/2`** (debt `D = 1287/2000`). -/
theorem ratio_ge_transferC (A : Algorithm) (hsol : ∀ I : Instance, Solves A I) (θ : ℝ) (hθ : 5 / 2 ≤ θ) :
    ∃ I : Instance, I.known.vartheta = θ ∧ 1741 / 1000 ≤ ratio A I := by
  obtain ⟨I, h1, h2⟩ := transfer_of_check (D := 1287 / 2000) rfl transferGameC_valid (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) transferToursC_ok (by decide) transferGameC_check (by norm_num)
    (by norm_num) (by norm_num) A hsol θ (by push_cast; exact hθ)
  exact ⟨I, h1, le_trans (by norm_num) h2⟩

def transferGameD : Compact where
  n := 7
  s := 0
  t := 6
  lo := [0, 81087, 111466, 187581, 111466, 51460, 100115,
    81087, 0, 1, 82679, 75557, 75557, 131960,
    111466, 1, 0, 75557, 87425, 99240, 143827,
    187581, 82679, 75557, 0, 1, 75557, 131960,
    111466, 75557, 87425, 1, 0, 99240, 143827,
    51460, 75557, 99240, 75557, 99240, 0, 132534,
    100115, 131960, 143827, 131960, 143827, 132534, 0]
  hi := [0, 206771, 284238, 187581, 284238, 131223, 255293,
    206771, 0, 1, 210831, 192670, 192670, 336498,
    284238, 1, 0, 192670, 222933, 253062, 366758,
    187581, 210831, 192670, 0, 1, 192670, 336498,
    284238, 192670, 222933, 1, 0, 253062, 366758,
    131223, 192670, 253062, 192670, 253062, 0, 337961,
    255293, 336498, 366758, 336498, 366758, 337961, 0]
  tab := []
  tours := []
  off := [1237, 517, 157, 37, 7, 1, 0]
  msk := digits [
    0xc289112430291283030810184891830301a318b0a0646c1818148d8303031830586063060b0e2a64c1c3062,
    0x81912414488101489020240c81030a10a830291281840818188100c28910a430250a83030830184081818810,
    0x81014488101840818184081804084080c89020140d0201881028188100c0c488100c85020240c83028910a42,
    0x40804024021020084080404808022040210104080840208022040410100000c4080804604041004084080c48,
    0x80440808012040210104080840808012040410100000c408082060404100000404204041020200000000404,
    0x104080840808012040410104080840208022040410000040420404102020000000040440804204020020084,
    0x4021008408044010802204021004000020000410202081004000020000420402100804000034080801204011,
    0x210310200400002000021020108100400002000022040110200400003408082060401100840804408080120,
    0x1000008040000240802204011020040000340804011020108000040440804204021020000040404104,
    0x20000210201081004000020000410202081000004042040410202000000004042040410202000004000020,
    0x20208000000800200000000000000000800200000000208000000008200400002000000010000080400,
    0x2000000000080020000000000000000000000000002000800000080020000000000000000080020,
    0x8002000000000080000000082000000000000000000000000000000000000000000000000000000000000,
    0x200080000000000000000000000008008002000000a0208000000800200000000000000,
    0x20000000000,
    0x200080000008002000000000000000008002000000200080000008082000000,
    0x200000000000000000800200000000208000000008200,
    0x80020000000000000040080020000002000800000880820000000000000000000000000000000000000000,
    0x8002000000000000000008002000000000080000000082000000000000000000000000000000000000,
    0x8000000800200000000000000000000000000000000000000000000000000000000000000000000000000,
    0x2000800000080020000000000000000000000000000000000000080020000000000000000080020000002,
    0x8002000000000000000000000000000000000000008002000,
    0x10000000000000000000000000000000000000000110000000000000000000000000000000000]
  pick := digits [
    0x303050505050505030304040303020201010102000000000000010101010101000001010202000001010000,
    0x101010101010101010101010101010106060606070706060000000007070505050700000101010006060606,
    0xa0a0a0a09080808090908080000000000000000000007070000000003030707070707070101010101010101,
    0x5100f0f090909090e0e0e0e0d0d0509050505050d0d04040d0d0808090909080c0c0b0b0b0b090909090909,
    0xd0d0d0d0909090909090909090909090909090909090909090909090e0e0e0e10100e0e0e0e121211110505,
    0x60606060303050505050505030304040403020201010202121212120e0e121212120f0f121212120d0d1010,
    0xd0d0404040404040d0d04040d0d0d0d04040d0d0e0e0e0e0d0d0e0e0e0e08080d0d0404040d080809090908,
    0xe0e0e0e0e0e0e0e0d0d131313130d0d0909090909090909090909090909090909090909090909090d0d0d0d,
    0x1111050505050f0f090909120606060607070505050505050707050505070000010100000e0e0e0e0e0e0e0e,
    0x9090909090909091111151515150505050505051414141405070707050507070e0e0e0e10100e0e0e0e1212,
    0x14140a1417170e0e0e0e1717171717170e0e0e0e070713131313070716160909090909090909090909090909,
    0x141414141414141414141414141414140a0a141414140a1414141414141414141418141414140a0a0a141414,
    0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a1111191919190a0a0a0a0a0a19190a0a0a1914140a0a0a14,
    0x13131919131319190d0d10100d0d0d0d1414141414141414141414141414141414141414141414140a0a0a0a,
    0x1717171703031a1a1a1a03030e0e0e0e0e0e0e0e0e0e07070e0e0e070d0d10100d0d0d0d1313131313131313,
    0xe0e0e0e0e0e0e0e17170e0e0e0e1717171717170e0e0e0e0707131313130707171717171717171717171717,
    0x17170e0e0e0e1717171717170e0e0e0e]

/-- The offline plays used by `transferGameD`. -/
def transferToursD : List (List ℕ) :=
  [[0, 5, 2, 1, 4, 3, 6], [0, 4, 3, 1, 2, 5, 6], [0, 5, 2, 1, 3, 4, 6], [0, 5, 4, 3, 1, 2, 6], [0, 2, 1, 3, 4, 5, 6],
    [0, 2, 1, 4, 3, 5, 6], [0, 5, 2, 1, 4, 3, 2, 6], [0, 5, 3, 4, 1, 2, 6], [0, 5, 1, 2, 3, 4, 6], [0, 4, 3, 2, 1, 5, 6],
    [0, 2, 1, 5, 3, 4, 6], [0, 2, 1, 5, 4, 3, 6], [0, 4, 3, 2, 1, 5, 3, 6], [0, 5, 4, 3, 2, 1, 6], [0, 4, 3, 2, 1, 5, 1, 6],
    [0, 2, 1, 4, 3, 5, 3, 6], [0, 4, 3, 5, 3, 2, 1, 6], [0, 2, 1, 4, 3, 5, 1, 6], [0, 2, 1, 5, 1, 4, 3, 6], [0, 4, 3, 2, 5, 2, 1, 6],
    [0, 4, 3, 5, 1, 2, 6], [0, 4, 3, 5, 2, 1, 6], [0, 2, 1, 3, 4, 1, 5, 6], [0, 4, 3, 1, 5, 1, 2, 6], [0, 5, 1, 2, 4, 3, 6],
    [0, 5, 3, 4, 2, 1, 6], [0, 5, 2, 1, 3, 4, 1, 6]]

theorem transferGameD_valid : transferGameD.Valid 51 20 := by decide +kernel

theorem transferToursD_ok : TransferTours transferToursD := by decide +kernel

theorem transferGameD_check : transferCheck transferGameD transferToursD 41556 41556 1749 1000 55227924 = true := by
  decide +kernel

/-- **`1749/1000` for every `θ ≥ 51/20`** (debt `D = 1329/2000`). -/
theorem ratio_ge_transferD (A : Algorithm) (hsol : ∀ I : Instance, Solves A I) (θ : ℝ) (hθ : 51 / 20 ≤ θ) :
    ∃ I : Instance, I.known.vartheta = θ ∧ 1749 / 1000 ≤ ratio A I := by
  obtain ⟨I, h1, h2⟩ := transfer_of_check (D := 1329 / 2000) rfl transferGameD_valid (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) transferToursD_ok (by decide) transferGameD_check (by norm_num)
    (by norm_num) (by norm_num) A hsol θ (by push_cast; exact hθ)
  exact ⟨I, h1, le_trans (by norm_num) h2⟩

def transferGameE : Compact where
  n := 7
  s := 0
  t := 6
  lo := [0, 80356, 115899, 184341, 115899, 52886, 100297,
    80356, 0, 1, 80049, 76280, 76280, 132001,
    115899, 1, 0, 76280, 89153, 93884, 144874,
    184341, 80049, 76280, 0, 1, 76280, 132001,
    115899, 76280, 89153, 1, 0, 93884, 144874,
    52886, 76280, 93884, 76280, 93884, 0, 132575,
    100297, 132001, 144874, 132001, 144874, 132575, 0]
  hi := [0, 208925, 115899, 184341, 115899, 137503, 260772,
    208925, 0, 1, 208127, 198328, 198328, 343202,
    115899, 1, 0, 198328, 231797, 244098, 376672,
    184341, 208127, 198328, 0, 1, 198328, 343202,
    115899, 198328, 231797, 1, 0, 244098, 376672,
    137503, 198328, 244098, 198328, 244098, 0, 344695,
    260772, 343202, 376672, 343202, 376672, 344695, 0]
  tab := []
  tours := []
  off := [1237, 517, 157, 37, 7, 1, 0]
  msk := digits [
    0xc288912430291283030810184891830301a318b0a0646c1818148d8303031830586063060b0e2a64c1c3062,
    0x81912414488101489020240c81030250a830291281840818188100c28910a430250a83030830184081818810,
    0x81014488101840818184081804084080c0d020140d020188100c188100c0c488100c85024240c83028910a42,
    0x40804024021020084080440808022040210104080840208022040410100000c4080804204043004084080c48,
    0x80440808012040210104080840808012040410100000c408080460404100000404204041020200000000404,
    0x104080840208012040410104080840208022040410000040420404102020000000040440804204020020084,
    0x4021008408044010802204021004000020000410202081004000020000420402100804000034080801204011,
    0x210310200400002000021020108100400002000022040110200400003408080160401100840804408080120,
    0x1000008040000240802204011020040000340804011020108000040440804204021020000040404104,
    0x20000210201081004000020000410202081000004042040410202000000004042040410202000004000020,
    0x20208000000800200000000000000000800200000020208000000808200400002000000010000080400,
    0x2000000000080020000000000000000000000000002020800000080020000000000000000080020,
    0x8002000000000080000000082000000000000000000000000000000000000000000000000000000000000,
    0x200080000000000000000000000008008002000000a0208000000808200000000000000,
    0x20000000000,
    0x8002000000200080000008082000000000000000008002000000200080000008082000000,
    0x800200000000000000000800200000000208000000008200,
    0x80020000000000000040080020000002020800000880820000000000000000000000000000000000000000,
    0x8002000000000000000008002000000000080000000082000000000000000000000000000000000000,
    0x8000000800200000000000000000000000000000000000000000000000000000000000000000000000000,
    0x2000800000080020000000000000000000000000000000000000080020000000000000000080020000002,
    0x8002000000000000000000000000000000000000008002000,
    0x10000000000000000000000000000000000000000110000000000000000000000000000000000]
  pick := digits [
    0x303050505050505030304040303020201010102000000000000010101010101000001010000000001010000,
    0x101010101010101010101010101010106060606070707070707080807070505070700000101010006060606,
    0xb0b0a0a0a0909090a0a09090000000000000000000007070000000003030707070707070101010101010101,
    0x51008080a0a0a0a0f0f0f0f0e0e050a050505050e0e04040e0e09090a0a09090d0d0c0c0c0c0a0a0a0a0a0a,
    0xe0e0e0e0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0f0f0f0f10100f0f0f0f121211110505,
    0x60606060303050505050505030304040403020201010202121212120f0f121212120808121212120e0e1010,
    0xe0e0404040404040e0e04040e0e0e0e04040e0e0f0f0f0f0e0e050505050a0a0e0e0404040e09090a0a0909,
    0xf0f0f0f0f0f0f0f0e0e131313130e0e0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0e0e0e0e,
    0x11110505050508080a0a0a120606060607070505050505050707050507070000010100000f0f0f0f0f0f0f0f,
    0xa0a0a0a0a0a0a0a1111151515150505050505051414050505070707050507070f0f0f0f10100f0f0f0f1212,
    0x14140b1417170f0f0f0f1717171717170f0f0f0f070713131313070716160a0a0a0a0a0a0a0a0a0a0a0a0a0a,
    0x141414141414141414141414141414140b0b141414140b1414141414141414141418141414140b0b0b141414,
    0xb0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b1111191919190b0b0b0b0b0b19190b0b0b1914140b0b0b14,
    0x13131919131319190e0e10100e0e0e0e1414141414141414141414141414141414141414141414140b0b0b0b,
    0x1717171703031a1a1a1a03030f0f0f0f0f0f0f0f0f0f07070f0f0f070e0e10100e0e0e0e1313131313131313,
    0xf0f0f0f0f0f0f0f17170f0f0f0f1717171717170f0f0f0f0707131313130707171717171717171717171717,
    0x17170f0f0f0f1717171717170f0f0f0f]

/-- The offline plays used by `transferGameE`. -/
def transferToursE : List (List ℕ) :=
  [[0, 5, 2, 1, 4, 3, 6], [0, 4, 3, 1, 2, 5, 6], [0, 5, 2, 1, 3, 4, 6], [0, 5, 4, 3, 1, 2, 6], [0, 2, 1, 3, 4, 5, 6],
    [0, 2, 1, 4, 3, 5, 6], [0, 4, 3, 1, 2, 5, 2, 6], [0, 5, 3, 4, 1, 2, 6], [0, 2, 1, 4, 3, 5, 3, 6], [0, 5, 1, 2, 3, 4, 6],
    [0, 4, 3, 2, 1, 5, 6], [0, 2, 1, 5, 3, 4, 6], [0, 2, 1, 5, 4, 3, 6], [0, 4, 3, 2, 1, 5, 3, 6], [0, 5, 4, 3, 2, 1, 6],
    [0, 4, 3, 2, 1, 5, 1, 6], [0, 4, 3, 5, 3, 2, 1, 6], [0, 2, 1, 4, 3, 5, 1, 6], [0, 2, 1, 5, 1, 4, 3, 6], [0, 4, 3, 2, 5, 2, 1, 6],
    [0, 4, 3, 5, 1, 2, 6], [0, 4, 3, 5, 2, 1, 6], [0, 2, 1, 3, 4, 1, 5, 6], [0, 4, 3, 1, 5, 1, 2, 6], [0, 5, 1, 2, 4, 3, 6],
    [0, 5, 3, 4, 2, 1, 6], [0, 5, 2, 1, 3, 4, 1, 6]]

theorem transferGameE_valid : transferGameE.Valid 13 5 := by decide +kernel

theorem transferToursE_ok : TransferTours transferToursE := by decide +kernel

theorem transferGameE_check : transferCheck transferGameE transferToursE 45768 45768 1756 1000 62519088 = true := by
  decide +kernel

/-- **`439/250` for every `θ ≥ 13/5`** (debt `D = 683/1000`). -/
theorem ratio_ge_transferE (A : Algorithm) (hsol : ∀ I : Instance, Solves A I) (θ : ℝ) (hθ : 13 / 5 ≤ θ) :
    ∃ I : Instance, I.known.vartheta = θ ∧ 439 / 250 ≤ ratio A I := by
  obtain ⟨I, h1, h2⟩ := transfer_of_check (D := 683 / 1000) rfl transferGameE_valid (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) transferToursE_ok (by decide) transferGameE_check (by norm_num)
    (by norm_num) (by norm_num) A hsol θ (by push_cast; exact hθ)
  exact ⟨I, h1, le_trans (by norm_num) h2⟩

def transferGameF : Compact where
  n := 7
  s := 0
  t := 6
  lo := [0, 60869, 113290, 206262, 113290, 53645, 101028,
    60869, 0, 1, 94331, 75410, 75912, 129666,
    113290, 1, 0, 75410, 85502, 93339, 143779,
    206262, 94331, 75410, 0, 1, 75912, 129666,
    113290, 75410, 85502, 1, 0, 93339, 143779,
    53645, 75912, 93339, 75912, 93339, 0, 133666,
    101028, 129666, 143779, 129666, 143779, 133666, 0]
  hi := [0, 161302, 113290, 206262, 300218, 142159, 267724,
    161302, 0, 1, 249977, 199836, 201166, 343614,
    113290, 1, 0, 199836, 226580, 247348, 381014,
    206262, 249977, 199836, 0, 1, 201166, 343614,
    300218, 199836, 226580, 1, 0, 247348, 381014,
    142159, 201166, 247348, 201166, 247348, 0, 354214,
    267724, 343614, 381014, 343614, 381014, 354214, 0]
  tab := []
  tours := []
  off := [1237, 517, 157, 37, 7, 1, 0]
  msk := digits [
    0xc289093030a09303030830184891830301a318b0a0646c1818148d8303031830586143060e0e2a64c1c2c62,
    0x81912414488101489020240c81030a10a830291281840818188100c28910a430250a83030830184081818801,
    0x81014488101840818184081804084080c89020140c428188100c180900c0c488100c85024240c83028910a42,
    0x4804021011020084080404808202040210104080840808022041020100000c4080804204041004084080c48,
    0x80440808012040210104080840808012040410100000c408080420404100000404204041020200000000404,
    0x104080840208012040410104080840208022040410000040420404102020000000040440804204020020084,
    0x4021008408044010802204021004000020000410202081004000020000401102100804000034080801204011,
    0x210310200400002000021020108100400002000022040110200400003408080120401100840804408080120,
    0x1000008040000240802204011020040000340804015020108000040402104014021020000040404104,
    0x20000210201081004000020000410202081000004042040410202000000004042040410202000004000020,
    0x8000000000000000000000000000800200000000208000000008200400002000000010000080400,
    0x2000800000080020000000000000000000000000002000800000000020000000000000000000000,
    0x8002000000002080000000082000000000000000000000000000000000000000000000000000000000008,
    0x200080000000000000000000000008008002000000a0208000000800200000000000000,
    0x20000000000,
    0x2000000200080000008002000000000000000008002000000200080000008082000000,
    0x20008000000000200000000000000000800200000000208000000008200,
    0x80020000000000000040080020000002000800000880820000000000000000000000000000000000000000,
    0x8002000000000000000008002000000002080000000082000000000000000000000000000000000000,
    0x8000000800200000000000000000000000000000000000000000000000000000000000000000000000000,
    0x2000800000080020000000000000000080020000002000000000080020000000000000000080020000002,
    0x8002000000000000000000000000000000000000008002000,
    0x10000000000000000000000000000000000000000010000000000000000000000000000000000]
  pick := digits [
    0x606050505050000000001010100000000000101040403030303010101010101020201010000000001010000,
    0x807070708080202020802020808020805050505080805050707070707070707070707070101010705050505,
    0x202010100000000010100000707070705050707070708080707070703030808080808080808080808080808,
    0xb0e0d0d010101010c0c0c0c09090b010b0b0b0b09090a0a0909000001010100040403030303010101010101,
    0x90909090101010101010101010101010101010101010101010101010c0c0c0c0e0e0c0c0c0c10100f0f0b0b,
    0x1414141413130b0b0b0b0b0b13130a0a0a13111112121111101010100c0c101010100d0d1010101009090e0e,
    0x9090a0a0a0a0a0a09090a0a090909090a0a09090c0c0c0c09090c0c0c0c000c09090a0a0a09000001010100,
    0xc0c0c0c0c0c0c0c090915151515090901010101010101010101010101010101010101010101010109090909,
    0xf0f0b0b0b0b0d0d010101101414141417170b0b0b0b0b0b17170b0b0b171616121216160c0c0c0c0c0c0c0c,
    0x1010101010101010f0f181818180b0b0b0b0b0b08080b0b171717170b0b17170c0c0c0c0e0e0c0c0c0c1010,
    0x80802081a1a0c0c0c0c1a1a1a1a1a1a0c0c0c0c171715151515171719190101010101010101010101010101,
    0x808080808080808080808080808020202020808080802080808080808080202020202020808020202080808,
    0x2020202020202020202020202020202020202020f0f1b1b1b1b020202020202080802020208080802020208,
    0x15151b1b1515151b09090e0e0909090908080808080808080808080808080808080808080808080802020202,
    0x1a1a1a1a13131c1c1c1c13130c0c0c0c0c0c0c0c0c0c17170c0c0c1709090e0e090909091515151515151515,
    0xc0c0c0c0c0c0c0c1a1a0c0c0c0c1a1a1a1a1a1a0c0c0c0c17171515151517171a1a1a1a1a1a1a1a1a1a1a1a,
    0x1a1a0c0c0c0c1a1a1a1a1a1a0c0c0c0c]

/-- The offline plays used by `transferGameF`. -/
def transferToursF : List (List ℕ) :=
  [[0, 5, 1, 2, 3, 4, 6], [0, 4, 3, 2, 1, 5, 6], [0, 2, 1, 5, 3, 4, 6], [0, 2, 1, 5, 4, 3, 6], [0, 4, 3, 2, 1, 5, 3, 6],
    [0, 4, 3, 2, 1, 5, 2, 6], [0, 2, 1, 5, 4, 3, 2, 6], [0, 5, 1, 2, 4, 3, 6], [0, 4, 3, 5, 1, 2, 6], [0, 5, 4, 3, 2, 1, 6],
    [0, 2, 1, 3, 4, 5, 6], [0, 2, 1, 4, 3, 5, 6], [0, 4, 3, 2, 1, 5, 1, 6], [0, 2, 1, 4, 3, 5, 3, 6], [0, 4, 3, 5, 3, 2, 1, 6],
    [0, 2, 1, 4, 3, 5, 1, 6], [0, 2, 1, 5, 1, 4, 3, 6], [0, 5, 2, 1, 3, 4, 6], [0, 4, 3, 1, 2, 5, 6], [0, 5, 4, 3, 1, 2, 6],
    [0, 5, 2, 1, 4, 3, 2, 6], [0, 4, 3, 2, 5, 2, 1, 6], [0, 5, 2, 1, 4, 3, 6], [0, 5, 3, 4, 1, 2, 6], [0, 4, 3, 5, 2, 1, 6],
    [0, 2, 1, 3, 4, 1, 5, 6], [0, 4, 3, 1, 5, 1, 2, 6], [0, 5, 3, 4, 2, 1, 6], [0, 5, 2, 1, 3, 4, 1, 6]]

theorem transferGameF_valid : transferGameF.Valid 53 20 := by decide +kernel

theorem transferToursF_ok : TransferTours transferToursF := by decide +kernel

theorem transferGameF_check : transferCheck transferGameF transferToursF 48014 48014 17625 10000 672676140 = true := by
  decide +kernel

/-- **`141/80` for every `θ ≥ 53/20`** (debt `D = 1401/2000`). -/
theorem ratio_ge_transferF (A : Algorithm) (hsol : ∀ I : Instance, Solves A I) (θ : ℝ) (hθ : 53 / 20 ≤ θ) :
    ∃ I : Instance, I.known.vartheta = θ ∧ 141 / 80 ≤ ratio A I := by
  obtain ⟨I, h1, h2⟩ := transfer_of_check (D := 1401 / 2000) rfl transferGameF_valid (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) transferToursF_ok (by decide) transferGameF_check (by norm_num)
    (by norm_num) (by norm_num) A hsol θ (by push_cast; exact hθ)
  exact ⟨I, h1, le_trans (by norm_num) h2⟩

/-- **The hypotheses of `transfer_value` can be met**: at `σ = 3/2` (`ϑ = 5/2`), `S = 741/1000` and debt `D = 1287/2000 < 1` there is a
game with two components in which the adversary keeps the value `1 + S`. -/
theorem transfer_nonvacuous : ∃ H : TransferHost (Fin 3) (Fin 2) (3 / 2), (1287 / 2000 : ℝ) < 1 ∧
    TransferDebt (3 / 2) (741 / 1000) (1287 / 2000) ∧ (∃ l, H.Play l) ∧ H.Value (741 / 1000) (1287 / 2000) := by
  have h := transfer_meets (D := 1287 / 2000) rfl transferGameC_valid (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) transferToursC_ok (by decide) transferGameC_check (by norm_num) (by norm_num) (by norm_num)
  rw [show ((5 : ℕ) : ℝ) / (2 : ℕ) - 1 = 3 / 2 by norm_num, show ((1741 : ℕ) : ℝ) / (1000 : ℕ) - 1 = 741 / 1000 by norm_num] at h
  obtain ⟨H, -, -, k3, k4, k5, k6⟩ := h
  exact ⟨H, k3, k4, k5, k6⟩

end games

/-! ## Over the survey's model -/

open MobilityMatters.Survey.OnlineExploration.EstimatesFree (freeBound needsAt_freeBound)
open MobilityMatters.Survey.OnlineExploration.EstimatesTargets

/-- The value of the best of the six games that can be used at `θ`. -/
noncomputable def transferStepBound (θ : ℝ) : ℝ :=
  if 53 / 20 ≤ θ then 141 / 80
  else if 13 / 5 ≤ θ then 439 / 250
  else if 51 / 20 ≤ θ then 1749 / 1000
  else if 5 / 2 ≤ θ then 1741 / 1000
  else if 493 / 200 ≤ θ then 347 / 200
  else 8661 / 5000

theorem ratio_ge_transferStep (A : Algorithm) (hsol : ∀ I : Instance, Solves A I) (θ : ℝ) (hθ : 49 / 20 ≤ θ) :
    ∃ I : Instance, I.known.vartheta = θ ∧ transferStepBound θ ≤ ratio A I := by
  unfold transferStepBound
  split_ifs with h1 h2 h3 h4 h5
  · exact ratio_ge_transferF A hsol θ h1
  · exact ratio_ge_transferE A hsol θ h2
  · exact ratio_ge_transferD A hsol θ h3
  · exact ratio_ge_transferC A hsol θ h4
  · exact ratio_ge_transferB A hsol θ h5
  · exact ratio_ge_transferA A hsol θ hθ

/-- The best bound proved so far: `transferStepBound` on `[49/20, 27/10)`, else `EstimatesTargets.targetsBound`. -/
noncomputable def transferBound (θ : ℝ) : ℝ :=
  if 49 / 20 ≤ θ ∧ θ < 27 / 10 then transferStepBound θ else targetsBound θ

/-- **The gain**: on the whole range `[49/20, 27/10)`, which lies inside `(5/3, 941/251)`, the games of this file beat
`EstimatesTargets.targetsBound`. -/
theorem targetsBound_lt_transferStep {θ : ℝ} (h1 : 49 / 20 ≤ θ) (h2 : θ < 27 / 10) : targetsBound θ < transferStepBound θ := by
  have r3 : √3 < 8661 / 5000 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  have s0 : 8661 / 5000 ≤ transferStepBound θ := by
    unfold transferStepBound; split_ifs <;> norm_num
  have a : targetsRoot θ < transferStepBound θ := by
    unfold targetsRoot transferStepBound
    rw [div_lt_iff₀ (by linarith)]
    split_ifs <;> linarith
  have b : freeBound θ < transferStepBound θ := by
    unfold freeBound
    split_ifs with h
    · unfold EstimatesFree.freeStep transferStepBound
      split_ifs <;> linarith [h.1]
    · refine lt_of_le_of_lt ?_ (r3.trans_le s0)
      rcases le_or_gt (5 / 2) θ with h3 | h3
      · exact EstimatesFree.free_shortBound_le h3 (by linarith)
      · have r2 : (17 / 10 : ℝ) < √3 := Real.lt_sqrt_of_sq_lt (by norm_num)
        have k3 := short_returnBound_le h3
        have k4 : wideBound θ ≤ √3 := by
          unfold wideBound
          split_ifs
          · exact max_le (min_le_right _ _) (by linarith)
          · linarith
        unfold shortBound
        split_ifs
        · exact max_le (min_le_right _ _) k4
        · exact k4
  unfold targetsBound
  split_ifs
  · exact max_lt a b
  · exact b

/-- `transferBound` is nowhere below `EstimatesTargets.targetsBound`, and above it on `[49/20, 27/10)`. -/
theorem targetsBound_le_transferBound (θ : ℝ) : targetsBound θ ≤ transferBound θ ∧
    (49 / 20 ≤ θ → θ < 27 / 10 → targetsBound θ < transferBound θ) := by
  unfold transferBound
  split_ifs with h
  · exact ⟨(targetsBound_lt_transferStep h.1 h.2).le, fun _ _ => targetsBound_lt_transferStep h.1 h.2⟩
  · exact ⟨le_rfl, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩

/-- **The lower bound `transferBound ϑ` on `model_estimates`**, for every `ϑ ≥ 1`.  It is weaker than row E2 for
`5/3 < ϑ < 941/251`. -/
theorem needsAt_transferBound :
    RNeedsAt model_estimates.toModel model_estimates.q
      (fun w => (1 : ℝ) ≤ model_estimates.q w) (fun w => transferBound (model_estimates.q w)) := by
  intro alg hsol w₀ hw₀ hw ε hε
  by_cases h : 49 / 20 ≤ model_estimates.q w₀ ∧ model_estimates.q w₀ < 27 / 10
  · obtain ⟨I, h1, h2⟩ := ratio_ge_transferStep alg (fun I => hsol I trivial) (model_estimates.q w₀) h.1
    have e : transferBound (model_estimates.q w₀) = transferStepBound (model_estimates.q w₀) := ite_eq_left h
    exact ⟨I, trivial, h1, by simp only [e]; exact (sub_le_self _ hε.le).trans h2⟩
  · obtain ⟨w, a1, a2, a3⟩ := needsAt_targetsBound alg hsol w₀ hw₀ hw ε hε
    have e : transferBound (model_estimates.q w₀) = targetsBound (model_estimates.q w₀) := ite_eq_right h
    exact ⟨w, a1, a2, by simp only [e]; exact a3⟩

end MobilityMatters.Survey.OnlineExploration.EstimatesTransfer

module

public import MobilityMatters.Survey.BlackHoleSearch.TokensPortsInv
public import MobilityMatters.Survey.BlackHoleSearch.TokensPortsScan
public import MobilityMatters.Survey.BlackHoleSearch.TokensPortsExplore

@[expose] public section

/-!
# Positional invariant of the Dobrev frames: the candidate test walk: bGo, bChk, bBack (hub #3182 split)

Each frame keeps `TokensPortsInv.AgentInv` and requests moves only through ports below the
degree (`TokensPortsInv.FrameOK`). Source: Dobrev, Flocchini, Královič, Santoro, TCS 472 (2013),
Alg. 3 l. 4–5, 10–15 (p. 34; repair of l. 14–15 by hub #3112); protocol `TokensProtocolImplementation.step1` (hub #16 as repaired by #3112).

| source | Lean name | status |
|---|---|---|
| Alg. 3 l. 4–5, 10–15 (p. 34; repair of l. 14–15 by hub #3112) | `frameOK_bGo` | PROVED |
| Alg. 3 l. 4–5, 10–15 (p. 34; repair of l. 14–15 by hub #3112) | `frameOK_bChk` | PROVED |
| Alg. 3 l. 4–5, 10–15 (p. 34; repair of l. 14–15 by hub #3112) | `frameOK_bBack` | PROVED |

`bGo j`: at `j ≥ |β|` it starts Verify with the whole β real (`PrefixOK |β|`); for `j < k` it
takes a known step of β (a real link by `PrefixOK k`; at `j + 1 = k` the first checked port is
below the degree by `BetaStatic`); for `j ≥ k` it either starts the waiting cycle (`backPos j 0 =
rwPos j`), gives up to `bBack` (the recorded entry ports `ret` are a real walk) or starts a cautious
step on the checked port (`CsCont`). `bChk j`: after an abort it retries `bGo j` at the start node;
otherwise it pushes the actual entry port onto `ret` (a real walk back to the start node and on
along the old `ret`), and on success (entry = expected, degree = map degree of `nodes[j+1]`) the
walked prefix grows by one real step and the next checked port is below the degree by the last
clause of `BetaStatic`; on failure it hands over to `bBack`. `bBack` walks `ret`, every port below
the degree because `ret` is a real walk.

Helpers (PROVED): `walkTo_isSome_ent` (the start entry does not matter), `walk_cons_isSome`,
`walk_back_isSome`, `rwPos_succ` (one more real step of β).
-/

namespace MobilityMatters.Survey.BlackHoleSearch.TokensPortsBeta
open MobilityMatters.Assemble.BlackHole
open TokensProtocolImplementation TokensPortsInv

/-- Whether a walk is defined does not depend on the entry port it starts with. -/
theorem walkTo_isSome_ent (w : GraphInst) (x : Fin w.n) (e e' : Option ℕ) (ps : List ℕ) :
    (walkTo w x e ps).isSome = (walkTo w x e' ps).isSome := by
  cases ps <;> rfl

/-- A defined walk starts with a port below the degree, and its tail is defined. -/
theorem walk_cons_isSome (w : GraphInst) (x : Fin w.n) (e : ℕ) (rest : List ℕ)
    (h : (walkTo w x none (e :: rest)).isSome) :
    e < w.G.degree x ∧ (walkTo w (nbrN w x e) none rest).isSome := by
  simp only [walkTo] at h
  split_ifs at h with he
  · exact ⟨he, by rw [walkTo_isSome_ent w _ none (some (revN w x e))]; exact h⟩
  · simp at h

/-- Stepping back through the entry port of a move, then along a defined walk. -/
theorem walk_back_isSome (w : GraphInst) (z : Fin w.n) (l : ℕ) (hl : l < w.G.degree z)
    (ret : List ℕ) (h : (walkTo w z none ret).isSome) :
    (walkTo w (nbrN w z l) none (revN w z l :: ret)).isSome := by
  simp only [walkTo, revN_lt w z l hl, ↓reduceIte, nbrN_revN w z l hl]
  rw [walkTo_isSome_ent w z _ none]
  exact h

/-- One more real step of β from the storeroom. -/
theorem rwPos_succ (w : GraphInst) (m : Mem) (j : ℕ) (y : Fin w.n) (hj : j < bn m)
    (hy : rwPos w m j = some y) (hq : (bAt m j).1 < w.G.degree y) :
    rwPos w m (j + 1) = some (nbrN w y (bAt m j).1) := by
  have hj' : j < m.ex.beta.length := hj
  have htake : m.ex.beta.take (j + 1) = m.ex.beta.take j ++ [bAt m j] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hj']
    simp [bAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj']
  unfold rwPos at hy ⊢
  rw [htake, List.map_append, TokensPortsExplore.walkPos_append, hy]
  simp [walkPos, walkTo, hq]

/-- The `bGo j lp` frame (step `j` of the candidate test walk over β; Dobrev, Flocchini,
Královič, Santoro, TCS 472 (2013), Alg. 3 l. 4–5, 10–13, p. 34) keeps the positional invariant
`AgentInv` and requests moves only through ports below the degree (`FrameOK`). From
`BetaState w m j x`: at `j ≥ |β|` it starts Verify with the whole β real (`PrefixOK |β|`); for
`j < k` it takes the known step `bAt m j` of β, a real link by `PrefixOK k`, and reaches
`BetaState (j + 1)` (`rwPos_succ`; at `j + 1 = k` the first checked port is below the degree by
`BetaStatic`); for `j ≥ k` it starts the waiting cycle (`cyc false`, `bWait`, `cyc true`, with
`backPos j 0 = rwPos j`), gives up to `bBack` (the recorded entry ports `ret` are a real walk) or
starts a cautious step on the checked port, whose continuation `CsCont` holds by `BetaState`. -/
theorem frameOK_bGo (w : GraphInst) (j lp : ℕ) : FrameOK w (.bGo j lp) := by
  intro b N Δ z ent m T v hb hdeg hent ⟨hzb, hpe, htr, hen, hab, f, hf, hok⟩
  have hok' : OK w f m ⟨some z, some ent, some m.trace⟩ (.bGo j lp :: T) :=
    TokensPortsScan.ok_tr w f hok rfl rfl rfl rfl
  obtain ⟨hT, htm, x, hx, hbs⟩ := hok'
  subst hT
  have hxz : z = x := Option.some.inj hx
  subst hxz
  have habf := TokensPortsExplore.abort_false_of m (.bGo j lp) _ (by simp [StaleFr])
    (fun _ h => by cases h) (fun _ h => by cases h) hab
  have hab' := TokensPortsExplore.abortOK_of_false
  have hbs' := hbs
  obtain ⟨hjn, hpre, hrw, hnext, hret, hwr⟩ := hbs'
  have hst := htm.2.2
  obtain ⟨-, -, -, hkn, hpk, -, ⟨y0, hy0, hy0l⟩, hlast⟩ := hst
  simp only [step1]
  split_ifs with h1 h2 h3 h4
  · -- Verify: the whole β is real
    have hj : j = bn m := le_antisymm hjn h1
    have hmax : max j m.ex.k = bn m := by rw [hj]; exact max_eq_left hkn.le
    have hpN : PrefixOK w m (bn m) := hmax ▸ hpre
    exact ⟨hzb, hpe, htr, hen, hab' _ habf, f, hf, rfl, htm, hpN⟩
  · -- a known step of β
    obtain ⟨y, hy, hyl, -⟩ := hpk.2 j h2
    rw [hrw] at hy
    obtain rfl := Option.some.inj hy
    have hjb : j < bn m := lt_trans h2 hkn
    have hnew := rwPos_succ w m j z hjb hrw hyl
    have hBS : BetaState w m (j + 1) (nbrN w z (bAt m j).1) := by
      refine ⟨by omega, ?_, hnew, ?_, fun h => hret (by omega), ?_⟩
      · rw [max_eq_right (by omega : j + 1 ≤ m.ex.k)]
        exact hpk
      · intro hk _
        have hjk : j + 1 = m.ex.k := by omega
        rw [← hjk, hnew] at hy0
        obtain rfl := Option.some.inj hy0
        rw [hjk]
        exact hy0l
      · rw [hret (by omega)]
        rfl
    exact TokensPortsScan.post_go w b z ent none [] _ _ hyl hzb htr (hab' _ habf) f hf
      ⟨rfl, htm, _, rfl, hBS⟩
  · -- the waiting cycle
    have hk : m.ex.k ≤ j := Nat.le_of_not_lt h2
    have hjb : j < bn m := Nat.lt_of_not_le h1
    have hcyc : OK w f m ⟨some z, some ent, some m.trace⟩
        [.cyc false j (bn m), .bWait (bAt m j).1, .cyc true j (bn m), .bGo j (lp + 1),
          .mainLoop] := by
      simp only [OK, Bool.false_eq_true, ↓reduceIte]
      refine ⟨j, lp + 1, htm, hk, hjb, le_refl _, ⟨z, hbs⟩, rfl, ?_, z, rfl, ?_⟩
      · rw [Nat.sub_self, Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt hjb]
      · simp [backPos, hrw]
    exact ⟨hzb, hpe, htr, hen, hab' _ habf, f, hf,
      TokensPortsScan.ok_tr w f hcyc rfl rfl rfl rfl⟩
  · -- give up: back along the recorded ports
    exact ⟨hzb, hpe, htr, hen, hab' _ habf, f, hf, rfl, htm.1, z, rfl, hwr⟩
  · -- a cautious step on the checked port
    have hk : m.ex.k ≤ j := Nat.le_of_not_lt h2
    have hjb : j < bn m := Nat.lt_of_not_le h1
    exact ⟨hzb, hpe, htr, hen, hab' _ habf, f, hf, z, rfl, hnext hk hjb, htm, hk, hjb, rfl, hbs⟩

/-- The `bChk j` frame (check of step `j` of β after its cautious step; Alg. 3 l. 14–15, p. 34,
as repaired by hub #3112) keeps the positional invariant and requests moves only through ports
below the degree (`FrameOK`). After an abort the agent is still at the start node `z` and retries
`bGo j`. Otherwise it stands at `nbrN z (bAt m j).1`, entered by `revN z (bAt m j).1`, and pushes
this actual entry port onto `ret`, which stays a real walk (`walk_back_isSome`). On success
(entry = expected port, degree = map degree of `nodes[j+1]`) the walked prefix grows by one real
step (`PrefixOK (j + 1)`, `rwPos_succ`) and the next checked port is below the degree by the last
clause of `BetaStatic`, giving `BetaState (j + 1)` for `bGo (j + 1)`; on failure it hands over to
`bBack`. -/
theorem frameOK_bChk (w : GraphInst) (j : ℕ) : FrameOK w (.bChk j) := by
  intro b N Δ x ent m T v hb hdeg hent ⟨hxb, hpe, htr, hen, hab, f, hf, hok⟩
  have hok' : OK w f m ⟨some x, some ent, some m.trace⟩ (.bChk j :: T) :=
    TokensPortsScan.ok_tr w f hok rfl rfl rfl rfl
  obtain ⟨hT, htm, hk, hjn, z, hbs, hab1, hab0⟩ := hok'
  subst hT
  have hab' := TokensPortsExplore.abortOK_of_false
  simp only [step1]
  split_ifs with ha hc
  · -- abort: retry from the start node
    obtain rfl := Option.some.inj (hab1 ha)
    exact ⟨hxb, hpe, htr, hen, hab' _ rfl, f, hf, rfl, htm, x, rfl, hbs⟩
  all_goals
    have ha' : m.abort = false := by simpa using ha
    obtain ⟨hx, he⟩ := hab0 ha'
    have hx' : x = nbrN w z (bAt m j).1 := Option.some.inj hx
    have he' : ent = some (revN w z (bAt m j).1) := Option.some.inj he
    subst hx'
    have hentry : entryN v = revN w z (bAt m j).1 := by simp only [entryN, hent, he']
    have hbs' := hbs
    obtain ⟨hjb, hpre, hrw, hnext, hret, hwr⟩ := hbs'
    have hl : (bAt m j).1 < w.G.degree z := hnext hk hjn
    have hwalk : (walkTo w (nbrN w z (bAt m j).1) none (entryN v :: m.ex.ret)).isSome := by
      rw [hentry]
      exact walk_back_isSome w z _ hl _ hwr
  · -- success: one more real step of β
    obtain ⟨-, -, -, -, -, -, -, hlast⟩ := htm.2.2
    have hBS : BetaState w { m with ex := { m.ex with ret := entryN v :: m.ex.ret } } (j + 1)
        (nbrN w z (bAt m j).1) := by
      refine ⟨?_, ?_, ?_, ?_, ?_, hwalk⟩
      · show j + 1 ≤ bn m
        omega
      · show PrefixOK w m (max (j + 1) m.ex.k)
        rw [max_eq_left (by omega : m.ex.k ≤ j + 1)]
        rw [max_eq_left hk] at hpre
        refine ⟨by show j + 1 ≤ bn m; omega, fun i hi => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
        · exact hpre.2 i hi
        · exact ⟨z, hrw, hl, hentry.symm.trans hc.1⟩
      · exact rwPos_succ w m j z hjn hrw hl
      · intro _ hj1
        obtain ⟨hnd, hlt⟩ := hlast (j + 1) (by omega) hj1
        have h2 := hc.2.resolve_left hnd
        rw [hdeg] at h2
        show (bAt m (j + 1)).1 < _
        rw [h2]
        exact hlt
      · intro h
        exact absurd (show j + 1 ≤ m.ex.k from h) (by omega)
    exact ⟨hxb, hpe, htr, hen, hab' _ ha', f, hf, rfl, htm, _, rfl, hBS⟩
  · -- failure: back along the ports actually used
    exact ⟨hxb, hpe, htr, hen, hab' _ ha', f, hf, rfl, htm.1, _, rfl, hwalk⟩

/-- The `bBack` frame (return along the recorded entry ports `ret` after a failed candidate
test; Alg. 3 l. 14–15, p. 34, as repaired by hub #3112) keeps the positional invariant and
requests moves only through ports below the degree (`FrameOK`): with `ret = []` it pops itself,
leaving `exCand`; otherwise it moves through the head port of `ret`, below the degree because
`ret` is a real walk (`walk_cons_isSome`), and the rest of `ret` is a real walk from the
neighbour. -/
theorem frameOK_bBack (w : GraphInst) : FrameOK w .bBack := by
  intro b N Δ z ent m T v hb hdeg hent ⟨hzb, hpe, htr, hen, hab, f, hf, hok⟩
  have hok' : OK w f m ⟨some z, some ent, some m.trace⟩ (.bBack :: T) :=
    TokensPortsScan.ok_tr w f hok rfl rfl rfl rfl
  obtain ⟨hT, hexm, x, hx, hw⟩ := hok'
  subst hT
  have hxz : z = x := Option.some.inj hx
  subst hxz
  have habf := TokensPortsExplore.abort_false_of m .bBack _ (by simp [StaleFr])
    (fun _ h => by cases h) (fun _ h => by cases h) hab
  rcases hr : m.ex.ret with _ | ⟨e, rest⟩
  · simp only [step1, hr]
    exact ⟨hzb, hpe, htr, hen, TokensPortsExplore.abortOK_of_false _ habf, f, hf, rfl, hexm⟩
  · simp only [step1, hr]
    rw [hr] at hw
    obtain ⟨he, hw'⟩ := walk_cons_isSome w z e rest hw
    exact TokensPortsScan.post_go w b z ent none [] e _ he hzb htr
      (TokensPortsExplore.abortOK_of_false _ habf) f hf ⟨rfl, hexm, _, rfl, hw'⟩

end MobilityMatters.Survey.BlackHoleSearch.TokensPortsBeta

module

public import MobilityMatters.Survey.BlackHoleSearch.TokensProtocolImplementation
public import MobilityMatters.Survey.BlackHoleSearch.TokensProtocolHandStack
public import MobilityMatters.Survey.BlackHoleSearch.TokensProtocolBookInv

@[expose] public section

/-!
# Token bookkeeping of the Dobrev token protocol (hub #3134 split)

Source: Dobrev, Flocchini, Královič, Santoro, TCS 472 (2013), p. 30 (each agent has one token;
it puts a token only when it carries one and takes one only with an empty hand where a token
lies; "there are never two tokens placed on the same location") and Claims 2–3 (pp. 36–37; the
token an agent leaves on the port of its cautious step stays there until the agent comes back
for it). On every reachable configuration, at every node step of an enabled agent and at every
arrival over a safe link, the operation requested by the core rule (before the legality guard)
is a put only with a full hand, and a take only with an empty hand, from an occupied place, and,
for a port, through a port below the degree of the node.

The proof (hub #3146) combines the one-step hand discipline of the control stack
(`TokensProtocolHandStack.coreRule_hand`, subtask #3227) with the reachable bookkeeping
invariant (`TokensProtocolBookInv.bookInv_reachable`, subtask #3228): an enabled or arriving
agent whose stack has `cs2 l` on top is back at the node of its cautious step through port `l`,
and the port place it owns holds a token.

| source | Lean name | status |
|---|---|---|
| p. 30, Claims 2–3: puts from a full hand; takes into an empty hand of a present token | `dobrev_token_bookkeeping` | PROVED (via `coreRule_hand` #3227 and `bookInv_reachable` #3228, both proved) |
-/

namespace MobilityMatters.Survey.BlackHoleSearch.TokensProtocolGuardHand
open MobilityMatters.Assemble.BlackHole
open MobilityMatters.Papers.BlackHoleModel hiding Protocol
open TokenPlaces TokensProtocolImplementation

/-- The hand discipline of one requested operation on a view: a put needs a full hand; a take
needs an empty hand, a token on the place and a valid place. -/
def HandOK {D : ℕ} (v : LocalView D) (o : Option (Bool × Place D)) : Prop :=
  (∀ p, o = some (true, p) → v.carried = 1) ∧
  (∀ p, o = some (false, p) → v.carried = 0 ∧ 0 < v.tokens p ∧ placeOK v p = true)

open TokensProtocolHandStack TokensProtocolBookInv in
/-- An owned place holds a token. -/
theorem places_pos_of_owner (w : GraphInst) {k : ℕ} {c : Configuration w k} (hI : BookInv w c)
    (i : Fin k) (z : Fin w.n × Fin w.D) (hz : ownerOf w c i = some z) :
    0 < c.resources.places (z.1, some z.2) := by
  have h1 : 0 < (Finset.univ.filter (fun j => ownerOf w c j = some z)).card :=
    Finset.card_pos.mpr ⟨i, by simp [hz]⟩
  exact lt_of_lt_of_le h1 (hI.owned z)

/-- **p. 30 and Claims 2–3 (pp. 36–37).** Token bookkeeping at node steps and arrivals. -/
theorem dobrev_token_bookkeeping (w : GraphInst) (b : Fin w.n) (hb : b ≠ w.h)
    {c : Configuration w (delta w + 1)} (h : Reachable b (dobrevProtocol w) c) :
    (∀ i, Enabled c i →
      HandOK (localView c i) (decorate w.D (coreRule w.n (delta w) (c.agents.state i)
        (forget (localView c i)))).operation) ∧
    (∀ i p tail, c.agents.status i = .transit p → c.queue (c.agents.pos i, p) = i :: tail →
      w.G.nbr (c.agents.pos i) p ≠ b →
      HandOK (localView (delivered c b i p) i) (decorate w.D (coreRule w.n (delta w)
        ((delivered c b i p).agents.state i) (forget (localView (delivered c b i p) i)))).operation) := by
  have _hb : b ≠ w.h := hb
  have hI := TokensProtocolBookInv.bookInv_reachable w b h
  refine ⟨fun i hen => ?_, fun i p tail htr _ hsafe => ?_⟩
  · have hst : c.agents.status i = .here := hen.1
    have hnd : c.agents.status i ≠ .dead := by rw [hst]; simp
    obtain ⟨m, hm, hok⟩ := hI.hand i hnd
    refine (TokensProtocolHandStack.coreRule_hand w.n (delta w) w.D _ (localView c i) m hm
      (hI.carry_le i) hok ?_).1
    intro l ini rest hstk hl
    rcases hI.cs2 i m l ini rest hnd hm hstk hl with ⟨q, hq, _⟩ | ⟨_, _, hdeg⟩
    · rw [hst] at hq; cases hq
    · refine ⟨?_, hdeg⟩
      have hown : TokensProtocolBookInv.ownerOf w c i = some (c.agents.pos i, ⟨l, hl⟩) := by
        simp [TokensProtocolBookInv.ownerOf, hst, hm, hstk, hl]
      exact places_pos_of_owner w hI i _ hown
  · have hnd : c.agents.status i ≠ .dead := by rw [htr]; simp
    have hpos := delivered_pos c b i p hsafe
    have hsd : (delivered c b i p).agents.state i = c.agents.state i := by
      rw [delivered_state]
    obtain ⟨m, hm, hok⟩ := hI.hand i hnd
    refine (TokensProtocolHandStack.coreRule_hand w.n (delta w) w.D _ _ m
      (by rw [hsd]; exact hm) (hI.carry_le i) hok ?_).1
    intro l ini rest hstk hl
    rcases hI.cs2 i m l ini rest hnd hm hstk hl with ⟨q, hq, _, hrev, hdeg⟩ | ⟨hh, _, _⟩
    · rw [htr] at hq
      cases hq
      have hown : TokensProtocolBookInv.ownerOf w c i =
          some (w.G.nbr (c.agents.pos i) p, ⟨l, hl⟩) := by
        simp [TokensProtocolBookInv.ownerOf, htr, hm, hstk, hl]
      refine ⟨?_, ?_⟩
      · show 0 < c.resources.places ((delivered c b i p).agents.pos i, some ⟨l, hl⟩)
        rw [hpos]; exact places_pos_of_owner w hI i _ hown
      · show l < w.G.degree ((delivered c b i p).agents.pos i)
        rw [hpos]; exact hdeg
    · rw [htr] at hh; cases hh

end MobilityMatters.Survey.BlackHoleSearch.TokensProtocolGuardHand

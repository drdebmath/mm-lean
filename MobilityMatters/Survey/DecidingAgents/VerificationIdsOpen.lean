module

public import MobilityMatters.Survey.DecidingAgents.VerificationIds

@[expose] public section

/-!
# `MAVid` versus `MAV`: the single-agent collapse (task #348, Step 2)

LEMMA MODULE; NOT GENERATED.  The open question
`Claims.deciding_agents.open_verification_deciding_agents_0` (`MAVid ⊋ MAV` over
`axes_verification`, [Bampas2018Mobile] §8 Discussion, printed p.33) stays **OPEN and NOT PROVED**
(coordinator ruling 6 Dec 2026); the arguments tried are recorded in the docstring of
`VerificationIds.lean`.  This file gives the honest **partial result** approved by that ruling:
with a single agent (`team = single`, so `k = 1`), identifier-dependent certificates verify nothing
more.

**The fake-identifier simulation** (`simProg`).  The new program reads its certificate as the
encoding `encFake (f, y) = ⟨natBits f, y⟩` of a fake identifier `f` and a certificate `y`, ignores
its real identifier, and runs the old program with identifier `f` and certificate `y`
(`vrun_simProg`: the runs coincide, whatever the real identifiers).  On a yes-instance the honest
certificate gives agent `i` the fake identifier `i` and the `MAVid` certificate for those
identifiers; it works for every real assignment, so the certificate is chosen before the
identifiers, as `MAV` asks.  On a no-instance a dishonest certificate could give two agents the
same fake identifier, where `MAVid` promises nothing: this is the gap of argument (b), and it
cannot occur with one agent.

| source | Lean | status |
|---|---|---|
| fake-identifier simulation (Step-1 argument (b)) | `encFake`, `decFake`, `splitIn`, `simProg`, `vrun_simProg` | DEFINED / PROVED |
| `MAVid ⊆ MAV` with one agent | `mavid_imp_mav_single` | PROVED (partial result beside the open row; does not settle or book it) |
| `MAVid ⊋ MAV` (open_0) | `open_verification_deciding_agents_0` | OPEN, NOT PROVED |
-/

namespace MobilityMatters.Survey.DecidingAgents.Models

open MobilityMatters.Assemble.DecidingAgents

noncomputable section

/-- The certificate that carries the fake identifier `f` and the certificate `y`. -/
def encFake (p : ℕ × List Bool) : List Bool := pairBits (natBits p.1) p.2

/-- `encFake` is injective: the pair `(f, y)` of fake identifier and certificate can be recovered from its encoding, because `pairBits` and `natBits` are injective. -/
theorem encFake_injective : Function.Injective encFake := by
  rintro ⟨f, y⟩ ⟨f', y'⟩ h
  obtain ⟨h1, h2⟩ := pairBits_inj h
  exact Prod.ext (natBits_injective h1) h2

/-- Decoding a certificate into a fake identifier and a certificate (any value on a string that is
not an encoding). -/
def decFake : List Bool → ℕ × List Bool := Function.invFun encFake

@[simp] theorem decFake_encFake (p : ℕ × List Bool) : decFake (encFake p) = p :=
  Function.leftInverse_invFun encFake_injective p

/-- The map sending a pair of strings `(x, y)` to `pairBits x y` is injective, so an agent's input determines the input part and the certificate part. -/
theorem pairBits_uncurry_injective :
    Function.Injective (fun p : List Bool × List Bool => pairBits p.1 p.2) := by
  rintro ⟨x, y⟩ ⟨x', y'⟩ h
  obtain ⟨h1, h2⟩ := pairBits_inj h
  exact Prod.ext h1 h2

/-- Splitting an agent's input `⟨x, y⟩` into the input and the certificate. -/
def splitIn : List Bool → List Bool × List Bool :=
  Function.invFun (fun p : List Bool × List Bool => pairBits p.1 p.2)

/-- `splitIn` is a left inverse of `pairBits`: splitting `pairBits x y` returns `(x, y)`. -/
theorem splitIn_pairBits (x y : List Bool) : splitIn (pairBits x y) = (x, y) :=
  Function.leftInverse_invFun pairBits_uncurry_injective (x, y)

/-- **The fake-identifier simulation** of `prog`: the real identifier is ignored; the fake one
and the certificate are decoded from the certificate part of the input; states, views and moves
are those of `prog`. -/
def simProg (prog : Program) : Program where
  init know _ inp := prog.init know (decFake (splitIn inp).2).1
    (pairBits (splitIn inp).1 (decFake (splitIn inp).2).2)
  step := prog.step

/-- On an input of the form `pairBits x y'`, the initial state of `simProg prog` ignores the real identifier `id` and equals that of `prog` with fake identifier `(decFake y').1` and input `pairBits x (decFake y').2`. -/
theorem simProg_init (prog : Program) (know : Know) (id : ℕ) (x y' : List Bool) :
    (simProg prog).init know id (pairBits x y') =
      prog.init know (decFake y').1 (pairBits x (decFake y').2) := by
  show prog.init know (decFake (splitIn (pairBits x y')).2).1
    (pairBits (splitIn (pairBits x y')).1 (decFake (splitIn (pairBits x y')).2).2) = _
  rw [splitIn_pairBits]

/-- **The simulation runs as the original** with the decoded identifiers and certificates,
whatever the real identifiers. -/
theorem vrun_simProg (ax : DecideAxes) (prog : Program) (c : Config)
    (y' : Fin c.k → List Bool) (ids : Fin c.k → ℕ) :
    vrun ax (simProg prog) c y' ids =
      vrun ax prog c (fun i => (decFake (y' i)).2) (fun i => (decFake (y' i)).1) := by
  funext t
  induction t with
  | zero =>
    funext i
    show (⟨(simProg prog).init (knowOf ax (certConfig c y')) (ids i)
        (pairBits (c.inputs i) (y' i)), c.start i, none, none⟩ : AState c.g.n) =
      ⟨prog.init (knowOf ax (certConfig c y')) (decFake (y' i)).1
        (pairBits (c.inputs i) (decFake (y' i)).2), c.start i, none, none⟩
    rw [simProg_init]
  | succ t ih =>
    have ih' : run (simProg prog) (knowOf ax (certConfig c y')) (certConfig c y') ids t =
        run prog (knowOf ax (certConfig c (fun i => (decFake (y' i)).2)))
          (certConfig c (fun i => (decFake (y' i)).2)) (fun i => (decFake (y' i)).1) t := ih
    show stepAll (simProg prog) (certConfig c y')
        (run (simProg prog) (knowOf ax (certConfig c y')) (certConfig c y') ids t) =
      stepAll prog (certConfig c (fun i => (decFake (y' i)).2))
        (run prog (knowOf ax (certConfig c (fun i => (decFake (y' i)).2)))
          (certConfig c (fun i => (decFake (y' i)).2)) (fun i => (decFake (y' i)).1) t)
    rw [ih']
    rfl

/-- **With one agent, identifier-dependent certificates verify nothing more**: under
`team = single`, a problem in `MAVid` is in `MAV` (through `simProg`). -/
theorem mavid_imp_mav_single {ax : DecideAxes} (hteam : ax.team = .single) {P : Problem}
    {prog : Program} (h : MAVid ax P prog) : ∃ prog', MAV ax P prog' := by
  refine ⟨simProg prog, fun c hc => ⟨fun hp => ?_, fun hnp y' ids _ => ?_⟩⟩
  · obtain ⟨y, hy⟩ := (h c hc).1 hp (fun i => i.val) Fin.val_injective
    refine ⟨fun i => encFake (i.val, y i), fun ids _ => ?_⟩
    have key : vrun ax (simProg prog) c (fun i => encFake (i.val, y i)) ids =
        vrun ax prog c y (fun i => i.val) := by
      rw [vrun_simProg]
      simp only [decFake_encFake]
    unfold AllAccept
    rw [key]
    exact hy
  · have hk : c.k = 1 := by
      have h4 := hc.2.2.2
      rw [hteam] at h4
      exact h4
    have hinj : Function.Injective (fun i => (decFake (y' i)).1) := fun a b _ => by
      apply Fin.ext
      have := a.isLt
      have := b.isLt
      omega
    have hrej := (h c hc).2 hnp (fun i => (decFake (y' i)).2) _ hinj
    unfold SomeReject at hrej ⊢
    rw [vrun_simProg]
    exact hrej

end

end MobilityMatters.Survey.DecidingAgents.Models

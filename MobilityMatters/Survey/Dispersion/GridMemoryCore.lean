module

public import MobilityMatters.Survey.Dispersion.GridTimeModel
public import MobilityMatters.Papers.DispersionModel

@[expose] public section

/-! Stronger-capability stored-identifier memory model.
All common instance/configuration data is available to the deterministic rule;
its own private robot index is not. Own labels enter only counted initial state.
An uncharged common clock and initially uniform entry register only strengthen
the obstruction. This is not the generated assembler's free-private-ID API;
source and operational limits are documented in the bridge audit. -/
namespace MobilityMatters.Survey.Dispersion.GridMemory

open MobilityMatters.Graphs
open MobilityMatters.Formalization

@[instance_reducible] noncomputable def squareLocallyFinite (s : ℕ) :
    (gridGraph s s).LocallyFinite := by classical infer_instance
attribute [local instance] squareLocallyFinite

structure World extends GridTime.GridInst where
  ports : PortLabelling (gridGraph s s)
  labels : Fin k ≃ Fin k

structure Algorithm where
  states : ℕ → ℕ → ℕ
  init : ∀ s k, Fin k → Fin (states s k)
  act : ∀ (w : World), ℕ →
    MobilityMatters.Papers.DispersionModel.Cfg (Fin w.s × Fin w.s) (Fin (states w.s w.k)) w.k →
    (Fin w.s × Fin w.s) → Fin (states w.s w.k) → Option ℕ →
    Fin (states w.s w.k) × (Fin w.s × Fin w.s) × Option ℕ

abbrev Configuration (A : Algorithm) (w : World) :=
  MobilityMatters.Papers.DispersionModel.Cfg (Fin w.s × Fin w.s) (Fin (A.states w.s w.k)) w.k

def initial (A : Algorithm) (w : World) : Configuration A w :=
  ⟨w.start, fun i => A.init w.s w.k (w.labels i), fun _ => none⟩

def advance (A : Algorithm) (w : World) (t : ℕ) (c : Configuration A w) : Configuration A w where
  pos i := (A.act w t c (c.pos i) (c.st i) (c.entry i)).2.1
  st i := (A.act w t c (c.pos i) (c.st i) (c.entry i)).1
  entry i := (A.act w t c (c.pos i) (c.st i) (c.entry i)).2.2

def run (A : Algorithm) (w : World) : ℕ → Configuration A w
  | 0 => initial A w
  | t + 1 => advance A w t (run A w t)

def Legal (A : Algorithm) (w : World) : Prop :=
  ∀ t i, (run A w (t+1)).pos i = (run A w t).pos i ∨
    (gridGraph w.s w.s).Adj ((run A w t).pos i) ((run A w (t+1)).pos i)

def Solves (A : Algorithm) (w : World) : Prop :=
  Legal A w ∧ ∃ t, Function.Injective (run A w t).pos

def bits (A : Algorithm) (w : World) : ℕ :=
  MobilityMatters.Common.bits (S := Fin (A.states w.s w.k))

end MobilityMatters.Survey.Dispersion.GridMemory

/-
Worked example for one assumption of the Mobility Matters survey.

Assumption: scattering-amoebots/activation/event-driven
  event-driven activation (ED-Async)
Problem: Scattering of particles, catalogued setting `event-driven`

Run it from the Lean folder with:
  lake env lean Examples/scattering-amoebots--activation--event-driven.lean
-/
import MobilityMatters.Representatives

open MobilityMatters

-- Step 1. The assumption: its name and its type.
#check @Assemble.Matter.Activation.holdsRun

-- Step 2. The assumption: its whole definition.
#print Assemble.Matter.Activation.holdsRun

-- Step 3. The problem: the name and type of its specification.
#check @Specs.ScattersParticles

-- Step 4. The problem: its whole specification.
#print Specs.ScattersParticles

-- Step 5. The entry that pairs the assumption with the problem.
#eval Representatives.rep_scattering_amoebots_activation_event_driven.assumption
#eval Representatives.rep_scattering_amoebots_activation_event_driven.problem
#eval Representatives.rep_scattering_amoebots_activation_event_driven.setting

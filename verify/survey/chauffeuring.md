# Chauffeuring a crashed robot: the obligations of the family

**Status:** the *goal* of the family is formalised, once per variant, in
`MobilityMatters/Survey/Chauffeuring/Goal.lean` (`Goal`, `GoalAny`, `GoalOne`,
`GoalTwo`, the measures `Instance.optimum`, `Ratio`, `CompetitiveRatio`,
`PickUpTime`, `EvacuationTime`, and the defaults `defaultAssumptions` and
`ignoredAxes`); the three obligations of the family are listed below.  **No
obligation is proved yet: the family has no concrete model** --
`MobilityMatters/Survey/Chauffeuring/<Variant>.lean` is PENDING, and so are the
strategies of [Pattanayak2019Chauffeuring] that the survey's bounds rest on.

The goal the obligations are about is the family's own: the active robot **finds** the
crashed robot inside the unit disk and **carries** it, at the reduced speed `v' < v`,
to one of the **exits** on the **boundary** (`Goal`; it is the spec predicate
`Specs.Chauffeurs`, tagged `-- problem: chauffeuring`, read on the trajectory of the
active robot).  The three variants of the family differ only in the number of exits,
and there is one Lean definition per variant: `GoalAny` (`e ≥ 1` exits),
`GoalOne` (exactly one exit) and `GoalTwo` (exactly two exits).  The inclusions
between the values of the survey's axis `exits` are proved (`goalOne_goalAny`,
`goalTwo_goalAny`): an instance with one or two exits is an instance of the variant
`any`.

The measure of the family is the **competitive ratio**: the evacuation time (the time
until every robot, the crashed one carried, has reached an exit) divided by the
optimal evacuation time when everything is known.  `Instance.optimum` is that optimal
time, `Ratio` is the ratio of one evacuation, and `CompetitiveRatio` is the least
whole number of time units a strategy is at most as bad as the optimum on every
instance.

| variant | the obligation of the survey | the Lean name | status |
| --- | --- | --- | --- |
| `any` | result [Pattanayak2019Chauffeuring]: competitive ratio at most `4 + 2π` (the survey's `time` measure) | `Claims.chauffeuring.obligation_Pattanayak2019Chauffeuring_any_0` | NOT STATED: same reason as `one`. (task 130) |
| `one` | result [Pattanayak2019Chauffeuring]: competitive ratio at most `5` (the survey's `time` measure) | `Claims.chauffeuring.obligation_Pattanayak2019Chauffeuring_one_0` | NOT STATED: not in the cited paper (arXiv 1906.03024v1: two robots, wireless, one exit, crash time w, absolute time); supplied by the catalogue owner. Model unfaithful (F1-F9, EF1-EF3); row false as generated (F3). Restate in task 148 once the source is in papers/. (task 130) |
| `two` | result [Pattanayak2019Chauffeuring]: competitive ratio at most `6.6` (the survey's `time` measure) | `Claims.chauffeuring.obligation_Pattanayak2019Chauffeuring_two_0` | NOT STATED: same reason as `one`; two exits are from [Pattanayak2018TwoExits]. (task 130) |
| — | [Pattanayak2019Chauffeuring] Thms 1-3 (two robots, crash time w, absolute evacuation time) | not recorded by the survey; a different model | NOT STATED (task 130) |

The survey records the **optimality** of the measure `time` as *unknown* for the three
variants ("No lower bound recorded"), so there is no obligation to state for it and no
row for it here (`data/problems/chauffeuring.json`, §variants).

## What the goal file gives, and what is still missing

| piece | where it is | state |
| --- | --- | --- |
| the goal of the family | `Survey.Chauffeuring.Goal` (= `Specs.Chauffeurs` read on the trajectory of the active robot) | done |
| the goals of the three variants | `GoalAny`, `GoalOne`, `GoalTwo`, and `GoalAny_iff`, `GoalOne_iff`, `GoalTwo_iff` | done |
| the inclusions between the values of the axis `exits` | `goalOne_goalAny`, `goalTwo_goalAny` | done |
| the task the goal implies | `goal_task` | done |
| the measures | `Instance.optimum`, `Instance.exitTimes`, `Ratio`, `CompetitiveRatio`, `Achieves`, `competitiveRatio_spec`, `PickUpTime`, `EvacuationTime`, `Terminates` | done |
| the defaults of the family | `defaultAssumptions`, `ignoredAxes`, `effectiveAssumptions`, `defaultAssumptions_agrees` | done |
| the Look–Compute–Move engine of the family | `Survey.Chauffeuring.chauffeurSystem`, `ExecutionRun`, `GoalInRounds`, `goalInRounds_of_goal` | done |
| the sanity of the goals | `trivialGoalChauffeurs`, `trivialGoalAny`, `trivialGoalOne`, `trivialGoalTwo`, `trivialGoalInRounds`, `stuck_not_goalAny`, `stuck_not_goalOne`, `stuck_not_goalTwo`, `goal_not_trivial`, `trivialStrategy_physical` | done |
| the model of each of the three variants | `MobilityMatters/Survey/Chauffeuring/<Variant>.lean` | PENDING |
| the strategies of [Pattanayak2019Chauffeuring] (`MoveTogether`, `MoveOpposite`, `MoveSameDirection`) and their analysis | `MobilityMatters/Survey/Chauffeuring/<Variant>.lean` | PENDING |

## Caveats on the survey's own numbers

* The catalogue's bounds for the three variants -- `4 + 2π` for `e ≥ 1` exits, `5`
  for one exit and `6.6` for two exits -- "were supplied by the catalogue owner (a
  co-author); they have not been checked against a published text"
  (`data/problems/chauffeuring.json`, §primer).  The published text
  [Pattanayak2019Chauffeuring] is about **one** exit, two robots and one crash, with
  the crash time `w` and the chauffeuring factor `α` as parameters; the survey's
  statement of the family is the *variant* of it that the catalogue records.
* The paper's own bounds are functions of the crash time `w` and of the slowdown `α`
  ([Pattanayak2019Chauffeuring], Theorems 1--3), and the paper's trivial strategy
  `MoveTogether` takes at most `w + α (1 + 2π - w)` (§4.1, Equation 3).  The crash
  time is **not** part of the model of the family: the instance records where the
  crashed robot lies, and the time at which it stopped is a *precondition* of a
  result, as `DESIGN.md` says.
* The competitive ratio of the family is stated here over the *whole* time units
  (`CompetitiveRatio` is a natural number, the way `Model.time` is `Nat.ceil` of the
  evacuation time in the other families of the model); the survey's own numbers are
  real numbers.

## Rows added 6 Nov 2026

| Obligation | Variant | Statement in words | Status |
|---|---|---|---|
| `obligation_Pattanayak2019Chauffeuring_any_0` | `any` | The survey records chauffeuring [Pattanayak2019Chauffeuring] with $4+2\pi$ time. | STATED ONLY — no proof found for the generated obligation. |
| `obligation_Pattanayak2019Chauffeuring_one_0` | `one` | The survey records chauffeuring [Pattanayak2019Chauffeuring] with 5 time. | STATED ONLY — no proof found for the generated obligation. |
| `obligation_Pattanayak2019Chauffeuring_two_0` | `two` | The survey records chauffeuring [Pattanayak2019Chauffeuring] with 6.6 time. | STATED ONLY — no proof found for the generated obligation. |

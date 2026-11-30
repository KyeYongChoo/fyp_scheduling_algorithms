/-
Copyright (c) 2026 Choo Kye Yong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Choo Kye Yong
-/
import FypSchedulingAlgorithms.AperiodicSchedulers.ConvoyEffect.Optimality.NoOptimalNonPreemptiveOnEveryStream
import FypSchedulingAlgorithms.AperiodicSchedulers.ConservesJobs
import FypSchedulingAlgorithms.AperiodicSchedulers.PreemptiveLemmas
import FypSchedulingAlgorithms.AperiodicSchedulers.Schedule
import FypSchedulingAlgorithms.PreemptiveRuns
import FypSchedulingAlgorithms.ListLemmas
import Mathlib.Data.List.Nodup

/-!
# Admissible schedules

To compare a scheduler with *every* possible way of running the jobs --
preemptive or not, clairvoyant or not -- this file uses runs without a
step function: a **schedule** `σ : ℕ → Option ℕ` (`Schedule`, defined in
`AperiodicSchedulers/Schedule` with `ticksBefore`, `scheduleOfRun` and `runSchedule`)
names, for each step `t`, the job (by id) that holds the CPU after step `t`.  As in
`runSteps` (see the tick convention in `Step`), that job receives the tick of step `t + 1`;
the jobs after step `t` are those released at times `0, …, t`
(`arrivedBy`), and job `i` has had `ticksBefore σ i t` ticks by then.

**The class** (`IsAdmissible`): whenever `σ` puts job `i` on the CPU after step
`t`, a job with id `i` has been released by time `t` and has had fewer ticks than
its burst.  So:

* *at most one job per tick* (`σ t` is a single option);
* *no job runs before it is released*, and *none runs more than its burst*;
* *nothing is invented or lost*: `unfinished` and `waiting` are computed from
  the stream, not from `σ`, so every released job counts until it has had its
  burst, whether `σ` ever runs it or not.

Everything else is allowed: preempting at any step, idling while jobs wait,
any order, and *clairvoyance* -- `σ` is an arbitrary function and may be chosen
knowing the whole stream.  Like every run of the model, a schedule cannot tick
a job in the step that releases it (a job newly put on the CPU is ticked from
the next step on); this holds for the whole class alike, it is a shift of the
time axis, not a handicap of some schedules.  There are no context-switch
costs, as in the step functions.

**The cost** (`schedWait`): at each step every unfinished job that is not on the
CPU waits one tick.  It is `runWait` for schedules, for every run that neither
invents nor loses jobs at any step (`ConservesJobsAtEveryStep`): the run's schedule
(`scheduleOfRun`) is admissible (`ConservesJobsAtEveryStep.scheduleOfRun_isAdmissible`)
and the run waits exactly what its schedule waits, at every horizon
(`ConservesJobsAtEveryStep.runWait_eq_schedWait`).  The bridge rests on the run
invariant `ConservesJobsAtEveryStep.inSystem_perm`: after every step the jobs in
`ready` and on the CPU are exactly the released, unfinished jobs, each with its burst
less the ticks the schedule gave it.

The predicates `ConservesJobs` and `ConservesJobsAtEveryStep`, the run invariant and the
jobs as a schedule leaves them (`unfinished`, `jobAt`) are in `AperiodicSchedulers/ConservesJobs`,
outside the convoy-effect files, since the response-time results use them too; this file
builds the bridge on them.

**Which runs.**  The predicate is stated about the run, not the step, so it covers:

* the run of every step function that neither invents nor loses jobs (`ConservesJobs`,
  `runSteps_conservesJobsAtEveryStep`) -- every preemptive priority scheduler
  (`stepPreemptive_conservesJobs`, SRTF included) and every non-preemptive state-select
  policy (`stepNonPreemptiveStateSelect_conservesJobs`: FCFS, SJF, policies that idle).
  For these the step-level names keep their statements: `inSystem_perm`,
  `runSchedule_isAdmissible`, `ready_length_eq_waiting`, `runWait_eq_schedWait`, all about
  `runSchedule` (defined in `AperiodicSchedulers/Schedule`);
* Round Robin, for every quantum, through its run `runRR` (`runRR_conservesJobsAtEveryStep`,
  `scheduleOfRun_runRR_isAdmissible`, `runWait_runRR_eq_schedWait`).  `stepRR` acts on an
  `RRState` and its choice depends on the slice counter `ticksUsed`, so it is not a
  `SchedState → SchedState`; for each fixed counter its step conserves jobs
  (`stepRR_conservesJobs`), and that is all the run needs.

The run-level predicate is the hook for any other scheduler that carries extra state
from step to step, such as a multilevel feedback queue (queue levels) or aging
(waiting counters): proving its run conserves jobs at every step is enough for the
bridge.  The extra state may record levels or counters, but every waiting job must sit
in `ready` (`runWait` counts only `ready`); an MLFQ whose queues live in the extra state
would have to keep `ready` as their concatenation.  No such scheduler is formalised
here.

**Assumptions.**  Streams are well formed (`WellFormedStream`).  In particular no
id is released twice (`WellFormedStream.ids_nodup`): were a job listed twice, a run
would hold two copies of it that a schedule, which names jobs by id, cannot tell
apart.
-/

namespace ConvoyEffect

open scoped List
open Preemptive

/-! ## Admissible schedules -/

/-- **Admissible schedules.** Whenever `σ` puts job `i` on the CPU after step `t`,
a job with id `i` has been released by time `t` and still has work left: it has
had fewer ticks than its burst. -/
def IsAdmissible (arrival_stream : ℕ → List AperiodicProcess) (σ : Schedule) : Prop :=
  ∀ t i, σ t = some i → ∃ p ∈ arrivedBy arrival_stream t, p.id = i ∧ ticksBefore σ i t < p.burst

/-- The jobs waiting after step `t`: unfinished, and not on the CPU. -/
def waiting (arrival_stream : ℕ → List AperiodicProcess) (σ : Schedule) (t : ℕ) :
    List AperiodicProcess :=
  (unfinished arrival_stream σ t).filter fun p => σ t ≠ some p.id

/-- **Waiting time of a schedule** over its first `T` steps: at each step every
waiting job waits one tick.  This is `runWait` for schedules
(`runWait_eq_schedWait`). -/
def schedWait (arrival_stream : ℕ → List AperiodicProcess) (σ : Schedule) (T : ℕ) : ℕ :=
  ((List.range T).map fun t => (waiting arrival_stream σ t).length).sum

/-! ## Facts about schedules -/

/-- In a list in which no two jobs share an id, exactly one job has the id of
`q`, if `q` is in it. -/
theorem length_filter_id_ne {l : List AperiodicProcess} (h_nodup : l.Nodup)
    (h_inj : ∀ p ∈ l, ∀ q ∈ l, p.id = q.id → p = q) {q : AperiodicProcess} (hq : q ∈ l) :
    (l.filter fun p => some q.id ≠ some p.id).length + 1 = l.length := by
  have h_perm := List.perm_cons_erase hq
  rw [(h_perm.filter _).length_eq, h_perm.length_eq, List.filter_cons]
  simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte,
    List.length_cons, Nat.add_right_cancel_iff]
  rw [List.filter_eq_self.mpr]
  intro p hp
  have h_ne : p ≠ q := ((h_nodup.mem_erase_iff).mp hp).1
  have hp' : p ∈ l := List.mem_of_mem_erase hp
  simpa [Option.some.injEq] using fun h_id => h_ne (h_inj p hp' q hq h_id.symm)

/-- **What waiting looks like.** For an admissible schedule on a well-formed
stream, the waiting jobs are the unfinished ones less the one on the CPU, if any. -/
theorem length_waiting {arrival_stream : ℕ → List AperiodicProcess}
    (h_wf : WellFormedStream arrival_stream)
    {σ : Schedule} (h_adm : IsAdmissible arrival_stream σ) (t : ℕ) :
    (waiting arrival_stream σ t).length =
      (unfinished arrival_stream σ t).length - (σ t).toList.length := by
  unfold waiting
  rcases h : σ t with _ | i
  · simp
  · obtain ⟨q, hq, rfl, h_lt⟩ := h_adm t _ h
    have hq' : q ∈ unfinished arrival_stream σ t := List.mem_filter.mpr ⟨hq, by simpa using h_lt⟩
    have := length_filter_id_ne (l := unfinished arrival_stream σ t)
      ((h_wf.arrivedBy_nodup t).filter _)
      (fun p hp q hq => arrivedBy_id_inj h_wf (List.mem_of_mem_filter hp)
        (List.mem_of_mem_filter hq)) hq'
    simp only [Option.toList_some, List.length_singleton]
    omega

/-- **Every admissible schedule leaves all but at most one unfinished job
waiting.** -/
theorem length_unfinished_sub_one_le {arrival_stream : ℕ → List AperiodicProcess}
    (h_wf : WellFormedStream arrival_stream)
    {σ : Schedule} (h_adm : IsAdmissible arrival_stream σ) (t : ℕ) :
    (unfinished arrival_stream σ t).length - 1 ≤ (waiting arrival_stream σ t).length := by
  rw [length_waiting h_wf h_adm]
  rcases σ t <;> simp

/-- Waiting can only grow with the horizon. -/
theorem schedWait_mono (arrival_stream : ℕ → List AperiodicProcess) (σ : Schedule) {T T' : ℕ}
    (h : T ≤ T') : schedWait arrival_stream σ T ≤ schedWait arrival_stream σ T' := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  unfold schedWait
  rw [List.range_add, List.map_append, List.sum_append]
  exact Nat.le_add_right _ _

/-! ## The bridge, for runs -/

section RunBridge

variable {arrival_stream : ℕ → List AperiodicProcess}

/-- **A run that conserves jobs at every step is an admissible schedule**: it only ever runs a
released job with work left. -/
theorem _root_.ConservesJobsAtEveryStep.scheduleOfRun_isAdmissible {run : ℕ → SchedState}
    (h_run : ConservesJobsAtEveryStep arrival_stream run)
    (h_wf : WellFormedStream arrival_stream) :
    IsAdmissible arrival_stream (scheduleOfRun run) := by
  intro t i h
  obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp ((h_run.inSystem_perm h_wf t).subset
    (show b ∈ inSystem _ by simp [inSystem, hb]))
  exact ⟨q, List.mem_of_mem_filter hq, rfl, by simpa [jobAt] using (List.mem_filter.mp hq).2⟩

/-- After each step of a run that conserves jobs at every step, the ready queue holds exactly
the jobs its schedule leaves waiting. -/
theorem _root_.ConservesJobsAtEveryStep.ready_length_eq_waiting {run : ℕ → SchedState}
    (h_run : ConservesJobsAtEveryStep arrival_stream run)
    (h_wf : WellFormedStream arrival_stream) (t : ℕ) :
    (run t).ready.length = (waiting arrival_stream (scheduleOfRun run) t).length := by
  rw [length_waiting h_wf (h_run.scheduleOfRun_isAdmissible h_wf)]
  have := (h_run.inSystem_perm h_wf t).length_eq
  simp only [inSystem, List.length_append, List.length_map] at this
  cases h : (run t).running
  · simp_all [scheduleOfRun]
  · simp_all [scheduleOfRun]
    omega

/-- **The bridge, for runs: a run waits what its schedule waits.** For every run function
whose run on a well-formed stream conserves jobs at every step (the run of every job-conserving
step function, every Round Robin run), `runWait` of the run is `schedWait` of the schedule it
follows, at every horizon. -/
theorem _root_.ConservesJobsAtEveryStep.runWait_eq_schedWait
    {run : (ℕ → List AperiodicProcess) → ℕ → SchedState}
    (h_run : ConservesJobsAtEveryStep arrival_stream (run arrival_stream))
    (h_wf : WellFormedStream arrival_stream) (T : ℕ) :
    runWait run arrival_stream T =
      schedWait arrival_stream (scheduleOfRun (run arrival_stream)) T := by
  unfold runWait schedWait
  congr 1
  exact List.map_congr_left fun t _ => h_run.ready_length_eq_waiting h_wf t

end RunBridge

/-! ## The bridge, for step functions -/

section Bridge

variable {step : SchedState → SchedState} (h_step : ConservesJobs step)
  {arrival_stream : ℕ → List AperiodicProcess} (h_wf : WellFormedStream arrival_stream)
include h_step h_wf

/-- **The run invariant.** After every step of a job-conserving run, the jobs in
the system are exactly the jobs its schedule has released and not finished,
each with its burst less the ticks the schedule gave it. -/
theorem inSystem_perm (t : ℕ) :
    inSystem (runSteps arrival_stream step t) ~
      (unfinished arrival_stream (runSchedule step arrival_stream) t).map
        (jobAt (runSchedule step arrival_stream) t) :=
  (runSteps_conservesJobsAtEveryStep h_step arrival_stream).inSystem_perm h_wf t

/-- **A run is an admissible schedule**: it only ever runs a released job with
work left. -/
theorem runSchedule_isAdmissible :
    IsAdmissible arrival_stream (runSchedule step arrival_stream) :=
  (runSteps_conservesJobsAtEveryStep h_step arrival_stream).scheduleOfRun_isAdmissible h_wf

/-- After each step of a run, the ready queue holds exactly the jobs its
schedule leaves waiting. -/
theorem ready_length_eq_waiting (t : ℕ) :
    (runSteps arrival_stream step t).ready.length =
      (waiting arrival_stream (runSchedule step arrival_stream) t).length :=
  (runSteps_conservesJobsAtEveryStep h_step arrival_stream).ready_length_eq_waiting h_wf t

/-- **The bridge: a run waits what its schedule waits.** For every
job-conserving step (every preemptive scheduler, every non-preemptive state-select
policy), on every well-formed stream, `runWait` of the run is `schedWait` of the
schedule it follows, at every horizon. -/
theorem runWait_eq_schedWait (T : ℕ) :
    runWait (runSteps · step) arrival_stream T =
      schedWait arrival_stream (runSchedule step arrival_stream) T :=
  (runSteps_conservesJobsAtEveryStep h_step arrival_stream).runWait_eq_schedWait
    (run := (runSteps · step)) h_wf T

end Bridge

/-! ## Round Robin -/

/-- **A Round Robin run is an admissible schedule** (the schedule it follows is admissible),
for every quantum, on every well-formed stream. -/
theorem scheduleOfRun_runRR_isAdmissible (quantum : ℕ)
    {arrival_stream : ℕ → List AperiodicProcess} (h_wf : WellFormedStream arrival_stream) :
    IsAdmissible arrival_stream (scheduleOfRun (runRR quantum arrival_stream)) :=
  (runRR_conservesJobsAtEveryStep quantum arrival_stream).scheduleOfRun_isAdmissible h_wf

/-- **A Round Robin run waits what its schedule waits**, for every quantum, on every
well-formed stream, at every horizon. -/
theorem runWait_runRR_eq_schedWait (quantum : ℕ)
    {arrival_stream : ℕ → List AperiodicProcess} (h_wf : WellFormedStream arrival_stream)
    (T : ℕ) :
    runWait (runRR quantum) arrival_stream T =
      schedWait arrival_stream (scheduleOfRun (runRR quantum arrival_stream)) T :=
  (runRR_conservesJobsAtEveryStep quantum arrival_stream).runWait_eq_schedWait
    (run := runRR quantum) h_wf T

end ConvoyEffect

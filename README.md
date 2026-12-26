# fyp_scheduling_algorithms

A formalisation of many theorems about Uniprocessor scheduling, including classical results about Starvation, Convoy Effect, Response Time, Earliest Deadline First optimality, Deadline Monotonic optimality, the Liu–Layland utilisation bound and its tightness, and the exact utilisation test for Earliest Deadline First.

New to the proofs? [GLOSSARY.md](GLOSSARY.md) explains the terms they use (steps and the "state after step `t`" numbering, horizons, admissible schedules, the five waiting measures, the periodic miss rule, …) and points to the Lean definition of each.

## Reading order

Paths are under `FypSchedulingAlgorithms/`. The folders `ConvoyEffect/` and `ResponseTime/` each have an index file (`ConvoyEffect.lean`, `ResponseTime.lean`) that gives the reading order inside the folder. In `PeriodicSchedulers/`, the subfolders `EDFOptimality/`, `DMRMOptimality/` and `LiuLaylandBound/` hold the files specific to one proof; files shared between proofs sit directly in `PeriodicSchedulers/`.

| # | Files | What they give you |
|---|-------|--------------------|
| 1 | [GLOSSARY.md](GLOSSARY.md) | The vocabulary of the proofs, with a pointer to each definition. |
| 2 | `Process.lean`, `SchedState.lean`, `Step.lean` | Jobs, the scheduler state, the generic step functions, `runSteps`, well-formed arrival streams and the tick convention. |
| 3 | `AperiodicSchedulers/AperiodicStep.lean` | The aperiodic schedulers: FCFS, SJF, SRTF and Round Robin. |
| 4 | `AperiodicSchedulers/Starvation/`: `StarvationSpec`, then `FCFSStarvationFree`, `RRStarvationFree`, `StarvationWitnesses`, `SJFStarvation`, `SRTFStarvation` | Starvation (results below). |
| 5 | `AperiodicSchedulers/Schedule.lean`, `AperiodicSchedulers/ConservesJobs.lean` | Schedules, and runs that neither invent nor lose jobs; used by steps 6 and 7. |
| 6 | `AperiodicSchedulers/ConvoyEffect.lean`, then `ConvoyEffect/Spec/`, `Convoy/`, `Optimality/` | The convoy effect and waiting-time optimality (results below). |
| 7 | `AperiodicSchedulers/ResponseTime.lean`, then `ResponseTime/ResponseTimeSpec`, `RRResponseTime`, `FCFSResponseTime` | Response time (results below). |
| 8 | `PeriodicSchedulers/PeriodicStep.lean`, `PeriodicSchedulers/SampleTaskSets.lean` | Periodic tasks and their schedulers (RMS, DM, EDF), and the sample task sets. |
| 9 | `PeriodicSchedulers/PeriodicSchedules.lean` | Admissible periodic schedules and when a schedule is late. |
| 10 | `PeriodicSchedulers/EDFOptimality/EDFOptimality.lean` | EDF optimality. |
| 11 | `PeriodicSchedulers/FixedPriorityBacklog.lean`, then `DMRMOptimality/FixedPriorityOptimality.lean` | DM and RM optimality among fixed-priority assignments. |
| 12 | `PeriodicSchedulers/Hyperperiod.lean`, then `PeriodicWitnesses.lean` | EDF vs. RMS on concrete task sets. |
| 13 | `PeriodicSchedulers/LiuLaylandBound/`: `TimeDemand`, `LiuLaylandArithmetic`, `UtilizationBound`, then `UtilizationBoundWitnesses` and `UtilizationBoundTight` | The time-demand test, the Liu–Layland utilisation bound and its density form, witnesses for both, and a proof that the bound is tight. |
| 14 | `PeriodicSchedulers/EDFOptimality/EDFUtilizationBound.lean` | EDF never misses a deadline iff the utilisation is at most 1 (`D = T`). Uses utilisation and density from row 13. |
| — | `ListLemmas`, `ProcessSimpLemmas`, `SchedStateSimpLemmas`, `RunStepsLemmas`, `PreemptiveRuns`, `AperiodicSchedulers/NonPreemptiveLemmas`, `AperiodicSchedulers/PreemptiveLemmas` | Supporting lemmas; read them when a proof needs them. |
| — | `SampleSchedules.lean`, `SampleSchedulesGen.lean` | Sample workloads and the CSV traces (see the last section). |

## Results

### 1. Starvation

A scheduler is starvation-free (`StarvationFree`, `Starvation/StarvationSpec.lean`) when, on every well-formed arrival stream, every job that arrives eventually completes.

#### FCFS and Round Robin are starvation-free

Proved: `FCFSStarvation.StarvationFree` (`Starvation/FCFSStarvationFree.lean`) and `RRStarvation.StarvationFree` (`Starvation/RRStarvationFree.lean`), the latter for every quantum. For RR the measure is the job's remaining work: quantum expiry sends a job to the back of the queue, which never costs a waiting job its place, and each turn on the CPU strictly lowers what the job has left.

#### SJF and SRTF are not

Proved: `SJFStarvation.not_starvationFree` and `SRTFStarvation.not_starvationFree` (`Starvation/SJFStarvation.lean`, `Starvation/SRTFStarvation.lean`). Both fail on one stream (`StarvationWitnesses.starvation_stream`): a job of burst 2 arrives at time 0 and a fresh unit job arrives at every step, so the ready queue is always exactly the long job and the shorter newcomer always takes the CPU. Preemption does not help, since the victim never gets the CPU in the first place.

### 2. Convoy effect and waiting time

A scheduler has the convoy effect at some dispatch (`ConvoyEffect.HasConvoyEffectAtSomeDispatch`, `ConvoyEffect/Spec/ConvoySpec.lean`) when, on some well-formed stream, it puts a job on the CPU while a job with strictly less work left is waiting. Its negation is `ShortestAtEveryDispatchRun`. Waiting time is measured by `runWait` on runs and `schedWait` on admissible schedules.

#### FCFS and RR have the convoy effect; SJF and SRTF do not

Proved: `ConvoyEffect.fcfs_hasConvoyEffectAtSomeDispatch` and `ConvoyEffect.rr_hasConvoyEffectAtSomeDispatch` (for every quantum), `ConvoyEffect.sjf_not_hasConvoyEffectAtSomeDispatch` and `ConvoyEffect.srtf_not_hasConvoyEffectAtSomeDispatch` (`ConvoyEffect/Convoy/`). On a long job of burst `L` ahead of a unit job, FCFS first dispatches the short job at step `L` (`ConvoyEffect.fcfs_convoy_dispatch`) and RR at step `min quantum L` (`ConvoyEffect.rr_convoy_dispatch`), so the quantum caps the cost of the convoy. A smaller quantum is not better in general, though: on two equal jobs quantum 1 finishes them later than quantum 2 (`ConvoyEffect.rr_smaller_quantum_not_better`). Non-preemptive SJF still pays for non-preemption: a short job that arrives after SJF has committed to a long one waits until step `L` (`ConvoyEffect.sjf_late_convoy_waiting`). That is not a convoy, since the short job was not waiting when the choice was made (`ConvoyEffect.sjf_late_convoy_shortestAtEveryDispatch`), and SRTF removes it by preempting (`ConvoyEffect.srtf_late_convoy_completes`).

#### SJF minimizes waiting time on batches, but no non-preemptive policy does on every stream

Proved for batches (`AllArrivalsAtZero`: fresh jobs with distinct ids, all released at time 0), against every non-preemptive state-select policy and at every horizon: `ConvoyEffect.runWait_sjf_le_stateSelect_allArrivalsAtZero` (`Optimality/SJFOptimalityGivenSamePast.lean`). With later arrivals the claim fails: for every `T ≥ 4`, every non-preemptive state-select policy is beaten over the first `T` steps on some stream (`ConvoyEffect.every_nonPreemptive_isBeatenOverSteps`), so none is optimal on every stream (`ConvoyEffect.no_optimal_nonPreemptive_on_every_stream`, `Optimality/NoOptimalNonPreemptiveOnEveryStream.lean`). The `4` is sharp: at every `T ≤ 3` SJF is optimal on every stream (`ConvoyEffect.sjf_isOptimalOverSteps_of_le_three`), so an optimal non-preemptive state-select policy exists exactly when `T ≤ 3` (`ConvoyEffect.exists_optimal_iff`, `Optimality/ShortHorizon.lean`). What does hold is optimality given the same past: on the jobs known at any time `t`, SJF waits no longer than any non-preemptive state-select policy whose run agrees with SJF's before `t` (`ConvoyEffect.runWait_sjf_le_knownAt`, `Optimality/SJFOptimalityGivenSamePast.lean`).

#### SRTF minimizes waiting time on every stream

Proved: `ConvoyEffect.srtfMinimisesWait` (`Optimality/SRTFOptimality.lean`; Schrage 1968). On every well-formed stream, at every horizon, SRTF's total waiting time is at most that of any admissible schedule, preemptive or not, clairvoyant or not. This is in the discrete tick model with no context-switch cost, and optimality is weak (`≤`). Corollary: SRTF waits no longer than any non-preemptive state-select policy (`ConvoyEffect.srtf_le_runStateSelect`).

### 3. Response time

Response time is the time from a job's arrival until it first gets the CPU. It is stated on schedules (`ResponseTime.IsFirstDispatchAt`: a job's first dispatch step, unique when it exists; `ResponseTime/ResponseTimeSpec.lean`), so it applies to every scheduler.

#### FCFS and RR: every job has a response time, and it is the work ahead of it

Proved: on every well-formed stream, FCFS and RR (for every quantum) give every job a response time (`ResponseTime.rr_exists_hasResponseTime`; for FCFS it follows from the formula), and it is the work ahead of the job in the state after the step that releases it: under FCFS the remaining work of the job on the CPU and of the jobs queued ahead (`ResponseTime.fcfs_hasResponseTime_remainingWorkAhead`), under RR with a positive quantum the rest of the running job's slice plus one slice per job queued ahead (`ResponseTime.rr_hasResponseTime_remainingSlicesAhead`). So RR's response time is at most `(n - 1) * quantum`, with `n` jobs released by the job's arrival (`ResponseTime.rr_hasResponseTime_le_length_arrivedBy_sub_one_mul_quantum`).

#### RR's response time is monotone in the quantum

Proved on batches. With a positive quantum, RR first dispatches job `i` of a batch after the first-round slices of the jobs ahead of it (`ResponseTime.rr_allArrivalsAtZero_isFirstDispatchAt`), so a larger quantum never makes any job's first dispatch earlier (`ResponseTime.rr_allArrivalsAtZero_firstDispatch_mono`, `ResponseTime/RRResponseTime.lean`). Once the quantum covers every burst, on every well-formed stream, RR never preempts and its run is the FCFS run, so RR first dispatches every job exactly when FCFS does (`ResponseTime.runRR_eq_runSteps_stepFCFS_of_large_quantum`, `ResponseTime.rr_isFirstDispatchAt_iff_fcfs_of_large_quantum`). This is where RR's quantum pays off: RR is starvation-free (`RRStarvation.StarvationFree`), but it still has the convoy effect for every quantum (`ConvoyEffect.rr_hasConvoyEffectAtSomeDispatch`), and a smaller quantum can finish jobs later (`ConvoyEffect.rr_smaller_quantum_not_better`).

### 4. Periodic scheduling: EDF, DM and RM

All periodic results use the miss rule of the CSVs below: a job released at `r` with relative deadline `D` gets the `D` ticks of steps `r+1 … r+D`, and is late iff it is still unfinished after step `r + D` (`PeriodicProcess.missedDeadlines`). This is the textbook discrete model shifted by one tick of dispatch latency, with no context-switch cost. At a glance: EDF is optimal, Deadline Monotonic and Rate Monotonic are optimal among fixed-priority assignments with distinct priorities per task, and EDF dominates every preemptive priority scheduler, strictly on `SampleTaskSets.rmsFailsEdfSucceeds`. With `D = T`, EDF meets every deadline exactly when the utilisation is at most 1, and Rate Monotonic does when it is at most `n (2^{1/n} − 1)` (Liu–Layland), the largest such bound that depends only on `n`; with `D ≤ T`, Deadline Monotonic does when the density is at most that bound; the time-demand test is sufficient for any fixed priority and exact for distinct priorities per task with `D ≤ T`.

#### EDF is optimal: if any schedule meets all deadlines, EDF does

Proved: `Periodic.edf_optimal` (`PeriodicSchedulers/EDFOptimality/EDFOptimality.lean`; Dertouzos 1974). On every periodic task set with distinct task ids, if the run of `stepEDF` lists a missed deadline after step `t`, then every admissible schedule (preemptive or not, idling or not, clairvoyant or not) is late at `t`; so if some admissible schedule meets every deadline, EDF does (`Periodic.edf_never_late`). Deadlines may exceed periods. The proof is not an exchange argument but a majorisation of the work still owed by jobs with deadline at most `d`, as for SRTF.

#### EDF dominates every preemptive priority scheduler, strictly

Proved (`PeriodicSchedulers/PeriodicWitnesses.lean`): EDF dominates every preemptive priority scheduler, fixed or not (`Periodic.edf_dominates`; `Periodic.edf_dominates_rms`, `Periodic.edf_dominates_dm`). The gap is strict on `SampleTaskSets.rmsFailsEdfSucceeds` (`Periodic.edf_beats_rms_rmsFails`): `stepRMS` misses a deadline after step 7 (`Periodic.rms_misses_rmsFails`), `stepEDF` never misses at any step (`Periodic.edf_never_misses_rmsFails`; one hyperperiod checked by `decide`, after which the run repeats, `PeriodicSchedulers/Hyperperiod.lean`), and no fixed-priority assignment with distinct priorities per task meets every deadline there (`Periodic.no_strict_fixedPriority_rmsFails`).

#### EDF meets every deadline iff the utilisation is at most 1

For synchronous tasks with `D = T`, EDF meets every deadline exactly when the utilisation `Σ C / T` is at most 1 (Liu and Layland 1973, Theorem 7).

Proved: `Periodic.edf_missedDeadlines_eq_nil_atEveryStep_iff_utilization_le_one` (`PeriodicSchedulers/EDFOptimality/EDFUtilizationBound.lean`). With distinct task ids, positive periods and `D = T`, the run of `stepEDF` lists no missed deadline at any step iff `Periodic.utilization tasks ≤ 1`. So some admissible schedule is late at no time iff the utilisation is at most 1 (`Periodic.exists_isAdmissible_lateAtNoTime_iff_utilization_le_one`). Each direction holds for `D ≤ T` in its own form:

- **Sufficient:** with `0 < D ≤ T`, if the density `Σ C / D` is at most 1, EDF never misses (`Periodic.edf_missedDeadlines_eq_nil_of_density_le_one`). With `D < T`, utilisation at most 1 is not enough: EDF misses a deadline on `SampleTaskSets.shortDeadlinesLowUtilization`, of utilisation `1/2` (`Periodic.edf_misses_shortDeadlines`).
- **Necessary, for every schedule:** with `D ≤ T`, if the utilisation exceeds 1, every admissible schedule, not only EDF's, is late at every positive common multiple of the periods (`Periodic.lateAt_commonMultiple_of_one_lt_utilization`).

Both directions count the work released in a window by jobs with deadline at most `d`, task by task (`Periodic.windowDue_eq`). For sufficiency, take the busy period of EDF that ends at `d`: EDF spends each of its `k` ticks on jobs due by `d`, and the tasks release at most `k · Σ C / D ≤ k` of such work in it, so nothing due by `d` is left. EDF's optimality is not enough here, since it needs a schedule that meets every deadline to compare with. For necessity, by a common multiple `H` of the periods the tasks have released at least `H · Σ C / T > H` units of work due by `H`, and a schedule does at most one per tick.

#### DM and RM are optimal among fixed-priority assignments

For synchronous tasks with constrained deadlines (`D ≤ T`), if some fixed-priority assignment with distinct priorities per task meets every deadline, DM does; with `D = T`, RM does.

Proved: `Periodic.fixedPriority_optimal` (`PeriodicSchedulers/DMRMOptimality/FixedPriorityOptimality.lean`; Leung and Whitehead 1982). Let `f` and `g` be fixed priorities (`Periodic.FixedPriority`: a job's priority is its task's), `f` strict on the tasks (distinct priorities per task), `g`'s level sets deadline-closed, and `D ≤ T` for every task with a positive period (a task with period 0 releases one job). If the run of `stepPreemptive f` never lists a missed deadline, neither does the run of `stepPreemptive g`. Corollaries: `Periodic.dm_optimal` for `stepDM`, and `Periodic.rm_optimal` for `stepRMS` when `D = T` (Liu and Layland 1973). First-job tests: with distinct task ids and distinct relative deadlines, and `D ≤ T` for every task with a positive period (resp. distinct task ids, distinct periods and `D = T`), `stepDM` (resp. `stepRMS`) never misses a deadline iff every task's first job meets its deadline (`Periodic.dm_firstJob_test`, `Periodic.rm_firstJob_test`); for example RMS never misses on `rmsSucceedsEdfSucceeds` (`Periodic.rms_never_misses_rmsSucceeds`). The proof goes through the level backlog of a set of tasks (`PeriodicSchedulers/FixedPriorityBacklog.lean`) and a busy-period bound: the synchronous busy period from time 0 dominates every other; there is no swap argument and no general critical-instant theorem.

Scope: `stepPreemptive` breaks priority ties dynamically (the running job keeps the CPU, the queue is FIFO), so a priority function with ties is not a classical fixed-priority assignment and can do better. On `rmsFailsEdfSucceeds` both strict orders miss a deadline while the constant priority never does (`Periodic.tied_priority_never_misses_rmsFails`); hence the "distinct priorities per task" in the comparison class, and the distinct-deadline / distinct-period hypotheses of the first-job tests.

#### The time-demand test

The time demand of task `k` at time `e` under a fixed priority `g` is the work released in `[0, e)` by the tasks at least as urgent as `k`, `Σ ⌈e / T_τ⌉ · C_τ` (`Periodic.timeDemand`).

Proved: `Periodic.never_late_of_timeDemand` (`PeriodicSchedulers/LiuLaylandBound/TimeDemand.lean`; Lehoczky, Sha and Ding 1989). With distinct task ids and positive periods, if every task `k` has some `e ∈ (0, D_k]` at which its time demand is at most `e`, then `stepPreemptive g` is never late (on runs: `Periodic.missedDeadlines_eq_nil_of_timeDemand`). Ties in `g` are allowed and `D ≤ T` is not needed. For `g` strict on the tasks and `D ≤ T` the test is exact (`Periodic.timeDemand_test`). Like DM/RM optimality, the proof goes through the level backlog: a window `[0, e)` that releases at most `e` units of work gives a drain point in `(0, e]`, and a drain point of every level set in `(0, D_k]` means never late (`Periodic.never_late_of_drainPoints`).

#### The Liu–Layland utilisation bound

For `n` synchronous tasks with `D = T`, Rate Monotonic meets every deadline when the utilisation `Σ C / T` is at most `n (2^{1/n} − 1)` (Liu and Layland 1973): 1 for one task, `2 (√2 − 1) ≈ 0.83` for two, decreasing towards `ln 2 ≈ 0.69`.

Proved: `Periodic.rm_missedDeadlines_eq_nil_of_utilization_le_liuLaylandBound` (`PeriodicSchedulers/LiuLaylandBound/UtilizationBound.lean`). With distinct task ids, positive periods and `D = T`, if `Periodic.utilization tasks ≤ Periodic.liuLaylandBound tasks.length`, the run of `stepRMS` never lists a missed deadline. With `D = T`, RM and DM give the same priorities. Ties in the periods are allowed.

With `D < T` the utilisation form fails, for every scheduler: two tasks with `C = 1`, `D = 1`, `T = 4` (`SampleTaskSets.shortDeadlinesLowUtilization`) have utilisation `1/2`, under the bound, but both first jobs need the same tick, so `stepDM` and `stepEDF` miss a deadline and every admissible schedule is late at time 1 (`Periodic.exists_utilization_le_liuLaylandBound_and_everyAdmissibleScheduleLateAtSomeTime`, `PeriodicSchedulers/LiuLaylandBound/UtilizationBoundWitnesses.lean`). The correct generalisation replaces utilisation by **density** `Σ C / D`: with distinct task ids and `0 < D ≤ T`, density at most `n (2^{1/n} − 1)` means DM never misses (`Periodic.dm_missedDeadlines_eq_nil_of_density_le_liuLaylandBound`), and so does any fixed priority whose level sets are deadline-closed, ties allowed (`Periodic.missedDeadlines_eq_nil_of_density_le_liuLaylandBound`). The witness has density 2, above the bound. The bound is sufficient, not necessary: with harmonic periods 2 and 4 and utilisation 1 (`SampleTaskSets.harmonicFullUtilization`), RMS never misses (`Periodic.rms_never_misses_harmonic`).

The bound is also tight: no larger bound that depends only on `n` works (Xu and Zhan 2010, Theorems 3 and 5; implicit in Liu and Layland 1973). Proved: `Periodic.exists_utilization_lt_and_rms_misses_atSomeStep` (`PeriodicSchedulers/LiuLaylandBound/UtilizationBoundTight.lean`). For every `n > 0` and every `B > n (2^{1/n} − 1)` there are `n` tasks with distinct ids, positive periods, `D = T` and utilisation below `B` on which `stepRMS` misses a deadline. So `n (2^{1/n} − 1)` is the greatest `B` such that RMS meets every deadline on every set of `n` such tasks with utilisation at most `B` (`Periodic.isGreatest_liuLaylandBound`). The task sets have periods `v_0 < … < v_{n−1}` close to a geometric progression with ratio `2^{1/n}`, and each burst is the gap to the next value of `v`, with `v_n` just above `2 v_0`. The last task then fails the time-demand test, and as the periods grow the utilisation tends to the bound.

The proof that the bound is sufficient uses no extremal "fully utilising task set" argument (Liu and Layland's original proof had gaps, filled by Devillers and Goossens 2000). Instead: by the time-demand test it suffices that the tasks with deadline at most `D_k` have, for each `k`, some `e ∈ (0, D_k]` with demand at most `e`. If not, scale each deadline by a power of 2 into `(D_k / 2, D_k]`, scaling its burst with it (`Periodic.scaledDeadline`); the demand at every scaled deadline then exceeds it. An explicit LP dual certificate turns these inequalities into the identity `Σ C / D = Σ_l λ_l · demand_l` over the tasks with deadline at most `D_k`, with `λ ≥ 0`. So the density of those tasks exceeds `Σ (r_l − 1)`, where the `r_l` are the ratios of consecutive distinct scaled deadlines together with `2 · min / max` of the scaled deadlines: positive numbers with product 2. AM–GM bounds that sum below by `n (2^{1/n} − 1)`, and the full density is at least the density of those tasks (`Periodic.liuLaylandBound_lt_sum_div_of_forall_lt_demand`, `PeriodicSchedulers/LiuLaylandBound/LiuLaylandArithmetic.lean`, pure real arithmetic).

## Generating the sample schedules

`SampleSchedules/` holds CSV traces of each scheduler on the sample process sets in `FypSchedulingAlgorithms/SampleSchedules.lean`, so you can read what the schedulers actually do. `lake build` keeps them up to date: besides the proof library it builds a second library, `SampleSchedulesGen` (listed in `defaultTargets` in `lakefile.toml`), whose module `SampleSchedulesGen.lean` writes every CSV while it is compiled. Lake only recompiles it when it or something it imports changes (the schedulers, the sample data, the CSV rendering), so a build rewrites the CSVs exactly when they could change and otherwise writes nothing. The proof library imports none of the CSV code, and the proofs do not depend on the CSVs; `lake build` also type-checks the generator. The files always land in `SampleSchedules/` at the repository root (opening `SampleSchedulesGen.lean` in an editor rewrites them too).

As a manual fallback (e.g. after editing or deleting a CSV by hand, which `lake build` does not notice), run from the repository root

```
lake build && lake env lean SampleSchedulesGen.lean
```

This elaborates `SampleSchedulesGen.lean` directly, which writes the CSVs just as `lake build` does. It uses the compiled library modules as they are, so always build first (otherwise it uses a stale `SampleSchedules.olean`). It runs in the Lean interpreter (a compiled `lake exe` would first have to compile all of the imported Mathlib modules to native code). Both routes write the aperiodic traces (`FCFSschedule.csv`, `SJFschedule.csv`, `SRTFschedule.csv`, `RRschedule_q3.csv`) to `SampleSchedules/` and the periodic ones to `SampleSchedules/EDF/` and `SampleSchedules/RMS/`. `.gitattributes` keeps the CSVs LF-only, as the generator writes them, so regenerating unchanged CSVs leaves `git status` clean. In a checkout made before `.gitattributes` existed, the first regeneration may still show the CSVs as modified although their content is unchanged; a one-off `git add -- SampleSchedules` clears this and stages nothing.

Each file has one row per step: the row with `time = k + 1` is the state after step `k`, i.e. `runSteps arrivals step k` (`runStepsRR` for RR), after the jobs arriving at times `0..k` have been added. Jobs are labelled by id; a periodic task releases a new job every period, so periodic jobs are labelled `<id>@<release time>` (e.g. `2@7`) to tell the jobs of one task apart. Columns:

- `time`: the clock after the step.
- `running`: the job on the CPU, or `0` when idle (the sample jobs have ids ≥ 1).
- `ready_queue`: the waiting jobs, in queue order.
- `completed`: the finished jobs, in completion order.
- `process_ticks` (`process_ticks with deadline` in the periodic files): `P<label>:<ticks run>/<burst>` for every job seen so far, sorted by id and then release time, separated by `|`; periodic jobs also show their absolute deadline as `d<deadline>`, e.g. `P2@7:1/4d14`.
- `missed_deadlines` (periodic only): the jobs that have missed their deadline. A job released at time `r` is not ticked before step `r+1` (one tick of dispatch latency, see the tick convention in `Step.lean`), so a job with absolute deadline `d = r + D` gets the `D` ticks of steps `r+1 … d` and must be finished in the row `time = d + 1`, the state after step `d`. It is listed from that row on if it is still ready or running there, i.e. on every row with `time > d`. Same `P<label>:...` format, separated by `|`. Late jobs are not aborted, so one miss shows up on every row until the job finishes.

To add a scenario, define its arrival stream next to the others in `SampleSchedules.lean` (a list of processes passed to `Process.convert_to_arrival_stream`; periodic task lists go in `PeriodicSchedulers/SampleTaskSets.lean`, in the proof library, so theorems can use them), then add a `writeCSV` line for it in `writeSampleSchedules` in `SampleSchedulesGen.lean` (the `subdir` argument picks the folder under `SampleSchedules/`), and run `lake build`.

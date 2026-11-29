/-
Copyright (c) 2026 Choo Kye Yong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Choo Kye Yong
-/
import FypSchedulingAlgorithms.AperiodicSchedulers.Schedule
import FypSchedulingAlgorithms.AperiodicSchedulers.AperiodicStep
import FypSchedulingAlgorithms.PreemptiveRuns
import FypSchedulingAlgorithms.ListLemmas
import FypSchedulingAlgorithms.ProcessSimpLemmas
import FypSchedulingAlgorithms.SchedStateSimpLemmas
import Mathlib.Data.List.Nodup

/-!
# Runs that neither invent nor lose jobs

A step **conserves jobs** (`ConservesJobs`) when the jobs waiting or on the CPU after it
(`inSystem`) are those before it, with the running job ticked and dropped exactly when that
tick finished it: it may reorder the queue and swap the job on the CPU, but adds and loses
nothing.  Every preemptive priority scheduler does (`stepPreemptive_conservesJobs`), every
non-preemptive state-select policy that only picks waiting jobs does
(`DrawsFromReadyQueue`, `stepNonPreemptiveStateSelect_conservesJobs`; FCFS:
`stepFCFS_conservesJobs`), and so does Round Robin for each value of its slice counter
(`stepRR_conservesJobs`).

A run **conserves jobs at every step** (`ConservesJobsAtEveryStep`) when none of its steps
invents or loses a job.  This is stated about the run, so it covers the run of every
job-conserving step function (`runSteps_conservesJobsAtEveryStep`) and every Round Robin run
(`runRR_conservesJobsAtEveryStep`), although `stepRR` is not a `SchedState → SchedState`.

**The run invariant** (`ConservesJobsAtEveryStep.inSystem_perm`): on a well-formed stream,
after every step of such a run the jobs in the system are exactly the released jobs its
schedule has not finished (`unfinished`), each as the schedule leaves it (`jobAt`: its burst
less the ticks it has had).  In particular no two jobs in the system share an id
(`ConservesJobsAtEveryStep.inSystem_ids_nodup`), so no job ahead of a queued job has its id
(`ids_nodup_of_running_of_ready_eq`, `ids_ahead_ne_of_running_of_ready_eq`).

The invariant is what the bridge from runs to admissible schedules rests on
(`ConvoyEffect/Optimality/Schedules`), and what the response-time results use to tell the
jobs ahead of a job apart from it (`ResponseTime/`).  These declarations are top level, like
those of `Schedule`; the periodic counterparts live in namespace `Periodic`
(`PeriodicSchedules`).
-/

open scoped List

/-! ## Policies that only pick waiting jobs -/

/-- `select` **draws from the ready queue**: every job it picks is waiting in `ready`.
That stops it from picking a job that is running or completed, or one it made up.  It
may still return `none` while jobs wait, i.e. idle on purpose.

A `select` with this property, run by `stepNonPreemptiveStateSelect`, is a
**non-preemptive state-select policy**, the class of
`NoOptimalNonPreemptiveOnEveryStream`.  It sees the whole current state (time, ready
queue, running and completed jobs), not just the ready queue.  That it cannot see future
arrivals comes from the type, not from this condition: `select` is given only the current
state, which holds no future arrivals. -/
def DrawsFromReadyQueue (select : SchedState → Option AperiodicProcess) : Prop :=
  ∀ s p, select s = some p → p ∈ s.ready

/-- FCFS, as a state-select policy. -/
def fcfsStateSelect : SchedState → Option AperiodicProcess := fun s => selectFCFS s.ready

/-- FCFS only dispatches the head of the ready queue. -/
theorem fcfsStateSelect_drawsFromReadyQueue : DrawsFromReadyQueue fcfsStateSelect := by
  intro s p h
  unfold fcfsStateSelect selectFCFS at h
  split at h
  · simp at h
  · rename_i q qs h_ready
    simp only [Option.some.injEq] at h
    subst h
    rw [h_ready]
    exact List.mem_cons_self ..

/-! ## Steps that neither invent nor lose jobs -/

/-- A step **conserves jobs** if the jobs in the system after it (ready or on
the CPU) are those before it, with the running job ticked, and dropped exactly
when that tick finished it.  The step may reorder `ready` and swap the job on
the CPU, but it adds and loses nothing.  This is `PreemptiveRuns.ConservesJobs`
spelled with the `AperiodicProcess` record update (`conservesJobs_iff`). -/
def ConservesJobs (step : SchedState → SchedState) : Prop :=
  ∀ s : SchedState,
    (step s).ready ++ (step s).running.toList ~
      s.ready ++ (s.running.toList.map fun b => { b with remaining := b.remaining - 1 }).filter
        fun b => 0 < b.remaining

/-- `ConservesJobs` is the job-type-generic `PreemptiveRuns.ConservesJobs`, by
definition. -/
theorem conservesJobs_iff (step : SchedState → SchedState) :
    ConservesJobs step ↔ PreemptiveRuns.ConservesJobs step :=
  Iff.rfl

/-- Dispatching a member of the queue keeps the jobs in the system (the
`AperiodicProcess` case of `PreemptiveRuns.erase_append_singleton_perm`). -/
theorem erase_append_singleton_perm {l : List AperiodicProcess} {p : AperiodicProcess}
    (h : p ∈ l) : l.erase p ++ [p] ~ l :=
  PreemptiveRuns.erase_append_singleton_perm h

/-- **Every preemptive scheduler conserves jobs**, whatever its priority function
(the `AperiodicProcess` case of `PreemptiveRuns.stepPreemptive_conservesJobs`). -/
theorem stepPreemptive_conservesJobs (f : AperiodicProcess → ℤ) :
    ConservesJobs (stepPreemptive AperiodicProcess f) :=
  PreemptiveRuns.stepPreemptive_conservesJobs f

/-- **Every non-preemptive state-select policy conserves jobs** (it only ever
dispatches a waiting job). -/
theorem stepNonPreemptiveStateSelect_conservesJobs {select : SchedState → Option AperiodicProcess}
    (h_mem : DrawsFromReadyQueue select) : ConservesJobs (stepNonPreemptiveStateSelect select) := by
  intro s
  unfold stepNonPreemptiveStateSelect
  rcases hr : s.running with _ | b
  · simp only [Option.toList_none, List.map_nil, List.filter_nil, List.append_nil]
    split
    · simp
    · rename_i p h_sel
      exact erase_append_singleton_perm (h_mem s p h_sel)
  · simp only [AperiodicProcess.process_tick, AperiodicProcess.process_remaining,
      Option.toList_some, List.map_cons, List.map_nil]
    split_ifs with h_done
    · have h0 : ¬ (0 < b.remaining - 1) := by omega
      simp only [List.filter_cons, List.filter_nil, h0, decide_false, Bool.false_eq_true,
        ↓reduceIte, List.append_nil]
      split
      · simp
      · rename_i p h_sel
        exact erase_append_singleton_perm (h_mem s p h_sel)
    · have h0 : 0 < b.remaining - 1 := by omega
      simp [h0]

/-- **FCFS conserves jobs**: it is the state-select policy `fcfsStateSelect`, which only
dispatches the head of the queue. -/
theorem stepFCFS_conservesJobs : ConservesJobs stepFCFS :=
  stepNonPreemptiveStateSelect_conservesJobs fcfsStateSelect_drawsFromReadyQueue

/-! ## Runs that neither invent nor lose jobs -/

/-- The jobs in the system: waiting, or on the CPU. -/
def inSystem (s : SchedState) : List AperiodicProcess := s.ready ++ s.running.toList

/-- A run **conserves jobs at every step** if none of its steps invents or loses a job.  After
step 0 the jobs in the system (`inSystem`) are the arrivals of time 0.  After step `t + 1` they
are the jobs waiting after step `t`, the arrivals of time `t + 1`, and the job on the CPU after
step `t`, ticked, kept exactly when that tick left it work.  As with `ConservesJobs`, a step may
reorder the queue and swap the job on the CPU, but it adds and loses nothing.

This is `ConservesJobs` asked of a run instead of a step function
(`runSteps_conservesJobsAtEveryStep`), and it is all the bridge to schedules needs
(`ConservesJobsAtEveryStep.runWait_eq_schedWait`).  Since it only looks at the
`SchedState` after each step, it also covers schedulers that carry extra state from step to
step and so are not a `SchedState → SchedState`: Round Robin's slice counter
(`runRR_conservesJobsAtEveryStep`), and in the same way the queue levels of a multilevel
feedback queue or the counters of an aging scheme, which are not formalised here.  The extra
state may record levels or counters, but every waiting job must sit in `ready` (`runWait`
counts only `ready`); an MLFQ whose queues live in the extra state would have to keep `ready`
as their concatenation. -/
def ConservesJobsAtEveryStep (arrival_stream : ℕ → List AperiodicProcess)
    (run : ℕ → SchedState) : Prop :=
  inSystem (run 0) ~ arrival_stream 0 ∧
    ∀ t, inSystem (run (t + 1)) ~
      ((run t).ready ++ arrival_stream (t + 1)) ++
        ((run t).running.toList.map fun b => { b with remaining := b.remaining - 1 }).filter
          fun b => 0 < b.remaining

/-- **The run of a job-conserving step conserves jobs at every step**, on every stream. -/
theorem runSteps_conservesJobsAtEveryStep {step : SchedState → SchedState}
    (h_step : ConservesJobs step) (arrival_stream : ℕ → List AperiodicProcess) :
    ConservesJobsAtEveryStep arrival_stream (runSteps arrival_stream step) := by
  refine ⟨?_, fun t => h_step _⟩
  simpa [inSystem, runSteps] using h_step { SchedStateMethods.init with ready := arrival_stream 0 }

/-- **A Round Robin step conserves jobs**, whatever the quantum and the slice counter: on the
`SchedState` inside its `RRState`, for each fixed `ticksUsed`, `stepRR` is a job-conserving
step.  (`stepRR` itself is not a `SchedState → SchedState`, since its choice depends on
`ticksUsed`.) -/
theorem stepRR_conservesJobs (quantum ticksUsed : ℕ) :
    ConservesJobs fun s => (stepRR quantum { sched := s, ticksUsed := ticksUsed }).sched := by
  intro s
  unfold stepRR
  rcases hr : s.running with _ | p
  · rcases hq : s.ready with _ | ⟨nx, ps⟩ <;> simp [hr, hq]
  · by_cases h_done : p.remaining ≤ 1
    · rcases hq : s.ready with _ | ⟨nx, ps⟩ <;> simp [hr, hq, h_done]
    · have h0 : 0 < p.remaining - 1 := by omega
      by_cases h_slice : ticksUsed ≥ quantum - 1
      · rcases hq : s.ready with _ | ⟨nx, ps⟩
        · simp [hr, hq, h_done, h0, h_slice]
        · simp [hr, hq, h_done, h0, h_slice]
          have := List.perm_append_singleton nx (ps ++ [{ p with remaining := p.remaining - 1 }])
          rwa [List.append_assoc, List.singleton_append] at this
      · simp [hr, h_done, h0, h_slice]

/-- **Every Round Robin run conserves jobs at every step**, for every quantum (quantum 0
behaves as 1) and on every stream. -/
theorem runRR_conservesJobsAtEveryStep (quantum : ℕ)
    (arrival_stream : ℕ → List AperiodicProcess) :
    ConservesJobsAtEveryStep arrival_stream (runRR quantum arrival_stream) := by
  refine ⟨?_, fun t =>
    stepRR_conservesJobs quantum (runStepsRR quantum arrival_stream t).ticksUsed _⟩
  simpa [inSystem, runStepsRR] using
    stepRR_conservesJobs quantum 0 { SchedStateMethods.init with ready := arrival_stream 0 }

/-! ## Jobs as a schedule leaves them -/

/-- The jobs released by time `t` that `σ` has not finished before step `t`. -/
def unfinished (arrival_stream : ℕ → List AperiodicProcess) (σ : Schedule) (t : ℕ) :
    List AperiodicProcess :=
  (arrivedBy arrival_stream t).filter fun p => ticksBefore σ p.id t < p.burst

/-- On a well-formed stream, two jobs released by time `t` with the same id are
the same job. -/
theorem arrivedBy_id_inj {arrival_stream : ℕ → List AperiodicProcess}
    (h_wf : WellFormedStream arrival_stream) {t : ℕ} {p q : AperiodicProcess}
    (hp : p ∈ arrivedBy arrival_stream t) (hq : q ∈ arrivedBy arrival_stream t)
    (h_id : p.id = q.id) : p = q := by
  obtain ⟨t1, -, hp⟩ := mem_arrivedBy.mp hp
  obtain ⟨t2, -, hq⟩ := mem_arrivedBy.mp hq
  exact (h_wf.unique p q t1 t2 hp hq h_id).2

/-- Job `p` as it stands after step `t` of `σ`: its burst less the ticks it has had. -/
def jobAt (σ : Schedule) (t : ℕ) (p : AperiodicProcess) : AperiodicProcess :=
  { p with remaining := p.burst - ticksBefore σ p.id t }

/-- A fresh job, as it stands before its first tick, is itself. -/
theorem jobAt_fresh {σ : Schedule} {t : ℕ} {p : AperiodicProcess}
    (h_fresh : p.remaining = p.burst) (h_zero : ticksBefore σ p.id t = 0) : jobAt σ t p = p := by
  cases p
  simp_all [jobAt]

/-! ## The run invariant -/

section RunInvariant

variable {arrival_stream : ℕ → List AperiodicProcess}

/-- **The run invariant.** After every step of a run that conserves jobs at every step, the
jobs in the system are exactly the jobs its schedule has released and not finished, each with
its burst less the ticks the schedule gave it. -/
theorem ConservesJobsAtEveryStep.inSystem_perm {run : ℕ → SchedState}
    (h_run : ConservesJobsAtEveryStep arrival_stream run)
    (h_wf : WellFormedStream arrival_stream) (t : ℕ) :
    inSystem (run t) ~
      (unfinished arrival_stream (scheduleOfRun run) t).map (jobAt (scheduleOfRun run) t) := by
  set σ := scheduleOfRun run with hσ
  induction t using Nat.strong_induction_on with
  | _ t ih =>
  -- a job on the CPU after an earlier step was released by then
  have h_src : ∀ t' < t, ∀ i, σ t' = some i → ∃ q ∈ arrivedBy arrival_stream t', q.id = i := by
    intro t' ht' i hi
    obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp hi
    have hb' : b ∈ inSystem (run t') := by simp [inSystem, hb]
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp ((ih t' ht').subset hb')
    exact ⟨q, List.mem_of_mem_filter hq, rfl⟩
  -- so a job released at time `t` has had no ticks before step `t`
  have h_new : ∀ p ∈ arrival_stream t, ticksBefore σ p.id t = 0 := by
    intro p hp
    refine ticksBefore_eq_zero fun t' ht' h_eq => ?_
    obtain ⟨q, hq, h_id⟩ := h_src t' ht' _ h_eq
    obtain ⟨t'', ht'', hq⟩ := mem_arrivedBy.mp hq
    have := (h_wf.unique q p t'' t hq hp h_id).1
    omega
  have h_fresh : ∀ p ∈ arrival_stream t, p.burst - ticksBefore σ p.id t = p.burst ∧
      jobAt σ t p = p := fun p hp =>
    ⟨by rw [h_new p hp]; rfl, jobAt_fresh (h_wf.fresh p t hp) (h_new p hp)⟩
  have h_arr : ((arrival_stream t).filter fun p => ticksBefore σ p.id t < p.burst).map
      (jobAt σ t) = arrival_stream t := by
    rw [List.filter_eq_self.mpr fun p hp => by simp [h_new p hp, p.burst_exceed_zero]]
    exact (List.map_congr_left fun p hp => (h_fresh p hp).2).trans (List.map_id _)
  cases t with
  | zero =>
    unfold unfinished
    rw [arrivedBy_zero, h_arr]
    exact h_run.1
  | succ t =>
    set S := run t with hS
    refine (h_run.2 t).trans ?_
    have ih_t := ih t (by omega)
    rw [← hS] at ih_t
    unfold unfinished
    rw [arrivedBy_succ, List.filter_append, List.map_append, h_arr]
    -- the jobs released earlier: only the one on the CPU has changed
    suffices h : S.ready ++
        (S.running.toList.map fun b => { b with remaining := b.remaining - 1 }).filter
          (fun b => 0 < b.remaining) ~ ((arrivedBy arrival_stream t).filter
          fun p => ticksBefore σ p.id (t + 1) < p.burst).map (jobAt σ (t + 1)) by
      rw [List.append_assoc]
      exact (List.Perm.append_left _ List.perm_append_comm).trans
        (by rw [← List.append_assoc]; exact h.append_right _)
    rcases hr : S.running with _ | b
    · -- an idle CPU: nobody was ticked
      have hσt : σ t = none := by simp [hσ, scheduleOfRun, ← hS, hr]
      have h_same : ∀ p : AperiodicProcess, ticksBefore σ p.id (t + 1) = ticksBefore σ p.id t :=
        fun p => ticksBefore_succ_of_ne (by simp [hσt])
      have hJ : jobAt σ (t + 1) = jobAt σ t := funext fun p => by simp [jobAt, h_same]
      simp only [h_same, hJ, Option.toList_none, List.map_nil, List.filter_nil, List.append_nil]
      simpa [inSystem, hr, unfinished] using ih_t
    · -- `b` was on the CPU: it is some released job `q`, which receives the tick
      have hσt : σ t = some b.id := by simp [hσ, scheduleOfRun, ← hS, hr]
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp
        (ih_t.subset (show b ∈ inSystem S by simp [inSystem, hr]))
      have hqL := List.mem_of_mem_filter hq
      have hq_lt : ticksBefore σ q.id t < q.burst := by simpa using (List.mem_filter.mp hq).2
      have h_tick : ticksBefore σ q.id (t + 1) = ticksBefore σ q.id t + 1 := by
        simp [ticksBefore_succ, hσt, jobAt]
      obtain ⟨rest, h_old, h_upd⟩ := filter_map_update (h_wf.arrivedBy_nodup t) hqL
        (fun p => decide (ticksBefore σ p.id t < p.burst))
        (fun p => decide (ticksBefore σ p.id (t + 1) < p.burst)) (jobAt σ t) (jobAt σ (t + 1))
        (fun p hp h_ne => by
          have h_id : p.id ≠ q.id := fun h => h_ne (arrivedBy_id_inj h_wf hp hqL h)
          have h_same : ticksBefore σ p.id (t + 1) = ticksBefore σ p.id t :=
            ticksBefore_succ_of_ne (by simp [hσt, jobAt, Ne.symm h_id])
          exact ⟨by simp [h_same], by simp [jobAt, h_same]⟩)
      refine List.Perm.trans ?_ h_upd.symm
      simp only [hq_lt, decide_true, ↓reduceIte, List.singleton_append] at h_old
      have h_ready : S.ready ~ rest := by
        have := (ih_t.trans h_old)
        simp only [inSystem, hr, Option.toList_some] at this
        exact ((List.perm_append_singleton _ _).symm.trans this).cons_inv
      have h_tf : ([jobAt σ t q].map fun b => { b with remaining := b.remaining - 1 }).filter
          (fun b => 0 < b.remaining) =
          if decide (ticksBefore σ q.id (t + 1) < q.burst) then [jobAt σ (t + 1) q] else [] := by
        simp only [List.map_cons, List.map_nil, List.filter_cons, List.filter_nil, jobAt, h_tick]
        by_cases h : ticksBefore σ q.id t + 1 < q.burst
        · simp only [show 0 < q.burst - ticksBefore σ q.id t - 1 by omega, decide_true,
            ↓reduceIte, h]
          congr 2
        · simp only [show ¬ 0 < q.burst - ticksBefore σ q.id t - 1 by omega, decide_false,
            Bool.false_eq_true, ↓reduceIte, h]
      simp only [Option.toList_some]
      rw [h_tf]
      exact List.perm_append_comm.trans (h_ready.append_left _)

/-- **No two jobs in the system share an id.** After every step of a run that conserves
jobs at every step, on a well-formed stream, the jobs waiting or on the CPU have distinct
ids: they are released jobs (`inSystem_perm`), and no id is released twice. -/
theorem ConservesJobsAtEveryStep.inSystem_ids_nodup {run : ℕ → SchedState}
    (h_run : ConservesJobsAtEveryStep arrival_stream run)
    (h_wf : WellFormedStream arrival_stream) (t : ℕ) :
    ((inSystem (run t)).map (·.id)).Nodup := by
  rw [((h_run.inSystem_perm h_wf t).map _).nodup_iff, List.map_map]
  exact (List.filter_sublist.map _).nodup (h_wf.ids_nodup t)

end RunInvariant

/-! ## Telling the jobs ahead of a job apart from it -/

/-- In a state whose jobs in the system have distinct ids, with job `x` on the CPU and job
`p` queued behind `pre`, the jobs `x`, `p` and those of `pre` have distinct ids. -/
theorem ids_nodup_of_running_of_ready_eq {s : SchedState}
    (h_nodup : ((inSystem s).map (·.id)).Nodup) {x p : AperiodicProcess}
    {pre suf : List AperiodicProcess} (h_run : s.running = some x)
    (h_ready : s.ready = pre ++ p :: suf) : ((x :: p :: pre).map (·.id)).Nodup := by
  simp only [inSystem, h_ready, h_run, Option.toList_some] at h_nodup
  have h_sub : List.Sublist (pre ++ [p] ++ [x]) (pre ++ p :: suf ++ [x]) :=
    ((List.singleton_sublist.mpr (List.mem_cons_self ..)).append_left pre).append_right _
  have h_perm : List.Perm (pre ++ [p] ++ [x]) (x :: p :: pre) :=
    List.perm_append_comm.trans ((List.perm_append_singleton p pre).cons x)
  exact (h_perm.map _).nodup_iff.mp ((h_sub.map _).nodup h_nodup)

/-- In a state whose jobs in the system have distinct ids, with job `x` on the CPU and job
`p` queued behind `pre`, no job ahead of `p` has `p`'s id. -/
theorem ids_ahead_ne_of_running_of_ready_eq {s : SchedState}
    (h_nodup : ((inSystem s).map (·.id)).Nodup) {x p : AperiodicProcess}
    {pre suf : List AperiodicProcess} (h_run : s.running = some x)
    (h_ready : s.ready = pre ++ p :: suf) : x.id ≠ p.id ∧ ∀ q ∈ pre, q.id ≠ p.id := by
  have h := ids_nodup_of_running_of_ready_eq h_nodup h_run h_ready
  simp only [List.map_cons, List.nodup_cons, List.mem_cons, List.mem_map, not_or,
    not_exists, not_and] at h
  exact ⟨h.1.1, fun q hq h_eq => h.2.1 q hq h_eq⟩

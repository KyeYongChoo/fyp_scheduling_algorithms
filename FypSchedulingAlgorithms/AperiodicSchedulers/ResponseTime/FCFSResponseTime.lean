/-
Copyright (c) 2026 Choo Kye Yong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Choo Kye Yong
-/
import FypSchedulingAlgorithms.AperiodicSchedulers.ResponseTime.RRResponseTime
import FypSchedulingAlgorithms.AperiodicSchedulers.NonPreemptiveLemmas
import FypSchedulingAlgorithms.AperiodicSchedulers.Starvation.FCFSStarvationFree

/-! # FCFS response time, and RR with a large quantum

On a batch released at time 0, FCFS runs the jobs to completion in queue order, so job `i`
is first dispatched once every job ahead of it has run its whole burst, at step

  `sumOfBurstsAhead l i = Σ_{j < i} burst j`

(`fcfs_allArrivalsAtZero_isFirstDispatchAt`).

Round Robin's first round serves the same jobs in the same order, each for one slice
`min quantum burst` (`RRResponseTime`).  Once the quantum covers every burst, every slice is
a whole burst, and RR first dispatches every job of the batch exactly when FCFS does
(`rr_allArrivalsAtZero_isFirstDispatchAt_iff_fcfs_of_large_quantum`).  With a smaller
quantum RR's first dispatch step is no later (`rr_allArrivalsAtZero_firstDispatch_mono`).

That holds on any stream: once every job's work fits in a quantum, RR never preempts, so
its run *is* the FCFS run (`runRR_eq_runSteps_stepFCFS_of_remaining_le_quantum`; on a
well-formed stream, a quantum that covers every burst:
`runRR_eq_runSteps_stepFCFS_of_large_quantum`), and the two first dispatch every job at the
same step (`rr_isFirstDispatchAt_iff_fcfs_of_large_quantum`,
`rr_hasResponseTime_iff_fcfs_of_large_quantum`).  The batch theorem is its special case.

On any well-formed stream every job has a response time under FCFS
(`fcfs_exists_arrival_le_isFirstDispatchAt`, `fcfs_exists_hasResponseTime`): FCFS is
starvation-free, so the job reaches the CPU, and it never runs before it arrives
(`fcfs_arrival_le_of_runSchedule_eq_some`).
-/

namespace ResponseTime

open NonPreemptive

/-- The sum of the bursts of the jobs ahead of index `i` of a batch: FCFS runs each of them
to completion before job `i`, so this is the step at which job `i` is first dispatched
(`fcfs_allArrivalsAtZero_isFirstDispatchAt`). -/
def sumOfBurstsAhead (l : List AperiodicProcess) (i : ℕ) : ℕ :=
  ((l.take i).map (·.burst)).sum

/-- One more job ahead, one more burst. -/
theorem sumOfBurstsAhead_succ (l : List AperiodicProcess) {i : ℕ} (hi : i < l.length) :
    sumOfBurstsAhead l (i + 1) = sumOfBurstsAhead l i + l[i].burst := by
  rw [sumOfBurstsAhead, sumOfBurstsAhead, List.take_add_one, List.getElem?_eq_getElem hi,
    Option.toList_some, List.map_append, List.sum_append, List.map_singleton,
    List.sum_singleton]

/-! ## FCFS on a batch, job by job -/

/-- FCFS on batch `l` at the `k`-th tick of job `i`: job `i` is on the CPU with `k` ticks
done, and the jobs after it wait in order. -/
def RunningIthProcessAndReadyFollowingProcess (l : List AperiodicProcess) (i : ℕ)
    (hi : i < l.length) (k : ℕ) (s : SchedState) : Prop :=
  s.running = some { l[i] with remaining := l[i].burst - k } ∧ s.ready = l.drop (i + 1)

/-- Step 0: FCFS dispatches the first job of the batch. -/
theorem fcfs_allArrivalsAtZero_start (l : List AperiodicProcess)
    (h_fresh : ∀ p ∈ l, p.remaining = p.burst) (hl : 0 < l.length) :
    RunningIthProcessAndReadyFollowingProcess l 0 hl 0
      (runSteps (allArrivalsAtZeroStream l) stepFCFS 0) := by
  cases l with
  | nil => simp at hl
  | cons p rest =>
    obtain ⟨h_run, h_ready⟩ := stepNonPreemptive_dispatch selectFCFS
      { SchedStateMethods.init with ready := p :: rest } (q := p) rfl rfl
    refine ⟨?_, ?_⟩
    · rw [show runSteps (allArrivalsAtZeroStream (p :: rest)) stepFCFS 0 =
          stepNonPreemptive selectFCFS { SchedStateMethods.init with ready := p :: rest }
          from rfl, h_run, List.getElem_cons_zero,
        with_remaining_burst (h_fresh p (List.mem_cons_self ..))]
    · rw [show runSteps (allArrivalsAtZeroStream (p :: rest)) stepFCFS 0 =
          stepNonPreemptive selectFCFS { SchedStateMethods.init with ready := p :: rest }
          from rfl, h_ready]
      simp

/-- Before its last tick, FCFS ticks the running job and leaves the queue alone. -/
theorem fcfs_allArrivalsAtZero_tick (l : List AperiodicProcess) (i : ℕ) (hi : i < l.length)
    (k : ℕ) (s : SchedState) (h : RunningIthProcessAndReadyFollowingProcess l i hi k s)
    (hk : k + 1 < l[i].burst) :
    RunningIthProcessAndReadyFollowingProcess l i hi (k + 1) (stepFCFS s) := by
  obtain ⟨h_run, h_ready⟩ := h
  obtain ⟨h1, h2⟩ := stepNonPreemptive_tick selectFCFS s h_run (by simp; omega)
  refine ⟨?_, by rw [stepFCFS, h2, h_ready]⟩
  rw [stepFCFS, h1]
  simp [Nat.sub_sub]

/-- On job `i`'s last tick, FCFS completes it and dispatches job `i + 1`. -/
theorem fcfs_allArrivalsAtZero_next (l : List AperiodicProcess)
    (h_fresh : ∀ p ∈ l, p.remaining = p.burst) (i : ℕ) (hi : i < l.length)
    (hi1 : i + 1 < l.length) (s : SchedState)
    (h : RunningIthProcessAndReadyFollowingProcess l i hi (l[i].burst - 1) s) :
    RunningIthProcessAndReadyFollowingProcess l (i + 1) hi1 0 (stepFCFS s) := by
  obtain ⟨h_run, h_ready⟩ := h
  rw [List.drop_eq_getElem_cons hi1] at h_ready
  have h_pos := l[i].burst_exceed_zero
  obtain ⟨h1, h2⟩ := stepNonPreemptive_complete_dispatch selectFCFS s (q := l[i + 1]) h_run
    (by simp; omega) (by rw [h_ready]; rfl)
  refine ⟨?_, ?_⟩
  · rw [stepFCFS, h1, with_remaining_burst (h_fresh _ (List.getElem_mem hi1))]
  · rw [stepFCFS, h2, h_ready, List.erase_cons_head]

/-- **FCFS on a batch.** At step `sumOfBurstsAhead l i + k`, for `k` within job `i`'s burst,
FCFS is `k` ticks into job `i`. -/
theorem fcfs_allArrivalsAtZero_at (l : List AperiodicProcess)
    (h_fresh : ∀ p ∈ l, p.remaining = p.burst) :
    ∀ (i : ℕ) (hi : i < l.length) (k : ℕ), k < l[i].burst →
      RunningIthProcessAndReadyFollowingProcess l i hi k
        (runSteps (allArrivalsAtZeroStream l) stepFCFS (sumOfBurstsAhead l i + k)) := by
  intro i
  induction i with
  | zero =>
    intro hi k
    induction k with
    | zero =>
      intro _
      rw [show sumOfBurstsAhead l 0 + 0 = 0 by simp [sumOfBurstsAhead]]
      exact fcfs_allArrivalsAtZero_start l h_fresh hi
    | succ k ih =>
      intro hk
      rw [← Nat.add_assoc, runSteps_succ_of_nil stepFCFS _ _ rfl]
      exact fcfs_allArrivalsAtZero_tick l 0 hi k _ (ih (by omega)) hk
  | succ i ih =>
    intro hi k
    have hi' : i < l.length := by omega
    induction k with
    | zero =>
      intro _
      have h_pos := l[i].burst_exceed_zero
      have h_step : sumOfBurstsAhead l (i + 1) + 0 =
          sumOfBurstsAhead l i + (l[i].burst - 1) + 1 := by
        rw [sumOfBurstsAhead_succ l hi']
        omega
      rw [h_step, runSteps_succ_of_nil stepFCFS _ _ rfl]
      exact fcfs_allArrivalsAtZero_next l h_fresh i hi' hi _ (ih hi' _ (by omega))
    | succ k ihk =>
      intro hk
      rw [← Nat.add_assoc, runSteps_succ_of_nil stepFCFS _ _ rfl]
      exact fcfs_allArrivalsAtZero_tick l (i + 1) hi k _ (ihk (by omega)) hk

/-- Every step before `sumOfBurstsAhead l i` falls inside the burst of some earlier job. -/
theorem sumOfBurstsAhead_decompose (l : List AperiodicProcess) :
    ∀ (i : ℕ) (hi : i ≤ l.length), ∀ t, t < sumOfBurstsAhead l i →
      ∃ j, ∃ hj : j < i, ∃ k < (l[j]'(by omega)).burst, t = sumOfBurstsAhead l j + k := by
  intro i
  induction i with
  | zero => intro _ t ht; simp [sumOfBurstsAhead] at ht
  | succ i ih =>
    intro hi t ht
    rw [sumOfBurstsAhead_succ l (by omega)] at ht
    by_cases h : t < sumOfBurstsAhead l i
    · obtain ⟨j, hj, k, hk, rfl⟩ := ih (by omega) t h
      exact ⟨j, by omega, k, hk, rfl⟩
    · exact ⟨i, by omega, t - sumOfBurstsAhead l i, by omega, by omega⟩

/-! ## Response time -/

/-- **FCFS's first dispatch on a batch.** FCFS on a batch first puts job `i` on the CPU at
step `sumOfBurstsAhead l i`: after every job ahead of it has run its whole burst. -/
theorem fcfs_allArrivalsAtZero_isFirstDispatchAt {l : List AperiodicProcess}
    (h_atZero : AllArrivalsAtZero l) (i : ℕ) (hi : i < l.length) :
    IsFirstDispatchAt (runSchedule stepFCFS (allArrivalsAtZeroStream l)) l[i].id
      (sumOfBurstsAhead l i) := by
  have h_fresh : ∀ p ∈ l, p.remaining = p.burst := fun p hp => (h_atZero.1 p hp).2
  refine ⟨?_, fun t ht => ?_⟩
  · have h := (fcfs_allArrivalsAtZero_at l h_fresh i hi 0 l[i].burst_exceed_zero).1
    rw [Nat.add_zero, with_remaining_burst (h_fresh _ (List.getElem_mem hi))] at h
    simp [runSchedule, scheduleOfRun, h]
  · obtain ⟨j, hj, k, hk, rfl⟩ := sumOfBurstsAhead_decompose l i (Nat.le_of_lt hi) t ht
    simp only [runSchedule, scheduleOfRun,
      (fcfs_allArrivalsAtZero_at l h_fresh j (by omega) k hk).1, Option.map_some]
    intro h_id
    have := h_atZero.getElem_id_inj (i := j) (by omega) hi (by simpa using h_id)
    omega

/-- **FCFS's response time on a batch** is `sumOfBurstsAhead l i`. -/
theorem fcfs_allArrivalsAtZero_hasResponseTime {l : List AperiodicProcess}
    (h_atZero : AllArrivalsAtZero l) (i : ℕ) (hi : i < l.length) :
    HasResponseTime (runSchedule stepFCFS (allArrivalsAtZeroStream l)) l[i]
      (sumOfBurstsAhead l i) :=
  (hasResponseTime_iff_of_arrival_eq_zero _ (h_atZero.1 _ (List.getElem_mem hi)).1 _).mpr
    (fcfs_allArrivalsAtZero_isFirstDispatchAt h_atZero i hi)

/-! ## Every job has a response time, on any well-formed stream -/

/-- **FCFS never runs a job before its arrival.** On a well-formed stream, whenever FCFS's
schedule puts job `p` of the stream on the CPU, it is no earlier than `p.arrival`: the job on
the CPU was released by then (`system_provenance`), and on a well-formed stream the job
released with `p`'s id is `p`, released at `p.arrival`. -/
theorem fcfs_arrival_le_of_runSchedule_eq_some {arrival_stream : ℕ → List AperiodicProcess}
    (h_wf : WellFormedStream arrival_stream) {p : AperiodicProcess} {a : ℕ}
    (hp : p ∈ arrival_stream a) {t : ℕ}
    (h : runSchedule stepFCFS arrival_stream t = some p.id) : p.arrival ≤ t := by
  obtain ⟨q, h_run, h_id⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨s, hs, q₀, hq₀, h_id₀⟩ :=
    (FCFSStarvation.system_provenance arrival_stream t).2.1 q h_run
  rw [h_wf.arrival_eq_of_id_eq hp hq₀ (h_id₀.trans h_id)]
  exact hs

/-- **Under FCFS every job is first dispatched, no earlier than its arrival.** On a
well-formed stream, FCFS first puts each job `p` of the stream on the CPU after some step
`t ≥ p.arrival`.  The job reaches the CPU because FCFS is starvation-free
(`arrived_is_ready_or_running`, `ready_eventually_runs`); it cannot get there before it
arrives (`fcfs_arrival_le_of_runSchedule_eq_some`). -/
theorem fcfs_exists_arrival_le_isFirstDispatchAt {arrival_stream : ℕ → List AperiodicProcess}
    (h_wf : WellFormedStream arrival_stream) {p : AperiodicProcess} {a : ℕ}
    (hp : p ∈ arrival_stream a) :
    ∃ t, p.arrival ≤ t ∧ IsFirstDispatchAt (runSchedule stepFCFS arrival_stream) p.id t := by
  obtain ⟨t, h_run⟩ : ∃ t, (runSteps arrival_stream stepFCFS t).running = some p := by
    rcases FCFSStarvation.arrived_is_ready_or_running arrival_stream a p hp h_wf with
      ⟨pre, suf, h_split, h_notin⟩ | h_run
    · obtain ⟨k, h_k⟩ :=
        FCFSStarvation.ready_eventually_runs arrival_stream p h_wf a pre suf h_split h_notin
      exact ⟨a + k, h_k⟩
    · exact ⟨a, h_run⟩
  exact exists_arrival_le_isFirstDispatchAt_of_eq_some (t := t)
    (by simp [runSchedule, scheduleOfRun, h_run])
    fun _ h' => fcfs_arrival_le_of_runSchedule_eq_some h_wf hp h'

/-- **Under FCFS every job has a response time**, on every well-formed stream. -/
theorem fcfs_exists_hasResponseTime {arrival_stream : ℕ → List AperiodicProcess}
    (h_wf : WellFormedStream arrival_stream) {p : AperiodicProcess} {a : ℕ}
    (hp : p ∈ arrival_stream a) :
    ∃ r, HasResponseTime (runSchedule stepFCFS arrival_stream) p r :=
  (exists_hasResponseTime_iff_exists_arrival_le_isFirstDispatchAt _ p).mpr
    (fcfs_exists_arrival_le_isFirstDispatchAt h_wf hp)

/-! ## Round Robin with a large quantum -/

/-- **RR that never preempts steps like FCFS.** When the remaining work fits in the slice
(`RemainingWorkFitsInSlice`), the running job finishes before its quantum expires, so one RR
step does to the `SchedState` exactly what one FCFS step does: tick the running job, retire
it if done, and dispatch the head of the queue into a free CPU. -/
theorem stepRR_sched_eq_stepFCFS_of_remainingWorkFitsInSlice {quantum : ℕ} {rs : RRState}
    (h : RemainingWorkFitsInSlice quantum rs) :
    (stepRR quantum rs).sched = stepFCFS rs.sched := by
  rcases h_r : rs.sched.running with _ | p
  · rcases h_q : rs.sched.ready with _ | ⟨nx, ps⟩ <;>
      simp [stepRR, stepFCFS, stepNonPreemptive, selectFCFS, h_r, h_q]
  · have hp := h.2 p h_r
    by_cases h_done : p.remaining ≤ 1
    · have h_zero : p.remaining - 1 = 0 := by omega
      rcases h_q : rs.sched.ready with _ | ⟨nx, ps⟩ <;>
        simp [stepRR, stepFCFS, stepNonPreemptive, selectFCFS, Process.tick, h_r, h_q, h_done,
          h_zero]
    · have h_slice : ¬ rs.ticksUsed ≥ quantum - 1 := by omega
      have h_left : ¬ p.remaining - 1 = 0 := by omega
      simp [stepRR, stepFCFS, stepNonPreemptive, Process.tick, h_r, h_done, h_slice, h_left]

/-- **RR with a large quantum is FCFS.** If every job arrives with at most `quantum` ticks of
work, Round Robin never preempts (`runStepsRR_remainingWorkFitsInSlice`), so its run is the
FCFS run, state for state.  No well-formedness is needed. -/
theorem runRR_eq_runSteps_stepFCFS_of_remaining_le_quantum {quantum : ℕ}
    {arrival_stream : ℕ → List AperiodicProcess}
    (h_large : ∀ t, ∀ p ∈ arrival_stream t, p.remaining ≤ quantum) (t : ℕ) :
    runRR quantum arrival_stream t = runSteps arrival_stream stepFCFS t := by
  rw [runRR_apply]
  induction t with
  | zero =>
    exact stepRR_sched_eq_stepFCFS_of_remainingWorkFitsInSlice ⟨h_large 0, by simp⟩
  | succ n ih =>
    rw [runSteps, ← ih]
    exact stepRR_sched_eq_stepFCFS_of_remainingWorkFitsInSlice
      ((runStepsRR_remainingWorkFitsInSlice h_large n).append_ready (h_large (n + 1)))

/-- **RR with a large quantum is FCFS, on a well-formed stream.** If the quantum covers the
burst of every job of a well-formed stream, Round Robin's run is the FCFS run: jobs arrive
untouched, so their work is their burst. -/
theorem runRR_eq_runSteps_stepFCFS_of_large_quantum {quantum : ℕ}
    {arrival_stream : ℕ → List AperiodicProcess} (h_wf : WellFormedStream arrival_stream)
    (h_large : ∀ t, ∀ p ∈ arrival_stream t, p.burst ≤ quantum) (t : ℕ) :
    runRR quantum arrival_stream t = runSteps arrival_stream stepFCFS t :=
  runRR_eq_runSteps_stepFCFS_of_remaining_le_quantum
    (fun t' p hp => (h_wf.fresh p t' hp).trans_le (h_large t' p hp)) t

/-- With a large quantum, Round Robin follows the FCFS schedule. -/
theorem scheduleOfRun_runRR_eq_runSchedule_stepFCFS_of_large_quantum {quantum : ℕ}
    {arrival_stream : ℕ → List AperiodicProcess} (h_wf : WellFormedStream arrival_stream)
    (h_large : ∀ t, ∀ p ∈ arrival_stream t, p.burst ≤ quantum) :
    scheduleOfRun (runRR quantum arrival_stream) = runSchedule stepFCFS arrival_stream := by
  funext t
  simp only [runSchedule, scheduleOfRun,
    runRR_eq_runSteps_stepFCFS_of_large_quantum h_wf h_large t]

/-- **RR with a large quantum first dispatches like FCFS.** On a well-formed stream whose
bursts the quantum covers, Round Robin first puts job `i` on the CPU after step `t` exactly
when FCFS does. -/
theorem rr_isFirstDispatchAt_iff_fcfs_of_large_quantum {quantum : ℕ}
    {arrival_stream : ℕ → List AperiodicProcess} (h_wf : WellFormedStream arrival_stream)
    (h_large : ∀ t, ∀ p ∈ arrival_stream t, p.burst ≤ quantum) (i t : ℕ) :
    IsFirstDispatchAt (scheduleOfRun (runRR quantum arrival_stream)) i t ↔
      IsFirstDispatchAt (runSchedule stepFCFS arrival_stream) i t := by
  rw [scheduleOfRun_runRR_eq_runSchedule_stepFCFS_of_large_quantum h_wf h_large]

/-- **RR with a large quantum has FCFS's response times**, on a well-formed stream whose
bursts the quantum covers. -/
theorem rr_hasResponseTime_iff_fcfs_of_large_quantum {quantum : ℕ}
    {arrival_stream : ℕ → List AperiodicProcess} (h_wf : WellFormedStream arrival_stream)
    (h_large : ∀ t, ∀ p ∈ arrival_stream t, p.burst ≤ quantum) (p : AperiodicProcess)
    (r : ℕ) :
    HasResponseTime (scheduleOfRun (runRR quantum arrival_stream)) p r ↔
      HasResponseTime (runSchedule stepFCFS arrival_stream) p r :=
  rr_isFirstDispatchAt_iff_fcfs_of_large_quantum h_wf h_large p.id (p.arrival + r)

/-- **RR with a large quantum first dispatches like FCFS, on a batch.** Once the quantum
covers every burst of a batch, Round Robin first puts job `i` on the CPU at step `t` exactly
when FCFS does.  The batch case of `rr_isFirstDispatchAt_iff_fcfs_of_large_quantum`; by the
batch formulas the common step is `sumOfFirstSlicesAhead quantum l i = sumOfBurstsAhead l i`
(`sumOfFirstSlicesAhead_of_large_quantum`). -/
theorem rr_allArrivalsAtZero_isFirstDispatchAt_iff_fcfs_of_large_quantum {quantum : ℕ}
    {l : List AperiodicProcess} (h_atZero : AllArrivalsAtZero l)
    (h_large : ∀ p ∈ l, p.burst ≤ quantum) (i : ℕ) (hi : i < l.length) (t : ℕ) :
    IsFirstDispatchAt (scheduleOfRun (runRR quantum (allArrivalsAtZeroStream l))) l[i].id t ↔
      IsFirstDispatchAt (runSchedule stepFCFS (allArrivalsAtZeroStream l)) l[i].id t :=
  rr_isFirstDispatchAt_iff_fcfs_of_large_quantum (allArrivalsAtZeroStream_wf h_atZero)
    (fun _ p hp => h_large p (mem_allArrivalsAtZeroStream hp).2) l[i].id t

end ResponseTime

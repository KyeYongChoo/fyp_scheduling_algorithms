/-
Copyright (c) 2026 Choo Kye Yong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Choo Kye Yong
-/
import FypSchedulingAlgorithms.AperiodicSchedulers.ResponseTime.RRResponseTime
import FypSchedulingAlgorithms.AperiodicSchedulers.NonPreemptiveLemmas
import FypSchedulingAlgorithms.AperiodicSchedulers.Starvation.FCFSStarvationFree
import FypSchedulingAlgorithms.AperiodicSchedulers.ConvoyEffect.Optimality.Schedules
import FypSchedulingAlgorithms.RunStepsLemmas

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

Beyond batches: on any stream on which every job arrives with at most `quantum` ticks of
work, RR never preempts, so its run *is* the FCFS run
(`runRR_eq_runSteps_stepFCFS_of_remaining_le_quantum`; on a well-formed stream, a quantum
that covers every burst: `runRR_eq_runSteps_stepFCFS_of_large_quantum`).  So on a
well-formed stream whose bursts the quantum covers, the two first dispatch every job at the
same step (`rr_isFirstDispatchAt_iff_fcfs_of_large_quantum`,
`rr_hasResponseTime_iff_fcfs_of_large_quantum`).  The batch theorem is its special case.

On any well-formed stream every job has a response time under FCFS
(`fcfs_exists_arrival_le_isFirstDispatchAt`, `fcfs_exists_hasResponseTime`): FCFS is
starvation-free, so the job reaches the CPU, and it never runs before it arrives
(`fcfs_arrival_le_of_runSchedule_eq_some`).

The batch formula generalises: FCFS serves the queue in order and nothing that arrives later
gets ahead.  So job `p`, released at time `a`, is first dispatched after step

  `a + remainingWorkAhead s p`,

where `s` is the state after step `a` and `remainingWorkAhead s p` is the remaining work of
the job on the CPU plus that of the jobs queued ahead of `p`, or 0 if `p` is on the CPU
(`fcfs_isFirstDispatchAt_add_remainingWorkAhead`, `fcfs_hasResponseTime_remainingWorkAhead`).
The step-by-step argument is `fcfs_running_after_work_ahead_and_not_before`; that the jobs
ahead of `p` are not `p` comes from the run invariant that the jobs in the system have distinct ids
(`ConvoyEffect.ConservesJobsAtEveryStep.inSystem_ids_nodup`).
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
(`FCFSStarvation.exists_running_of_mem_arrival_stream`); it cannot get there before it
arrives (`fcfs_arrival_le_of_runSchedule_eq_some`). -/
theorem fcfs_exists_arrival_le_isFirstDispatchAt {arrival_stream : ℕ → List AperiodicProcess}
    (h_wf : WellFormedStream arrival_stream) {p : AperiodicProcess} {a : ℕ}
    (hp : p ∈ arrival_stream a) :
    ∃ t, p.arrival ≤ t ∧ IsFirstDispatchAt (runSchedule stepFCFS arrival_stream) p.id t := by
  obtain ⟨k, h_run⟩ :=
    FCFSStarvation.exists_running_of_mem_arrival_stream arrival_stream h_wf a p hp
  have h_runs : runSchedule stepFCFS arrival_stream (a + k) = some p.id := by
    simp [runSchedule, scheduleOfRun, h_run]
  exact exists_arrival_le_isFirstDispatchAt_of_eq_some h_runs
    fun _ h' => fcfs_arrival_le_of_runSchedule_eq_some h_wf hp h'

/-- **Under FCFS every job has a response time**, on every well-formed stream. -/
theorem fcfs_exists_hasResponseTime {arrival_stream : ℕ → List AperiodicProcess}
    (h_wf : WellFormedStream arrival_stream) {p : AperiodicProcess} {a : ℕ}
    (hp : p ∈ arrival_stream a) :
    ∃ r, HasResponseTime (runSchedule stepFCFS arrival_stream) p r :=
  (exists_hasResponseTime_iff_exists_arrival_le_isFirstDispatchAt _ p).mpr
    (fcfs_exists_arrival_le_isFirstDispatchAt h_wf hp)

/-! ## The response time on any well-formed stream: the work ahead -/

/-- **The work FCFS still does before job `p` gets the CPU**, in state `s`, matching jobs
by id: 0 if `p` holds the CPU; otherwise the remaining work of the job on the CPU (if any)
plus that of the jobs queued before the first job with `p`'s id (the whole queue, if `p` is
not in it).  FCFS runs each of them to completion before `p`
(`fcfs_isFirstDispatchAt_add_remainingWorkAhead`). -/
def remainingWorkAhead (s : SchedState) (p : AperiodicProcess) : ℕ :=
  if s.running.map (·.id) = some p.id then 0
  else (s.running.map (·.remaining)).getD 0 +
    ((s.ready.takeWhile (·.id ≠ p.id)).map (·.remaining)).sum

/-- **FCFS serves the work ahead, then the job.**  After step `t`, let job `x` be on the
CPU and job `p` wait behind `pre`, none of them with `p`'s id.  Then for the next
`x.remaining + Σ_{q ∈ pre} q.remaining` steps FCFS keeps jobs other than `p` on the CPU,
and it puts `p` on the CPU after step `t` plus that many.  Each step ticks the running job,
and when one completes FCFS dispatches the head of the queue; arrivals go to the back. -/
theorem fcfs_running_after_work_ahead_and_not_before {arrival_stream : ℕ → List AperiodicProcess}
    (h_wf : WellFormedStream arrival_stream) (p : AperiodicProcess) :
    ∀ (n t : ℕ) (x : AperiodicProcess) (pre suf : List AperiodicProcess),
      (runSteps arrival_stream stepFCFS t).running = some x →
      (runSteps arrival_stream stepFCFS t).ready = pre ++ p :: suf →
      x.id ≠ p.id → (∀ q ∈ pre, q.id ≠ p.id) →
      x.remaining + (pre.map (·.remaining)).sum = n →
      (runSteps arrival_stream stepFCFS (t + n)).running = some p ∧
        ∀ k < n, runSchedule stepFCFS arrival_stream (t + k) ≠ some p.id := by
  intro n
  induction n with
  | zero =>
    intro t x pre suf h_run _ _ _ h_n
    have : 0 < x.remaining :=
      (FCFSStarvation.remaining_pos_of_ready_or_running arrival_stream h_wf t).2 x h_run
    omega
  | succ n ih =>
    intro t x pre suf h_run h_ready hx h_pre h_n
    have h_pos : 0 < x.remaining :=
      (FCFSStarvation.remaining_pos_of_ready_or_running arrival_stream h_wf t).2 x h_run
    -- the state step `t + 1` starts from: arrivals join the back of the queue
    set s := stateBefore arrival_stream stepFCFS (t + 1) with hs
    have h_run_s : s.running = some x := h_run
    have h_ready_s : s.ready = pre ++ p :: (suf ++ arrival_stream (t + 1)) := by
      simp [hs, stateBefore, h_ready]
    have h_step : runSteps arrival_stream stepFCFS (t + 1) = stepFCFS s :=
      runSteps_eq_step_stateBefore arrival_stream stepFCFS (t + 1)
    -- after step `t + 1` it is enough to have `p` on the CPU after `n` more steps, with
    -- jobs other than `p` before then
    suffices h_after : (runSteps arrival_stream stepFCFS (t + 1 + n)).running = some p ∧
        ∀ k < n, runSchedule stepFCFS arrival_stream (t + 1 + k) ≠ some p.id by
      refine ⟨by rw [← Nat.add_assoc, Nat.add_right_comm]; exact h_after.1, fun k hk => ?_⟩
      rcases k with _ | k
      · simp [runSchedule, scheduleOfRun, h_run, hx]
      · rw [← Nat.add_assoc, Nat.add_right_comm]
        exact h_after.2 k (by omega)
    by_cases h_left : 1 < x.remaining
    · -- `x` is ticked and keeps the CPU
      obtain ⟨h1, h2⟩ := stepNonPreemptive_tick selectFCFS s h_run_s h_left
      exact ih (t + 1) { x with remaining := x.remaining - 1 } pre
        (suf ++ arrival_stream (t + 1)) (h_step ▸ h1) (by rw [h_step]; exact h2.trans h_ready_s)
        hx h_pre (by simp only; omega)
    · -- `x` completes, and the head of the queue is dispatched
      rcases pre with _ | ⟨y, pre'⟩
      · obtain ⟨h1, -⟩ := stepNonPreemptive_complete_dispatch selectFCFS s (q := p) h_run_s
          (by omega) (by rw [h_ready_s]; rfl)
        have h_n0 : n = 0 := by
          simp only [List.map_nil, List.sum_nil, Nat.add_zero] at h_n
          omega
        subst h_n0
        exact ⟨h_step ▸ h1, fun k hk => absurd hk (Nat.not_lt_zero k)⟩
      · obtain ⟨h1, h2⟩ := stepNonPreemptive_complete_dispatch selectFCFS s (q := y) h_run_s
          (by omega) (by rw [h_ready_s]; rfl)
        rw [h_ready_s, List.cons_append, List.erase_cons_head] at h2
        exact ih (t + 1) y pre' (suf ++ arrival_stream (t + 1)) (h_step ▸ h1) (h_step ▸ h2)
          (h_pre y (List.mem_cons_self ..)) (fun q hq => h_pre q (List.mem_cons_of_mem _ hq))
          (by simp only [List.map_cons, List.sum_cons] at h_n; omega)

/-- **FCFS response time on any well-formed stream.** FCFS first puts job `p`, released at
time `a`, on the CPU after step `a + remainingWorkAhead s p`, where `s` is the state after
step `a`: it runs the job on the CPU and the jobs queued ahead of `p` to completion, and
nothing that arrives later gets ahead of `p`. -/
theorem fcfs_isFirstDispatchAt_add_remainingWorkAhead
    {arrival_stream : ℕ → List AperiodicProcess} (h_wf : WellFormedStream arrival_stream)
    {p : AperiodicProcess} {a : ℕ} (hp : p ∈ arrival_stream a) :
    IsFirstDispatchAt (runSchedule stepFCFS arrival_stream) p.id
      (a + remainingWorkAhead (runSteps arrival_stream stepFCFS a) p) := by
  have h_arrival := h_wf.consistent p a hp
  -- `p` is not on the CPU before its arrival
  have h_before : ∀ t' < a, runSchedule stepFCFS arrival_stream t' ≠ some p.id :=
    fun t' ht' h => by have := fcfs_arrival_le_of_runSchedule_eq_some h_wf hp h; omega
  rcases FCFSStarvation.arrived_is_ready_or_running arrival_stream a p hp h_wf with
    ⟨pre, suf, h_ready, h_notin⟩ | h_run
  · -- `p` waits behind `pre`, and some job `x` is on the CPU
    obtain ⟨x, h_run⟩ := FCFSStarvation.ready_nonempty_implies_running_nonempty arrival_stream a
      (by simp [h_ready])
    -- the jobs in the system have distinct ids, so none ahead of `p` has its id
    have h_nodup := (ConvoyEffect.runSteps_conservesJobsAtEveryStep
      ConvoyEffect.stepFCFS_conservesJobs arrival_stream).inSystem_ids_nodup h_wf a
    simp only [ConvoyEffect.inSystem, h_ready, h_run, Option.toList_some] at h_nodup
    rw [List.map_append, List.nodup_append] at h_nodup
    obtain ⟨h_queue, -, h_disj⟩ := h_nodup
    rw [List.map_append, List.nodup_append] at h_queue
    have hx : x.id ≠ p.id := fun h_eq => h_disj p.id (by simp) x.id (by simp) h_eq.symm
    have h_pre : ∀ q ∈ pre, q.id ≠ p.id := fun q hq =>
      h_queue.2.2 q.id (List.mem_map_of_mem hq) p.id (by simp)
    have h_W : remainingWorkAhead (runSteps arrival_stream stepFCFS a) p =
        x.remaining + (pre.map (·.remaining)).sum := by
      rw [remainingWorkAhead, if_neg (by simpa [h_run] using hx), h_run, h_ready,
        takeWhile_append_cons (by simpa using h_pre) (by simp)]
      rfl
    rw [h_W]
    obtain ⟨h1, h2⟩ :=
      fcfs_running_after_work_ahead_and_not_before h_wf p _ a x pre suf h_run h_ready hx h_pre
        rfl
    refine ⟨by simp [runSchedule, scheduleOfRun, h1], fun t' ht' => ?_⟩
    by_cases h_lt : t' < a
    · exact h_before t' h_lt
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt h_lt)
      exact h2 k (by omega)
  · -- `p` is on the CPU after its arrival step: no work ahead
    have h_W : remainingWorkAhead (runSteps arrival_stream stepFCFS a) p = 0 := by
      simp [remainingWorkAhead, h_run]
    rw [h_W, Nat.add_zero]
    exact ⟨by simp [runSchedule, scheduleOfRun, h_run], h_before⟩

/-- **FCFS response time on any well-formed stream** is the work ahead of the job in the
state after the step that releases it (`remainingWorkAhead`). -/
theorem fcfs_hasResponseTime_remainingWorkAhead {arrival_stream : ℕ → List AperiodicProcess}
    (h_wf : WellFormedStream arrival_stream) {p : AperiodicProcess} {a : ℕ}
    (hp : p ∈ arrival_stream a) :
    HasResponseTime (runSchedule stepFCFS arrival_stream) p
      (remainingWorkAhead (runSteps arrival_stream stepFCFS a) p) := by
  rw [HasResponseTime, h_wf.consistent p a hp]
  exact fcfs_isFirstDispatchAt_add_remainingWorkAhead h_wf hp

/-- A sanity check of `fcfs_isFirstDispatchAt_add_remainingWorkAhead`: job 1 (burst 3) at
time 0, job 2 (burst 2) at time 1, job 3 (burst 1) at time 2, and job 4 (burst 1) at time 10,
when the CPU is idle again. -/
def lateArrivalsStream : ℕ → List AperiodicProcess
  | 0 => [⟨1, 0, 3, 3, by omega⟩]
  | 1 => [⟨2, 1, 2, 2, by omega⟩]
  | 2 => [⟨3, 2, 1, 1, by omega⟩]
  | 10 => [⟨4, 10, 1, 1, by omega⟩]
  | _ => []

/-- After step 1 job 1 has 2 ticks left and job 2 waits right behind it: job 2's response
time is 2, so FCFS first dispatches it at step 3. -/
example :
    remainingWorkAhead (runSteps lateArrivalsStream stepFCFS 1) ⟨2, 1, 2, 2, by omega⟩ = 2 ∧
    IsFirstDispatchAt (runSchedule stepFCFS lateArrivalsStream) 2 3 := by
  unfold IsFirstDispatchAt
  decide

/-- After step 2 job 1 has 1 tick left and jobs 2 and 3 wait: job 3's response time is
`1 + 2 = 3`, so FCFS first dispatches it at step 5. -/
example :
    remainingWorkAhead (runSteps lateArrivalsStream stepFCFS 2) ⟨3, 2, 1, 1, by omega⟩ = 3 ∧
    IsFirstDispatchAt (runSchedule stepFCFS lateArrivalsStream) 3 5 := by
  unfold IsFirstDispatchAt
  decide

/-- Job 4 arrives at time 10 onto an idle CPU and is dispatched in the step that releases
it: no work ahead, response time 0. -/
example :
    remainingWorkAhead (runSteps lateArrivalsStream stepFCFS 10) ⟨4, 10, 1, 1, by omega⟩ = 0 ∧
    IsFirstDispatchAt (runSchedule stepFCFS lateArrivalsStream) 4 10 := by
  unfold IsFirstDispatchAt
  decide

/-- Under RR with quantum 2 the same stream gives job 3 response time 2: after step 2 job 2
has just been dispatched (job 1 was preempted behind job 3), so only job 2's first slice,
`min 2 2`, is ahead of job 3 (`rr_isFirstDispatchAt_add_remainingSlicesAhead`). -/
example :
    remainingSlicesAhead 2 (runStepsRR 2 lateArrivalsStream 2) ⟨3, 2, 1, 1, by omega⟩ = 2 ∧
    IsFirstDispatchAt (scheduleOfRun (runRR 2 lateArrivalsStream)) 3 4 := by
  unfold IsFirstDispatchAt
  decide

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
untouched, so their work is their burst.  Of well-formedness only `WellFormedStream.fresh`
is used; `runRR_eq_runSteps_stepFCFS_of_remaining_le_quantum` needs none. -/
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

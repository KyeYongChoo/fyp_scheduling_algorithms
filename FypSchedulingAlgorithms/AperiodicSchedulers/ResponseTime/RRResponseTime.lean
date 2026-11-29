/-
Copyright (c) 2026 Choo Kye Yong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Choo Kye Yong
-/
import FypSchedulingAlgorithms.AperiodicSchedulers.ResponseTime.ResponseTimeSpec
import FypSchedulingAlgorithms.AperiodicSchedulers.AperiodicStep
import FypSchedulingAlgorithms.ProcessSimpLemmas
import FypSchedulingAlgorithms.SchedStateSimpLemmas
import FypSchedulingAlgorithms.AperiodicSchedulers.Starvation.RRStarvationFree
import FypSchedulingAlgorithms.AperiodicSchedulers.ConservesJobs

/-! # Round Robin response time

Response time (`ResponseTimeSpec`) is the one metric a smaller quantum reliably improves:
total waiting and turnaround time are not monotone in the quantum
(`rr_smaller_quantum_not_better`), but on a batch response time is.

On a batch released at time 0, RR's first round serves the jobs in queue order,
and each job ahead of you holds the CPU for one slice, `firstSlice quantum p = min quantum
p.burst`.  So job `i` is first dispatched at step

  `sumOfFirstSlicesAhead quantum l i = Σ_{j < i} min quantum (burst j)`

(`rr_allArrivalsAtZero_isFirstDispatchAt`).  The run puts job `i` on the CPU then
(`rr_allArrivalsAtZero_dispatch`), and until then job `i` waits untouched in `ready`
(`rr_allArrivalsAtZero_waiting`) while the jobs ahead of it take their slices.  This is the
general form of `rr_convoy_dispatch`.

Two consequences:

* `rr_allArrivalsAtZero_firstDispatch_mono`: the first dispatch step is monotone in the
  quantum (from the formula-level `sumOfFirstSlicesAhead_mono`);
* `sumOfFirstSlicesAhead_of_large_quantum`: once the quantum covers every burst, the formula
  is the sum of the bursts ahead -- exactly FCFS's first dispatch step
  (`FCFSResponseTime`).

The quantum must be positive here: `stepRR` treats quantum 0 like quantum 1.

On any well-formed stream, and for every quantum, every job has a response time
(`rr_exists_arrival_le_isFirstDispatchAt`, `rr_exists_hasResponseTime`): RR is
starvation-free, so the job reaches the CPU, and it never runs before it arrives
(`rr_arrival_le_of_scheduleOfRun_eq_some`).

When every waiting job has at most `quantum` ticks of work left and the running job's work
left fits in what is left of its current slice (`RemainingWorkFitsInSlice`), RR never
preempts.  On a stream whose jobs each arrive with at most `quantum` ticks of work this holds
at every step (`runStepsRR_remainingWorkFitsInSlice`), and `FCFSResponseTime` uses it to show
RR with a large quantum is FCFS.

**Response time on any well-formed stream.**  RR serves its queue in order and nothing
jumps ahead of a waiting job: preempted jobs and new arrivals join the back.  So with a
positive quantum, job `p` released at time `a` is first dispatched after step

  `a + remainingSlicesAhead quantum rs p`,

where `rs` is the state after step `a`: what is left of the running job's slice,
`min (quantum - ticksUsed) remaining`, plus one slice `min quantum remaining` for each job
queued ahead of `p`, or 0 if `p` is on the CPU (`rr_isFirstDispatchAt_add_remainingSlicesAhead`,
`rr_hasResponseTime_remainingSlicesAhead`).  The running job is always inside its slice
(`stepRR_ticksUsed_lt_quantum`), and the step-by-step argument is
`rr_running_after_slices_ahead_and_not_before`.

Every slice is at most a quantum, so the response time is at most the number of jobs ahead
times the quantum (`rr_hasResponseTime_le_length_jobsAhead_mul_quantum`).  The jobs ahead
are released jobs other than `p` with distinct ids (`rr_length_jobsAhead_le`), which gives
the textbook bound: with `n` jobs released by time `a`, the response time is at most
`(n - 1) * quantum` (`rr_hasResponseTime_le_length_arrivedBy_sub_one_mul_quantum`).
-/

namespace ResponseTime

/-! ## Response time as a formula -/

/-- The slice job `p` gets in RR's first round. -/
def firstSlice (quantum : ℕ) (p : AperiodicProcess) : ℕ := min quantum p.burst

/-- The sum of the first-round slices of the jobs ahead of index `i` of a batch: in RR's
first round every job ahead of job `i` holds the CPU for one slice, so this is the step at
which job `i` is first dispatched (`rr_allArrivalsAtZero_isFirstDispatchAt`). -/
def sumOfFirstSlicesAhead (quantum : ℕ) (l : List AperiodicProcess) (i : ℕ) : ℕ :=
  ((l.take i).map (firstSlice quantum)).sum

/-- With a positive quantum every slice is at least one tick. -/
theorem firstSlice_pos {quantum : ℕ} (hq : 0 < quantum) (p : AperiodicProcess) :
    0 < firstSlice quantum p := by
  have := p.burst_exceed_zero
  simp only [firstSlice]
  omega

/-- One more job ahead, one more slice. -/
theorem sumOfFirstSlicesAhead_succ (quantum : ℕ) (l : List AperiodicProcess) {i : ℕ}
    (hi : i < l.length) :
    sumOfFirstSlicesAhead quantum l (i + 1) =
      sumOfFirstSlicesAhead quantum l i + firstSlice quantum l[i] := by
  rw [sumOfFirstSlicesAhead, sumOfFirstSlicesAhead, List.take_add_one,
    List.getElem?_eq_getElem hi, Option.toList_some, List.map_append, List.sum_append,
    List.map_singleton, List.sum_singleton]

/-- **The formula is monotone in the quantum.** -/
theorem sumOfFirstSlicesAhead_mono {quantum quantum' : ℕ} (h : quantum ≤ quantum')
    (l : List AperiodicProcess) (i : ℕ) :
    sumOfFirstSlicesAhead quantum l i ≤ sumOfFirstSlicesAhead quantum' l i := by
  unfold sumOfFirstSlicesAhead
  induction l.take i with
  | nil => simp
  | cons p ps ih =>
    simp only [List.map_cons, List.sum_cons, firstSlice] at ih ⊢
    omega

/-- **Large quantum = FCFS, as a formula.** Once the quantum covers every burst, the sum of
the first slices ahead of a job is the sum of the bursts ahead of it. -/
theorem sumOfFirstSlicesAhead_of_large_quantum {quantum : ℕ} {l : List AperiodicProcess}
    (h : ∀ p ∈ l, p.burst ≤ quantum) (i : ℕ) :
    sumOfFirstSlicesAhead quantum l i = ((l.take i).map (·.burst)).sum := by
  unfold sumOfFirstSlicesAhead
  congr 1
  apply List.map_congr_left
  intro p hp
  exact Nat.min_eq_right (h p (List.mem_of_mem_take hp))

/-! ## What one RR step does -/

/-- An idle CPU takes the head of the queue, unticked, with a fresh slice. -/
theorem stepRR_dispatch (quantum : ℕ) (rs : RRState) (nx : AperiodicProcess)
    (ps : List AperiodicProcess)
    (h_run : rs.sched.running = none) (h_ready : rs.sched.ready = nx :: ps) :
    (stepRR quantum rs).sched.running = some nx ∧ (stepRR quantum rs).sched.ready = ps ∧
      (stepRR quantum rs).ticksUsed = 0 := by
  simp [stepRR, h_run, h_ready]

/-- Within a slice, a job with work left after this tick is ticked and keeps the CPU. -/
theorem stepRR_tick (quantum : ℕ) (rs : RRState) (p : AperiodicProcess)
    (h_run : rs.sched.running = some p) (h_left : ¬ p.remaining ≤ 1)
    (h_quantum : ¬ rs.ticksUsed ≥ quantum - 1) :
    (stepRR quantum rs).sched.running = some { p with remaining := p.remaining - 1 } ∧
      (stepRR quantum rs).sched.ready = rs.sched.ready ∧
      (stepRR quantum rs).ticksUsed = rs.ticksUsed + 1 := by
  simp [stepRR, h_run, h_left, h_quantum]

/-- A job on its last tick completes, and the head of the queue is dispatched, unticked. -/
theorem stepRR_complete (quantum : ℕ) (rs : RRState) (p nx : AperiodicProcess)
    (ps : List AperiodicProcess)
    (h_run : rs.sched.running = some p) (h_done : p.remaining ≤ 1)
    (h_ready : rs.sched.ready = nx :: ps) :
    (stepRR quantum rs).sched.running = some nx ∧ (stepRR quantum rs).sched.ready = ps ∧
      (stepRR quantum rs).ticksUsed = 0 := by
  simp [stepRR, h_run, h_done, h_ready]

/-- The tick that uses up the quantum sends the ticked job to the back of the queue and
dispatches the head, unticked. -/
theorem stepRR_preempt (quantum : ℕ) (rs : RRState) (p nx : AperiodicProcess)
    (ps : List AperiodicProcess)
    (h_run : rs.sched.running = some p) (h_left : ¬ p.remaining ≤ 1)
    (h_quantum : rs.ticksUsed ≥ quantum - 1) (h_ready : rs.sched.ready = nx :: ps) :
    (stepRR quantum rs).sched.running = some nx ∧
      (stepRR quantum rs).sched.ready = ps ++ [{ p with remaining := p.remaining - 1 }] ∧
      (stepRR quantum rs).ticksUsed = 0 := by
  simp [stepRR, h_run, h_left, h_quantum, h_ready]

/-- An idle CPU with an empty queue stays idle. -/
theorem stepRR_idle (quantum : ℕ) (rs : RRState)
    (h_run : rs.sched.running = none) (h_ready : rs.sched.ready = []) :
    (stepRR quantum rs).sched.running = none ∧ (stepRR quantum rs).sched.ready = [] := by
  simp [stepRR, h_run, h_ready]

/-- A job on its last tick completes, and with an empty queue the CPU goes idle. -/
theorem stepRR_complete_idle (quantum : ℕ) (rs : RRState) (p : AperiodicProcess)
    (h_run : rs.sched.running = some p) (h_done : p.remaining ≤ 1)
    (h_ready : rs.sched.ready = []) :
    (stepRR quantum rs).sched.running = none ∧ (stepRR quantum rs).sched.ready = [] := by
  simp [stepRR, h_run, h_done, h_ready]

/-- On a batch nothing arrives after time 0, so each run step is one `stepRR`. -/
theorem runStepsRR_allArrivalsAtZero_succ (quantum : ℕ) (l : List AperiodicProcess) (t : ℕ) :
    runStepsRR quantum (allArrivalsAtZeroStream l) (t + 1) =
      stepRR quantum (runStepsRR quantum (allArrivalsAtZeroStream l) t) := by
  simp [runStepsRR, allArrivalsAtZeroStream]

/-! ## When every job fits in a slice -/

/-- In Round Robin state `rs`, **the remaining work fits in the slice**: every waiting job
has at most `quantum` ticks of work left, and the running job's work left fits in what is
left of its current slice (`ticksUsed + remaining ≤ quantum`).  Then the running job
finishes before its quantum expires, so RR never preempts and steps like FCFS
(`stepRR_sched_eq_stepFCFS_of_remainingWorkFitsInSlice` in `FCFSResponseTime`), and the next
state satisfies it again (`stepRR_remainingWorkFitsInSlice`). -/
def RemainingWorkFitsInSlice (quantum : ℕ) (rs : RRState) : Prop :=
  (∀ q ∈ rs.sched.ready, q.remaining ≤ quantum) ∧
    ∀ p, rs.sched.running = some p → rs.ticksUsed + p.remaining ≤ quantum

/-- Appending jobs that each fit in a quantum keeps the remaining work within the slice. -/
theorem RemainingWorkFitsInSlice.append_ready {quantum : ℕ} {rs : RRState}
    (h : RemainingWorkFitsInSlice quantum rs) {l : List AperiodicProcess}
    (h_l : ∀ q ∈ l, q.remaining ≤ quantum) :
    RemainingWorkFitsInSlice quantum
      { rs with sched := { rs.sched with ready := rs.sched.ready ++ l } } := by
  refine ⟨fun q hq => ?_, h.2⟩
  rcases List.mem_append.mp hq with hq | hq
  · exact h.1 q hq
  · exact h_l q hq

/-- One RR step keeps the remaining work within the slice: a newly dispatched job starts a
fresh slice with at most `quantum` ticks of work, and a job that keeps the CPU uses one tick
of its slice and one tick of its work. -/
theorem stepRR_remainingWorkFitsInSlice {quantum : ℕ} {rs : RRState}
    (h : RemainingWorkFitsInSlice quantum rs) :
    RemainingWorkFitsInSlice quantum (stepRR quantum rs) := by
  obtain ⟨h_ready, h_run⟩ := h
  -- the step empties the CPU and the queue
  have h_empty : (stepRR quantum rs).sched.running = none →
      (stepRR quantum rs).sched.ready = [] →
      RemainingWorkFitsInSlice quantum (stepRR quantum rs) :=
    fun h1 h2 => ⟨by simp [h2], by simp [h1]⟩
  -- the step dispatches the head `nx` of the queue with a fresh slice, and `ps` waits
  have h_dispatched : ∀ nx ps, rs.sched.ready = nx :: ps →
      (stepRR quantum rs).sched.running = some nx → (stepRR quantum rs).sched.ready = ps →
      (stepRR quantum rs).ticksUsed = 0 →
      RemainingWorkFitsInSlice quantum (stepRR quantum rs) := by
    intro nx ps h_q h1 h2 h3
    refine ⟨fun q hq => h_ready q (by rw [h_q]; exact List.mem_cons_of_mem _ (h2 ▸ hq)),
      fun p' hp' => ?_⟩
    rw [h1, Option.some.injEq] at hp'
    rw [h3, ← hp']
    simpa using h_ready nx (by simp [h_q])
  rcases h_r : rs.sched.running with _ | p
  · rcases h_q : rs.sched.ready with _ | ⟨nx, ps⟩
    · obtain ⟨h1, h2⟩ := stepRR_idle quantum rs h_r h_q
      exact h_empty h1 h2
    · obtain ⟨h1, h2, h3⟩ := stepRR_dispatch quantum rs nx ps h_r h_q
      exact h_dispatched nx ps h_q h1 h2 h3
  · have hp := h_run p h_r
    by_cases h_done : p.remaining ≤ 1
    · rcases h_q : rs.sched.ready with _ | ⟨nx, ps⟩
      · obtain ⟨h1, h2⟩ := stepRR_complete_idle quantum rs p h_r h_done h_q
        exact h_empty h1 h2
      · obtain ⟨h1, h2, h3⟩ := stepRR_complete quantum rs p nx ps h_r h_done h_q
        exact h_dispatched nx ps h_q h1 h2 h3
    · -- the running job keeps the CPU: one tick less work, one tick more of its slice
      obtain ⟨h1, h2, h3⟩ := stepRR_tick quantum rs p h_r h_done (by omega)
      refine ⟨fun q hq => h_ready q (h2 ▸ hq), fun p' hp' => ?_⟩
      rw [h1, Option.some.injEq] at hp'
      rw [h3, ← hp']
      simp only
      omega

/-- **On a stream whose jobs each fit in a quantum, every RR state has its remaining work
within the slice**: if every job arrives with at most `quantum` ticks of work, then after
every step the waiting jobs fit in a quantum and the running job fits in the rest of its
slice.  So RR never preempts on such a stream. -/
theorem runStepsRR_remainingWorkFitsInSlice {quantum : ℕ}
    {arrival_stream : ℕ → List AperiodicProcess}
    (h_large : ∀ t, ∀ q ∈ arrival_stream t, q.remaining ≤ quantum) (t : ℕ) :
    RemainingWorkFitsInSlice quantum (runStepsRR quantum arrival_stream t) := by
  induction t with
  | zero =>
    exact stepRR_remainingWorkFitsInSlice ⟨h_large 0, by simp⟩
  | succ n ih =>
    exact stepRR_remainingWorkFitsInSlice (ih.append_ready (h_large (n + 1)))

/-! ## The first round, slice by slice -/

/-- The jobs of `pre` that did not finish within one slice, as they re-enter the
queue: preempted after exactly one quantum of work. -/
def leftovers (quantum : ℕ) (pre : List AperiodicProcess) : List AperiodicProcess :=
  (pre.filter (fun p => quantum < p.burst)).map
    (fun p => { p with remaining := p.burst - quantum })

/-- RR on batch `l` at the `k`-th tick of job `i`'s first slice: job `i` is on
the CPU with `k` ticks done, the jobs after it wait in order, and behind them
the earlier jobs that were preempted. -/
def RRFirstRoundAt (quantum : ℕ) (l : List AperiodicProcess) (i : ℕ) (hi : i < l.length)
    (k : ℕ) (rs : RRState) : Prop :=
  rs.sched.running = some { l[i] with remaining := l[i].burst - k } ∧
    rs.sched.ready = l.drop (i + 1) ++ leftovers quantum (l.take i) ∧
    rs.ticksUsed = k

/-- An untouched job is unchanged by "reset `remaining` to the full burst". -/
theorem with_remaining_burst {p : AperiodicProcess} (h : p.remaining = p.burst) :
    { p with remaining := p.burst - 0 } = p := by
  cases p
  simp_all

/-- Step 0: RR dispatches the first job of the batch. -/
theorem rr_first_round_start (quantum : ℕ) (l : List AperiodicProcess)
    (h_fresh : ∀ p ∈ l, p.remaining = p.burst) (hl : 0 < l.length) :
    RRFirstRoundAt quantum l 0 hl 0 (runStepsRR quantum (allArrivalsAtZeroStream l) 0) := by
  cases l with
  | nil => simp at hl
  | cons p rest =>
    rw [show runStepsRR quantum (allArrivalsAtZeroStream (p :: rest)) 0 =
        stepRR quantum ⟨{ SchedStateMethods.init with ready := p :: rest }, 0⟩ from rfl]
    obtain ⟨h_run, h_ready, h_ticks⟩ := stepRR_dispatch quantum
      ⟨{ SchedStateMethods.init with ready := p :: rest }, 0⟩ p rest rfl rfl
    refine ⟨?_, ?_, h_ticks⟩
    · rw [h_run, List.getElem_cons_zero,
        with_remaining_burst (h_fresh p (List.mem_cons_self ..))]
    · rw [h_ready]; simp [leftovers]

/-- Within a slice, RR ticks the running job and leaves the queue alone. -/
theorem rr_first_round_tick (quantum : ℕ) (l : List AperiodicProcess) (i : ℕ)
    (hi : i < l.length) (k : ℕ) (rs : RRState) (h : RRFirstRoundAt quantum l i hi k rs)
    (hk : k + 1 < firstSlice quantum l[i]) :
    RRFirstRoundAt quantum l i hi (k + 1) (stepRR quantum rs) := by
  obtain ⟨h_run, h_ready, h_ticks⟩ := h
  simp only [firstSlice] at hk
  obtain ⟨h1, h2, h3⟩ := stepRR_tick quantum rs _ h_run (by simp; omega)
    (by rw [h_ticks]; omega)
  refine ⟨?_, by rw [h2, h_ready], by rw [h3, h_ticks]⟩
  rw [h1]
  simp [Nat.sub_sub]

/-- At the end of job `i`'s slice, RR hands the CPU to job `i + 1`, whether job
`i` finished or was preempted to the back of the queue. -/
theorem rr_first_round_next (quantum : ℕ) (hq : 0 < quantum) (l : List AperiodicProcess)
    (h_fresh : ∀ p ∈ l, p.remaining = p.burst) (i : ℕ) (hi : i < l.length)
    (hi1 : i + 1 < l.length) (rs : RRState)
    (h : RRFirstRoundAt quantum l i hi (firstSlice quantum l[i] - 1) rs) :
    RRFirstRoundAt quantum l (i + 1) hi1 0 (stepRR quantum rs) := by
  obtain ⟨h_run, h_ready, h_ticks⟩ := h
  rw [List.drop_eq_getElem_cons hi1, List.cons_append] at h_ready
  have h_next : { l[i + 1] with remaining := l[i + 1].burst - 0 } = l[i + 1] :=
    with_remaining_burst (h_fresh _ (List.getElem_mem hi1))
  have h_take : l.take (i + 1) = l.take i ++ [l[i]] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some]
  by_cases hb : l[i].burst ≤ quantum
  · -- job `i` finishes within its slice; it does not re-enter the queue
    have hs : firstSlice quantum l[i] = l[i].burst := Nat.min_eq_right hb
    obtain ⟨h1, h2, h3⟩ := stepRR_complete quantum rs _ _ _ h_run
      (by rw [hs]; simp; omega) h_ready
    refine ⟨by rw [h1, h_next], ?_, h3⟩
    rw [h2, h_take, leftovers, leftovers, List.filter_append, List.map_append]
    simp [show ¬ quantum < l[i].burst by omega]
  · -- job `i` is preempted after one quantum and goes to the back of the queue
    have hs : firstSlice quantum l[i] = quantum := Nat.min_eq_left (by omega)
    obtain ⟨h1, h2, h3⟩ := stepRR_preempt quantum rs _ _ _ h_run
      (by rw [hs]; simp; omega) (by omega) h_ready
    refine ⟨by rw [h1, h_next], ?_, h3⟩
    rw [h2, h_take, leftovers, leftovers, List.filter_append, List.map_append]
    simp [show quantum < l[i].burst by omega, hs]
    omega

/-- **RR's first round on a batch.** At step `sumOfFirstSlicesAhead quantum l i + k`, for
`k` within job `i`'s slice, RR is `k` ticks into job `i`'s first slice. -/
theorem rr_first_round (quantum : ℕ) (hq : 0 < quantum) (l : List AperiodicProcess)
    (h_fresh : ∀ p ∈ l, p.remaining = p.burst) :
    ∀ (i : ℕ) (hi : i < l.length) (k : ℕ), k < firstSlice quantum l[i] →
      RRFirstRoundAt quantum l i hi k
        (runStepsRR quantum (allArrivalsAtZeroStream l)
          (sumOfFirstSlicesAhead quantum l i + k)) := by
  intro i
  induction i with
  | zero =>
    intro hi k
    induction k with
    | zero =>
      intro _
      rw [show sumOfFirstSlicesAhead quantum l 0 + 0 = 0 by simp [sumOfFirstSlicesAhead]]
      exact rr_first_round_start quantum l h_fresh hi
    | succ k ih =>
      intro hk
      rw [← Nat.add_assoc, runStepsRR_allArrivalsAtZero_succ]
      exact rr_first_round_tick quantum l 0 hi k _ (ih (by omega)) hk
  | succ i ih =>
    intro hi k
    have hi' : i < l.length := by omega
    induction k with
    | zero =>
      intro _
      have hs := firstSlice_pos hq l[i]
      have h_step : sumOfFirstSlicesAhead quantum l (i + 1) + 0 =
          sumOfFirstSlicesAhead quantum l i + (firstSlice quantum l[i] - 1) + 1 := by
        rw [sumOfFirstSlicesAhead_succ quantum l hi']
        omega
      rw [h_step, runStepsRR_allArrivalsAtZero_succ]
      exact rr_first_round_next quantum hq l h_fresh i hi' hi _
        (ih hi' _ (by omega))
    | succ k ihk =>
      intro hk
      rw [← Nat.add_assoc, runStepsRR_allArrivalsAtZero_succ]
      exact rr_first_round_tick quantum l (i + 1) hi k _ (ihk (by omega)) hk

/-! ## The run, step by step -/

/-- **RR puts job `i` of a batch on the CPU at step `sumOfFirstSlicesAhead quantum l i`**,
untouched. -/
theorem rr_allArrivalsAtZero_dispatch (quantum : ℕ) (hq : 0 < quantum) (l : List AperiodicProcess)
    (h_fresh : ∀ p ∈ l, p.remaining = p.burst) (i : ℕ) (hi : i < l.length) :
    (runStepsRR quantum (allArrivalsAtZeroStream l)
        (sumOfFirstSlicesAhead quantum l i)).sched.running = some l[i] := by
  have h := (rr_first_round quantum hq l h_fresh i hi 0 (firstSlice_pos hq _)).1
  rw [Nat.add_zero] at h
  rw [h, with_remaining_burst (h_fresh _ (List.getElem_mem hi))]

/-- Every step before `sumOfFirstSlicesAhead quantum l i` falls inside the first slice of
some earlier job. -/
theorem sumOfFirstSlicesAhead_decompose (quantum : ℕ) (l : List AperiodicProcess) :
    ∀ (i : ℕ) (hi : i ≤ l.length), ∀ t, t < sumOfFirstSlicesAhead quantum l i →
      ∃ j, ∃ hj : j < i, ∃ k < firstSlice quantum (l[j]'(by omega)),
        t = sumOfFirstSlicesAhead quantum l j + k := by
  intro i
  induction i with
  | zero => intro _ t ht; simp [sumOfFirstSlicesAhead] at ht
  | succ i ih =>
    intro hi t ht
    rw [sumOfFirstSlicesAhead_succ quantum l (by omega)] at ht
    by_cases h : t < sumOfFirstSlicesAhead quantum l i
    · obtain ⟨j, hj, k, hk, rfl⟩ := ih (by omega) t h
      exact ⟨j, by omega, k, hk, rfl⟩
    · exact ⟨i, by omega, t - sumOfFirstSlicesAhead quantum l i, by omega, by omega⟩

/-- **Until its first dispatch, a job is waiting untouched.** Before step
`sumOfFirstSlicesAhead quantum l i`, job `i` sits in the ready queue exactly as it
arrived. -/
theorem rr_allArrivalsAtZero_waiting (quantum : ℕ) (hq : 0 < quantum) (l : List AperiodicProcess)
    (h_fresh : ∀ p ∈ l, p.remaining = p.burst) (i : ℕ) (hi : i < l.length) (t : ℕ)
    (ht : t < sumOfFirstSlicesAhead quantum l i) :
    l[i] ∈ (runStepsRR quantum (allArrivalsAtZeroStream l) t).sched.ready := by
  obtain ⟨j, hj, k, hk, rfl⟩ := sumOfFirstSlicesAhead_decompose quantum l i (Nat.le_of_lt hi) t ht
  rw [(rr_first_round quantum hq l h_fresh j (by omega) k hk).2.1]
  apply List.mem_append_left
  have h_get : (l.drop (j + 1))[i - (j + 1)]'(by simp; omega) = l[i] := by
    simp only [List.getElem_drop]
    congr 1
    omega
  rw [← h_get]
  exact List.getElem_mem _

/-- Before step `sumOfFirstSlicesAhead quantum l i`, the job on the CPU is an earlier job of
the batch, so with distinct ids it is not job `i`. -/
theorem rr_allArrivalsAtZero_running_ne (quantum : ℕ) (hq : 0 < quantum)
    {l : List AperiodicProcess} (h_atZero : AllArrivalsAtZero l) (i : ℕ) (hi : i < l.length)
    (t : ℕ) (ht : t < sumOfFirstSlicesAhead quantum l i) :
    (runRR quantum (allArrivalsAtZeroStream l) t).running.map (·.id) ≠ some l[i].id := by
  obtain ⟨j, hj, k, hk, rfl⟩ := sumOfFirstSlicesAhead_decompose quantum l i (Nat.le_of_lt hi) t ht
  rw [runRR_apply,
    (rr_first_round quantum hq l (fun p hp => (h_atZero.1 p hp).2) j (by omega) k hk).1]
  intro h_id
  simp only [Option.map_some, Option.some.injEq] at h_id
  have := h_atZero.getElem_id_inj (by omega) hi h_id
  omega

/-! ## Response time -/

/-- **RR's first dispatch on a batch.** With a positive quantum, Round Robin on a batch
first puts job `i` on the CPU at step `sumOfFirstSlicesAhead quantum l i`: after every job
ahead of it has had one slice. -/
theorem rr_allArrivalsAtZero_isFirstDispatchAt (quantum : ℕ) (hq : 0 < quantum)
    {l : List AperiodicProcess} (h_atZero : AllArrivalsAtZero l) (i : ℕ) (hi : i < l.length) :
    IsFirstDispatchAt (scheduleOfRun (runRR quantum (allArrivalsAtZeroStream l))) l[i].id
      (sumOfFirstSlicesAhead quantum l i) := by
  refine ⟨?_, fun t ht => rr_allArrivalsAtZero_running_ne quantum hq h_atZero i hi t ht⟩
  simp only [scheduleOfRun, runRR_apply,
    rr_allArrivalsAtZero_dispatch quantum hq l (fun p hp => (h_atZero.1 p hp).2) i hi,
    Option.map_some]

/-- **RR's response time on a batch** is `sumOfFirstSlicesAhead quantum l i`: the jobs of a
batch arrive at time 0, so response time is the first dispatch step. -/
theorem rr_allArrivalsAtZero_hasResponseTime (quantum : ℕ) (hq : 0 < quantum)
    {l : List AperiodicProcess} (h_atZero : AllArrivalsAtZero l) (i : ℕ) (hi : i < l.length) :
    HasResponseTime (scheduleOfRun (runRR quantum (allArrivalsAtZeroStream l))) l[i]
      (sumOfFirstSlicesAhead quantum l i) :=
  (hasResponseTime_iff_of_arrival_eq_zero _ (h_atZero.1 _ (List.getElem_mem hi)).1 _).mpr
    (rr_allArrivalsAtZero_isFirstDispatchAt quantum hq h_atZero i hi)

/-- **Response time is monotone in the quantum.** On a batch, if Round Robin with quantum
`quantum` first dispatches job `i` at step `t` and Round Robin with a quantum
`quantum' ≥ quantum` first dispatches it at step `t'`, then `t ≤ t'`. -/
theorem rr_allArrivalsAtZero_firstDispatch_mono {quantum quantum' : ℕ} (hq : 0 < quantum)
    (h_le : quantum ≤ quantum') {l : List AperiodicProcess} (h_atZero : AllArrivalsAtZero l)
    (i : ℕ) (hi : i < l.length) {t t' : ℕ}
    (ht : IsFirstDispatchAt (scheduleOfRun (runRR quantum (allArrivalsAtZeroStream l)))
      l[i].id t)
    (ht' : IsFirstDispatchAt (scheduleOfRun (runRR quantum' (allArrivalsAtZeroStream l)))
      l[i].id t') :
    t ≤ t' := by
  rw [ht.unique (rr_allArrivalsAtZero_isFirstDispatchAt quantum hq h_atZero i hi),
    ht'.unique (rr_allArrivalsAtZero_isFirstDispatchAt quantum' (by omega) h_atZero i hi)]
  exact sumOfFirstSlicesAhead_mono h_le l i

/-! ## Every job has a response time, on any well-formed stream -/

/-- **RR never runs a job before its arrival.** On a well-formed stream, whenever Round
Robin's schedule puts job `p` of the stream on the CPU, it is no earlier than `p.arrival`:
the job on the CPU was released by then (`system_provenance`), and on a well-formed stream
the job released with `p`'s id is `p`, released at `p.arrival`. -/
theorem rr_arrival_le_of_scheduleOfRun_eq_some (quantum : ℕ)
    {arrival_stream : ℕ → List AperiodicProcess} (h_wf : WellFormedStream arrival_stream)
    {p : AperiodicProcess} {a : ℕ} (hp : p ∈ arrival_stream a) {t : ℕ}
    (h : scheduleOfRun (runRR quantum arrival_stream) t = some p.id) : p.arrival ≤ t := by
  obtain ⟨q, h_run, h_id⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨s, hs, q₀, hq₀, h_id₀⟩ :=
    (RRStarvation.system_provenance arrival_stream t quantum).2.1 q h_run
  rw [h_wf.arrival_eq_of_id_eq hp hq₀ (h_id₀.trans h_id)]
  exact hs

/-- **Under RR every job is first dispatched, no earlier than its arrival.** On a
well-formed stream, for every quantum, Round Robin first puts each job `p` of the stream on
the CPU after some step `t ≥ p.arrival`.  The job reaches the CPU because RR is
starvation-free (`RRStarvation.exists_running_of_mem_arrival_stream`); it cannot get
there before it arrives (`rr_arrival_le_of_scheduleOfRun_eq_some`).  No positive quantum is
needed: `stepRR` treats quantum 0 like quantum 1. -/
theorem rr_exists_arrival_le_isFirstDispatchAt (quantum : ℕ)
    {arrival_stream : ℕ → List AperiodicProcess} (h_wf : WellFormedStream arrival_stream)
    {p : AperiodicProcess} {a : ℕ} (hp : p ∈ arrival_stream a) :
    ∃ t, p.arrival ≤ t ∧
      IsFirstDispatchAt (scheduleOfRun (runRR quantum arrival_stream)) p.id t := by
  obtain ⟨k, h_run⟩ :=
    RRStarvation.exists_running_of_mem_arrival_stream arrival_stream h_wf a quantum p hp
  have h_runs : scheduleOfRun (runRR quantum arrival_stream) (a + k) = some p.id := by
    simp [scheduleOfRun, h_run]
  exact exists_arrival_le_isFirstDispatchAt_of_eq_some h_runs
    fun _ h' => rr_arrival_le_of_scheduleOfRun_eq_some quantum h_wf hp h'

/-- **Under RR every job has a response time**, on every well-formed stream and for every
quantum. -/
theorem rr_exists_hasResponseTime (quantum : ℕ) {arrival_stream : ℕ → List AperiodicProcess}
    (h_wf : WellFormedStream arrival_stream) {p : AperiodicProcess} {a : ℕ}
    (hp : p ∈ arrival_stream a) :
    ∃ r, HasResponseTime (scheduleOfRun (runRR quantum arrival_stream)) p r :=
  (exists_hasResponseTime_iff_exists_arrival_le_isFirstDispatchAt _ p).mpr
    (rr_exists_arrival_le_isFirstDispatchAt quantum h_wf hp)

/-! ## The response time on any well-formed stream: the slices ahead -/

/-- With a positive quantum, **a running job is inside its slice**: after every RR step,
if a job holds the CPU then it has used fewer than `quantum` ticks of its slice.  A job
is dispatched with `ticksUsed = 0` and keeps the CPU only while `ticksUsed + 1 < quantum`. -/
theorem stepRR_ticksUsed_lt_quantum {quantum : ℕ} (hq : 0 < quantum) (rs : RRState)
    {x : AperiodicProcess} (h_run : (stepRR quantum rs).sched.running = some x) :
    (stepRR quantum rs).ticksUsed < quantum := by
  rcases h_r : rs.sched.running with _ | p
  · rcases h_q : rs.sched.ready with _ | ⟨nx, ps⟩
    · simp [(stepRR_idle quantum rs h_r h_q).1] at h_run
    · rw [(stepRR_dispatch quantum rs nx ps h_r h_q).2.2]
      exact hq
  · by_cases h_done : p.remaining ≤ 1
    · rcases h_q : rs.sched.ready with _ | ⟨nx, ps⟩
      · simp [(stepRR_complete_idle quantum rs p h_r h_done h_q).1] at h_run
      · rw [(stepRR_complete quantum rs p nx ps h_r h_done h_q).2.2]
        exact hq
    · by_cases h_slice : rs.ticksUsed ≥ quantum - 1
      · rcases h_q : rs.sched.ready with _ | ⟨nx, ps⟩
        · have : (stepRR quantum rs).ticksUsed = 0 := by
            simp [stepRR, h_r, h_done, h_slice, h_q]
          rw [this]
          exact hq
        · rw [(stepRR_preempt quantum rs p nx ps h_r h_done h_slice h_q).2.2]
          exact hq
      · rw [(stepRR_tick quantum rs p h_r h_done h_slice).2.2]
        omega

/-- **The CPU time RR gives the jobs ahead of job `p` before `p`**, in state `rs` with
quantum `quantum`, matching jobs by id: 0 if `p` holds the CPU; otherwise what is left of
the running job's slice (`min (quantum - ticksUsed) remaining`), plus one slice
`min quantum remaining` for each job queued before the first job with `p`'s id (the whole
queue, if `p` is not in it).  RR first dispatches `p` once all of it is used
(`rr_isFirstDispatchAt_add_remainingSlicesAhead`).  With an unbounded quantum every slice
is the whole remaining work, as in FCFS's `remainingWorkAhead`. -/
def remainingSlicesAhead (quantum : ℕ) (rs : RRState) (p : AperiodicProcess) : ℕ :=
  if rs.sched.running.map (·.id) = some p.id then 0
  else (rs.sched.running.map fun x => min (quantum - rs.ticksUsed) x.remaining).getD 0 +
    ((rs.sched.ready.takeWhile (·.id ≠ p.id)).map fun q => min quantum q.remaining).sum

/-- The jobs ahead of job `p` in state `s`, matching jobs by id: no jobs (`[]`) if `p` holds
the CPU; otherwise the job on the CPU (if any) and the jobs queued before the first job with
`p`'s id.  Under RR each of them holds the CPU once, for at most one slice, before `p` does
(`remainingSlicesAhead_le_length_jobsAhead_mul_quantum`). -/
def jobsAhead (s : SchedState) (p : AperiodicProcess) : List AperiodicProcess :=
  if s.running.map (·.id) = some p.id then []
  else s.running.toList ++ s.ready.takeWhile (·.id ≠ p.id)

/-- Under RR on a well-formed stream, with job `x` on the CPU and job `p` queued behind `pre`
after step `t`, no job ahead of `p` has `p`'s id. -/
theorem rr_ids_ahead_ne {quantum : ℕ} {arrival_stream : ℕ → List AperiodicProcess}
    (h_wf : WellFormedStream arrival_stream) {t : ℕ} {x p : AperiodicProcess}
    {pre suf : List AperiodicProcess}
    (h_run : (runStepsRR quantum arrival_stream t).sched.running = some x)
    (h_ready : (runStepsRR quantum arrival_stream t).sched.ready = pre ++ p :: suf) :
    x.id ≠ p.id ∧ ∀ q ∈ pre, q.id ≠ p.id :=
  ids_ahead_ne_of_running_of_ready_eq ((runRR_conservesJobsAtEveryStep
    quantum arrival_stream).inSystem_ids_nodup h_wf t) h_run h_ready

/-- **RR serves the slices ahead, then the job.**  With a positive quantum, after step `t`
let job `x` be on the CPU and job `p` wait behind `pre`, none of them with `p`'s id.  Then
for the next `min (quantum - ticksUsed) x.remaining + Σ_{q ∈ pre} min quantum q.remaining`
steps RR keeps jobs other than `p` on the CPU, and it puts `p` on the CPU after step `t`
plus that many.  Each step ticks the running job; when it completes or its quantum expires,
RR dispatches the head of the queue, and the preempted job and new arrivals go to the
back, behind `p`.  The quantum cannot expire with nothing queued, since `p` waits. -/
theorem rr_running_after_slices_ahead_and_not_before {quantum : ℕ} (hq : 0 < quantum)
    {arrival_stream : ℕ → List AperiodicProcess} (h_wf : WellFormedStream arrival_stream)
    (p : AperiodicProcess) :
    ∀ (n t : ℕ) (x : AperiodicProcess) (pre suf : List AperiodicProcess),
      (runStepsRR quantum arrival_stream t).sched.running = some x →
      (runStepsRR quantum arrival_stream t).sched.ready = pre ++ p :: suf →
      x.id ≠ p.id → (∀ q ∈ pre, q.id ≠ p.id) →
      min (quantum - (runStepsRR quantum arrival_stream t).ticksUsed) x.remaining +
        (pre.map fun q => min quantum q.remaining).sum = n →
      (runStepsRR quantum arrival_stream (t + n)).sched.running = some p ∧
        ∀ k < n, scheduleOfRun (runRR quantum arrival_stream) (t + k) ≠ some p.id := by
  intro n
  induction n with
  | zero =>
    intro t x pre suf h_run _ _ _ h_n
    have h_pos : 0 < x.remaining :=
      (RRStarvation.remaining_pos_of_ready_or_running arrival_stream h_wf t quantum).2 x h_run
    have h_slice : (runStepsRR quantum arrival_stream t).ticksUsed < quantum := by
      cases t <;> exact stepRR_ticksUsed_lt_quantum hq _ h_run
    omega
  | succ n ih =>
    intro t x pre suf h_run h_ready hx h_pre h_n
    have h_pos : 0 < x.remaining :=
      (RRStarvation.remaining_pos_of_ready_or_running arrival_stream h_wf t quantum).2 x h_run
    have h_slice : (runStepsRR quantum arrival_stream t).ticksUsed < quantum := by
      cases t <;> exact stepRR_ticksUsed_lt_quantum hq _ h_run
    -- the state step `t + 1` starts from: arrivals join the back of the queue
    set rs : RRState := { runStepsRR quantum arrival_stream t with
      sched := { (runStepsRR quantum arrival_stream t).sched with
        ready := (runStepsRR quantum arrival_stream t).sched.ready ++ arrival_stream (t + 1) } }
      with h_rs
    have h_run_s : rs.sched.running = some x := h_run
    have h_ready_s : rs.sched.ready = pre ++ p :: (suf ++ arrival_stream (t + 1)) := by
      simp [h_rs, h_ready]
    have h_used : rs.ticksUsed = (runStepsRR quantum arrival_stream t).ticksUsed := rfl
    have h_step : runStepsRR quantum arrival_stream (t + 1) = stepRR quantum rs := rfl
    -- after step `t + 1` it is enough to have `p` on the CPU after `n` more steps, with
    -- jobs other than `p` before then
    suffices h_after : (runStepsRR quantum arrival_stream (t + 1 + n)).sched.running = some p ∧
        ∀ k < n, scheduleOfRun (runRR quantum arrival_stream) (t + 1 + k) ≠ some p.id by
      refine ⟨by rw [← Nat.add_assoc, Nat.add_right_comm]; exact h_after.1, fun k hk => ?_⟩
      rcases k with _ | k
      · simp [scheduleOfRun, h_run, hx]
      · rw [← Nat.add_assoc, Nat.add_right_comm]
        exact h_after.2 k (by omega)
    by_cases h_done : x.remaining ≤ 1
    · -- `x` completes, and the head of the queue is dispatched with a fresh slice
      rcases pre with _ | ⟨y, pre'⟩
      · obtain ⟨h1, -, -⟩ := stepRR_complete quantum rs x p (suf ++ arrival_stream (t + 1))
          h_run_s h_done h_ready_s
        have h_n0 : n = 0 := by
          simp only [List.map_nil, List.sum_nil, Nat.add_zero] at h_n
          omega
        subst h_n0
        exact ⟨h_step ▸ h1, fun k hk => absurd hk (Nat.not_lt_zero k)⟩
      · obtain ⟨h1, h2, h3⟩ := stepRR_complete quantum rs x y
          (pre' ++ p :: (suf ++ arrival_stream (t + 1))) h_run_s h_done
          (by rw [h_ready_s]; rfl)
        refine ih (t + 1) y pre' (suf ++ arrival_stream (t + 1)) (h_step ▸ h1) (h_step ▸ h2)
          (h_pre y (List.mem_cons_self ..)) (fun q hq => h_pre q (List.mem_cons_of_mem _ hq)) ?_
        rw [h_step, h3, Nat.sub_zero]
        simp only [List.map_cons, List.sum_cons] at h_n
        omega
    · by_cases h_expire : rs.ticksUsed ≥ quantum - 1
      · -- `x`'s quantum expires: it goes to the back, behind `p`
        rcases pre with _ | ⟨y, pre'⟩
        · obtain ⟨h1, -, -⟩ := stepRR_preempt quantum rs x p (suf ++ arrival_stream (t + 1))
            h_run_s h_done h_expire h_ready_s
          have h_n0 : n = 0 := by
            simp only [List.map_nil, List.sum_nil, Nat.add_zero] at h_n
            omega
          subst h_n0
          exact ⟨h_step ▸ h1, fun k hk => absurd hk (Nat.not_lt_zero k)⟩
        · obtain ⟨h1, h2, h3⟩ := stepRR_preempt quantum rs x y
            (pre' ++ p :: (suf ++ arrival_stream (t + 1))) h_run_s h_done h_expire
            (by rw [h_ready_s]; rfl)
          refine ih (t + 1) y pre'
            (suf ++ arrival_stream (t + 1) ++ [{ x with remaining := x.remaining - 1 }])
            (h_step ▸ h1) (by rw [h_step, h2]; simp)
            (h_pre y (List.mem_cons_self ..)) (fun q hq => h_pre q (List.mem_cons_of_mem _ hq)) ?_
          rw [h_step, h3, Nat.sub_zero]
          simp only [List.map_cons, List.sum_cons] at h_n
          omega
      · -- `x` is ticked and keeps the CPU, one tick further into its slice
        obtain ⟨h1, h2, h3⟩ := stepRR_tick quantum rs x h_run_s h_done h_expire
        refine ih (t + 1) { x with remaining := x.remaining - 1 } pre
          (suf ++ arrival_stream (t + 1)) (h_step ▸ h1) (by rw [h_step, h2]; exact h_ready_s)
          hx h_pre ?_
        rw [h_step, h3, h_used]
        simp only
        omega

/-- **RR response time on any well-formed stream.** With a positive quantum, Round Robin
first puts job `p`, released at time `a`, on the CPU after step
`a + remainingSlicesAhead quantum rs p`, where `rs` is the state after step `a`: the job on
the CPU finishes its slice, each job queued ahead of `p` gets one slice, and nothing gets
ahead of `p` meanwhile, since preempted jobs and later arrivals join the back. -/
theorem rr_isFirstDispatchAt_add_remainingSlicesAhead {quantum : ℕ} (hq : 0 < quantum)
    {arrival_stream : ℕ → List AperiodicProcess} (h_wf : WellFormedStream arrival_stream)
    {p : AperiodicProcess} {a : ℕ} (hp : p ∈ arrival_stream a) :
    IsFirstDispatchAt (scheduleOfRun (runRR quantum arrival_stream)) p.id
      (a + remainingSlicesAhead quantum (runStepsRR quantum arrival_stream a) p) := by
  have h_arrival := h_wf.consistent p a hp
  -- `p` is not on the CPU before its arrival
  have h_before : ∀ t' < a, scheduleOfRun (runRR quantum arrival_stream) t' ≠ some p.id :=
    fun t' ht' h => by have := rr_arrival_le_of_scheduleOfRun_eq_some quantum h_wf hp h; omega
  rcases RRStarvation.arrived_is_ready_or_running arrival_stream a quantum p hp h_wf with
    ⟨pre, suf, h_ready, -⟩ | h_run
  · -- `p` waits behind `pre`, and some job `x` is on the CPU
    obtain ⟨x, h_run⟩ := RRStarvation.ready_nonempty_implies_running_nonempty arrival_stream a
      quantum (by simp [h_ready])
    obtain ⟨hx, h_pre⟩ := rr_ids_ahead_ne h_wf h_run h_ready
    have h_W : remainingSlicesAhead quantum (runStepsRR quantum arrival_stream a) p =
        min (quantum - (runStepsRR quantum arrival_stream a).ticksUsed) x.remaining +
          (pre.map fun q => min quantum q.remaining).sum := by
      rw [remainingSlicesAhead, if_neg (by simpa [h_run] using hx), h_run, h_ready,
        takeWhile_append_cons (by simpa using h_pre) (by simp)]
      rfl
    rw [h_W]
    obtain ⟨h1, h2⟩ :=
      rr_running_after_slices_ahead_and_not_before hq h_wf p _ a x pre suf h_run h_ready hx
        h_pre rfl
    refine ⟨by simp [scheduleOfRun, h1], fun t' ht' => ?_⟩
    by_cases h_lt : t' < a
    · exact h_before t' h_lt
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt h_lt)
      exact h2 k (by omega)
  · -- `p` is on the CPU after its arrival step: nothing ahead
    have h_W : remainingSlicesAhead quantum (runStepsRR quantum arrival_stream a) p = 0 := by
      simp [remainingSlicesAhead, h_run]
    rw [h_W, Nat.add_zero]
    exact ⟨by simp [scheduleOfRun, h_run], h_before⟩

/-- **RR response time on any well-formed stream** is the CPU time it gives the jobs ahead
of the job, in the state after the step that releases it (`remainingSlicesAhead`). -/
theorem rr_hasResponseTime_remainingSlicesAhead {quantum : ℕ} (hq : 0 < quantum)
    {arrival_stream : ℕ → List AperiodicProcess} (h_wf : WellFormedStream arrival_stream)
    {p : AperiodicProcess} {a : ℕ} (hp : p ∈ arrival_stream a) :
    HasResponseTime (scheduleOfRun (runRR quantum arrival_stream)) p
      (remainingSlicesAhead quantum (runStepsRR quantum arrival_stream a) p) := by
  rw [HasResponseTime, h_wf.consistent p a hp]
  exact rr_isFirstDispatchAt_add_remainingSlicesAhead hq h_wf hp

/-! ## The textbook bound: at most one quantum per job ahead -/

/-- A sum of slices is at most one quantum per job. -/
theorem sum_map_min_quantum_le (quantum : ℕ) (l : List AperiodicProcess) :
    (l.map fun q => min quantum q.remaining).sum ≤ l.length * quantum := by
  induction l with
  | nil => simp
  | cons q l ih =>
    have := Nat.min_le_left quantum q.remaining
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    omega

/-- **Each job ahead gets at most one quantum** before job `p`: the running job the rest of
its slice, each queued job one slice. -/
theorem remainingSlicesAhead_le_length_jobsAhead_mul_quantum (quantum : ℕ) (rs : RRState)
    (p : AperiodicProcess) :
    remainingSlicesAhead quantum rs p ≤ (jobsAhead rs.sched p).length * quantum := by
  unfold remainingSlicesAhead jobsAhead
  split_ifs
  · simp
  · have h_sum := sum_map_min_quantum_le quantum (rs.sched.ready.takeWhile (·.id ≠ p.id))
    cases rs.sched.running with
    | none => simpa using h_sum
    | some x =>
      have := Nat.min_le_left (quantum - rs.ticksUsed) x.remaining
      simp only [Option.map_some, Option.getD_some, Option.toList_some, List.length_append,
        List.length_singleton, Nat.add_mul, Nat.one_mul]
      omega

/-- **RR response time is at most one quantum per job ahead.** With a positive quantum, on a
well-formed stream, the response time of job `p`, released at time `a`, is at most the
number of jobs ahead of it after step `a` (the running one and those queued before it)
times the quantum. -/
theorem rr_hasResponseTime_le_length_jobsAhead_mul_quantum {quantum : ℕ} (hq : 0 < quantum)
    {arrival_stream : ℕ → List AperiodicProcess} (h_wf : WellFormedStream arrival_stream)
    {p : AperiodicProcess} {a : ℕ} (hp : p ∈ arrival_stream a) {r : ℕ}
    (h : HasResponseTime (scheduleOfRun (runRR quantum arrival_stream)) p r) :
    r ≤ (jobsAhead (runRR quantum arrival_stream a) p).length * quantum := by
  rw [h.unique (rr_hasResponseTime_remainingSlicesAhead hq h_wf hp), runRR_apply]
  exact remainingSlicesAhead_le_length_jobsAhead_mul_quantum quantum _ p

/-- **The jobs ahead are other released jobs.** On a well-formed stream, after the step that
releases job `p`, fewer jobs are ahead of `p` under RR than have been released: the jobs
ahead and `p` are released jobs (`system_provenance`) with distinct ids
(`inSystem_ids_nodup`). -/
theorem rr_length_jobsAhead_le {quantum : ℕ} {arrival_stream : ℕ → List AperiodicProcess}
    (h_wf : WellFormedStream arrival_stream) {p : AperiodicProcess} {a : ℕ}
    (hp : p ∈ arrival_stream a) :
    (jobsAhead (runRR quantum arrival_stream a) p).length ≤
      (arrivedBy arrival_stream a).length - 1 := by
  rw [runRR_apply]
  rcases RRStarvation.arrived_is_ready_or_running arrival_stream a quantum p hp h_wf with
    ⟨pre, suf, h_ready, -⟩ | h_run
  · obtain ⟨x, h_run⟩ := RRStarvation.ready_nonempty_implies_running_nonempty arrival_stream a
      quantum (by simp [h_ready])
    obtain ⟨hx, h_pre⟩ := rr_ids_ahead_ne h_wf h_run h_ready
    have h_ahead : jobsAhead (runStepsRR quantum arrival_stream a).sched p = x :: pre := by
      rw [jobsAhead, if_neg (by simpa [h_run] using hx), h_run, h_ready,
        takeWhile_append_cons (by simpa using h_pre) (by simp)]
      rfl
    have h_nodup := ids_nodup_of_running_of_ready_eq ((runRR_conservesJobsAtEveryStep
      quantum arrival_stream).inSystem_ids_nodup h_wf a) h_run h_ready
    -- `x`, `p` and the jobs of `pre` have the ids of released jobs
    have h_prov := RRStarvation.system_provenance arrival_stream a quantum
    have h_sub : (x :: p :: pre).map (·.id) ⊆ (arrivedBy arrival_stream a).map (·.id) := by
      intro i hi
      simp only [List.map_cons, List.mem_cons, List.mem_map] at hi
      rcases hi with rfl | rfl | ⟨q, hq, rfl⟩
      · obtain ⟨s, hs, q₀, hq₀, h_id⟩ := h_prov.2.1 x h_run
        exact List.mem_map.mpr ⟨q₀, mem_arrivedBy.mpr ⟨s, hs, hq₀⟩, h_id⟩
      · exact List.mem_map_of_mem (mem_arrivedBy.mpr ⟨a, le_rfl, hp⟩)
      · obtain ⟨s, hs, q₀, hq₀, h_id⟩ := h_prov.1 q (by rw [h_ready]; simp [hq])
        exact List.mem_map.mpr ⟨q₀, mem_arrivedBy.mpr ⟨s, hs, hq₀⟩, h_id⟩
    have h_len := h_nodup.length_le_of_subset h_sub
    simp only [List.length_map, List.length_cons] at h_len
    rw [h_ahead, List.length_cons]
    omega
  · rw [jobsAhead, if_pos (by simp [h_run])]
    exact Nat.zero_le _

/-- **The textbook Round Robin guarantee.** With a positive quantum, on a well-formed stream,
a job waits at most one quantum for each other job released by its arrival: if `n` jobs have
been released by time `a`, a job released at time `a` has response time at most
`(n - 1) * quantum`.  The textbook `n` counts the jobs in the system, which here is at most
the jobs released by time `a`; the sharp form counts only the jobs ahead of the job
(`rr_hasResponseTime_le_length_jobsAhead_mul_quantum`). -/
theorem rr_hasResponseTime_le_length_arrivedBy_sub_one_mul_quantum {quantum : ℕ}
    (hq : 0 < quantum) {arrival_stream : ℕ → List AperiodicProcess}
    (h_wf : WellFormedStream arrival_stream) {p : AperiodicProcess} {a : ℕ}
    (hp : p ∈ arrival_stream a) {r : ℕ}
    (h : HasResponseTime (scheduleOfRun (runRR quantum arrival_stream)) p r) :
    r ≤ ((arrivedBy arrival_stream a).length - 1) * quantum :=
  (rr_hasResponseTime_le_length_jobsAhead_mul_quantum hq h_wf hp h).trans
    (Nat.mul_le_mul_right _ (rr_length_jobsAhead_le h_wf hp))

/-! ## Sanity checks -/

/-- Under RR with quantum 2, `lateArrivalsStream` gives job 3 response time 2: after step 2 job 2
has just been dispatched (job 1 was preempted behind job 3), so only job 2's first slice,
`min 2 2`, is ahead of job 3 (`rr_isFirstDispatchAt_add_remainingSlicesAhead`). -/
example :
    remainingSlicesAhead 2 (runStepsRR 2 lateArrivalsStream 2) ⟨3, 2, 1, 1, by omega⟩ = 2 ∧
    IsFirstDispatchAt (scheduleOfRun (runRR 2 lateArrivalsStream)) 3 4 := by
  unfold IsFirstDispatchAt
  decide

/-- A preemption inside the counted slices: under RR with quantum 2 on
`longJobThenTwoUnitJobsStream`, after step 1 job 1 has used 1 tick of its slice and has 4
left, and jobs 2 and 3 wait.  Job 3's response time is `min (2 - 1) 4 + min 2 1 = 2`: job 1
is preempted in step 2 behind job 3, job 2 completes in step 3, and job 3 is dispatched
then. -/
example :
    remainingSlicesAhead 2 (runStepsRR 2 longJobThenTwoUnitJobsStream 1)
      ⟨3, 1, 1, 1, by omega⟩ = 2 ∧
    IsFirstDispatchAt (scheduleOfRun (runRR 2 longJobThenTwoUnitJobsStream)) 3 3 := by
  unfold IsFirstDispatchAt
  decide

end ResponseTime

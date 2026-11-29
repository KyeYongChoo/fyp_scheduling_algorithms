/-
Copyright (c) 2026 Choo Kye Yong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Choo Kye Yong
-/
import FypSchedulingAlgorithms.AperiodicSchedulers.Schedule
-- `Nat.find`, for `exists_isFirstDispatchAt_le`
import Mathlib.Data.Nat.Find

/-!
# What response time is

*Response time* is the time from a job's arrival until it first gets the CPU.  It is a
property of a schedule (`Schedule`), so it means the same thing for every scheduler: a run
follows the schedule `scheduleOfRun run` (`runSchedule step` for a step function), and Round
Robin's run `runRR quantum` is a run like any other.

**The definition** (`IsFirstDispatchAt σ i t`): schedule `σ` puts job `i` on the CPU after
step `t`, and never before.  It is a predicate, not a function: a schedule that never runs
job `i` (a starving one) has no first dispatch.  A schedule that runs job `i` at all has one,
at the least step at which it runs it (`exists_isFirstDispatchAt_le`), and it is unique
(`IsFirstDispatchAt.unique`).  Equivalently, job `i` is on the CPU after step `t` and has had
no ticks before it (`isFirstDispatchAt_iff_ticksBefore_eq_zero`).

By the tick convention (`Step`) a job released at time `r` can be on the CPU after step `r`
at the earliest, and then gets its first tick in step `r + 1`.  So job `p` has **response
time** `r` (`HasResponseTime σ p r`) when `σ` first dispatches it after step
`p.arrival + r`; response time 0 means it is put on the CPU in the step that releases it.
On a batch (`AllArrivalsAtZero`) every arrival is 0, so a job's response time is the step
at which it is first dispatched (`hasResponseTime_iff_of_arrival_eq_zero`).  A job has a
response time exactly when it is first dispatched no earlier than its arrival
(`exists_hasResponseTime_iff_exists_arrival_le_isFirstDispatchAt`), so a schedule that runs
job `p`, and never before `p.arrival`, gives it one
(`exists_arrival_le_isFirstDispatchAt_of_eq_some`).

The per-scheduler results are in `RRResponseTime` and `FCFSResponseTime`: on every
well-formed stream every job has a response time under RR and under FCFS, and on a batch
there are exact formulas for it.
-/

namespace ResponseTime

/-- `σ` first puts job `i` on the CPU after step `t`: it holds the CPU then, and never before. -/
def IsFirstDispatchAt (σ : Schedule) (i t : ℕ) : Prop :=
  σ t = some i ∧ ∀ t' < t, σ t' ≠ some i

/-- **A job is first dispatched at most once**: two first-dispatch steps of the same job in
the same schedule are equal. -/
theorem IsFirstDispatchAt.unique {σ : Schedule} {i t t' : ℕ} (h : IsFirstDispatchAt σ i t)
    (h' : IsFirstDispatchAt σ i t') : t = t' := by
  rcases Nat.lt_trichotomy t t' with h_lt | h_eq | h_gt
  · exact absurd h.1 (h'.2 t h_lt)
  · exact h_eq
  · exact absurd h'.1 (h.2 t' h_gt)

/-- A first dispatch is a step at which the job holds the CPU without having had any tick
before. -/
theorem isFirstDispatchAt_iff_ticksBefore_eq_zero (σ : Schedule) (i t : ℕ) :
    IsFirstDispatchAt σ i t ↔ σ t = some i ∧ ticksBefore σ i t = 0 := by
  -- want to show:
  -- (σ t = some i ∧ ∀ t' < t, σ t' ≠ some i) ↔ (σ t = some i ∧ ticksBefore σ i t = 0)
  apply and_congr_right
  -- ⊢ σ t = some i → ((∀ (t' : ℕ), t' < t → σ t' ≠ some i) ↔ ticksBefore σ i t = 0)
  -- strip away ⊢ σ t = some i using refine, use ⟨... , ...⟩ as constructor for ↔
  refine fun _ => ⟨ticksBefore_eq_zero, ?_⟩
  refine fun h t' ht' h_eq => ?_
  unfold ticksBefore at h
  rw [List.countP_eq_zero] at h
  exact h t' (List.mem_range.mpr ht') (by simpa using h_eq)

/-- Job `p` has **response time** `r` under `σ`: `σ` first puts it on the CPU after step
`p.arrival + r`, i.e. `r` steps after the step that releases it. -/
def HasResponseTime (σ : Schedule) (p : AperiodicProcess) (r : ℕ) : Prop :=
  IsFirstDispatchAt σ p.id (p.arrival + r)

/-- A job has at most one response time. -/
theorem HasResponseTime.unique {σ : Schedule} {p : AperiodicProcess} {r r' : ℕ}
    (h : HasResponseTime σ p r) (h' : HasResponseTime σ p r') : r = r' := by
  have := IsFirstDispatchAt.unique h h'
  omega

/-- For a job that arrives at time 0, as in a batch, the response time is the step at which
it is first dispatched. -/
theorem hasResponseTime_iff_of_arrival_eq_zero (σ : Schedule) {p : AperiodicProcess}
    (h_arrival : p.arrival = 0) (r : ℕ) :
    HasResponseTime σ p r ↔ IsFirstDispatchAt σ p.id r := by
  rw [HasResponseTime, h_arrival, Nat.zero_add]

/-! ## Existence -/

/-- **A job that runs has a first dispatch**: if `σ` puts job `i` on the CPU after step `t`,
then it first does so after some step `t₀ ≤ t` (the least step at which `i` holds the CPU). -/
theorem exists_isFirstDispatchAt_le {σ : Schedule} {i t : ℕ} (h : σ t = some i) :
    ∃ t₀ ≤ t, IsFirstDispatchAt σ i t₀ := by
  have h_ex : ∃ t, σ t = some i := ⟨t, h⟩
  exact ⟨Nat.find h_ex, Nat.find_min' h_ex h, Nat.find_spec h_ex,
    fun t' ht' => Nat.find_min h_ex ht'⟩

/-- A job has a response time exactly when it is first dispatched no earlier than its
arrival. -/
theorem exists_hasResponseTime_iff_exists_arrival_le_isFirstDispatchAt (σ : Schedule)
    (p : AperiodicProcess) :
    (∃ r, HasResponseTime σ p r) ↔ ∃ t, p.arrival ≤ t ∧ IsFirstDispatchAt σ p.id t := by
  constructor
  · rintro ⟨r, h⟩
    exact ⟨p.arrival + r, Nat.le_add_right _ _, h⟩
  · rintro ⟨t, h_le, h⟩
    refine ⟨t - p.arrival, ?_⟩
    rwa [HasResponseTime, Nat.add_sub_cancel' h_le]

/-- **A job that runs, and never before its arrival, is first dispatched no earlier than its
arrival** (so it has a response time): if `σ` puts job `p` on the CPU after some step, and
only ever after steps no earlier than `p.arrival`, then `σ` first dispatches `p` after some
step `t₀ ≥ p.arrival`.  Schedulers supply the second hypothesis from their provenance
invariant (everything on the CPU was released, by id) and the stream's well-formedness. -/
theorem exists_arrival_le_isFirstDispatchAt_of_eq_some {σ : Schedule} {p : AperiodicProcess}
    {t : ℕ} (h_runs : σ t = some p.id)
    (h_not_before_arrival : ∀ t', σ t' = some p.id → p.arrival ≤ t') :
    ∃ t₀, p.arrival ≤ t₀ ∧ IsFirstDispatchAt σ p.id t₀ := by
  obtain ⟨t₀, -, h⟩ := exists_isFirstDispatchAt_le h_runs
  exact ⟨t₀, h_not_before_arrival t₀ h.1, h⟩

/-! ## Sample streams

Small well-formed streams with late arrivals, for the sanity checks (by `decide`) of the
response-time formulas in `FCFSResponseTime` and `RRResponseTime`. -/

/-- Job 1 (burst 3) at time 0, job 2 (burst 2) at time 1, job 3 (burst 1) at time 2, and
job 4 (burst 1) at time 10, when the CPU is idle again. -/
def lateArrivalsStream : ℕ → List AperiodicProcess
  | 0 => [⟨1, 0, 3, 3, by omega⟩]
  | 1 => [⟨2, 1, 2, 2, by omega⟩]
  | 2 => [⟨3, 2, 1, 1, by omega⟩]
  | 10 => [⟨4, 10, 1, 1, by omega⟩]
  | _ => []

/-- A long job, then two unit jobs behind it: job 1 (burst 5) at time 0, jobs 2 and 3
(burst 1) at time 1. -/
def longJobThenTwoUnitJobsStream : ℕ → List AperiodicProcess
  | 0 => [⟨1, 0, 5, 5, by omega⟩]
  | 1 => [⟨2, 1, 1, 1, by omega⟩, ⟨3, 1, 1, 1, by omega⟩]
  | _ => []

end ResponseTime

/-
Copyright (c) 2026 Choo Kye Yong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Choo Kye Yong
-/
import FypSchedulingAlgorithms.PeriodicSchedulers.EDFOptimality
import FypSchedulingAlgorithms.PeriodicSchedulers.UtilizationBound

/-!
# EDF never misses a deadline iff the utilisation is at most 1

Liu and Layland (1973), the EDF half of their paper: for synchronous periodic tasks with
implicit deadlines (`D = T`), Earliest Deadline First meets every deadline exactly when the
**utilisation** `U = Σ C_i / T_i` is at most 1.

**Statement.**  Task ids are distinct throughout.

* **Sufficiency.**  If `0 < D ≤ T` for every task and the **density** `Σ C_i / D_i` is at
  most 1, `stepEDF` never lists a missed deadline
  (`edf_missedDeadlines_eq_nil_of_density_le_one`).  With `D = T` density is utilisation
  (`edf_missedDeadlines_eq_nil_of_utilization_le_one`).  With `D < T` the utilisation form is
  false (`edf_misses_shortDeadlines`, `UtilizationBoundWitnesses`).
* **Necessity, for every schedule.**  If `D ≤ T` for every task and the utilisation exceeds
  1, every admissible schedule is late at every positive common multiple of the periods
  (`lateAt_commonMultiple_of_one_lt_utilization`), so all of them are late at one same time
  (`exists_everyAdmissibleScheduleLateAt_of_one_lt_utilization`).
* **Together**, for `D = T` and positive periods: `stepEDF` misses at no step iff `U ≤ 1`
  (`edf_missedDeadlines_eq_nil_atEveryStep_iff_utilization_le_one`), and some admissible
  schedule is late at no time iff `U ≤ 1`
  (`exists_isAdmissible_not_lateAt_atEveryTime_iff_utilization_le_one`).

**How.**  Fix a time `d` and look only at the jobs with absolute deadline at most `d`.  Let
`windowDue tasks a n d` be the work they release at the times `a, …, a + n - 1`.  A job
released at `a + i` is due by `d` iff `i < d + 1 - a - D`, so the window splits into one
`wsum` per task (`windowDue_eq`), which both directions use.

* **Sufficiency.**  EDF's **busy period for `d`**: for every step `t` there is a start `s`
  with `s + k = t` such that the work due after step `t` plus the `k` ticks since `s` is at
  most the work released since `s` (`exists_edf_workDue_add_le_windowDue`), because EDF's
  tick lowers the work due by one while any is due (`edf_workAfter_le`).  At `t = d` a task
  releases at most `k · C / D` of that work (`ceilDiv_mul_deadline_le`), so the work still
  due at `d` plus `k` is at most `k` times the density, hence at most `k`: nothing is due.
  `edf_optimal` alone would not do, as it needs a schedule that is never late to compare with.
* **Necessity.**  A tick lowers the work due by at most one (`workDue_sub_one_le`), so the
  work released by `t` is at most the work still due plus `t`
  (`windowDue_le_workDue_add`).  At a common multiple `H` of the periods, task `τ` has
  released at least `H / T · C` with deadline at most `H`
  (`div_mul_burst_le_wsum`), in total at least `H · U > H`: some work is still due.
-/

namespace Periodic

open PreemptiveRuns

/-! ## Released work with deadline at most `d` -/

/-- The work released at the times `a, …, a + n - 1` by jobs with absolute deadline
`≤ d`. -/
def windowDue (tasks : List PeriodicProcess) (a n d : ℕ) : ℕ :=
  ((List.range n).map fun i => workReleased tasks (a + i) d).sum

/-- One more step, one more release. -/
theorem windowDue_succ (tasks : List PeriodicProcess) (a n d : ℕ) :
    windowDue tasks a (n + 1) d = windowDue tasks a n d + workReleased tasks (a + n) d := by
  simp [windowDue, List.range_succ]

/-- The work released at time `t` with absolute deadline `≤ d`, task by task. -/
theorem workReleased_eq (tasks : List PeriodicProcess) (t d : ℕ) :
    workReleased tasks t d =
      (tasks.map fun τ =>
        if t + τ.deadline ≤ d then (if t % τ.period = 0 then τ.burst else 0) else 0).sum := by
  unfold workReleased releasedOf PeriodicProcess.releasesAt
  induction tasks with
  | nil => rfl
  | cons τ L ih =>
    by_cases h1 : t % τ.period = 0 <;> by_cases h2 : t + τ.deadline ≤ d <;>
      simpa [h1, h2, absDeadline, List.filter_cons] using ih

/-- **The window, task by task.**  A job released at `a + i` is due by `d` iff
`i < d + 1 - a - D`, so each task releases its work of a window of that length, cut at
`n`. -/
theorem windowDue_eq (tasks : List PeriodicProcess) (a n d : ℕ) :
    windowDue tasks a n d =
      (tasks.map fun τ =>
        wsum τ.period τ.burst a (min n (d + 1 - a - τ.deadline))).sum := by
  induction n with
  | zero => simp [windowDue, wsum_zero_len]
  | succ n ih =>
    rw [windowDue_succ, ih, workReleased_eq, ← sum_map_add_eq]
    refine congrArg List.sum (List.map_congr_left fun τ _ => ?_)
    by_cases h : a + n + τ.deadline ≤ d
    · rw [if_pos h, min_eq_left (by omega), min_eq_left (by omega), wsum_succ]
    · rw [if_neg h, min_eq_right (by omega), min_eq_right (by omega), Nat.add_zero]

/-! ## Sufficiency: density at most 1 -/

/-- **EDF's busy period for `d`.**  For every step `t` there is a start `s = t - k` such
that the work due by `d` after step `t`, plus the `k` ticks since `s`, is at most the work
due by `d` released at the times `s, …, t`: EDF spent each of those ticks on it. -/
theorem exists_edf_workDue_add_le_windowDue {tasks : List PeriodicProcess}
    (h_ids : (tasks.map PeriodicProcess.id).Nodup) (d t : ℕ) :
    ∃ s k, s + k = t ∧
      workDue tasks (runSchedule stepEDF tasks) t d + k ≤ windowDue tasks s (k + 1) d := by
  have h_adm : IsAdmissible tasks (runSchedule stepEDF tasks) :=
    runSchedule_stepPreemptive_isAdmissible _ h_ids
  induction t with
  | zero =>
    refine ⟨0, 0, rfl, ?_⟩
    have h0 : workDue tasks (runSchedule stepEDF tasks) 0 d = workReleased tasks 0 d :=
      workOf_zero
    simp [windowDue, h0]
  | succ t ih =>
    obtain ⟨s, k, rfl, h_le⟩ := ih
    have h_tick := edf_workAfter_le h_ids (s + k) d
    rw [workDue_succ h_adm]
    by_cases h0 : workAfter tasks (runSchedule stepEDF tasks) (s + k) d = 0
    · -- nothing left: a new busy period starts with the releases of this step
      exact ⟨s + k + 1, 0, rfl, by simp [windowDue, h0]⟩
    · refine ⟨s, k + 1, by omega, ?_⟩
      rw [windowDue_succ, ← Nat.add_assoc s k 1]
      omega

/-- **Counting jobs due in a busy period**: with `0 < D ≤ T`, the `⌈(L + 1 - D) / T⌉` jobs a
task can release and have due within `L` steps take up at most `L` steps of deadlines. -/
theorem ceilDiv_mul_deadline_le {T D : ℕ} (hD : 0 < D) (hDT : D ≤ T) (L : ℕ) :
    (L + 1 - D) ⌈/⌉ T * D ≤ L := by
  rcases Nat.lt_or_ge L D with h | h
  · rw [show L + 1 - D = 0 by omega]
    simp
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Nat.ceilDiv_eq_add_pred_div, show D + m + 1 - D + T - 1 = m + T by omega,
      Nat.add_div_right _ (hD.trans_le hDT), Nat.succ_mul]
    have := (Nat.mul_le_mul_left (m / T) hDT).trans (Nat.div_mul_le_self m T)
    omega

/-- **The density bound for EDF, schedule form.**  With distinct task ids and `0 < D ≤ T`,
if the density `Σ C / D` is at most 1, EDF's schedule is never late. -/
theorem edf_not_lateAt_of_density_le_one {tasks : List PeriodicProcess}
    (h_ids : (tasks.map PeriodicProcess.id).Nodup) (h_D : ∀ τ ∈ tasks, 0 < τ.deadline)
    (h_DT : ∀ τ ∈ tasks, τ.deadline ≤ τ.period) (h_density : density tasks ≤ 1) (t : ℕ) :
    ¬ LateAt tasks (runSchedule stepEDF tasks) t := by
  rw [lateAt_iff_workDue_pos]
  obtain ⟨s, k, hsk, h_le⟩ := exists_edf_workDue_add_le_windowDue h_ids t t
  -- the busy period released at most `k · density` of the work due by `t`
  have h_window : (windowDue tasks s (k + 1) t : ℝ) ≤ k * density tasks := by
    rw [windowDue_eq, Nat.cast_list_sum, List.map_map, density, ← List.sum_map_mul_left]
    refine List.sum_le_sum fun τ hτ => ?_
    have hD := h_D τ hτ
    have hDT := h_DT τ hτ
    have h_jobs := ceilDiv_mul_deadline_le hD hDT k
    have h_wsum : wsum τ.period τ.burst s (min (k + 1) (t + 1 - s - τ.deadline)) ≤
        (k + 1 - τ.deadline) ⌈/⌉ τ.period * τ.burst := by
      rw [show min (k + 1) (t + 1 - s - τ.deadline) = k + 1 - τ.deadline by omega,
        ← wsum_zero_eq_ceilDiv_mul (hD.trans_le hDT)]
      exact wsum_le_wsum_zero _ _ _ _
    rw [Function.comp_apply, ← mul_div_assoc, le_div_iff₀ (by exact_mod_cast hD)]
    have : wsum τ.period τ.burst s (min (k + 1) (t + 1 - s - τ.deadline)) * τ.deadline ≤
        k * τ.burst :=
      calc _ ≤ (k + 1 - τ.deadline) ⌈/⌉ τ.period * τ.burst * τ.deadline :=
            Nat.mul_le_mul_right _ h_wsum
        _ = (k + 1 - τ.deadline) ⌈/⌉ τ.period * τ.deadline * τ.burst := Nat.mul_right_comm _ _ _
        _ ≤ k * τ.burst := Nat.mul_le_mul_right _ h_jobs
    exact_mod_cast this
  have h_k : (k : ℝ) * density tasks ≤ k := mul_le_of_le_one_right k.cast_nonneg h_density
  have : windowDue tasks s (k + 1) t ≤ k := by exact_mod_cast h_window.trans h_k
  omega

/-- **The density bound for EDF.**  With distinct task ids and `0 < D ≤ T`, if the density
`Σ C / D` is at most 1, `stepEDF` never misses a deadline. -/
theorem edf_missedDeadlines_eq_nil_of_density_le_one {tasks : List PeriodicProcess}
    (h_ids : (tasks.map PeriodicProcess.id).Nodup) (h_D : ∀ τ ∈ tasks, 0 < τ.deadline)
    (h_DT : ∀ τ ∈ tasks, τ.deadline ≤ τ.period) (h_density : density tasks ≤ 1) (t : ℕ) :
    PeriodicProcess.missedDeadlines (runSteps (PeriodicProcess.releasesAt tasks) stepEDF t) =
      [] := by
  by_contra h
  exact edf_not_lateAt_of_density_le_one h_ids h_D h_DT h_density t
    ((missedDeadlines_ne_nil_iff_preemptive _ h_ids t).mp h)

/-- **The utilisation bound for EDF** (Liu and Layland 1973).  With distinct task ids,
implicit deadlines (`D = T`) and positive periods, if the utilisation `Σ C / T` is at most
1, `stepEDF` never misses a deadline. -/
theorem edf_missedDeadlines_eq_nil_of_utilization_le_one {tasks : List PeriodicProcess}
    (h_ids : (tasks.map PeriodicProcess.id).Nodup) (h_T : ∀ τ ∈ tasks, 0 < τ.period)
    (h_DT : ∀ τ ∈ tasks, τ.deadline = τ.period) (h_util : utilization tasks ≤ 1) (t : ℕ) :
    PeriodicProcess.missedDeadlines (runSteps (PeriodicProcess.releasesAt tasks) stepEDF t) =
      [] :=
  edf_missedDeadlines_eq_nil_of_density_le_one h_ids (fun τ hτ => (h_DT τ hτ) ▸ h_T τ hτ)
    (fun τ hτ => (h_DT τ hτ).le) (density_eq_utilization h_DT ▸ h_util) t

/-! ## Necessity: utilisation above 1 -/

/-- **A schedule does at most one unit of work per tick**: the work due by `d` released by
time `t` is at most what is still due after step `t` plus the `t` ticks so far. -/
theorem windowDue_le_workDue_add {tasks : List PeriodicProcess}
    (h_ids : (tasks.map PeriodicProcess.id).Nodup) {σ : PSchedule}
    (h_adm : IsAdmissible tasks σ) (t d : ℕ) :
    windowDue tasks 0 (t + 1) d ≤ workDue tasks σ t d + t := by
  induction t with
  | zero =>
    have h0 : workDue tasks σ 0 d = workReleased tasks 0 d := workOf_zero
    simp [windowDue, h0]
  | succ t ih =>
    have h_tick := workDue_sub_one_le h_ids σ t d
    rw [windowDue_succ, workDue_succ h_adm, Nat.zero_add]
    omega

/-- **Work due by `H`**: with `D ≤ T`, a task has released at least `⌊H / T⌋` jobs with
deadline at most `H`. -/
theorem div_mul_burst_le_wsum {T D : ℕ} (hT : 0 < T) (hDT : D ≤ T) (H C : ℕ) :
    H / T * C ≤ wsum T C 0 (H + 1 - D) := by
  rw [wsum_zero_eq_ceilDiv_mul hT, Nat.ceilDiv_eq_add_pred_div]
  exact Nat.mul_le_mul_right _ (Nat.div_le_div_right (by omega))

/-- **Utilisation above 1 defeats every schedule at every common multiple of the periods.**
With distinct task ids and `D ≤ T`, if the utilisation exceeds 1 and `H > 0` is a multiple
of every period, every admissible schedule is late at `H`. -/
theorem lateAt_commonMultiple_of_one_lt_utilization {tasks : List PeriodicProcess}
    (h_ids : (tasks.map PeriodicProcess.id).Nodup)
    (h_DT : ∀ τ ∈ tasks, τ.deadline ≤ τ.period) (h_util : 1 < utilization tasks)
    {H : ℕ} (hH : 0 < H) (h_div : ∀ τ ∈ tasks, τ.period ∣ H) {σ : PSchedule}
    (h_adm : IsAdmissible tasks σ) : LateAt tasks σ H := by
  rw [lateAt_iff_workDue_pos]
  -- the work due by `H` is at least `H · U`
  have h_window : (H : ℝ) * utilization tasks ≤ windowDue tasks 0 (H + 1) H := by
    rw [windowDue_eq, Nat.cast_list_sum, List.map_map, utilization, ← List.sum_map_mul_left]
    refine List.sum_le_sum fun τ hτ => ?_
    have hT : 0 < τ.period := Nat.pos_of_dvd_of_pos (h_div τ hτ) hH
    rw [Function.comp_apply, min_eq_right (by omega), Nat.sub_zero, ← mul_div_assoc,
      mul_div_right_comm, ← Nat.cast_div (h_div τ hτ) (by exact_mod_cast hT.ne')]
    exact_mod_cast div_mul_burst_le_wsum hT (h_DT τ hτ) H τ.burst
  have h_H : (H : ℝ) < H * utilization tasks :=
    lt_mul_of_one_lt_right (by exact_mod_cast hH) h_util
  have h_lt : H < windowDue tasks 0 (H + 1) H := by exact_mod_cast h_H.trans_le h_window
  have := windowDue_le_workDue_add h_ids h_adm H H
  omega

/-- **Utilisation above 1 defeats every schedule.**  With distinct task ids, positive
periods and `D ≤ T`, if the utilisation exceeds 1, there is a time at which every admissible
schedule is late, the same time for all of them: the product of the periods. -/
theorem exists_everyAdmissibleScheduleLateAt_of_one_lt_utilization
    {tasks : List PeriodicProcess} (h_ids : (tasks.map PeriodicProcess.id).Nodup)
    (h_T : ∀ τ ∈ tasks, 0 < τ.period) (h_DT : ∀ τ ∈ tasks, τ.deadline ≤ τ.period)
    (h_util : 1 < utilization tasks) :
    ∃ t, ∀ σ, IsAdmissible tasks σ → LateAt tasks σ t :=
  ⟨(tasks.map PeriodicProcess.period).prod, fun _ h_adm =>
    lateAt_commonMultiple_of_one_lt_utilization h_ids h_DT h_util
      (List.prod_pos (by simpa using h_T))
      (fun _ hτ => List.dvd_prod (List.mem_map_of_mem hτ)) h_adm⟩

/-! ## The exact test -/

/-- **EDF never misses a deadline iff the utilisation is at most 1** (Liu and Layland 1973).
With distinct task ids, implicit deadlines (`D = T`) and positive periods, the run of
`stepEDF` lists no missed deadline at any step iff `Σ C / T ≤ 1`. -/
theorem edf_missedDeadlines_eq_nil_atEveryStep_iff_utilization_le_one
    {tasks : List PeriodicProcess} (h_ids : (tasks.map PeriodicProcess.id).Nodup)
    (h_T : ∀ τ ∈ tasks, 0 < τ.period) (h_DT : ∀ τ ∈ tasks, τ.deadline = τ.period) :
    (∀ t, PeriodicProcess.missedDeadlines
        (runSteps (PeriodicProcess.releasesAt tasks) stepEDF t) = []) ↔
      utilization tasks ≤ 1 := by
  refine ⟨fun h => ?_, edf_missedDeadlines_eq_nil_of_utilization_le_one h_ids h_T h_DT⟩
  by_contra h_util
  obtain ⟨t, ht⟩ := exists_everyAdmissibleScheduleLateAt_of_one_lt_utilization h_ids h_T
    (fun τ hτ => (h_DT τ hτ).le) (not_le.mp h_util)
  exact (missedDeadlines_ne_nil_iff_preemptive _ h_ids t).mpr
    (ht _ (runSchedule_stepPreemptive_isAdmissible _ h_ids)) (h t)

/-- **A task set can be scheduled iff its utilisation is at most 1.**  With distinct task
ids, implicit deadlines (`D = T`) and positive periods, some admissible schedule is late at
no time iff `Σ C / T ≤ 1`.  EDF's schedule is then one. -/
theorem exists_isAdmissible_not_lateAt_atEveryTime_iff_utilization_le_one
    {tasks : List PeriodicProcess} (h_ids : (tasks.map PeriodicProcess.id).Nodup)
    (h_T : ∀ τ ∈ tasks, 0 < τ.period) (h_DT : ∀ τ ∈ tasks, τ.deadline = τ.period) :
    (∃ σ, IsAdmissible tasks σ ∧ ∀ t, ¬ LateAt tasks σ t) ↔ utilization tasks ≤ 1 := by
  rw [← edf_missedDeadlines_eq_nil_atEveryStep_iff_utilization_le_one h_ids h_T h_DT]
  constructor
  · rintro ⟨σ, h_adm, h_never⟩
    exact edf_never_late h_ids h_adm h_never
  · exact fun h => ⟨runSchedule stepEDF tasks, runSchedule_stepPreemptive_isAdmissible _ h_ids,
      fun t h_late => (missedDeadlines_ne_nil_iff_preemptive _ h_ids t).mpr h_late (h t)⟩

end Periodic

/-
Copyright (c) 2026 Choo Kye Yong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Choo Kye Yong
-/
import FypSchedulingAlgorithms.PeriodicSchedulers.LiuLaylandBound.UtilizationBound
import FypSchedulingAlgorithms.PeriodicSchedulers.EDFOptimality.EDFOptimality
import FypSchedulingAlgorithms.PeriodicSchedulers.SampleTaskSets

/-!
# Witnesses for the Liu–Layland bound

* **With `D < T` the utilisation form fails, for every scheduler**, on
  `SampleTaskSets.shortDeadlinesLowUtilization` (two tasks, `C = 1`, `D = 1`, `T = 4`).
  Its utilisation `1/2` is at most `liuLaylandBound 2 = 2 (√2 - 1)`
  (`utilization_shortDeadlines_le_liuLaylandBound`), yet `stepDM` and `stepEDF` both list
  a missed deadline after step 1 (`dm_misses_shortDeadlines`,
  `edf_misses_shortDeadlines`), and by EDF's optimality every admissible schedule is late
  at time 1 (`lateAt_one_of_isAdmissible_shortDeadlines`).  Its density is 2, above the
  bound (`liuLaylandBound_lt_density_shortDeadlines`), as the density form
  (`dm_missedDeadlines_eq_nil_of_density_le_liuLaylandBound`) requires.
* **The bound is sufficient, not necessary**: on `SampleTaskSets.harmonicFullUtilization`
  (periods 2 and 4, `D = T`, utilisation 1) the utilisation exceeds `liuLaylandBound 2`
  (`liuLaylandBound_lt_utilization_harmonic`), yet `stepRMS` never misses a deadline
  (`rms_never_misses_harmonic`, by the first-job test).  Other task sets of utilisation just
  above the bound do fail, so it cannot be raised (`UtilizationBoundTight`).
-/

namespace Periodic

open PreemptiveRuns SampleTaskSets

/-- `√2` lies between `5/4` and `3/2`. -/
theorem five_div_four_le_sqrt_two_and_sqrt_two_lt_three_div_two :
    (5 / 4 : ℝ) ≤ √2 ∧ √2 < 3 / 2 := by
  constructor
  · rw [Real.le_sqrt (by norm_num) (by norm_num)]
    norm_num
  · rw [Real.sqrt_lt' (by norm_num)]
    norm_num

/-! ## With `D < T` the utilisation form fails -/

/-- The utilisation of `shortDeadlinesLowUtilization`, `1/2`, is at most the 2-task
bound. -/
theorem utilization_shortDeadlines_le_liuLaylandBound :
    utilization shortDeadlinesLowUtilization ≤
      liuLaylandBound shortDeadlinesLowUtilization.length := by
  have h := five_div_four_le_sqrt_two_and_sqrt_two_lt_three_div_two.1
  rw [show shortDeadlinesLowUtilization.length = 2 from rfl, liuLaylandBound_two]
  norm_num [utilization, shortDeadlinesLowUtilization]
  linarith

/-- The density of `shortDeadlinesLowUtilization`, 2, exceeds the 2-task bound. -/
theorem liuLaylandBound_lt_density_shortDeadlines :
    liuLaylandBound shortDeadlinesLowUtilization.length <
      density shortDeadlinesLowUtilization := by
  have h := five_div_four_le_sqrt_two_and_sqrt_two_lt_three_div_two.2
  rw [show shortDeadlinesLowUtilization.length = 2 from rfl, liuLaylandBound_two]
  norm_num [density, shortDeadlinesLowUtilization]
  linarith

/-- **DM misses a deadline on `shortDeadlinesLowUtilization`**: after step 1 the run lists
the first job of task 2. -/
theorem dm_misses_shortDeadlines :
    PeriodicProcess.missedDeadlines
      (runSteps (PeriodicProcess.releasesAt shortDeadlinesLowUtilization) stepDM 1) ≠ [] := by
  decide

/-- **EDF misses a deadline on `shortDeadlinesLowUtilization`**, after step 1. -/
theorem edf_misses_shortDeadlines :
    PeriodicProcess.missedDeadlines
      (runSteps (PeriodicProcess.releasesAt shortDeadlinesLowUtilization) stepEDF 1) ≠ [] := by
  decide

/-- **No schedule helps**: every admissible schedule of `shortDeadlinesLowUtilization` is
late at time 1 (EDF's optimality, `edf_optimal`). -/
theorem lateAt_one_of_isAdmissible_shortDeadlines {σ : PSchedule}
    (h_adm : IsAdmissible shortDeadlinesLowUtilization σ) :
    LateAt shortDeadlinesLowUtilization σ 1 :=
  edf_optimal (by decide) h_adm 1 edf_misses_shortDeadlines

/-- **With `D < T` the utilisation form of the Liu–Layland bound fails**: a task set with
distinct ids and `0 < D ≤ T`, whose utilisation is at most `liuLaylandBound n`, on which
every admissible schedule is late at some time, the same time for all of them. -/
theorem exists_utilization_le_liuLaylandBound_and_everyAdmissibleScheduleLateAtSomeTime :
    ∃ tasks : List PeriodicProcess, (tasks.map PeriodicProcess.id).Nodup ∧
      (∀ τ ∈ tasks, 0 < τ.deadline ∧ τ.deadline ≤ τ.period) ∧
      utilization tasks ≤ liuLaylandBound tasks.length ∧
      ∃ t, ∀ σ, IsAdmissible tasks σ → LateAt tasks σ t :=
  ⟨shortDeadlinesLowUtilization, by decide, by decide,
    utilization_shortDeadlines_le_liuLaylandBound, 1,
    fun _ h_adm => lateAt_one_of_isAdmissible_shortDeadlines h_adm⟩

/-! ## The bound is sufficient, not necessary -/

/-- The utilisation of `harmonicFullUtilization`, 1, exceeds the 2-task bound. -/
theorem liuLaylandBound_lt_utilization_harmonic :
    liuLaylandBound harmonicFullUtilization.length < utilization harmonicFullUtilization := by
  have h := five_div_four_le_sqrt_two_and_sqrt_two_lt_three_div_two.2
  rw [show harmonicFullUtilization.length = 2 from rfl, liuLaylandBound_two]
  norm_num [utilization, harmonicFullUtilization]
  linarith

/-- **RMS never misses a deadline on `harmonicFullUtilization`**, at any step: the periods
are distinct and `D = T`, so the first-job test applies, and both first jobs meet their
deadlines. -/
theorem rms_never_misses_harmonic (t : ℕ) :
    PeriodicProcess.missedDeadlines
      (runSteps (PeriodicProcess.releasesAt harmonicFullUtilization) stepRMS t) = [] :=
  (rm_firstJob_test (by decide) (by decide) (by decide)).mpr (by decide) t

end Periodic

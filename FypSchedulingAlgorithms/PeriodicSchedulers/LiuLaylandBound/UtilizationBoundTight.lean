/-
Copyright (c) 2026 Choo Kye Yong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Choo Kye Yong
-/
import FypSchedulingAlgorithms.PeriodicSchedulers.LiuLaylandBound.UtilizationBound
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# The Liu–Layland utilisation bound is tight

No utilisation bound for Rate Monotonic that depends only on the number of tasks `n` is
larger than `liuLaylandBound n = n (2^{1/n} - 1)`.  Xu and Zhan, *Rate monotonic scheduling
re-analysed* (Inf. Process. Lett. 110, 2010, 226–231), state this in Theorems 3 and 5.  It is
implicit in Liu and Layland (1973), whose Theorem 5 gives the bound as the least utilisation
of a task set that fully utilises the processor.

**Statement.**  Take `n > 0` tasks with distinct ids, positive periods and `D = T`.

* For every `B` above `liuLaylandBound n` there is such a task set with utilisation below
  `B` on which `stepRMS` misses a deadline at some step
  (`exists_utilization_lt_and_rms_misses_atSomeStep`).
* So `stepRMS` meets every deadline on every such task set with utilisation at most `B`
  (`RMSMeetsEveryDeadlineOnEveryTaskSetUpToUtilization n B`) iff `B ≤ liuLaylandBound n`
  (`rmsMeetsEveryDeadlineOnEveryTaskSetUpToUtilization_iff_le_liuLaylandBound`), and
  `liuLaylandBound n` is the greatest `B` with that property
  (`isGreatest_liuLaylandBound`).
* The negation, `RMSMissesOnSomeTaskSetUpToUtilization n B`, holds iff
  `liuLaylandBound n < B` (`rmsMissesOnSomeTaskSetUpToUtilization_iff_liuLaylandBound_lt`).

This is about bounds in `n` alone.  A task set above the bound can still succeed under RMS
(`rms_never_misses_harmonic`, `UtilizationBoundWitnesses`).

**How.**  The task sets come from a strictly increasing `v : ℕ → ℕ`: task `l < n` has period
`v l` and burst `v (l + 1) - v l` (`consecutiveGapTasks`).  So each burst but the last is the
gap to the next period, and the last exceeds `2 v_0 - v_{n-1}` when `2 v_0 < v_n`.  These
are the bursts of Xu and Zhan's `S₄`, and the demand argument below is that of their Lemma 3.
They also ask for period ratios below 2, which is not needed here.  They use rational bursts
and periods, and AM–GM with no explicit family; the periods close to a geometric progression
and the limit are added here, modelled on Liu and Layland's eq. (6), which amounts to
`T_m / T_j = 2^{(m-j)/m}`.

* **RMS misses if `2 v_0 < v_n`** (`rms_misses_consecutiveGapTasks_atSomeStep`).  Take a
  time `e` in `(0, v_{n-1}]` and the least `m` with `e ≤ v_m`.  By `e` every task has
  released a job, and the tasks below `m` at least two.  The bursts telescope, so the demand of the
  last task at `e` is at least `(v_n - v_0) + (v_m - v_0) > v_m ≥ e`
  (`lt_timeDemand_consecutiveGapTasks`).  So the last task fails the time-demand test, which
  is exact here (`timeDemand_le_of_never_late`).
* **The utilisation tends to the bound.**  Let `r = 2^{1/n}` and `v_l = ⌊N r^l⌋ + l`
  (`nearGeometricPeriods`).  Then `v_0 = N` and `v_n = 2 N + n > 2 v_0`, and the `+ l` makes
  `v` strictly increasing for every `N`.  The utilisation is
  `Σ_{l < n} (v_{l+1} / v_l - 1)`, and as `N → ∞` each ratio tends to `r`, so the sum tends to
  `n (r - 1) = liuLaylandBound n < B` (`tendsto_utilization_nearGeometricTasks`).  Some `N`
  gives a utilisation below `B`.
-/

namespace Periodic

open PreemptiveRuns Filter Topology

/-! ## Task sets on which RMS misses -/

/-- The task set of a strictly increasing `v`: for each `l < n`, task `l` has period and
deadline `v l`, and its burst is the gap `v (l + 1) - v l` to the next value. -/
def consecutiveGapTasks {v : ℕ → ℕ} (hv : StrictMono v) (n : ℕ) : List PeriodicProcess :=
  (List.range n).map fun l =>
    { id := l, arrival := 0, period := v l, burst := v (l + 1) - v l, deadline := v l,
      remaining := v (l + 1) - v l,
      burst_exceed_zero := Nat.sub_pos_of_lt (hv l.lt_succ_self) }

section ConsecutiveGapTasks

variable {v : ℕ → ℕ} (hv : StrictMono v) (n : ℕ)

/-- There are `n` tasks. -/
@[simp] theorem length_consecutiveGapTasks : (consecutiveGapTasks hv n).length = n := by
  simp [consecutiveGapTasks]

/-- The task ids are `0, …, n - 1`, so they are distinct. -/
theorem nodup_ids_consecutiveGapTasks :
    ((consecutiveGapTasks hv n).map PeriodicProcess.id).Nodup := by
  rw [consecutiveGapTasks, List.map_map]
  exact (List.map_id (List.range n)).symm ▸ List.nodup_range

/-- The deadlines are implicit: `D = T`. -/
theorem deadline_eq_period_consecutiveGapTasks :
    ∀ τ ∈ consecutiveGapTasks hv n, τ.deadline = τ.period := by
  simp [consecutiveGapTasks]

/-- The periods are positive when `v 0` is. -/
theorem period_pos_consecutiveGapTasks (h0 : 0 < v 0) :
    ∀ τ ∈ consecutiveGapTasks hv n, 0 < τ.period := by
  simpa [consecutiveGapTasks] using fun l _ => h0.trans_le (hv.monotone l.zero_le)

/-- The periods are distinct, so RM's priorities are strict on the tasks. -/
theorem eq_of_neg_period_eq_consecutiveGapTasks :
    ∀ τ ∈ consecutiveGapTasks hv n, ∀ τ' ∈ consecutiveGapTasks hv n,
      -(τ.period : ℤ) = -(τ'.period : ℤ) → τ = τ' := by
  intro τ hτ τ' hτ' h
  obtain ⟨l, -, rfl⟩ := List.mem_map.mp hτ
  obtain ⟨l', -, rfl⟩ := List.mem_map.mp hτ'
  obtain rfl : l = l' := hv.injective (by simpa using h)
  rfl

/-- The utilisation is the sum of the gaps over the values. -/
theorem utilization_consecutiveGapTasks :
    utilization (consecutiveGapTasks hv n) =
      ∑ l ∈ Finset.range n, ((v (l + 1) - v l : ℕ) : ℝ) / v l := by
  rw [utilization, consecutiveGapTasks, List.map_map]
  rfl

variable {n}

/-- **The last task fails the time-demand test**: if `2 v_0 < v_n`, the RM time demand of the
task with the longest period exceeds `e` at every `e ∈ (0, v_{n-1}]`. -/
theorem lt_timeDemand_consecutiveGapTasks (h0 : 0 < v 0) (h_two : 2 * v 0 < v n)
    {k : PeriodicProcess} (hk : k.period = v (n - 1)) {e : ℕ} (he : 0 < e)
    (hek : e ≤ v (n - 1)) :
    e < timeDemand (consecutiveGapTasks hv n) (fun p => -(p.period : ℤ)) k e := by
  have hn : 0 < n := Nat.pos_of_ne_zero fun h => by subst h; omega
  -- every task is at least as urgent as `k`
  have h_all : (consecutiveGapTasks hv n).filter
      (fun τ => decide (-(k.period : ℤ) ≤ -(τ.period : ℤ))) = consecutiveGapTasks hv n := by
    refine List.filter_eq_self.mpr fun τ hτ => ?_
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hτ
    have := hv.monotone (show l ≤ n - 1 by have := List.mem_range.mp hl; omega)
    simpa [hk] using this
  have h_demand : timeDemand (consecutiveGapTasks hv n) (fun p => -(p.period : ℤ)) k e =
      ∑ l ∈ Finset.range n, e ⌈/⌉ v l * (v (l + 1) - v l) := by
    rw [timeDemand, h_all, consecutiveGapTasks, List.map_map]
    rfl
  -- `m`: the first task whose period is at least `e`
  have h_ex : ∃ m, e ≤ v m := ⟨n - 1, hek⟩
  set m := Nat.find h_ex
  have hm : e ≤ v m := Nat.find_spec h_ex
  have hmn : m ≤ n := (Nat.find_min' h_ex hek).trans (Nat.sub_le n 1)
  -- the tasks below `m` have released at least two jobs, the others at least one
  have h_jobs : ∀ l, (1 + if l < m then 1 else 0) ≤ e ⌈/⌉ v l := by
    intro l
    have hvl : 0 < v l := h0.trans_le (hv.monotone l.zero_le)
    have h_cover := (ceilDiv_le_iff_le_mul hvl).mp (le_refl (e ⌈/⌉ v l))
    split_ifs with h
    · have : v l < e := not_le.mp (Nat.find_min h_ex h)
      by_contra h_lt
      have := h_cover.trans (Nat.mul_le_mul_left (v l) (show e ⌈/⌉ v l ≤ 1 by omega))
      omega
    · by_contra h_lt
      rw [show e ⌈/⌉ v l = 0 by omega] at h_cover
      omega
  -- the bursts telescope
  have h_sum : (v n - v 0) + (v m - v 0) ≤
      ∑ l ∈ Finset.range n, e ⌈/⌉ v l * (v (l + 1) - v l) := by
    have h_below : ∑ l ∈ Finset.range n, (if l < m then v (l + 1) - v l else 0) = v m - v 0 := by
      rw [← Finset.sum_range_tsub hv.monotone m, ← Finset.sum_filter]
      congr 1
      ext l
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    rw [← h_below, ← Finset.sum_range_tsub hv.monotone n, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun l _ => ?_
    refine le_trans (le_of_eq ?_) (Nat.mul_le_mul_right _ (h_jobs l))
    split_ifs <;> ring
  have := hv.monotone m.zero_le
  omega

/-- **RMS misses a deadline** on the task set of `v` at some step, if `0 < v_0` and
`2 v_0 < v_n`: the task with the longest period fails the time-demand test. -/
theorem rms_misses_consecutiveGapTasks_atSomeStep (h0 : 0 < v 0) (h_two : 2 * v 0 < v n) :
    ∃ t, PeriodicProcess.missedDeadlines
      (runSteps (PeriodicProcess.releasesAt (consecutiveGapTasks hv n)) stepRMS t) ≠ [] := by
  by_contra h_none
  push Not at h_none
  have hn : 0 < n := Nat.pos_of_ne_zero fun h => by subst h; omega
  obtain ⟨e, he, heD, h_le⟩ := timeDemand_le_of_never_late fixedPriority_rms
    (nodup_ids_consecutiveGapTasks hv n) (eq_of_neg_period_eq_consecutiveGapTasks hv n)
    (period_pos_consecutiveGapTasks hv n h0)
    (fun τ hτ => (deadline_eq_period_consecutiveGapTasks hv n τ hτ).le) h_none _
    (List.mem_map_of_mem (List.mem_range.mpr (Nat.sub_lt hn one_pos)))
  exact absurd h_le (not_le.mpr (lt_timeDemand_consecutiveGapTasks hv h0 h_two rfl he heD))

end ConsecutiveGapTasks

/-! ## Periods close to a geometric progression -/

/-- Natural numbers close to `N, N r, N r², …`: `⌊N r^l⌋ + l`.  The `+ l` makes them strictly
increasing for `1 ≤ r` (`strictMono_nearGeometricPeriods`). -/
noncomputable def nearGeometricPeriods (r : ℝ) (N l : ℕ) : ℕ := ⌊r ^ l * N⌋₊ + l

/-- For `1 ≤ r` the periods are strictly increasing. -/
theorem strictMono_nearGeometricPeriods {r : ℝ} (hr : 1 ≤ r) (N : ℕ) :
    StrictMono (nearGeometricPeriods r N) := by
  refine strictMono_nat_of_lt_succ fun l => Nat.add_lt_add_of_le_of_lt ?_ l.lt_succ_self
  exact Nat.floor_le_floor
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hr l.le_succ) N.cast_nonneg)

/-- The shortest period is `N`. -/
theorem nearGeometricPeriods_zero (r : ℝ) (N : ℕ) : nearGeometricPeriods r N 0 = N := by
  simp [nearGeometricPeriods]

/-- If `r^n = 2`, the periods reach `2 N + n` at `n`. -/
theorem nearGeometricPeriods_of_pow_eq_two {r : ℝ} {n : ℕ} (hr : r ^ n = 2) (N : ℕ) :
    nearGeometricPeriods r N n = 2 * N + n := by
  rw [nearGeometricPeriods, hr, show (2 : ℝ) * N = (2 * N : ℕ) by push_cast; rfl, Nat.floor_natCast]

/-- The `l`-th period over `N` tends to `r^l` as `N → ∞`. -/
theorem tendsto_nearGeometricPeriods_div {r : ℝ} (hr : 0 ≤ r) (l : ℕ) :
    Tendsto (fun N : ℕ => (nearGeometricPeriods r N l : ℝ) / N) atTop (𝓝 (r ^ l)) := by
  have h_floor := (tendsto_nat_floor_mul_div_atTop (pow_nonneg hr l)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have h_shift := tendsto_const_div_atTop_nhds_zero_nat (l : ℝ)
  simpa [nearGeometricPeriods, add_div] using h_floor.add h_shift

/-- The gap after the `l`-th period over that period tends to `r - 1` as `N → ∞`. -/
theorem tendsto_nearGeometricPeriods_gap_div {r : ℝ} (hr : 1 ≤ r) (l : ℕ) :
    Tendsto (fun N : ℕ => ((nearGeometricPeriods r N (l + 1) - nearGeometricPeriods r N l : ℕ) : ℝ)
      / nearGeometricPeriods r N l) atTop (𝓝 (r - 1)) := by
  have hr0 : 0 < r := one_pos.trans_le hr
  have h_ratio := ((tendsto_nearGeometricPeriods_div hr0.le (l + 1)).div
    (tendsto_nearGeometricPeriods_div hr0.le l) (pow_pos hr0 l).ne').sub_const 1
  rw [pow_succ, mul_div_cancel_left₀ _ (pow_pos hr0 l).ne'] at h_ratio
  refine h_ratio.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  have h_mono := strictMono_nearGeometricPeriods hr N
  have h_pos : 0 < nearGeometricPeriods r N l :=
    (nearGeometricPeriods_zero r N ▸ hN).trans_le (h_mono.monotone l.zero_le)
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have h_pos' : (nearGeometricPeriods r N l : ℝ) ≠ 0 := by exact_mod_cast h_pos.ne'
  rw [Pi.div_apply, div_div_div_cancel_right₀ hN', Nat.cast_sub (h_mono l.lt_succ_self).le,
    sub_div, div_self h_pos']

/-- **The utilisation tends to `n (r - 1)`** as `N → ∞`. -/
theorem tendsto_utilization_nearGeometricTasks {r : ℝ} (hr : 1 ≤ r) (n : ℕ) :
    Tendsto (fun N => utilization
      (consecutiveGapTasks (strictMono_nearGeometricPeriods hr N) n)) atTop
      (𝓝 (n * (r - 1))) := by
  simp only [utilization_consecutiveGapTasks]
  have h := tendsto_finsetSum (Finset.range n) fun l _ =>
    tendsto_nearGeometricPeriods_gap_div hr l
  rwa [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h

/-! ## The bound is tight -/

/-- **The Liu–Layland bound is tight** (Xu and Zhan 2010, Theorems 3 and 5; implicit in Liu
and Layland 1973).  For `n > 0` and every `B` above `liuLaylandBound n`, there are `n` tasks
with distinct ids, positive periods and `D = T`, of utilisation below `B`, on which `stepRMS`
misses a deadline at some step. -/
theorem exists_utilization_lt_and_rms_misses_atSomeStep {n : ℕ} (hn : 0 < n) {B : ℝ}
    (hB : liuLaylandBound n < B) :
    ∃ tasks : List PeriodicProcess, tasks.length = n ∧
      (tasks.map PeriodicProcess.id).Nodup ∧ (∀ τ ∈ tasks, 0 < τ.period) ∧
      (∀ τ ∈ tasks, τ.deadline = τ.period) ∧ utilization tasks < B ∧
      ∃ t, PeriodicProcess.missedDeadlines
        (runSteps (PeriodicProcess.releasesAt tasks) stepRMS t) ≠ [] := by
  set r : ℝ := 2 ^ ((1 : ℝ) / n) with hr_def
  have hr : 1 ≤ r := Real.one_le_rpow one_le_two (by positivity)
  have hrn : r ^ n = 2 := by
    rw [hr_def, ← Real.rpow_natCast, ← Real.rpow_mul zero_le_two,
      one_div_mul_cancel (by exact_mod_cast hn.ne'), Real.rpow_one]
  obtain ⟨N, h_util, hN⟩ := (((tendsto_utilization_nearGeometricTasks hr n).eventually_lt_const
    hB).and (eventually_gt_atTop 0)).exists
  have h_mono := strictMono_nearGeometricPeriods hr N
  have h0 := nearGeometricPeriods_zero r N
  have h_last := nearGeometricPeriods_of_pow_eq_two hrn N
  exact ⟨consecutiveGapTasks h_mono n, length_consecutiveGapTasks h_mono n,
    nodup_ids_consecutiveGapTasks h_mono n, period_pos_consecutiveGapTasks h_mono n (by omega),
    deadline_eq_period_consecutiveGapTasks h_mono n, h_util,
    rms_misses_consecutiveGapTasks_atSomeStep h_mono (by omega) (by omega)⟩

/-- `B` is a **utilisation bound for RMS on `n` tasks**: on every set of `n` tasks with
distinct ids, positive periods, `D = T` and utilisation at most `B`, `stepRMS` misses no
deadline at any step.  With no tasks there is no deadline to miss, so every `B` is a bound for
`n = 0`; this is why the theorems below need `0 < n`. -/
def RMSMeetsEveryDeadlineOnEveryTaskSetUpToUtilization (n : ℕ) (B : ℝ) : Prop :=
  ∀ tasks : List PeriodicProcess, tasks.length = n →
    (tasks.map PeriodicProcess.id).Nodup → (∀ τ ∈ tasks, 0 < τ.period) →
    (∀ τ ∈ tasks, τ.deadline = τ.period) → utilization tasks ≤ B →
    ∀ t, PeriodicProcess.missedDeadlines
      (runSteps (PeriodicProcess.releasesAt tasks) stepRMS t) = []

/-- `B` is **not** a utilisation bound for RMS on `n` tasks: on some set of `n` tasks with
distinct ids, positive periods, `D = T` and utilisation at most `B`, `stepRMS` misses a
deadline at some step. -/
def RMSMissesOnSomeTaskSetUpToUtilization (n : ℕ) (B : ℝ) : Prop :=
  ∃ tasks : List PeriodicProcess, tasks.length = n ∧
    (tasks.map PeriodicProcess.id).Nodup ∧ (∀ τ ∈ tasks, 0 < τ.period) ∧
    (∀ τ ∈ tasks, τ.deadline = τ.period) ∧ utilization tasks ≤ B ∧
    ∃ t, PeriodicProcess.missedDeadlines
      (runSteps (PeriodicProcess.releasesAt tasks) stepRMS t) ≠ []

/-- Not meeting every deadline on every task set up to utilisation `B` is missing one on some
such task set. -/
theorem not_rmsMeetsEveryDeadlineOnEveryTaskSetUpToUtilization_iff {n : ℕ} {B : ℝ} :
    ¬ RMSMeetsEveryDeadlineOnEveryTaskSetUpToUtilization n B ↔
      RMSMissesOnSomeTaskSetUpToUtilization n B := by
  unfold RMSMeetsEveryDeadlineOnEveryTaskSetUpToUtilization RMSMissesOnSomeTaskSetUpToUtilization
  push Not
  rfl

/-- **The utilisation bounds for RMS are the numbers up to the Liu–Layland bound**, for
`n > 0` tasks. -/
theorem rmsMeetsEveryDeadlineOnEveryTaskSetUpToUtilization_iff_le_liuLaylandBound {n : ℕ}
    (hn : 0 < n) {B : ℝ} :
    RMSMeetsEveryDeadlineOnEveryTaskSetUpToUtilization n B ↔ B ≤ liuLaylandBound n := by
  constructor
  · intro h
    by_contra hB
    obtain ⟨tasks, h_len, h_ids, h_T, h_DT, h_util, t, ht⟩ :=
      exists_utilization_lt_and_rms_misses_atSomeStep hn (not_le.mp hB)
    exact ht (h tasks h_len h_ids h_T h_DT h_util.le t)
  · rintro hB tasks rfl h_ids h_T h_DT h_util
    exact rm_missedDeadlines_eq_nil_of_utilization_le_liuLaylandBound h_ids h_T h_DT
      (h_util.trans hB)

/-- **RMS misses a deadline on some set of `n > 0` tasks of utilisation at most `B` iff `B` is
above the Liu–Layland bound.** -/
theorem rmsMissesOnSomeTaskSetUpToUtilization_iff_liuLaylandBound_lt {n : ℕ} (hn : 0 < n)
    {B : ℝ} : RMSMissesOnSomeTaskSetUpToUtilization n B ↔ liuLaylandBound n < B := by
  rw [← not_rmsMeetsEveryDeadlineOnEveryTaskSetUpToUtilization_iff,
    rmsMeetsEveryDeadlineOnEveryTaskSetUpToUtilization_iff_le_liuLaylandBound hn, not_le]

/-- **`liuLaylandBound n` is the greatest utilisation bound for RMS on `n > 0` tasks.** -/
theorem isGreatest_liuLaylandBound {n : ℕ} (hn : 0 < n) :
    IsGreatest {B : ℝ | RMSMeetsEveryDeadlineOnEveryTaskSetUpToUtilization n B}
      (liuLaylandBound n) := by
  have h_iff := @rmsMeetsEveryDeadlineOnEveryTaskSetUpToUtilization_iff_le_liuLaylandBound n hn
  exact ⟨h_iff.mpr le_rfl, fun _ hB => h_iff.mp hB⟩

end Periodic

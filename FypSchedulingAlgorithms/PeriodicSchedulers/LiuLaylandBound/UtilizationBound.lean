/-
Copyright (c) 2026 Choo Kye Yong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Choo Kye Yong
-/
import FypSchedulingAlgorithms.PeriodicSchedulers.LiuLaylandBound.TimeDemand
import FypSchedulingAlgorithms.PeriodicSchedulers.LiuLaylandBound.LiuLaylandArithmetic

/-!
# The Liu–Layland utilisation bound

Liu and Layland (1973): for `n` synchronous periodic tasks with implicit deadlines
(`D = T`), if the **utilisation** `U = Σ C_i / T_i` is at most `n (2^{1/n} - 1)`
(`liuLaylandBound n`), then Rate Monotonic meets every deadline.

**Statement.**  With `D < T` the utilisation form is false (two tasks with `C = 1`,
`D = 1`, `T = 4` have `U = 1/2`, within the bound, but both need the CPU in the same tick;
`UtilizationBoundWitnesses`), so the general
theorem uses the **density** `Σ C_i / D_i` instead.  Let `g` be a fixed priority whose
level sets are deadline-closed (a task at least as urgent under `g` has a deadline no
longer; DM always, RM when `D = T`), task ids distinct, `0 < D ≤ T` for every task.  If
the density is at most `liuLaylandBound n` (`n` the number of tasks), then
`stepPreemptive g` is never late (`never_late_of_density_le_liuLaylandBound`, on runs
`missedDeadlines_eq_nil_of_density_le_liuLaylandBound`).  Ties are allowed.  Corollaries:
`stepDM` under the density bound (`dm_missedDeadlines_eq_nil_of_density_le_liuLaylandBound`)
and the Liu–Layland theorem, `stepRMS` under the utilisation bound with `D = T`
(`rm_missedDeadlines_eq_nil_of_utilization_le_liuLaylandBound`).  No larger bound in `n` alone
works (`UtilizationBoundTight`).  For `stepEDF` the bound is 1 (`EDFUtilizationBound`).

**How.**  By the time-demand test (`never_late_of_timeDemand`), it suffices that every
task `k` has some `e ∈ (0, D_k]` with `timeDemand tasks g k e ≤ e`.  Deadline closure puts
`g`'s level set of `k` inside `S = {τ : D_τ ≤ D_k}`, whose demand is DM's
(`timeDemand_le_timeDemand_dm`).  Suppose DM's demand exceeds `e` at every
`e ∈ (0, D_k]`.

* **Period scaling.**  For `τ ∈ S` double `D_τ` as often as it stays at most `D_k`:
  `x_τ = 2^{a_τ} D_τ ≤ D_k < 2 x_τ` (`scaledDeadline`), and scale the burst with it,
  `c_τ = 2^{a_τ} C_τ`, so `c_τ / x_τ = C_τ / D_τ`.  At `e = x_j`, task `τ` releases
  `⌈x_j / T_τ⌉ C_τ ≤ ⌈x_j / D_τ⌉ C_τ ≤ (if x_τ < x_j then 2 else 1) c_τ`
  (`ceilDiv_mul_burst_le`), so `x_j < Σ_{τ ∈ S} (if x_τ < x_j then 2 else 1) c_τ`.
* **Arithmetic** (`LiuLaylandArithmetic`).  These inequalities force
  `Σ_{τ ∈ S} c_τ / x_τ > liuLaylandBound |S| ≥ liuLaylandBound n`
  (`liuLaylandBound_lt_sum_div_of_forall_lt_demand`), against the density bound.
-/

namespace Periodic

open PreemptiveRuns

/-! ## Utilisation and density -/

/-- The **utilisation** of a task set: `Σ C / T`. -/
noncomputable def utilization (tasks : List PeriodicProcess) : ℝ :=
  (tasks.map fun τ => (τ.burst : ℝ) / τ.period).sum

/-- The **density** of a task set: `Σ C / D`. -/
noncomputable def density (tasks : List PeriodicProcess) : ℝ :=
  (tasks.map fun τ => (τ.burst : ℝ) / τ.deadline).sum

/-- With `D = T`, density is utilisation. -/
theorem density_eq_utilization {tasks : List PeriodicProcess}
    (h_DT : ∀ τ ∈ tasks, τ.deadline = τ.period) : density tasks = utilization tasks := by
  unfold density utilization
  congr 1
  exact List.map_congr_left fun τ hτ => by rw [h_DT τ hτ]

/-! ## Period scaling -/

/-- How often `D` can be doubled and stay at most `L` (for `0 < D ≤ L`). -/
def scaleExp (L D : ℕ) : ℕ := Nat.log 2 (L / D)

/-- The **scaled deadline**: `D` doubled as often as it stays at most `L` (for `0 < D ≤ L`). -/
def scaledDeadline (L D : ℕ) : ℕ := 2 ^ scaleExp L D * D

/-- The scaled deadline of a positive deadline is positive. -/
theorem scaledDeadline_pos {L D : ℕ} (hD : 0 < D) : 0 < scaledDeadline L D :=
  Nat.mul_pos (Nat.two_pow_pos _) hD

/-- The scaled deadline is at most `L`. -/
theorem scaledDeadline_le {L D : ℕ} (hD : 0 < D) (hDL : D ≤ L) : scaledDeadline L D ≤ L := by
  have hq : L / D ≠ 0 := (Nat.div_pos hDL hD).ne'
  calc scaledDeadline L D ≤ L / D * D :=
        Nat.mul_le_mul_right _ (Nat.pow_log_le_self 2 hq)
    _ ≤ L := Nat.div_mul_le_self L D

/-- Doubling once more would exceed `L`. -/
theorem lt_two_mul_scaledDeadline {L D : ℕ} (hD : 0 < D) : L < 2 * scaledDeadline L D := by
  have h_log : L / D < 2 ^ (scaleExp L D + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
  have h_mod := Nat.mod_lt L hD
  have h_div := Nat.div_add_mod L D
  have : D * (L / D + 1) ≤ D * 2 ^ (scaleExp L D + 1) := Nat.mul_le_mul_left _ h_log
  unfold scaledDeadline
  rw [pow_succ] at this
  linarith

/-- **Period scaling, one task.**  Let `0 < D ≤ T` and `e ≤ L`.  In `[0, e)` a task
with period `T`, deadline `D` and burst `C` releases at most
`(if x < e then 2 else 1) · 2^a C`, where `x = 2^a D` is the scaled deadline. -/
theorem ceilDiv_mul_burst_le {L D T C e : ℕ} (hD : 0 < D) (hDT : D ≤ T) (he : e ≤ L) :
    e ⌈/⌉ T * C ≤
      (if scaledDeadline L D < e then 2 else 1) * (2 ^ scaleExp L D * C) := by
  set m := if scaledDeadline L D < e then 2 else 1 with hm
  -- `e ≤ m · x`: one copy of `x` if `e ≤ x`, else two, since `e ≤ L < 2x`
  have h_cover : e ≤ D * (2 ^ scaleExp L D * m) := by
    have h2 := lt_two_mul_scaledDeadline (L := L) hD
    unfold scaledDeadline at h2
    rw [hm]
    split_ifs with h
    · unfold scaledDeadline at h
      linarith
    · unfold scaledDeadline at h
      push Not at h
      linarith
  have h1 : e ⌈/⌉ T ≤ e ⌈/⌉ D :=
    (ceilDiv_le_iff_le_mul (hD.trans_le hDT)).mpr
      (((ceilDiv_le_iff_le_mul hD).mp le_rfl).trans (Nat.mul_le_mul_right _ hDT))
  have h2 : e ⌈/⌉ D ≤ 2 ^ scaleExp L D * m := (ceilDiv_le_iff_le_mul hD).mpr h_cover
  calc e ⌈/⌉ T * C ≤ 2 ^ scaleExp L D * m * C := Nat.mul_le_mul_right _ (h1.trans h2)
    _ = m * (2 ^ scaleExp L D * C) := by ring

/-! ## The bound -/

/-- **Deadline closure bounds the demand by DM's**: if `g`'s level sets are
deadline-closed, the time demand of `k` under `g` is at most that under DM, the demand of
the tasks with deadline at most `D_k`. -/
theorem timeDemand_le_timeDemand_dm {g : PeriodicProcess → ℤ} {tasks : List PeriodicProcess}
    (h_dc : ∀ τ ∈ tasks, ∀ τ' ∈ tasks, g τ ≤ g τ' → τ'.deadline ≤ τ.deadline)
    {k : PeriodicProcess} (hk : k ∈ tasks) (e : ℕ) :
    timeDemand tasks g k e ≤ timeDemand tasks (fun p => -(p.deadline : ℤ)) k e := by
  unfold timeDemand
  have h_eq : tasks.filter (fun τ => decide (g k ≤ g τ)) = tasks.filter
      (fun τ => decide (g k ≤ g τ ∧ -(k.deadline : ℤ) ≤ -(τ.deadline : ℤ))) :=
    List.filter_congr fun τ hτ => decide_eq_decide.mpr
      ⟨fun h => ⟨h, by have := h_dc k hk τ hτ h; omega⟩, And.left⟩
  rw [h_eq]
  exact sum_map_filter_le_of_imp _ _ fun _ h => h.2

/-- **The bound, for DM's demand.**  Let task ids be distinct and `0 < D ≤ T` for every
task.  If the density is at most `liuLaylandBound n` (`n` the number of tasks), every task
`k` has some `e ∈ (0, D_k]` at which DM's time demand of `k` is at most `e`. -/
theorem exists_timeDemand_dm_le_of_density_le {tasks : List PeriodicProcess}
    (h_ids : (tasks.map PeriodicProcess.id).Nodup) (h_D : ∀ τ ∈ tasks, 0 < τ.deadline)
    (h_DT : ∀ τ ∈ tasks, τ.deadline ≤ τ.period)
    (h_density : density tasks ≤ liuLaylandBound tasks.length)
    {k : PeriodicProcess} (hk : k ∈ tasks) :
    ∃ e, 0 < e ∧ e ≤ k.deadline ∧ timeDemand tasks (fun p => -(p.deadline : ℤ)) k e ≤ e := by
  classical
  by_contra h_none
  push Not at h_none
  -- `S`: the tasks with deadline at most `D_k`, as a finset `s`
  set L := k.deadline
  set S := tasks.filter fun τ => -(L : ℤ) ≤ -(τ.deadline : ℤ)
  have h_nodup : tasks.Nodup := List.Nodup.of_map _ h_ids
  have hS_nodup : S.Nodup := h_nodup.filter _
  set s := S.toFinset
  have hS_mem : ∀ τ ∈ S, τ ∈ tasks ∧ τ.deadline ≤ L := fun τ hτ => by
    obtain ⟨h1, h2⟩ := List.mem_filter.mp hτ
    exact ⟨h1, by simp only [decide_eq_true_eq] at h2; omega⟩
  have hk_S : k ∈ S := List.mem_filter.mpr ⟨hk, by simp only [decide_eq_true_eq]; exact le_rfl⟩
  -- scaled deadlines and bursts
  set x : PeriodicProcess → ℕ := fun τ => scaledDeadline L τ.deadline with hx_def
  set c : PeriodicProcess → ℕ := fun τ => 2 ^ scaleExp L τ.deadline * τ.burst with hc_def
  have hx_pos : ∀ τ ∈ S, 0 < x τ := fun τ hτ => scaledDeadline_pos (h_D τ (hS_mem τ hτ).1)
  have hx_le : ∀ τ ∈ S, x τ ≤ L := fun τ hτ =>
    scaledDeadline_le (h_D τ (hS_mem τ hτ).1) (hS_mem τ hτ).2
  have hx_lt : ∀ τ ∈ S, L < 2 * x τ := fun τ hτ =>
    lt_two_mul_scaledDeadline (h_D τ (hS_mem τ hτ).1)
  -- at `e = x_j` the demand exceeds `x_j`, so the scaled demand does
  have h_demand : ∀ j ∈ S,
      x j < ∑ τ ∈ s, (if x τ < x j then 2 else 1) * c τ := by
    intro j hj
    have h := h_none (x j) (hx_pos j hj) (hx_le j hj)
    rw [List.sum_toFinset _ hS_nodup]
    refine h.trans_le (sum_map_le_sum_map _ fun τ hτ => ?_)
    have hτ_mem := (hS_mem τ hτ).1
    exact ceilDiv_mul_burst_le (h_D τ hτ_mem) (h_DT τ hτ_mem) (hx_le j hj)
  -- the arithmetic core, in `ℝ`
  have h_core := liuLaylandBound_lt_sum_div_of_forall_lt_demand (s := s)
    (x := fun τ => (x τ : ℝ)) (c := fun τ => (c τ : ℝ)) ⟨k, List.mem_toFinset.mpr hk_S⟩
    (fun τ hτ => by exact_mod_cast hx_pos τ (List.mem_toFinset.mp hτ))
    (fun τ hτ τ' hτ' => by
      have h1 := hx_le τ (List.mem_toFinset.mp hτ)
      have h2 := hx_lt τ' (List.mem_toFinset.mp hτ')
      exact_mod_cast (by omega : x τ ≤ 2 * x τ'))
    (fun j hj => by
      have h := h_demand j (List.mem_toFinset.mp hj)
      have h' : ((x j : ℕ) : ℝ) < ((∑ τ ∈ s, (if x τ < x j then 2 else 1) * c τ : ℕ) : ℝ) := by
        exact_mod_cast h
      push_cast [Nat.cast_ite] at h'
      simpa only [Nat.cast_lt] using h')
    (n := tasks.length)
    (by rw [List.toFinset_card_of_nodup hS_nodup]; exact List.length_filter_le _ _)
  -- the scaled densities are the densities, and those of `S` are at most the total
  have h_scaled : ∑ τ ∈ s, (c τ : ℝ) / x τ = ∑ τ ∈ s, (τ.burst : ℝ) / τ.deadline := by
    refine Finset.sum_congr rfl fun τ _ => ?_
    simp only [hx_def, hc_def, scaledDeadline]
    push_cast
    exact mul_div_mul_left _ _ (pow_ne_zero _ two_ne_zero)
  have h_sub : ∑ τ ∈ s, (τ.burst : ℝ) / τ.deadline ≤ density tasks := by
    rw [density, ← List.sum_toFinset _ h_nodup]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (fun τ hτ => List.mem_toFinset.mpr (hS_mem τ (List.mem_toFinset.mp hτ)).1)
      fun τ _ _ => by positivity
  linarith

/-- **The density bound passes the time-demand test.**  Let `g` be a fixed priority whose
level sets are deadline-closed, task ids distinct and `0 < D ≤ T` for every task.  If the
density is at most `liuLaylandBound n` (`n` the number of tasks), every task `k` has some
`e ∈ (0, D_k]` with `timeDemand tasks g k e ≤ e`. -/
theorem exists_timeDemand_le_of_density_le {g : PeriodicProcess → ℤ}
    {tasks : List PeriodicProcess} (h_ids : (tasks.map PeriodicProcess.id).Nodup)
    (h_dc : ∀ τ ∈ tasks, ∀ τ' ∈ tasks, g τ ≤ g τ' → τ'.deadline ≤ τ.deadline)
    (h_D : ∀ τ ∈ tasks, 0 < τ.deadline) (h_DT : ∀ τ ∈ tasks, τ.deadline ≤ τ.period)
    (h_density : density tasks ≤ liuLaylandBound tasks.length) :
    ∀ k ∈ tasks, ∃ e, 0 < e ∧ e ≤ k.deadline ∧ timeDemand tasks g k e ≤ e := by
  intro k hk
  obtain ⟨e, he, heD, h_le⟩ := exists_timeDemand_dm_le_of_density_le h_ids h_D h_DT h_density hk
  exact ⟨e, he, heD, (timeDemand_le_timeDemand_dm h_dc hk e).trans h_le⟩

/-- **The density bound, schedule form.**  Let `g` be a fixed priority whose level sets are
deadline-closed, task ids distinct and `0 < D ≤ T` for every task.  If the density
`Σ C / D` is at most `liuLaylandBound n` (`n` the number of tasks), then
`stepPreemptive g` is never late.  Ties in `g` are allowed. -/
theorem never_late_of_density_le_liuLaylandBound {g : PeriodicProcess → ℤ}
    (hg : FixedPriority g) {tasks : List PeriodicProcess}
    (h_ids : (tasks.map PeriodicProcess.id).Nodup)
    (h_dc : ∀ τ ∈ tasks, ∀ τ' ∈ tasks, g τ ≤ g τ' → τ'.deadline ≤ τ.deadline)
    (h_D : ∀ τ ∈ tasks, 0 < τ.deadline) (h_DT : ∀ τ ∈ tasks, τ.deadline ≤ τ.period)
    (h_density : density tasks ≤ liuLaylandBound tasks.length)
    (t : ℕ) : ¬ LateAt tasks (runSchedule (stepPreemptive PeriodicProcess g) tasks) t :=
  never_late_of_timeDemand hg h_ids (fun τ hτ => (h_D τ hτ).trans_le (h_DT τ hτ))
    (exists_timeDemand_le_of_density_le h_ids h_dc h_D h_DT h_density) t

/-- **The density bound, on runs.**  Under the hypotheses of
`never_late_of_density_le_liuLaylandBound`, the run of `stepPreemptive g` lists no missed
deadline at any step. -/
theorem missedDeadlines_eq_nil_of_density_le_liuLaylandBound {g : PeriodicProcess → ℤ}
    (hg : FixedPriority g) {tasks : List PeriodicProcess}
    (h_ids : (tasks.map PeriodicProcess.id).Nodup)
    (h_dc : ∀ τ ∈ tasks, ∀ τ' ∈ tasks, g τ ≤ g τ' → τ'.deadline ≤ τ.deadline)
    (h_D : ∀ τ ∈ tasks, 0 < τ.deadline) (h_DT : ∀ τ ∈ tasks, τ.deadline ≤ τ.period)
    (h_density : density tasks ≤ liuLaylandBound tasks.length)
    (t : ℕ) :
    PeriodicProcess.missedDeadlines
      (runSteps (PeriodicProcess.releasesAt tasks) (stepPreemptive PeriodicProcess g) t) = [] :=
  missedDeadlines_eq_nil_of_timeDemand hg h_ids (fun τ hτ => (h_D τ hτ).trans_le (h_DT τ hτ))
    (exists_timeDemand_le_of_density_le h_ids h_dc h_D h_DT h_density) t

/-- **The density bound for DM.**  With distinct task ids and `0 < D ≤ T`, if the density
is at most `liuLaylandBound n`, `stepDM` never misses a deadline.  Ties in the deadlines
are allowed. -/
theorem dm_missedDeadlines_eq_nil_of_density_le_liuLaylandBound
    {tasks : List PeriodicProcess} (h_ids : (tasks.map PeriodicProcess.id).Nodup)
    (h_D : ∀ τ ∈ tasks, 0 < τ.deadline) (h_DT : ∀ τ ∈ tasks, τ.deadline ≤ τ.period)
    (h_density : density tasks ≤ liuLaylandBound tasks.length) (t : ℕ) :
    PeriodicProcess.missedDeadlines (runSteps (PeriodicProcess.releasesAt tasks) stepDM t) = [] :=
  missedDeadlines_eq_nil_of_density_le_liuLaylandBound fixedPriority_dm h_ids
    (deadlineClosed_dm tasks) h_D h_DT h_density t

/-- **The Liu–Layland theorem** (1973).  With distinct task ids, implicit deadlines
(`D = T`) and positive periods, if the utilisation `Σ C / T` is at most
`liuLaylandBound n = n (2^{1/n} - 1)`, `stepRMS` never misses a deadline.  Ties in the
periods are allowed. -/
theorem rm_missedDeadlines_eq_nil_of_utilization_le_liuLaylandBound
    {tasks : List PeriodicProcess} (h_ids : (tasks.map PeriodicProcess.id).Nodup)
    (h_T : ∀ τ ∈ tasks, 0 < τ.period) (h_DT : ∀ τ ∈ tasks, τ.deadline = τ.period)
    (h_util : utilization tasks ≤ liuLaylandBound tasks.length) (t : ℕ) :
    PeriodicProcess.missedDeadlines (runSteps (PeriodicProcess.releasesAt tasks) stepRMS t) = [] :=
  missedDeadlines_eq_nil_of_density_le_liuLaylandBound fixedPriority_rms h_ids
    (deadlineClosed_rm h_DT) (fun τ hτ => (h_DT τ hτ) ▸ h_T τ hτ) (fun τ hτ => (h_DT τ hτ).le)
    (density_eq_utilization h_DT ▸ h_util) t

end Periodic

/-
Copyright (c) 2026 Choo Kye Yong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Choo Kye Yong
-/
import FypSchedulingAlgorithms.PeriodicSchedulers.FixedPriorityOptimality
import Mathlib.Algebra.Order.Floor.Div

/-!
# The time-demand test for fixed priorities

Lehoczky, Sha and Ding (1989): for synchronous periodic tasks and a fixed priority `g`, the
**time demand** of task `k` at time `e` is the work released in `[0, e)` by the tasks at
least as urgent as `k`,

  `timeDemand tasks g k e = Σ_{τ : g k ≤ g τ} ⌈e / T_τ⌉ · C_τ`

(`e ⌈/⌉ T` is `⌈e / T⌉`).  **Time-demand test:** if every task `k` has some time
`e ∈ (0, D_k]` with `timeDemand tasks g k e ≤ e`, then `stepPreemptive g` is never late.

**Statement.**  For a fixed `g`, distinct task ids and positive periods, the test is
sufficient (`never_late_of_timeDemand`, on runs `missedDeadlines_eq_nil_of_timeDemand`).
Ties in `g` are allowed and `D ≤ T` is not needed.  For `g` strict on the tasks and
`D ≤ T` it is also necessary (`timeDemand_le_of_never_late`), so it is then an exact test
(`timeDemand_test`).

**How.**  Through the level backlog of `FixedPriorityBacklog`:

* the window `[0, e)` releases `⌈e / T⌉ · C` per task (`wsum_zero_eq_ceilDiv_mul`), so the
  window of `k`'s level set is its time demand (`window_levelSet_eq_timeDemand`);
* if `window S 0 e ≤ e` with `e > 0`, then `S` has a drain point in `(0, e]`
  (`exists_drainPoint_of_window_le`): otherwise the backlog stays at least 2 up to step
  `e - 1` while falling by exactly one per step (`levelBacklog_add_eq`), so after step
  `e - 1` it is `window S 0 e - (e - 1) ≤ 1`;
* a drain point of every level set in `(0, D_k]` means never late
  (`never_late_of_drainPoints`, `FixedPriorityOptimality`).

The converse runs R4 (`exists_drainPoint_of_firstJob`) the other way: a drain point
`e ∈ (0, D_k]` gives `window S 0 e ≤ e` (`window_le_of_pre_eq_zero`).
-/

namespace Periodic

open PreemptiveRuns

/-! ## The synchronous window in closed form -/

/-- One more step adds one release when the step falls on a multiple of `T`. -/
theorem ceilDiv_succ {T : ℕ} (hT : 0 < T) (n : ℕ) :
    (n + 1) ⌈/⌉ T = n ⌈/⌉ T + if n % T = 0 then 1 else 0 := by
  rw [Nat.ceilDiv_eq_add_pred_div, Nat.ceilDiv_eq_add_pred_div,
    show n + 1 + T - 1 = n + T by omega, Nat.add_div_right _ hT]
  cases n with
  | zero => simp [Nat.div_eq_of_lt (show T - 1 < T by omega)]
  | succ m =>
    rw [show m + 1 + T - 1 = m + T by omega, Nat.add_div_right _ hT, Nat.succ_div]
    simp only [Nat.dvd_iff_mod_eq_zero]
    split_ifs <;> omega

/-- **Releases in `[0, n)`**: a task with a positive period `T` releases its burst `C` at
the `⌈n / T⌉` multiples of `T` below `n`. -/
theorem wsum_zero_eq_ceilDiv_mul {T : ℕ} (hT : 0 < T) (C n : ℕ) :
    wsum T C 0 n = n ⌈/⌉ T * C := by
  induction n with
  | zero => simp [wsum_zero_len]
  | succ n ih =>
    rw [wsum_succ, ih, ceilDiv_succ hT, Nat.zero_add]
    split_ifs <;> ring

/-! ## The time demand -/

/-- The **time demand** of task `k` at time `e` under `g`: the work the tasks at least as
urgent as `k` release in `[0, e)`, `Σ ⌈e / T_τ⌉ · C_τ`. -/
def timeDemand (tasks : List PeriodicProcess) (g : PeriodicProcess → ℤ) (k : PeriodicProcess)
    (e : ℕ) : ℕ :=
  ((tasks.filter fun τ => g k ≤ g τ).map fun τ => e ⌈/⌉ τ.period * τ.burst).sum

/-- With distinct ids, a task is in `k`'s level set iff it is at least as urgent as `k`. -/
theorem levelSet_id_iff {tasks : List PeriodicProcess}
    (h_ids : (tasks.map PeriodicProcess.id).Nodup) {g : PeriodicProcess → ℤ}
    {k τ : PeriodicProcess} (hτ : τ ∈ tasks) : levelSet tasks g k τ.id ↔ g k ≤ g τ := by
  constructor
  · rintro ⟨τ', hτ', h_id, h_le⟩
    obtain rfl := task_eq_of_id_eq h_ids hτ' hτ h_id
    exact h_le
  · exact fun h => ⟨τ, hτ, rfl, h⟩

/-- **The window of a level set is its time demand**: the work `k`'s level set releases in
`[0, e)`. -/
theorem window_levelSet_eq_timeDemand {tasks : List PeriodicProcess}
    (h_ids : (tasks.map PeriodicProcess.id).Nodup) (h_T : ∀ τ ∈ tasks, 0 < τ.period)
    (g : PeriodicProcess → ℤ) (k : PeriodicProcess) (e : ℕ) :
    window tasks (levelSet tasks g k) 0 e = timeDemand tasks g k e := by
  rw [window_eq, timeDemand,
    List.filter_congr fun τ hτ => decide_eq_decide.mpr (levelSet_id_iff h_ids hτ)]
  exact congrArg List.sum (List.map_congr_left fun τ hτ =>
    wsum_zero_eq_ceilDiv_mul (h_T τ (List.mem_of_mem_filter hτ)) _ _)

/-! ## A drain point from the window -/

/-- **A window that fits gives a drain point**: if the tasks in `S` release at most `e`
units of work in `[0, e)`, with `e > 0`, then `S` has a drain point in `(0, e]`. -/
theorem exists_drainPoint_of_window_le (tasks : List PeriodicProcess) (S : ℕ → Prop)
    [DecidablePred S] {e : ℕ} (he : 0 < e) (h : window tasks S 0 e ≤ e) :
    ∃ e', 0 < e' ∧ e' ≤ e ∧ pre tasks S e' = 0 := by
  by_contra h_none
  push Not at h_none
  -- no drain point in `(0, e]`: the backlog stays at least 2 from step 0 to step `e - 1`
  have h_pos : ∀ j < e, 2 ≤ levelBacklog tasks S j := by
    intro j hj
    have := h_none (j + 1) (by omega) (by omega)
    rw [pre_succ] at this
    omega
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt he
  -- so it falls by exactly one per step: after step `k` it is `window 0 (k + 1) - k ≤ 1`
  have h_eq := levelBacklog_add_eq tasks S (u := 0) (k := k) fun j hj => by
    have := h_pos (0 + j) (by omega)
    omega
  have h_last := h_pos k (by omega)
  simp only [Nat.zero_add, pre_zero] at h_eq h
  omega

/-! ## The time-demand test -/

/-- **The time-demand test, schedule form** (Lehoczky, Sha and Ding 1989).  Let `g` be a
fixed priority, task ids distinct and periods positive.  If every task `k` has some
`e ∈ (0, D_k]` with `timeDemand tasks g k e ≤ e`, then `stepPreemptive g` is never late.
Ties in `g` are allowed, and `D ≤ T` is not needed. -/
theorem never_late_of_timeDemand {g : PeriodicProcess → ℤ} (hg : FixedPriority g)
    {tasks : List PeriodicProcess} (h_ids : (tasks.map PeriodicProcess.id).Nodup)
    (h_T : ∀ τ ∈ tasks, 0 < τ.period)
    (h_demand : ∀ k ∈ tasks, ∃ e, 0 < e ∧ e ≤ k.deadline ∧ timeDemand tasks g k e ≤ e)
    (t : ℕ) : ¬ LateAt tasks (runSchedule (stepPreemptive PeriodicProcess g) tasks) t := by
  refine never_late_of_drainPoints hg h_ids (fun k hk => ?_) t
  obtain ⟨e, he, heD, h_le⟩ := h_demand k hk
  obtain ⟨e', he', he'e, h_pre⟩ := exists_drainPoint_of_window_le tasks _ he
    (by rwa [window_levelSet_eq_timeDemand h_ids h_T])
  exact ⟨e', he', he'e.trans heD, h_pre⟩

/-- **The time-demand test, on runs.**  Under the hypotheses of `never_late_of_timeDemand`,
the run of `stepPreemptive g` lists no missed deadline at any step. -/
theorem missedDeadlines_eq_nil_of_timeDemand {g : PeriodicProcess → ℤ} (hg : FixedPriority g)
    {tasks : List PeriodicProcess} (h_ids : (tasks.map PeriodicProcess.id).Nodup)
    (h_T : ∀ τ ∈ tasks, 0 < τ.period)
    (h_demand : ∀ k ∈ tasks, ∃ e, 0 < e ∧ e ≤ k.deadline ∧ timeDemand tasks g k e ≤ e)
    (t : ℕ) :
    PeriodicProcess.missedDeadlines
      (runSteps (PeriodicProcess.releasesAt tasks) (stepPreemptive PeriodicProcess g) t) = [] := by
  by_contra h
  exact never_late_of_timeDemand hg h_ids h_T h_demand t
    ((missedDeadlines_ne_nil_iff_preemptive g h_ids t).mp h)

/-- **The time-demand test is necessary for strict priorities.**  Let `g` be fixed and
strict on the tasks, periods positive and `D ≤ T`.  If the run of `stepPreemptive g` never
lists a missed deadline, every task `k` has some `e ∈ (0, D_k]` with
`timeDemand tasks g k e ≤ e`: the step at which `k`'s first job finishes (R4). -/
theorem timeDemand_le_of_never_late {g : PeriodicProcess → ℤ} (hg : FixedPriority g)
    {tasks : List PeriodicProcess} (h_ids : (tasks.map PeriodicProcess.id).Nodup)
    (h_strict : ∀ τ ∈ tasks, ∀ τ' ∈ tasks, g τ = g τ' → τ = τ')
    (h_T : ∀ τ ∈ tasks, 0 < τ.period) (h_DT : ∀ τ ∈ tasks, τ.deadline ≤ τ.period)
    (h_g : ∀ t, PeriodicProcess.missedDeadlines
      (runSteps (PeriodicProcess.releasesAt tasks) (stepPreemptive PeriodicProcess g) t) = []) :
    ∀ k ∈ tasks, ∃ e, 0 < e ∧ e ≤ k.deadline ∧ timeDemand tasks g k e ≤ e := by
  intro k hk
  obtain ⟨e, he, heD, h_pre⟩ := exists_drainPoint_of_firstJob hg h_ids h_strict hk
    (fun _ => h_DT k hk) (firstJobs_of_never_late h_ids h_g k hk)
  refine ⟨e, he, heD, ?_⟩
  rw [← window_levelSet_eq_timeDemand h_ids h_T]
  exact window_le_of_pre_eq_zero tasks _ he h_pre

/-- **The exact time-demand test.**  For `g` fixed and strict on the tasks, positive
periods and `D ≤ T`: `stepPreemptive g` never misses a deadline iff every task `k` has
some `e ∈ (0, D_k]` with `timeDemand tasks g k e ≤ e`. -/
theorem timeDemand_test {g : PeriodicProcess → ℤ} (hg : FixedPriority g)
    {tasks : List PeriodicProcess} (h_ids : (tasks.map PeriodicProcess.id).Nodup)
    (h_strict : ∀ τ ∈ tasks, ∀ τ' ∈ tasks, g τ = g τ' → τ = τ')
    (h_T : ∀ τ ∈ tasks, 0 < τ.period) (h_DT : ∀ τ ∈ tasks, τ.deadline ≤ τ.period) :
    (∀ t, PeriodicProcess.missedDeadlines
        (runSteps (PeriodicProcess.releasesAt tasks) (stepPreemptive PeriodicProcess g) t) = []) ↔
      ∀ k ∈ tasks, ∃ e, 0 < e ∧ e ≤ k.deadline ∧ timeDemand tasks g k e ≤ e :=
  ⟨timeDemand_le_of_never_late hg h_ids h_strict h_T h_DT,
    missedDeadlines_eq_nil_of_timeDemand hg h_ids h_T⟩

end Periodic

/-
Copyright (c) 2026 Choo Kye Yong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Choo Kye Yong
-/
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Finset.Sort

/-!
# The arithmetic core of the Liu–Layland bound

Pure real arithmetic, no scheduling.  The **Liu–Layland bound** for `n` tasks is
`liuLaylandBound n = n (2^{1/n} - 1)`: 1 for one task, `2 (√2 - 1) ≈ 0.83` for two,
decreasing towards `ln 2 ≈ 0.69`.

**Statement** (`liuLaylandBound_lt_sum_div_of_forall_lt_demand`).  Let `x_i > 0` and
`c_i` be reals for `i` in a nonempty finite set `s`, with `max x ≤ 2 min x`.  Suppose
that for every `j ∈ s`,

  `x_j < E_j = Σ_{i ∈ s} (if x_i < x_j then 2 else 1) · c_i`.

Then `liuLaylandBound n < Σ_{i ∈ s} c_i / x_i` for every `n ≥ |s|`.  In the scheduling
proof, `x_i` is a scaled deadline, `c_i` the burst scaled with it, and `E_j` bounds the
work released by time `x_j`, so `x_j < E_j` says that `x_j` is not a drain point.  The
`c_i` need not be nonnegative: the identity below is exact.

**How: an LP dual certificate.**  Let `v_0 < … < v_{p-1}` be the distinct values of `x`
(`v` below, from `Finset.orderEmbOfFin`) and put

  `λ_0 = 2/v_{p-1} - 1/v_0`,  `λ_l = 1/v_{l-1} - 1/v_l` for `1 ≤ l < p`

(`liuLaylandWeight`).  They are nonnegative (`max ≤ 2 min` for `λ_0`), and they telescope:
`Σ_l λ_l = 1/v_{p-1}` and `Σ_{l > m} λ_l = 1/v_m - 1/v_{p-1}`.  Write
`E_w = Σ_i (if x_i < w then 2 else 1) · c_i` (so `E_j` above is `E_{x_j}`).  The weight of
`c_i` in `Σ_l λ_l E_{v_l}` is `Σ_l λ_l (if x_i < v_l then 2 else 1) = Σ_l λ_l +
Σ_{v_l > x_i} λ_l = 1/x_i` (`sum_liuLaylandWeight_mul_ite_lt_eq_one_div`), which gives
the exact identity `Σ_i c_i / x_i = Σ_l λ_l E_{v_l}`.  Since `E_{v_l} > v_l` and some `λ_l > 0`,

  `Σ_i c_i / x_i > Σ_l λ_l v_l = (2 v_0 / v_{p-1} - 1) + Σ_{l ≥ 1} (v_l / v_{l-1} - 1)`.

The `p` numbers `2 v_0 / v_{p-1}` and `v_l / v_{l-1}` are positive with product 2; padded
with `n - p` ones they are `n` numbers with product 2 and the same sum less count, and
AM–GM gives that sum at least `n 2^{1/n}` (`liuLaylandBound_le_sum_sub_one_of_prod_eq_two`).
Padding avoids proving `n ↦ n (2^{1/n} - 1)` decreasing.
-/

namespace Periodic

open Finset

/-! ## The bound -/

/-- The **Liu–Layland bound** for `n` tasks: `n (2^{1/n} - 1)`. -/
noncomputable def liuLaylandBound (n : ℕ) : ℝ :=
  n * (2 ^ ((1 : ℝ) / n) - 1)

/-- One task: the bound is 1. -/
theorem liuLaylandBound_one : liuLaylandBound 1 = 1 := by
  norm_num [liuLaylandBound]

/-- Two tasks: the bound is `2 (√2 - 1)`. -/
theorem liuLaylandBound_two : liuLaylandBound 2 = 2 * (√2 - 1) := by
  rw [liuLaylandBound, Real.sqrt_eq_rpow]
  norm_num

/-- **AM–GM for the bound.**  `n ≥ 1` positive numbers with product 2 exceed their count
by at least `liuLaylandBound n`. -/
theorem liuLaylandBound_le_sum_sub_one_of_prod_eq_two {n : ℕ} (hn : 0 < n) (a : ℕ → ℝ)
    (ha : ∀ l ∈ range n, 0 < a l) (h_prod : ∏ l ∈ range n, a l = 2) :
    liuLaylandBound n ≤ ∑ l ∈ range n, (a l - 1) := by
  have h := Real.geom_mean_le_arith_mean (range n) (fun _ => 1) a (fun _ _ => zero_le_one)
    (by simp [hn]) fun l hl => (ha l hl).le
  simp only [Real.rpow_one, sum_const, card_range, nsmul_eq_mul, mul_one, one_mul,
    h_prod] at h
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, mul_one, liuLaylandBound,
    one_div]
  rw [le_div_iff₀ hn'] at h
  linarith

/-! ## The dual certificate -/

section Certificate

variable (v : ℕ → ℝ) (p : ℕ)

/-- The **dual certificate** for values `v_0 < … < v_{p-1}`: `2/v_{p-1} - 1/v_0` at 0,
`1/v_{l-1} - 1/v_l` at `l ≥ 1`. -/
noncomputable def liuLaylandWeight (l : ℕ) : ℝ :=
  if l = 0 then 2 / v (p - 1) - 1 / v 0 else 1 / v (l - 1) - 1 / v l

/-- The weights above `m` telescope to `1/v_m - 1/v_{p-1}`. -/
theorem sum_Ico_liuLaylandWeight {m : ℕ} (hm : m < p) :
    ∑ l ∈ Ico (m + 1) p, liuLaylandWeight v p l = 1 / v m - 1 / v (p - 1) := by
  rw [sum_Ico_eq_sum_range]
  have h : ∀ k ∈ range (p - (m + 1)), liuLaylandWeight v p (m + 1 + k) =
      1 / v (m + k) - 1 / v (m + (k + 1)) := fun k _ => by
    rw [liuLaylandWeight, if_neg (by omega), show m + 1 + k - 1 = m + k by omega,
      show m + 1 + k = m + (k + 1) by omega]
  rw [sum_congr rfl h, sum_range_sub' (fun k => 1 / v (m + k)), Nat.add_zero,
    show m + (p - (m + 1)) = p - 1 by omega]

/-- All the weights sum to `1/v_{p-1}`. -/
theorem sum_liuLaylandWeight (hp : 0 < p) :
    ∑ l ∈ range p, liuLaylandWeight v p l = 1 / v (p - 1) := by
  rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot hp, sum_Ico_liuLaylandWeight v p hp]
  rw [liuLaylandWeight, if_pos rfl]
  ring

variable {v p}

/-- **The certificate's identity**: for strictly increasing `v`,
`Σ_l λ_l · (if v_m < v_l then 2 else 1) = 1/v_m`.  This is the weight of a burst `c_i` with
`x_i = v_m` in `Σ_l λ_l E_{v_l}`, where `E_w = Σ_i (if x_i < w then 2 else 1) · c_i`. -/
theorem sum_liuLaylandWeight_mul_ite_lt_eq_one_div
    (hv_lt : ∀ a < p, ∀ b < p, v a < v b ↔ a < b) {m : ℕ} (hm : m < p) :
    ∑ l ∈ range p, liuLaylandWeight v p l * (if v m < v l then 2 else 1) = 1 / v m := by
  have h_split : ∀ l ∈ range p, liuLaylandWeight v p l * (if v m < v l then 2 else 1) =
      liuLaylandWeight v p l + if m < l then liuLaylandWeight v p l else 0 := by
    intro l hl
    have h := hv_lt m hm l (mem_range.mp hl)
    by_cases hml : m < l
    · rw [if_pos (h.mpr hml), if_pos hml]
      ring
    · rw [if_neg (mt h.mp hml), if_neg hml]
      ring
  have h_filter : (range p).filter (fun l => m < l) = Ico (m + 1) p := by
    ext l
    simp only [mem_filter, mem_range, mem_Ico]
    omega
  rw [sum_congr rfl h_split, sum_add_distrib, ← sum_filter, h_filter,
    sum_liuLaylandWeight v p (by omega), sum_Ico_liuLaylandWeight v p hm]
  ring

/-- The weights are nonnegative when `v` is increasing, positive and `v_{p-1} ≤ 2 v_0`. -/
theorem liuLaylandWeight_nonneg (hv_pos : ∀ l < p, 0 < v l)
    (hv_lt : ∀ a < p, ∀ b < p, v a < v b ↔ a < b) (h_ratio : v (p - 1) ≤ 2 * v 0)
    {l : ℕ} (hl : l < p) : 0 ≤ liuLaylandWeight v p l := by
  have h0 := hv_pos 0 (by omega)
  unfold liuLaylandWeight
  split_ifs with h
  · have h1 := hv_pos (p - 1) (by omega)
    rw [sub_nonneg, div_le_div_iff₀ h0 h1]
    linarith
  · rw [sub_nonneg]
    exact one_div_le_one_div_of_le (hv_pos _ (by omega))
      ((hv_lt (l - 1) (by omega) l hl).mpr (by omega)).le

/-- The ratios `v_{q}/v_0` telescope. -/
theorem prod_range_succ_div_eq_div_zero (hv_pos : ∀ l < p, 0 < v l) {q : ℕ} (hq : q < p) :
    ∏ k ∈ range q, v (k + 1) / v k = v q / v 0 := by
  induction q with
  | zero => simp [(hv_pos 0 hq).ne']
  | succ q ih =>
    rw [prod_range_succ, ih (by omega)]
    have := (hv_pos q (by omega)).ne'
    field_simp

/-- **The certificate's value**: `Σ_l λ_l v_l` is at least the bound, for `n ≥ p`. -/
theorem liuLaylandBound_le_sum_liuLaylandWeight_mul (hv_pos : ∀ l < p, 0 < v l)
    (hp : 0 < p) {n : ℕ} (hn : p ≤ n) :
    liuLaylandBound n ≤ ∑ l ∈ range p, liuLaylandWeight v p l * v l := by
  -- the ratios `a_l`, padded with ones up to `n`
  set a : ℕ → ℝ := fun l =>
    if l = 0 then 2 * v 0 / v (p - 1) else if l < p then v l / v (l - 1) else 1 with ha_def
  have ha_pos : ∀ l ∈ range n, 0 < a l := by
    intro l _
    simp only [ha_def]
    split_ifs with h0 h1
    · exact div_pos (by linarith [hv_pos 0 hp]) (hv_pos _ (by omega))
    · exact div_pos (hv_pos _ h1) (hv_pos _ (by omega))
    · exact one_pos
  have h_term : ∀ l ∈ range p, liuLaylandWeight v p l * v l = a l - 1 := by
    intro l hl
    have hl' := mem_range.mp hl
    simp only [ha_def, liuLaylandWeight]
    split_ifs with h0
    · subst h0
      have := (hv_pos 0 hp).ne'
      have := (hv_pos (p - 1) (by omega)).ne'
      field_simp
    · have := (hv_pos l hl').ne'
      have := (hv_pos (l - 1) (by omega)).ne'
      field_simp
  have h_pad_prod : ∀ l ∈ range n, l ∉ range p → a l = 1 := by
    intro l _ hl
    simp only [mem_range, not_lt] at hl
    simp [ha_def, show l ≠ 0 by omega, show ¬ l < p by omega]
  have h_pad : ∀ l ∈ range n, l ∉ range p → a l - 1 = 0 := fun l hl hlp => by
    rw [h_pad_prod l hl hlp, sub_self]
  have h_sub : range p ⊆ range n := range_subset_range.mpr hn
  -- their product is 2
  have h_prod : ∏ l ∈ range n, a l = 2 := by
    rw [← prod_subset h_sub h_pad_prod, range_eq_Ico, prod_eq_prod_Ico_succ_bot hp,
      prod_Ico_eq_prod_range]
    have h_ratios : ∀ k ∈ range (p - (0 + 1)), a (0 + 1 + k) = v (k + 1) / v k := by
      intro k hk
      simp only [mem_range] at hk
      simp only [ha_def, show 0 + 1 + k = k + 1 by omega]
      rw [if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel]
    rw [prod_congr rfl h_ratios,
      prod_range_succ_div_eq_div_zero hv_pos (show p - (0 + 1) < p by omega)]
    simp only [ha_def, if_pos rfl, show p - (0 + 1) = p - 1 by omega]
    have := (hv_pos 0 hp).ne'
    have := (hv_pos (p - 1) (by omega)).ne'
    field_simp
  rw [sum_congr rfl h_term, sum_subset h_sub h_pad]
  exact liuLaylandBound_le_sum_sub_one_of_prod_eq_two (by omega) a ha_pos h_prod

end Certificate

/-! ## The arithmetic core -/

/-- **The arithmetic core of the Liu–Layland bound.**  Let `x_i > 0` and `c_i` real on a
nonempty finite set `s`, with `x_i ≤ 2 x_j` for all `i, j ∈ s`, and suppose every `x_j`
is less than `Σ_{i ∈ s} (if x_i < x_j then 2 else 1) · c_i`.  Then
`liuLaylandBound n < Σ_{i ∈ s} c_i / x_i` for every `n ≥ |s|`. -/
theorem liuLaylandBound_lt_sum_div_of_forall_lt_demand {ι : Type*} {s : Finset ι}
    (hs : s.Nonempty) {x c : ι → ℝ} (hx : ∀ i ∈ s, 0 < x i)
    (h_ratio : ∀ i ∈ s, ∀ j ∈ s, x i ≤ 2 * x j)
    (h_demand : ∀ j ∈ s, x j < ∑ i ∈ s, (if x i < x j then 2 else 1) * c i)
    {n : ℕ} (hn : s.card ≤ n) :
    liuLaylandBound n < ∑ i ∈ s, c i / x i := by
  -- the distinct values `v_0 < … < v_{p-1}` of `x`
  set V := s.image x
  set p := V.card
  have hp : 0 < p := card_pos.mpr (hs.image x)
  set e := V.orderEmbOfFin rfl
  set v : ℕ → ℝ := fun l => if h : l < p then e ⟨l, h⟩ else 0 with hv_def
  have hv_mem : ∀ l < p, ∃ j ∈ s, x j = v l := by
    intro l hl
    have := V.orderEmbOfFin_mem rfl ⟨l, hl⟩
    simp only [hv_def, dif_pos hl]
    exact mem_image.mp this
  have hv_of : ∀ i ∈ s, ∃ m < p, v m = x i := by
    intro i hi
    have : x i ∈ Set.range e := by
      rw [range_orderEmbOfFin]
      exact mem_coe.mpr (mem_image_of_mem x hi)
    obtain ⟨⟨m, hm⟩, h⟩ := this
    refine ⟨m, hm, ?_⟩
    change (if h : m < p then e ⟨m, h⟩ else 0) = x i
    rw [dif_pos hm]
    exact h
  have hv_lt : ∀ a < p, ∀ b < p, v a < v b ↔ a < b := by
    intro a ha b hb
    simp only [hv_def, dif_pos ha, dif_pos hb, OrderEmbedding.lt_iff_lt, Fin.mk_lt_mk]
  have hv_pos : ∀ l < p, 0 < v l := by
    intro l hl
    obtain ⟨j, hj, h⟩ := hv_mem l hl
    exact h ▸ hx j hj
  have hv_ratio : v (p - 1) ≤ 2 * v 0 := by
    obtain ⟨i, hi, hi'⟩ := hv_mem (p - 1) (by omega)
    obtain ⟨j, hj, hj'⟩ := hv_mem 0 hp
    rw [← hi', ← hj']
    exact h_ratio i hi j hj
  set w := liuLaylandWeight v p
  have hw_nonneg : ∀ l ∈ range p, 0 ≤ w l := fun l hl =>
    liuLaylandWeight_nonneg hv_pos hv_lt hv_ratio (mem_range.mp hl)
  -- the identity `Σ_i c_i / x_i = Σ_l λ_l E_{v_l}`
  have h_id : ∑ i ∈ s, c i / x i =
      ∑ l ∈ range p, w l * ∑ i ∈ s, (if x i < v l then 2 else 1) * c i := by
    simp_rw [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun i hi => ?_
    obtain ⟨m, hm, hvm⟩ := hv_of i hi
    have h := sum_liuLaylandWeight_mul_ite_lt_eq_one_div hv_lt hm
    rw [hvm] at h
    rw [div_eq_mul_one_div, ← h, mul_sum]
    refine sum_congr rfl fun l _ => ?_
    ring
  -- every `E_{v_l}` exceeds `v_l`, and some weight is positive
  have h_le : ∀ l ∈ range p, w l * v l ≤ w l * ∑ i ∈ s, (if x i < v l then 2 else 1) * c i := by
    intro l hl
    obtain ⟨j, hj, hjl⟩ := hv_mem l (mem_range.mp hl)
    have := h_demand j hj
    rw [hjl] at this
    exact mul_le_mul_of_nonneg_left this.le (hw_nonneg l hl)
  have h_pos : ∃ l ∈ range p, 0 < w l := by
    by_contra h
    push Not at h
    have h1 := sum_nonpos h
    rw [sum_liuLaylandWeight v p hp] at h1
    have := hv_pos (p - 1) (by omega)
    have : 0 < 1 / v (p - 1) := one_div_pos.mpr this
    linarith
  have h_lt : ∑ l ∈ range p, w l * v l <
      ∑ l ∈ range p, w l * ∑ i ∈ s, (if x i < v l then 2 else 1) * c i := by
    obtain ⟨l, hl, hwl⟩ := h_pos
    refine sum_lt_sum h_le ⟨l, hl, ?_⟩
    obtain ⟨j, hj, hjl⟩ := hv_mem l (mem_range.mp hl)
    have := h_demand j hj
    rw [hjl] at this
    exact mul_lt_mul_of_pos_left this hwl
  have h_bound := liuLaylandBound_le_sum_liuLaylandWeight_mul hv_pos hp
    ((card_image_le).trans hn)
  rw [h_id]
  exact h_bound.trans_lt h_lt

end Periodic

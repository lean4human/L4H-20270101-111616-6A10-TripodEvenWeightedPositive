import Tripod.EvenMajorant
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds

open Complex Real Filter MeasureTheory Topology

noncomputable section

namespace Tripod

lemma norm_cexp_neg_mul_real (z : ℂ) (t : ℝ) :
    ‖Complex.exp (-z * (t : ℂ))‖ = Real.exp (-z.re * t) := by
  rw [Complex.norm_exp]; congr 1; simp [mul_comm]

lemma norm_cexp_neg_mul_nat (z : ℂ) (k : ℕ) :
    ‖Complex.exp (-z * (k : ℂ))‖ = Real.exp (-z.re * (k : ℝ)) := by
  simpa using norm_cexp_neg_mul_real z (k : ℝ)

lemma one_add_cexp_re_pos {w : ℂ} (hw : 0 < w.re) :
    0 < (1 + Complex.exp (-w)).re := by
  have hlt : ‖Complex.exp (-w)‖ < 1 := by
    rw [Complex.norm_exp]; exact Real.exp_lt_one_iff.mpr (by simpa using hw)
  have hre : -‖Complex.exp (-w)‖ ≤ (Complex.exp (-w)).re := by
    have := neg_le_abs (Complex.exp (-w)).re
    have h2 : |(Complex.exp (-w)).re| ≤ ‖Complex.exp (-w)‖ := Complex.abs_re_le_norm _
    linarith
  simp only [Complex.add_re, Complex.one_re]; linarith

lemma one_add_cexp_mem_slitPlane {w : ℂ} (hw : 0 < w.re) :
    1 + Complex.exp (-w) ∈ Complex.slitPlane :=
  Complex.mem_slitPlane_iff.mpr (Or.inl (one_add_cexp_re_pos hw))

lemma norm_one_add_cexp_ge_one_of_cos_nonneg {u v : ℝ} (hcos : 0 ≤ Real.cos v) :
    1 ≤ ‖1 + Complex.exp (-(⟨u, v⟩ : ℂ))‖ := by
  have hsq : ‖1 + Complex.exp (-(⟨u, v⟩ : ℂ))‖ ^ 2 =
      (1 + Real.exp (-u) * Real.cos v) ^ 2 + (Real.exp (-u) * Real.sin v) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp [Complex.exp_re, Complex.exp_im, Real.cos_neg, Real.sin_neg]
    ring
  have h1 : 1 ≤ ‖1 + Complex.exp (-(⟨u, v⟩ : ℂ))‖ ^ 2 := by
    rw [hsq]
    nlinarith [Real.exp_pos (-u), mul_nonneg (Real.exp_pos (-u)).le hcos,
               sq_nonneg (Real.exp (-u) * Real.sin v)]
  nlinarith [norm_nonneg (1 + Complex.exp (-(⟨u, v⟩ : ℂ)))]

lemma norm_one_add_cexp_sq (u v : ℝ) :
    ‖1 + Complex.exp (-(⟨u, v⟩ : ℂ))‖ ^ 2 =
      1 + 2 * Real.exp (-u) * Real.cos v + Real.exp (-u) ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp [Complex.exp_re, Complex.exp_im, Real.cos_neg, Real.sin_neg]
  have hsc : Real.sin v ^ 2 + Real.cos v ^ 2 = 1 := Real.sin_sq_add_cos_sq v
  nlinarith

lemma norm_one_add_cexp_ge_sub (u v : ℝ) :
    1 - Real.exp (-u) ≤ ‖1 + Complex.exp (-(⟨u, v⟩ : ℂ))‖ := by
  have h1 := norm_sub_norm_le (1 : ℂ) (-Complex.exp (-(⟨u, v⟩ : ℂ)))
  rw [sub_neg_eq_add, norm_one, norm_neg, Complex.norm_exp] at h1
  simpa using h1

lemma norm_one_sub_cexp_neg_le {w : ℂ} (hw : 0 ≤ w.re) :
    ‖1 - Complex.exp (-w)‖ ≤ ‖w‖ := by
  let g : ℝ → ℂ := fun t => Complex.exp (-(t : ℂ) * w)
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt g (-w * Complex.exp (-(t : ℂ) * w)) t := by
    intro t _
    have h0 : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t :=
      Complex.ofRealCLM.hasDerivAt
    have h1 : HasDerivAt (fun s : ℝ => -(s : ℂ) * w) (-w) t := by
      simpa using (h0.neg.mul_const w)
    simpa [g, mul_comm] using h1.cexp
  have hcont : Continuous (fun t : ℝ => -w * Complex.exp (-(t : ℂ) * w)) := by fun_prop
  have hftc : ∫ t in (0 : ℝ)..1, (-w * Complex.exp (-(t : ℂ) * w)) = g 1 - g 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 1)
  have hsub : 1 - Complex.exp (-w) = -(g 1 - g 0) := by simp [g]
  rw [hsub, norm_neg, ← hftc]
  have hbd : ∀ t ∈ Set.Ioc (0 : ℝ) 1, ‖-w * Complex.exp (-(t : ℂ) * w)‖ ≤ ‖w‖ := by
    intro t ht
    rw [norm_mul, norm_neg, Complex.norm_exp]
    have hre : (-(t : ℂ) * w).re = -t * w.re := by simp
    rw [hre]
    have hle1 : Real.exp (-t * w.re) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [ht.1])
    nlinarith [norm_nonneg w]
  calc
    ‖∫ t in (0 : ℝ)..1, (-w * Complex.exp (-(t : ℂ) * w))‖
        ≤ ‖w‖ * |(1 : ℝ) - 0| :=
          intervalIntegral.norm_integral_le_of_norm_le_const (by
            intro t ht
            rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
            exact hbd t ht)
    _ = ‖w‖ := by norm_num

lemma norm_one_add_cexp_neg_ge_small {u v : ℝ} (hu : 0 ≤ u) (hv : |v| ≤ u / 4) :
    (7 / 8 : ℝ) * (1 + Real.exp (-u)) ≤ ‖1 + Complex.exp (-(⟨u, v⟩ : ℂ))‖ := by
  have hr_pos : 0 < Real.exp (-u) := Real.exp_pos (-u)
  have hr_le : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  by_cases h1 : |v| ≤ 1 / 2
  · have hcos : (7 / 8 : ℝ) ≤ Real.cos v := by
      have hc := Real.one_sub_sq_div_two_le_cos (x := v)
      have hv2 : v ^ 2 ≤ 1 / 4 := by
        have := abs_le.mp h1; nlinarith
      linarith
    have hsq := norm_one_add_cexp_sq u v
    have hlb : ((7 / 8 : ℝ) * (1 + Real.exp (-u))) ^ 2 ≤
        ‖1 + Complex.exp (-(⟨u, v⟩ : ℂ))‖ ^ 2 := by
      rw [hsq]; nlinarith [sq_nonneg (1 - Real.exp (-u))]
    nlinarith [norm_nonneg (1 + Complex.exp (-(⟨u, v⟩ : ℂ)))]
  · by_cases h2 : |v| ≤ Real.pi / 2
    · have hcos : 0 ≤ Real.cos v := Real.cos_nonneg_of_mem_Icc (abs_le.mp h2)
      have hge1 := norm_one_add_cexp_ge_one_of_cos_nonneg (u := u) hcos
      have hu2 : 2 ≤ u := by linarith
      have hr2 : Real.exp (-u) ≤ 1 / 7 := by
        have he2 : (7 : ℝ) ≤ Real.exp 2 := by
          have : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
          have hsq : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
          nlinarith
        have hle : Real.exp (-u) ≤ Real.exp (-2) := Real.exp_le_exp.mpr (by linarith)
        rw [Real.exp_neg 2] at hle
        have hinv : (Real.exp 2)⁻¹ ≤ (7 : ℝ)⁻¹ := inv_anti₀ (by norm_num) he2
        exact le_trans hle (by simpa [one_div] using hinv)
      linarith
    · have hu6 : 6 ≤ u := by linarith [Real.pi_gt_three]
      have hr6 : Real.exp (-u) ≤ 1 / 20 := by
        have he1 : (2 : ℝ) < Real.exp 1 := Real.exp_one_gt_two
        have he6 : (20 : ℝ) ≤ Real.exp 6 := by
          have hpow : Real.exp 6 = Real.exp 1 ^ 6 := by rw [← Real.exp_nat_mul]; norm_num
          have h26 : (2 : ℝ) ^ 6 < Real.exp 1 ^ 6 := pow_lt_pow_left₀ he1 (by norm_num) (by norm_num)
          linarith
        have hle : Real.exp (-u) ≤ Real.exp (-6) := Real.exp_le_exp.mpr (by linarith)
        rw [Real.exp_neg 6] at hle
        have hinv : (Real.exp 6)⁻¹ ≤ (20 : ℝ)⁻¹ := inv_anti₀ (by norm_num) he6
        exact le_trans hle (by simpa [one_div] using hinv)
      have hsub := norm_one_add_cexp_ge_sub u v
      linarith

lemma norm_one_add_cexp_neg_ge_cone {u v : ℝ} (hu : 0 ≤ u) (hv : |v| ≤ u) :
    (3 / 5 : ℝ) * (1 + Real.exp (-u)) ≤ ‖1 + Complex.exp (-(⟨u, v⟩ : ℂ))‖ := by
  have hr_pos : 0 < Real.exp (-u) := Real.exp_pos (-u)
  have hr_le : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  by_cases h1 : |v| ≤ 1
  · have hcos : (1 / 2 : ℝ) ≤ Real.cos v := by
      have hc := Real.one_sub_sq_div_two_le_cos (x := v)
      have hv2 : v ^ 2 ≤ 1 := by have := abs_le.mp h1; nlinarith
      linarith
    have hsq := norm_one_add_cexp_sq u v
    have hlb : ((3 / 5 : ℝ) * (1 + Real.exp (-u))) ^ 2 ≤
        ‖1 + Complex.exp (-(⟨u, v⟩ : ℂ))‖ ^ 2 := by
      rw [hsq]; nlinarith [sq_nonneg (1 - Real.exp (-u))]
    nlinarith [norm_nonneg (1 + Complex.exp (-(⟨u, v⟩ : ℂ)))]
  · by_cases h2 : |v| ≤ Real.pi / 2
    · have hcos : 0 ≤ Real.cos v := Real.cos_nonneg_of_mem_Icc (abs_le.mp h2)
      have hge1 := norm_one_add_cexp_ge_one_of_cos_nonneg (u := u) hcos
      have hu1 : 1 ≤ u := by linarith
      have hr1 : Real.exp (-u) ≤ 1 / 2 := by
        have he1 : (2 : ℝ) < Real.exp 1 := Real.exp_one_gt_two
        have hle : Real.exp (-u) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
        rw [Real.exp_neg 1] at hle
        have hinv : (Real.exp 1)⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) he1.le
        exact le_trans hle (by simpa [one_div] using hinv)
      linarith
    · have hu_pi : Real.pi / 2 ≤ u := by linarith
      have hr4 : Real.exp (-u) ≤ 1 / 4 := by
        have he1 : (2.71 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        have hpi : (3 / 2 : ℝ) ≤ Real.pi / 2 := by linarith [Real.pi_gt_three]
        have he32 : (4 : ℝ) ≤ Real.exp (3 / 2) := by
          have hsq : Real.exp (3 / 2) ^ 2 = Real.exp 3 := by rw [← Real.exp_nat_mul]; norm_num
          have he3 : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
          have h16 : (16 : ℝ) ≤ Real.exp 3 := by rw [he3]; nlinarith [sq_nonneg (Real.exp 1 - 2.71)]
          nlinarith [Real.exp_pos (3 / 2)]
        have hle : Real.exp (-u) ≤ Real.exp (-(3 / 2)) := Real.exp_le_exp.mpr (by linarith)
        rw [Real.exp_neg (3 / 2)] at hle
        have hinv : (Real.exp (3 / 2))⁻¹ ≤ (4 : ℝ)⁻¹ := inv_anti₀ (by norm_num) he32
        exact le_trans hle (by simpa [one_div] using hinv)
      have hsub := norm_one_add_cexp_ge_sub u v
      linarith

lemma re_inv_eq (z : ℂ) : (z⁻¹).re = z.re / (z.re ^ 2 + z.im ^ 2) := by
  rw [Complex.inv_re, Complex.normSq_apply]; ring

lemma im_inv_eq (z : ℂ) : (z⁻¹).im = -z.im / (z.re ^ 2 + z.im ^ 2) := by
  rw [Complex.inv_im, Complex.normSq_apply]; ring

lemma sum_exp_neg_mul_sq_le_integral {c : ℝ} (hc : 0 < c) (N : ℕ) :
    ∑ k ∈ Finset.range N, Real.exp (-c * ((k + 1 : ℕ) : ℝ) ^ 2) ≤
      Real.sqrt (Real.pi / c) / 2 := by
  have hcont : Continuous (fun t : ℝ => Real.exp (-c * t ^ 2)) := by fun_prop
  have hstep : ∀ k : ℕ, Real.exp (-c * ((k + 1 : ℕ) : ℝ) ^ 2) ≤
      ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), Real.exp (-c * t ^ 2) := by
    intro k
    have hbd : ∀ t ∈ Set.Icc (k : ℝ) ((k + 1 : ℕ) : ℝ),
        Real.exp (-c * ((k + 1 : ℕ) : ℝ) ^ 2) ≤ Real.exp (-c * t ^ 2) := by
      intro t ht
      apply Real.exp_le_exp.mpr
      have ht0 : 0 ≤ t := le_trans (Nat.cast_nonneg k) ht.1
      have : t ^ 2 ≤ ((k + 1 : ℕ) : ℝ) ^ 2 := by nlinarith [ht.2]
      nlinarith
    have hle := intervalIntegral.integral_mono_on (μ := volume) (by push_cast; linarith : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ))
      intervalIntegrable_const (hcont.intervalIntegrable _ _) hbd
    simpa [Nat.cast_add, Nat.cast_one] using hle
  calc
    ∑ k ∈ Finset.range N, Real.exp (-c * ((k + 1 : ℕ) : ℝ) ^ 2)
        ≤ ∑ k ∈ Finset.range N, ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), Real.exp (-c * t ^ 2) :=
          Finset.sum_le_sum fun k _ => hstep k
    _ = ∫ t in (0 : ℝ)..(N : ℝ), Real.exp (-c * t ^ 2) := by
          have := intervalIntegral.sum_integral_adjacent_intervals
            (μ := volume) (f := fun t : ℝ => Real.exp (-c * t ^ 2))
            (a := fun k : ℕ => (k : ℝ)) (n := N)
            (fun k _ => hcont.intervalIntegrable _ _)
          simpa using this
    _ ≤ ∫ t in Set.Ioi (0 : ℝ), Real.exp (-c * t ^ 2) := by
          rw [intervalIntegral.integral_of_le (Nat.cast_nonneg N)]
          exact MeasureTheory.setIntegral_mono_set (integrable_exp_neg_mul_sq hc).integrableOn
            (Eventually.of_forall fun _ => (Real.exp_pos _).le)
            (Eventually.of_forall fun t ht => ht.1)
    _ = Real.sqrt (Real.pi / c) / 2 := integral_gaussian_Ioi c

lemma tsum_exp_neg_mul_sq_nat_le {c : ℝ} (hc : 0 < c) :
    ∑' k : ℕ, Real.exp (-c * (k : ℝ) ^ 2) ≤ 1 + Real.sqrt (Real.pi / c) / 2 := by
  have hs : Summable (fun k : ℕ => Real.exp (-c * (k : ℝ) ^ 2)) :=
    summable_exp_neg_mul_nat_sq hc
  rw [hs.tsum_eq_zero_add]
  simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    Real.exp_zero]
  have htail : ∑' k : ℕ, Real.exp (-c * ((k + 1 : ℕ) : ℝ) ^ 2) ≤ Real.sqrt (Real.pi / c) / 2 :=
    Real.tsum_le_of_sum_range_le (fun _ => (Real.exp_pos _).le) (sum_exp_neg_mul_sq_le_integral hc)
  linarith

lemma tsum_exp_neg_mul_sq_int_le {c : ℝ} (hc : 0 < c) :
    ∑' k : ℤ, Real.exp (-c * (k : ℝ) ^ 2) ≤ 1 + Real.sqrt (Real.pi / c) := by
  have hs_nat : Summable (fun k : ℕ => Real.exp (-c * (k : ℝ) ^ 2)) :=
    summable_exp_neg_mul_nat_sq hc
  have hpos : Summable (fun k : ℕ => Real.exp (-c * ((k : ℤ) : ℝ) ^ 2)) := by
    simpa using hs_nat
  have hneg : Summable (fun k : ℕ => Real.exp (-c * ((-((k : ℤ) + 1) : ℤ) : ℝ) ^ 2)) := by
    have : (fun k : ℕ => Real.exp (-c * ((-((k : ℤ) + 1) : ℤ) : ℝ) ^ 2)) =
        fun k : ℕ => Real.exp (-c * ((k + 1 : ℕ) : ℝ) ^ 2) := by
      ext k; congr 1; push_cast; ring
    rw [this]; exact hs_nat.comp_injective Nat.succ_injective
  have hsplit := tsum_of_nat_of_neg_add_one (f := fun k : ℤ => Real.exp (-c * (k : ℝ) ^ 2)) hpos hneg
  rw [hsplit]
  have h1 : ∑' k : ℕ, Real.exp (-c * ((k : ℤ) : ℝ) ^ 2) ≤ 1 + Real.sqrt (Real.pi / c) / 2 := by
    simpa using tsum_exp_neg_mul_sq_nat_le hc
  have h2 : ∑' k : ℕ, Real.exp (-c * ((-((k : ℤ) + 1) : ℤ) : ℝ) ^ 2) ≤ Real.sqrt (Real.pi / c) / 2 := by
    have : (fun k : ℕ => Real.exp (-c * ((-((k : ℤ) + 1) : ℤ) : ℝ) ^ 2)) =
        fun k : ℕ => Real.exp (-c * ((k + 1 : ℕ) : ℝ) ^ 2) := by
      ext k; congr 1; push_cast; ring
    rw [this]
    exact Real.tsum_le_of_sum_range_le (fun _ => (Real.exp_pos _).le) (sum_exp_neg_mul_sq_le_integral hc)
  linarith

lemma tsum_exp_neg_mul_sq_tail_le {c : ℝ} (hc : 0 < c) {M : ℕ} (hM : 1 ≤ M) :
    ∑' k : ℕ, Real.exp (-c * ((k + M : ℕ) : ℝ) ^ 2) ≤
      Real.exp (-c * ((M : ℝ) - 1) ^ 2) * (1 + Real.sqrt (Real.pi / c) / 2) := by
  have hle : ∀ k : ℕ, Real.exp (-c * ((k + M : ℕ) : ℝ) ^ 2) ≤
      Real.exp (-c * ((M : ℝ) - 1) ^ 2) * Real.exp (-c * (k : ℝ) ^ 2) := by
    intro k
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hsq : ((M : ℝ) - 1) ^ 2 + (k : ℝ) ^ 2 ≤ ((k : ℝ) + (M : ℝ)) ^ 2 := by
      nlinarith
    push_cast; nlinarith
  have hs := summable_exp_neg_mul_nat_sq hc
  have h1 := (hs.mul_left _).of_nonneg_of_le (fun _ => (Real.exp_pos _).le) hle
  calc
    ∑' k : ℕ, Real.exp (-c * ((k + M : ℕ) : ℝ) ^ 2)
        ≤ ∑' k : ℕ, Real.exp (-c * ((M : ℝ) - 1) ^ 2) * Real.exp (-c * (k : ℝ) ^ 2) :=
          h1.tsum_le_tsum hle (hs.mul_left _)
    _ = Real.exp (-c * ((M : ℝ) - 1) ^ 2) * ∑' k : ℕ, Real.exp (-c * (k : ℝ) ^ 2) := tsum_mul_left
    _ ≤ Real.exp (-c * ((M : ℝ) - 1) ^ 2) * (1 + Real.sqrt (Real.pi / c) / 2) :=
          mul_le_mul_of_nonneg_left (tsum_exp_neg_mul_sq_nat_le hc) (Real.exp_pos _).le

lemma tsum_alt_inv_nat_sq :
    HasSum (fun k : ℕ => (-1 : ℝ) ^ k / ((k + 1 : ℕ) : ℝ) ^ 2) (Real.pi ^ 2 / 12) := by
  have hz' : Summable (fun k : ℕ => (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2) :=
    ((hasSum_nat_add_iff' 1).mpr hasSum_zeta_two).summable
  have hz_val : ∑' k : ℕ, (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2 = Real.pi ^ 2 / 6 := by
    have := (hasSum_nat_add_iff' 1).mpr hasSum_zeta_two
    simpa using this.tsum_eq
  have hs_ev : Summable (fun k : ℕ => (1 : ℝ) / ((2 * k + 1 : ℕ) : ℝ) ^ 2) :=
    hz'.comp_injective (fun _ _ h => by omega)
  have hs_od : Summable (fun k : ℕ => (1 : ℝ) / ((2 * k + 2 : ℕ) : ℝ) ^ 2) :=
    hz'.comp_injective (fun _ _ h => by omega)
  have hod_val : ∑' k : ℕ, (1 : ℝ) / ((2 * k + 2 : ℕ) : ℝ) ^ 2 = Real.pi ^ 2 / 24 := by
    have hfun : (fun k : ℕ => (1 : ℝ) / ((2 * k + 2 : ℕ) : ℝ) ^ 2) =
        fun k : ℕ => (1 / 4 : ℝ) * ((1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2) := by
      ext k; push_cast; field_simp; ring
    rw [hfun, tsum_mul_left, hz_val]; ring
  have hsum_eq : (∑' k : ℕ, (1 : ℝ) / ((2 * k + 1 : ℕ) : ℝ) ^ 2) +
      (∑' k : ℕ, (1 : ℝ) / ((2 * k + 2 : ℕ) : ℝ) ^ 2) = Real.pi ^ 2 / 6 := by
    rw [← hz_val]
    have h1 := tsum_even_add_odd (f := fun k : ℕ => (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2)
      (by simpa [show ∀ k, 2 * k + 1 = 2 * k + 1 from fun _ => rfl] using hs_ev)
      (by simpa [show ∀ k, 2 * k + 1 + 1 = 2 * k + 2 from fun _ => by omega] using hs_od)
    simpa [show ∀ k, 2 * k + 1 + 1 = 2 * k + 2 from fun _ => by omega] using h1
  have hev_val : ∑' k : ℕ, (1 : ℝ) / ((2 * k + 1 : ℕ) : ℝ) ^ 2 = Real.pi ^ 2 / 8 := by linarith
  have hs_alt : Summable (fun k : ℕ => (-1 : ℝ) ^ k / ((k + 1 : ℕ) : ℝ) ^ 2) :=
    Summable.of_norm_bounded hz' fun k => by
      rw [Real.norm_eq_abs, abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_nonneg (by positivity)]
  have hs_aev : Summable (fun k : ℕ => (-1 : ℝ) ^ (2 * k) / ((2 * k + 1 : ℕ) : ℝ) ^ 2) :=
    hs_alt.comp_injective (fun _ _ h => by omega)
  have hs_aod : Summable (fun k : ℕ => (-1 : ℝ) ^ (2 * k + 1) / ((2 * k + 2 : ℕ) : ℝ) ^ 2) :=
    hs_alt.comp_injective (fun _ _ h => by omega)
  have hval : ∑' k : ℕ, (-1 : ℝ) ^ k / ((k + 1 : ℕ) : ℝ) ^ 2 = Real.pi ^ 2 / 12 := by
    have h1 := tsum_even_add_odd (f := fun k : ℕ => (-1 : ℝ) ^ k / ((k + 1 : ℕ) : ℝ) ^ 2)
      hs_aev (by simpa [show ∀ k, 2 * k + 1 + 1 = 2 * k + 2 from fun _ => by omega] using hs_aod)
    rw [← h1]
    have haev : ∑' k : ℕ, (-1 : ℝ) ^ (2 * k) / ((2 * k + 1 : ℕ) : ℝ) ^ 2 = Real.pi ^ 2 / 8 := by
      rw [← hev_val]; apply tsum_congr; intro k; rw [pow_mul, neg_one_sq, one_pow]
    have haod : ∑' k : ℕ, (-1 : ℝ) ^ (2 * k + 1) / ((2 * k + 1 + 1 : ℕ) : ℝ) ^ 2 = -(Real.pi ^ 2 / 24) := by
      have : (fun k : ℕ => (-1 : ℝ) ^ (2 * k + 1) / ((2 * k + 1 + 1 : ℕ) : ℝ) ^ 2) =
          fun k : ℕ => -((1 : ℝ) / ((2 * k + 2 : ℕ) : ℝ) ^ 2) := by
        ext k; rw [pow_succ, pow_mul, neg_one_sq, one_pow, one_mul, show 2 * k + 1 + 1 = 2 * k + 2 by omega]; ring
      rw [this, tsum_neg, hod_val]
    rw [haev, haod]; ring
  rw [← hval]; exact hs_alt.hasSum

def D_log_term (z : ℂ) (m : ℕ) : ℂ :=
  Complex.log (1 + Complex.exp (-2 * z * ((m + 1 : ℕ) : ℂ)))

def D_eval (z : ℂ) : ℂ :=
  Complex.exp (∑' m : ℕ, D_log_term z m)

lemma summable_D_log_term {z : ℂ} (hz : 0 < z.re) :
    Summable (D_log_term z) := by
  have hρ0 : 0 ≤ Real.exp (-2 * z.re) := (Real.exp_pos _).le
  have hρ1 : Real.exp (-2 * z.re) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hgeom : Summable (fun m : ℕ => Real.exp (-2 * z.re) ^ (m + 1)) :=
    (summable_geometric_of_lt_one hρ0 hρ1).comp_injective Nat.succ_injective
  have hev : ∀ᶠ m : ℕ in atTop, ‖Complex.exp (-2 * z * ((m + 1 : ℕ) : ℂ))‖ ≤ 1 / 2 := by
    have ht : Tendsto (fun m : ℕ => Real.exp (-2 * z.re) ^ (m + 1)) atTop (nhds 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1).comp (tendsto_add_atTop_nat 1)
    filter_upwards [ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with m hm
    have hnorm : ‖Complex.exp (-2 * z * ((m + 1 : ℕ) : ℂ))‖ = Real.exp (-2 * z.re) ^ (m + 1) := by
      rw [Complex.norm_exp, ← Real.exp_nat_mul]; congr 1; simp; ring
    rw [hnorm]; exact hm.le
  have hbd : ∀ᶠ m : ℕ in atTop, ‖D_log_term z m‖ ≤ (3 / 2 : ℝ) * Real.exp (-2 * z.re) ^ (m + 1) := by
    refine hev.mono fun m hm => ?_
    have hnorm : ‖Complex.exp (-2 * z * ((m + 1 : ℕ) : ℂ))‖ = Real.exp (-2 * z.re) ^ (m + 1) := by
      rw [Complex.norm_exp, ← Real.exp_nat_mul]; congr 1; simp; ring
    have hle := Complex.norm_log_one_add_half_le_self hm
    rw [hnorm] at hle; exact hle
  exact Summable.of_norm_bounded_eventually (hgeom.mul_left (3 / 2 : ℝ)) (by rwa [Nat.cofinite_eq_atTop])

lemma D_eval_add_pi_I (z : ℂ) : D_eval (z + Real.pi * Complex.I) = D_eval z := by
  unfold D_eval D_log_term
  congr 1; apply tsum_congr; intro m; congr 2
  have harg : -2 * (z + Real.pi * Complex.I) * ((m + 1 : ℕ) : ℂ) =
      -2 * z * ((m + 1 : ℕ) : ℂ) + ((-(m + 1 : ℤ)) : ℤ) * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

lemma D_eval_eq_tprod {z : ℂ} (hz : 0 < z.re) :
    HasProd (fun m : ℕ => 1 + Complex.exp (-2 * z * ((m + 1 : ℕ) : ℂ))) (D_eval z) := by
  have hs := summable_D_log_term hz
  have hexp := hs.hasSum.cexp
  refine hexp.congr_fun fun m => ?_
  have hpos : 0 < (2 * z * ((m + 1 : ℕ) : ℂ)).re := by
    have : (2 * z * ((m + 1 : ℕ) : ℂ)).re = 2 * z.re * ((m + 1 : ℕ) : ℝ) := by simp
    rw [this]; positivity
  have hne : 1 + Complex.exp (-(2 * z * ((m + 1 : ℕ) : ℂ))) ≠ 0 := by
    intro h
    have := one_add_cexp_re_pos hpos
    rw [h] at this; simp at this
  dsimp only [Function.comp_def, D_log_term]
  have harg : -2 * z * ((m + 1 : ℕ) : ℂ) = -(2 * z * ((m + 1 : ℕ) : ℂ)) := by ring
  rw [harg, Complex.exp_log hne]

private def D_fun (z : ℂ) (t : ℝ) : ℂ :=
  Complex.log (1 + Complex.exp (-2 * z * (t : ℂ)))

private def D_fun1 (z : ℂ) (t : ℝ) : ℂ :=
  -2 * z * Complex.exp (-2 * z * (t : ℂ)) / (1 + Complex.exp (-2 * z * (t : ℂ)))

private def D_fun2 (z : ℂ) (t : ℝ) : ℂ :=
  4 * z ^ 2 * Complex.exp (-2 * z * (t : ℂ)) / (1 + Complex.exp (-2 * z * (t : ℂ))) ^ 2

private lemma D_slit {z : ℂ} (hz : 0 < z.re) {t : ℝ} (ht : 0 ≤ t) :
    1 + Complex.exp (-2 * z * (t : ℂ)) ∈ Complex.slitPlane := by
  rcases eq_or_lt_of_le ht with rfl | htp
  · norm_num
  · have hpos : 0 < (2 * z * (t : ℂ)).re := by
      have : (2 * z * (t : ℂ)).re = 2 * z.re * t := by simp
      rw [this]; positivity
    have harg : -2 * z * (t : ℂ) = -(2 * z * (t : ℂ)) := by ring
    rw [harg]; exact one_add_cexp_mem_slitPlane hpos

private lemma D_denom_ne_zero {z : ℂ} (hz : 0 < z.re) {t : ℝ} (ht : 0 ≤ t) :
    1 + Complex.exp (-2 * z * (t : ℂ)) ≠ 0 :=
  Complex.slitPlane_ne_zero (D_slit hz ht)

private lemma hasDerivAt_D_fun {z : ℂ} (hz : 0 < z.re) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (D_fun z) (D_fun1 z t) t := by
  have h0 : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
  have hlin : HasDerivAt (fun s : ℝ => -2 * z * (s : ℂ)) (-2 * z) t := by
    simpa using h0.const_mul (-2 * z)
  have hexp : HasDerivAt (fun s : ℝ => 1 + Complex.exp (-2 * z * (s : ℂ)))
      (-2 * z * Complex.exp (-2 * z * (t : ℂ))) t := by
    have := hlin.cexp.const_add (1 : ℂ)
    simpa [mul_comm] using this
  have hlog := (Complex.hasDerivAt_log (D_slit hz ht)).comp t hexp
  refine hlog.congr_deriv ?_
  unfold D_fun1; ring

private lemma hasDerivAt_D_fun1 {z : ℂ} (hz : 0 < z.re) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (D_fun1 z) (D_fun2 z t) t := by
  have h0 : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
  have hlin : HasDerivAt (fun s : ℝ => -2 * z * (s : ℂ)) (-2 * z) t := by
    simpa using h0.const_mul (-2 * z)
  have hq : HasDerivAt (fun s : ℝ => Complex.exp (-2 * z * (s : ℂ)))
      (-2 * z * Complex.exp (-2 * z * (t : ℂ))) t := by
    simpa [mul_comm] using hlin.cexp
  have hnum := hq.const_mul (-2 * z)
  have hden := hq.const_add (1 : ℂ)
  have hdiv := hnum.div hden (D_denom_ne_zero hz ht)
  refine hdiv.congr_deriv ?_
  have hne := D_denom_ne_zero hz ht
  unfold D_fun2; field_simp [hne]; ring

private lemma trapezoid_interval {z : ℂ} (hz : 0 < z.re) (m : ℕ) :
    (D_fun z (m : ℝ) + D_fun z ((m + 1 : ℕ) : ℝ)) / 2 -
      ∫ t in (m : ℝ)..((m + 1 : ℕ) : ℝ), D_fun z t =
      (1 / 2 : ℂ) * ∫ s in (0 : ℝ)..1,
        ((s * (1 - s) : ℝ) : ℂ) * D_fun2 z ((m : ℝ) + s) := by
  let g : ℝ → ℂ := fun s => D_fun z ((m : ℝ) + s)
  let g1 : ℝ → ℂ := fun s => D_fun1 z ((m : ℝ) + s)
  let g2 : ℝ → ℂ := fun s => D_fun2 z ((m : ℝ) + s)
  have hshift : ∫ t in (m : ℝ)..((m + 1 : ℕ) : ℝ), D_fun z t = ∫ s in (0 : ℝ)..1, g s := by
    have := intervalIntegral.integral_comp_add_left (f := D_fun z) (a := (0 : ℝ)) (b := 1) (m : ℝ)
    rw [add_zero, show (m : ℝ) + 1 = ((m + 1 : ℕ) : ℝ) by push_cast; ring] at this
    exact this.symm
  have hd_g : ∀ s ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt g (g1 s) s := by
    intro s hs
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hs
    have ht : 0 ≤ (m : ℝ) + s := add_nonneg (Nat.cast_nonneg m) hs.1
    exact ((hasDerivAt_D_fun hz ht).scomp s ((hasDerivAt_id s).const_add (m : ℝ))).congr_deriv (by simp [g1])
  have hd_g1 : ∀ s ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt g1 (g2 s) s := by
    intro s hs
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hs
    have ht : 0 ≤ (m : ℝ) + s := add_nonneg (Nat.cast_nonneg m) hs.1
    exact ((hasDerivAt_D_fun1 hz ht).scomp s ((hasDerivAt_id s).const_add (m : ℝ))).congr_deriv (by simp [g2])
  have hcont_g1 : ContinuousOn g1 (Set.Icc (0 : ℝ) 1) := fun s hs =>
    (hd_g1 s (by rwa [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)])).continuousAt.continuousWithinAt
  have hcont_g2 : ContinuousOn g2 (Set.Icc (0 : ℝ) 1) := by
    intro s hs
    have ht : 0 ≤ (m : ℝ) + s := add_nonneg (Nat.cast_nonneg m) hs.1
    have hne := D_denom_ne_zero hz ht
    unfold g2 D_fun2
    have h1 : ContinuousAt (fun u : ℝ => 4 * z ^ 2 * Complex.exp (-2 * z * (((m : ℝ) + u : ℝ) : ℂ))) s := by
      fun_prop
    have h2 : ContinuousAt (fun u : ℝ => (1 + Complex.exp (-2 * z * (((m : ℝ) + u : ℝ) : ℂ))) ^ 2) s := by
      fun_prop
    exact (h1.div h2 (pow_ne_zero 2 hne)).continuousWithinAt
  have hd_u1 : ∀ s ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun x : ℝ => ((x - 1 / 2 : ℝ) : ℂ)) 1 s := by
    intro s _
    have h0 : HasDerivAt (fun x : ℝ => x - 1 / 2) 1 s := (hasDerivAt_id s).sub_const (1 / 2 : ℝ)
    exact (Complex.ofRealCLM.hasDerivAt.scomp s h0).congr_deriv (by simp)
  have hd_u2 : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun x : ℝ => ((-(x * (1 - x)) / 2 : ℝ) : ℂ)) ((s - 1 / 2 : ℝ) : ℂ) s := by
    intro s _
    have h1 : HasDerivAt (fun x : ℝ => -(x * (1 - x)) / 2) (s - 1 / 2) s := by
      have hm := (hasDerivAt_id s).mul ((hasDerivAt_id s).const_sub 1)
      exact (hm.neg.div_const 2).congr_deriv (by simp; ring)
    exact (Complex.ofRealCLM.hasDerivAt.scomp s h1).congr_deriv (by simp)
  have hibp1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    hd_u1 hd_g intervalIntegrable_const (hcont_g1.intervalIntegrable_of_Icc (μ := volume) (by norm_num))
  have hibp2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    hd_u2 hd_g1
    ((by fun_prop : Continuous (fun s : ℝ => ((s - 1 / 2 : ℝ) : ℂ))).intervalIntegrable 0 1)
    (hcont_g2.intervalIntegrable_of_Icc (μ := volume) (by norm_num))
  simp only [one_mul] at hibp1
  have hb1 : ((1 - 1 / 2 : ℝ) : ℂ) * g 1 - ((0 - 1 / 2 : ℝ) : ℂ) * g 0 = (g 0 + g 1) / 2 := by
    push_cast; ring
  rw [hb1] at hibp1
  have hb2 : ((-(1 * (1 - 1)) / 2 : ℝ) : ℂ) * g1 1 - ((-(0 * (1 - 0)) / 2 : ℝ) : ℂ) * g1 0 = 0 := by
    norm_num
  have hibp2' : ∫ s in (0 : ℝ)..1, ((-(s * (1 - s)) / 2 : ℝ) : ℂ) * g2 s =
      0 - ∫ s in (0 : ℝ)..1, ((s - 1 / 2 : ℝ) : ℂ) * g1 s := by
    simpa [hb2] using hibp2
  have hpull : ∫ s in (0 : ℝ)..1, ((-(s * (1 - s)) / 2 : ℝ) : ℂ) * g2 s =
      -(1 / 2 : ℂ) * ∫ s in (0 : ℝ)..1, ((s * (1 - s) : ℝ) : ℂ) * g2 s := by
    rw [← intervalIntegral.integral_const_mul]
    congr 1; ext s; push_cast; ring
  rw [hpull] at hibp2'
  have hg0 : g 0 = D_fun z (m : ℝ) := by simp [g]
  have hg1 : g 1 = D_fun z ((m + 1 : ℕ) : ℝ) := by simp [g, Nat.cast_add, Nat.cast_one]
  rw [hshift, ← hg0, ← hg1]
  have h1 : ∫ s in (0 : ℝ)..1, g s = (g 0 + g 1) / 2 - ∫ s in (0 : ℝ)..1, ((s - 1 / 2 : ℝ) : ℂ) * g1 s := by
    exact eq_sub_of_add_eq (by linear_combination hibp1)
  have h2 : ∫ s in (0 : ℝ)..1, ((s - 1 / 2 : ℝ) : ℂ) * g1 s =
      (1 / 2 : ℂ) * ∫ s in (0 : ℝ)..1, ((s * (1 - s) : ℝ) : ℂ) * g2 s := by
    linear_combination hibp2'
  rw [h1, h2]; ring

private lemma integral_D_fun_eq_a0_div {z : ℂ} (hz : 0 < z.re) :
    Tendsto (fun M : ℕ => ∫ t in (0 : ℝ)..(M : ℝ), D_fun z t) atTop (nhds ((a0 : ℂ) / z)) := by
  have hz0 : z ≠ 0 := fun h => by rw [h] at hz; simp at hz
  have hδM : ∀ (δ M : ℝ), 0 < δ → δ ≤ M →
      ∫ t in δ..M, D_fun z t =
        ∑' k : ℕ, ((-1 : ℂ) ^ k / (((k + 1 : ℕ) : ℂ) ^ 2 * (2 * z))) *
          (Complex.exp (-2 * z * ((k + 1 : ℕ) : ℂ) * (δ : ℂ)) -
           Complex.exp (-2 * z * ((k + 1 : ℕ) : ℂ) * (M : ℂ))) := by
    intro δ M hδ hδM
    let term : ℕ → ℝ → ℂ := fun k t =>
      ((-1 : ℂ) ^ k / ((k + 1 : ℕ) : ℂ)) * Complex.exp (-2 * z * ((k + 1 : ℕ) : ℂ) * (t : ℂ))
    have hpt : ∀ t ∈ Set.uIcc δ M, HasSum (fun k : ℕ => term k t) (D_fun z t) := by
      intro t ht
      rw [Set.uIcc_of_le hδM] at ht
      have htp : 0 < t := lt_of_lt_of_le hδ ht.1
      have hnorm_lt : ‖Complex.exp (-2 * z * (t : ℂ))‖ < 1 := by
        rw [Complex.norm_exp]; apply Real.exp_lt_one_iff.mpr
        have : (-2 * z * (t : ℂ)).re = -2 * z.re * t := by simp
        rw [this]; nlinarith
      have hts := Complex.hasSum_taylorSeries_log hnorm_lt
      have hts' := (hasSum_nat_add_iff' 1).mpr hts
      simp only [Finset.sum_range_one, pow_zero, CharP.cast_eq_zero, div_zero, sub_zero] at hts'
      refine hts'.congr_fun fun k => ?_
      dsimp only [term]
      rw [show k + 1 + 1 = k + 2 by omega, pow_succ, pow_succ, ← Complex.exp_nat_mul]
      have harg : ((k + 1 : ℕ) : ℂ) * (-2 * z * (t : ℂ)) = -2 * z * ((k + 1 : ℕ) : ℂ) * (t : ℂ) := by ring
      rw [harg]; ring
    have hbd_sum : Summable (fun k : ℕ => Real.exp (-2 * z.re * δ) ^ (k + 1)) := by
      have hρ0 : 0 ≤ Real.exp (-2 * z.re * δ) := (Real.exp_pos _).le
      have hρ1 : Real.exp (-2 * z.re * δ) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
      exact (summable_geometric_of_lt_one hρ0 hρ1).comp_injective Nat.succ_injective
    have hint_tsum : ∫ t in δ..M, (∑' k : ℕ, term k t) = ∑' k : ℕ, ∫ t in δ..M, term k t := by
      have hle : ∀ (k : ℕ) (t : ℝ), t ∈ Set.uIcc δ M →
          ‖term k t‖ ≤ Real.exp (-2 * z.re * δ) ^ (k + 1) := by
        intro k t ht
        rw [Set.uIcc_of_le hδM] at ht
        dsimp only [term]
        rw [norm_mul, norm_div, norm_pow, norm_neg, norm_one, one_pow, Complex.norm_natCast,
          Complex.norm_exp, ← Real.exp_nat_mul]
        have hre : (-2 * z * ((k + 1 : ℕ) : ℂ) * (t : ℂ)).re = -2 * z.re * ((k + 1 : ℕ) : ℝ) * t := by simp
        rw [hre]
        have hden : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
        have hexp : Real.exp (-2 * z.re * ((k + 1 : ℕ) : ℝ) * t) ≤
            Real.exp (((k + 1 : ℕ) : ℝ) * (-2 * z.re * δ)) := by
          apply Real.exp_le_exp.mpr
          have hk0 : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
          have hzt : 0 ≤ 2 * z.re * ((k + 1 : ℕ) : ℝ) := by positivity
          nlinarith [ht.1]
        calc (1 / ((k + 1 : ℕ) : ℝ)) * Real.exp (-2 * z.re * ((k + 1 : ℕ) : ℝ) * t)
            ≤ 1 * Real.exp (((k + 1 : ℕ) : ℝ) * (-2 * z.re * δ)) :=
              mul_le_mul (by rw [one_div]; exact inv_le_one_of_one_le₀ hden) hexp
                (Real.exp_pos _).le zero_le_one
          _ = Real.exp (((k + 1 : ℕ) : ℝ) * (-2 * z.re * δ)) := one_mul _
      rw [intervalIntegral.integral_of_le hδM]
      simp_rw [intervalIntegral.integral_of_le hδM]
      exact MeasureTheory.integral_tsum
        (fun k => (by fun_prop : Continuous (term k)).aestronglyMeasurable)
        (by
          have hfin : ∀ k : ℕ, ∫⁻ t in Set.Ioc δ M, ‖term k t‖ₑ ≤
              ENNReal.ofReal (Real.exp (-2 * z.re * δ) ^ (k + 1) * (M - δ)) := by
            intro k
            calc ∫⁻ t in Set.Ioc δ M, ‖term k t‖ₑ
                ≤ ∫⁻ _ in Set.Ioc δ M, ENNReal.ofReal (Real.exp (-2 * z.re * δ) ^ (k + 1)) := by
                  refine MeasureTheory.setLIntegral_mono_ae measurable_const.aemeasurable ?_
                  filter_upwards with t ht
                  rw [← ofReal_norm]
                  exact ENNReal.ofReal_le_ofReal (hle k t (by rw [Set.uIcc_of_le hδM]; exact ⟨ht.1.le, ht.2⟩))
              _ = ENNReal.ofReal (Real.exp (-2 * z.re * δ) ^ (k + 1) * (M - δ)) := by
                  rw [MeasureTheory.setLIntegral_const, Real.volume_Ioc,
                    ENNReal.ofReal_mul (pow_nonneg (Real.exp_pos _).le _)]
          have hsum_ne : ∑' k : ℕ, ENNReal.ofReal (Real.exp (-2 * z.re * δ) ^ (k + 1) * (M - δ)) ≠ ⊤ := by
            rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => mul_nonneg (pow_nonneg (Real.exp_pos _).le _) (by linarith))
              (hbd_sum.mul_right _)]
            exact ENNReal.ofReal_ne_top
          exact ne_top_of_le_ne_top hsum_ne (ENNReal.tsum_le_tsum hfin))
    have hcongr : ∫ t in δ..M, D_fun z t = ∫ t in δ..M, ∑' k : ℕ, term k t :=
      intervalIntegral.integral_congr fun t ht => (hpt t ht).tsum_eq.symm
    rw [hcongr, hint_tsum]
    apply tsum_congr; intro k
    dsimp only [term]
    rw [intervalIntegral.integral_const_mul]
    have hk0 : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    have hc_ne : -2 * z * ((k + 1 : ℕ) : ℂ) ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hz0) hk0
    rw [integral_exp_mul_complex hc_ne]
    field_simp [hk0, hz0]; ring
  have hM_eq : ∀ M : ℕ, 1 ≤ M →
      ∫ t in (0 : ℝ)..(M : ℝ), D_fun z t =
        ∑' k : ℕ, ((-1 : ℂ) ^ k / (((k + 1 : ℕ) : ℂ) ^ 2 * (2 * z))) *
          (1 - Complex.exp (-2 * z * ((k + 1 : ℕ) : ℂ) * (M : ℂ))) := by
    intro M hM
    have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
    let δs : ℕ → ℝ := fun j => 1 / ((j + 2 : ℕ) : ℝ)
    have hδs_pos : ∀ j, 0 < δs j := fun j => by dsimp only [δs]; positivity
    have hδs_le : ∀ j, δs j ≤ (M : ℝ) := fun j => by
      have h1 : δs j ≤ 1 := by
        dsimp only [δs]; rw [one_div]; exact inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ j + 2))
      have h2 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
      linarith
    have hδs_lim : Tendsto δs atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2))
    have hcont : ContinuousOn (D_fun z) (Set.Icc (0 : ℝ) (M : ℝ)) := by
      intro t ht
      have h0 : ContinuousAt (fun s : ℝ => 1 + Complex.exp (-2 * z * (s : ℂ))) t := by fun_prop
      exact ((continuousAt_clog (D_slit hz ht.1)).comp_of_eq h0 rfl).continuousWithinAt
    have hlhs_lim : Tendsto (fun j => ∫ t in δs j..(M : ℝ), D_fun z t) atTop
        (nhds (∫ t in (0 : ℝ)..(M : ℝ), D_fun z t)) := by
      have hsplit : ∀ j, ∫ t in δs j..(M : ℝ), D_fun z t =
          (∫ t in (0 : ℝ)..(M : ℝ), D_fun z t) - ∫ t in (0 : ℝ)..δs j, D_fun z t := by
        intro j
        have hi := intervalIntegral.integral_add_adjacent_intervals
          ((hcont.mono (Set.Icc_subset_Icc_right (hδs_le j))).intervalIntegrable_of_Icc (μ := volume) (hδs_pos j).le)
          ((hcont.mono (Set.Icc_subset_Icc_left (hδs_pos j).le)).intervalIntegrable_of_Icc (μ := volume) (hδs_le j))
        exact eq_sub_of_add_eq' hi
      simp_rw [hsplit]
      have h0lim : Tendsto (fun j => ∫ t in (0 : ℝ)..δs j, D_fun z t) atTop (nhds 0) := by
        obtain ⟨C, hC⟩ := (isCompact_Icc.image_of_continuousOn hcont).isBounded.subset_closedBall 0
        have hbd : ∀ j, ‖∫ t in (0 : ℝ)..δs j, D_fun z t‖ ≤ C * δs j := by
          intro j
          have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := δs j) (C := C)
            (f := D_fun z) (fun t ht => by
              rw [Set.uIoc_of_le (hδs_pos j).le] at ht
              have hmem : D_fun z t ∈ Metric.closedBall (0 : ℂ) C :=
                hC ⟨t, ⟨ht.1.le, le_trans ht.2 (hδs_le j)⟩, rfl⟩
              simpa [Metric.mem_closedBall, dist_zero_right] using hmem)
          simpa [abs_of_pos (hδs_pos j)] using this
        refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _) hbd ?_)
        simpa using hδs_lim.const_mul C
      simpa using tendsto_const_nhds.sub h0lim
    have hrhs_lim : Tendsto (fun j => ∑' k : ℕ, ((-1 : ℂ) ^ k / (((k + 1 : ℕ) : ℂ) ^ 2 * (2 * z))) *
          (Complex.exp (-2 * z * ((k + 1 : ℕ) : ℂ) * (δs j : ℂ)) -
           Complex.exp (-2 * z * ((k + 1 : ℕ) : ℂ) * (M : ℂ))))
        atTop
        (nhds (∑' k : ℕ, ((-1 : ℂ) ^ k / (((k + 1 : ℕ) : ℂ) ^ 2 * (2 * z))) *
          (1 - Complex.exp (-2 * z * ((k + 1 : ℕ) : ℂ) * (M : ℂ))))) := by
      have hdom : Summable (fun k : ℕ => (1 / ‖z‖) * ((1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2)) :=
        ((hasSum_nat_add_iff' 1).mpr hasSum_zeta_two).summable.mul_left _
      refine tendsto_tsum_of_dominated_convergence hdom (fun k => ?_) (Eventually.of_forall fun j k => ?_)
      · apply Tendsto.const_mul
        apply Tendsto.sub _ tendsto_const_nhds
        have : Tendsto (fun j => -2 * z * ((k + 1 : ℕ) : ℂ) * (δs j : ℂ)) atTop (nhds 0) := by
          simpa using (Complex.continuous_ofReal.continuousAt.tendsto.comp hδs_lim).const_mul
            (-2 * z * ((k + 1 : ℕ) : ℂ))
        simpa [Function.comp_def] using Complex.continuous_exp.continuousAt.tendsto.comp this
      · rw [norm_mul, norm_div, norm_pow, norm_neg, norm_one, one_pow, norm_mul, norm_pow,
          Complex.norm_natCast, norm_mul, Complex.norm_ofNat]
        have hsub : ‖Complex.exp (-2 * z * ((k + 1 : ℕ) : ℂ) * (δs j : ℂ)) -
            Complex.exp (-2 * z * ((k + 1 : ℕ) : ℂ) * (M : ℂ))‖ ≤ 2 := by
          refine le_trans (norm_sub_le _ _) ?_
          have h1 : ‖Complex.exp (-2 * z * ((k + 1 : ℕ) : ℂ) * (δs j : ℂ))‖ ≤ 1 := by
            rw [Complex.norm_exp]; apply Real.exp_le_one_iff.mpr
            have : (-2 * z * ((k + 1 : ℕ) : ℂ) * (δs j : ℂ)).re = -2 * z.re * ((k + 1 : ℕ) : ℝ) * δs j := by simp
            rw [this]; have hnn : 0 ≤ 2 * z.re * ((k + 1 : ℕ) : ℝ) * δs j := by have := hδs_pos j; positivity
            linarith
          have h2 : ‖Complex.exp (-2 * z * ((k + 1 : ℕ) : ℂ) * (M : ℂ))‖ ≤ 1 := by
            rw [Complex.norm_exp]; apply Real.exp_le_one_iff.mpr
            have : (-2 * z * ((k + 1 : ℕ) : ℂ) * (M : ℂ)).re = -2 * z.re * ((k + 1 : ℕ) : ℝ) * (M : ℝ) := by simp
            rw [this]; have hnn : 0 ≤ 2 * z.re * ((k + 1 : ℕ) : ℝ) * (M : ℝ) := by positivity
            linarith
          linarith
        calc (1 / (((k + 1 : ℕ) : ℝ) ^ 2 * (2 * ‖z‖))) *
              ‖Complex.exp (-2 * z * ((k + 1 : ℕ) : ℂ) * (δs j : ℂ)) -
               Complex.exp (-2 * z * ((k + 1 : ℕ) : ℂ) * (M : ℂ))‖
            ≤ (1 / (((k + 1 : ℕ) : ℝ) ^ 2 * (2 * ‖z‖))) * 2 :=
              mul_le_mul_of_nonneg_left hsub (by positivity)
          _ = (1 / ‖z‖) * ((1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2) := by
              field_simp [norm_ne_zero_iff.mpr hz0]
    exact tendsto_nhds_unique hlhs_lim (hrhs_lim.congr fun j => (hδM (δs j) (M : ℝ) (hδs_pos j) (hδs_le j)).symm)
  have hlim_rhs : Tendsto (fun M : ℕ =>
      ∑' k : ℕ, ((-1 : ℂ) ^ k / (((k + 1 : ℕ) : ℂ) ^ 2 * (2 * z))) *
        (1 - Complex.exp (-2 * z * ((k + 1 : ℕ) : ℂ) * (M : ℂ))))
      atTop
      (nhds (∑' k : ℕ, ((-1 : ℂ) ^ k / (((k + 1 : ℕ) : ℂ) ^ 2 * (2 * z))))) := by
    have hdom : Summable (fun k : ℕ => (1 / ‖z‖) * ((1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2)) :=
      ((hasSum_nat_add_iff' 1).mpr hasSum_zeta_two).summable.mul_left _
    refine tendsto_tsum_of_dominated_convergence hdom (fun k => ?_) (Eventually.of_forall fun M k => ?_)
    · have hexp0 : Tendsto (fun M : ℕ => Complex.exp (-2 * z * ((k + 1 : ℕ) : ℂ) * (M : ℂ))) atTop (nhds 0) := by
        refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
        have hfn : (fun M : ℕ => ‖Complex.exp (-2 * z * ((k + 1 : ℕ) : ℂ) * (M : ℂ))‖) =
            fun M : ℕ => Real.exp (-2 * z.re * ((k + 1 : ℕ) : ℝ)) ^ M := by
          ext M; rw [Complex.norm_exp, ← Real.exp_nat_mul]; congr 1; simp; ring
        rw [hfn]
        exact tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos _).le
          (Real.exp_lt_one_iff.mpr (by nlinarith [Nat.cast_pos (α := ℝ).mpr (Nat.succ_pos k)]))
      simpa using ((tendsto_const_nhds (x := (1 : ℂ))).sub hexp0).const_mul
        ((-1 : ℂ) ^ k / (((k + 1 : ℕ) : ℂ) ^ 2 * (2 * z)))
    · rw [norm_mul, norm_div, norm_pow, norm_neg, norm_one, one_pow, norm_mul, norm_pow,
        Complex.norm_natCast, norm_mul, Complex.norm_ofNat]
      have hsub : ‖1 - Complex.exp (-2 * z * ((k + 1 : ℕ) : ℂ) * (M : ℂ))‖ ≤ 2 := by
        refine le_trans (norm_sub_le _ _) ?_
        rw [norm_one, Complex.norm_exp]
        have : Real.exp ((-2 * z * ((k + 1 : ℕ) : ℂ) * (M : ℂ)).re) ≤ 1 := by
          apply Real.exp_le_one_iff.mpr
          have hre : (-2 * z * ((k + 1 : ℕ) : ℂ) * (M : ℂ)).re = -2 * z.re * ((k + 1 : ℕ) : ℝ) * (M : ℝ) := by simp
          rw [hre]; have hnn : 0 ≤ 2 * z.re * ((k + 1 : ℕ) : ℝ) * (M : ℝ) := by positivity
          linarith
        linarith
      calc (1 / (((k + 1 : ℕ) : ℝ) ^ 2 * (2 * ‖z‖))) *
            ‖1 - Complex.exp (-2 * z * ((k + 1 : ℕ) : ℂ) * (M : ℂ))‖
          ≤ (1 / (((k + 1 : ℕ) : ℝ) ^ 2 * (2 * ‖z‖))) * 2 :=
            mul_le_mul_of_nonneg_left hsub (by positivity)
        _ = (1 / ‖z‖) * ((1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2) := by
            field_simp [norm_ne_zero_iff.mpr hz0]
  have hval : (∑' k : ℕ, ((-1 : ℂ) ^ k / (((k + 1 : ℕ) : ℂ) ^ 2 * (2 * z)))) = (a0 : ℂ) / z := by
    have hpull : (fun k : ℕ => (-1 : ℂ) ^ k / (((k + 1 : ℕ) : ℂ) ^ 2 * (2 * z))) =
        fun k : ℕ => ((1 / (2 * z)) * (((-1 : ℝ) ^ k / ((k + 1 : ℕ) : ℝ) ^ 2 : ℝ) : ℂ)) := by
      ext k; push_cast; field_simp
    rw [hpull, tsum_mul_left, ← Complex.ofReal_tsum, tsum_alt_inv_nat_sq.tsum_eq]
    unfold a0; push_cast; field_simp [hz0]; norm_num
  rw [← hval]
  refine hlim_rhs.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with M hM
  exact (hM_eq M hM).symm

lemma norm_D_log_err_le {z : ℂ} (hz : 0 < z.re) {B : ℝ}
    (hB : ∀ M : ℕ, ∑ m ∈ Finset.range M,
      (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..1,
        s * (1 - s) * ‖D_fun2 z ((m : ℝ) + s)‖ ≤ B) :
    ‖(∑' m : ℕ, D_log_term z m) - ((a0 : ℂ) / z - (Real.log 2 : ℂ) / 2)‖ ≤ B := by
  have hsum_eq : ∀ M : ℕ,
      (∑ m ∈ Finset.range M, D_log_term z m) -
        ((∫ t in (0 : ℝ)..((M + 1 : ℕ) : ℝ), D_fun z t) - (Real.log 2 : ℂ) / 2) +
        D_fun z ((M + 1 : ℕ) : ℝ) / 2 =
      ∑ m ∈ Finset.range (M + 1),
        (1 / 2 : ℂ) * ∫ s in (0 : ℝ)..1,
          ((s * (1 - s) : ℝ) : ℂ) * D_fun2 z ((m : ℝ) + s) := by
    intro M
    have htel : ∑ m ∈ Finset.range (M + 1),
        ((D_fun z (m : ℝ) + D_fun z ((m + 1 : ℕ) : ℝ)) / 2 -
          ∫ t in (m : ℝ)..((m + 1 : ℕ) : ℝ), D_fun z t) =
        ∑ m ∈ Finset.range (M + 1),
          (1 / 2 : ℂ) * ∫ s in (0 : ℝ)..1,
            ((s * (1 - s) : ℝ) : ℂ) * D_fun2 z ((m : ℝ) + s) :=
      Finset.sum_congr rfl fun m _ => trapezoid_interval hz m
    rw [← htel, Finset.sum_sub_distrib]
    have hint : ∑ m ∈ Finset.range (M + 1), ∫ t in (m : ℝ)..((m + 1 : ℕ) : ℝ), D_fun z t =
        ∫ t in (0 : ℝ)..((M + 1 : ℕ) : ℝ), D_fun z t := by
      have := intervalIntegral.sum_integral_adjacent_intervals
        (f := D_fun z) (a := fun m : ℕ => (m : ℝ)) (n := M + 1)
        (fun m _ => by
          have hc : ContinuousOn (D_fun z) (Set.Icc (m : ℝ) ((m + 1 : ℕ) : ℝ)) := by
            intro t ht
            have ht0 : 0 ≤ t := le_trans (Nat.cast_nonneg m) ht.1
            have h0 : ContinuousAt (fun s : ℝ => 1 + Complex.exp (-2 * z * (s : ℂ))) t := by fun_prop
            exact ((continuousAt_clog (D_slit hz ht0)).comp_of_eq h0 rfl).continuousWithinAt
          exact hc.intervalIntegrable_of_Icc (μ := volume) (by push_cast; linarith))
      simpa using this
    rw [hint]
    have hf0 : D_fun z 0 = (Real.log 2 : ℂ) := by
      unfold D_fun; norm_num
    have hsplit_s : ∀ K : ℕ, ∑ m ∈ Finset.range (K + 1), (D_fun z (m : ℝ) + D_fun z ((m + 1 : ℕ) : ℝ)) / 2 =
        (Real.log 2 : ℂ) / 2 + (∑ m ∈ Finset.range K, D_log_term z m) + D_fun z ((K + 1 : ℕ) : ℝ) / 2 := by
      intro K; induction K with
      | zero =>
        simp only [Finset.sum_range_one, Finset.range_zero, Finset.sum_empty, Nat.cast_zero, add_zero, zero_add]
        rw [hf0]; ring
      | succ K ih =>
        rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
        have : D_log_term z K = D_fun z ((K + 1 : ℕ) : ℝ) := rfl
        rw [this]; ring
    rw [hsplit_s M]; ring
  have hnorm_M : ∀ M : ℕ,
      ‖(∑ m ∈ Finset.range M, D_log_term z m) -
        ((∫ t in (0 : ℝ)..((M + 1 : ℕ) : ℝ), D_fun z t) - (Real.log 2 : ℂ) / 2) +
        D_fun z ((M + 1 : ℕ) : ℝ) / 2‖ ≤ B := by
    intro M
    rw [hsum_eq M]
    calc ‖∑ m ∈ Finset.range (M + 1),
            (1 / 2 : ℂ) * ∫ s in (0 : ℝ)..1,
              ((s * (1 - s) : ℝ) : ℂ) * D_fun2 z ((m : ℝ) + s)‖
        ≤ ∑ m ∈ Finset.range (M + 1),
            ‖(1 / 2 : ℂ) * ∫ s in (0 : ℝ)..1,
              ((s * (1 - s) : ℝ) : ℂ) * D_fun2 z ((m : ℝ) + s)‖ := norm_sum_le _ _
      _ ≤ ∑ m ∈ Finset.range (M + 1),
            (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..1,
              s * (1 - s) * ‖D_fun2 z ((m : ℝ) + s)‖ := by
          refine Finset.sum_le_sum fun m _ => ?_
          rw [norm_mul, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num]
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          refine le_trans (intervalIntegral.norm_integral_le_integral_norm (by norm_num : (0 : ℝ) ≤ 1)) ?_
          apply le_of_eq; apply intervalIntegral.integral_congr; intro s hs
          rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hs
          dsimp only
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg hs.1 (by linarith [hs.2]))]
      _ ≤ B := hB (M + 1)
  have hlim_sum : Tendsto (fun M : ℕ => ∑ m ∈ Finset.range M, D_log_term z m) atTop
      (nhds (∑' m : ℕ, D_log_term z m)) := (summable_D_log_term hz).hasSum.tendsto_sum_nat
  have hlim_int : Tendsto (fun M : ℕ => ∫ t in (0 : ℝ)..((M + 1 : ℕ) : ℝ), D_fun z t) atTop
      (nhds ((a0 : ℂ) / z)) := (integral_D_fun_eq_a0_div hz).comp (tendsto_add_atTop_nat 1)
  have hlim_end : Tendsto (fun M : ℕ => D_fun z ((M + 1 : ℕ) : ℝ) / 2) atTop (nhds 0) := by
    have : Tendsto (fun M : ℕ => D_log_term z M) atTop (nhds 0) :=
      (summable_D_log_term hz).tendsto_atTop_zero
    simpa [D_log_term, D_fun] using this.div_const 2
  have hlim_all := ((hlim_sum.sub (hlim_int.sub (tendsto_const_nhds (x := (Real.log 2 : ℂ) / 2)))).add hlim_end).norm
  simpa using le_of_tendsto hlim_all (Eventually.of_forall hnorm_M)

private lemma D_trap_err_cone {e θ K c_K : ℝ} (he : 0 < e) (hK : 0 < K)
    (hθ : |θ| ≤ K * e) (hc_pos : 0 < c_K) (hc_le : c_K ≤ 1 - Real.exp (-(3 / (2 * K)))) :
    let z : ℂ := ⟨e, θ⟩
    ‖(∑' m : ℕ, D_log_term z m) - ((a0 : ℂ) / z - (Real.log 2 : ℂ) / 2)‖ ≤
      (1 / 3 : ℝ) * (1 + K ^ 2) * e ^ 2 *
        ((1 / (1 - Real.exp (-2 * e))) / c_K ^ 2) := by
  have hz_re : 0 < (⟨e, θ⟩ : ℂ).re := he
  refine norm_D_log_err_le hz_re ?_
  intro M
  have hterm : ∀ m : ℕ,
      (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..1,
        s * (1 - s) * ‖D_fun2 ⟨e, θ⟩ ((m : ℝ) + s)‖ ≤
      (1 / 3 : ℝ) * (1 + K ^ 2) * e ^ 2 / c_K ^ 2 * Real.exp (-2 * e) ^ m := by
    intro m
    have hbd : ∀ s ∈ Set.Icc (0 : ℝ) 1,
        ‖D_fun2 ⟨e, θ⟩ ((m : ℝ) + s)‖ ≤
          4 * (1 + K ^ 2) * e ^ 2 / c_K ^ 2 * Real.exp (-2 * e) ^ m := by
      intro s hs
      set t := (m : ℝ) + s
      have ht0 : 0 ≤ t := add_nonneg (Nat.cast_nonneg m) hs.1
      have hden_ge : c_K ≤ ‖1 + Complex.exp (-2 * (⟨e, θ⟩ : ℂ) * (t : ℂ))‖ := by
        set u := 2 * e * t
        set v := 2 * θ * t
        have heq_exp : -2 * (⟨e, θ⟩ : ℂ) * (t : ℂ) = -(⟨u, v⟩ : ℂ) := by
          apply Complex.ext <;> simp [u, v]
        rw [heq_exp]
        by_cases hu : u ≤ 3 / (2 * K)
        · have hv : |v| ≤ 3 / 2 := by
            have : |v| = 2 * |θ| * t := by
              dsimp only [v]; rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonneg ht0]
            rw [this]
            calc 2 * |θ| * t ≤ 2 * (K * e) * t := by nlinarith
              _ = K * u := by dsimp only [u]; ring
              _ ≤ K * (3 / (2 * K)) := by nlinarith
              _ = 3 / 2 := by field_simp [ne_of_gt hK]
          have hcos : 0 ≤ Real.cos v := Real.cos_nonneg_of_mem_Icc (by
            have hpi : (3 / 2 : ℝ) ≤ Real.pi / 2 := by linarith [Real.pi_gt_three]
            exact abs_le.mp (le_trans hv hpi))
          have h1 := norm_one_add_cexp_ge_one_of_cos_nonneg (u := u) hcos
          have hc1 : c_K ≤ 1 := le_trans hc_le (by linarith [Real.exp_pos (-(3 / (2 * K)))])
          linarith
        · have hsub := norm_one_add_cexp_ge_sub u v
          have hle : Real.exp (-u) ≤ Real.exp (-(3 / (2 * K))) := Real.exp_le_exp.mpr (by linarith)
          linarith
      have hnum_z : ‖(⟨e, θ⟩ : ℂ)‖ ^ 2 ≤ (1 + K ^ 2) * e ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        have hθ2 : θ ^ 2 ≤ (K * e) ^ 2 := by
          have := abs_le.mp hθ; nlinarith
        dsimp only; nlinarith
      have hnum_e : ‖Complex.exp (-2 * (⟨e, θ⟩ : ℂ) * (t : ℂ))‖ ≤ Real.exp (-2 * e) ^ m := by
        rw [Complex.norm_exp, ← Real.exp_nat_mul]
        apply Real.exp_le_exp.mpr
        have hre : (-2 * (⟨e, θ⟩ : ℂ) * (t : ℂ)).re = -2 * e * t := by simp
        rw [hre]; dsimp only [t]; nlinarith [hs.1]
      unfold D_fun2
      rw [norm_div, norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_ofNat]
      have hden_sq : c_K ^ 2 ≤ ‖1 + Complex.exp (-2 * (⟨e, θ⟩ : ℂ) * (t : ℂ))‖ ^ 2 := by nlinarith
      have hnum_le : 4 * ‖(⟨e, θ⟩ : ℂ)‖ ^ 2 * ‖Complex.exp (-2 * (⟨e, θ⟩ : ℂ) * (t : ℂ))‖ ≤
          4 * ((1 + K ^ 2) * e ^ 2) * Real.exp (-2 * e) ^ m := by
        have := mul_le_mul hnum_z hnum_e (norm_nonneg _) (by positivity)
        linarith
      calc 4 * ‖(⟨e, θ⟩ : ℂ)‖ ^ 2 * ‖Complex.exp (-2 * (⟨e, θ⟩ : ℂ) * (t : ℂ))‖ /
            ‖1 + Complex.exp (-2 * (⟨e, θ⟩ : ℂ) * (t : ℂ))‖ ^ 2
          ≤ 4 * ((1 + K ^ 2) * e ^ 2) * Real.exp (-2 * e) ^ m / c_K ^ 2 :=
            div_le_div₀ (by positivity) hnum_le (by positivity) hden_sq
        _ = 4 * (1 + K ^ 2) * e ^ 2 / c_K ^ 2 * Real.exp (-2 * e) ^ m := by ring
    have hcont : ContinuousOn (fun s : ℝ => s * (1 - s) * ‖D_fun2 ⟨e, θ⟩ ((m : ℝ) + s)‖) (Set.Icc (0 : ℝ) 1) := by
      intro s hs
      have ht0 : 0 ≤ (m : ℝ) + s := add_nonneg (Nat.cast_nonneg m) hs.1
      have hne := D_denom_ne_zero hz_re ht0
      have h1 : ContinuousAt (fun u : ℝ => 4 * (⟨e, θ⟩ : ℂ) ^ 2 *
          Complex.exp (-2 * (⟨e, θ⟩ : ℂ) * (((m : ℝ) + u : ℝ) : ℂ))) s := by fun_prop
      have h2 : ContinuousAt (fun u : ℝ =>
          (1 + Complex.exp (-2 * (⟨e, θ⟩ : ℂ) * (((m : ℝ) + u : ℝ) : ℂ))) ^ 2) s := by fun_prop
      have hd : ContinuousAt (fun u : ℝ => D_fun2 ⟨e, θ⟩ ((m : ℝ) + u)) s :=
        h1.div h2 (pow_ne_zero 2 hne)
      exact ((by fun_prop : ContinuousAt (fun u : ℝ => u * (1 - u)) s).mul hd.norm).continuousWithinAt
    have hint_le : ∫ s in (0 : ℝ)..1, s * (1 - s) * ‖D_fun2 ⟨e, θ⟩ ((m : ℝ) + s)‖ ≤
        ∫ s in (0 : ℝ)..1, s * (1 - s) * (4 * (1 + K ^ 2) * e ^ 2 / c_K ^ 2 * Real.exp (-2 * e) ^ m) :=
      intervalIntegral.integral_mono_on (by norm_num)
        (hcont.intervalIntegrable_of_Icc (by norm_num))
        ((by fun_prop : Continuous _).intervalIntegrable 0 1)
        (fun s hs => mul_le_mul_of_nonneg_left (hbd s hs) (mul_nonneg hs.1 (by linarith [hs.2])))
    have hint_val : ∫ s in (0 : ℝ)..1, s * (1 - s) = 1 / 6 := by
      have hd : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt (fun x : ℝ => x ^ 2 / 2 - x ^ 3 / 3) (s * (1 - s)) s := by
        intro s _
        have := ((hasDerivAt_pow 2 s).div_const 2).sub ((hasDerivAt_pow 3 s).div_const 3)
        exact this.congr_deriv (by ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((by fun_prop : Continuous _).intervalIntegrable 0 1)]
      norm_num
    rw [intervalIntegral.integral_mul_const, hint_val] at hint_le
    calc (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..1, s * (1 - s) * ‖D_fun2 ⟨e, θ⟩ ((m : ℝ) + s)‖
        ≤ (1 / 2 : ℝ) * (1 / 6 * (4 * (1 + K ^ 2) * e ^ 2 / c_K ^ 2 * Real.exp (-2 * e) ^ m)) :=
          mul_le_mul_of_nonneg_left hint_le (by norm_num)
      _ = (1 / 3 : ℝ) * (1 + K ^ 2) * e ^ 2 / c_K ^ 2 * Real.exp (-2 * e) ^ m := by ring
  have hρ0 : 0 ≤ Real.exp (-2 * e) := (Real.exp_pos _).le
  have hρ1 : Real.exp (-2 * e) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  calc
    ∑ m ∈ Finset.range M, (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..1,
        s * (1 - s) * ‖D_fun2 ⟨e, θ⟩ ((m : ℝ) + s)‖
        ≤ ∑ m ∈ Finset.range M, (1 / 3 : ℝ) * (1 + K ^ 2) * e ^ 2 / c_K ^ 2 * Real.exp (-2 * e) ^ m :=
          Finset.sum_le_sum fun m _ => hterm m
    _ = ((1 / 3 : ℝ) * (1 + K ^ 2) * e ^ 2 / c_K ^ 2) * ∑ m ∈ Finset.range M, Real.exp (-2 * e) ^ m := by
          rw [← Finset.mul_sum]
    _ ≤ ((1 / 3 : ℝ) * (1 + K ^ 2) * e ^ 2 / c_K ^ 2) * ∑' m : ℕ, Real.exp (-2 * e) ^ m :=
          mul_le_mul_of_nonneg_left
            ((summable_geometric_of_lt_one hρ0 hρ1).sum_le_tsum _ fun _ _ => pow_nonneg hρ0 _)
            (by positivity)
    _ = (1 / 3 : ℝ) * (1 + K ^ 2) * e ^ 2 * ((1 / (1 - Real.exp (-2 * e))) / c_K ^ 2) := by
          rw [tsum_geometric_of_lt_one hρ0 hρ1]; ring

lemma D_eval_near_zero {e θ : ℝ} (he : 0 < e) (he_hi : e ≤ 0.00642) (hθ : |θ| ≤ e) :
    let z : ℂ := ⟨e, θ⟩
    ‖D_eval z / (Complex.exp ((a0 : ℂ) / z) / (Real.sqrt 2 : ℂ)) - 1‖ ≤ 1 / 100 := by
  dsimp only
  set z : ℂ := ⟨e, θ⟩
  have hlog : ‖(∑' m : ℕ, D_log_term z m) - ((a0 : ℂ) / z - (Real.log 2 : ℂ) / 2)‖ ≤ 1 / 150 := by
    have hc_le : (3 / 4 : ℝ) ≤ 1 - Real.exp (-(3 / (2 * (1 : ℝ)))) := by
      have he32 : (4 : ℝ) ≤ Real.exp (3 / 2) := by
        have hsq : Real.exp (3 / 2) ^ 2 = Real.exp 3 := by rw [← Real.exp_nat_mul]; norm_num
        have he3 : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
        have he1 : (2.71 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        have h16 : (16 : ℝ) ≤ Real.exp 3 := by rw [he3]; nlinarith [sq_nonneg (Real.exp 1 - 2.71)]
        nlinarith [Real.exp_pos (3 / 2)]
      have hneg : Real.exp (-(3 / (2 * (1 : ℝ)))) = (Real.exp (3 / 2))⁻¹ := by
        rw [← Real.exp_neg]; congr 1; ring
      rw [hneg]
      have hinv : (Real.exp (3 / 2))⁻¹ ≤ (4 : ℝ)⁻¹ := inv_anti₀ (by norm_num) he32
      norm_num at hinv; linarith
    have h1 := D_trap_err_cone he (by norm_num : (0 : ℝ) < 1) (by simpa using hθ)
      (by norm_num : (0 : ℝ) < 3 / 4) hc_le
    have hden : (3 / 2 : ℝ) * e ≤ 1 - Real.exp (-2 * e) := by
      have hle : Real.exp (-2 * e) ≤ 1 / (1 + 2 * e) := by
        rw [show -2 * e = -(2 * e) by ring, Real.exp_neg, one_div]
        exact inv_anti₀ (by linarith) (by linarith [Real.add_one_le_exp (2 * e)])
      have hdiff : 1 - 1 / (1 + 2 * e) = 2 * e / (1 + 2 * e) := by
        field_simp [show 1 + 2 * e ≠ 0 by linarith]; ring
      have : (3 / 2 : ℝ) * e ≤ 2 * e / (1 + 2 * e) := by
        rw [le_div_iff₀ (by linarith)]; nlinarith
      linarith
    have hstep1 : 1 / (1 - Real.exp (-2 * e)) ≤ 1 / ((3 / 2 : ℝ) * e) :=
      one_div_le_one_div_of_le (by positivity) hden
    calc ‖(∑' m : ℕ, D_log_term z m) - ((a0 : ℂ) / z - (Real.log 2 : ℂ) / 2)‖
        ≤ (1 / 3 : ℝ) * (1 + 1 ^ 2) * e ^ 2 * ((1 / (1 - Real.exp (-2 * e))) / (3 / 4) ^ 2) := h1
      _ ≤ (1 / 3 : ℝ) * 2 * e ^ 2 * ((1 / ((3 / 2 : ℝ) * e)) / (3 / 4) ^ 2) := by
          have := div_le_div_of_nonneg_right hstep1 (by norm_num : (0 : ℝ) ≤ (3 / 4) ^ 2)
          have h2 := mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ (1 / 3) * 2 * e ^ 2)
          norm_num at h2 ⊢; linarith
      _ = (64 / 81 : ℝ) * e := by field_simp [ne_of_gt he]; ring
      _ ≤ 1 / 150 := by linarith
  have hratio : D_eval z / (Complex.exp ((a0 : ℂ) / z) / (Real.sqrt 2 : ℂ)) =
      Complex.exp ((∑' m : ℕ, D_log_term z m) - ((a0 : ℂ) / z - (Real.log 2 : ℂ) / 2)) := by
    unfold D_eval
    have hsq2 : Complex.exp ((Real.log 2 : ℂ) / 2) = (Real.sqrt 2 : ℂ) := by
      rw [show (Real.log 2 : ℂ) / 2 = ((Real.log 2 / 2 : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_exp]
      congr 1
      rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      ring_nf
    rw [Complex.exp_sub, Complex.exp_sub, hsq2]
  rw [hratio]
  set w := (∑' m : ℕ, D_log_term z m) - ((a0 : ℂ) / z - (Real.log 2 : ℂ) / 2)
  have hw : ‖w‖ ≤ 1 := le_trans hlog (by norm_num)
  have h1 := Complex.norm_exp_sub_one_sub_id_le hw
  have htri := norm_add_le (Complex.exp w - 1 - w) w
  rw [sub_add_cancel] at htri
  nlinarith [norm_nonneg w]

lemma D_eval_cone_le {e θ : ℝ} (he : 0 < e) (he_hi : e ≤ 0.00642) (hθ : |θ| ≤ 4 * e) :
    ‖D_eval ⟨e, θ⟩‖ ≤ Real.exp ((a0 : ℂ) / ⟨e, θ⟩).re := by
  set z : ℂ := ⟨e, θ⟩
  have hc_le : (3 / 10 : ℝ) ≤ 1 - Real.exp (-(3 / (2 * (4 : ℝ)))) := by
    have he38 : (10 / 7 : ℝ) ≤ Real.exp (3 / 8) := by
      have := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 8) 3
      simp [Finset.sum_range_succ, Nat.factorial] at this
      linarith
    have hneg : Real.exp (-(3 / (2 * (4 : ℝ)))) = (Real.exp (3 / 8))⁻¹ := by
      rw [← Real.exp_neg]; congr 1; ring
    rw [hneg]
    have hinv : (Real.exp (3 / 8))⁻¹ ≤ (10 / 7 : ℝ)⁻¹ := inv_anti₀ (by norm_num) he38
    norm_num at hinv; linarith
  have h1 := D_trap_err_cone he (by norm_num : (0 : ℝ) < 4) hθ
    (by norm_num : (0 : ℝ) < 3 / 10) hc_le
  have hden : (3 / 2 : ℝ) * e ≤ 1 - Real.exp (-2 * e) := by
    have hle : Real.exp (-2 * e) ≤ 1 / (1 + 2 * e) := by
      rw [show -2 * e = -(2 * e) by ring, Real.exp_neg, one_div]
      exact inv_anti₀ (by linarith) (by linarith [Real.add_one_le_exp (2 * e)])
    have hdiff : 1 - 1 / (1 + 2 * e) = 2 * e / (1 + 2 * e) := by
      field_simp [show 1 + 2 * e ≠ 0 by linarith]; ring
    have : (3 / 2 : ℝ) * e ≤ 2 * e / (1 + 2 * e) := by
      rw [le_div_iff₀ (by linarith)]; nlinarith
    linarith
  have hstep1 : 1 / (1 - Real.exp (-2 * e)) ≤ 1 / ((3 / 2 : ℝ) * e) :=
    one_div_le_one_div_of_le (by positivity) hden
  have hlog : ‖(∑' m : ℕ, D_log_term z m) - ((a0 : ℂ) / z - (Real.log 2 : ℂ) / 2)‖ ≤ 0.34 := by
    calc ‖(∑' m : ℕ, D_log_term z m) - ((a0 : ℂ) / z - (Real.log 2 : ℂ) / 2)‖
        ≤ (1 / 3 : ℝ) * (1 + 4 ^ 2) * e ^ 2 * ((1 / (1 - Real.exp (-2 * e))) / (3 / 10) ^ 2) := h1
      _ ≤ (1 / 3 : ℝ) * 17 * e ^ 2 * ((1 / ((3 / 2 : ℝ) * e)) / (3 / 10) ^ 2) := by
          have := div_le_div_of_nonneg_right hstep1 (by norm_num : (0 : ℝ) ≤ (3 / 10) ^ 2)
          have h2 := mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ (1 / 3) * 17 * e ^ 2)
          norm_num at h2 ⊢; linarith
      _ = (3400 / 81 : ℝ) * e := by field_simp [ne_of_gt he]; ring
      _ ≤ 0.34 := by linarith
  have hre_err : (∑' m : ℕ, D_log_term z m).re ≤ ((a0 : ℂ) / z).re := by
    have hlog2 : (0.68 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hsub : (∑' m : ℕ, D_log_term z m).re - (((a0 : ℂ) / z).re - Real.log 2 / 2) ≤
        ‖(∑' m : ℕ, D_log_term z m) - ((a0 : ℂ) / z - (Real.log 2 : ℂ) / 2)‖ := by
      have : (∑' m : ℕ, D_log_term z m).re - (((a0 : ℂ) / z).re - Real.log 2 / 2) =
          ((∑' m : ℕ, D_log_term z m) - ((a0 : ℂ) / z - (Real.log 2 : ℂ) / 2)).re := by
        have h2 : ((Real.log 2 : ℂ) / 2).re = Real.log 2 / 2 := by
          rw [show (Real.log 2 : ℂ) / 2 = ((Real.log 2 / 2 : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_re]
        simp only [Complex.sub_re, h2]
      have hre_le := Complex.re_le_norm ((∑' m : ℕ, D_log_term z m) - ((a0 : ℂ) / z - (Real.log 2 : ℂ) / 2))
      linarith
    linarith
  unfold D_eval
  rw [Complex.norm_exp]
  exact Real.exp_le_exp.mpr hre_err

lemma D_eval_real_le {e : ℝ} (he : 0 < e) (he_hi : e ≤ 0.00642) :
    ‖D_eval ⟨e, 0⟩‖ ≤ Real.exp (a0 / e) := by
  have := D_eval_cone_le he he_hi (by simp; linarith : |(0 : ℝ)| ≤ 4 * e)
  have hre : ((a0 : ℂ) / (⟨e, 0⟩ : ℂ)).re = a0 / e := by
    have : (⟨e, 0⟩ : ℂ) = (e : ℂ) := rfl
    rw [this, ← Complex.ofReal_div, Complex.ofReal_re]
  rwa [hre] at this

lemma norm_D_eval_eq_exp_re {e : ℝ} (he : 0 < e) (θ : ℝ) :
    ‖D_eval ⟨e, θ⟩‖ = Real.exp (∑' m : ℕ, (D_log_term ⟨e, θ⟩ m).re) := by
  unfold D_eval
  rw [Complex.norm_exp]
  congr 1
  exact Complex.re_tsum (summable_D_log_term (z := ⟨e, θ⟩) he)

end Tripod

end

import Tripod.EvenLocalD
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation

open Complex Real Filter MeasureTheory Topology

noncomputable section

namespace Tripod

lemma summable_int_exp_neg_sq {c : ℝ} (hc : 0 < c) :
    Summable (fun n : ℤ => Real.exp (-c * (n : ℝ) ^ 2)) := by
  have hs := summable_exp_neg_mul_nat_sq hc
  have hpos : Summable (fun k : ℕ => Real.exp (-c * ((k : ℤ) : ℝ) ^ 2)) := by simpa using hs
  have hneg : Summable (fun k : ℕ => Real.exp (-c * ((-((k : ℤ) + 1) : ℤ) : ℝ) ^ 2)) := by
    refine (hs.comp_injective Nat.succ_injective).congr fun k => ?_
    show Real.exp (-c * ((k + 1 : ℕ) : ℝ) ^ 2) = Real.exp (-c * ((-((k : ℤ) + 1) : ℤ) : ℝ) ^ 2)
    congr 1; rw [show ((-((k : ℤ) + 1) : ℤ) : ℝ) ^ 2 = ((k + 1 : ℕ) : ℝ) ^ 2 by push_cast; ring]
  exact (hpos.hasSum.of_nat_of_neg_add_one (f := fun n : ℤ => Real.exp (-c * (n : ℝ) ^ 2)) hneg.hasSum).summable

/-!  Definitions of `Psi_eval`, `G_eval`, and `R_eval` -/

def Psi_eval (z : ℂ) : ℂ :=
  ∑' k : ℕ, Complex.exp (-z * ((k * (k + 1) / 2 : ℕ) : ℂ))

def G_eval (z : ℂ) : ℂ :=
  D_eval z * Psi_eval z

def R_eval (z : ℂ) : ℂ :=
  ∑' j : ℕ, (-1 : ℂ) ^ j * Complex.exp (-z * ((j * (j + 2) : ℕ) : ℂ)) /
    (1 + Complex.exp (-z * ((2 * j + 1 : ℕ) : ℂ)))

/-!  Moment bounds for Gaussian sums -/

lemma sum_sq_exp_neg_mul_sq_le {c : ℝ} (hc : 0 < c) :
    ∑' m : ℕ, (m : ℝ) ^ 2 * Real.exp (-c * (m : ℝ) ^ 2) ≤
      Real.sqrt (Real.pi / c) / (2 * c) + 2 / (c * Real.exp 1) := by
  let f : ℝ → ℝ := fun t => t ^ 2 * Real.exp (-c * t ^ 2)
  have hf_nn : ∀ t, 0 ≤ f t := fun t => mul_nonneg (sq_nonneg t) (Real.exp_pos _).le
  have hf_cont : Continuous f := by fun_prop
  have hf_max : ∀ t : ℝ, f t ≤ 1 / (c * Real.exp 1) := by
    intro t
    have h1 : c * t ^ 2 ≤ Real.exp (c * t ^ 2 - 1) := by
      have := Real.add_one_le_exp (c * t ^ 2 - 1); linarith
    have h2 : Real.exp (c * t ^ 2 - 1) = Real.exp (c * t ^ 2) / Real.exp 1 := by
      rw [Real.exp_sub]
    rw [h2] at h1
    have h3 : c * t ^ 2 * Real.exp (-c * t ^ 2) ≤ 1 / Real.exp 1 := by
      have hmul := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-c * t ^ 2)).le
      have hcancel : Real.exp (c * t ^ 2) / Real.exp 1 * Real.exp (-c * t ^ 2) = 1 / Real.exp 1 := by
        rw [div_mul_eq_mul_div, ← Real.exp_add]; simp
      linarith
    have := div_le_div_of_nonneg_right h3 hc.le
    calc t ^ 2 * Real.exp (-c * t ^ 2)
        = (c * t ^ 2 * Real.exp (-c * t ^ 2)) / c := by field_simp [ne_of_gt hc]
      _ ≤ (1 / Real.exp 1) / c := this
      _ = 1 / (c * Real.exp 1) := by rw [div_div, mul_comm]
  have hf_inc : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → b ^ 2 ≤ 1 / c → f a ≤ f b := by
    intro a b ha hab hb
    have hderiv : ∀ t ∈ Set.uIcc a b,
        HasDerivAt f (2 * t * (1 - c * t ^ 2) * Real.exp (-c * t ^ 2)) t := by
      intro t _
      have h1 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
      have h2 : HasDerivAt (fun x : ℝ => Real.exp (-c * x ^ 2)) (-2 * c * t * Real.exp (-c * t ^ 2)) t := by
        have hlin : HasDerivAt (fun x : ℝ => -c * x ^ 2) (-2 * c * t) t :=
          ((hasDerivAt_pow 2 t).const_mul (-c)).congr_deriv (by ring)
        exact hlin.exp.congr_deriv (by ring)
      exact (h1.mul h2).congr_deriv (by ring)
    have hnn : ∀ t ∈ Set.Icc a b, 0 ≤ 2 * t * (1 - c * t ^ 2) * Real.exp (-c * t ^ 2) := by
      intro t ht
      have ht0 : 0 ≤ t := le_trans ha ht.1
      have hct : c * t ^ 2 ≤ 1 := by
        have : t ^ 2 ≤ b ^ 2 := by nlinarith [ht.2]
        have : c * b ^ 2 ≤ 1 := by
          have := mul_le_mul_of_nonneg_left hb hc.le
          rwa [mul_one_div_cancel (ne_of_gt hc)] at this
        nlinarith
      exact mul_nonneg (mul_nonneg (by linarith) (by linarith)) (Real.exp_pos _).le
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv ((by fun_prop : Continuous _).intervalIntegrable a b)
    have hint_nn : 0 ≤ ∫ t in a..b, 2 * t * (1 - c * t ^ 2) * Real.exp (-c * t ^ 2) :=
      intervalIntegral.integral_nonneg hab hnn
    linarith
  have hf_dec : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → 1 / c ≤ a ^ 2 → f b ≤ f a := by
    intro a b ha hab ha_ge
    have hderiv : ∀ t ∈ Set.uIcc a b,
        HasDerivAt f (2 * t * (1 - c * t ^ 2) * Real.exp (-c * t ^ 2)) t := by
      intro t _
      have h1 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
      have h2 : HasDerivAt (fun x : ℝ => Real.exp (-c * x ^ 2)) (-2 * c * t * Real.exp (-c * t ^ 2)) t := by
        have hlin : HasDerivAt (fun x : ℝ => -c * x ^ 2) (-2 * c * t) t :=
          ((hasDerivAt_pow 2 t).const_mul (-c)).congr_deriv (by ring)
        exact hlin.exp.congr_deriv (by ring)
      exact (h1.mul h2).congr_deriv (by ring)
    have hnp : ∀ t ∈ Set.Icc a b, 2 * t * (1 - c * t ^ 2) * Real.exp (-c * t ^ 2) ≤ 0 := by
      intro t ht
      have ht0 : 0 ≤ t := le_trans ha ht.1
      have hct : 1 ≤ c * t ^ 2 := by
        have : a ^ 2 ≤ t ^ 2 := by nlinarith [ht.1]
        have : 1 ≤ c * a ^ 2 := by
          have := mul_le_mul_of_nonneg_left ha_ge hc.le
          rwa [mul_one_div_cancel (ne_of_gt hc)] at this
        nlinarith
      exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)) (Real.exp_pos _).le
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv ((by fun_prop : Continuous _).intervalIntegrable a b)
    have hint_np : ∫ t in a..b, 2 * t * (1 - c * t ^ 2) * Real.exp (-c * t ^ 2) ≤ 0 := by
      have h := intervalIntegral.integral_nonneg (μ := volume) hab (fun t ht => neg_nonneg.mpr (hnp t ht))
      rw [intervalIntegral.integral_neg] at h; linarith
    linarith
  have hint_val : ∀ N : ℕ, ∫ t in (0 : ℝ)..(N : ℝ), f t ≤ Real.sqrt (Real.pi / c) / (2 * c) := by
    intro N
    have hprim : ∀ t ∈ Set.uIcc (0 : ℝ) (N : ℝ),
        HasDerivAt (fun x : ℝ => -x / (2 * c) * Real.exp (-c * x ^ 2))
          (f t - (1 / (2 * c)) * Real.exp (-c * t ^ 2)) t := by
      intro t _
      have h1 : HasDerivAt (fun x : ℝ => -x / (2 * c)) (-1 / (2 * c)) t := by
        exact ((hasDerivAt_id t).neg.div_const (2 * c)).congr_deriv (by ring)
      have h2 : HasDerivAt (fun x : ℝ => Real.exp (-c * x ^ 2)) (-2 * c * t * Real.exp (-c * t ^ 2)) t := by
        have hlin : HasDerivAt (fun x : ℝ => -c * x ^ 2) (-2 * c * t) t :=
          ((hasDerivAt_pow 2 t).const_mul (-c)).congr_deriv (by ring)
        exact hlin.exp.congr_deriv (by ring)
      refine (h1.mul h2).congr_deriv ?_
      dsimp only [f]; field_simp [ne_of_gt hc]; ring
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hprim
      ((by fun_prop : Continuous _).intervalIntegrable 0 (N : ℝ))
    have hsub : ∫ t in (0 : ℝ)..(N : ℝ), (f t - (1 / (2 * c)) * Real.exp (-c * t ^ 2)) =
        (∫ t in (0 : ℝ)..(N : ℝ), f t) - (1 / (2 * c)) * ∫ t in (0 : ℝ)..(N : ℝ), Real.exp (-c * t ^ 2) := by
      rw [intervalIntegral.integral_sub (hf_cont.intervalIntegrable 0 (N : ℝ))
        ((by fun_prop : Continuous _).intervalIntegrable 0 (N : ℝ)),
        intervalIntegral.integral_const_mul]
    rw [hsub] at hftc
    have hneg_end : -(N : ℝ) / (2 * c) * Real.exp (-c * (N : ℝ) ^ 2) -
        -(0 : ℝ) / (2 * c) * Real.exp (-c * (0 : ℝ) ^ 2) ≤ 0 := by
      simp only [neg_zero, zero_div, zero_mul, sub_zero]
      exact mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) N]) (by linarith)) (Real.exp_pos _).le
    have hg : ∫ t in (0 : ℝ)..(N : ℝ), Real.exp (-c * t ^ 2) ≤ Real.sqrt (Real.pi / c) / 2 := by
      rw [intervalIntegral.integral_of_le (Nat.cast_nonneg N)]
      calc ∫ t in Set.Ioc (0 : ℝ) (N : ℝ), Real.exp (-c * t ^ 2)
          ≤ ∫ t in Set.Ioi (0 : ℝ), Real.exp (-c * t ^ 2) :=
            MeasureTheory.setIntegral_mono_set (integrable_exp_neg_mul_sq hc).integrableOn
              (Eventually.of_forall fun _ => (Real.exp_pos _).le)
              (Eventually.of_forall fun _ ht => ht.1)
        _ = Real.sqrt (Real.pi / c) / 2 := integral_gaussian_Ioi c
    have hmul : (1 / (2 * c)) * ∫ t in (0 : ℝ)..(N : ℝ), Real.exp (-c * t ^ 2) ≤
        Real.sqrt (Real.pi / c) / (4 * c) := by
      calc (1 / (2 * c)) * ∫ t in (0 : ℝ)..(N : ℝ), Real.exp (-c * t ^ 2)
          ≤ (1 / (2 * c)) * (Real.sqrt (Real.pi / c) / 2) :=
            mul_le_mul_of_nonneg_left hg (by positivity)
        _ = Real.sqrt (Real.pi / c) / (4 * c) := by ring
    have hnonneg : 0 ≤ Real.sqrt (Real.pi / c) / (4 * c) := by positivity
    have hhalf : Real.sqrt (Real.pi / c) / (2 * c) = 2 * (Real.sqrt (Real.pi / c) / (4 * c)) := by ring
    linarith
  refine Real.tsum_le_of_sum_range_le (fun m => hf_nn (m : ℝ)) ?_
  intro N
  let t0 : ℝ := Real.sqrt (1 / c)
  let k0 : ℕ := Nat.floor t0
  have hsum_split : ∑ m ∈ Finset.range N, f (m : ℝ) =
      (∑ m ∈ (Finset.range N).filter (fun m => m < k0), f (m : ℝ)) +
      (∑ m ∈ (Finset.range N).filter (fun m => m = k0 ∨ m = k0 + 1), f (m : ℝ)) +
      (∑ m ∈ (Finset.range N).filter (fun m => k0 + 1 < m), f (m : ℝ)) := by
    have hdisj1 : Disjoint ((Finset.range N).filter (fun m => m < k0))
        ((Finset.range N).filter (fun m => m = k0 ∨ m = k0 + 1)) := by
      rw [Finset.disjoint_filter]; intro m _ h1 h2; dsimp only [k0] at h1 h2; omega
    have hdisj2 : Disjoint (((Finset.range N).filter (fun m => m < k0)) ∪
        ((Finset.range N).filter (fun m => m = k0 ∨ m = k0 + 1)))
        ((Finset.range N).filter (fun m => k0 + 1 < m)) := by
      rw [Finset.disjoint_left]; intro m hm1 hm2
      simp only [Finset.mem_union, Finset.mem_filter] at hm1 hm2; omega
    rw [← Finset.sum_union hdisj1, ← Finset.sum_union hdisj2]
    congr 1; ext m; by_cases hm : m ∈ Finset.range N
    · simp [hm]; omega
    · simp [hm]
  have hmid : ∑ m ∈ (Finset.range N).filter (fun m => m = k0 ∨ m = k0 + 1), f (m : ℝ) ≤
      2 / (c * Real.exp 1) := by
    have hsub : (Finset.range N).filter (fun m => m = k0 ∨ m = k0 + 1) ⊆ {k0, k0 + 1} := by
      intro m hm; simp only [Finset.mem_filter] at hm; simp [hm.2]
    calc ∑ m ∈ (Finset.range N).filter (fun m => m = k0 ∨ m = k0 + 1), f (m : ℝ)
        ≤ ∑ m ∈ ({k0, k0 + 1} : Finset ℕ), f (m : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => hf_nn _
      _ = f (k0 : ℝ) + f ((k0 + 1 : ℕ) : ℝ) := by rw [Finset.sum_pair (by omega)]
      _ ≤ 1 / (c * Real.exp 1) + 1 / (c * Real.exp 1) := add_le_add (hf_max _) (hf_max _)
      _ = 2 / (c * Real.exp 1) := by ring
  have hleft : ∑ m ∈ (Finset.range N).filter (fun m => m < k0), f (m : ℝ) ≤
      ∫ t in (0 : ℝ)..(k0 : ℝ), f t := by
    have h1 : ∀ m ∈ (Finset.range N).filter (fun m => m < k0),
        f (m : ℝ) ≤ ∫ t in (m : ℝ)..((m + 1 : ℕ) : ℝ), f t := by
      intro m hm
      simp only [Finset.mem_filter] at hm
      have hbd : ∀ t ∈ Set.Icc (m : ℝ) ((m + 1 : ℕ) : ℝ), f (m : ℝ) ≤ f t := by
        intro t ht
        have htle : t ≤ (k0 : ℝ) := le_trans ht.2 (by exact_mod_cast (by omega : m + 1 ≤ k0))
        have htk : (k0 : ℝ) ≤ t0 := Nat.floor_le (Real.sqrt_nonneg _)
        have htsq : t ^ 2 ≤ 1 / c := by
          have : t ≤ t0 := le_trans htle htk
          have ht0_sq : t0 ^ 2 = 1 / c := Real.sq_sqrt (by positivity)
          have ht_nn : 0 ≤ t := le_trans (Nat.cast_nonneg m) ht.1
          nlinarith
        exact hf_inc (Nat.cast_nonneg m) ht.1 htsq
      have := intervalIntegral.integral_mono_on (μ := volume)
        (by push_cast; linarith : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ))
        intervalIntegrable_const (hf_cont.intervalIntegrable _ _) hbd
      simpa [Nat.cast_add, Nat.cast_one] using this
    calc ∑ m ∈ (Finset.range N).filter (fun m => m < k0), f (m : ℝ)
        ≤ ∑ m ∈ (Finset.range N).filter (fun m => m < k0), ∫ t in (m : ℝ)..((m + 1 : ℕ) : ℝ), f t :=
          Finset.sum_le_sum h1
      _ ≤ ∑ m ∈ Finset.range k0, ∫ t in (m : ℝ)..((m + 1 : ℕ) : ℝ), f t :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (fun m hm => Finset.mem_range.mpr (Finset.mem_filter.mp hm).2)
            (fun m _ _ => intervalIntegral.integral_nonneg (by push_cast; linarith) fun t _ => hf_nn t)
      _ = ∫ t in (0 : ℝ)..(k0 : ℝ), f t := by
          have := intervalIntegral.sum_integral_adjacent_intervals (μ := volume)
            (f := f) (a := fun m : ℕ => (m : ℝ)) (n := k0)
            (fun m _ => hf_cont.intervalIntegrable _ _)
          simpa using this
  have hright : ∑ m ∈ (Finset.range N).filter (fun m => k0 + 1 < m), f (m : ℝ) ≤
      ∫ t in ((k0 + 1 : ℕ) : ℝ)..(max N (k0 + 1) : ℝ), f t := by
    have h1 : ∀ m ∈ (Finset.range N).filter (fun m => k0 + 1 < m),
        f (m : ℝ) ≤ ∫ t in ((m - 1 : ℕ) : ℝ)..(m : ℝ), f t := by
      intro m hm
      simp only [Finset.mem_filter] at hm
      have hbd : ∀ t ∈ Set.Icc ((m - 1 : ℕ) : ℝ) (m : ℝ), f (m : ℝ) ≤ f t := by
        intro t ht
        have hgt : t0 < ((k0 + 1 : ℕ) : ℝ) := by dsimp only [k0]; rw [Nat.cast_add, Nat.cast_one]; exact Nat.lt_floor_add_one t0
        have hm1 : ((k0 + 1 : ℕ) : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : k0 + 1 ≤ m - 1)
        have htsq : 1 / c ≤ t ^ 2 := by
          have ht_ge : t0 ≤ t := le_trans hgt.le (le_trans hm1 ht.1)
          have ht0_sq : t0 ^ 2 = 1 / c := Real.sq_sqrt (by positivity)
          nlinarith [Real.sqrt_nonneg (1 / c)]
        exact hf_dec (le_trans (Nat.cast_nonneg _) ht.1) ht.2 htsq
      have hlen : (m : ℝ) - ((m - 1 : ℕ) : ℝ) = 1 := by
        have hm_pos : 1 ≤ m := by omega
        have : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by exact_mod_cast (rfl : m - 1 = m - 1)
        rw [Nat.cast_sub hm_pos]; push_cast; ring
      have := intervalIntegral.integral_mono_on (μ := volume)
        (by linarith : ((m - 1 : ℕ) : ℝ) ≤ (m : ℝ))
        intervalIntegrable_const (hf_cont.intervalIntegrable _ _) hbd
      simpa [hlen] using this
    have hsub_I : ∑ m ∈ (Finset.range N).filter (fun m => k0 + 1 < m),
        ∫ t in ((m - 1 : ℕ) : ℝ)..(m : ℝ), f t ≤
        ∑ j ∈ Finset.range (max N (k0 + 1) - (k0 + 1)),
          ∫ t in ((k0 + 1 + j : ℕ) : ℝ)..((k0 + 1 + j + 1 : ℕ) : ℝ), f t := by
      have himg : ((Finset.range N).filter (fun m => k0 + 1 < m)).image (fun m => m - (k0 + 2)) ⊆
          Finset.range (max N (k0 + 1) - (k0 + 1)) := by
        intro j hj
        rcases Finset.mem_image.mp hj with ⟨m, hm, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_range] at hm ⊢
        omega
      have hinj : Set.InjOn (fun m => m - (k0 + 2)) ((Finset.range N).filter (fun m => k0 + 1 < m)) := by
        intro a ha b hb hab
        simp only [Finset.mem_coe, Finset.mem_filter] at ha hb
        dsimp only at hab; omega
      calc ∑ m ∈ (Finset.range N).filter (fun m => k0 + 1 < m),
            ∫ t in ((m - 1 : ℕ) : ℝ)..(m : ℝ), f t
          = ∑ m ∈ (Finset.range N).filter (fun m => k0 + 1 < m),
            ∫ t in ((k0 + 1 + (m - (k0 + 2)) : ℕ) : ℝ)..((k0 + 1 + (m - (k0 + 2)) + 1 : ℕ) : ℝ), f t := by
              refine Finset.sum_congr rfl fun m hm => ?_
              simp only [Finset.mem_filter] at hm
              congr 1 <;> (exact_mod_cast (by omega : _ = _))
        _ = ∑ j ∈ ((Finset.range N).filter (fun m => k0 + 1 < m)).image (fun m => m - (k0 + 2)),
            ∫ t in ((k0 + 1 + j : ℕ) : ℝ)..((k0 + 1 + j + 1 : ℕ) : ℝ), f t := by
              rw [Finset.sum_image hinj]
        _ ≤ ∑ j ∈ Finset.range (max N (k0 + 1) - (k0 + 1)),
            ∫ t in ((k0 + 1 + j : ℕ) : ℝ)..((k0 + 1 + j + 1 : ℕ) : ℝ), f t :=
              Finset.sum_le_sum_of_subset_of_nonneg himg
                (fun j _ _ => intervalIntegral.integral_nonneg (by push_cast; linarith) fun t _ => hf_nn t)
    calc ∑ m ∈ (Finset.range N).filter (fun m => k0 + 1 < m), f (m : ℝ)
        ≤ ∑ m ∈ (Finset.range N).filter (fun m => k0 + 1 < m),
            ∫ t in ((m - 1 : ℕ) : ℝ)..(m : ℝ), f t := Finset.sum_le_sum h1
      _ ≤ ∑ j ∈ Finset.range (max N (k0 + 1) - (k0 + 1)),
            ∫ t in ((k0 + 1 + j : ℕ) : ℝ)..((k0 + 1 + j + 1 : ℕ) : ℝ), f t := hsub_I
      _ = ∫ t in ((k0 + 1 : ℕ) : ℝ)..(max N (k0 + 1) : ℝ), f t := by
          have := intervalIntegral.sum_integral_adjacent_intervals (μ := volume)
            (f := f) (a := fun j : ℕ => ((k0 + 1 + j : ℕ) : ℝ)) (n := max N (k0 + 1) - (k0 + 1))
            (fun j _ => hf_cont.intervalIntegrable _ _)
          have hend : k0 + 1 + (max N (k0 + 1) - (k0 + 1)) = max N (k0 + 1) := by omega
          simpa [hend, add_assoc] using this
  have hcombine : (∫ t in (0 : ℝ)..(k0 : ℝ), f t) +
      (∫ t in ((k0 + 1 : ℕ) : ℝ)..((max N (k0 + 1) : ℕ) : ℝ), f t) ≤
      ∫ t in (0 : ℝ)..((max N (k0 + 1) : ℕ) : ℝ), f t := by
    have hmid_nn : 0 ≤ ∫ t in (k0 : ℝ)..((k0 + 1 : ℕ) : ℝ), f t :=
      intervalIntegral.integral_nonneg (by push_cast; linarith) fun t _ => hf_nn t
    have hi1 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hf_cont.intervalIntegrable (0 : ℝ) (k0 : ℝ))
      (hf_cont.intervalIntegrable (k0 : ℝ) ((k0 + 1 : ℕ) : ℝ))
    have hi2 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hf_cont.intervalIntegrable (0 : ℝ) ((k0 + 1 : ℕ) : ℝ))
      (hf_cont.intervalIntegrable ((k0 + 1 : ℕ) : ℝ) ((max N (k0 + 1) : ℕ) : ℝ))
    linarith
  have htot := hint_val (max N (k0 + 1))
  have hright' : ∑ m ∈ (Finset.range N).filter (fun m => k0 + 1 < m), f (m : ℝ) ≤
      ∫ t in ((k0 + 1 : ℕ) : ℝ)..((max N (k0 + 1) : ℕ) : ℝ), f t := by
    simpa [Nat.cast_max] using hright
  rw [hsum_split]
  have h12 := add_le_add (add_le_add hleft hmid) hright'
  linarith

/-!  `Psi_eval` bounds (circle, near `0`, near `π`) -/

lemma Psi_eval_circle_le {e : ℝ} (he : 0 < e) (he_hi : e ≤ 0.00642) (θ : ℝ) :
    ‖Psi_eval ⟨e, θ⟩‖ ≤ 2 / Real.sqrt e := by
  have hs_real : Summable (fun k : ℕ => Real.exp (-(e / 2) * (k : ℝ) ^ 2)) :=
    summable_exp_neg_mul_nat_sq (by linarith)
  have hbd : ∀ k : ℕ,
      ‖Complex.exp (-(⟨e, θ⟩ : ℂ) * ((k * (k + 1) / 2 : ℕ) : ℂ))‖ ≤
        Real.exp (-(e / 2) * (k : ℝ) ^ 2) := by
    intro k
    rw [norm_cexp_neg_mul_nat]
    apply Real.exp_le_exp.mpr
    have htri : (k : ℝ) ^ 2 / 2 ≤ ((k * (k + 1) / 2 : ℕ) : ℝ) := by
      have hev : 2 * (k * (k + 1) / 2) = k * (k + 1) := Nat.mul_div_cancel' (Nat.even_mul_succ_self k).two_dvd
      have hcast : 2 * ((k * (k + 1) / 2 : ℕ) : ℝ) = (k : ℝ) * ((k : ℝ) + 1) := by exact_mod_cast hev
      nlinarith [Nat.cast_nonneg (α := ℝ) k]
    dsimp only; nlinarith
  calc ‖Psi_eval ⟨e, θ⟩‖
      ≤ ∑' k : ℕ, ‖Complex.exp (-(⟨e, θ⟩ : ℂ) * ((k * (k + 1) / 2 : ℕ) : ℂ))‖ :=
        norm_tsum_le_tsum_norm (hs_real.of_nonneg_of_le (fun _ => norm_nonneg _) hbd)
    _ ≤ ∑' k : ℕ, Real.exp (-(e / 2) * (k : ℝ) ^ 2) :=
        (hs_real.of_nonneg_of_le (fun _ => norm_nonneg _) hbd).tsum_le_tsum hbd hs_real
    _ ≤ 1 + Real.sqrt (Real.pi / (e / 2)) / 2 := tsum_exp_neg_mul_sq_nat_le (by linarith)
    _ ≤ 2 / Real.sqrt e := by
        have hsn_pos : 0 < Real.sqrt e := Real.sqrt_pos.mpr he
        have h1 : Real.sqrt (Real.pi / (e / 2)) = Real.sqrt (2 * Real.pi) / Real.sqrt e := by
          rw [show Real.pi / (e / 2) = 2 * Real.pi / e by ring, Real.sqrt_div (by positivity)]
        have hpi : Real.sqrt (2 * Real.pi) ≤ 3 := by
          have : 2 * Real.pi ≤ 9 := by linarith [Real.pi_lt_four]
          nlinarith [Real.sqrt_nonneg (2 * Real.pi), Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
        have hsn_le : Real.sqrt e ≤ 1 / 10 := by
          nlinarith [Real.sq_sqrt he.le]
        rw [h1]
        have : 1 * Real.sqrt e ≤ 1 / 2 := by linarith
        rw [show 1 + Real.sqrt (2 * Real.pi) / Real.sqrt e / 2 =
            (Real.sqrt e + Real.sqrt (2 * Real.pi) / 2) / Real.sqrt e by field_simp [ne_of_gt hsn_pos]]
        exact div_le_div_of_nonneg_right (by linarith) hsn_pos.le

lemma two_mul_Psi_eval_eq_tsum_int {z : ℂ} (hz : 0 < z.re) :
    2 * Psi_eval z = ∑' k : ℤ, Complex.exp (-z / 2 * ((k : ℂ) ^ 2 + (k : ℂ))) := by
  have hs_nat : Summable (fun k : ℕ => Complex.exp (-z * ((k * (k + 1) / 2 : ℕ) : ℂ))) := by
    refine Summable.of_norm_bounded (summable_exp_neg_mul_nat_sq (by linarith : 0 < z.re / 2)) ?_
    intro k; rw [norm_cexp_neg_mul_nat]; apply Real.exp_le_exp.mpr
    have hev : 2 * (k * (k + 1) / 2) = k * (k + 1) := Nat.mul_div_cancel' (Nat.even_mul_succ_self k).two_dvd
    have hcast : 2 * ((k * (k + 1) / 2 : ℕ) : ℝ) = (k : ℝ) * ((k : ℝ) + 1) := by exact_mod_cast hev
    nlinarith [Nat.cast_nonneg (α := ℝ) k]
  have hcast_eq : ∀ k : ℕ, -z / 2 * ((k : ℂ) ^ 2 + (k : ℂ)) = -z * ((k * (k + 1) / 2 : ℕ) : ℂ) := by
    intro k
    have hev : 2 * (k * (k + 1) / 2) = k * (k + 1) := Nat.mul_div_cancel' (Nat.even_mul_succ_self k).two_dvd
    have h2 : (2 : ℂ) * ((k * (k + 1) / 2 : ℕ) : ℂ) = (k : ℂ) * ((k : ℂ) + 1) := by exact_mod_cast hev
    rw [show (k : ℂ) ^ 2 + (k : ℂ) = (k : ℂ) * ((k : ℂ) + 1) by ring, ← h2]; ring
  have hpos : Summable (fun k : ℕ => Complex.exp (-z / 2 * (((k : ℤ) : ℂ) ^ 2 + ((k : ℤ) : ℂ)))) := by
    refine hs_nat.congr fun k => ?_; simp [hcast_eq k]
  have hneg : Summable (fun k : ℕ => Complex.exp (-z / 2 * (((-((k : ℤ) + 1) : ℤ) : ℂ) ^ 2 + ((-((k : ℤ) + 1) : ℤ) : ℂ)))) := by
    refine hs_nat.congr fun k => ?_
    have : ((-((k : ℤ) + 1) : ℤ) : ℂ) ^ 2 + ((-((k : ℤ) + 1) : ℤ) : ℂ) = (k : ℂ) ^ 2 + (k : ℂ) := by
      push_cast; ring
    rw [this, hcast_eq k]
  rw [tsum_of_nat_of_neg_add_one (f := fun k : ℤ => Complex.exp (-z / 2 * ((k : ℂ) ^ 2 + (k : ℂ)))) hpos hneg]
  have h1 : ∑' k : ℕ, Complex.exp (-z / 2 * (((k : ℤ) : ℂ) ^ 2 + ((k : ℤ) : ℂ))) = Psi_eval z := by
    unfold Psi_eval; apply tsum_congr; intro k; simp [hcast_eq k]
  have h2 : ∑' k : ℕ, Complex.exp (-z / 2 * (((-((k : ℤ) + 1) : ℤ) : ℂ) ^ 2 + ((-((k : ℤ) + 1) : ℤ) : ℂ))) = Psi_eval z := by
    unfold Psi_eval; apply tsum_congr; intro k
    have : ((-((k : ℤ) + 1) : ℤ) : ℂ) ^ 2 + ((-((k : ℤ) + 1) : ℤ) : ℂ) = (k : ℂ) ^ 2 + (k : ℂ) := by
      push_cast; ring
    rw [this, hcast_eq k]
  rw [h1, h2]; ring

lemma Psi_eval_poisson {z : ℂ} (hz : 0 < z.re) :
    Psi_eval z = (1 / 2 : ℂ) * (1 / (z / (2 * Real.pi)) ^ (1 / 2 : ℂ)) *
      Complex.exp (z / 8) *
      ∑' n : ℤ, (-1 : ℂ) ^ n * Complex.exp (-2 * (Real.pi : ℂ) ^ 2 * (n : ℂ) ^ 2 / z) := by
  have hz0 : z ≠ 0 := fun h => by rw [h] at hz; simp at hz
  set a : ℂ := z / (2 * Real.pi)
  set b : ℂ := -z / (4 * Real.pi)
  have ha : 0 < a.re := by
    dsimp only [a]
    rw [show (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl, Complex.div_ofReal_re]
    exact div_pos hz (by positivity)
  have hq := Complex.tsum_exp_neg_quadratic ha b
  have hlhs : (∑' k : ℤ, Complex.exp (-(Real.pi : ℂ) * a * (k : ℂ) ^ 2 + 2 * Real.pi * b * (k : ℂ))) =
      2 * Psi_eval z := by
    rw [two_mul_Psi_eval_eq_tsum_int hz]
    apply tsum_congr; intro k; congr 1
    dsimp only [a, b]; field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]; ring
  have hrhs_term : ∀ n : ℤ,
      Complex.exp (-(Real.pi : ℂ) / a * ((n : ℂ) + Complex.I * b) ^ 2) =
      Complex.exp (z / 8) * ((-1 : ℂ) ^ n * Complex.exp (-2 * (Real.pi : ℂ) ^ 2 * (n : ℂ) ^ 2 / z)) := by
    intro n
    have harg : -(Real.pi : ℂ) / a * ((n : ℂ) + Complex.I * b) ^ 2 =
        z / 8 + ((n : ℂ) * (Real.pi * Complex.I) + (-2 * (Real.pi : ℂ) ^ 2 * (n : ℂ) ^ 2 / z)) := by
      dsimp only [a, b]
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      field_simp [hpi, hz0]; ring_nf; rw [Complex.I_sq]; ring
    rw [harg, Complex.exp_add, Complex.exp_add]
    congr 2
    rw [show (n : ℂ) * (Real.pi * Complex.I) = (n : ℤ) * (Real.pi * Complex.I) from rfl,
      Complex.exp_int_mul, Complex.exp_pi_mul_I]
  rw [hlhs] at hq
  have hsum : (∑' n : ℤ, Complex.exp (-(Real.pi : ℂ) / a * ((n : ℂ) + Complex.I * b) ^ 2)) =
      Complex.exp (z / 8) * ∑' n : ℤ, (-1 : ℂ) ^ n * Complex.exp (-2 * (Real.pi : ℂ) ^ 2 * (n : ℂ) ^ 2 / z) := by
    simp_rw [hrhs_term, tsum_mul_left]
  rw [hsum] at hq
  linear_combination (1 / 2 : ℂ) * hq

lemma Psi_eval_near_zero {e θ : ℝ} (he : 0 < e) (he_hi : e ≤ 0.00642) (hθ : |θ| ≤ e) :
    let z : ℂ := ⟨e, θ⟩
    let lead : ℂ := (1 / 2 : ℂ) * (1 / (z / (2 * Real.pi)) ^ (1 / 2 : ℂ))
    ‖Psi_eval z - lead‖ ≤ (1 / 100 : ℝ) * ‖lead‖ := by
  dsimp only
  set z : ℂ := ⟨e, θ⟩
  set lead : ℂ := (1 / 2 : ℂ) * (1 / (z / (2 * Real.pi)) ^ (1 / 2 : ℂ))
  have hpois := Psi_eval_poisson (z := z) he
  rw [hpois]
  have hdiff_eq : lead * Complex.exp (z / 8) *
        (∑' n : ℤ, (-1 : ℂ) ^ n * Complex.exp (-2 * (Real.pi : ℂ) ^ 2 * (n : ℂ) ^ 2 / z)) - lead =
      lead * (Complex.exp (z / 8) * (1 + ∑' n : ℤ,
        if n = 0 then 0 else (-1 : ℂ) ^ n * Complex.exp (-2 * (Real.pi : ℂ) ^ 2 * (n : ℂ) ^ 2 / z)) - 1) := by
    have hinv_re : (1 / z).re = e / (e ^ 2 + θ ^ 2) := by
      rw [one_div, re_inv_eq]
    have hc_pos : 0 < 2 * Real.pi ^ 2 * (e / (e ^ 2 + θ ^ 2)) := by
      have : 0 < e ^ 2 + θ ^ 2 := by positivity
      positivity
    have hs_int : Summable (fun n : ℤ => (-1 : ℂ) ^ n * Complex.exp (-2 * (Real.pi : ℂ) ^ 2 * (n : ℂ) ^ 2 / z)) := by
      refine Summable.of_norm_bounded (summable_int_exp_neg_sq hc_pos) ?_
      intro n
      rw [norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul, Complex.norm_exp]
      have hre : (-2 * (Real.pi : ℂ) ^ 2 * (n : ℂ) ^ 2 / z).re =
          -(2 * Real.pi ^ 2 * (e / (e ^ 2 + θ ^ 2))) * (n : ℝ) ^ 2 := by
        rw [show -2 * (Real.pi : ℂ) ^ 2 * (n : ℂ) ^ 2 / z =
            ((-2 * Real.pi ^ 2 * (n : ℝ) ^ 2 : ℝ) : ℂ) * (1 / z) by push_cast; ring]
        rw [Complex.re_ofReal_mul, hinv_re]; ring
      rw [hre]
    have hsplit0 : ∑' n : ℤ, (-1 : ℂ) ^ n * Complex.exp (-2 * (Real.pi : ℂ) ^ 2 * (n : ℂ) ^ 2 / z) =
        1 + ∑' n : ℤ, (if n = 0 then (0 : ℂ) else (-1 : ℂ) ^ n * Complex.exp (-2 * (Real.pi : ℂ) ^ 2 * (n : ℂ) ^ 2 / z)) := by
      have hterm0 : ((-1 : ℂ) ^ (0 : ℤ) * Complex.exp (-2 * (Real.pi : ℂ) ^ 2 * ((0 : ℤ) : ℂ) ^ 2 / z)) = 1 := by simp
      have hadd := hs_int.tsum_eq_add_tsum_ite (0 : ℤ)
      rw [hadd, hterm0]
    rw [hsplit0]; ring
  rw [hdiff_eq, norm_mul, mul_comm ‖lead‖]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg lead)
  -- Bound `|exp(z/8) - 1|` and the `n ≠ 0` tail!
  have hnorm_z : ‖z‖ ≤ 2 * e := by
    have hsq : ‖z‖ ^ 2 = e ^ 2 + θ ^ 2 := by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    have hθ2 : θ ^ 2 ≤ e ^ 2 := by have := abs_le.mp hθ; nlinarith
    nlinarith [norm_nonneg z]
  have hexp_err : ‖Complex.exp (z / 8) - 1‖ ≤ 1 / 200 := by
    have hw : ‖z / 8‖ ≤ 1 := by rw [norm_div, Complex.norm_ofNat]; linarith
    have := Complex.norm_exp_sub_one_le hw
    rw [norm_div, Complex.norm_ofNat] at this; linarith
  have hexp_bd : ‖Complex.exp (z / 8)‖ ≤ 2 := by
    have htri := norm_add_le (Complex.exp (z / 8) - 1) 1
    rw [sub_add_cancel, norm_one] at htri; linarith
  have htail_bd : ‖∑' n : ℤ, (if n = 0 then (0 : ℂ) else (-1 : ℂ) ^ n * Complex.exp (-2 * (Real.pi : ℂ) ^ 2 * (n : ℂ) ^ 2 / z))‖ ≤ 1 / 400 := by
    have hinv_re : (1 / z).re = e / (e ^ 2 + θ ^ 2) := by rw [one_div, re_inv_eq]
    have hθ2 : θ ^ 2 ≤ e ^ 2 := by have := abs_le.mp hθ; nlinarith
    have hc_ge : 1000 ≤ 2 * Real.pi ^ 2 * (e / (e ^ 2 + θ ^ 2)) := by
      have h1 : 1 / (2 * e) ≤ e / (e ^ 2 + θ ^ 2) := by
        rw [div_le_div_iff₀ (by linarith) (by positivity)]; nlinarith
      have hpi2 : (9 : ℝ) ≤ Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
      calc (1000 : ℝ) ≤ 9 / 0.00642 := by norm_num
        _ ≤ 9 / e := div_le_div_of_nonneg_left (by norm_num) he he_hi
        _ = 2 * 9 * (1 / (2 * e)) := by field_simp [ne_of_gt he]
        _ ≤ 2 * Real.pi ^ 2 * (e / (e ^ 2 + θ ^ 2)) := by
            have := mul_le_mul (by linarith : (2 * 9 : ℝ) ≤ 2 * Real.pi ^ 2) h1 (by positivity) (by positivity)
            exact this
    have hs_tail : Summable (fun k : ℕ => Real.exp (-1000 * ((k + 1 : ℕ) : ℝ) ^ 2)) :=
      (summable_exp_neg_mul_nat_sq (by norm_num : (0 : ℝ) < 1000)).comp_injective Nat.succ_injective
    have hs_r : Summable (fun n : ℤ => if n = 0 then (0 : ℝ) else Real.exp (-1000 * (n : ℝ) ^ 2)) :=
      (summable_int_exp_neg_sq (by norm_num : (0 : ℝ) < 1000)).of_nonneg_of_le
        (fun n => by split_ifs <;> positivity)
        (fun n => by split_ifs <;> simp [(Real.exp_pos _).le])
    have hs_if : Summable (fun n : ℤ => if n = 0 then (0 : ℂ) else (-1 : ℂ) ^ n * Complex.exp (-2 * (Real.pi : ℂ) ^ 2 * (n : ℂ) ^ 2 / z)) := by
      refine Summable.of_norm_bounded hs_r ?_
      intro n; split_ifs with h0
      · simp
      · rw [norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul, Complex.norm_exp]
        have hre : (-2 * (Real.pi : ℂ) ^ 2 * (n : ℂ) ^ 2 / z).re =
            -(2 * Real.pi ^ 2 * (e / (e ^ 2 + θ ^ 2))) * (n : ℝ) ^ 2 := by
          rw [show -2 * (Real.pi : ℂ) ^ 2 * (n : ℂ) ^ 2 / z =
              ((-2 * Real.pi ^ 2 * (n : ℝ) ^ 2 : ℝ) : ℂ) * (1 / z) by push_cast; ring]
          rw [Complex.re_ofReal_mul, hinv_re]; ring
        rw [hre]; apply Real.exp_le_exp.mpr; nlinarith [sq_nonneg (n : ℝ)]
    have hsplit_if : ∑' n : ℤ, (if n = 0 then (0 : ℝ) else Real.exp (-1000 * (n : ℝ) ^ 2)) =
        2 * ∑' k : ℕ, Real.exp (-1000 * ((k + 1 : ℕ) : ℝ) ^ 2) := by
      have hp : Summable (fun k : ℕ => if (k : ℤ) = 0 then (0 : ℝ) else Real.exp (-1000 * ((k : ℤ) : ℝ) ^ 2)) :=
        (summable_exp_neg_mul_nat_sq (by norm_num : (0 : ℝ) < 1000)).of_nonneg_of_le
          (fun k => by split_ifs <;> positivity)
          (fun k => by split_ifs <;> simp [(Real.exp_pos _).le])
      have hn : Summable (fun k : ℕ => if (-((k : ℤ) + 1) : ℤ) = 0 then (0 : ℝ) else Real.exp (-1000 * ((-((k : ℤ) + 1) : ℤ) : ℝ) ^ 2)) := by
        refine hs_tail.congr fun k => ?_
        rw [ite_eq_right (by omega : (-((k : ℤ) + 1) : ℤ) ≠ 0)]
        show Real.exp (-1000 * ((k + 1 : ℕ) : ℝ) ^ 2) = Real.exp (-1000 * ((-((k : ℤ) + 1) : ℤ) : ℝ) ^ 2)
        congr 1; rw [show ((-((k : ℤ) + 1) : ℤ) : ℝ) ^ 2 = ((k + 1 : ℕ) : ℝ) ^ 2 by push_cast; ring]
      rw [tsum_of_nat_of_neg_add_one (f := fun n : ℤ => if n = 0 then (0 : ℝ) else Real.exp (-1000 * (n : ℝ) ^ 2)) hp hn]
      have h1 : ∑' k : ℕ, (if (k : ℤ) = 0 then (0 : ℝ) else Real.exp (-1000 * ((k : ℤ) : ℝ) ^ 2)) =
          ∑' k : ℕ, Real.exp (-1000 * ((k + 1 : ℕ) : ℝ) ^ 2) := by
        rw [hp.tsum_eq_zero_add]; simp only [CharP.cast_eq_zero, ↓reduceIte, zero_add]
        apply tsum_congr; intro k
        rw [ite_eq_right (by omega : ((k + 1 : ℕ) : ℤ) ≠ 0)]
        simp only [Int.cast_natCast]
      have h2 : ∑' k : ℕ, (if (-((k : ℤ) + 1) : ℤ) = 0 then (0 : ℝ) else Real.exp (-1000 * ((-((k : ℤ) + 1) : ℤ) : ℝ) ^ 2)) =
          ∑' k : ℕ, Real.exp (-1000 * ((k + 1 : ℕ) : ℝ) ^ 2) := by
        apply tsum_congr; intro k
        rw [ite_eq_right (by omega : (-((k : ℤ) + 1) : ℤ) ≠ 0)]
        congr 1; rw [show ((-((k : ℤ) + 1) : ℤ) : ℝ) ^ 2 = ((k + 1 : ℕ) : ℝ) ^ 2 by push_cast; ring]
      rw [h1, h2]; ring
    have hsum_le : ∑' k : ℕ, Real.exp (-1000 * ((k + 1 : ℕ) : ℝ) ^ 2) ≤ 1 / 800 := by
      have hstep : ∀ k : ℕ, Real.exp (-1000 * ((k + 1 : ℕ) : ℝ) ^ 2) ≤
          Real.exp (-1000) * (Real.exp (-1000)) ^ k := by
        intro k
        rw [← Real.exp_nat_mul, ← Real.exp_add]; apply Real.exp_le_exp.mpr
        push_cast; nlinarith [sq_nonneg (k : ℝ), Nat.cast_nonneg (α := ℝ) k]
      have hρ0 : 0 ≤ Real.exp (-1000) := (Real.exp_pos _).le
      have hρ1 : Real.exp (-1000) < 1 / 2 := by
        rw [Real.exp_neg]; have : (2 : ℝ) < Real.exp 1000 := by linarith [Real.add_one_le_exp (1000 : ℝ)]
        have := inv_anti₀ (by norm_num : (0 : ℝ) < 2) this.le
        simpa [one_div] using lt_of_le_of_lt (inv_anti₀ (by norm_num) (by linarith [Real.add_one_le_exp (1000 : ℝ)] : (3 : ℝ) ≤ Real.exp 1000)) (by norm_num)
      have hgeo := (summable_geometric_of_lt_one hρ0 (by linarith)).mul_left (Real.exp (-1000))
      calc ∑' k : ℕ, Real.exp (-1000 * ((k + 1 : ℕ) : ℝ) ^ 2)
          ≤ ∑' k : ℕ, Real.exp (-1000) * Real.exp (-1000) ^ k := hs_tail.tsum_le_tsum hstep hgeo
        _ = Real.exp (-1000) / (1 - Real.exp (-1000)) := by
            rw [tsum_mul_left, tsum_geometric_of_lt_one hρ0 (by linarith)]; ring
        _ ≤ 2 * Real.exp (-1000) := by
            rw [div_le_iff₀ (by linarith)]; nlinarith
        _ ≤ 2 * (1 / 1600) := by
            have he1600 : (1600 : ℝ) ≤ Real.exp 1000 := by
              have h1 := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1000) 3
              simp [Finset.sum_range_succ, Nat.factorial] at h1; linarith
            rw [Real.exp_neg]; have := inv_anti₀ (by norm_num) he1600; simpa [one_div] using mul_le_mul_of_nonneg_left this (by norm_num : (0 : ℝ) ≤ 2)
        _ = 1 / 800 := by norm_num
    calc ‖∑' n : ℤ, (if n = 0 then (0 : ℂ) else (-1 : ℂ) ^ n * Complex.exp (-2 * (Real.pi : ℂ) ^ 2 * (n : ℂ) ^ 2 / z))‖
        ≤ ∑' n : ℤ, ‖if n = 0 then (0 : ℂ) else (-1 : ℂ) ^ n * Complex.exp (-2 * (Real.pi : ℂ) ^ 2 * (n : ℂ) ^ 2 / z)‖ :=
          norm_tsum_le_tsum_norm (f := fun n : ℤ => if n = 0 then (0 : ℂ) else (-1 : ℂ) ^ n * Complex.exp (-2 * (Real.pi : ℂ) ^ 2 * (n : ℂ) ^ 2 / z)) hs_if.norm
      _ ≤ ∑' n : ℤ, (if n = 0 then (0 : ℝ) else Real.exp (-1000 * (n : ℝ) ^ 2)) := by
          refine hs_if.norm.tsum_le_tsum (fun n => ?_) hs_r
          split_ifs with h0
          · simp
          · rw [norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul, Complex.norm_exp]
            have hre : (-2 * (Real.pi : ℂ) ^ 2 * (n : ℂ) ^ 2 / z).re =
                -(2 * Real.pi ^ 2 * (e / (e ^ 2 + θ ^ 2))) * (n : ℝ) ^ 2 := by
              rw [show -2 * (Real.pi : ℂ) ^ 2 * (n : ℂ) ^ 2 / z =
                  ((-2 * Real.pi ^ 2 * (n : ℝ) ^ 2 : ℝ) : ℂ) * (1 / z) by push_cast; ring]
              rw [Complex.re_ofReal_mul, hinv_re]; ring
            rw [hre]; apply Real.exp_le_exp.mpr; nlinarith [sq_nonneg (n : ℝ)]
      _ = 2 * ∑' k : ℕ, Real.exp (-1000 * ((k + 1 : ℕ) : ℝ) ^ 2) := hsplit_if
      _ ≤ 1 / 400 := by linarith
  have hrew : Complex.exp (z / 8) * (1 + ∑' n : ℤ,
        if n = 0 then 0 else (-1 : ℂ) ^ n * Complex.exp (-2 * (Real.pi : ℂ) ^ 2 * (n : ℂ) ^ 2 / z)) - 1 =
      (Complex.exp (z / 8) - 1) + Complex.exp (z / 8) * ∑' n : ℤ,
        if n = 0 then 0 else (-1 : ℂ) ^ n * Complex.exp (-2 * (Real.pi : ℂ) ^ 2 * (n : ℂ) ^ 2 / z) := by ring
  rw [hrew]
  refine le_trans (norm_add_le _ _) ?_
  rw [norm_mul]
  have hmul : ‖Complex.exp (z / 8)‖ * ‖∑' n : ℤ,
        if n = 0 then 0 else (-1 : ℂ) ^ n * Complex.exp (-2 * (Real.pi : ℂ) ^ 2 * (n : ℂ) ^ 2 / z)‖ ≤ 2 * (1 / 400) :=
    mul_le_mul hexp_bd htail_bd (norm_nonneg _) (by norm_num)
  linarith

lemma Psi_eval_near_pi {e δ : ℝ} (he : 0 < e) (he_hi : e ≤ 0.00642) (hδ : |δ| ≤ 4 * e) :
    let w : ℂ := ⟨e, -δ⟩
    ‖Psi_eval ⟨e, Real.pi - δ⟩‖ ≤
      6 * Real.sqrt (Real.pi / (8 * e)) * Real.exp (-3 * ((a0 : ℂ) / w).re) := by
  dsimp only
  set w : ℂ := ⟨e, -δ⟩
  set z : ℂ := ⟨e, Real.pi - δ⟩
  have hw_re : 0 < w.re := he
  have hzw : z = w + Real.pi * Complex.I := by
    apply Complex.ext
    · simp [w, z]
    · simp [w, z]; ring
  have hterm : ∀ k : ℕ,
      Complex.exp (-z * ((k * (k + 1) / 2 : ℕ) : ℂ)) =
      (-1 : ℂ) ^ (k * (k + 1) / 2) * Complex.exp (-w * ((k * (k + 1) / 2 : ℕ) : ℂ)) := by
    intro k
    rw [hzw]
    have harg : -(w + Real.pi * Complex.I) * ((k * (k + 1) / 2 : ℕ) : ℂ) =
        ((k * (k + 1) / 2 : ℕ) : ℂ) * (Real.pi * Complex.I) +
        (-w * ((k * (k + 1) / 2 : ℕ) : ℂ) -
          ((k * (k + 1) / 2 : ℕ) : ℤ) * (2 * Real.pi * Complex.I)) := by simp only [Int.cast_natCast]; ring
    rw [harg, Complex.exp_add, Complex.exp_sub, Complex.exp_int_mul_two_pi_mul_I, div_one,
      Complex.exp_nat_mul, Complex.exp_pi_mul_I]
  -- Express `2 * Psi_eval z` as a difference of two shifted theta sums using mod-4!
  have hpsi_eq : Psi_eval z = Complex.exp (w / 8) *
      ((∑' m : ℤ, Complex.exp (-8 * w * ((m : ℂ) + 1 / 8) ^ 2)) -
       (∑' m : ℤ, Complex.exp (-8 * w * ((m : ℂ) + 3 / 8) ^ 2))) := by
    have hsq_sum : ∀ r : ℝ, Summable (fun m : ℤ => Complex.exp (-8 * w * ((m : ℂ) + (r : ℂ)) ^ 2)) := by
      intro r
      refine Summable.of_norm_bounded ((summable_int_exp_neg_sq (by linarith : 0 < 4 * e)).mul_left (Real.exp (8 * e * r ^ 2))) ?_
      intro m
      rw [Complex.norm_exp, ← Real.exp_add]; apply Real.exp_le_exp.mpr
      have hre : (-8 * w * ((m : ℂ) + (r : ℂ)) ^ 2).re = -8 * e * ((m : ℝ) + r) ^ 2 := by
        rw [show -8 * w * ((m : ℂ) + (r : ℂ)) ^ 2 = -8 * w * ((((m : ℝ) + r) ^ 2 : ℝ) : ℂ) by push_cast; ring]
        rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
        simp [w]
      rw [hre]; nlinarith [sq_nonneg ((m : ℝ) + 2 * r)]
    have hmod_term : ∀ (m : ℕ) (r : ℕ), r < 4 →
        Complex.exp (-w * (((4 * m + r) * (4 * m + r + 1) / 2 : ℕ) : ℂ)) =
        Complex.exp (w / 8) * Complex.exp (-8 * w * ((m : ℂ) + ((2 * r + 1 : ℕ) : ℂ) / 8) ^ 2) := by
      intro m r hr
      have hev : 2 * ((4 * m + r) * (4 * m + r + 1) / 2) = (4 * m + r) * (4 * m + r + 1) :=
        Nat.mul_div_cancel' (Nat.even_mul_succ_self _).two_dvd
      have h2 : (2 : ℂ) * (((4 * m + r) * (4 * m + r + 1) / 2 : ℕ) : ℂ) =
          (4 * (m : ℂ) + (r : ℂ)) * (4 * (m : ℂ) + (r : ℂ) + 1) := by exact_mod_cast hev
      rw [← Complex.exp_add]; congr 1
      have hsq : w / 8 + -8 * w * ((m : ℂ) + ((2 * r + 1 : ℕ) : ℂ) / 8) ^ 2 =
          (-w / 2) * ((4 * (m : ℂ) + (r : ℂ)) * (4 * (m : ℂ) + (r : ℂ) + 1)) := by
        push_cast; field_simp; ring
      rw [hsq, ← h2]; ring
    have hs_all : Summable (fun k : ℕ => Complex.exp (-z * ((k * (k + 1) / 2 : ℕ) : ℂ))) := by
      refine Summable.of_norm_bounded (summable_exp_neg_mul_nat_sq (by linarith : 0 < e / 2)) ?_
      intro k; rw [norm_cexp_neg_mul_nat]; apply Real.exp_le_exp.mpr
      have hev : 2 * (k * (k + 1) / 2) = k * (k + 1) := Nat.mul_div_cancel' (Nat.even_mul_succ_self k).two_dvd
      have hcast : 2 * ((k * (k + 1) / 2 : ℕ) : ℝ) = (k : ℝ) * ((k : ℝ) + 1) := by exact_mod_cast hev
      dsimp only [z]; nlinarith [Nat.cast_nonneg (α := ℝ) k]
    have h4 : Psi_eval z =
        (∑' m : ℕ, Complex.exp (-z * (((4 * m + 0) * (4 * m + 0 + 1) / 2 : ℕ) : ℂ))) +
        (∑' m : ℕ, Complex.exp (-z * (((4 * m + 1) * (4 * m + 1 + 1) / 2 : ℕ) : ℂ))) +
        (∑' m : ℕ, Complex.exp (-z * (((4 * m + 2) * (4 * m + 2 + 1) / 2 : ℕ) : ℂ))) +
        (∑' m : ℕ, Complex.exp (-z * (((4 * m + 3) * (4 * m + 3 + 1) / 2 : ℕ) : ℂ))) := by
      let f := fun k : ℕ => Complex.exp (-z * ((k * (k + 1) / 2 : ℕ) : ℂ))
      have hs0 : Summable (fun m : ℕ => f (2 * m)) := hs_all.comp_injective (fun _ _ h => by omega)
      have hs1 : Summable (fun m : ℕ => f (2 * m + 1)) := hs_all.comp_injective (fun _ _ h => by omega)
      have hev_od := tsum_even_add_odd (f := f) hs0 hs1
      have hs00 : Summable (fun m : ℕ => f (2 * (2 * m))) := hs0.comp_injective (fun _ _ h => by omega)
      have hs01 : Summable (fun m : ℕ => f (2 * (2 * m + 1))) := hs0.comp_injective (fun _ _ h => by omega)
      have hs10 : Summable (fun m : ℕ => f (2 * (2 * m) + 1)) := hs1.comp_injective (fun _ _ h => by omega)
      have hs11 : Summable (fun m : ℕ => f (2 * (2 * m + 1) + 1)) := hs1.comp_injective (fun _ _ h => by omega)
      have h0 := tsum_even_add_odd (f := fun k => f (2 * k)) hs00 hs01
      have h1 := tsum_even_add_odd (f := fun k => f (2 * k + 1)) hs10 hs11
      unfold Psi_eval
      change ∑' k, f k = _
      rw [← hev_od, ← h0, ← h1]
      have a0_eq : (fun m => f (2 * (2 * m))) = fun m => f (4 * m + 0) := by ext m; congr 1; omega
      have a1_eq : (fun m => f (2 * (2 * m + 1))) = fun m => f (4 * m + 2) := by ext m; congr 1; omega
      have a2_eq : (fun m => f (2 * (2 * m) + 1)) = fun m => f (4 * m + 1) := by ext m; congr 1; omega
      have a3_eq : (fun m => f (2 * (2 * m + 1) + 1)) = fun m => f (4 * m + 3) := by ext m; congr 1; omega
      rw [a0_eq, a1_eq, a2_eq, a3_eq]; ring
    have hsgn0 : ∀ m : ℕ, (-1 : ℂ) ^ ((4 * m + 0) * (4 * m + 0 + 1) / 2) = 1 := by
      intro m; apply Even.neg_one_pow; refine ⟨m * (4 * m + 1), ?_⟩
      have h := Nat.mul_div_cancel' (Nat.even_mul_succ_self (4 * m + 0)).two_dvd
      nlinarith
    have hsgn3 : ∀ m : ℕ, (-1 : ℂ) ^ ((4 * m + 3) * (4 * m + 3 + 1) / 2) = 1 := by
      intro m; apply Even.neg_one_pow; refine ⟨(4 * m + 3) * (m + 1), ?_⟩
      have h := Nat.mul_div_cancel' (Nat.even_mul_succ_self (4 * m + 3)).two_dvd
      nlinarith
    have hsgn1 : ∀ m : ℕ, (-1 : ℂ) ^ ((4 * m + 1) * (4 * m + 1 + 1) / 2) = -1 := by
      intro m; apply Odd.neg_one_pow; refine ⟨4 * m ^ 2 + 3 * m, ?_⟩
      have h := Nat.mul_div_cancel' (Nat.even_mul_succ_self (4 * m + 1)).two_dvd
      nlinarith
    have hsgn2 : ∀ m : ℕ, (-1 : ℂ) ^ ((4 * m + 2) * (4 * m + 2 + 1) / 2) = -1 := by
      intro m; apply Odd.neg_one_pow; refine ⟨4 * m ^ 2 + 5 * m + 1, ?_⟩
      have h := Nat.mul_div_cancel' (Nat.even_mul_succ_self (4 * m + 2)).two_dvd
      nlinarith
    rw [h4]
    have hsum18 : (∑' m : ℤ, Complex.exp (-8 * w * ((m : ℂ) + 1 / 8) ^ 2)) =
        (∑' m : ℕ, Complex.exp (-8 * w * ((m : ℂ) + 1 / 8) ^ 2)) +
        (∑' m : ℕ, Complex.exp (-8 * w * ((m : ℂ) + 7 / 8) ^ 2)) := by
      have hs : Summable (fun m : ℤ => Complex.exp (-8 * w * ((m : ℂ) + 1 / 8) ^ 2)) := by simpa using hsq_sum (1 / 8)
      have hp : Summable (fun m : ℕ => Complex.exp (-8 * w * (((m : ℤ) : ℂ) + 1 / 8) ^ 2)) :=
        hs.comp_injective Nat.cast_injective
      have hn : Summable (fun m : ℕ => Complex.exp (-8 * w * (((-((m : ℤ) + 1) : ℤ) : ℂ) + 1 / 8) ^ 2)) :=
        hs.comp_injective (fun _ _ h => by omega)
      rw [tsum_of_nat_of_neg_add_one (f := fun m : ℤ => Complex.exp (-8 * w * ((m : ℂ) + 1 / 8) ^ 2)) hp hn]
      congr 1; apply tsum_congr; intro m; congr 2; push_cast; ring
    have hsum38 : (∑' m : ℤ, Complex.exp (-8 * w * ((m : ℂ) + 3 / 8) ^ 2)) =
        (∑' m : ℕ, Complex.exp (-8 * w * ((m : ℂ) + 3 / 8) ^ 2)) +
        (∑' m : ℕ, Complex.exp (-8 * w * ((m : ℂ) + 5 / 8) ^ 2)) := by
      have hs : Summable (fun m : ℤ => Complex.exp (-8 * w * ((m : ℂ) + 3 / 8) ^ 2)) := by simpa using hsq_sum (3 / 8)
      have hp : Summable (fun m : ℕ => Complex.exp (-8 * w * (((m : ℤ) : ℂ) + 3 / 8) ^ 2)) :=
        hs.comp_injective Nat.cast_injective
      have hn : Summable (fun m : ℕ => Complex.exp (-8 * w * (((-((m : ℤ) + 1) : ℤ) : ℂ) + 3 / 8) ^ 2)) :=
        hs.comp_injective (fun _ _ h => by omega)
      rw [tsum_of_nat_of_neg_add_one (f := fun m : ℤ => Complex.exp (-8 * w * ((m : ℂ) + 3 / 8) ^ 2)) hp hn]
      congr 1; apply tsum_congr; intro m; congr 2; push_cast; ring
    rw [hsum18, hsum38]
    have e0 : ∑' m : ℕ, Complex.exp (-z * (((4 * m + 0) * (4 * m + 0 + 1) / 2 : ℕ) : ℂ)) =
        Complex.exp (w / 8) * ∑' m : ℕ, Complex.exp (-8 * w * ((m : ℂ) + 1 / 8) ^ 2) := by
      rw [← tsum_mul_left]; apply tsum_congr; intro m
      rw [hterm, hsgn0, one_mul, hmod_term m 0 (by omega)]; norm_num
    have e1 : ∑' m : ℕ, Complex.exp (-z * (((4 * m + 1) * (4 * m + 1 + 1) / 2 : ℕ) : ℂ)) =
        -(Complex.exp (w / 8) * ∑' m : ℕ, Complex.exp (-8 * w * ((m : ℂ) + 3 / 8) ^ 2)) := by
      rw [← tsum_mul_left, ← tsum_neg]; apply tsum_congr; intro m
      rw [hterm, hsgn1, neg_one_mul, hmod_term m 1 (by omega)]; norm_num
    have e2 : ∑' m : ℕ, Complex.exp (-z * (((4 * m + 2) * (4 * m + 2 + 1) / 2 : ℕ) : ℂ)) =
        -(Complex.exp (w / 8) * ∑' m : ℕ, Complex.exp (-8 * w * ((m : ℂ) + 5 / 8) ^ 2)) := by
      rw [← tsum_mul_left, ← tsum_neg]; apply tsum_congr; intro m
      rw [hterm, hsgn2, neg_one_mul, hmod_term m 2 (by omega)]; norm_num
    have e3 : ∑' m : ℕ, Complex.exp (-z * (((4 * m + 3) * (4 * m + 3 + 1) / 2 : ℕ) : ℂ)) =
        Complex.exp (w / 8) * ∑' m : ℕ, Complex.exp (-8 * w * ((m : ℂ) + 7 / 8) ^ 2) := by
      rw [← tsum_mul_left]; apply tsum_congr; intro m
      rw [hterm, hsgn3, one_mul, hmod_term m 3 (by omega)]; norm_num
    rw [e0, e1, e2, e3]; ring
  -- Apply `Complex.tsum_exp_neg_quadratic` to both shifted sums!
  have hshift_pois : ∀ (r : ℝ),
      (∑' m : ℤ, Complex.exp (-8 * w * ((m : ℂ) + (r : ℂ)) ^ 2)) =
      (1 / (8 * w / Real.pi) ^ (1 / 2 : ℂ)) *
        ∑' n : ℤ, Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) * (n : ℂ) - (Real.pi : ℂ) ^ 2 * (n : ℂ) ^ 2 / (8 * w)) := by
    intro r
    set a : ℂ := 8 * w / Real.pi
    set b : ℂ := -8 * w * (r : ℂ) / Real.pi
    have ha : 0 < a.re := by
      dsimp only [a]; rw [Complex.div_ofReal_re]; exact div_pos (by simp [w]; linarith) Real.pi_pos
    have hq := Complex.tsum_exp_neg_quadratic ha b
    have hw0 : w ≠ 0 := fun h => by rw [h] at hw_re; simp at hw_re
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hlhs : (∑' m : ℤ, Complex.exp (-(Real.pi : ℂ) * a * (m : ℂ) ^ 2 + 2 * Real.pi * b * (m : ℂ))) =
        Complex.exp (8 * w * (r : ℂ) ^ 2) * ∑' m : ℤ, Complex.exp (-8 * w * ((m : ℂ) + (r : ℂ)) ^ 2) := by
      rw [← tsum_mul_left]; apply tsum_congr; intro m
      rw [← Complex.exp_add]; congr 1; dsimp only [a, b]; field_simp [hpi]; ring
    have hrhs_t : ∀ n : ℤ,
        Complex.exp (-(Real.pi : ℂ) / a * ((n : ℂ) + Complex.I * b) ^ 2) =
        Complex.exp (8 * w * (r : ℂ) ^ 2) *
          Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) * (n : ℂ) - (Real.pi : ℂ) ^ 2 * (n : ℂ) ^ 2 / (8 * w)) := by
      intro n
      rw [← Complex.exp_add]; congr 1; dsimp only [a, b]
      field_simp [hpi, hw0]; ring_nf; rw [Complex.I_sq]; ring
    rw [hlhs] at hq
    simp_rw [hrhs_t, tsum_mul_left] at hq
    have hne : Complex.exp (8 * w * (r : ℂ) ^ 2) ≠ 0 := Complex.exp_ne_zero _
    exact mul_left_cancel₀ hne (by rw [hq]; ring)
  have hp18 := hshift_pois (1 / 8); push_cast at hp18
  have hp38 := hshift_pois (3 / 8); push_cast at hp38
  rw [hpsi_eq, hp18, hp38]
  have hsub_tsum :
      (∑' n : ℤ, Complex.exp (2 * Real.pi * Complex.I * (1 / 8 : ℂ) * (n : ℂ) - (Real.pi : ℂ) ^ 2 * (n : ℂ) ^ 2 / (8 * w))) -
      (∑' n : ℤ, Complex.exp (2 * Real.pi * Complex.I * (3 / 8 : ℂ) * (n : ℂ) - (Real.pi : ℂ) ^ 2 * (n : ℂ) ^ 2 / (8 * w))) =
      ∑' n : ℤ, (Complex.exp (2 * Real.pi * Complex.I * (1 / 8 : ℂ) * (n : ℂ)) -
                 Complex.exp (2 * Real.pi * Complex.I * (3 / 8 : ℂ) * (n : ℂ))) *
                Complex.exp (-(Real.pi : ℂ) ^ 2 * (n : ℂ) ^ 2 / (8 * w)) := by
    have hs_one : ∀ r : ℝ, Summable (fun n : ℤ =>
        Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) * (n : ℂ) - (Real.pi : ℂ) ^ 2 * (n : ℂ) ^ 2 / (8 * w))) := by
      intro r
      have hre_pos : 0 < ((Real.pi : ℂ) ^ 2 / (8 * w)).re := by
        have : ((Real.pi : ℂ) ^ 2 / (8 * w)).re = Real.pi ^ 2 / 8 * (e / (e ^ 2 + δ ^ 2)) := by
          rw [show (Real.pi : ℂ) ^ 2 / (8 * w) = ((Real.pi ^ 2 / 8 : ℝ) : ℂ) * (w⁻¹) by push_cast; ring,
            Complex.re_ofReal_mul, re_inv_eq]; simp [w]
        rw [this]; positivity
      set c := ((Real.pi : ℂ) ^ 2 / (8 * w)).re
      have hp : Summable (fun k : ℕ => Real.exp (-c * ((k : ℤ) : ℝ) ^ 2)) := by
        simpa using summable_exp_neg_mul_nat_sq hre_pos
      have hn : Summable (fun k : ℕ => Real.exp (-c * ((-((k : ℤ) + 1) : ℤ) : ℝ) ^ 2)) := by
        have : (fun k : ℕ => Real.exp (-c * ((-((k : ℤ) + 1) : ℤ) : ℝ) ^ 2)) =
            fun k : ℕ => Real.exp (-c * ((k + 1 : ℕ) : ℝ) ^ 2) := by
          ext k; congr 1; push_cast; ring
        rw [this]; exact (summable_exp_neg_mul_nat_sq hre_pos).comp_injective Nat.succ_injective
      refine Summable.of_norm_bounded (summable_int_exp_neg_sq hre_pos) ?_
      intro n
      rw [Complex.norm_exp]; apply Real.exp_le_exp.mpr
      have hre : (2 * Real.pi * Complex.I * (r : ℂ) * (n : ℂ) - (Real.pi : ℂ) ^ 2 * (n : ℂ) ^ 2 / (8 * w)).re =
          -c * (n : ℝ) ^ 2 := by
        have h1 : (2 * Real.pi * Complex.I * (r : ℂ) * (n : ℂ)).re = 0 := by
          rw [show 2 * Real.pi * Complex.I * (r : ℂ) * (n : ℂ) = ((2 * Real.pi * r * (n : ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring]
          simp
        have h2 : ((Real.pi : ℂ) ^ 2 * (n : ℂ) ^ 2 / (8 * w)).re = c * (n : ℝ) ^ 2 := by
          rw [show (Real.pi : ℂ) ^ 2 * (n : ℂ) ^ 2 / (8 * w) = (((n : ℝ) ^ 2 : ℝ) : ℂ) * ((Real.pi : ℂ) ^ 2 / (8 * w)) by push_cast; ring]
          rw [Complex.re_ofReal_mul]; ring
        rw [Complex.sub_re, h1, h2]; ring
      rw [hre]
    have hs18 := hs_one (1 / 8); push_cast at hs18
    have hs38 := hs_one (3 / 8); push_cast at hs38
    rw [← hs18.tsum_sub hs38]
    apply tsum_congr; intro n
    rw [sub_mul, ← Complex.exp_add, ← Complex.exp_add]
    congr 1 <;> congr 1 <;> ring
  rw [← mul_sub, hsub_tsum]
  have hpref : ‖Complex.exp (w / 8)‖ * ‖1 / (8 * w / Real.pi) ^ (1 / 2 : ℂ)‖ ≤
      (101 / 100 : ℝ) * Real.sqrt (Real.pi / (8 * e)) := by
    have h1 : ‖Complex.exp (w / 8)‖ ≤ 101 / 100 := by
      rw [Complex.norm_exp, show (w / 8).re = e / 8 by simp [w]]
      have := Real.exp_bound (x := e / 8) (by rw [abs_of_pos (by linarith)]; linarith) (by norm_num : 0 < 2)
      simp [Finset.sum_range_succ, Nat.factorial] at this
      have hsub := (abs_le.mp this).2
      have hsq : (e / 8) ^ 2 ≤ 0.001 := by nlinarith
      linarith
    have h2 : ‖1 / (8 * w / Real.pi) ^ (1 / 2 : ℂ)‖ ≤ Real.sqrt (Real.pi / (8 * e)) := by
      rw [one_div, norm_inv]
      have hne : 8 * w / Real.pi ≠ 0 := by
        intro h; have := congrArg Complex.re h
        simp [w, Complex.div_ofReal_re] at this; linarith
      have hcpow : ‖(8 * w / Real.pi) ^ (1 / 2 : ℂ)‖ = ‖8 * w / Real.pi‖ ^ (1 / 2 : ℝ) := by
        rw [Complex.cpow_def_of_ne_zero hne, Complex.norm_exp]
        rw [show (Complex.log (8 * w / Real.pi) * (1 / 2 : ℂ)).re = Real.log ‖8 * w / Real.pi‖ * (1 / 2) by
          rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.log_re]; ring]
        rw [Real.rpow_def_of_pos (norm_pos_iff.mpr hne)]
      rw [hcpow]
      have hnorm_ge : 8 * e / Real.pi ≤ ‖8 * w / Real.pi‖ := by
        have := Complex.re_le_norm (8 * w / Real.pi)
        have hre : (8 * w / Real.pi).re = 8 * e / Real.pi := by simp [w, Complex.div_ofReal_re]
        linarith
      rw [show (1 / 2 : ℝ) = (1 / 2 : ℝ) from rfl, ← Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
      rw [← Real.inv_rpow (by positivity : 0 ≤ ‖8 * w / Real.pi‖)]
      rw [show Real.sqrt (Real.pi / (8 * e)) = (8 * e / Real.pi)⁻¹ ^ (1 / 2 : ℝ) by
        rw [Real.sqrt_eq_rpow, inv_div]]
      exact Real.rpow_le_rpow (by positivity) (inv_anti₀ (by positivity) hnorm_ge) (by norm_num)
    exact mul_le_mul h1 h2 (norm_nonneg _) (by norm_num)
  have hsum_bd : ‖∑' n : ℤ, (Complex.exp (2 * Real.pi * Complex.I * (1 / 8 : ℂ) * (n : ℂ)) -
                 Complex.exp (2 * Real.pi * Complex.I * (3 / 8 : ℂ) * (n : ℂ))) *
                Complex.exp (-(Real.pi : ℂ) ^ 2 * (n : ℂ) ^ 2 / (8 * w))‖ ≤
      (5 : ℝ) * Real.exp (-3 * ((a0 : ℂ) / w).re) := by
    have hre_eq : ((Real.pi : ℂ) ^ 2 / (8 * w)).re = 3 * ((a0 : ℂ) / w).re := by
      have h3a0 : (Real.pi : ℂ) ^ 2 / 8 = 3 * (a0 : ℂ) := by unfold a0; push_cast; ring
      rw [show (Real.pi : ℂ) ^ 2 / (8 * w) = ((Real.pi : ℂ) ^ 2 / 8) / w by ring, h3a0,
        show 3 * (a0 : ℂ) / w = ((3 : ℝ) : ℂ) * ((a0 : ℂ) / w) by push_cast; ring,
        Complex.re_ofReal_mul]
    set c := 3 * ((a0 : ℂ) / w).re
    have hc_ge : 10 ≤ c := by
      dsimp only [c]
      have hre_aw : ((a0 : ℂ) / w).re = a0 * e / (e ^ 2 + δ ^ 2) := by
        rw [div_eq_mul_inv, Complex.re_ofReal_mul, re_inv_eq]; simp [w]; ring
      rw [hre_aw]
      have hδ2 : δ ^ 2 ≤ 16 * e ^ 2 := by have := abs_le.mp hδ; nlinarith
      have h1 : 1 / (17 * e) ≤ e / (e ^ 2 + δ ^ 2) := by
        rw [div_le_div_iff₀ (by linarith) (by positivity)]; nlinarith
      have ha0 := a0_gt
      have hmul : 3 * a0 * (1 / (17 * e)) ≤ 3 * (a0 * e / (e ^ 2 + δ ^ 2)) := by
        calc 3 * a0 * (1 / (17 * e)) ≤ 3 * a0 * (e / (e ^ 2 + δ ^ 2)) :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = 3 * (a0 * e / (e ^ 2 + δ ^ 2)) := by ring
      have hnum : (10 : ℝ) ≤ 3 * 0.41 / (17 * 0.00642) := by norm_num
      have hden : 3 * 0.41 / (17 * 0.00642) ≤ 3 * a0 * (1 / (17 * e)) := by
        have : 1 / (17 * 0.00642) ≤ 1 / (17 * e) := one_div_le_one_div_of_le (by linarith) (by linarith)
        have := mul_le_mul (by linarith : (3 * 0.41 : ℝ) ≤ 3 * a0) this (by positivity) (by positivity)
        linarith
      linarith
    have hcoeff_le : ∀ n : ℤ,
        ‖Complex.exp (2 * Real.pi * Complex.I * (1 / 8 : ℂ) * (n : ℂ)) -
         Complex.exp (2 * Real.pi * Complex.I * (3 / 8 : ℂ) * (n : ℂ))‖ ≤
        if n = 0 then 0 else 2 := by
      intro n; split_ifs with h0
      · subst h0; simp
      · refine le_trans (norm_sub_le _ _) ?_
        have h1 : ‖Complex.exp (2 * Real.pi * Complex.I * (1 / 8 : ℂ) * (n : ℂ))‖ = 1 := by
          rw [Complex.norm_exp]; simp
        have h2 : ‖Complex.exp (2 * Real.pi * Complex.I * (3 / 8 : ℂ) * (n : ℂ))‖ = 1 := by
          rw [Complex.norm_exp]; simp
        linarith
    have hdom_nat : Summable (fun k : ℕ => 2 * Real.exp (-c * ((k + 1 : ℕ) : ℝ) ^ 2)) :=
      ((summable_exp_neg_mul_nat_sq (by linarith : 0 < c)).comp_injective Nat.succ_injective).mul_left 2
    have hdom_int : Summable (fun n : ℤ => (if n = 0 then (0 : ℝ) else 2) * Real.exp (-c * (n : ℝ) ^ 2)) :=
      ((summable_int_exp_neg_sq (by linarith : 0 < c)).mul_left 2).of_nonneg_of_le
        (fun n => mul_nonneg (by split_ifs <;> norm_num) (Real.exp_pos _).le)
        (fun n => mul_le_mul_of_nonneg_right (by split_ifs <;> norm_num) (Real.exp_pos _).le)
    have hterm_le : ∀ n : ℤ,
        ‖(Complex.exp (2 * Real.pi * Complex.I * (1 / 8 : ℂ) * (n : ℂ)) -
          Complex.exp (2 * Real.pi * Complex.I * (3 / 8 : ℂ) * (n : ℂ))) *
         Complex.exp (-(Real.pi : ℂ) ^ 2 * (n : ℂ) ^ 2 / (8 * w))‖ ≤
        (if n = 0 then (0 : ℝ) else 2) * Real.exp (-c * (n : ℝ) ^ 2) := by
      intro n
      rw [norm_mul, Complex.norm_exp]
      have hre : (-(Real.pi : ℂ) ^ 2 * (n : ℂ) ^ 2 / (8 * w)).re = -c * (n : ℝ) ^ 2 := by
        rw [show -(Real.pi : ℂ) ^ 2 * (n : ℂ) ^ 2 / (8 * w) =
            ((-((n : ℝ) ^ 2) : ℝ) : ℂ) * ((Real.pi : ℂ) ^ 2 / (8 * w)) by push_cast; ring,
          Complex.re_ofReal_mul, hre_eq]; ring
      rw [hre]
      exact mul_le_mul_of_nonneg_right (hcoeff_le n) (Real.exp_pos _).le
    have hsplit_d : ∑' n : ℤ, (if n = 0 then (0 : ℝ) else 2) * Real.exp (-c * (n : ℝ) ^ 2) =
        4 * ∑' k : ℕ, Real.exp (-c * ((k + 1 : ℕ) : ℝ) ^ 2) := by
      have hp : Summable (fun k : ℕ => (if (k : ℤ) = 0 then (0 : ℝ) else 2) * Real.exp (-c * ((k : ℤ) : ℝ) ^ 2)) :=
        ((summable_exp_neg_mul_nat_sq (by linarith : 0 < c)).mul_left 2).of_nonneg_of_le
          (fun k => mul_nonneg (by split_ifs <;> norm_num) (Real.exp_pos _).le)
          (fun k => mul_le_mul_of_nonneg_right (by split_ifs <;> norm_num) (Real.exp_pos _).le)
      have hn : Summable (fun k : ℕ => (if (-((k : ℤ) + 1) : ℤ) = 0 then (0 : ℝ) else 2) * Real.exp (-c * ((-((k : ℤ) + 1) : ℤ) : ℝ) ^ 2)) := by
        refine hdom_nat.congr fun k => ?_
        rw [ite_eq_right (by omega : (-((k : ℤ) + 1) : ℤ) ≠ 0)]
        congr 2; rw [show ((-((k : ℤ) + 1) : ℤ) : ℝ) ^ 2 = ((k + 1 : ℕ) : ℝ) ^ 2 by push_cast; ring]
      rw [tsum_of_nat_of_neg_add_one (f := fun n : ℤ => (if n = 0 then (0 : ℝ) else 2) * Real.exp (-c * (n : ℝ) ^ 2)) hp hn]
      have h1 : ∑' k : ℕ, (if (k : ℤ) = 0 then (0 : ℝ) else 2) * Real.exp (-c * ((k : ℤ) : ℝ) ^ 2) =
          2 * ∑' k : ℕ, Real.exp (-c * ((k + 1 : ℕ) : ℝ) ^ 2) := by
        rw [hp.tsum_eq_zero_add]; simp only [CharP.cast_eq_zero, ↓reduceIte, zero_mul, zero_add, ← tsum_mul_left]
        apply tsum_congr; intro k
        rw [ite_eq_right (by omega : ((k + 1 : ℕ) : ℤ) ≠ 0)]; simp only [Int.cast_natCast]
      have h2 : ∑' k : ℕ, (if (-((k : ℤ) + 1) : ℤ) = 0 then (0 : ℝ) else 2) * Real.exp (-c * ((-((k : ℤ) + 1) : ℤ) : ℝ) ^ 2) =
          2 * ∑' k : ℕ, Real.exp (-c * ((k + 1 : ℕ) : ℝ) ^ 2) := by
        rw [← tsum_mul_left]; apply tsum_congr; intro k
        rw [ite_eq_right (by omega : (-((k : ℤ) + 1) : ℤ) ≠ 0)]
        congr 2; rw [show ((-((k : ℤ) + 1) : ℤ) : ℝ) ^ 2 = ((k + 1 : ℕ) : ℝ) ^ 2 by push_cast; ring]
      rw [h1, h2]; ring
    have htail_c : ∑' k : ℕ, Real.exp (-c * ((k + 1 : ℕ) : ℝ) ^ 2) ≤ (5 / 4 : ℝ) * Real.exp (-c) := by
      have hs := (summable_exp_neg_mul_nat_sq (by linarith : 0 < c)).comp_injective Nat.succ_injective
      have hstep : ∀ k : ℕ, Real.exp (-c * ((k + 1 : ℕ) : ℝ) ^ 2) ≤
          Real.exp (-c) * (Real.exp (-c)) ^ k := by
        intro k; rw [← Real.exp_nat_mul, ← Real.exp_add]; apply Real.exp_le_exp.mpr
        push_cast; nlinarith [sq_nonneg (k : ℝ), Nat.cast_nonneg (α := ℝ) k]
      have hρ0 : 0 ≤ Real.exp (-c) := (Real.exp_pos _).le
      have hρ1 : Real.exp (-c) ≤ 1 / 5 := by
        rw [Real.exp_neg]; have : (5 : ℝ) ≤ Real.exp c := by linarith [Real.add_one_le_exp c]
        simpa [one_div] using inv_anti₀ (by norm_num) this
      have hgeo := (summable_geometric_of_lt_one hρ0 (by linarith)).mul_left (Real.exp (-c))
      calc ∑' k : ℕ, Real.exp (-c * ((k + 1 : ℕ) : ℝ) ^ 2)
          ≤ ∑' k : ℕ, Real.exp (-c) * Real.exp (-c) ^ k := hs.tsum_le_tsum hstep hgeo
        _ = Real.exp (-c) / (1 - Real.exp (-c)) := by
            rw [tsum_mul_left, tsum_geometric_of_lt_one hρ0 (by linarith)]; ring
        _ ≤ (5 / 4 : ℝ) * Real.exp (-c) := by rw [div_le_iff₀ (by linarith)]; nlinarith
    have hs_n : Summable (fun n : ℤ => ‖(Complex.exp (2 * Real.pi * Complex.I * (1 / 8 : ℂ) * (n : ℂ)) -
            Complex.exp (2 * Real.pi * Complex.I * (3 / 8 : ℂ) * (n : ℂ))) *
           Complex.exp (-(Real.pi : ℂ) ^ 2 * (n : ℂ) ^ 2 / (8 * w))‖) :=
      hdom_int.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_le
    calc ‖∑' n : ℤ, (Complex.exp (2 * Real.pi * Complex.I * (1 / 8 : ℂ) * (n : ℂ)) -
            Complex.exp (2 * Real.pi * Complex.I * (3 / 8 : ℂ) * (n : ℂ))) *
           Complex.exp (-(Real.pi : ℂ) ^ 2 * (n : ℂ) ^ 2 / (8 * w))‖
        ≤ ∑' n : ℤ, (if n = 0 then (0 : ℝ) else 2) * Real.exp (-c * (n : ℝ) ^ 2) :=
          le_trans (norm_tsum_le_tsum_norm hs_n) (hs_n.tsum_le_tsum hterm_le hdom_int)
      _ = 4 * ∑' k : ℕ, Real.exp (-c * ((k + 1 : ℕ) : ℝ) ^ 2) := hsplit_d
      _ ≤ 5 * Real.exp (-c) := by linarith
      _ = 5 * Real.exp (-3 * ((a0 : ℂ) / w).re) := by dsimp only [c]; congr 2; ring
  rw [norm_mul, norm_mul, ← mul_assoc]
  have hmul := mul_le_mul hpref hsum_bd (norm_nonneg _) (by positivity)
  have hpos : 0 ≤ Real.sqrt (Real.pi / (8 * e)) * Real.exp (-3 * ((a0 : ℂ) / w).re) := by positivity
  exact le_trans hmul (by linarith)


end Tripod

end

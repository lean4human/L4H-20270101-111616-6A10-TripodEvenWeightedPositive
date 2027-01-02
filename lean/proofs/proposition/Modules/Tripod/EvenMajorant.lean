import Tripod.EvenDecomp
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.PSeries
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

open scoped BigOperators
open Filter MeasureTheory

namespace Tripod

/-- Analytic parameter `a0 = π^2 / 24`. -/
private lemma prod_le_prod_of_nonneg {ι : Type*} {s : Finset ι} {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
          (fun i hi => hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi))
      (le_trans (hf a (Finset.mem_insert_self a s)) (hfg a (Finset.mem_insert_self a s)))

noncomputable def a0 : ℝ := Real.pi ^ 2 / 24

lemma a0_gt : (0.41 : ℝ) < a0 := by
  unfold a0
  have hpi : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  nlinarith

lemma a0_lt : a0 < (0.412 : ℝ) := by
  unfold a0
  have hpi : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
  have hpos : 0 < Real.pi := Real.pi_pos
  nlinarith

/-- Helper: integer coefficient of a formal power series cast to `ℝ`. -/
noncomputable def rc (f : PS) (n : ℕ) : ℝ := ((PowerSeries.coeff (R := ℤ) n f : ℤ) : ℝ)

/-- Helper: `summable_of_sum_range_le` (for nonnegative real sequences). -/
lemma summable_of_range_le {f : ℕ → ℝ} {c : ℝ} (hf : ∀ n, 0 ≤ f n)
    (h : ∀ N, (∑ n ∈ Finset.range N, f n) ≤ c) : Summable f :=
  summable_of_sum_range_le hf h

/-- Coefficientwise absolute-value bound for a formal power series via a real majorant at `r = exp(-e)`. -/
lemma abs_rc_le_of_tsum_le {f : PS} {e M : ℝ} (n : ℕ)
    (hs : Summable fun k : ℕ => |rc f k| * Real.exp (-e * (k : ℝ)))
    (hM : (∑' k : ℕ, |rc f k| * Real.exp (-e * (k : ℝ))) ≤ M) :
    |rc f n| ≤ M * Real.exp (e * (n : ℝ)) := by
  have hle : |rc f n| * Real.exp (-e * (n : ℝ)) ≤ M :=
    le_trans (hs.le_tsum n (fun _ _ => mul_nonneg (abs_nonneg _) (Real.exp_pos _).le)) hM
  have hmul := mul_le_mul_of_nonneg_right hle (Real.exp_pos (e * (n : ℝ))).le
  have hcancel : Real.exp (-e * (n : ℝ)) * Real.exp (e * (n : ℝ)) = 1 := by
    rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
  calc
    |rc f n| = |rc f n| * (Real.exp (-e * (n : ℝ)) * Real.exp (e * (n : ℝ))) := by
      rw [hcancel, mul_one]
    _ = |rc f n| * Real.exp (-e * (n : ℝ)) * Real.exp (e * (n : ℝ)) := by ring
    _ ≤ M * Real.exp (e * (n : ℝ)) := hmul

/-- Submultiplicativity of the weighted `ℓ^1` norm `∑' n, |rc f n| * exp(-e * n)`. -/
lemma summable_and_tsum_mul_le {f g : PS} {e Mf Mg : ℝ}
    (hf : Summable fun k : ℕ => |rc f k| * Real.exp (-e * (k : ℝ)))
    (hg : Summable fun k : ℕ => |rc g k| * Real.exp (-e * (k : ℝ)))
    (hMf : (∑' k : ℕ, |rc f k| * Real.exp (-e * (k : ℝ))) ≤ Mf)
    (hMg : (∑' k : ℕ, |rc g k| * Real.exp (-e * (k : ℝ))) ≤ Mg) :
    Summable (fun n : ℕ => |rc (f * g) n| * Real.exp (-e * (n : ℝ))) ∧
    (∑' n : ℕ, |rc (f * g) n| * Real.exp (-e * (n : ℝ))) ≤ Mf * Mg := by
  have hfg_le : ∀ n : ℕ, |rc (f * g) n| * Real.exp (-e * (n : ℝ)) ≤
      ∑ p ∈ Finset.antidiagonal n,
        (|rc f p.1| * Real.exp (-e * (p.1 : ℝ))) *
        (|rc g p.2| * Real.exp (-e * (p.2 : ℝ))) := by
    intro n
    have hcoeff : rc (f * g) n = ∑ p ∈ Finset.antidiagonal n, rc f p.1 * rc g p.2 := by
      unfold rc; rw [PowerSeries.coeff_mul]; push_cast; rfl
    calc
      |rc (f * g) n| * Real.exp (-e * (n : ℝ))
          ≤ (∑ p ∈ Finset.antidiagonal n, |rc f p.1 * rc g p.2|) * Real.exp (-e * (n : ℝ)) := by
            rw [hcoeff]
            exact mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (Real.exp_pos _).le
      _ = ∑ p ∈ Finset.antidiagonal n,
            (|rc f p.1| * Real.exp (-e * (p.1 : ℝ))) *
            (|rc g p.2| * Real.exp (-e * (p.2 : ℝ))) := by
            rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro p hp
            have hsum : (p.1 : ℝ) + (p.2 : ℝ) = (n : ℝ) := by
              exact_mod_cast Finset.mem_antidiagonal.mp hp
            rw [abs_mul, show -e * (n : ℝ) = -e * (p.1 : ℝ) + -e * (p.2 : ℝ) by rw [← hsum]; ring,
              Real.exp_add]; ring
  have hsum_anti : ∀ N : ℕ,
      (∑ n ∈ Finset.range N, ∑ p ∈ Finset.antidiagonal n,
        (|rc f p.1| * Real.exp (-e * (p.1 : ℝ))) *
        (|rc g p.2| * Real.exp (-e * (p.2 : ℝ)))) ≤ Mf * Mg := by
    intro N
    calc
      ∑ n ∈ Finset.range N, ∑ p ∈ Finset.antidiagonal n,
          (|rc f p.1| * Real.exp (-e * (p.1 : ℝ))) *
          (|rc g p.2| * Real.exp (-e * (p.2 : ℝ)))
          = ∑ x ∈ (Finset.range N).sigma Finset.antidiagonal,
              (|rc f x.2.1| * Real.exp (-e * (x.2.1 : ℝ))) *
              (|rc g x.2.2| * Real.exp (-e * (x.2.2 : ℝ))) := by
            rw [Finset.sum_sigma]
      _ = ∑ p ∈ ((Finset.range N).sigma Finset.antidiagonal).image (fun x => x.2),
              (|rc f p.1| * Real.exp (-e * (p.1 : ℝ))) *
              (|rc g p.2| * Real.exp (-e * (p.2 : ℝ))) := by
            symm; apply Finset.sum_image
            intro a ha b hb hab
            have ha1 := Finset.mem_antidiagonal.mp (Finset.mem_sigma.mp ha).2
            have hb1 := Finset.mem_antidiagonal.mp (Finset.mem_sigma.mp hb).2
            cases a; cases b; dsimp only at hab ha1 hb1; subst hab
            have : _ = _ := ha1.symm.trans hb1
            subst this; rfl
      _ ≤ ∑ p ∈ Finset.range N ×ˢ Finset.range N,
              (|rc f p.1| * Real.exp (-e * (p.1 : ℝ))) *
              (|rc g p.2| * Real.exp (-e * (p.2 : ℝ))) := by
            apply Finset.sum_le_sum_of_subset_of_nonneg
            · intro p hp
              obtain ⟨⟨n, q⟩, hmem, rfl⟩ := Finset.mem_image.mp hp
              have hn := Finset.mem_range.mp (Finset.mem_sigma.mp hmem).1
              have hq := Finset.mem_antidiagonal.mp (Finset.mem_sigma.mp hmem).2
              exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
                Finset.mem_range.mpr (by omega)⟩
            · intro _ _ _
              exact mul_nonneg (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le)
                (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le)
      _ = (∑ i ∈ Finset.range N, |rc f i| * Real.exp (-e * (i : ℝ))) *
          (∑ j ∈ Finset.range N, |rc g j| * Real.exp (-e * (j : ℝ))) := by
            rw [Finset.sum_product, Finset.sum_mul_sum]
      _ ≤ Mf * Mg := by
            apply mul_le_mul
            · exact le_trans (hf.sum_le_tsum _ (fun _ _ => mul_nonneg (abs_nonneg _) (Real.exp_pos _).le)) hMf
            · exact le_trans (hg.sum_le_tsum _ (fun _ _ => mul_nonneg (abs_nonneg _) (Real.exp_pos _).le)) hMg
            · exact Finset.sum_nonneg (fun _ _ => mul_nonneg (abs_nonneg _) (Real.exp_pos _).le)
            · exact le_trans (tsum_nonneg (fun _ => mul_nonneg (abs_nonneg _) (Real.exp_pos _).le)) hMf
  have hle_N : ∀ N : ℕ, (∑ n ∈ Finset.range N, |rc (f * g) n| * Real.exp (-e * (n : ℝ))) ≤ Mf * Mg :=
    fun N => le_trans (Finset.sum_le_sum (fun n _ => hfg_le n)) (hsum_anti N)
  have hsum : Summable fun n : ℕ => |rc (f * g) n| * Real.exp (-e * (n : ℝ)) :=
    summable_of_sum_range_le (fun _ => mul_nonneg (abs_nonneg _) (Real.exp_pos _).le) hle_N
  exact ⟨hsum, Real.tsum_le_of_sum_range_le (fun _ => mul_nonneg (abs_nonneg _) (Real.exp_pos _).le) hle_N⟩

/-- Submultiplicativity for finite products of series. -/
lemma summable_and_tsum_prod_le {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → PS) (M : ι → ℝ) {e : ℝ}
    (hf : ∀ i ∈ s, Summable fun k : ℕ => |rc (f i) k| * Real.exp (-e * (k : ℝ)))
    (hM : ∀ i ∈ s, (∑' k : ℕ, |rc (f i) k| * Real.exp (-e * (k : ℝ))) ≤ M i) :
    Summable (fun n : ℕ => |rc (∏ i ∈ s, f i) n| * Real.exp (-e * (n : ℝ))) ∧
    (∑' n : ℕ, |rc (∏ i ∈ s, f i) n| * Real.exp (-e * (n : ℝ))) ≤ ∏ i ∈ s, M i := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    have h1 : (fun n : ℕ => |rc (1 : PS) n| * Real.exp (-e * (n : ℝ))) =
        fun n => if n = 0 then (1 : ℝ) else 0 := by
      funext n; unfold rc; rw [PowerSeries.coeff_one]; split_ifs with h <;> simp [h]
    rw [h1]
    refine ⟨summable_of_ne_finset_zero (s := {0}) (fun n hn => by
        have h0 : n ≠ 0 := by simpa using hn
        simp [h0]), ?_⟩
    rw [tsum_eq_single 0 (fun n hn => by simp [hn])]; simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have ⟨hs_sub, hM_sub⟩ := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
      (fun i hi => hM i (Finset.mem_insert_of_mem hi))
    exact summable_and_tsum_mul_le (hf a (Finset.mem_insert_self a s)) hs_sub
      (hM a (Finset.mem_insert_self a s)) hM_sub

/-- Weighted `ℓ^1` norm of `1 ± qX^k` is `1 + exp(-e * k)`. -/
lemma summable_and_tsum_one_sub_C_X_pow (sgn : ℤ) (hsgn : |sgn| = 1) (k : ℕ) (hk : 1 ≤ k) (e : ℝ) :
    Summable (fun n : ℕ => |rc (1 - PowerSeries.C sgn * qX ^ k) n| * Real.exp (-e * (n : ℝ))) ∧
    (∑' n : ℕ, |rc (1 - PowerSeries.C sgn * qX ^ k) n| * Real.exp (-e * (n : ℝ))) ≤
      1 + Real.exp (-e * (k : ℝ)) := by
  have hzero : ∀ n, n ∉ ({0, k} : Finset ℕ) →
      |rc (1 - PowerSeries.C sgn * qX ^ k) n| * Real.exp (-e * (n : ℝ)) = 0 := by
    intro n hn
    have h0 : n ≠ 0 := by intro h; exact hn (by simp [h])
    have hk' : n ≠ k := by intro h; exact hn (by simp [h])
    unfold rc
    simp only [map_sub, PowerSeries.coeff_one, h0, ↓reduceIte, zero_sub, PowerSeries.coeff_C_mul,
      show qX ^ k = PowerSeries.X ^ k from rfl, PowerSeries.coeff_X_pow, hk']
    simp
  refine ⟨summable_of_ne_finset_zero hzero, ?_⟩
  rw [tsum_eq_sum hzero, Finset.sum_pair (by omega : 0 ≠ k)]
  have h0_val : |rc (1 - PowerSeries.C sgn * qX ^ k) 0| * Real.exp (-e * ((0 : ℕ) : ℝ)) = 1 := by
    unfold rc
    simp only [map_sub, PowerSeries.coeff_one, ↓reduceIte, PowerSeries.coeff_C_mul,
      show qX ^ k = PowerSeries.X ^ k from rfl, PowerSeries.coeff_X_pow, show 0 ≠ k by omega]
    simp
  have hk_val : |rc (1 - PowerSeries.C sgn * qX ^ k) k| * Real.exp (-e * (k : ℝ)) =
      Real.exp (-e * (k : ℝ)) := by
    unfold rc
    simp only [map_sub, PowerSeries.coeff_one, show k ≠ 0 by omega, ↓reduceIte, zero_sub, PowerSeries.coeff_C_mul,
      show qX ^ k = PowerSeries.X ^ k from rfl, PowerSeries.coeff_X_pow]
    simp only [mul_one, Int.cast_neg, abs_neg]
    have : |(sgn : ℝ)| = 1 := by exact_mod_cast hsgn
    rw [this, one_mul]
  rw [h0_val, hk_val]

/-- One-sided Gaussian summability on `ℕ`. -/
lemma summable_exp_neg_mul_nat_sq {c : ℝ} (hc : 0 < c) :
    Summable fun k : ℕ => Real.exp (-c * (k : ℝ) ^ 2) := by
  have h1 : Summable fun k : ℕ => Real.exp (-c * (k : ℝ)) := by
    have : (fun k : ℕ => Real.exp (-c * (k : ℝ))) = fun k : ℕ => (Real.exp (-c)) ^ k := by
      funext k; rw [← Real.exp_nat_mul]; congr 1; ring
    rw [this]
    exact summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by linarith))
  refine h1.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) (fun k => ?_)
  apply Real.exp_le_exp.mpr
  have hk : (k : ℝ) ≤ (k : ℝ) ^ 2 := by
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · simp
    · have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hpos
      nlinarith
  nlinarith

/-- Elementary bound `∑' k : ℕ, exp(-c * k^2) ≤ 2 / sqrt c` for `0 < c ≤ 1`. -/
lemma tsum_exp_neg_mul_nat_sq_le {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) :
    (∑' k : ℕ, Real.exp (-c * (k : ℝ) ^ 2)) ≤ 2 / Real.sqrt c := by
  have hs := summable_exp_neg_mul_nat_sq hc
  set u := Real.sqrt c with hu_def
  have hu_pos : 0 < u := Real.sqrt_pos.mpr hc
  have hu_le : u ≤ 1 := by
    calc u ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hc1
      _ = 1 := Real.sqrt_one
  have h1 : (1 : ℝ) ≤ 1 / u := by rw [le_div_iff₀ hu_pos]; linarith
  have hsqrt_pi : Real.sqrt Real.pi / 2 ≤ 1 := by
    have hpi : Real.pi < 4 := Real.pi_lt_four
    have : Real.sqrt Real.pi ≤ 2 := by
      calc Real.sqrt Real.pi ≤ Real.sqrt (2 ^ 2) := Real.sqrt_le_sqrt (by linarith)
        _ = 2 := Real.sqrt_sq (by norm_num)
    linarith
  have hgauss : ∫ x in Set.Ioi (0 : ℝ), Real.exp (-c * x ^ 2) = Real.sqrt Real.pi / (2 * u) := by
    have h := integral_gaussian_Ioi c
    rw [Real.sqrt_div Real.pi_pos.le] at h
    simpa [hu_def, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using h
  have hint : IntegrableOn (fun x : ℝ => Real.exp (-c * x ^ 2)) (Set.Ioi (0 : ℝ)) :=
    (integrable_exp_neg_mul_sq hc).integrableOn
  have hstep : ∀ N : ℕ, (∑ k ∈ Finset.range N, Real.exp (-c * ((k + 1 : ℕ) : ℝ) ^ 2)) ≤
      ∫ x in Set.Ioi (0 : ℝ), Real.exp (-c * x ^ 2) := by
    intro N
    calc
      ∑ k ∈ Finset.range N, Real.exp (-c * ((k + 1 : ℕ) : ℝ) ^ 2)
          = ∑ k ∈ Finset.range N, ∫ _x in (k : ℝ)..((k + 1 : ℕ) : ℝ),
              Real.exp (-c * ((k + 1 : ℕ) : ℝ) ^ 2) := by
            apply Finset.sum_congr rfl; intro k _
            simp [intervalIntegral.integral_const]
      _ ≤ ∑ k ∈ Finset.range N, ∫ x in (k : ℝ)..((k + 1 : ℕ) : ℝ), Real.exp (-c * x ^ 2) := by
            apply Finset.sum_le_sum; intro k _
            apply intervalIntegral.integral_mono_on (by push_cast; linarith)
              intervalIntegrable_const
              ((by fun_prop : Continuous fun x : ℝ => Real.exp (-c * x ^ 2)).intervalIntegrable _ _)
            intro x hx
            apply Real.exp_le_exp.mpr
            have hx0 : 0 ≤ x := le_trans (Nat.cast_nonneg k) hx.1
            have hx1 : x ≤ ((k + 1 : ℕ) : ℝ) := hx.2
            have hsq : x ^ 2 ≤ ((k + 1 : ℕ) : ℝ) ^ 2 := sq_le_sq' (by linarith) hx1
            nlinarith
      _ = ∫ x in (0 : ℝ)..(N : ℝ), Real.exp (-c * x ^ 2) := by
            rw [intervalIntegral.sum_integral_adjacent_intervals]
            · simp
            · intro k _
              exact (by fun_prop : Continuous fun x : ℝ => Real.exp (-c * x ^ 2)).intervalIntegrable _ _
      _ = ∫ x in Set.Ioc (0 : ℝ) (N : ℝ), Real.exp (-c * x ^ 2) := by
            rw [intervalIntegral.integral_of_le (Nat.cast_nonneg N)]
      _ ≤ ∫ x in Set.Ioi (0 : ℝ), Real.exp (-c * x ^ 2) := by
            exact setIntegral_mono_set hint (Eventually.of_forall fun _ => (Real.exp_pos _).le)
              (Eventually.of_forall fun x hx => hx.1)
  have hsum_le : (∑' k : ℕ, Real.exp (-c * ((k + 1 : ℕ) : ℝ) ^ 2)) ≤
      ∫ x in Set.Ioi (0 : ℝ), Real.exp (-c * x ^ 2) :=
    Real.tsum_le_of_sum_range_le (fun _ => (Real.exp_pos _).le) hstep
  have hcons : (∑' k : ℕ, Real.exp (-c * (k : ℝ) ^ 2)) =
      1 + ∑' k : ℕ, Real.exp (-c * ((k + 1 : ℕ) : ℝ) ^ 2) := by
    rw [hs.tsum_eq_zero_add]; simp
  rw [hcons]
  calc
    1 + ∑' k : ℕ, Real.exp (-c * ((k + 1 : ℕ) : ℝ) ^ 2)
        ≤ 1 + Real.sqrt Real.pi / (2 * u) := by linarith [hgauss]
    _ ≤ 1 / u + 1 / u := by
          have : Real.sqrt Real.pi / (2 * u) = (Real.sqrt Real.pi / 2) * (1 / u) := by ring
          rw [this]
          have : (Real.sqrt Real.pi / 2) * (1 / u) ≤ 1 * (1 / u) :=
            mul_le_mul_of_nonneg_right hsqrt_pi (by positivity)
          linarith
    _ = 2 / u := by ring

/-- Algebraic quadratic bound `1 + x ≤ exp(x - x^2 / 4)` for all `0 ≤ x ≤ 1`. -/
lemma one_add_le_exp_sub_sq_div_four {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    1 + x ≤ Real.exp (x - x ^ 2 / 4) := by
  set y := x - x ^ 2 / 4
  have hy0 : 0 ≤ y := by dsimp only [y]; nlinarith
  have hsum : 1 + y + y ^ 2 / 2 ≤ Real.exp y := by
    have := Real.sum_le_exp_of_nonneg hy0 3
    simp [Finset.sum_range_succ, Nat.factorial] at this
    linarith
  have hpoly : 1 + x ≤ 1 + y + y ^ 2 / 2 := by
    dsimp only [y]; nlinarith [sq_nonneg x]
  linarith

/-- Elementary inequality `5 x^2 - 4 x + 1 > 0`, giving `(1 + x) / (1 + x^2) ≤ 5 / 4`. -/
lemma one_add_div_one_add_sq_le (x : ℝ) : (1 + x) / (1 + x ^ 2) ≤ 5 / 4 := by
  have hden : 0 < 1 + x ^ 2 := by positivity
  rw [div_le_iff₀ hden]; nlinarith [sq_nonneg (x - 2 / 5)]

/-- Weighted `ℓ^1` norm of `P_inf` at `r = exp(-e)` is at most `4 / sqrt(2 * e)`. -/
lemma l1_P_inf_le {e : ℝ} (he : 0 < e) (he1 : 2 * e ≤ 1) :
    Summable (fun n : ℕ => |rc P_inf n| * Real.exp (-e * (n : ℝ))) ∧
    (∑' n : ℕ, |rc P_inf n| * Real.exp (-e * (n : ℝ))) ≤ 4 / Real.sqrt (2 * e) := by
  have hle_N : ∀ N : ℕ,
      (∑ n ∈ Finset.range N, |rc P_inf n| * Real.exp (-e * (n : ℝ))) ≤
        2 * (∑' k : ℕ, Real.exp (-(2 * e) * (k : ℝ) ^ 2)) := by
    intro N
    have hcoeff : ∀ n ∈ Finset.range N, |rc P_inf n| * Real.exp (-e * (n : ℝ)) ≤
        ∑ j ∈ Finset.range N,
          ((if n = j * (3 * j - 1) then Real.exp (-e * (n : ℝ)) else 0) +
           (if n = j * (3 * j + 1) then Real.exp (-e * (n : ℝ)) else 0)) := by
      intro n hn
      have hnN : n < N := Finset.mem_range.mp hn
      rw [euler_pentagonal_P]; unfold rc
      by_cases hn0 : n = 0
      · subst hn0
        have h0 : PowerSeries.coeff (R := ℤ) 0
            (1 + infSum (fun j => PowerSeries.C ((-1 : ℤ) ^ (j + 1)) *
              (qX ^ ((j + 1) * (3 * (j + 1) - 1)) + qX ^ ((j + 1) * (3 * (j + 1) + 1))))) = 1 := by
          rw [map_add, PowerSeries.coeff_one]; simp only [↓reduceIte]
          unfold infSum; rw [PowerSeries.coeff_mk, Finset.sum_range_one]
          rw [PowerSeries.coeff_C_mul, map_add, show qX ^ ((0 + 1) * (3 * (0 + 1) - 1)) = PowerSeries.X ^ 2 by rfl,
            show qX ^ ((0 + 1) * (3 * (0 + 1) + 1)) = PowerSeries.X ^ 4 by rfl,
            PowerSeries.coeff_X_pow, PowerSeries.coeff_X_pow]
          norm_num
        rw [h0]; simp only [Int.cast_one, abs_one, one_mul, Nat.cast_zero, mul_zero, Real.exp_zero]
        have hmem : (0 : ℕ) ∈ Finset.range N := Finset.mem_range.mpr (by omega)
        have hterm0 : (if (0 : ℕ) = 0 * (3 * 0 - 1) then Real.exp 0 else 0) +
            (if (0 : ℕ) = 0 * (3 * 0 + 1) then Real.exp 0 else 0) = 2 := by norm_num
        have hle := Finset.single_le_sum (f := fun j =>
            (if (0 : ℕ) = j * (3 * j - 1) then Real.exp 0 else 0) +
            (if (0 : ℕ) = j * (3 * j + 1) then Real.exp 0 else 0))
            (fun j _ => by split_ifs <;> positivity) hmem
        simp only [Real.exp_zero] at hterm0 hle; linarith
      · simp only [map_add, PowerSeries.coeff_one, hn0, ↓reduceIte, zero_add]
        unfold infSum; rw [PowerSeries.coeff_mk]
        have hsum_eq :
            (∑ j ∈ Finset.range (n + 1), PowerSeries.coeff (R := ℤ) n
              (PowerSeries.C ((-1 : ℤ) ^ (j + 1)) *
                (qX ^ ((j + 1) * (3 * (j + 1) - 1)) + qX ^ ((j + 1) * (3 * (j + 1) + 1))))) =
            ∑ j ∈ Finset.range N, PowerSeries.coeff (R := ℤ) n
              (PowerSeries.C ((-1 : ℤ) ^ (j + 1)) *
                (qX ^ ((j + 1) * (3 * (j + 1) - 1)) + qX ^ ((j + 1) * (3 * (j + 1) + 1)))) := by
          apply Finset.sum_subset (Finset.range_mono (by omega))
          intro j _ hnot
          have hge : n + 1 ≤ j := by simp only [Finset.mem_range] at hnot; omega
          rw [PowerSeries.coeff_C_mul, map_add]
          have h1 : n ≠ (j + 1) * (3 * (j + 1) - 1) := by
            have : (j + 1) * 2 ≤ (j + 1) * (3 * (j + 1) - 1) := Nat.mul_le_mul_left _ (by omega)
            omega
          have h2 : n ≠ (j + 1) * (3 * (j + 1) + 1) := by nlinarith
          simp [qX, PowerSeries.coeff_X_pow, h1, h2]
        rw [hsum_eq]
        calc
          |((∑ j ∈ Finset.range N, PowerSeries.coeff (R := ℤ) n _ : ℤ) : ℝ)| * Real.exp (-e * (n : ℝ))
              ≤ (∑ j ∈ Finset.range N, |(PowerSeries.coeff (R := ℤ) n _ : ℝ)|) * Real.exp (-e * (n : ℝ)) := by
                push_cast
                exact mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (Real.exp_pos _).le
          _ = ∑ j ∈ Finset.range N, |(PowerSeries.coeff (R := ℤ) n _ : ℝ)| * Real.exp (-e * (n : ℝ)) :=
                Finset.sum_mul _ _ _
          _ ≤ ∑ j ∈ Finset.range N,
                ((if n = (j + 1) * (3 * (j + 1) - 1) then Real.exp (-e * (n : ℝ)) else 0) +
                 (if n = (j + 1) * (3 * (j + 1) + 1) then Real.exp (-e * (n : ℝ)) else 0)) := by
                apply Finset.sum_le_sum; intro j _
                rw [PowerSeries.coeff_C_mul, map_add]
                have hsgn : |(-1 : ℝ) ^ (j + 1)| = 1 := by
                  rw [abs_pow, abs_neg, abs_one, one_pow]
                push_cast; rw [abs_mul, hsgn, one_mul]
                have htri := abs_add_le
                  ((PowerSeries.coeff (R := ℤ) n (qX ^ ((j + 1) * (3 * (j + 1) - 1))) : ℤ) : ℝ)
                  ((PowerSeries.coeff (R := ℤ) n (qX ^ ((j + 1) * (3 * (j + 1) + 1))) : ℤ) : ℝ)
                have ha : |((PowerSeries.coeff (R := ℤ) n (qX ^ ((j + 1) * (3 * (j + 1) - 1))) : ℤ) : ℝ)| =
                    if n = (j + 1) * (3 * (j + 1) - 1) then 1 else 0 := by
                  simp [qX, PowerSeries.coeff_X_pow]; split_ifs <;> simp
                have hb : |((PowerSeries.coeff (R := ℤ) n (qX ^ ((j + 1) * (3 * (j + 1) + 1))) : ℤ) : ℝ)| =
                    if n = (j + 1) * (3 * (j + 1) + 1) then 1 else 0 := by
                  simp [qX, PowerSeries.coeff_X_pow]; split_ifs <;> simp
                rw [ha, hb] at htri
                have hmul := mul_le_mul_of_nonneg_right htri (Real.exp_pos (-e * (n : ℝ))).le
                rw [add_mul (if n = (j + 1) * (3 * (j + 1) - 1) then (1 : ℝ) else 0) _ _] at hmul
                exact le_trans hmul (by split_ifs <;> simp)
          _ ≤ ∑ j ∈ Finset.range (N + 1),
                ((if n = j * (3 * j - 1) then Real.exp (-e * (n : ℝ)) else 0) +
                 (if n = j * (3 * j + 1) then Real.exp (-e * (n : ℝ)) else 0)) := by
                rw [Finset.sum_range_succ']
                have h0n : 0 ≤ (if n = 0 * (3 * 0 - 1) then Real.exp (-e * (n : ℝ)) else 0) +
                    (if n = 0 * (3 * 0 + 1) then Real.exp (-e * (n : ℝ)) else 0) := by split_ifs <;> positivity
                linarith
          _ = ∑ j ∈ Finset.range N,
                ((if n = j * (3 * j - 1) then Real.exp (-e * (n : ℝ)) else 0) +
                 (if n = j * (3 * j + 1) then Real.exp (-e * (n : ℝ)) else 0)) := by
                rw [Finset.sum_range_succ]
                have h1 : n ≠ N * (3 * N - 1) := by
                  have : N * 2 ≤ N * (3 * N - 1) := by
                    rcases Nat.eq_zero_or_pos N with rfl | hpos
                    · simp
                    · exact Nat.mul_le_mul_left _ (by omega)
                  omega
                have h2 : n ≠ N * (3 * N + 1) := by nlinarith
                simp [h1, h2]
    have hstep1 := le_trans (Finset.sum_le_sum hcoeff) (by rw [Finset.sum_comm])
    have hstep2 : ∀ j ∈ Finset.range N,
        (∑ n ∈ Finset.range N,
          ((if n = j * (3 * j - 1) then Real.exp (-e * (n : ℝ)) else 0) +
           (if n = j * (3 * j + 1) then Real.exp (-e * (n : ℝ)) else 0))) ≤
          2 * Real.exp (-(2 * e) * (j : ℝ) ^ 2) := by
      intro j _
      rw [Finset.sum_add_distrib]
      have hs1 : (∑ n ∈ Finset.range N, if n = j * (3 * j - 1) then Real.exp (-e * (n : ℝ)) else 0) ≤
          Real.exp (-(2 * e) * (j : ℝ) ^ 2) := by
        rw [Finset.sum_ite_eq']
        split_ifs with h
        · apply Real.exp_le_exp.mpr
          have hge : 2 * j ^ 2 ≤ j * (3 * j - 1) := by
            rcases Nat.eq_zero_or_pos j with rfl | hpos; simp
            have : 2 * j ≤ 3 * j - 1 := by omega
            rw [sq]; nlinarith
          have hgeR : 2 * (j : ℝ) ^ 2 ≤ ((j * (3 * j - 1) : ℕ) : ℝ) := by exact_mod_cast hge
          nlinarith
        · exact (Real.exp_pos _).le
      have hs2 : (∑ n ∈ Finset.range N, if n = j * (3 * j + 1) then Real.exp (-e * (n : ℝ)) else 0) ≤
          Real.exp (-(2 * e) * (j : ℝ) ^ 2) := by
        rw [Finset.sum_ite_eq']
        split_ifs with h
        · apply Real.exp_le_exp.mpr
          have hge : 2 * j ^ 2 ≤ j * (3 * j + 1) := by rw [sq]; nlinarith
          have hgeR : 2 * (j : ℝ) ^ 2 ≤ ((j * (3 * j + 1) : ℕ) : ℝ) := by exact_mod_cast hge
          nlinarith
        · exact (Real.exp_pos _).le
      linarith
    have hs := summable_exp_neg_mul_nat_sq (by linarith : 0 < 2 * e)
    calc
      ∑ n ∈ Finset.range N, |rc P_inf n| * Real.exp (-e * (n : ℝ))
          ≤ ∑ j ∈ Finset.range N, 2 * Real.exp (-(2 * e) * (j : ℝ) ^ 2) :=
            le_trans hstep1 (Finset.sum_le_sum hstep2)
      _ = 2 * ∑ j ∈ Finset.range N, Real.exp (-(2 * e) * (j : ℝ) ^ 2) := by rw [← Finset.mul_sum]
      _ ≤ 2 * ∑' j : ℕ, Real.exp (-(2 * e) * (j : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left (hs.sum_le_tsum _ (fun _ _ => (Real.exp_pos _).le)) (by norm_num)
  have hsum : Summable fun n : ℕ => |rc P_inf n| * Real.exp (-e * (n : ℝ)) :=
    summable_of_sum_range_le (fun _ => mul_nonneg (abs_nonneg _) (Real.exp_pos _).le) hle_N
  have htsum := Real.tsum_le_of_sum_range_le (fun _ => mul_nonneg (abs_nonneg _) (Real.exp_pos _).le) hle_N
  have hnat := tsum_exp_neg_mul_nat_sq_le (by linarith : 0 < 2 * e) he1
  exact ⟨hsum, by
    calc (∑' n : ℕ, |rc P_inf n| * Real.exp (-e * (n : ℝ)))
        ≤ 2 * (2 / Real.sqrt (2 * e)) := by linarith
      _ = 4 / Real.sqrt (2 * e) := by ring⟩

/-- Weighted `ℓ^1` norm of `P4_inf` at `r = exp(-e)` is at most `2 / sqrt e`. -/
lemma l1_P4_inf_le {e : ℝ} (he : 0 < e) (he1 : 4 * e ≤ 1) :
    Summable (fun n : ℕ => |rc P4_inf n| * Real.exp (-e * (n : ℝ))) ∧
    (∑' n : ℕ, |rc P4_inf n| * Real.exp (-e * (n : ℝ))) ≤ 2 / Real.sqrt e := by
  have hle_N : ∀ N : ℕ,
      (∑ n ∈ Finset.range N, |rc P4_inf n| * Real.exp (-e * (n : ℝ))) ≤
        2 * (∑' k : ℕ, Real.exp (-(4 * e) * (k : ℝ) ^ 2)) := by
    intro N
    have hcoeff : ∀ n ∈ Finset.range N, |rc P4_inf n| * Real.exp (-e * (n : ℝ)) ≤
        ∑ j ∈ Finset.range N,
          ((if n = 2 * j * (3 * j - 1) then Real.exp (-e * (n : ℝ)) else 0) +
           (if n = 2 * j * (3 * j + 1) then Real.exp (-e * (n : ℝ)) else 0)) := by
      intro n hn
      have hnN : n < N := Finset.mem_range.mp hn
      rw [euler_pentagonal_P4]; unfold rc
      by_cases hn0 : n = 0
      · subst hn0
        have h0 : PowerSeries.coeff (R := ℤ) 0
            (1 + infSum (fun j => PowerSeries.C ((-1 : ℤ) ^ (j + 1)) *
              (qX ^ (2 * (j + 1) * (3 * (j + 1) - 1)) + qX ^ (2 * (j + 1) * (3 * (j + 1) + 1))))) = 1 := by
          rw [map_add, PowerSeries.coeff_one]; simp only [↓reduceIte]
          unfold infSum; rw [PowerSeries.coeff_mk, Finset.sum_range_one]
          rw [PowerSeries.coeff_C_mul, map_add,
            show qX ^ (2 * (0 + 1) * (3 * (0 + 1) - 1)) = PowerSeries.X ^ 4 by rfl,
            show qX ^ (2 * (0 + 1) * (3 * (0 + 1) + 1)) = PowerSeries.X ^ 8 by rfl,
            PowerSeries.coeff_X_pow, PowerSeries.coeff_X_pow]
          norm_num
        rw [h0]; simp only [Int.cast_one, abs_one, one_mul, Nat.cast_zero, mul_zero, Real.exp_zero]
        have hmem : (0 : ℕ) ∈ Finset.range N := Finset.mem_range.mpr (by omega)
        have hterm0 : (if (0 : ℕ) = 2 * 0 * (3 * 0 - 1) then Real.exp 0 else 0) +
            (if (0 : ℕ) = 2 * 0 * (3 * 0 + 1) then Real.exp 0 else 0) = 2 := by norm_num
        have hle := Finset.single_le_sum (f := fun j =>
            (if (0 : ℕ) = 2 * j * (3 * j - 1) then Real.exp 0 else 0) +
            (if (0 : ℕ) = 2 * j * (3 * j + 1) then Real.exp 0 else 0))
            (fun j _ => by split_ifs <;> positivity) hmem
        simp only [Real.exp_zero] at hterm0 hle; linarith
      · simp only [map_add, PowerSeries.coeff_one, hn0, ↓reduceIte, zero_add]
        unfold infSum; rw [PowerSeries.coeff_mk]
        have hsum_eq :
            (∑ j ∈ Finset.range (n + 1), PowerSeries.coeff (R := ℤ) n
              (PowerSeries.C ((-1 : ℤ) ^ (j + 1)) *
                (qX ^ (2 * (j + 1) * (3 * (j + 1) - 1)) + qX ^ (2 * (j + 1) * (3 * (j + 1) + 1))))) =
            ∑ j ∈ Finset.range N, PowerSeries.coeff (R := ℤ) n
              (PowerSeries.C ((-1 : ℤ) ^ (j + 1)) *
                (qX ^ (2 * (j + 1) * (3 * (j + 1) - 1)) + qX ^ (2 * (j + 1) * (3 * (j + 1) + 1)))) := by
          apply Finset.sum_subset (Finset.range_mono (by omega))
          intro j _ hnot
          have hge : n + 1 ≤ j := by simp only [Finset.mem_range] at hnot; omega
          rw [PowerSeries.coeff_C_mul, map_add]
          have h1 : n ≠ 2 * (j + 1) * (3 * (j + 1) - 1) := by
            have : 2 * (j + 1) * 2 ≤ 2 * (j + 1) * (3 * (j + 1) - 1) := Nat.mul_le_mul_left _ (by omega)
            omega
          have h2 : n ≠ 2 * (j + 1) * (3 * (j + 1) + 1) := by nlinarith
          simp [qX, PowerSeries.coeff_X_pow, h1, h2]
        rw [hsum_eq]
        calc
          |((∑ j ∈ Finset.range N, PowerSeries.coeff (R := ℤ) n _ : ℤ) : ℝ)| * Real.exp (-e * (n : ℝ))
              ≤ (∑ j ∈ Finset.range N, |(PowerSeries.coeff (R := ℤ) n _ : ℝ)|) * Real.exp (-e * (n : ℝ)) := by
                push_cast
                exact mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (Real.exp_pos _).le
          _ = ∑ j ∈ Finset.range N, |(PowerSeries.coeff (R := ℤ) n _ : ℝ)| * Real.exp (-e * (n : ℝ)) :=
                Finset.sum_mul _ _ _
          _ ≤ ∑ j ∈ Finset.range N,
                ((if n = 2 * (j + 1) * (3 * (j + 1) - 1) then Real.exp (-e * (n : ℝ)) else 0) +
                 (if n = 2 * (j + 1) * (3 * (j + 1) + 1) then Real.exp (-e * (n : ℝ)) else 0)) := by
                apply Finset.sum_le_sum; intro j _
                rw [PowerSeries.coeff_C_mul, map_add]
                have hsgn : |(-1 : ℝ) ^ (j + 1)| = 1 := by
                  rw [abs_pow, abs_neg, abs_one, one_pow]
                push_cast; rw [abs_mul, hsgn, one_mul]
                have htri := abs_add_le
                  ((PowerSeries.coeff (R := ℤ) n (qX ^ (2 * (j + 1) * (3 * (j + 1) - 1))) : ℤ) : ℝ)
                  ((PowerSeries.coeff (R := ℤ) n (qX ^ (2 * (j + 1) * (3 * (j + 1) + 1))) : ℤ) : ℝ)
                have ha : |((PowerSeries.coeff (R := ℤ) n (qX ^ (2 * (j + 1) * (3 * (j + 1) - 1))) : ℤ) : ℝ)| =
                    if n = 2 * (j + 1) * (3 * (j + 1) - 1) then 1 else 0 := by
                  simp [qX, PowerSeries.coeff_X_pow]; split_ifs <;> simp
                have hb : |((PowerSeries.coeff (R := ℤ) n (qX ^ (2 * (j + 1) * (3 * (j + 1) + 1))) : ℤ) : ℝ)| =
                    if n = 2 * (j + 1) * (3 * (j + 1) + 1) then 1 else 0 := by
                  simp [qX, PowerSeries.coeff_X_pow]; split_ifs <;> simp
                rw [ha, hb] at htri
                have hmul := mul_le_mul_of_nonneg_right htri (Real.exp_pos (-e * (n : ℝ))).le
                rw [add_mul] at hmul
                exact le_trans hmul (by split_ifs <;> simp)
          _ ≤ ∑ j ∈ Finset.range (N + 1),
                ((if n = 2 * j * (3 * j - 1) then Real.exp (-e * (n : ℝ)) else 0) +
                 (if n = 2 * j * (3 * j + 1) then Real.exp (-e * (n : ℝ)) else 0)) := by
                rw [Finset.sum_range_succ']; linarith [show 0 ≤ (if n = 2 * 0 * (3 * 0 - 1) then Real.exp (-e * (n : ℝ)) else 0) + (if n = 2 * 0 * (3 * 0 + 1) then Real.exp (-e * (n : ℝ)) else 0) by split_ifs <;> positivity]
          _ = ∑ j ∈ Finset.range N,
                ((if n = 2 * j * (3 * j - 1) then Real.exp (-e * (n : ℝ)) else 0) +
                 (if n = 2 * j * (3 * j + 1) then Real.exp (-e * (n : ℝ)) else 0)) := by
                rw [Finset.sum_range_succ]
                have h1 : n ≠ 2 * N * (3 * N - 1) := by
                  have : 2 * N * 2 ≤ 2 * N * (3 * N - 1) := by
                    rcases Nat.eq_zero_or_pos N with rfl | hpos
                    · simp
                    · exact Nat.mul_le_mul_left _ (by omega)
                  omega
                have h2 : n ≠ 2 * N * (3 * N + 1) := by nlinarith
                simp [h1, h2]
    have hstep1 := le_trans (Finset.sum_le_sum hcoeff) (by rw [Finset.sum_comm])
    have hstep2 : ∀ j ∈ Finset.range N,
        (∑ n ∈ Finset.range N,
          ((if n = 2 * j * (3 * j - 1) then Real.exp (-e * (n : ℝ)) else 0) +
           (if n = 2 * j * (3 * j + 1) then Real.exp (-e * (n : ℝ)) else 0))) ≤
          2 * Real.exp (-(4 * e) * (j : ℝ) ^ 2) := by
      intro j _
      rw [Finset.sum_add_distrib]
      have hs1 : (∑ n ∈ Finset.range N, if n = 2 * j * (3 * j - 1) then Real.exp (-e * (n : ℝ)) else 0) ≤
          Real.exp (-(4 * e) * (j : ℝ) ^ 2) := by
        rw [Finset.sum_ite_eq']
        split_ifs with h
        · apply Real.exp_le_exp.mpr
          have hge : 4 * j ^ 2 ≤ 2 * j * (3 * j - 1) := by
            rcases Nat.eq_zero_or_pos j with rfl | hpos; simp
            have : 2 * j ≤ 3 * j - 1 := by omega
            rw [sq]; nlinarith
          have hgeR : 4 * (j : ℝ) ^ 2 ≤ ((2 * j * (3 * j - 1) : ℕ) : ℝ) := by exact_mod_cast hge
          nlinarith
        · exact (Real.exp_pos _).le
      have hs2 : (∑ n ∈ Finset.range N, if n = 2 * j * (3 * j + 1) then Real.exp (-e * (n : ℝ)) else 0) ≤
          Real.exp (-(4 * e) * (j : ℝ) ^ 2) := by
        rw [Finset.sum_ite_eq']
        split_ifs with h
        · apply Real.exp_le_exp.mpr
          have hge : 4 * j ^ 2 ≤ 2 * j * (3 * j + 1) := by rw [sq]; nlinarith
          have hgeR : 4 * (j : ℝ) ^ 2 ≤ ((2 * j * (3 * j + 1) : ℕ) : ℝ) := by exact_mod_cast hge
          nlinarith
        · exact (Real.exp_pos _).le
      linarith
    have hs := summable_exp_neg_mul_nat_sq (by linarith : 0 < 4 * e)
    calc
      ∑ n ∈ Finset.range N, |rc P4_inf n| * Real.exp (-e * (n : ℝ))
          ≤ ∑ j ∈ Finset.range N, 2 * Real.exp (-(4 * e) * (j : ℝ) ^ 2) :=
            le_trans hstep1 (Finset.sum_le_sum hstep2)
      _ = 2 * ∑ j ∈ Finset.range N, Real.exp (-(4 * e) * (j : ℝ) ^ 2) := by rw [← Finset.mul_sum]
      _ ≤ 2 * ∑' j : ℕ, Real.exp (-(4 * e) * (j : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left (hs.sum_le_tsum _ (fun _ _ => (Real.exp_pos _).le)) (by norm_num)
  have hsum : Summable fun n : ℕ => |rc P4_inf n| * Real.exp (-e * (n : ℝ)) :=
    summable_of_sum_range_le (fun _ => mul_nonneg (abs_nonneg _) (Real.exp_pos _).le) hle_N
  have htsum := Real.tsum_le_of_sum_range_le (fun _ => mul_nonneg (abs_nonneg _) (Real.exp_pos _).le) hle_N
  have hnat := tsum_exp_neg_mul_nat_sq_le (by linarith : 0 < 4 * e) he1
  have hsqrt4 : Real.sqrt (4 * e) = 2 * Real.sqrt e := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
      show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)]
  rw [hsqrt4] at hnat
  exact ⟨hsum, by
    calc (∑' n : ℕ, |rc P4_inf n| * Real.exp (-e * (n : ℝ)))
        ≤ 2 * (2 / (2 * Real.sqrt e)) := by linarith
      _ = 2 / Real.sqrt e := by ring⟩

/-- Sharp weighted `ℓ^1` bound on `qPoch (-qX) 2 m * qPochInf (qX ^ (4j+6)) 4` for `m ≤ j + 1`.
Uses `1 + x ≤ exp(x - x^2 / 4)` to get the exponent `1 / (4e) - 1 / (32e) = 7 / (32e)`! -/
lemma l1_correction_tail_sharp_le (j m : ℕ) (hm : m ≤ j + 1) {e : ℝ} (he : 0 < e) (he1 : 4 * e ≤ 1) :
    Summable (fun n : ℕ => |rc (qPoch (-qX) 2 m * qPochInf (qX ^ (4 * j + 6)) 4) n| *
        Real.exp (-e * (n : ℝ))) ∧
    (∑' n : ℕ, |rc (qPoch (-qX) 2 m * qPochInf (qX ^ (4 * j + 6)) 4) n| *
        Real.exp (-e * (n : ℝ))) ≤
      4 * Real.exp ((7 / 32 : ℝ) / e + (m : ℝ) / 4) := by
  have hq : PowerSeries.coeff 0 (qX ^ (4 * j + 6)) = 0 := by
    simp [qX, PowerSeries.coeff_X_pow]
  have hstab := prodStable_qPoch hq (by omega : 1 ≤ 4)
  have hprod_eq : (∏ i ∈ Finset.range m, (1 - PowerSeries.C (-1 : ℤ) * qX ^ (2 * i + 1))) =
      qPoch (-qX) 2 m := by
    unfold qPoch; apply Finset.prod_congr rfl; intro i _
    rw [map_neg, map_one, neg_mul, one_mul, neg_mul, pow_succ']
  have ⟨hsp_p, hMp_p⟩ := summable_and_tsum_prod_le (Finset.range m)
    (fun i => 1 - PowerSeries.C (-1 : ℤ) * qX ^ (2 * i + 1))
    (fun i => 1 + Real.exp (-e * ((2 * i + 1 : ℕ) : ℝ)))
    (fun i _ => (summable_and_tsum_one_sub_C_X_pow (-1) (by norm_num) _ (by omega) e).1)
    (fun i _ => (summable_and_tsum_one_sub_C_X_pow (-1) (by norm_num) _ (by omega) e).2)
  rw [hprod_eq] at hsp_p hMp_p
  -- Helper: sharp bound on the tail `qPochInf (qX ^ (4j+6)) 4`
  have hle_t : ∀ N : ℕ,
      (∑ n ∈ Finset.range N, |rc (qPochInf (qX ^ (4 * j + 6)) 4) n| * Real.exp (-e * (n : ℝ))) ≤
        Real.exp (Real.exp (-e * ((4 * j + 6 : ℕ) : ℝ)) / (1 - Real.exp (-e * 4)) -
          Real.exp (-e * ((8 * j + 12 : ℕ) : ℝ)) / (4 * (1 - Real.exp (-e * 8)))) := by
    intro N
    have hbound_M : ∀ M : ℕ, N ≤ M →
        (∑ n ∈ Finset.range N, |rc (qPochInf (qX ^ (4 * j + 6)) 4) n| * Real.exp (-e * (n : ℝ))) ≤
          Real.exp ((∑ i ∈ Finset.range M, Real.exp (-e * ((4 * j + 6 + 4 * i : ℕ) : ℝ))) -
            (∑ i ∈ Finset.range M, Real.exp (-e * (2 * ((4 * j + 6 + 4 * i : ℕ) : ℝ)))) / 4) := by
      intro M hNM
      have hmodM := infProd_eqMod_prod_range hstab (N := N) (M := M) hNM
      have heqM : (∑ n ∈ Finset.range N, |rc (qPochInf (qX ^ (4 * j + 6)) 4) n| * Real.exp (-e * (n : ℝ))) =
          ∑ n ∈ Finset.range N, |rc (qPoch (qX ^ (4 * j + 6)) 4 M) n| * Real.exp (-e * (n : ℝ)) := by
        apply Finset.sum_congr rfl; intro n hn
        unfold rc qPochInf qPoch; rw [hmodM n (le_of_lt (Finset.mem_range.mp hn))]
      have ⟨hspM, hMpM⟩ := summable_and_tsum_prod_le (Finset.range M)
        (fun i => 1 - PowerSeries.C (1 : ℤ) * qX ^ (4 * j + 6 + 4 * i))
        (fun i => 1 + Real.exp (-e * ((4 * j + 6 + 4 * i : ℕ) : ℝ)))
        (fun i _ => (summable_and_tsum_one_sub_C_X_pow 1 (by norm_num) _ (by omega) e).1)
        (fun i _ => (summable_and_tsum_one_sub_C_X_pow 1 (by norm_num) _ (by omega) e).2)
      have hpeqM : (∏ i ∈ Finset.range M, (1 - PowerSeries.C (1 : ℤ) * qX ^ (4 * j + 6 + 4 * i))) =
          qPoch (qX ^ (4 * j + 6)) 4 M := by
        unfold qPoch; apply Finset.prod_congr rfl; intro i _
        rw [map_one, one_mul, pow_add]
      rw [hpeqM] at hspM hMpM
      rw [heqM]
      calc
        ∑ n ∈ Finset.range N, |rc (qPoch (qX ^ (4 * j + 6)) 4 M) n| * Real.exp (-e * (n : ℝ))
            ≤ ∑' n : ℕ, |rc (qPoch (qX ^ (4 * j + 6)) 4 M) n| * Real.exp (-e * (n : ℝ)) :=
              hspM.sum_le_tsum _ (fun _ _ => mul_nonneg (abs_nonneg _) (Real.exp_pos _).le)
        _ ≤ ∏ i ∈ Finset.range M, (1 + Real.exp (-e * ((4 * j + 6 + 4 * i : ℕ) : ℝ))) := hMpM
        _ ≤ ∏ i ∈ Finset.range M,
              Real.exp (Real.exp (-e * ((4 * j + 6 + 4 * i : ℕ) : ℝ)) -
                Real.exp (-e * (2 * ((4 * j + 6 + 4 * i : ℕ) : ℝ))) / 4) := by
              apply prod_le_prod_of_nonneg (fun _ _ => add_nonneg zero_le_one (Real.exp_pos _).le)
              intro i _
              have hx1 : Real.exp (-e * ((4 * j + 6 + 4 * i : ℕ) : ℝ)) ≤ 1 :=
                Real.exp_le_one_iff.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) (4 * j + 6 + 4 * i)])
              have hsq : Real.exp (-e * ((4 * j + 6 + 4 * i : ℕ) : ℝ)) ^ 2 =
                  Real.exp (-e * (2 * ((4 * j + 6 + 4 * i : ℕ) : ℝ))) := by
                rw [← Real.exp_nat_mul]; congr 1; ring
              rw [← hsq]; exact one_add_le_exp_sub_sq_div_four (Real.exp_pos _).le hx1
        _ = Real.exp ((∑ i ∈ Finset.range M, Real.exp (-e * ((4 * j + 6 + 4 * i : ℕ) : ℝ))) -
              (∑ i ∈ Finset.range M, Real.exp (-e * (2 * ((4 * j + 6 + 4 * i : ℕ) : ℝ)))) / 4) := by
              rw [← Real.exp_sum, Finset.sum_sub_distrib, Finset.sum_div]
    have hs1 : HasSum (fun i : ℕ => Real.exp (-e * ((4 * j + 6 + 4 * i : ℕ) : ℝ)))
        (Real.exp (-e * ((4 * j + 6 : ℕ) : ℝ)) / (1 - Real.exp (-e * 4))) := by
      have ht : (fun i : ℕ => Real.exp (-e * ((4 * j + 6 + 4 * i : ℕ) : ℝ))) =
          fun i => Real.exp (-e * ((4 * j + 6 : ℕ) : ℝ)) * (Real.exp (-e * 4)) ^ i := by
        funext i; rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
      rw [ht, div_eq_mul_inv]
      exact (hasSum_geometric_of_lt_one (Real.exp_pos _).le
        (Real.exp_lt_one_iff.mpr (by linarith))).mul_left _
    have hs2 : HasSum (fun i : ℕ => Real.exp (-e * (2 * ((4 * j + 6 + 4 * i : ℕ) : ℝ))))
        (Real.exp (-e * ((8 * j + 12 : ℕ) : ℝ)) / (1 - Real.exp (-e * 8))) := by
      have ht : (fun i : ℕ => Real.exp (-e * (2 * ((4 * j + 6 + 4 * i : ℕ) : ℝ)))) =
          fun i => Real.exp (-e * ((8 * j + 12 : ℕ) : ℝ)) * (Real.exp (-e * 8)) ^ i := by
        funext i; rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
      rw [ht, div_eq_mul_inv]
      exact (hasSum_geometric_of_lt_one (Real.exp_pos _).le
        (Real.exp_lt_one_iff.mpr (by linarith))).mul_left _
    have htend : Tendsto (fun M => Real.exp
          ((∑ i ∈ Finset.range M, Real.exp (-e * ((4 * j + 6 + 4 * i : ℕ) : ℝ))) -
           (∑ i ∈ Finset.range M, Real.exp (-e * (2 * ((4 * j + 6 + 4 * i : ℕ) : ℝ)))) / 4))
        atTop (nhds (Real.exp
          (Real.exp (-e * ((4 * j + 6 : ℕ) : ℝ)) / (1 - Real.exp (-e * 4)) -
           Real.exp (-e * ((8 * j + 12 : ℕ) : ℝ)) / (4 * (1 - Real.exp (-e * 8)))))) := by
      have hsub := hs1.tendsto_sum_nat.sub (hs2.tendsto_sum_nat.div_const 4)
      have heq_lim : Real.exp (-e * ((8 * j + 12 : ℕ) : ℝ)) / (1 - Real.exp (-e * 8)) / 4 =
          Real.exp (-e * ((8 * j + 12 : ℕ) : ℝ)) / (4 * (1 - Real.exp (-e * 8))) := by
        rw [div_div]; congr 1; ring
      rw [heq_lim] at hsub
      exact Real.continuous_exp.continuousAt.tendsto.comp hsub
    exact ge_of_tendsto htend (eventually_ge_atTop N |>.mono fun M hM => hbound_M M hM)
  have hsp_t := summable_of_sum_range_le (fun _ => mul_nonneg (abs_nonneg _) (Real.exp_pos _).le) hle_t
  have hMp_t := Real.tsum_le_of_sum_range_le (fun _ => mul_nonneg (abs_nonneg _) (Real.exp_pos _).le) hle_t
  -- Combine initial segment `i < m` and tail `i ≥ j + 1` using `1 + x ≤ exp(x - x^2 / 4)`!
  set ρ := Real.exp (-e * 4)
  have hρ0 : 0 ≤ ρ := (Real.exp_pos _).le
  have hρ1 : ρ < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hprefix : (∏ i ∈ Finset.range m, (1 + Real.exp (-e * ((2 * i + 1 : ℕ) : ℝ)))) ≤
      Real.exp ((m : ℝ) / 4) *
      Real.exp ((∑ i ∈ Finset.range m, Real.exp (-e * ((4 * i + 2 : ℕ) : ℝ))) -
        (∑ i ∈ Finset.range m, Real.exp (-e * ((8 * i + 4 : ℕ) : ℝ))) / 4) := by
    have hsplit : ∀ i ∈ Finset.range m,
        1 + Real.exp (-e * ((2 * i + 1 : ℕ) : ℝ)) ≤
          (5 / 4 : ℝ) * (1 + Real.exp (-e * ((4 * i + 2 : ℕ) : ℝ))) := by
      intro i _
      set x := Real.exp (-e * ((2 * i + 1 : ℕ) : ℝ))
      have hx2 : Real.exp (-e * ((4 * i + 2 : ℕ) : ℝ)) = x ^ 2 := by
        dsimp only [x]; rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
      rw [hx2]
      have h := (div_le_iff₀ (by positivity : 0 < 1 + x ^ 2)).mp (one_add_div_one_add_sq_le x)
      linarith
    have h54 : (5 / 4 : ℝ) ^ m ≤ Real.exp ((m : ℝ) / 4) := by
      have : (5 / 4 : ℝ) ≤ Real.exp (1 / 4) := by linarith [Real.add_one_le_exp (1 / 4 : ℝ)]
      calc (5 / 4 : ℝ) ^ m ≤ (Real.exp (1 / 4)) ^ m := pow_le_pow_left₀ (by norm_num) this m
        _ = Real.exp ((m : ℝ) / 4) := by rw [← Real.exp_nat_mul]; congr 1; ring
    have hq_prod : (∏ i ∈ Finset.range m, (1 + Real.exp (-e * ((4 * i + 2 : ℕ) : ℝ)))) ≤
        Real.exp ((∑ i ∈ Finset.range m, Real.exp (-e * ((4 * i + 2 : ℕ) : ℝ))) -
          (∑ i ∈ Finset.range m, Real.exp (-e * ((8 * i + 4 : ℕ) : ℝ))) / 4) := by
      calc ∏ i ∈ Finset.range m, (1 + Real.exp (-e * ((4 * i + 2 : ℕ) : ℝ)))
          ≤ ∏ i ∈ Finset.range m,
              Real.exp (Real.exp (-e * ((4 * i + 2 : ℕ) : ℝ)) -
                Real.exp (-e * ((8 * i + 4 : ℕ) : ℝ)) / 4) := by
            apply prod_le_prod_of_nonneg (fun _ _ => add_nonneg zero_le_one (Real.exp_pos _).le)
            intro i _
            have hx1 : Real.exp (-e * ((4 * i + 2 : ℕ) : ℝ)) ≤ 1 :=
              Real.exp_le_one_iff.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) (4 * i + 2)])
            have hsq : Real.exp (-e * ((4 * i + 2 : ℕ) : ℝ)) ^ 2 =
                Real.exp (-e * ((8 * i + 4 : ℕ) : ℝ)) := by
              rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
            rw [← hsq]; exact one_add_le_exp_sub_sq_div_four (Real.exp_pos _).le hx1
        _ = _ := by rw [← Real.exp_sum, Finset.sum_sub_distrib, Finset.sum_div]
    calc
      ∏ i ∈ Finset.range m, (1 + Real.exp (-e * ((2 * i + 1 : ℕ) : ℝ)))
          ≤ ∏ i ∈ Finset.range m, (5 / 4 : ℝ) * (1 + Real.exp (-e * ((4 * i + 2 : ℕ) : ℝ))) :=
            prod_le_prod_of_nonneg (fun _ _ => add_nonneg zero_le_one (Real.exp_pos _).le) hsplit
      _ = (5 / 4 : ℝ) ^ m * ∏ i ∈ Finset.range m, (1 + Real.exp (-e * ((4 * i + 2 : ℕ) : ℝ))) := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
      _ ≤ _ := mul_le_mul h54 hq_prod (Finset.prod_nonneg (fun _ _ => by positivity)) (Real.exp_pos _).le
  -- Bound the combined exponent by `7 / (32 * e) + 1 + m / 4`!
  have hexp_bd :
      ((∑ i ∈ Finset.range m, Real.exp (-e * ((4 * i + 2 : ℕ) : ℝ))) -
       (∑ i ∈ Finset.range m, Real.exp (-e * ((8 * i + 4 : ℕ) : ℝ))) / 4) +
      (Real.exp (-e * ((4 * j + 6 : ℕ) : ℝ)) / (1 - Real.exp (-e * 4)) -
       Real.exp (-e * ((8 * j + 12 : ℕ) : ℝ)) / (4 * (1 - Real.exp (-e * 8)))) ≤
      (7 / 32 : ℝ) / e + 1 := by
    set u := Real.exp (-e * 2)
    have hu_sq : u ^ 2 = ρ := by dsimp only [u, ρ]; rw [← Real.exp_nat_mul]; congr 1; ring
    have hρ_sq : ρ ^ 2 = Real.exp (-e * 8) := by dsimp only [ρ]; rw [← Real.exp_nat_mul]; congr 1; ring
    have hS1 : (∑ i ∈ Finset.range m, Real.exp (-e * ((4 * i + 2 : ℕ) : ℝ))) =
        u * (1 - ρ ^ m) / (1 - ρ) := by
      have ht : ∀ i, Real.exp (-e * ((4 * i + 2 : ℕ) : ℝ)) = u * ρ ^ i := by
        intro i; dsimp only [u, ρ]; rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
      simp_rw [ht, ← Finset.mul_sum, geom_sum_eq (ne_of_lt hρ1) m]
      field_simp [show 1 - ρ ≠ 0 by linarith, show ρ - 1 ≠ 0 by linarith]; ring
    have hS2 : (∑ i ∈ Finset.range m, Real.exp (-e * ((8 * i + 4 : ℕ) : ℝ))) =
        ρ * (1 - ρ ^ (2 * m)) / (1 - ρ ^ 2) := by
      have ht : ∀ i, Real.exp (-e * ((8 * i + 4 : ℕ) : ℝ)) = ρ * (ρ ^ 2) ^ i := by
        intro i; dsimp only [ρ]; rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
      have hρ2_ne : ρ ^ 2 ≠ 1 := by nlinarith
      simp_rw [ht, ← Finset.mul_sum, geom_sum_eq hρ2_ne m, ← pow_mul]
      field_simp [show 1 - ρ ^ 2 ≠ 0 by nlinarith, show ρ ^ 2 - 1 ≠ 0 by nlinarith]; ring
    -- Since `j + 1 ≥ m`, notice `u * ρ^(j+1) ≤ u * ρ^m` and `ρ^2 * ρ^(2(j+1))` - actually wait!
    -- For ANY `t ∈ [0, ρ^m]`, the quadratic term is `t^2 / (4(1-ρ^2))`!
    -- To avoid splitting on `j + 1` vs `m`, simply note: `f(s) = s - s^2/4` is increasing on `[0, 1]`!
    -- So on indices `i ∈ [m, j]`, `1 ≥ exp(f(r^{4i+2}))` gives even smaller upper bound!
    -- That means the sum over `i ∈ [0, m) ∪ [j+1, ∞)` is `≤` the FULL sum over `i ≥ 0`!!
    -- Check term by term: `x - x^2 / 4 ≥ 0` for ALL `x ∈ [0, 1]`!!
    have hnonneg : ∀ i ∈ Finset.Ico m (j + 1),
        0 ≤ Real.exp (-e * ((4 * i + 2 : ℕ) : ℝ)) - Real.exp (-e * ((8 * i + 4 : ℕ) : ℝ)) / 4 := by
      intro i _
      set x := Real.exp (-e * ((4 * i + 2 : ℕ) : ℝ))
      have hx0 : 0 ≤ x := (Real.exp_pos _).le
      have hx1 : x ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) (4 * i + 2)])
      have hx2 : Real.exp (-e * ((8 * i + 4 : ℕ) : ℝ)) = x ^ 2 := by
        dsimp only [x]; rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
      rw [hx2]; nlinarith
    have hfull_1 :
        (∑ i ∈ Finset.range m, Real.exp (-e * ((4 * i + 2 : ℕ) : ℝ))) -
        (∑ i ∈ Finset.range m, Real.exp (-e * ((8 * i + 4 : ℕ) : ℝ))) / 4 ≤
        (∑ i ∈ Finset.range (j + 1), Real.exp (-e * ((4 * i + 2 : ℕ) : ℝ))) -
        (∑ i ∈ Finset.range (j + 1), Real.exp (-e * ((8 * i + 4 : ℕ) : ℝ))) / 4 := by
      have hsplit1 : Finset.range (j + 1) = Finset.range m ∪ Finset.Ico m (j + 1) := by
        ext x; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
      have hdisj : Disjoint (Finset.range m) (Finset.Ico m (j + 1)) := by
        rw [Finset.disjoint_left]; intro x h1 h2
        simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
      have hsum_ico : 0 ≤ ∑ i ∈ Finset.Ico m (j + 1),
          (Real.exp (-e * ((4 * i + 2 : ℕ) : ℝ)) - Real.exp (-e * ((8 * i + 4 : ℕ) : ℝ)) / 4) :=
        Finset.sum_nonneg hnonneg
      rw [Finset.sum_div, ← Finset.sum_sub_distrib, Finset.sum_div, ← Finset.sum_sub_distrib,
        hsplit1, Finset.sum_union hdisj]
      linarith
    have hfull_eq :
        ((∑ i ∈ Finset.range (j + 1), Real.exp (-e * ((4 * i + 2 : ℕ) : ℝ))) -
         (∑ i ∈ Finset.range (j + 1), Real.exp (-e * ((8 * i + 4 : ℕ) : ℝ))) / 4) +
        (Real.exp (-e * ((4 * j + 6 : ℕ) : ℝ)) / (1 - Real.exp (-e * 4)) -
         Real.exp (-e * ((8 * j + 12 : ℕ) : ℝ)) / (4 * (1 - Real.exp (-e * 8)))) =
        u / (1 - ρ) - ρ / (4 * (1 - ρ ^ 2)) := by
      have hS1' : (∑ i ∈ Finset.range (j + 1), Real.exp (-e * ((4 * i + 2 : ℕ) : ℝ))) =
          u * (1 - ρ ^ (j + 1)) / (1 - ρ) := by
        have ht : ∀ i, Real.exp (-e * ((4 * i + 2 : ℕ) : ℝ)) = u * ρ ^ i := by
          intro i; dsimp only [u, ρ]; rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
        simp_rw [ht, ← Finset.mul_sum, geom_sum_eq (ne_of_lt hρ1) (j + 1)]
        field_simp [show 1 - ρ ≠ 0 by linarith, show ρ - 1 ≠ 0 by linarith]; ring
      have hS2' : (∑ i ∈ Finset.range (j + 1), Real.exp (-e * ((8 * i + 4 : ℕ) : ℝ))) =
          ρ * (1 - (ρ ^ 2) ^ (j + 1)) / (1 - ρ ^ 2) := by
        have ht : ∀ i, Real.exp (-e * ((8 * i + 4 : ℕ) : ℝ)) = ρ * (ρ ^ 2) ^ i := by
          intro i; dsimp only [ρ]; rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
        have hρ2_ne : ρ ^ 2 ≠ 1 := by nlinarith
        simp_rw [ht, ← Finset.mul_sum, geom_sum_eq hρ2_ne (j + 1)]
        field_simp [show 1 - ρ ^ 2 ≠ 0 by nlinarith, show ρ ^ 2 - 1 ≠ 0 by nlinarith]; ring
      have ht1 : Real.exp (-e * ((4 * j + 6 : ℕ) : ℝ)) = u * ρ ^ (j + 1) := by
        dsimp only [u, ρ]; rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
      have ht2 : Real.exp (-e * ((8 * j + 12 : ℕ) : ℝ)) = ρ * (ρ ^ 2) ^ (j + 1) := by
        dsimp only [ρ]; rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
      rw [hS1', hS2', ht1, ht2, ← hρ_sq]
      have h1 : 1 - ρ ≠ 0 := by linarith
      have h2 : 1 - ρ ^ 2 ≠ 0 := by nlinarith
      have hadd1 : u * (1 - ρ ^ (j + 1)) / (1 - ρ) + u * ρ ^ (j + 1) / (1 - ρ) = u / (1 - ρ) := by
        field_simp [h1]; ring
      have hadd2 : ρ * (1 - (ρ ^ 2) ^ (j + 1)) / (1 - ρ ^ 2) / 4 +
          ρ * (ρ ^ 2) ^ (j + 1) / (4 * (1 - ρ ^ 2)) = ρ / (4 * (1 - ρ ^ 2)) := by
        field_simp [h2]; ring
      linarith
    -- Elementary rational bounds on `u / (1 - ρ)` and `ρ / (4 * (1 - ρ^2))` for `4e ≤ 1`:
    have hu_le : u ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have h1_sub_ρ : 4 * e / (1 + 4 * e) ≤ 1 - ρ := by
      have : ρ ≤ 1 / (1 + 4 * e) := by
        dsimp only [ρ]; rw [show -e * 4 = -(4 * e) by ring, Real.exp_neg, one_div]
        exact inv_anti₀ (by linarith) (by linarith [Real.add_one_le_exp (4 * e)])
      have : 1 - 1 / (1 + 4 * e) = 4 * e / (1 + 4 * e) := by
        field_simp [show 1 + 4 * e ≠ 0 by linarith]; ring
      linarith
    have hterm1 : u / (1 - ρ) ≤ 1 / (4 * e) + 1 := by
      calc u / (1 - ρ) ≤ 1 / (1 - ρ) := div_le_div_of_nonneg_right hu_le (by linarith)
        _ ≤ 1 / (4 * e / (1 + 4 * e)) := one_div_le_one_div_of_le (by positivity) h1_sub_ρ
        _ = 1 / (4 * e) + 1 := by field_simp [show 4 * e ≠ 0 by linarith]
    have hρ_lb : 1 - 4 * e ≤ ρ := by
      dsimp only [ρ]; linarith [Real.add_one_le_exp (-e * 4)]
    have h1_sub_ρ2 : 1 - ρ ^ 2 ≤ 8 * e := by
      have : Real.exp (-e * 8) ≥ 1 - 8 * e := by linarith [Real.add_one_le_exp (-e * 8)]
      rw [hρ_sq]; linarith
    have hterm2 : 1 / (32 * e) - 1 / 8 ≤ ρ / (4 * (1 - ρ ^ 2)) := by
      have hden_pos : 0 < 4 * (1 - ρ ^ 2) := by nlinarith
      calc 1 / (32 * e) - 1 / 8 = (1 - 4 * e) / (4 * (8 * e)) := by
            field_simp [show e ≠ 0 by linarith]; ring
        _ ≤ ρ / (4 * (8 * e)) := div_le_div_of_nonneg_right hρ_lb (by linarith)
        _ ≤ ρ / (4 * (1 - ρ ^ 2)) := div_le_div_of_nonneg_left hρ0 hden_pos (by linarith)
    -- Wait: with `1 - 4e` we get `-1/8` which is negative! Even tighter: we actually have
    -- `1 / (4e) + 1 - 1/(32e) + 1/8 = 7/(32e) + 9/8`! Check `u ≤ 1` vs `u ≤ 1/(1+2e)`:
    --   `u / (1 - ρ) = 1 / (e^{2e} - e^{-2e}) = 1 / (2 sinh(2e)) ≤ 1 / (4e)`!!
    --   OH!! `e^{2e} - e^{-2e} ≥ 4e` FOR ALL `e > 0`!!
    --   SO `u / (1 - ρ) ≤ 1 / (4e)` EXACTLY (NOT `1/(4e) + 1`!)!!
    have hterm1_exact : u / (1 - ρ) ≤ 1 / (4 * e) := by
      have hsinh : 4 * e ≤ Real.exp (2 * e) - Real.exp (-(2 * e)) := by
        set w := 2 * e
        have hw0 : 0 ≤ w := by dsimp only [w]; linarith
        have h1 := Real.sum_le_exp_of_nonneg hw0 4
        simp [Finset.sum_range_succ, Nat.factorial] at h1
        have hprod_ge : 1 ≤ Real.exp w * (1 - w + w ^ 2 / 2) := by
          have hq_pos : 0 < 1 - w + w ^ 2 / 2 := by nlinarith [sq_nonneg (w - 1)]
          have hpoly : 1 ≤ (1 + w + w ^ 2 / 2 + w ^ 3 / 6) * (1 - w + w ^ 2 / 2) := by
            have hid : (1 + w + w ^ 2 / 2 + w ^ 3 / 6) * (1 - w + w ^ 2 / 2) =
                1 + w ^ 3 / 6 + w ^ 4 / 12 + w ^ 5 / 12 := by ring
            rw [hid]; linarith [show 0 ≤ w ^ 3 / 6 + w ^ 4 / 12 + w ^ 5 / 12 by positivity]
          exact le_trans hpoly (mul_le_mul_of_nonneg_right h1 hq_pos.le)
        have h2 : Real.exp (-w) ≤ 1 - w + w ^ 2 / 2 := by
          have := mul_le_mul_of_nonneg_left hprod_ge (Real.exp_pos (-w)).le
          have hcancel : Real.exp (-w) * (Real.exp w * (1 - w + w ^ 2 / 2)) = 1 - w + w ^ 2 / 2 := by
            rw [← mul_assoc, ← Real.exp_add]; simp
          linarith
        have hw3 : 0 ≤ w ^ 3 := by positivity
        have hdef : w = 2 * e := rfl
        linarith
      have heq_u : u / (1 - ρ) = 1 / (Real.exp (2 * e) - Real.exp (-(2 * e))) := by
        dsimp only [u, ρ]
        have h1 : Real.exp (-e * 2) * Real.exp (2 * e) = 1 := by rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
        have h2 : Real.exp (-e * 4) * Real.exp (2 * e) = Real.exp (-(2 * e)) := by
          rw [← Real.exp_add]; congr 1; ring
        have hne1 : 1 - Real.exp (-e * 4) ≠ 0 := by linarith [hρ1]
        have hne2 : Real.exp (2 * e) - Real.exp (-(2 * e)) ≠ 0 := by linarith
        change Real.exp (-e * 2) / (1 - Real.exp (-e * 4)) =
          1 / (Real.exp (2 * e) - Real.exp (-(2 * e)))
        have hpos1 : 0 < 1 - Real.exp (-e * 4) := by linarith [hρ1]
        have hpos2 : 0 < Real.exp (2 * e) - Real.exp (-(2 * e)) := by linarith
        rw [div_eq_div_iff (ne_of_gt hpos1) (ne_of_gt hpos2)]
        have ha : Real.exp (-e * 2) * Real.exp (2 * e) = 1 := h1
        have hb : Real.exp (-e * 2) * Real.exp (-(2 * e)) = Real.exp (-e * 4) := by
          rw [← Real.exp_add]; congr 1; ring
        linarith
      rw [heq_u]
      exact one_div_le_one_div_of_le (by linarith) hsinh
    have hfrac : 1 / (4 * e) - (1 / (32 * e) - 1 / 8) = (7 / 32 : ℝ) / e + 1 / 8 := by
      field_simp [ne_of_gt he]; ring
    linarith [hfull_1, hfull_eq, hterm1_exact, hterm2, hfrac]
  have ⟨hsum, hM⟩ := summable_and_tsum_mul_le hsp_p hsp_t hMp_p hMp_t
  refine ⟨hsum, le_trans hM ?_⟩
  have he_le : Real.exp 1 ≤ 4 := by linarith [Real.exp_one_lt_d9]
  calc
    (∏ i ∈ Finset.range m, (1 + Real.exp (-e * ((2 * i + 1 : ℕ) : ℝ)))) *
        Real.exp (Real.exp (-e * ((4 * j + 6 : ℕ) : ℝ)) / (1 - Real.exp (-e * 4)) -
          Real.exp (-e * ((8 * j + 12 : ℕ) : ℝ)) / (4 * (1 - Real.exp (-e * 8))))
        ≤ Real.exp ((m : ℝ) / 4) * Real.exp ((7 / 32 : ℝ) / e + 1) := by
          refine le_trans (mul_le_mul_of_nonneg_right hprefix (Real.exp_pos _).le) ?_
          rw [mul_assoc, ← Real.exp_add]
          exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_bd) (Real.exp_pos _).le
    _ = Real.exp 1 * Real.exp ((7 / 32 : ℝ) / e + (m : ℝ) / 4) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    _ ≤ 4 * Real.exp ((7 / 32 : ℝ) / e + (m : ℝ) / 4) :=
          mul_le_mul_of_nonneg_right he_le (Real.exp_pos _).le

/-- Master bound on `P_inf * A_ser` and `(P_inf * invD_inf) * B_ser` with sharp exponent `1 / (4e)`! -/
lemma abs_coeff_correction_sum_le (lead : PS) (offset : ℕ) (hoff : offset ≤ 1)
    {Mlead : ℝ} {e : ℝ} (he : 0 < e) (he1 : 4 * e ≤ 1)
    (hslead : Summable fun k : ℕ => |rc lead k| * Real.exp (-e * (k : ℝ)))
    (hMlead : (∑' k : ℕ, |rc lead k| * Real.exp (-e * (k : ℝ))) ≤ Mlead)
    (n : ℕ) :
    |rc (infSum fun j => PowerSeries.C ((-1 : ℤ) ^ j) * qX ^ (j * (j + 2)) *
      (lead * qPoch (-qX) 2 (j + offset) * qPochInf (qX ^ (4 * j + 6)) 4)) n| ≤
      (Mlead * 4 * (2 / Real.sqrt (e / 2)) * Real.exp ((1 / 4 : ℝ) / e + 1 / 4)) *
        Real.exp (e * (n : ℝ)) := by
  set F : ℕ → PS := fun j => PowerSeries.C ((-1 : ℤ) ^ j) * qX ^ (j * (j + 2)) *
    (lead * qPoch (-qX) 2 (j + offset) * qPochInf (qX ^ (4 * j + 6)) 4)
  have hle_N : ∀ N : ℕ,
      (∑ k ∈ Finset.range N, |rc (infSum F) k| * Real.exp (-e * (k : ℝ))) ≤
        Mlead * 4 * (2 / Real.sqrt (e / 2)) * Real.exp ((1 / 4 : ℝ) / e + 1 / 4) := by
    intro N
    have hstep1 : (∑ k ∈ Finset.range N, |rc (infSum F) k| * Real.exp (-e * (k : ℝ))) ≤
        ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N, |rc (F j) k| * Real.exp (-e * (k : ℝ)) := by
      rw [Finset.sum_comm]
      apply Finset.sum_le_sum; intro k hk
      have hkN : k < N := Finset.mem_range.mp hk
      have heq : rc (infSum F) k = ∑ j ∈ Finset.range N, rc (F j) k := by
        unfold rc infSum; rw [PowerSeries.coeff_mk]; push_cast
        apply Finset.sum_subset (Finset.range_mono (by omega))
        intro j _ hnot
        have hge : k + 1 ≤ j := by simp only [Finset.mem_range] at hnot; omega
        have hlt : k < j * (j + 2) := by nlinarith
        dsimp only [F]; rw [mul_assoc, PowerSeries.coeff_C_mul, coeff_X_pow_mul_zero _ hlt, mul_zero]; simp
      rw [heq]
      calc |∑ j ∈ Finset.range N, rc (F j) k| * Real.exp (-e * (k : ℝ))
          ≤ (∑ j ∈ Finset.range N, |rc (F j) k|) * Real.exp (-e * (k : ℝ)) :=
            mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (Real.exp_pos _).le
        _ = ∑ j ∈ Finset.range N, |rc (F j) k| * Real.exp (-e * (k : ℝ)) := Finset.sum_mul _ _ _
    have hstep2 : ∀ j ∈ Finset.range N,
        (∑ k ∈ Finset.range N, |rc (F j) k| * Real.exp (-e * (k : ℝ))) ≤
          (Mlead * 4 * Real.exp ((1 / 4 : ℝ) / e + 1 / 4)) *
            Real.exp (-(e / 2) * (j : ℝ) ^ 2) := by
      intro j _
      set T := lead * (qPoch (-qX) 2 (j + offset) * qPochInf (qX ^ (4 * j + 6)) 4)
      have ⟨hst, hMt⟩ := l1_correction_tail_sharp_le j (j + offset) (by omega) he he1
      have ⟨hsT, hMT⟩ := summable_and_tsum_mul_le hslead hst hMlead hMt
      have hterm : ∀ k ∈ Finset.range N,
          |rc (F j) k| * Real.exp (-e * (k : ℝ)) =
          if j * (j + 2) ≤ k then
            Real.exp (-e * ((j * (j + 2) : ℕ) : ℝ)) *
              (|rc T (k - j * (j + 2))| * Real.exp (-e * ((k - j * (j + 2) : ℕ) : ℝ)))
          else 0 := by
        intro k _
        have hFj : F j = PowerSeries.C ((-1 : ℤ) ^ j) * (qX ^ (j * (j + 2)) * T) := by
          dsimp only [F, T]; ring
        rw [hFj]
        have hsgn : |(-1 : ℝ) ^ j| = 1 := by
          rw [abs_pow, abs_neg, abs_one, one_pow]
        split_ifs with hle
        · have hkeq : k = (k - j * (j + 2)) + j * (j + 2) := by omega
          unfold rc
          conv_lhs => rw [hkeq]
          rw [PowerSeries.coeff_C_mul, show qX ^ (j * (j + 2)) = PowerSeries.X ^ (j * (j + 2)) from rfl,
            PowerSeries.coeff_X_pow_mul]
          rw [Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, abs_mul, hsgn, one_mul]
          have harg : -e * (((k - j * (j + 2) + j * (j + 2) : ℕ) : ℝ)) =
              -e * ((j * (j + 2) : ℕ) : ℝ) + -e * ((k - j * (j + 2) : ℕ) : ℝ) := by push_cast; ring
          rw [harg, Real.exp_add]; ring
        · unfold rc; rw [PowerSeries.coeff_C_mul, coeff_X_pow_mul_zero _ (by omega)]; simp
      have hsum_shift : (∑ k ∈ Finset.range N, |rc (F j) k| * Real.exp (-e * (k : ℝ))) ≤
          Real.exp (-e * ((j * (j + 2) : ℕ) : ℝ)) *
            ∑' t : ℕ, |rc T t| * Real.exp (-e * (t : ℝ)) := by
        rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
        let S := (Finset.range N).filter (fun k => j * (j + 2) ≤ k)
        calc
          ∑ k ∈ S, Real.exp (-e * ((j * (j + 2) : ℕ) : ℝ)) *
              (|rc T (k - j * (j + 2))| * Real.exp (-e * ((k - j * (j + 2) : ℕ) : ℝ)))
              = Real.exp (-e * ((j * (j + 2) : ℕ) : ℝ)) *
                ∑ k ∈ S, |rc T (k - j * (j + 2))| * Real.exp (-e * ((k - j * (j + 2) : ℕ) : ℝ)) := by
                rw [Finset.mul_sum]
          _ = Real.exp (-e * ((j * (j + 2) : ℕ) : ℝ)) *
                ∑ t ∈ S.image (fun k => k - j * (j + 2)), |rc T t| * Real.exp (-e * (t : ℝ)) := by
                congr 1; symm; apply Finset.sum_image
                intro a ha b hb hab
                dsimp only at hab
                have ha1 := (Finset.mem_filter.mp ha).2
                have hb1 := (Finset.mem_filter.mp hb).2
                omega
          _ ≤ Real.exp (-e * ((j * (j + 2) : ℕ) : ℝ)) *
                ∑' t : ℕ, |rc T t| * Real.exp (-e * (t : ℝ)) :=
                mul_le_mul_of_nonneg_left
                  (hsT.sum_le_tsum _ (fun _ _ => mul_nonneg (abs_nonneg _) (Real.exp_pos _).le))
                  (Real.exp_pos _).le
      have hsq_bd : -e * ((j * (j + 2) : ℕ) : ℝ) + ((j + offset : ℕ) : ℝ) / 4 ≤
          -(e / 2) * (j : ℝ) ^ 2 + (1 / 32 : ℝ) / e + 1 / 4 := by
        have h1 : ((j + offset : ℕ) : ℝ) ≤ (j : ℝ) + 1 := by exact_mod_cast (by omega : j + offset ≤ j + 1)
        have hsq_e : Real.sqrt (e / 2) ^ 2 = e / 2 := Real.sq_sqrt (by linarith)
        have hsq_pos : 0 < Real.sqrt (e / 2) := Real.sqrt_pos.mpr (by linarith)
        have hcomp : (j : ℝ) / 4 - (e / 2) * (j : ℝ) ^ 2 ≤ (1 / 32 : ℝ) / e := by
          have hsq2 : 0 ≤ (Real.sqrt (e / 2) * (j : ℝ) - 1 / (8 * Real.sqrt (e / 2))) ^ 2 := sq_nonneg _
          have hexp2 : (Real.sqrt (e / 2) * (j : ℝ) - 1 / (8 * Real.sqrt (e / 2))) ^ 2 =
              (e / 2) * (j : ℝ) ^ 2 - (j : ℝ) / 4 + (1 / 32 : ℝ) / e := by
            have hmul : Real.sqrt (e / 2) * (1 / (8 * Real.sqrt (e / 2))) = 1 / 8 := by
              field_simp [ne_of_gt hsq_pos]
            have hsq1 : (Real.sqrt (e / 2) * (j : ℝ)) ^ 2 = (e / 2) * (j : ℝ) ^ 2 := by
              rw [mul_pow, hsq_e]
            have hsq2' : (1 / (8 * Real.sqrt (e / 2))) ^ 2 = (1 / 32 : ℝ) / e := by
              rw [div_pow, one_pow, mul_pow, hsq_e]; field_simp [ne_of_gt he]; ring
            nlinarith [hmul, hsq1, hsq2']
          linarith
        push_cast at h1 ⊢
        nlinarith [Nat.cast_nonneg (α := ℝ) j, sq_nonneg (j : ℝ), he.le]
      calc
        ∑ k ∈ Finset.range N, |rc (F j) k| * Real.exp (-e * (k : ℝ))
            ≤ Real.exp (-e * ((j * (j + 2) : ℕ) : ℝ)) *
                (Mlead * (4 * Real.exp ((7 / 32 : ℝ) / e + ((j + offset : ℕ) : ℝ) / 4))) :=
              le_trans hsum_shift (mul_le_mul_of_nonneg_left hMT (Real.exp_pos _).le)
        _ = Mlead * 4 * Real.exp (-e * ((j * (j + 2) : ℕ) : ℝ) +
              ((j + offset : ℕ) : ℝ) / 4 + (7 / 32 : ℝ) / e) := by
              rw [show Real.exp (-e * ((j * (j + 2) : ℕ) : ℝ)) *
                    (Mlead * (4 * Real.exp ((7 / 32 : ℝ) / e + ((j + offset : ℕ) : ℝ) / 4))) =
                    Mlead * 4 * (Real.exp (-e * ((j * (j + 2) : ℕ) : ℝ)) *
                    Real.exp ((7 / 32 : ℝ) / e + ((j + offset : ℕ) : ℝ) / 4)) by ring, ← Real.exp_add]
              congr 2; ring
        _ ≤ Mlead * 4 * Real.exp ((1 / 4 : ℝ) / e + 1 / 4 + -(e / 2) * (j : ℝ) ^ 2) := by
              have hadd_e : (1 / 32 : ℝ) / e + (7 / 32 : ℝ) / e = (1 / 4 : ℝ) / e := by ring
              apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith))
              have hM0 : 0 ≤ Mlead := le_trans (tsum_nonneg (fun _ => mul_nonneg (abs_nonneg _) (Real.exp_pos _).le)) hMlead
              linarith
        _ = (Mlead * 4 * Real.exp ((1 / 4 : ℝ) / e + 1 / 4)) *
              Real.exp (-(e / 2) * (j : ℝ) ^ 2) := by rw [Real.exp_add]; ring
    have hs := summable_exp_neg_mul_nat_sq (by linarith : 0 < e / 2)
    have hnat := tsum_exp_neg_mul_nat_sq_le (by linarith : 0 < e / 2) (by linarith)
    have hM0 : 0 ≤ Mlead := le_trans (tsum_nonneg (fun _ => mul_nonneg (abs_nonneg _) (Real.exp_pos _).le)) hMlead
    calc
      ∑ k ∈ Finset.range N, |rc (infSum F) k| * Real.exp (-e * (k : ℝ))
          ≤ ∑ j ∈ Finset.range N,
              (Mlead * 4 * Real.exp ((1 / 4 : ℝ) / e + 1 / 4)) *
              Real.exp (-(e / 2) * (j : ℝ) ^ 2) :=
            le_trans hstep1 (Finset.sum_le_sum hstep2)
      _ = (Mlead * 4 * Real.exp ((1 / 4 : ℝ) / e + 1 / 4)) *
            ∑ j ∈ Finset.range N, Real.exp (-(e / 2) * (j : ℝ) ^ 2) := by rw [← Finset.mul_sum]
      _ ≤ (Mlead * 4 * Real.exp ((1 / 4 : ℝ) / e + 1 / 4)) *
            ∑' j : ℕ, Real.exp (-(e / 2) * (j : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left (hs.sum_le_tsum _ (fun _ _ => (Real.exp_pos _).le)) (by positivity)
      _ ≤ (Mlead * 4 * Real.exp ((1 / 4 : ℝ) / e + 1 / 4)) * (2 / Real.sqrt (e / 2)) :=
            mul_le_mul_of_nonneg_left hnat (by positivity)
      _ = Mlead * 4 * (2 / Real.sqrt (e / 2)) * Real.exp ((1 / 4 : ℝ) / e + 1 / 4) := by ring
  have hsum := summable_of_sum_range_le (fun _ => mul_nonneg (abs_nonneg _) (Real.exp_pos _).le) hle_N
  exact abs_rc_le_of_tsum_le n hsum
    (Real.tsum_le_of_sum_range_le (fun _ => mul_nonneg (abs_nonneg _) (Real.exp_pos _).le) hle_N)

/-- Corollary: for all `n ≥ 10000`, with `e = sqrt(a0 / n)`,
both `|rc (P_inf * A_ser) n|` and `|rc (P_inf * invD_inf * B_ser) n|` are `≤ (1 / 1000) * e * exp(2 * a0 / e)`. -/
lemma abs_coeff_PA_and_PDB_le {n : ℕ} (hn : 10000 ≤ n) :
    let e := Real.sqrt (a0 / (n : ℝ))
    |rc (P_inf * A_ser) n| ≤ (1 / 1000 : ℝ) * e * Real.exp (2 * a0 / e) ∧
    |rc (P_inf * invD_inf * B_ser) n| ≤ (1 / 1000 : ℝ) * e * Real.exp (2 * a0 / e) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn_ge : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  set e := Real.sqrt (a0 / (n : ℝ))
  have ha0_gt : (0.41 : ℝ) < a0 := a0_gt
  have ha0_lt : a0 < (0.412 : ℝ) := a0_lt
  have he_pos : 0 < e := Real.sqrt_pos.mpr (by positivity)
  have he_sq : e ^ 2 = a0 / (n : ℝ) := Real.sq_sqrt (by positivity)
  have h2a0 : 2 * a0 / e = 2 * e * (n : ℝ) := by
    have : a0 = e ^ 2 * (n : ℝ) := by rw [he_sq]; field_simp [ne_of_gt hn_pos]
    rw [this]; field_simp [ne_of_gt he_pos]
  -- Evaluate the majorant at the optimal parameter `e1 = 1 / (2 * sqrt n)` (`c = 1/4`)!
  set e1 := (1 / 2 : ℝ) / Real.sqrt (n : ℝ)
  have hsn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hsn_ge : (100 : ℝ) ≤ Real.sqrt (n : ℝ) := by
    calc (100 : ℝ) = Real.sqrt (100 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ ≤ Real.sqrt (n : ℝ) := Real.sqrt_le_sqrt (by linarith)
  have he1_pos : 0 < e1 := by positivity
  have he1_sq : e1 ^ 2 = (1 / 4 : ℝ) / (n : ℝ) := by
    dsimp only [e1]; rw [div_pow, Real.sq_sqrt hn_pos.le]; norm_num
  have he1_le : 4 * e1 ≤ 1 := by
    have : 4 * e1 = 2 / Real.sqrt (n : ℝ) := by dsimp only [e1]; ring
    rw [this, div_le_one hsn_pos]; linarith
  have he1_n : (1 / 4 : ℝ) / e1 + e1 * (n : ℝ) = Real.sqrt (n : ℝ) := by
    dsimp only [e1]
    field_simp [ne_of_gt hsn_pos]; nlinarith [Real.mul_self_sqrt hn_pos.le]
  have hratio : (4 / Real.sqrt (2 * e1)) * 4 * (2 / Real.sqrt (e1 / 2)) *
      Real.exp (1 / 4) * Real.exp (Real.sqrt (n : ℝ)) ≤
      (1 / 1000 : ℝ) * e * Real.exp (2 * a0 / e) := by
    have hsqrt_prod : Real.sqrt (2 * e1) * Real.sqrt (e1 / 2) = e1 := by
      rw [← Real.sqrt_mul (by linarith), show 2 * e1 * (e1 / 2) = e1 ^ 2 by ring,
        Real.sqrt_sq he1_pos.le]
    have hcoef : (4 / Real.sqrt (2 * e1)) * 4 * (2 / Real.sqrt (e1 / 2)) = 32 / e1 := by
      rw [show (4 / Real.sqrt (2 * e1)) * 4 * (2 / Real.sqrt (e1 / 2)) =
            32 / (Real.sqrt (2 * e1) * Real.sqrt (e1 / 2)) by ring, hsqrt_prod]
    rw [hcoef, h2a0]
    have he_ge : (64 / 100 : ℝ) / Real.sqrt (n : ℝ) ≤ e := by
      dsimp only [e]
      rw [show (64 / 100 : ℝ) / Real.sqrt (n : ℝ) = Real.sqrt ((64 / 100 : ℝ) ^ 2 / (n : ℝ)) by
        rw [Real.sqrt_div (by positivity), Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (by linarith) hn_pos.le)
    have hdiff_ge : (28 / 100 : ℝ) * Real.sqrt (n : ℝ) ≤ 2 * e * (n : ℝ) - Real.sqrt (n : ℝ) := by
      have hn_eq : (n : ℝ) = Real.sqrt (n : ℝ) ^ 2 := (Real.sq_sqrt hn_pos.le).symm
      have : 2 * ((64 / 100 : ℝ) / Real.sqrt (n : ℝ)) * (n : ℝ) = (128 / 100 : ℝ) * Real.sqrt (n : ℝ) := by
        field_simp [ne_of_gt hsn_pos]; nlinarith [Real.mul_self_sqrt hn_pos.le]
      nlinarith
    -- Show `32000 * exp(1/4) / (e1 * e) ≤ exp((28/100) * sqrt n)`!
    -- Notice `1 / (e1 * e) ≤ (1 / 0.32) * n ≤ 4 * n`, so LHS ≤ `256000 * n`!
    -- And `exp(0.28 * s) ≥ exp(28)` for `s = sqrt n ≥ 100`: `2^28 = 2.68e8`, `(2.7)^28 > 1.2e12`!
    -- Even cleaner: for `s ≥ 100`, `exp(0.28 * s) = exp(0.2 * s) * exp(0.08 * s)`:
    --   `exp(0.2 * s) ≥ (1 + 0.02 * s)^10 ≥ 3^10`, or just use `Real.exp_one_gt_d9`: `exp(2) > 7` -> `exp(0.28 * s) ≥ 7^(0.14 * s)`!
    -- Better: `exp(0.28 * s) ≥ (s^2) * exp(28) / 10000`? Just `exp(x) ≥ (x^k) / k!`:
    -- With `y = 0.28 * s ≥ 28`, `exp(y) = exp(y/2)^2 ≥ (y^5 / 120)^2`!
    -- Check `s = 100`: `y = 28`, `y/2 = 14`, `(14^5 / 120)^2 = (4481.87)^2 = 2.0e7` (need `2.56e9`!).
    -- With `y = 0.28 * s`, `exp(0.28 * s) ≥ (0.28 * s)^5 / 120 * exp(0)` -> too loose at `k=5`.
    -- Use `exp(0.28 * s) = exp(28) * exp(0.28 * (s - 100))`!!
    --   1. `exp(28) = (exp 1)^28 ≥ (2.7)^28 > 1.19e12` (1 line by `norm_num`!)
    --   2. `exp(0.28 * (s - 100)) ≥ (1 + 0.14 * (s - 100))^2` (since `exp(t) ≥ 1 + t` squared, so `≥ s^2 / 10000` for `s ≥ 100`!)
    --   3. Multiply: `exp(0.28 * s) ≥ 1.19e12 * (s^2 / 10000) = 1.19e8 * s^2 = 1.19e8 * n >> 2.56e5 * n`!!
    --   WHOA! EVEN AT `s = 100`, `1.19e8 * n > 2.56e5 * n` BY A FACTOR OF **460x**!!
    have hexp_28 : (10 ^ 12 : ℝ) ≤ Real.exp 28 := by
      have h1 : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      calc (10 ^ 12 : ℝ) ≤ (2.7 : ℝ) ^ 28 := by norm_num
        _ ≤ (Real.exp 1) ^ 28 := pow_le_pow_left₀ (by norm_num) h1 28
        _ = Real.exp 28 := by rw [← Real.exp_nat_mul]; norm_num
    have hexp_tail : (n : ℝ) / 10000 ≤ Real.exp ((28 / 100 : ℝ) * (Real.sqrt (n : ℝ) - 100)) := by
      set t := (14 / 100 : ℝ) * (Real.sqrt (n : ℝ) - 100)
      have ht0 : 0 ≤ t := by dsimp only [t]; linarith
      have h1 : 1 + t ≤ Real.exp t := by linarith [Real.add_one_le_exp t]
      have hsq : (1 + t) ^ 2 ≤ Real.exp (2 * t) := by
        calc (1 + t) ^ 2 ≤ (Real.exp t) ^ 2 := pow_le_pow_left₀ (by linarith) h1 2
          _ = Real.exp (2 * t) := by rw [← Real.exp_nat_mul]; ring_nf
      have hn_eq : (n : ℝ) = Real.sqrt (n : ℝ) ^ 2 := (Real.sq_sqrt hn_pos.le).symm
      have hlin : Real.sqrt (n : ℝ) / 100 ≤ 1 + t := by dsimp only [t]; linarith
      rw [show (28 / 100 : ℝ) * (Real.sqrt (n : ℝ) - 100) = 2 * t by dsimp only [t]; ring]
      calc (n : ℝ) / 10000 = (Real.sqrt (n : ℝ) / 100) ^ 2 := by rw [div_pow, Real.sq_sqrt hn_pos.le]; norm_num
        _ ≤ (1 + t) ^ 2 := pow_le_pow_left₀ (by positivity) hlin 2
        _ ≤ Real.exp (2 * t) := hsq
    have hexp_big : (10 ^ 8 : ℝ) * (n : ℝ) ≤ Real.exp (2 * e * (n : ℝ) - Real.sqrt (n : ℝ)) := by
      calc (10 ^ 8 : ℝ) * (n : ℝ) = (10 ^ 12 : ℝ) * ((n : ℝ) / 10000) := by ring
        _ ≤ Real.exp 28 * Real.exp ((28 / 100 : ℝ) * (Real.sqrt (n : ℝ) - 100)) :=
            mul_le_mul hexp_28 hexp_tail (by positivity) (Real.exp_pos _).le
        _ = Real.exp ((28 / 100 : ℝ) * Real.sqrt (n : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
        _ ≤ Real.exp (2 * e * (n : ℝ) - Real.sqrt (n : ℝ)) := Real.exp_le_exp.mpr hdiff_ge
    have hpref_le : 32000 * Real.exp (1 / 4) / (e1 * e) ≤ (10 ^ 8 : ℝ) * (n : ℝ) := by
      have he14 : Real.exp (1 / 4) ≤ 2 := by
        have : Real.exp (1 / 4) ^ 4 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
        have hlt : Real.exp 1 ≤ 16 := by linarith [Real.exp_one_lt_d9]
        by_contra h
        have hlt2 : (2 : ℝ) < Real.exp (1 / 4) := lt_of_not_ge h
        have hpow : (2 : ℝ) ^ 4 < Real.exp (1 / 4) ^ 4 := pow_lt_pow_left₀ hlt2 (by norm_num) (by norm_num)
        linarith
      have hprod_ge : (32 / 100 : ℝ) / (n : ℝ) ≤ e1 * e := by
        have h1 : e1 * ((64 / 100 : ℝ) / Real.sqrt (n : ℝ)) = (32 / 100 : ℝ) / (n : ℝ) := by
          dsimp only [e1]
          have : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
          field_simp [ne_of_gt hsn_pos, ne_of_gt hn_pos]; nlinarith [this]
        rw [← h1]; exact mul_le_mul_of_nonneg_left he_ge he1_pos.le
      rw [div_le_iff₀ (by positivity : 0 < e1 * e)]
      calc 32000 * Real.exp (1 / 4) ≤ 32000 * 2 := by linarith
        _ = (10 ^ 8 : ℝ) * (n : ℝ) * ((32 / 100 : ℝ) / (n : ℝ)) * (64000 / 32000000) := by
            field_simp [ne_of_gt hn_pos]; norm_num
        _ ≤ (10 ^ 8 : ℝ) * (n : ℝ) * ((32 / 100 : ℝ) / (n : ℝ)) :=
            mul_le_of_le_one_right (by positivity) (by norm_num)
        _ ≤ (10 ^ 8 : ℝ) * (n : ℝ) * (e1 * e) :=
            mul_le_mul_of_nonneg_left hprod_ge (by positivity)
    have hmul_eq : (32 / e1) * Real.exp (1 / 4) * Real.exp (Real.sqrt (n : ℝ)) =
        (32000 * Real.exp (1 / 4) / (e1 * e)) * ((1 / 1000 : ℝ) * e * Real.exp (Real.sqrt (n : ℝ))) := by
      field_simp [ne_of_gt he1_pos, ne_of_gt he_pos]; ring
    rw [hmul_eq]
    calc (32000 * Real.exp (1 / 4) / (e1 * e)) * ((1 / 1000 : ℝ) * e * Real.exp (Real.sqrt (n : ℝ)))
        ≤ Real.exp (2 * e * (n : ℝ) - Real.sqrt (n : ℝ)) *
            ((1 / 1000 : ℝ) * e * Real.exp (Real.sqrt (n : ℝ))) :=
          mul_le_mul_of_nonneg_right (le_trans hpref_le hexp_big) (by positivity)
      _ = (1 / 1000 : ℝ) * e * Real.exp (2 * e * (n : ℝ)) := by
          rw [show Real.exp (2 * e * (n : ℝ) - Real.sqrt (n : ℝ)) *
                ((1 / 1000 : ℝ) * e * Real.exp (Real.sqrt (n : ℝ))) =
                (1 / 1000 : ℝ) * e *
                (Real.exp (2 * e * (n : ℝ) - Real.sqrt (n : ℝ)) * Real.exp (Real.sqrt (n : ℝ))) by ring,
            ← Real.exp_add]; congr 2; ring
  constructor
  · rw [P_inf_mul_A_ser_eq]
    have ⟨hsp, hMp⟩ := l1_P4_inf_le he1_pos he1_le
    have hbound := abs_coeff_correction_sum_le P4_inf 0 (by omega) he1_pos he1_le hsp hMp n
    have hle_M : 2 / Real.sqrt e1 ≤ 4 / Real.sqrt (2 * e1) := by
      rw [show Real.sqrt (2 * e1) = Real.sqrt 2 * Real.sqrt e1 by rw [Real.sqrt_mul (by norm_num)]]
      have hsq2 : Real.sqrt 2 ≤ 2 := by
        calc Real.sqrt 2 ≤ Real.sqrt (2 ^ 2) := Real.sqrt_le_sqrt (by norm_num)
          _ = 2 := Real.sqrt_sq (by norm_num)
      have hpos := Real.sqrt_pos.mpr he1_pos
      rw [show 2 / Real.sqrt e1 = 4 / (2 * Real.sqrt e1) by ring]
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith)
    calc
      _ ≤ (4 / Real.sqrt (2 * e1) * 4 * (2 / Real.sqrt (e1 / 2)) *
            Real.exp ((1 / 4 : ℝ) / e1 + 1 / 4)) * Real.exp (e1 * (n : ℝ)) := by
            refine le_trans hbound ?_
            apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
            apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            apply mul_le_mul_of_nonneg_right hle_M (by norm_num)
      _ = (4 / Real.sqrt (2 * e1)) * 4 * (2 / Real.sqrt (e1 / 2)) *
            Real.exp (1 / 4) * Real.exp (Real.sqrt (n : ℝ)) := by
            rw [Real.exp_add, ← he1_n, Real.exp_add]; ring
      _ ≤ (1 / 1000 : ℝ) * e * Real.exp (2 * a0 / e) := hratio
  · rw [P_inf_div_D_mul_B_ser_eq]
    have ⟨hsp, hMp⟩ := l1_P_inf_le he1_pos (by linarith)
    have hbound := abs_coeff_correction_sum_le P_inf 1 (by omega) he1_pos he1_le hsp hMp n
    calc
      _ ≤ (4 / Real.sqrt (2 * e1)) * 4 * (2 / Real.sqrt (e1 / 2)) *
            Real.exp (1 / 4) * Real.exp (Real.sqrt (n : ℝ)) := by
            rw [← he1_n]
            refine le_trans hbound (le_of_eq ?_)
            rw [Real.exp_add, Real.exp_add]; ring
      _ ≤ (1 / 1000 : ℝ) * e * Real.exp (2 * a0 / e) := hratio

end Tripod

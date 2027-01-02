import Tripod.EvenLocalPsi

open Complex Real Filter MeasureTheory Topology

noncomputable section

namespace Tripod

/-!  `R_eval` bounds (circle bound, `S1 + S2` central bounds) -/

lemma R_eval_circle_le {e : ℝ} (he : 0 < e) (he_hi : e ≤ 0.00642) (θ : ℝ) :
    ‖R_eval ⟨e, θ⟩‖ ≤ 3 / (e * Real.sqrt e) := by
  have hden_pos : 0 < 1 - Real.exp (-e) := by
    have := Real.exp_lt_one_iff.mpr (by linarith : -e < 0); linarith
  have hs_real : Summable (fun j : ℕ => Real.exp (-e * (j : ℝ) ^ 2) / (1 - Real.exp (-e))) :=
    (summable_exp_neg_mul_nat_sq he).div_const _
  have hbd : ∀ j : ℕ,
      ‖(-1 : ℂ) ^ j * Complex.exp (-(⟨e, θ⟩ : ℂ) * ((j * (j + 2) : ℕ) : ℂ)) /
        (1 + Complex.exp (-(⟨e, θ⟩ : ℂ) * ((2 * j + 1 : ℕ) : ℂ)))‖ ≤
      Real.exp (-e * (j : ℝ) ^ 2) / (1 - Real.exp (-e)) := by
    intro j
    rw [norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_cexp_neg_mul_nat]
    have hnum : Real.exp (-e * ((j * (j + 2) : ℕ) : ℝ)) ≤ Real.exp (-e * (j : ℝ) ^ 2) := by
      apply Real.exp_le_exp.mpr; push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) j]
    have hden : 1 - Real.exp (-e) ≤ ‖1 + Complex.exp (-(⟨e, θ⟩ : ℂ) * ((2 * j + 1 : ℕ) : ℂ))‖ := by
      have h1 := norm_sub_norm_le (1 : ℂ) (-Complex.exp (-(⟨e, θ⟩ : ℂ) * ((2 * j + 1 : ℕ) : ℂ)))
      rw [sub_neg_eq_add, norm_one, norm_neg, norm_cexp_neg_mul_nat] at h1
      have hle : Real.exp (-e * ((2 * j + 1 : ℕ) : ℝ)) ≤ Real.exp (-e) := by
        apply Real.exp_le_exp.mpr; push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) j]
      dsimp only at h1; linarith
    exact div_le_div₀ (Real.exp_pos _).le hnum hden_pos hden
  have hsum_le : ∑' j : ℕ, Real.exp (-e * (j : ℝ) ^ 2) / (1 - Real.exp (-e)) ≤
      (1 + Real.sqrt (Real.pi / e) / 2) / (e / 2) := by
    rw [tsum_div_const]
    have hnum := tsum_exp_neg_mul_sq_nat_le he
    have hden : e / 2 ≤ 1 - Real.exp (-e) := by
      have hle : Real.exp (-e) ≤ 1 / (1 + e) := by
        rw [Real.exp_neg, one_div]
        exact inv_anti₀ (by linarith) (by linarith [Real.add_one_le_exp e])
      have hdiff : 1 - 1 / (1 + e) = e / (1 + e) := by
        field_simp [show 1 + e ≠ 0 by linarith]; ring
      have : e / 2 ≤ e / (1 + e) := by rw [div_le_div_iff₀ (by norm_num) (by linarith)]; nlinarith
      linarith
    exact div_le_div₀ (by positivity) hnum (by linarith) hden
  calc ‖R_eval ⟨e, θ⟩‖
      ≤ ∑' j : ℕ, ‖(-1 : ℂ) ^ j * Complex.exp (-(⟨e, θ⟩ : ℂ) * ((j * (j + 2) : ℕ) : ℂ)) /
          (1 + Complex.exp (-(⟨e, θ⟩ : ℂ) * ((2 * j + 1 : ℕ) : ℂ)))‖ :=
        norm_tsum_le_tsum_norm (hs_real.of_nonneg_of_le (fun _ => norm_nonneg _) hbd)
    _ ≤ ∑' j : ℕ, Real.exp (-e * (j : ℝ) ^ 2) / (1 - Real.exp (-e)) :=
        (hs_real.of_nonneg_of_le (fun _ => norm_nonneg _) hbd).tsum_le_tsum hbd hs_real
    _ ≤ (1 + Real.sqrt (Real.pi / e) / 2) / (e / 2) := hsum_le
    _ ≤ 3 / (e * Real.sqrt e) := by
        have hsn_pos : 0 < Real.sqrt e := Real.sqrt_pos.mpr he
        have hsn_le : Real.sqrt e ≤ 1 / 10 := by nlinarith [Real.sq_sqrt he.le]
        have hpi : Real.sqrt Real.pi ≤ 2 := by nlinarith [Real.pi_lt_four, Real.sq_sqrt Real.pi_pos.le, Real.sqrt_nonneg Real.pi]
        rw [Real.sqrt_div Real.pi_pos.le]
        rw [show (1 + Real.sqrt Real.pi / Real.sqrt e / 2) / (e / 2) =
            (2 * Real.sqrt e + Real.sqrt Real.pi) / (e * Real.sqrt e) by
          field_simp [ne_of_gt he, ne_of_gt hsn_pos]]
        exact div_le_div_of_nonneg_right (by linarith) (by positivity)

private lemma alt_tsum_norm_le_bv {h : ℕ → ℂ} (_hlim : Tendsto h atTop (nhds 0))
    (hs_h : Summable (fun j => (-1 : ℂ) ^ j * h j))
    (hs_diff : Summable (fun j => ‖h j - h (j + 1)‖)) :
    ‖∑' j : ℕ, (-1 : ℂ) ^ j * h j‖ ≤ (1 / 2 : ℝ) * (‖h 0‖ + ∑' j : ℕ, ‖h j - h (j + 1)‖) := by
  have h2 : 2 * (∑' j : ℕ, (-1 : ℂ) ^ j * h j) =
      h 0 + ∑' j : ℕ, (-1 : ℂ) ^ (j + 1) * (h (j + 1) - h j) := by
    have hshift : ∑' j : ℕ, (-1 : ℂ) ^ j * h j = h 0 + ∑' j : ℕ, (-1 : ℂ) ^ (j + 1) * h (j + 1) :=
      hs_h.tsum_eq_zero_add.trans (by simp)
    have hneg_s : ∑' j : ℕ, (-1 : ℂ) ^ j * h j = ∑' j : ℕ, -((-1 : ℂ) ^ (j + 1) * h j) := by
      apply tsum_congr; intro j; rw [pow_succ]; ring
    have hs1 : Summable (fun j : ℕ => (-1 : ℂ) ^ (j + 1) * h (j + 1)) :=
      hs_h.comp_injective Nat.succ_injective
    have hs2 : Summable (fun j : ℕ => -((-1 : ℂ) ^ (j + 1) * h j)) := by
      refine hs_h.congr fun j => ?_; rw [pow_succ]; ring
    calc 2 * (∑' j : ℕ, (-1 : ℂ) ^ j * h j)
        = (∑' j : ℕ, (-1 : ℂ) ^ j * h j) + (∑' j : ℕ, (-1 : ℂ) ^ j * h j) := by ring
      _ = (h 0 + ∑' j : ℕ, (-1 : ℂ) ^ (j + 1) * h (j + 1)) +
          ∑' j : ℕ, -((-1 : ℂ) ^ (j + 1) * h j) := by exact congrArg₂ (· + ·) hshift hneg_s
      _ = h 0 + ∑' j : ℕ, ((-1 : ℂ) ^ (j + 1) * h (j + 1) + -((-1 : ℂ) ^ (j + 1) * h j)) := by
          rw [add_assoc, ← hs1.tsum_add hs2]
      _ = h 0 + ∑' j : ℕ, (-1 : ℂ) ^ (j + 1) * (h (j + 1) - h j) := by
          congr 1; apply tsum_congr; intro j; ring
  have hnorm2 : 2 * ‖∑' j : ℕ, (-1 : ℂ) ^ j * h j‖ ≤ ‖h 0‖ + ∑' j : ℕ, ‖h j - h (j + 1)‖ := by
    have h1 := congrArg norm h2
    rw [norm_mul, Complex.norm_ofNat] at h1
    rw [h1]
    refine le_trans (norm_add_le _ _) ?_
    gcongr
    have hsd : Summable (fun j : ℕ => (-1 : ℂ) ^ (j + 1) * (h (j + 1) - h j)) :=
      Summable.of_norm_bounded hs_diff fun j => by
        rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_sub_rev]
    calc ‖∑' j : ℕ, (-1 : ℂ) ^ (j + 1) * (h (j + 1) - h j)‖
        ≤ ∑' j : ℕ, ‖(-1 : ℂ) ^ (j + 1) * (h (j + 1) - h j)‖ := norm_tsum_le_tsum_norm hsd.norm
      _ = ∑' j : ℕ, ‖h j - h (j + 1)‖ := by
          apply tsum_congr; intro j
          rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_sub_rev]
  linarith

private lemma R_eval_S1_approx {e θ : ℝ} (he : 0 < e) (he_hi : e ≤ 0.00642) (hθ : |θ| ≤ e) :
    let z : ℂ := ⟨e, θ⟩
    ‖(1 / 2 : ℂ) * (∑' j : ℕ, (-1 : ℂ) ^ j * Complex.exp (-z * ((j * (j + 2) : ℕ) : ℂ))) - (1 / 4 : ℂ)‖ ≤
      5 / 1000 := by
  dsimp only
  set z : ℂ := ⟨e, θ⟩
  have hz0 : z ≠ 0 := fun h => by have := congrArg Complex.re h; simp [z] at this; linarith
  have hs_j : Summable (fun j : ℕ => (-1 : ℂ) ^ j * Complex.exp (-z * ((j * (j + 2) : ℕ) : ℂ))) := by
    refine Summable.of_norm_bounded (summable_exp_neg_mul_nat_sq he) ?_
    intro j; rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_cexp_neg_mul_nat]
    apply Real.exp_le_exp.mpr; push_cast; dsimp only [z]; nlinarith [Nat.cast_nonneg (α := ℝ) j]
  have htheta4 : 2 * (∑' j : ℕ, (-1 : ℂ) ^ j * Complex.exp (-z * ((j * (j + 2) : ℕ) : ℂ))) =
      Complex.exp z * (1 - ∑' m : ℤ, (-1 : ℂ) ^ m * Complex.exp (-z * (m : ℂ) ^ 2)) := by
    have hsm : Summable (fun m : ℕ => (-1 : ℂ) ^ m * Complex.exp (-z * (m : ℂ) ^ 2)) := by
      refine Summable.of_norm_bounded (summable_exp_neg_mul_nat_sq he) ?_
      intro m; rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Complex.norm_exp]
      apply Real.exp_le_exp.mpr
      have : (-z * (m : ℂ) ^ 2).re = -e * (m : ℝ) ^ 2 := by
        rw [show -z * (m : ℂ) ^ 2 = -z * (((m : ℝ) ^ 2 : ℝ) : ℂ) by push_cast; ring,
          Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]; simp [z]
      rw [this]
    have hp : Summable (fun m : ℕ => (-1 : ℂ) ^ (m : ℤ) * Complex.exp (-z * ((m : ℤ) : ℂ) ^ 2)) := by
      simpa using hsm
    have hn : Summable (fun m : ℕ => (-1 : ℂ) ^ (-((m : ℤ) + 1)) * Complex.exp (-z * ((-((m : ℤ) + 1) : ℤ) : ℂ) ^ 2)) := by
      refine (hsm.comp_injective Nat.succ_injective).congr fun m => ?_
      have h1 : (-1 : ℂ) ^ (m + 1) = (-1 : ℂ) ^ (-((m : ℤ) + 1)) := by
        rw [show (-((m : ℤ) + 1)) = -((m + 1 : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast]
        rcases Nat.even_or_odd (m + 1) with hev | hod
        · rw [hev.neg_one_pow]; simp
        · rw [hod.neg_one_pow]; simp
      have h2 : ((m + 1 : ℕ) : ℂ) ^ 2 = ((-((m : ℤ) + 1) : ℤ) : ℂ) ^ 2 := by push_cast; ring
      show (-1 : ℂ) ^ (m + 1) * Complex.exp (-z * ((m + 1 : ℕ) : ℂ) ^ 2) = _
      rw [h1, h2]
    have hsplit : ∑' m : ℤ, (-1 : ℂ) ^ m * Complex.exp (-z * (m : ℂ) ^ 2) =
        1 + 2 * ∑' j : ℕ, (-1 : ℂ) ^ (j + 1) * Complex.exp (-z * ((j + 1 : ℕ) : ℂ) ^ 2) := by
      rw [tsum_of_nat_of_neg_add_one (f := fun m : ℤ => (-1 : ℂ) ^ m * Complex.exp (-z * (m : ℂ) ^ 2)) hp hn]
      have h1 : ∑' m : ℕ, (-1 : ℂ) ^ (m : ℤ) * Complex.exp (-z * ((m : ℤ) : ℂ) ^ 2) =
          1 + ∑' j : ℕ, (-1 : ℂ) ^ (j + 1) * Complex.exp (-z * ((j + 1 : ℕ) : ℂ) ^ 2) := by
        have := hp.tsum_eq_zero_add
        simp only [CharP.cast_eq_zero, zpow_zero, one_mul] at this
        have h0 : Complex.exp (-z * ((0 : ℤ) : ℂ) ^ 2) = 1 := by simp
        rw [this, h0]
        congr 1
      have h2 : ∑' m : ℕ, (-1 : ℂ) ^ (-((m : ℤ) + 1)) * Complex.exp (-z * ((-((m : ℤ) + 1) : ℤ) : ℂ) ^ 2) =
          ∑' j : ℕ, (-1 : ℂ) ^ (j + 1) * Complex.exp (-z * ((j + 1 : ℕ) : ℂ) ^ 2) := by
        apply tsum_congr; intro j
        have h1' : (-1 : ℂ) ^ (-((j : ℤ) + 1)) = (-1 : ℂ) ^ (j + 1) := by
          rw [show (-((j : ℤ) + 1)) = -((j + 1 : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast]
          rcases Nat.even_or_odd (j + 1) with hev | hod
          · rw [hev.neg_one_pow]; simp
          · rw [hod.neg_one_pow]; simp
        rw [h1']; congr 2; congr 1; push_cast; ring
      rw [h1, h2]; ring
    rw [hsplit]
    have hshift : Complex.exp z * (-(∑' j : ℕ, (-1 : ℂ) ^ (j + 1) * Complex.exp (-z * ((j + 1 : ℕ) : ℂ) ^ 2))) =
        ∑' j : ℕ, (-1 : ℂ) ^ j * Complex.exp (-z * ((j * (j + 2) : ℕ) : ℂ)) := by
      rw [← tsum_neg, ← tsum_mul_left]; apply tsum_congr; intro j
      rw [pow_succ, show -((-1 : ℂ) ^ j * -1 * Complex.exp (-z * ((j + 1 : ℕ) : ℂ) ^ 2)) =
          (-1 : ℂ) ^ j * Complex.exp (-z * ((j + 1 : ℕ) : ℂ) ^ 2) by ring,
        ← mul_assoc, mul_comm (Complex.exp z), mul_assoc, ← Complex.exp_add]
      congr 2; push_cast; ring
    linear_combination -2 * hshift
  have hS1_eq : (1 / 2 : ℂ) * (∑' j : ℕ, (-1 : ℂ) ^ j * Complex.exp (-z * ((j * (j + 2) : ℕ) : ℂ))) =
      (1 / 4 : ℂ) * Complex.exp z * (1 - ∑' m : ℤ, (-1 : ℂ) ^ m * Complex.exp (-z * (m : ℂ) ^ 2)) := by
    linear_combination (1 / 4 : ℂ) * htheta4
  rw [hS1_eq]
  -- Bound `∑' m : ℤ, (-1)^m * exp(-z * m^2)` using `Complex.tsum_exp_neg_quadratic`!
  have hth4_bd : ‖∑' m : ℤ, (-1 : ℂ) ^ m * Complex.exp (-z * (m : ℂ) ^ 2)‖ ≤ 1 / 2000 := by
    set a : ℂ := z / Real.pi
    have ha : 0 < a.re := by dsimp only [a]; rw [Complex.div_ofReal_re]; exact div_pos he Real.pi_pos
    have hq := Complex.tsum_exp_neg_quadratic ha (Complex.I / 2)
    have hlhs : (∑' m : ℤ, Complex.exp (-(Real.pi : ℂ) * a * (m : ℂ) ^ 2 + 2 * Real.pi * (Complex.I / 2) * (m : ℂ))) =
        ∑' m : ℤ, (-1 : ℂ) ^ m * Complex.exp (-z * (m : ℂ) ^ 2) := by
      apply tsum_congr; intro m
      rw [Complex.exp_add, mul_comm]
      have harg1 : -(Real.pi : ℂ) * a * (m : ℂ) ^ 2 = -z * (m : ℂ) ^ 2 := by
        dsimp only [a]; field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
      have harg2 : 2 * (Real.pi : ℂ) * (Complex.I / 2) * (m : ℂ) = (m : ℤ) * (Real.pi * Complex.I) := by
        ring
      rw [harg1, harg2, Complex.exp_int_mul, Complex.exp_pi_mul_I]
    rw [hlhs] at hq
    rw [hq, norm_mul]
    have hpref : ‖1 / a ^ (1 / 2 : ℂ)‖ ≤ Real.sqrt (Real.pi / e) := by
      have ha0 : a ≠ 0 := fun h => by rw [h] at ha; simp at ha
      have hcpow : ‖a ^ (1 / 2 : ℂ)‖ = ‖a‖ ^ (1 / 2 : ℝ) := by
        rw [Complex.cpow_def_of_ne_zero ha0, Complex.norm_exp]
        rw [show (Complex.log a * (1 / 2 : ℂ)).re = Real.log ‖a‖ * (1 / 2) by
          rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.log_re]; ring]
        rw [Real.rpow_def_of_pos (norm_pos_iff.mpr ha0)]
      rw [one_div, norm_inv, hcpow]
      have hna : e / Real.pi ≤ ‖a‖ := by
        have := Complex.re_le_norm a
        have hre : a.re = e / Real.pi := by dsimp only [a]; rw [Complex.div_ofReal_re]
        linarith
      rw [show Real.sqrt (Real.pi / e) = (e / Real.pi)⁻¹ ^ (1 / 2 : ℝ) by rw [Real.sqrt_eq_rpow, inv_div]]
      rw [← Real.inv_rpow (norm_nonneg a)]
      exact Real.rpow_le_rpow (by positivity) (inv_anti₀ (by positivity) hna) (by norm_num)
    have hinv_re : ((Real.pi : ℂ) / a).re = Real.pi ^ 2 * (e / (e ^ 2 + θ ^ 2)) := by
      rw [show (Real.pi : ℂ) / a = ((Real.pi ^ 2 : ℝ) : ℂ) * z⁻¹ by
        dsimp only [a]; rw [div_div_eq_mul_div, ← sq, div_eq_mul_inv]; push_cast; rfl,
        Complex.re_ofReal_mul, re_inv_eq]
    set c := Real.pi ^ 2 * (e / (e ^ 2 + θ ^ 2))
    have hc_ge : 500 ≤ c := by
      dsimp only [c]
      have hθ2 : θ ^ 2 ≤ e ^ 2 := by have := abs_le.mp hθ; nlinarith
      have h1 : 1 / (2 * e) ≤ e / (e ^ 2 + θ ^ 2) := by
        rw [div_le_div_iff₀ (by linarith) (by positivity)]; nlinarith
      have hpi2 : (9 : ℝ) ≤ Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
      calc (500 : ℝ) ≤ 9 / (2 * 0.00642) := by norm_num
        _ ≤ 9 / (2 * e) := div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith)
        _ = 9 * (1 / (2 * e)) := by ring
        _ ≤ Real.pi ^ 2 * (e / (e ^ 2 + θ ^ 2)) :=
            mul_le_mul hpi2 h1 (by positivity) (by positivity)
    have hterm_re : ∀ n : ℤ,
        ‖Complex.exp (-(Real.pi : ℂ) / a * ((n : ℂ) + Complex.I * (Complex.I / 2)) ^ 2)‖ =
        Real.exp (-c * ((n : ℝ) - 1 / 2) ^ 2) := by
      intro n
      have hI : Complex.I * (Complex.I / 2) = -(1 / 2 : ℂ) := by
        rw [mul_div_assoc', Complex.I_mul_I]; ring
      rw [hI, Complex.norm_exp]; congr 1
      rw [show -(Real.pi : ℂ) / a * ((n : ℂ) + -(1 / 2 : ℂ)) ^ 2 =
          ((-((n : ℝ) - 1 / 2) ^ 2 : ℝ) : ℂ) * ((Real.pi : ℂ) / a) by push_cast; ring,
        Complex.re_ofReal_mul, hinv_re]; ring
    have hsum_bd : ‖∑' n : ℤ, Complex.exp (-(Real.pi : ℂ) / a * ((n : ℂ) + Complex.I * (Complex.I / 2)) ^ 2)‖ ≤
        4 * Real.exp (-c / 4) := by
      have hpos_bd : ∀ k : ℕ, Real.exp (-c * ((k : ℝ) - 1 / 2) ^ 2) ≤
          Real.exp (-c / 4) * (if k = 0 then (1 : ℝ) else Real.exp (-c / 4 * ((k - 1 : ℕ) : ℝ) ^ 2)) := by
        intro k; cases k with
        | zero =>
          simp only [CharP.cast_eq_zero, zero_sub, ↓reduceIte, mul_one]
          apply Real.exp_le_exp.mpr
          ring_nf; exact le_rfl
        | succ m =>
          simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
          rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
          push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) m, sq_nonneg (m : ℝ)]
      have hneg_bd : ∀ k : ℕ, Real.exp (-c * ((-((k : ℤ) + 1) : ℝ) - 1 / 2) ^ 2) ≤ Real.exp (-c / 4) * Real.exp (-c / 4 * ((k + 1 : ℕ) : ℝ) ^ 2) := by
        intro k; rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
        push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) k]
      have hsn : Summable (fun k : ℕ => Real.exp (-c / 4 * (k : ℝ) ^ 2)) := by
        have h := summable_exp_neg_mul_nat_sq (by linarith only [hc_ge] : 0 < c / 4)
        simpa only [neg_div] using h
      have hp_s : Summable (fun k : ℕ => ‖Complex.exp (-(Real.pi : ℂ) / a * (((k : ℤ) : ℂ) + Complex.I * (Complex.I / 2)) ^ 2)‖) := by
        let g : ℕ → ℝ := fun k => Real.exp (-c / 4) * (if k = 0 then (1 : ℝ) else Real.exp (-c / 4 * ((k - 1 : ℕ) : ℝ) ^ 2))
        have hshift : Summable (fun m : ℕ => g (m + 1)) := by
          have heq : (fun m : ℕ => g (m + 1)) = (fun m : ℕ => Real.exp (-c / 4) * Real.exp (-c / 4 * (m : ℝ) ^ 2)) := by
            funext m; dsimp only [g]
            simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
          rw [heq]
          exact hsn.mul_left (Real.exp (-c / 4))
        have hd : Summable g := (summable_nat_add_iff (f := g) 1).mp hshift
        refine hd.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_)
        rw [hterm_re]; exact hpos_bd k
      have hn_s : Summable (fun k : ℕ => ‖Complex.exp (-(Real.pi : ℂ) / a * (((-((k : ℤ) + 1) : ℤ) : ℂ) + Complex.I * (Complex.I / 2)) ^ 2)‖) := by
        refine (hsn.mul_left (Real.exp (-c / 4))).of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_)
        rw [hterm_re]; push_cast
        refine le_trans (hneg_bd k) (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le)
        have hsq : (k : ℝ) ^ 2 ≤ ((k : ℝ) + 1) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) k]
        have hm := mul_le_mul_of_nonneg_left hsq (by linarith only [hc_ge] : (0 : ℝ) ≤ c / 4)
        push_cast; linarith only [hm]
      have hs_orig : Summable (fun n : ℤ => ‖Complex.exp (-(Real.pi : ℂ) / a * ((n : ℂ) + Complex.I * (Complex.I / 2)) ^ 2)‖) :=
        (hp_s.hasSum.of_nat_of_neg_add_one (f := fun n : ℤ => ‖Complex.exp (-(Real.pi : ℂ) / a * ((n : ℂ) + Complex.I * (Complex.I / 2)) ^ 2)‖) hn_s.hasSum).summable
      have hnat_bd : ∑' k : ℕ, Real.exp (-c / 4 * (k : ℝ) ^ 2) ≤ 3 / 2 := by
        have h1 := tsum_exp_neg_mul_sq_nat_le (by linarith only [hc_ge] : 0 < c / 4)
        simp only [← neg_div] at h1
        have hsq : Real.sqrt (Real.pi / (c / 4)) ≤ 1 := by
          have hle : Real.pi / (c / 4) ≤ 1 := by
            rw [div_le_one (by linarith only [hc_ge] : 0 < c / 4)]
            linarith only [hc_ge, Real.pi_lt_four]
          exact le_of_sq_le_sq (by rw [Real.sq_sqrt (by positivity)]; linarith only [hle]) zero_le_one
        linarith only [h1, hsq]
      have hp_le : ∑' k : ℕ, ‖Complex.exp (-(Real.pi : ℂ) / a * (((k : ℤ) : ℂ) + Complex.I * (Complex.I / 2)) ^ 2)‖ ≤ 5 / 2 * Real.exp (-c / 4) := by
        rw [hp_s.tsum_eq_zero_add]
        have h0 : ‖Complex.exp (-(Real.pi : ℂ) / a * (((0 : ℤ) : ℂ) + Complex.I * (Complex.I / 2)) ^ 2)‖ ≤ Real.exp (-c / 4) := by
          rw [hterm_re]; simpa using hpos_bd 0
        have htl : ∑' m : ℕ, ‖Complex.exp (-(Real.pi : ℂ) / a * ((((m + 1 : ℕ) : ℤ) : ℂ) + Complex.I * (Complex.I / 2)) ^ 2)‖ ≤
            Real.exp (-c / 4) * ∑' m : ℕ, Real.exp (-c / 4 * (m : ℝ) ^ 2) := by
          rw [← tsum_mul_left]
          refine (hp_s.comp_injective Nat.succ_injective).tsum_le_tsum (fun m => ?_) (hsn.mul_left _)
          rw [hterm_re]; simpa using hpos_bd (m + 1)
        have := mul_le_mul_of_nonneg_left hnat_bd (Real.exp_pos (-c / 4)).le
        linarith
      have hn_le : ∑' k : ℕ, ‖Complex.exp (-(Real.pi : ℂ) / a * (((-((k : ℤ) + 1) : ℤ) : ℂ) + Complex.I * (Complex.I / 2)) ^ 2)‖ ≤ 3 / 2 * Real.exp (-c / 4) := by
        calc ∑' k : ℕ, ‖Complex.exp (-(Real.pi : ℂ) / a * (((-((k : ℤ) + 1) : ℤ) : ℂ) + Complex.I * (Complex.I / 2)) ^ 2)‖
            ≤ ∑' k : ℕ, Real.exp (-c / 4) * Real.exp (-c / 4 * (k : ℝ) ^ 2) :=
              hn_s.tsum_le_tsum (fun k => by
                rw [hterm_re]; push_cast
                refine le_trans (hneg_bd k) (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le)
                have hsq : (k : ℝ) ^ 2 ≤ ((k : ℝ) + 1) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) k]
                have hm := mul_le_mul_of_nonneg_left hsq (by linarith only [hc_ge] : (0 : ℝ) ≤ c / 4)
                push_cast; linarith only [hm]) (hsn.mul_left _)
          _ = Real.exp (-c / 4) * ∑' k : ℕ, Real.exp (-c / 4 * (k : ℝ) ^ 2) := tsum_mul_left
          _ ≤ 3 / 2 * Real.exp (-c / 4) := by linarith [mul_le_mul_of_nonneg_left hnat_bd (Real.exp_pos (-c / 4)).le]
      calc ‖∑' n : ℤ, Complex.exp (-(Real.pi : ℂ) / a * ((n : ℂ) + Complex.I * (Complex.I / 2)) ^ 2)‖
          ≤ ∑' n : ℤ, ‖Complex.exp (-(Real.pi : ℂ) / a * ((n : ℂ) + Complex.I * (Complex.I / 2)) ^ 2)‖ :=
            norm_tsum_le_tsum_norm hs_orig
        _ = (∑' k : ℕ, ‖Complex.exp (-(Real.pi : ℂ) / a * (((k : ℤ) : ℂ) + Complex.I * (Complex.I / 2)) ^ 2)‖) +
            (∑' k : ℕ, ‖Complex.exp (-(Real.pi : ℂ) / a * (((-((k : ℤ) + 1) : ℤ) : ℂ) + Complex.I * (Complex.I / 2)) ^ 2)‖) :=
            tsum_of_nat_of_neg_add_one (f := fun n : ℤ => ‖Complex.exp (-(Real.pi : ℂ) / a * ((n : ℂ) + Complex.I * (Complex.I / 2)) ^ 2)‖) hp_s hn_s
        _ ≤ 4 * Real.exp (-c / 4) := by linarith
    -- Clean bound using `c / 4 >= 1 / e` so `sqrt(pi/e) * exp(-c/4) <= 2 / sqrt(e) * (6 / (1/e)^2) = 12 * e^{3/2}`!
    have hc4_ge : 1 / e ≤ c / 4 := by
      dsimp only [c]
      have hθ2 : θ ^ 2 ≤ e ^ 2 := by have := abs_le.mp hθ; nlinarith
      have h1 : 1 / (2 * e) ≤ e / (e ^ 2 + θ ^ 2) := by
        rw [div_le_div_iff₀ (by linarith) (by positivity)]; nlinarith
      have hpi2 : (8 : ℝ) ≤ Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
      have hmul : 8 * (1 / (2 * e)) ≤ Real.pi ^ 2 * (e / (e ^ 2 + θ ^ 2)) :=
        mul_le_mul hpi2 h1 (by positivity) (by positivity)
      have heq8 : (8 : ℝ) * (1 / (2 * e)) = 4 / e := by ring
      have heq4 : (4 / e) / 4 = 1 / e := by ring
      calc 1 / e = (4 / e) / 4 := heq4.symm
        _ = (8 * (1 / (2 * e))) / 4 := by rw [heq8]
        _ ≤ Real.pi ^ 2 * (e / (e ^ 2 + θ ^ 2)) / 4 := div_le_div_of_nonneg_right hmul (by norm_num)
    have hexp_inv : Real.exp (-c / 4) ≤ 6 * e ^ 3 := by
      have h1 : Real.exp (-c / 4) ≤ Real.exp (-(1 / e)) := Real.exp_le_exp.mpr (by linarith only [hc4_ge])
      have h2 : (1 / e) ^ 3 / 6 ≤ Real.exp (1 / e) := by
        have hsum := Real.sum_le_exp_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / e) 4
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
          Nat.factorial, Nat.cast_one, pow_zero, div_one, pow_one] at hsum
        have hnn1 : (0 : ℝ) ≤ 1 / e := by positivity
        have hnn2 : (0 : ℝ) ≤ (1 / e) ^ 2 / 2 := by positivity
        linarith only [hsum, hnn1, hnn2]
      rw [Real.exp_neg] at h1
      have hinv := inv_anti₀ (by positivity : (0 : ℝ) < (1 / e) ^ 3 / 6) h2
      have heq : ((1 / e) ^ 3 / 6)⁻¹ = 6 * e ^ 3 := by field_simp [ne_of_gt he]
      rw [heq] at hinv; exact le_trans h1 hinv
    calc ‖1 / a ^ (1 / 2 : ℂ)‖ * ‖∑' n : ℤ, Complex.exp (-(Real.pi : ℂ) / a * ((n : ℂ) + Complex.I * (Complex.I / 2)) ^ 2)‖
        ≤ Real.sqrt (Real.pi / e) * (4 * Real.exp (-c / 4)) :=
          mul_le_mul hpref hsum_bd (norm_nonneg _) (by positivity)
      _ ≤ (2 / Real.sqrt e) * (4 * (6 * e ^ 3)) := by
          have hsp : Real.sqrt (Real.pi / e) ≤ 2 / Real.sqrt e := by
            rw [Real.sqrt_div Real.pi_pos.le]
            exact div_le_div_of_nonneg_right (by nlinarith [Real.pi_lt_four, Real.sq_sqrt Real.pi_pos.le, Real.sqrt_nonneg Real.pi]) (Real.sqrt_nonneg e)
          exact mul_le_mul hsp (by linarith only [hexp_inv]) (by positivity) (by positivity)
      _ = 48 * e ^ 2 * Real.sqrt e := by
          have hsq : Real.sqrt e * Real.sqrt e = e := Real.mul_self_sqrt he.le
          have hne_s : Real.sqrt e ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr he)
          have hmul : (2 / Real.sqrt e) * (4 * (6 * e ^ 3)) = 48 * e ^ 2 * (e / Real.sqrt e) := by ring
          have hdiv : e / Real.sqrt e = Real.sqrt e := by field_simp [hne_s]; rw [sq]; exact hsq.symm
          rw [hmul, hdiv]
      _ ≤ 48 * (0.00642) ^ 2 * 0.1 := by
          have he2 : e ^ 2 ≤ (0.00642) ^ 2 := pow_le_pow_left₀ he.le he_hi 2
          have hsn_le : Real.sqrt e ≤ 0.1 :=
            le_of_sq_le_sq (by rw [Real.sq_sqrt he.le]; linarith only [he_hi]) (by norm_num)
          exact mul_le_mul (mul_le_mul_of_nonneg_left he2 (by norm_num)) hsn_le (Real.sqrt_nonneg e) (by norm_num)
      _ ≤ 1 / 2000 := by norm_num
  have hnorm_z : ‖z‖ ≤ 1.42 * e := by
    have hsq : ‖z‖ ^ 2 = e ^ 2 + θ ^ 2 := by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    have hθ2 : θ ^ 2 ≤ e ^ 2 := by
      rw [← sq_abs θ]; exact pow_le_pow_left₀ (abs_nonneg θ) hθ 2
    have hle : ‖z‖ ^ 2 ≤ (1.42 * e) ^ 2 := by nlinarith only [hsq, hθ2, sq_nonneg e]
    exact le_of_sq_le_sq hle (by positivity)
  have hez_err : ‖Complex.exp z - 1‖ ≤ 19 / 1000 := by
    have hz1 : ‖z‖ ≤ 1 := by linarith only [hnorm_z, he_hi]
    have h1 := Complex.norm_exp_sub_one_le hz1
    linarith only [h1, hnorm_z, he_hi]
  have hez_bd : ‖Complex.exp z‖ ≤ 2 := by
    have htri := norm_add_le (Complex.exp z - 1) 1
    rw [sub_add_cancel, norm_one] at htri; linarith only [htri, hez_err]
  have hrew : (1 / 4 : ℂ) * Complex.exp z * (1 - ∑' m : ℤ, (-1 : ℂ) ^ m * Complex.exp (-z * (m : ℂ) ^ 2)) - (1 / 4 : ℂ) =
      (1 / 4 : ℂ) * (Complex.exp z - 1) - (1 / 4 : ℂ) * Complex.exp z *
        (∑' m : ℤ, (-1 : ℂ) ^ m * Complex.exp (-z * (m : ℂ) ^ 2)) := by ring
  rw [hrew]
  refine le_trans (norm_sub_le _ _) ?_
  rw [norm_mul, norm_mul, norm_mul, show ‖(1 / 4 : ℂ)‖ = (1 / 4 : ℝ) by norm_num]
  have hm := mul_le_mul hez_bd hth4_bd (norm_nonneg _) (by norm_num)
  linarith only [hez_err, hm]

private lemma sum_sq_exp_neg_mul_sq_le_tight {c : ℝ} (hc : 0 < c) :
    ∑' m : ℕ, (m : ℝ) ^ 2 * Real.exp (-c * (m : ℝ) ^ 2) ≤
      Real.sqrt (Real.pi / c) / (4 * c) + 2 / (c * Real.exp 1) := by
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
  have hint_val : ∀ N : ℕ, ∫ t in (0 : ℝ)..(N : ℝ), f t ≤ Real.sqrt (Real.pi / c) / (4 * c) := by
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


lemma R_eval_S2_bound {e θ K c : ℝ} (he : 0 < e) (he_hi : e ≤ 0.00642)
    (hK : 0 < K) (_hK1 : K ≤ 1) (hθ : |θ| ≤ K * e)
    (hc_pos : 0 < c)
    (hc_lb : ∀ {u v : ℝ}, 0 ≤ u → |v| ≤ K * u → c * (1 + Real.exp (-u)) ≤ ‖1 + Complex.exp (-(⟨u, v⟩ : ℂ))‖) :
    let z : ℂ := ⟨e, θ⟩
    let h : ℕ → ℂ := fun j => Complex.exp (-z * ((j * (j + 2) : ℕ) : ℂ)) *
      ((1 - Complex.exp (-z * ((2 * j + 1 : ℕ) : ℂ))) / (1 + Complex.exp (-z * ((2 * j + 1 : ℕ) : ℂ))))
    ‖(1 / 2 : ℂ) * ∑' j : ℕ, (-1 : ℂ) ^ j * h j‖ ≤
      (1 / 4 : ℝ) * (Real.sqrt (1 + K ^ 2) * e / c +
        (4 * (1 + K ^ 2) * e ^ 2 * Real.exp e / c) *
          ((3 / 4 : ℝ) * (Real.sqrt (Real.pi / e) / (4 * e) + 2 / (e * Real.exp 1)) +
           (1 / 4 : ℝ) * (100000 * e ^ 4 * (Real.sqrt (Real.pi / (e / 2)) / (2 * e) + 4 / (e * Real.exp 1)))) +
        (Real.sqrt (1 + K ^ 2) * e * Real.exp (2 * e) / c ^ 2) *
          (Real.sqrt (Real.pi / e) / 2)) := by
  dsimp only
  set z : ℂ := ⟨e, θ⟩
  set az : ℝ := Real.sqrt (1 + K ^ 2) * e
  have hnorm_z : ‖z‖ ≤ az := by
    have hsq : ‖z‖ ^ 2 = e ^ 2 + θ ^ 2 := by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    have hθ2 : θ ^ 2 ≤ (K * e) ^ 2 := by have := abs_le.mp hθ; nlinarith
    have haz_sq : az ^ 2 = (1 + K ^ 2) * e ^ 2 := by dsimp only [az]; rw [mul_pow, Real.sq_sqrt (by positivity)]
    have hle : ‖z‖ ^ 2 ≤ az ^ 2 := by nlinarith
    exact le_of_sq_le_sq hle (by positivity)
  have hden_j : ∀ j : ℕ,
      c * (1 + Real.exp (-e * ((2 * j + 1 : ℕ) : ℝ))) ≤
        ‖1 + Complex.exp (-z * ((2 * j + 1 : ℕ) : ℂ))‖ := by
    intro j
    set u := e * ((2 * j + 1 : ℕ) : ℝ)
    set v := θ * ((2 * j + 1 : ℕ) : ℝ)
    have harg : -z * ((2 * j + 1 : ℕ) : ℂ) = -(⟨u, v⟩ : ℂ) := by
      apply Complex.ext
      · simp [z, u, v]
      · simp [z, u, v]
    have hv : |v| ≤ K * u := by
      dsimp only [u, v]; rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (2 * j + 1))]
      calc |θ| * ((2 * j + 1 : ℕ) : ℝ) ≤ (K * e) * ((2 * j + 1 : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_right hθ (Nat.cast_nonneg (α := ℝ) (2 * j + 1))
        _ = K * (e * ((2 * j + 1 : ℕ) : ℝ)) := by ring
    rw [harg, show -e * ((2 * j + 1 : ℕ) : ℝ) = -u by ring]
    exact hc_lb (by dsimp only [u]; positivity) hv
  let h : ℕ → ℂ := fun j => Complex.exp (-z * ((j * (j + 2) : ℕ) : ℂ)) *
    ((1 - Complex.exp (-z * ((2 * j + 1 : ℕ) : ℂ))) / (1 + Complex.exp (-z * ((2 * j + 1 : ℕ) : ℂ))))
  have ht_bd : ∀ j : ℕ,
      ‖(1 - Complex.exp (-z * ((2 * j + 1 : ℕ) : ℂ))) / (1 + Complex.exp (-z * ((2 * j + 1 : ℕ) : ℂ)))‖ ≤
        az * ((2 * j + 1 : ℕ) : ℝ) / (c * (1 + Real.exp (-e * ((2 * j + 1 : ℕ) : ℝ)))) := by
    intro j
    rw [norm_div]
    have hnum : ‖1 - Complex.exp (-z * ((2 * j + 1 : ℕ) : ℂ))‖ ≤ az * ((2 * j + 1 : ℕ) : ℝ) := by
      rw [show -z * ((2 * j + 1 : ℕ) : ℂ) = -(z * ((2 * j + 1 : ℕ) : ℂ)) by ring]
      refine le_trans (norm_one_sub_cexp_neg_le (by simp [z]; positivity)) ?_
      rw [norm_mul, Complex.norm_natCast]
      exact mul_le_mul_of_nonneg_right hnorm_z (Nat.cast_nonneg _)
    exact div_le_div₀ (by positivity) hnum (by positivity) (hden_j j)
  have hh0 : ‖h 0‖ ≤ az / c := by
    dsimp only [h]; simp only [zero_mul, Nat.cast_zero, mul_zero, Complex.exp_zero, one_mul]
    have h0 := ht_bd 0
    simp only [mul_zero, zero_add, Nat.cast_one, mul_one] at h0
    have hden : c ≤ c * (1 + Real.exp (-e)) := by
      have := mul_le_mul_of_nonneg_left (by linarith [Real.exp_pos (-e)] : (1 : ℝ) ≤ 1 + Real.exp (-e)) hc_pos.le
      linarith
    have h1 := div_le_div_of_nonneg_left (by positivity : 0 ≤ az) hc_pos hden
    have h0' : ‖(1 - Complex.exp (-z * ((0 + 1 : ℕ) : ℂ))) / (1 + Complex.exp (-z * ((0 + 1 : ℕ) : ℂ)))‖ ≤ az / (c * (1 + Real.exp (-e))) := by
      simpa only [zero_add, Nat.cast_one, mul_one] using h0
    exact le_trans h0' h1
  have hdiff_bd : ∀ j : ℕ, ‖h j - h (j + 1)‖ ≤
      (4 * (1 + K ^ 2) * e ^ 2 * Real.exp e / c) *
        (((j + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-e * ((j + 1 : ℕ) : ℝ) ^ 2) /
          (1 + Real.exp (-e * ((2 * j + 1 : ℕ) : ℝ)))) +
      (az * Real.exp (2 * e) / c ^ 2) * Real.exp (-e * ((j + 1 : ℕ) : ℝ) ^ 2) := by
    intro j
    set t_j := (1 - Complex.exp (-z * ((2 * j + 1 : ℕ) : ℂ))) / (1 + Complex.exp (-z * ((2 * j + 1 : ℕ) : ℂ)))
    set t_j1 := (1 - Complex.exp (-z * ((2 * (j + 1) + 1 : ℕ) : ℂ))) / (1 + Complex.exp (-z * ((2 * (j + 1) + 1 : ℕ) : ℂ)))
    have hrew : h j - h (j + 1) =
        (Complex.exp (-z * ((j * (j + 2) : ℕ) : ℂ)) - Complex.exp (-z * (((j + 1) * (j + 3) : ℕ) : ℂ))) * t_j +
        Complex.exp (-z * (((j + 1) * (j + 3) : ℕ) : ℂ)) * (t_j - t_j1) := by
      dsimp only [h, t_j, t_j1]; ring
    rw [hrew]
    refine le_trans (norm_add_le _ _) (add_le_add ?_ ?_)
    · rw [norm_mul]
      have hd1 : ‖Complex.exp (-z * ((j * (j + 2) : ℕ) : ℂ)) - Complex.exp (-z * (((j + 1) * (j + 3) : ℕ) : ℂ))‖ ≤
          Real.exp e * Real.exp (-e * ((j + 1 : ℕ) : ℝ) ^ 2) * (az * ((2 * j + 3 : ℕ) : ℝ)) := by
        have hfac : Complex.exp (-z * ((j * (j + 2) : ℕ) : ℂ)) - Complex.exp (-z * (((j + 1) * (j + 3) : ℕ) : ℂ)) =
            Complex.exp (-z * ((j * (j + 2) : ℕ) : ℂ)) * (1 - Complex.exp (-(z * ((2 * j + 3 : ℕ) : ℂ)))) := by
          rw [mul_sub, mul_one, ← Complex.exp_add]; congr 2; push_cast; ring
        rw [hfac, norm_mul, norm_cexp_neg_mul_nat]
        have heq_e : Real.exp (-e * ((j * (j + 2) : ℕ) : ℝ)) = Real.exp e * Real.exp (-e * ((j + 1 : ℕ) : ℝ) ^ 2) := by
          rw [← Real.exp_add]; congr 1; push_cast; ring
        have hsub_le := norm_one_sub_cexp_neg_le (w := z * ((2 * j + 3 : ℕ) : ℂ)) (by simp [z]; positivity)
        rw [norm_mul, Complex.norm_natCast] at hsub_le
        rw [heq_e]
        exact mul_le_mul_of_nonneg_left
          (le_trans hsub_le (mul_le_mul_of_nonneg_right hnorm_z (Nat.cast_nonneg _)))
          (by positivity)
      have hmul_t := mul_le_mul hd1 (ht_bd j) (norm_nonneg _) (by positivity)
      refine le_trans hmul_t ?_
      have hprod_n : ((2 * j + 3 : ℕ) : ℝ) * ((2 * j + 1 : ℕ) : ℝ) ≤ 4 * ((j + 1 : ℕ) : ℝ) ^ 2 := by
        push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) j]
      have haz_sq : az ^ 2 = (1 + K ^ 2) * e ^ 2 := by
        dsimp only [az]; rw [mul_pow, Real.sq_sqrt (by positivity)]
      calc Real.exp e * Real.exp (-e * ((j + 1 : ℕ) : ℝ) ^ 2) * (az * ((2 * j + 3 : ℕ) : ℝ)) *
            (az * ((2 * j + 1 : ℕ) : ℝ) / (c * (1 + Real.exp (-e * ((2 * j + 1 : ℕ) : ℝ)))))
          = (az ^ 2 * Real.exp e / c) * ((((2 * j + 3 : ℕ) : ℝ) * ((2 * j + 1 : ℕ) : ℝ)) *
              Real.exp (-e * ((j + 1 : ℕ) : ℝ) ^ 2) / (1 + Real.exp (-e * ((2 * j + 1 : ℕ) : ℝ)))) := by
            field_simp [ne_of_gt hc_pos]
        _ ≤ (az ^ 2 * Real.exp e / c) * ((4 * ((j + 1 : ℕ) : ℝ) ^ 2) *
              Real.exp (-e * ((j + 1 : ℕ) : ℝ) ^ 2) / (1 + Real.exp (-e * ((2 * j + 1 : ℕ) : ℝ)))) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_right hprod_n (Real.exp_pos _).le) (by positivity)
        _ = (4 * (1 + K ^ 2) * e ^ 2 * Real.exp e / c) *
              (((j + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-e * ((j + 1 : ℕ) : ℝ) ^ 2) /
                (1 + Real.exp (-e * ((2 * j + 1 : ℕ) : ℝ)))) := by rw [haz_sq]; ring
    · rw [norm_mul, norm_cexp_neg_mul_nat]
      have hexp_le : Real.exp (-e * (((j + 1) * (j + 3) : ℕ) : ℝ)) ≤ Real.exp (-e * ((j + 1 : ℕ) : ℝ) ^ 2) := by
        apply Real.exp_le_exp.mpr; push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) j]
      have hne1 : 1 + Complex.exp (-z * ((2 * j + 1 : ℕ) : ℂ)) ≠ 0 :=
        fun h0 => by have := hden_j j; rw [h0, norm_zero] at this; linarith [mul_pos hc_pos (by positivity : 0 < 1 + Real.exp (-e * ((2 * j + 1 : ℕ) : ℝ)))]
      have hne2 : 1 + Complex.exp (-z * ((2 * (j + 1) + 1 : ℕ) : ℂ)) ≠ 0 :=
        fun h0 => by have := hden_j (j + 1); rw [h0, norm_zero] at this; linarith [mul_pos hc_pos (by positivity : 0 < 1 + Real.exp (-e * ((2 * (j + 1) + 1 : ℕ) : ℝ)))]
      have ht_diff : t_j - t_j1 =
          2 * Complex.exp (-z * ((2 * j + 1 : ℕ) : ℂ)) * (Complex.exp (-(2 * z)) - 1) /
            ((1 + Complex.exp (-z * ((2 * j + 1 : ℕ) : ℂ))) * (1 + Complex.exp (-z * ((2 * (j + 1) + 1 : ℕ) : ℂ)))) := by
        have hne1' : (1 : ℂ) + Complex.exp (-(z * ((2 * j + 1 : ℕ) : ℂ))) ≠ 0 := by
          rwa [show -(z * ((2 * j + 1 : ℕ) : ℂ)) = -z * ((2 * j + 1 : ℕ) : ℂ) by ring]
        have hne2' : (1 : ℂ) + Complex.exp (-(z * ((2 * (j + 1) + 1 : ℕ) : ℂ))) ≠ 0 := by
          rwa [show -(z * ((2 * (j + 1) + 1 : ℕ) : ℂ)) = -z * ((2 * (j + 1) + 1 : ℕ) : ℂ) by ring]
        have hrew_a : t_j = (1 - Complex.exp (-(z * ((2 * j + 1 : ℕ) : ℂ)))) / (1 + Complex.exp (-(z * ((2 * j + 1 : ℕ) : ℂ)))) := by
          dsimp only [t_j]; simp only [neg_mul]
        have hrew_b : t_j1 = (1 - Complex.exp (-(z * ((2 * (j + 1) + 1 : ℕ) : ℂ)))) / (1 + Complex.exp (-(z * ((2 * (j + 1) + 1 : ℕ) : ℂ)))) := by
          dsimp only [t_j1]; simp only [neg_mul]
        have hrel : Complex.exp (-(z * ((2 * (j + 1) + 1 : ℕ) : ℂ))) =
            Complex.exp (-(z * ((2 * j + 1 : ℕ) : ℂ))) * Complex.exp (-(z * 2)) := by
          rw [← Complex.exp_add]; congr 1; push_cast; ring
        have hrhs : 2 * Complex.exp (-z * ((2 * j + 1 : ℕ) : ℂ)) * (Complex.exp (-(2 * z)) - 1) /
            ((1 + Complex.exp (-z * ((2 * j + 1 : ℕ) : ℂ))) * (1 + Complex.exp (-z * ((2 * (j + 1) + 1 : ℕ) : ℂ)))) =
            2 * Complex.exp (-(z * ((2 * j + 1 : ℕ) : ℂ))) * (Complex.exp (-(z * 2)) - 1) /
            ((1 + Complex.exp (-(z * ((2 * j + 1 : ℕ) : ℂ)))) * (1 + Complex.exp (-(z * ((2 * (j + 1) + 1 : ℕ) : ℂ))))) := by
          simp only [neg_mul, mul_comm (2 : ℂ) z]
        rw [hrew_a, hrew_b, hrhs]
        field_simp [hne1', hne2']
        rw [hrel]
        ring
      have ht_diff_le : ‖t_j - t_j1‖ ≤ az * Real.exp (2 * e) / c ^ 2 := by
        rw [ht_diff, norm_div, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, norm_cexp_neg_mul_nat]
        have h1me : ‖Complex.exp (-(2 * z)) - 1‖ ≤ 2 * az := by
          rw [norm_sub_rev]
          refine le_trans (norm_one_sub_cexp_neg_le (by simp [z]; linarith)) ?_
          rw [norm_mul, Complex.norm_ofNat]; linarith
        set r := Real.exp (-e * ((2 * j + 1 : ℕ) : ℝ))
        have hr_pos : 0 < r := Real.exp_pos _
        have hr_next : Real.exp (-e * ((2 * (j + 1) + 1 : ℕ) : ℝ)) = r * Real.exp (-2 * e) := by
          dsimp only [r]; rw [← Real.exp_add]; congr 1; push_cast; ring
        have hd_prod : c ^ 2 * Real.exp (-2 * e) * (1 + r) ^ 2 ≤
            ‖1 + Complex.exp (-z * ((2 * j + 1 : ℕ) : ℂ))‖ *
            ‖1 + Complex.exp (-z * ((2 * (j + 1) + 1 : ℕ) : ℂ))‖ := by
          have hd1 := hden_j j
          have hd2 := hden_j (j + 1)
          rw [hr_next] at hd2
          have h1r : Real.exp (-2 * e) * (1 + r) ≤ 1 + r * Real.exp (-2 * e) := by
            have : Real.exp (-2 * e) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
            nlinarith
          have hd2' : c * Real.exp (-2 * e) * (1 + r) ≤ ‖1 + Complex.exp (-z * ((2 * (j + 1) + 1 : ℕ) : ℂ))‖ := by
            nlinarith
          have hm := mul_le_mul hd1 hd2' (by positivity) (norm_nonneg _)
          nlinarith
        have h4r : 4 * r ≤ (1 + r) ^ 2 := by nlinarith [sq_nonneg (1 - r)]
        calc 2 * r * ‖Complex.exp (-(2 * z)) - 1‖ /
              (‖1 + Complex.exp (-z * ((2 * j + 1 : ℕ) : ℂ))‖ *
               ‖1 + Complex.exp (-z * ((2 * (j + 1) + 1 : ℕ) : ℂ))‖)
            ≤ 2 * r * (2 * az) / (c ^ 2 * Real.exp (-2 * e) * (1 + r) ^ 2) :=
              div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left h1me (by positivity))
                (by positivity) hd_prod
          _ = (az / (c ^ 2 * Real.exp (-2 * e))) * (4 * r / (1 + r) ^ 2) := by
              field_simp [ne_of_gt hc_pos, ne_of_gt (Real.exp_pos (-2 * e))]; ring
          _ ≤ (az / (c ^ 2 * Real.exp (-2 * e))) * 1 :=
              mul_le_mul_of_nonneg_left ((div_le_one (by positivity)).mpr h4r) (by positivity)
          _ = az * Real.exp (2 * e) / c ^ 2 := by
              rw [mul_one, show Real.exp (-2 * e) = (Real.exp (2 * e))⁻¹ by rw [← Real.exp_neg]; congr 1; ring]
              field_simp [ne_of_gt hc_pos, ne_of_gt (Real.exp_pos (2 * e))]
      have hm := mul_le_mul hexp_le ht_diff_le (norm_nonneg _) (Real.exp_pos _).le
      linarith
  have hs_m2 : Summable (fun j : ℕ => ((j + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-e * ((j + 1 : ℕ) : ℝ) ^ 2)) := by
    have hdom := (summable_exp_neg_mul_nat_sq (by linarith : 0 < e / 2)).mul_left (2 / (e * Real.exp 1))
    refine hdom.of_nonneg_of_le (fun j => by positivity) fun j => ?_
    have hpeak : ((j + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-(e / 2) * ((j + 1 : ℕ) : ℝ) ^ 2) ≤ 2 / (e * Real.exp 1) := by
      have h1 := Real.add_one_le_exp ((e / 2) * ((j + 1 : ℕ) : ℝ) ^ 2 - 1)
      have h2 : (e / 2) * ((j + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-(e / 2) * ((j + 1 : ℕ) : ℝ) ^ 2) ≤ 1 / Real.exp 1 := by
        have hm := mul_le_mul_of_nonneg_right (by linarith [Real.exp_sub ((e / 2) * ((j + 1 : ℕ) : ℝ) ^ 2) 1] :
          (e / 2) * ((j + 1 : ℕ) : ℝ) ^ 2 ≤ Real.exp ((e / 2) * ((j + 1 : ℕ) : ℝ) ^ 2) / Real.exp 1)
          (Real.exp_pos (-(e / 2) * ((j + 1 : ℕ) : ℝ) ^ 2)).le
        have hcan : Real.exp ((e / 2) * ((j + 1 : ℕ) : ℝ) ^ 2) / Real.exp 1 *
            Real.exp (-(e / 2) * ((j + 1 : ℕ) : ℝ) ^ 2) = 1 / Real.exp 1 := by
          rw [div_mul_eq_mul_div, ← Real.exp_add]; simp
        linarith
      calc ((j + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-(e / 2) * ((j + 1 : ℕ) : ℝ) ^ 2)
          = ((e / 2) * ((j + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-(e / 2) * ((j + 1 : ℕ) : ℝ) ^ 2)) / (e / 2) := by
            field_simp [ne_of_gt he]
        _ ≤ (1 / Real.exp 1) / (e / 2) := div_le_div_of_nonneg_right h2 (by linarith)
        _ = 2 / (e * Real.exp 1) := by ring
    have heq_e : Real.exp (-e * ((j + 1 : ℕ) : ℝ) ^ 2) =
        Real.exp (-(e / 2) * ((j + 1 : ℕ) : ℝ) ^ 2) * Real.exp (-(e / 2) * ((j + 1 : ℕ) : ℝ) ^ 2) := by
      rw [← Real.exp_add]; congr 1; ring
    have hdrop : Real.exp (-(e / 2) * ((j + 1 : ℕ) : ℝ) ^ 2) ≤ Real.exp (-(e / 2) * (j : ℝ) ^ 2) := by
      apply Real.exp_le_exp.mpr
      have hle : (j : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ j
      have hsq : (j : ℝ) ^ 2 ≤ ((j + 1 : ℕ) : ℝ) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg j) hle 2
      have hmul := mul_le_mul_of_nonneg_left hsq (show (0 : ℝ) ≤ e / 2 by linarith)
      linarith
    rw [heq_e, ← mul_assoc]
    exact mul_le_mul hpeak hdrop (Real.exp_pos _).le (by positivity)
  have hs_e0 : Summable (fun j : ℕ => Real.exp (-e * ((j + 1 : ℕ) : ℝ) ^ 2)) :=
    (summable_exp_neg_mul_nat_sq he).comp_injective Nat.succ_injective
  have hs_d1 : Summable (fun j : ℕ => ((j + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-e * ((j + 1 : ℕ) : ℝ) ^ 2) /
      (1 + Real.exp (-e * ((2 * j + 1 : ℕ) : ℝ)))) :=
    hs_m2.of_nonneg_of_le (fun _ => by positivity)
      (fun j => div_le_self (by positivity) (le_add_of_nonneg_right (Real.exp_pos _).le))
  have hs_dom : Summable (fun j : ℕ =>
      (4 * (1 + K ^ 2) * e ^ 2 * Real.exp e / c) *
        (((j + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-e * ((j + 1 : ℕ) : ℝ) ^ 2) /
          (1 + Real.exp (-e * ((2 * j + 1 : ℕ) : ℝ)))) +
      (az * Real.exp (2 * e) / c ^ 2) * Real.exp (-e * ((j + 1 : ℕ) : ℝ) ^ 2)) :=
    (hs_d1.mul_left _).add (hs_e0.mul_left _)
  have hs_h : Summable (fun j : ℕ => (-1 : ℂ) ^ j * h j) := by
    refine Summable.of_norm_bounded (hs_e0.mul_left (Real.exp e * 2 / c)) ?_
    intro j
    dsimp only [h]
    rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_mul, norm_cexp_neg_mul_nat]
    have heq_e : Real.exp (-e * ((j * (j + 2) : ℕ) : ℝ)) = Real.exp e * Real.exp (-e * ((j + 1 : ℕ) : ℝ) ^ 2) := by
      rw [← Real.exp_add]; congr 1; push_cast; ring
    have hdiv_le : ‖(1 - Complex.exp (-z * ((2 * j + 1 : ℕ) : ℂ))) / (1 + Complex.exp (-z * ((2 * j + 1 : ℕ) : ℂ)))‖ ≤ 2 / c := by
      rw [norm_div]
      have hn : ‖1 - Complex.exp (-z * ((2 * j + 1 : ℕ) : ℂ))‖ ≤ 2 := by
        refine le_trans (norm_sub_le _ _) ?_
        rw [norm_one, norm_cexp_neg_mul_nat]
        linarith [Real.exp_le_one_iff.mpr (by dsimp only [z]; nlinarith [Nat.cast_nonneg (α := ℝ) (2 * j + 1)] : -z.re * ((2 * j + 1 : ℕ) : ℝ) ≤ 0)]
      have hd : c ≤ ‖1 + Complex.exp (-z * ((2 * j + 1 : ℕ) : ℂ))‖ :=
        le_trans (by nlinarith [Real.exp_pos (-e * ((2 * j + 1 : ℕ) : ℝ))]) (hden_j j)
      exact div_le_div₀ (by norm_num) hn hc_pos hd
    -- Wait: simpler uniform bound using `2 / c`!
    calc Real.exp (-e * ((j * (j + 2) : ℕ) : ℝ)) * ‖(1 - Complex.exp (-z * ((2 * j + 1 : ℕ) : ℂ))) / (1 + Complex.exp (-z * ((2 * j + 1 : ℕ) : ℂ)))‖
        ≤ Real.exp (-e * ((j * (j + 2) : ℕ) : ℝ)) * (2 / c) := mul_le_mul_of_nonneg_left hdiv_le (Real.exp_pos _).le
      _ = (Real.exp e * 2 / c) * Real.exp (-e * ((j + 1 : ℕ) : ℝ) ^ 2) := by rw [heq_e]; ring
  have hlim_h : Tendsto h atTop (nhds 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa using hs_h.tendsto_atTop_zero.norm)
  have hbv := alt_tsum_norm_le_bv hlim_h hs_h (hs_dom.of_nonneg_of_le (fun _ => norm_nonneg _) hdiff_bd)
  have hsum_d1 : ∑' j : ℕ, ((j + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-e * ((j + 1 : ℕ) : ℝ) ^ 2) /
      (1 + Real.exp (-e * ((2 * j + 1 : ℕ) : ℝ))) ≤
      (3 / 4 : ℝ) * (Real.sqrt (Real.pi / e) / (4 * e) + 2 / (e * Real.exp 1)) +
      (1 / 4 : ℝ) * (100000 * e ^ 4 * (Real.sqrt (Real.pi / (e / 2)) / (2 * e) + 4 / (e * Real.exp 1))) := by
    have hpt : ∀ j : ℕ,
        ((j + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-e * ((j + 1 : ℕ) : ℝ) ^ 2) /
          (1 + Real.exp (-e * ((2 * j + 1 : ℕ) : ℝ))) ≤
        (3 / 4 : ℝ) * (((j + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-e * ((j + 1 : ℕ) : ℝ) ^ 2)) +
        (1 / 4 : ℝ) * (100000 * e ^ 4 * (((j + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-(e / 2) * ((j + 1 : ℕ) : ℝ) ^ 2))) := by
      intro j
      by_cases hsm : e * ((2 * j + 1 : ℕ) : ℝ) ≤ 1
      · have hr : (1 / 3 : ℝ) ≤ Real.exp (-e * ((2 * j + 1 : ℕ) : ℝ)) := by
          rw [show -e * ((2 * j + 1 : ℕ) : ℝ) = -(e * ((2 * j + 1 : ℕ) : ℝ)) by ring, Real.exp_neg]
          have : Real.exp (e * ((2 * j + 1 : ℕ) : ℝ)) ≤ 3 :=
            le_trans (Real.exp_le_exp.mpr hsm) (by linarith [Real.exp_one_lt_three])
          simpa [one_div] using inv_anti₀ (Real.exp_pos _) this
        have h1 : ((j + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-e * ((j + 1 : ℕ) : ℝ) ^ 2) /
            (1 + Real.exp (-e * ((2 * j + 1 : ℕ) : ℝ))) ≤
            (3 / 4 : ℝ) * (((j + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-e * ((j + 1 : ℕ) : ℝ) ^ 2)) := by
          rw [div_le_iff₀ (by linarith)]; nlinarith [show 0 ≤ ((j + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-e * ((j + 1 : ℕ) : ℝ) ^ 2) by positivity]
        linarith [show 0 ≤ (1 / 4 : ℝ) * (100000 * e ^ 4 * (((j + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-(e / 2) * ((j + 1 : ℕ) : ℝ) ^ 2))) by positivity]
      · have hgt : 1 < e * ((2 * j + 1 : ℕ) : ℝ) := lt_of_not_ge hsm
        have hge_m : 1 / (2 * e) ≤ ((j + 1 : ℕ) : ℝ) := by
          have : (2 * j + 1 : ℕ) ≤ 2 * (j + 1) := by omega
          have h2 : ((2 * j + 1 : ℕ) : ℝ) ≤ 2 * ((j + 1 : ℕ) : ℝ) := by exact_mod_cast this
          rw [div_le_iff₀ (by linarith)]; nlinarith
        have hsq_lb : 1 / (8 * e) ≤ (e / 2) * ((j + 1 : ℕ) : ℝ) ^ 2 := by
          have h1 : (1 / (2 * e)) ^ 2 ≤ ((j + 1 : ℕ) : ℝ) ^ 2 :=
            pow_le_pow_left₀ (by positivity) hge_m 2
          have heq : (e / 2) * (1 / (2 * e)) ^ 2 = 1 / (8 * e) := by field_simp [ne_of_gt he]; ring
          calc 1 / (8 * e) = (e / 2) * (1 / (2 * e)) ^ 2 := heq.symm
            _ ≤ (e / 2) * ((j + 1 : ℕ) : ℝ) ^ 2 := mul_le_mul_of_nonneg_left h1 (by linarith only [he])
        have hexp_le : Real.exp (-(e / 2) * ((j + 1 : ℕ) : ℝ) ^ 2) ≤ 100000 * e ^ 4 := by
          have h1 : Real.exp (-(e / 2) * ((j + 1 : ℕ) : ℝ) ^ 2) ≤ Real.exp (-(1 / (8 * e))) :=
            Real.exp_le_exp.mpr (by linarith)
          have h2 : (1 / (8 * e)) ^ 4 / 24 ≤ Real.exp (1 / (8 * e)) := by
            have hsum := Real.sum_le_exp_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (8 * e)) 5
            simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
              Nat.factorial, Nat.cast_one, pow_zero, div_one, pow_one] at hsum
            have ha : (0 : ℝ) ≤ 1 / (8 * e) := by positivity
            have hb : (0 : ℝ) ≤ (1 / (8 * e)) ^ 2 / 2 := by positivity
            have hc' : (0 : ℝ) ≤ (1 / (8 * e)) ^ 3 / 6 := by positivity
            linarith only [hsum, ha, hb, hc']
          rw [Real.exp_neg] at h1
          have hinv := inv_anti₀ (by positivity : (0 : ℝ) < (1 / (8 * e)) ^ 4 / 24) h2
          have hnum : ((1 / (8 * e)) ^ 4 / 24)⁻¹ = 98304 * e ^ 4 := by field_simp [ne_of_gt he]; norm_num
          rw [hnum] at hinv; linarith [pow_nonneg he.le 4]
        have heq_e : Real.exp (-e * ((j + 1 : ℕ) : ℝ) ^ 2) =
            Real.exp (-(e / 2) * ((j + 1 : ℕ) : ℝ) ^ 2) * Real.exp (-(e / 2) * ((j + 1 : ℕ) : ℝ) ^ 2) := by
          rw [← Real.exp_add]; congr 1; ring
        have h1 : ((j + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-e * ((j + 1 : ℕ) : ℝ) ^ 2) /
            (1 + Real.exp (-e * ((2 * j + 1 : ℕ) : ℝ))) ≤
            ((j + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-e * ((j + 1 : ℕ) : ℝ) ^ 2) :=
          div_le_self (by positivity) (by linarith [Real.exp_pos (-e * ((2 * j + 1 : ℕ) : ℝ))])
        have h2 : ((j + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-e * ((j + 1 : ℕ) : ℝ) ^ 2) ≤
            100000 * e ^ 4 * (((j + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-(e / 2) * ((j + 1 : ℕ) : ℝ) ^ 2)) := by
          rw [heq_e]
          have := mul_le_mul_of_nonneg_right hexp_le
            (by positivity : 0 ≤ ((j + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-(e / 2) * ((j + 1 : ℕ) : ℝ) ^ 2))
          linarith
        linarith
    have hs_m2h : Summable (fun j : ℕ => ((j + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-(e / 2) * ((j + 1 : ℕ) : ℝ) ^ 2)) := by
      have hdom := (summable_exp_neg_mul_nat_sq (by linarith : 0 < e / 4)).mul_left (4 / (e * Real.exp 1))
      refine hdom.of_nonneg_of_le (fun _ => by positivity) fun j => ?_
      have hpeak : ((j + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-(e / 4) * ((j + 1 : ℕ) : ℝ) ^ 2) ≤ 4 / (e * Real.exp 1) := by
        have h1 := Real.add_one_le_exp ((e / 4) * ((j + 1 : ℕ) : ℝ) ^ 2 - 1)
        have hm := mul_le_mul_of_nonneg_right (by linarith [Real.exp_sub ((e / 4) * ((j + 1 : ℕ) : ℝ) ^ 2) 1] :
          (e / 4) * ((j + 1 : ℕ) : ℝ) ^ 2 ≤ Real.exp ((e / 4) * ((j + 1 : ℕ) : ℝ) ^ 2) / Real.exp 1)
          (Real.exp_pos (-(e / 4) * ((j + 1 : ℕ) : ℝ) ^ 2)).le
        have hcan : Real.exp ((e / 4) * ((j + 1 : ℕ) : ℝ) ^ 2) / Real.exp 1 *
            Real.exp (-(e / 4) * ((j + 1 : ℕ) : ℝ) ^ 2) = 1 / Real.exp 1 := by
          rw [div_mul_eq_mul_div, ← Real.exp_add]; simp
        have h2 : (e / 4) * ((j + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-(e / 4) * ((j + 1 : ℕ) : ℝ) ^ 2) ≤ 1 / Real.exp 1 := by
          linarith
        calc ((j + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-(e / 4) * ((j + 1 : ℕ) : ℝ) ^ 2)
            = ((e / 4) * ((j + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-(e / 4) * ((j + 1 : ℕ) : ℝ) ^ 2)) / (e / 4) := by
              field_simp [ne_of_gt he]
          _ ≤ (1 / Real.exp 1) / (e / 4) := div_le_div_of_nonneg_right h2 (by linarith)
          _ = 4 / (e * Real.exp 1) := by ring
      have heq_e : Real.exp (-(e / 2) * ((j + 1 : ℕ) : ℝ) ^ 2) =
          Real.exp (-(e / 4) * ((j + 1 : ℕ) : ℝ) ^ 2) * Real.exp (-(e / 4) * ((j + 1 : ℕ) : ℝ) ^ 2) := by
        rw [← Real.exp_add]; congr 1; ring
      have hdrop : Real.exp (-(e / 4) * ((j + 1 : ℕ) : ℝ) ^ 2) ≤ Real.exp (-(e / 4) * (j : ℝ) ^ 2) := by
        apply Real.exp_le_exp.mpr; push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) j]
      rw [heq_e, ← mul_assoc]
      exact mul_le_mul hpeak hdrop (Real.exp_pos _).le (by positivity)
    have hbd1 : ∑' j : ℕ, ((j + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-e * ((j + 1 : ℕ) : ℝ) ^ 2) ≤
        Real.sqrt (Real.pi / e) / (4 * e) + 2 / (e * Real.exp 1) := by
      have h := sum_sq_exp_neg_mul_sq_le_tight he
      have hs := (summable_exp_neg_mul_nat_sq (by linarith : 0 < e / 2)).mul_left (2 / (e * Real.exp 1))
      have hfull : ∑' m : ℕ, (m : ℝ) ^ 2 * Real.exp (-e * (m : ℝ) ^ 2) =
          ∑' j : ℕ, ((j + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-e * ((j + 1 : ℕ) : ℝ) ^ 2) := by
        have hsm : Summable (fun m : ℕ => (m : ℝ) ^ 2 * Real.exp (-e * (m : ℝ) ^ 2)) :=
          (summable_nat_add_iff (f := fun m : ℕ => (m : ℝ) ^ 2 * Real.exp (-e * (m : ℝ) ^ 2)) 1).mp hs_m2
        rw [hsm.tsum_eq_zero_add]; simp
      linarith
    have hbd2 : ∑' j : ℕ, ((j + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-(e / 2) * ((j + 1 : ℕ) : ℝ) ^ 2) ≤
        Real.sqrt (Real.pi / (e / 2)) / (2 * e) + 4 / (e * Real.exp 1) := by
      have h := sum_sq_exp_neg_mul_sq_le_tight (by linarith : 0 < e / 2)
      have hfull : ∑' m : ℕ, (m : ℝ) ^ 2 * Real.exp (-(e / 2) * (m : ℝ) ^ 2) =
          ∑' j : ℕ, ((j + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-(e / 2) * ((j + 1 : ℕ) : ℝ) ^ 2) := by
        have hsm : Summable (fun m : ℕ => (m : ℝ) ^ 2 * Real.exp (-(e / 2) * (m : ℝ) ^ 2)) :=
          (summable_nat_add_iff (f := fun m : ℕ => (m : ℝ) ^ 2 * Real.exp (-(e / 2) * (m : ℝ) ^ 2)) 1).mp hs_m2h
        rw [hsm.tsum_eq_zero_add]; simp
      rw [show 4 * (e / 2) = 2 * e by ring, show 2 / ((e / 2) * Real.exp 1) = 4 / (e * Real.exp 1) by ring] at h
      linarith
    calc ∑' j : ℕ, ((j + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-e * ((j + 1 : ℕ) : ℝ) ^ 2) /
            (1 + Real.exp (-e * ((2 * j + 1 : ℕ) : ℝ)))
        ≤ ∑' j : ℕ, ((3 / 4 : ℝ) * (((j + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-e * ((j + 1 : ℕ) : ℝ) ^ 2)) +
            (1 / 4 : ℝ) * (100000 * e ^ 4 * (((j + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-(e / 2) * ((j + 1 : ℕ) : ℝ) ^ 2)))) :=
          hs_d1.tsum_le_tsum hpt ((hs_m2.mul_left _).add ((hs_m2h.mul_left _).mul_left _))
      _ = (3 / 4 : ℝ) * ∑' j : ℕ, ((j + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-e * ((j + 1 : ℕ) : ℝ) ^ 2) +
          (1 / 4 : ℝ) * (100000 * e ^ 4 * ∑' j : ℕ, ((j + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-(e / 2) * ((j + 1 : ℕ) : ℝ) ^ 2)) := by
          rw [(hs_m2.mul_left _).tsum_add ((hs_m2h.mul_left _).mul_left _), tsum_mul_left, tsum_mul_left, tsum_mul_left]
      _ ≤ _ := by
          have := mul_le_mul_of_nonneg_left hbd1 (by norm_num : (0 : ℝ) ≤ 3 / 4)
          have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hbd2 (by positivity : (0 : ℝ) ≤ 100000 * e ^ 4)) (by norm_num : (0 : ℝ) ≤ 1 / 4)
          linarith
  have hsum_e0 : ∑' j : ℕ, Real.exp (-e * ((j + 1 : ℕ) : ℝ) ^ 2) ≤ Real.sqrt (Real.pi / e) / 2 :=
    Real.tsum_le_of_sum_range_le (fun _ => (Real.exp_pos _).le) (sum_exp_neg_mul_sq_le_integral he)
  rw [norm_mul, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num]
  have htot_diff : ∑' j : ℕ, ‖h j - h (j + 1)‖ ≤
      (4 * (1 + K ^ 2) * e ^ 2 * Real.exp e / c) *
        ((3 / 4 : ℝ) * (Real.sqrt (Real.pi / e) / (4 * e) + 2 / (e * Real.exp 1)) +
         (1 / 4 : ℝ) * (100000 * e ^ 4 * (Real.sqrt (Real.pi / (e / 2)) / (2 * e) + 4 / (e * Real.exp 1)))) +
      (az * Real.exp (2 * e) / c ^ 2) * (Real.sqrt (Real.pi / e) / 2) := by
    calc ∑' j : ℕ, ‖h j - h (j + 1)‖
        ≤ ∑' j : ℕ, ((4 * (1 + K ^ 2) * e ^ 2 * Real.exp e / c) *
            (((j + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-e * ((j + 1 : ℕ) : ℝ) ^ 2) /
              (1 + Real.exp (-e * ((2 * j + 1 : ℕ) : ℝ)))) +
          (az * Real.exp (2 * e) / c ^ 2) * Real.exp (-e * ((j + 1 : ℕ) : ℝ) ^ 2)) :=
          (hs_dom.of_nonneg_of_le (fun _ => norm_nonneg _) hdiff_bd).tsum_le_tsum hdiff_bd hs_dom
      _ = (4 * (1 + K ^ 2) * e ^ 2 * Real.exp e / c) *
            ∑' j : ℕ, ((j + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-e * ((j + 1 : ℕ) : ℝ) ^ 2) /
              (1 + Real.exp (-e * ((2 * j + 1 : ℕ) : ℝ))) +
          (az * Real.exp (2 * e) / c ^ 2) * ∑' j : ℕ, Real.exp (-e * ((j + 1 : ℕ) : ℝ) ^ 2) := by
          rw [(hs_d1.mul_left _).tsum_add (hs_e0.mul_left _), tsum_mul_left, tsum_mul_left]
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hsum_d1 (by positivity))
          (mul_le_mul_of_nonneg_left hsum_e0 (by positivity))
  linarith

lemma R_eval_eq_S1_add_S2 {z : ℂ} (hz : 0 < z.re) :
    R_eval z =
      (1 / 2 : ℂ) * (∑' j : ℕ, (-1 : ℂ) ^ j * Complex.exp (-z * ((j * (j + 2) : ℕ) : ℂ))) +
      (1 / 2 : ℂ) * (∑' j : ℕ, (-1 : ℂ) ^ j * (Complex.exp (-z * ((j * (j + 2) : ℕ) : ℂ)) *
        ((1 - Complex.exp (-z * ((2 * j + 1 : ℕ) : ℂ))) / (1 + Complex.exp (-z * ((2 * j + 1 : ℕ) : ℂ)))))) := by
  have h1 : Summable (fun j : ℕ => (-1 : ℂ) ^ j * Complex.exp (-z * ((j * (j + 2) : ℕ) : ℂ))) := by
    refine Summable.of_norm_bounded (summable_exp_neg_mul_nat_sq hz) ?_
    intro j; rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_cexp_neg_mul_nat]
    apply Real.exp_le_exp.mpr; push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) j]
  have h2 : Summable (fun j : ℕ => (-1 : ℂ) ^ j * (Complex.exp (-z * ((j * (j + 2) : ℕ) : ℂ)) *
      ((1 - Complex.exp (-z * ((2 * j + 1 : ℕ) : ℂ))) / (1 + Complex.exp (-z * ((2 * j + 1 : ℕ) : ℂ)))))) := by
    have hden_pos : 0 < 1 - Real.exp (-z.re) := by
      have := Real.exp_lt_one_iff.mpr (by linarith : -z.re < 0); linarith
    refine Summable.of_norm_bounded ((summable_exp_neg_mul_nat_sq hz).mul_left (2 / (1 - Real.exp (-z.re)))) ?_
    intro j; rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_mul, norm_div, norm_cexp_neg_mul_nat]
    have hexp : Real.exp (-z.re * ((j * (j + 2) : ℕ) : ℝ)) ≤ Real.exp (-z.re * (j : ℝ) ^ 2) := by
      apply Real.exp_le_exp.mpr; push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) j]
    have hnum : ‖1 - Complex.exp (-z * ((2 * j + 1 : ℕ) : ℂ))‖ ≤ 2 := by
      refine le_trans (norm_sub_le _ _) ?_
      rw [norm_one, norm_cexp_neg_mul_nat]
      linarith [Real.exp_le_one_iff.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) (2 * j + 1)] : -z.re * ((2 * j + 1 : ℕ) : ℝ) ≤ 0)]
    have hden : 1 - Real.exp (-z.re) ≤ ‖1 + Complex.exp (-z * ((2 * j + 1 : ℕ) : ℂ))‖ := by
      have hd := norm_sub_norm_le (1 : ℂ) (-Complex.exp (-z * ((2 * j + 1 : ℕ) : ℂ)))
      rw [sub_neg_eq_add, norm_one, norm_neg, norm_cexp_neg_mul_nat] at hd
      have hle : Real.exp (-z.re * ((2 * j + 1 : ℕ) : ℝ)) ≤ Real.exp (-z.re) := by
        apply Real.exp_le_exp.mpr; push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) j]
      linarith
    have hdiv := div_le_div₀ (by norm_num) hnum hden_pos hden
    calc Real.exp (-z.re * ((j * (j + 2) : ℕ) : ℝ)) *
          (‖1 - Complex.exp (-z * ((2 * j + 1 : ℕ) : ℂ))‖ / ‖1 + Complex.exp (-z * ((2 * j + 1 : ℕ) : ℂ))‖)
        ≤ Real.exp (-z.re * (j : ℝ) ^ 2) * (2 / (1 - Real.exp (-z.re))) :=
          mul_le_mul hexp hdiv (by positivity) (Real.exp_pos _).le
      _ = (2 / (1 - Real.exp (-z.re))) * Real.exp (-z.re * (j : ℝ) ^ 2) := by ring
  rw [← mul_add, ← h1.tsum_add h2, ← tsum_mul_left]
  unfold R_eval; apply tsum_congr; intro j
  have hpos : 0 < (z * ((2 * j + 1 : ℕ) : ℂ)).re := by
    have : (z * ((2 * j + 1 : ℕ) : ℂ)).re = z.re * ((2 * j + 1 : ℕ) : ℝ) := by simp
    rw [this]; positivity
  have hne : 1 + Complex.exp (-z * ((2 * j + 1 : ℕ) : ℂ)) ≠ 0 := by
    intro h0; have := one_add_cexp_re_pos hpos
    rw [show -(z * ((2 * j + 1 : ℕ) : ℂ)) = -z * ((2 * j + 1 : ℕ) : ℂ) by ring, h0] at this; simp at this
  have hne' : (1 : ℂ) + Complex.exp (-(z * ((2 * j + 1 : ℕ) : ℂ))) ≠ 0 := by
    have heq : -(z * ((2 * j + 1 : ℕ) : ℂ)) = -z * ((2 * j + 1 : ℕ) : ℂ) := by ring
    rwa [heq]
  field_simp [hne']
  ring

lemma R_eval_near_zero_small {e θ : ℝ} (he : 0 < e) (he_hi : e ≤ 0.00642) (hθ : |θ| ≤ e / 4) :
    ‖R_eval ⟨e, θ⟩ - (1 / 4 : ℂ)‖ ≤ 8 / 100 := by
  have hθ1 : |θ| ≤ e := le_trans hθ (by linarith)
  have hS1 := R_eval_S1_approx he he_hi hθ1
  have hS2 := R_eval_S2_bound he he_hi (K := 1 / 4) (c := 7 / 8)
    (by norm_num) (by norm_num) (by linarith : |θ| ≤ 1 / 4 * e) (by norm_num)
    (fun {u v} hu hv => norm_one_add_cexp_neg_ge_small hu (by linarith : |v| ≤ u / 4))
  rw [R_eval_eq_S1_add_S2 (z := ⟨e, θ⟩) he]
  rw [show ∀ (a b : ℂ), a + b - 1 / 4 = (a - 1 / 4) + b from fun _ _ => by ring]
  refine le_trans (norm_add_le _ _) ?_
  have hnum : (1 / 4 : ℝ) * (Real.sqrt (1 + (1 / 4 : ℝ) ^ 2) * e / (7 / 8) +
        (4 * (1 + (1 / 4 : ℝ) ^ 2) * e ^ 2 * Real.exp e / (7 / 8)) *
          ((3 / 4 : ℝ) * (Real.sqrt (Real.pi / e) / (4 * e) + 2 / (e * Real.exp 1)) +
           (1 / 4 : ℝ) * (100000 * e ^ 4 * (Real.sqrt (Real.pi / (e / 2)) / (2 * e) + 4 / (e * Real.exp 1)))) +
        (Real.sqrt (1 + (1 / 4 : ℝ) ^ 2) * e * Real.exp (2 * e) / (7 / 8) ^ 2) *
          (Real.sqrt (Real.pi / e) / 2)) ≤ 75 / 1000 := by
    have hsn : Real.sqrt e ≤ 0.0802 := by nlinarith [Real.sq_sqrt he.le, Real.sqrt_nonneg e]
    have hsq17 : Real.sqrt (1 + (1 / 4 : ℝ) ^ 2) ≤ 1.04 := by
      have : 1 + (1 / 4 : ℝ) ^ 2 = 17 / 16 := by norm_num
      rw [this]; nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 17 / 16), Real.sqrt_nonneg (17 / 16)]
    have hsp : Real.sqrt Real.pi ≤ 1.773 := by
      nlinarith [Real.pi_lt_d4, Real.sq_sqrt Real.pi_pos.le, Real.sqrt_nonneg Real.pi]
    have hsp2 : Real.sqrt (2 * Real.pi) ≤ 2.507 := by
      nlinarith [Real.pi_lt_d4, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 * Real.pi), Real.sqrt_nonneg (2 * Real.pi)]
    have he_exp : Real.exp e ≤ 1.007 := by
      have := Real.exp_bound (x := e) (by rw [abs_of_pos he]; linarith) (by norm_num : 0 < 2)
      simp [Finset.sum_range_succ, Nat.factorial] at this
      have hsq : e ^ 2 ≤ 0.0001 := by nlinarith
      linarith [(abs_le.mp this).2]
    have h2e_exp : Real.exp (2 * e) ≤ 1.014 := by
      have hpos2 : 0 < 2 * e := by linarith
      have := Real.exp_bound (x := 2 * e) (by rw [abs_of_pos hpos2]; linarith) (by norm_num : 0 < 2)
      simp [Finset.sum_range_succ, Nat.factorial] at this
      rw [abs_of_pos he] at this
      have hsq : (2 * e) ^ 2 ≤ 0.0002 := by
        have hm := mul_le_mul (by linarith : 2 * e ≤ 0.013) (by linarith : 2 * e ≤ 0.013) hpos2.le (by norm_num)
        linarith [sq (2 * e)]
      have hb := (abs_le.mp this).2
      linarith
    have he1_gt : (2.71 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hterm1 : Real.sqrt (1 + (1 / 4 : ℝ) ^ 2) * e / (7 / 8) ≤ 0.008 := by
      have := mul_le_mul hsq17 he_hi he.le (by norm_num : (0 : ℝ) ≤ 1.04)
      linarith
    have hm2_1 : Real.sqrt (Real.pi / e) / (4 * e) + 2 / (e * Real.exp 1) ≤ (0.504) / (e * Real.sqrt e) := by
      rw [Real.sqrt_div Real.pi_pos.le]
      have h1 : Real.sqrt Real.pi / Real.sqrt e / (4 * e) = (Real.sqrt Real.pi / 4) / (e * Real.sqrt e) := by
        field_simp [ne_of_gt he, ne_of_gt (Real.sqrt_pos.mpr he)]
      have h2 : 2 / (e * Real.exp 1) = (2 * Real.sqrt e / Real.exp 1) / (e * Real.sqrt e) := by
        field_simp [ne_of_gt he, ne_of_gt (Real.sqrt_pos.mpr he), ne_of_gt (Real.exp_pos 1)]
      have h3 : 2 * Real.sqrt e / Real.exp 1 ≤ 0.06 := by rw [div_le_iff₀ (Real.exp_pos 1)]; linarith
      rw [h1, h2, ← add_div]
      exact div_le_div_of_nonneg_right (by linarith only [hsp, hsp2, h3]) (by positivity)
    have hm2_2 : Real.sqrt (Real.pi / (e / 2)) / (2 * e) + 4 / (e * Real.exp 1) ≤ (1.38) / (e * Real.sqrt e) := by
      rw [show Real.pi / (e / 2) = 2 * Real.pi / e by ring, Real.sqrt_div (by positivity)]
      have h1 : Real.sqrt (2 * Real.pi) / Real.sqrt e / (2 * e) = (Real.sqrt (2 * Real.pi) / 2) / (e * Real.sqrt e) := by
        field_simp [ne_of_gt he, ne_of_gt (Real.sqrt_pos.mpr he)]
      have h2 : 4 / (e * Real.exp 1) = (4 * Real.sqrt e / Real.exp 1) / (e * Real.sqrt e) := by
        field_simp [ne_of_gt he, ne_of_gt (Real.sqrt_pos.mpr he), ne_of_gt (Real.exp_pos 1)]
      have h3 : 4 * Real.sqrt e / Real.exp 1 ≤ 0.12 := by rw [div_le_iff₀ (Real.exp_pos 1)]; linarith
      rw [h1, h2, ← add_div]
      exact div_le_div_of_nonneg_right (by linarith only [hsp, hsp2, h3]) (by positivity)
    have hmul_e : e ^ 2 * (1 / (e * Real.sqrt e)) = Real.sqrt e := by
      have hsq : Real.sqrt e * Real.sqrt e = e := Real.mul_self_sqrt he.le
      have hne_s : Real.sqrt e ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr he)
      field_simp [ne_of_gt he, hne_s]; rw [sq]; exact hsq.symm
    have hterm2 : (4 * (1 + (1 / 4 : ℝ) ^ 2) * e ^ 2 * Real.exp e / (7 / 8)) *
          ((3 / 4 : ℝ) * (Real.sqrt (Real.pi / e) / (4 * e) + 2 / (e * Real.exp 1)) +
           (1 / 4 : ℝ) * (100000 * e ^ 4 * (Real.sqrt (Real.pi / (e / 2)) / (2 * e) + 4 / (e * Real.exp 1)))) ≤ 0.16 := by
      have hbr : (3 / 4 : ℝ) * (Real.sqrt (Real.pi / e) / (4 * e) + 2 / (e * Real.exp 1)) +
          (1 / 4 : ℝ) * (100000 * e ^ 4 * (Real.sqrt (Real.pi / (e / 2)) / (2 * e) + 4 / (e * Real.exp 1))) ≤
          0.38 / (e * Real.sqrt e) := by
        have he2 : e ^ 2 ≤ 0.000042 := by
          have hm := mul_le_mul he_hi he_hi he.le (by norm_num)
          have hsq : e ^ 2 = e * e := sq e
          linarith only [hm, hsq]
        have he4 : 100000 * e ^ 4 ≤ 0.00018 := by
          have hm := mul_le_mul he2 he2 (sq_nonneg e) (by norm_num)
          have h4 : e ^ 4 = e ^ 2 * e ^ 2 := by ring
          linarith only [hm, h4]
        have h1 : (3 / 4 : ℝ) * (Real.sqrt (Real.pi / e) / (4 * e) + 2 / (e * Real.exp 1)) ≤ 0.379 / (e * Real.sqrt e) :=
          calc (3 / 4 : ℝ) * (Real.sqrt (Real.pi / e) / (4 * e) + 2 / (e * Real.exp 1))
              ≤ (3 / 4 : ℝ) * (0.504 / (e * Real.sqrt e)) :=
                mul_le_mul_of_nonneg_left hm2_1 (by norm_num)
            _ = 0.378 / (e * Real.sqrt e) := by ring
            _ ≤ 0.379 / (e * Real.sqrt e) := div_le_div_of_nonneg_right (by norm_num) (by positivity)
        have h2 : (1 / 4 : ℝ) * (100000 * e ^ 4 * (Real.sqrt (Real.pi / (e / 2)) / (2 * e) + 4 / (e * Real.exp 1))) ≤ 0.0002 / (e * Real.sqrt e) :=
          calc (1 / 4 : ℝ) * (100000 * e ^ 4 * (Real.sqrt (Real.pi / (e / 2)) / (2 * e) + 4 / (e * Real.exp 1)))
              ≤ (1 / 4 : ℝ) * (0.00018 * (1.38 / (e * Real.sqrt e))) :=
                mul_le_mul_of_nonneg_left (mul_le_mul he4 hm2_2 (by positivity) (by norm_num)) (by norm_num)
            _ = 0.0000621 / (e * Real.sqrt e) := by ring
            _ ≤ 0.0002 / (e * Real.sqrt e) := div_le_div_of_nonneg_right (by norm_num) (by positivity)
        have hrhs : 0.379 / (e * Real.sqrt e) + 0.0002 / (e * Real.sqrt e) ≤ 0.38 / (e * Real.sqrt e) := by
          rw [← add_div]; exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
        exact le_trans (add_le_add h1 h2) hrhs
      have hfac : 4 * (1 + (1 / 4 : ℝ) ^ 2) * e ^ 2 * Real.exp e / (7 / 8) ≤
          4 * (17 / 16 : ℝ) * e ^ 2 * 1.007 / (7 / 8) := by
        have h1 : (1 + (1 / 4 : ℝ) ^ 2) = (17 / 16 : ℝ) := by norm_num
        rw [h1]
        have hm := mul_le_mul_of_nonneg_left he_exp (by positivity : 0 ≤ 4 * (17 / 16 : ℝ) * e ^ 2)
        exact div_le_div_of_nonneg_right hm (by norm_num)
      calc (4 * (1 + (1 / 4 : ℝ) ^ 2) * e ^ 2 * Real.exp e / (7 / 8)) * _
          ≤ (4 * (17 / 16 : ℝ) * e ^ 2 * 1.007 / (7 / 8)) * (0.38 / (e * Real.sqrt e)) :=
            mul_le_mul hfac hbr (by positivity) (by positivity)
        _ = (4 * (17 / 16 : ℝ) * 1.007 / (7 / 8) * 0.38) * (e ^ 2 * (1 / (e * Real.sqrt e))) := by ring
        _ = (4 * (17 / 16 : ℝ) * 1.007 / (7 / 8) * 0.38) * Real.sqrt e := by rw [hmul_e]
        _ ≤ (4 * (17 / 16 : ℝ) * 1.007 / (7 / 8) * 0.38) * 0.0802 :=
            mul_le_mul_of_nonneg_left hsn (by norm_num)
        _ ≤ 0.16 := by norm_num
    have hterm3 : (Real.sqrt (1 + (1 / 4 : ℝ) ^ 2) * e * Real.exp (2 * e) / (7 / 8) ^ 2) *
          (Real.sqrt (Real.pi / e) / 2) ≤ 0.105 := by
      have hmul3 : e * Real.sqrt (Real.pi / e) = Real.sqrt Real.pi * Real.sqrt e := by
        rw [Real.sqrt_div Real.pi_pos.le]
        have hsq : Real.sqrt e * Real.sqrt e = e := Real.mul_self_sqrt he.le
        have hne_s : Real.sqrt e ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr he)
        field_simp [hne_s]; rw [sq]; exact hsq.symm
      have hf1 : Real.sqrt (1 + (1 / 4 : ℝ) ^ 2) * Real.exp (2 * e) / (2 * (7 / 8) ^ 2) ≤
          1.04 * 1.014 / (2 * (7 / 8) ^ 2) :=
        div_le_div_of_nonneg_right
          (mul_le_mul hsq17 h2e_exp (Real.exp_pos _).le (by norm_num)) (by norm_num)
      have hf2 : Real.sqrt Real.pi * Real.sqrt e ≤ 1.773 * 0.0802 :=
        mul_le_mul hsp hsn (Real.sqrt_nonneg _) (by norm_num)
      calc _ = (Real.sqrt (1 + (1 / 4 : ℝ) ^ 2) * Real.exp (2 * e) / (2 * (7 / 8) ^ 2)) *
              (e * Real.sqrt (Real.pi / e)) := by ring
        _ = (Real.sqrt (1 + (1 / 4 : ℝ) ^ 2) * Real.exp (2 * e) / (2 * (7 / 8) ^ 2)) *
              (Real.sqrt Real.pi * Real.sqrt e) := by rw [hmul3]
        _ ≤ (1.04 * 1.014 / (2 * (7 / 8) ^ 2)) * (1.773 * 0.0802) :=
            mul_le_mul hf1 hf2 (by positivity) (by norm_num)
        _ ≤ 0.105 := by norm_num
    linarith only [hterm1, hterm2, hterm3]
  linarith only [hS1, hS2, hnum]

lemma R_eval_near_zero_le {e θ : ℝ} (he : 0 < e) (he_hi : e ≤ 0.00642) (hθ : |θ| ≤ e) :
    ‖R_eval ⟨e, θ⟩‖ ≤ 45 / 100 := by
  have hS1 := R_eval_S1_approx he he_hi hθ
  have hS2 := R_eval_S2_bound he he_hi (K := 1) (c := 3 / 5)
    (by norm_num) (by norm_num) (by simpa using hθ) (by norm_num)
    (fun hu hv => norm_one_add_cexp_neg_ge_cone hu (by simpa using hv))
  rw [R_eval_eq_S1_add_S2 (z := ⟨e, θ⟩) he]
  have hS1_norm : ‖(1 / 2 : ℂ) * (∑' j : ℕ, (-1 : ℂ) ^ j * Complex.exp (-(⟨e, θ⟩ : ℂ) * ((j * (j + 2) : ℕ) : ℂ)))‖ ≤ 255 / 1000 := by
    have htri := norm_add_le
      ((1 / 2 : ℂ) * (∑' j : ℕ, (-1 : ℂ) ^ j * Complex.exp (-(⟨e, θ⟩ : ℂ) * ((j * (j + 2) : ℕ) : ℂ))) - (1 / 4 : ℂ))
      (1 / 4 : ℂ)
    rw [sub_add_cancel, show ‖(1 / 4 : ℂ)‖ = (1 / 4 : ℝ) by norm_num] at htri
    linarith
  have hnum : (1 / 4 : ℝ) * (Real.sqrt (1 + (1 : ℝ) ^ 2) * e / (3 / 5) +
        (4 * (1 + (1 : ℝ) ^ 2) * e ^ 2 * Real.exp e / (3 / 5)) *
          ((3 / 4 : ℝ) * (Real.sqrt (Real.pi / e) / (4 * e) + 2 / (e * Real.exp 1)) +
           (1 / 4 : ℝ) * (100000 * e ^ 4 * (Real.sqrt (Real.pi / (e / 2)) / (2 * e) + 4 / (e * Real.exp 1)))) +
        (Real.sqrt (1 + (1 : ℝ) ^ 2) * e * Real.exp (2 * e) / (3 / 5) ^ 2) *
          (Real.sqrt (Real.pi / e) / 2)) ≤ 19 / 100 := by
    have hsn : Real.sqrt e ≤ 0.0802 := by nlinarith [Real.sq_sqrt he.le, Real.sqrt_nonneg e]
    have hsq2 : Real.sqrt (1 + (1 : ℝ) ^ 2) ≤ 1.42 := by
      have : 1 + (1 : ℝ) ^ 2 = 2 := by norm_num
      rw [this]; nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
    have hsp : Real.sqrt Real.pi ≤ 1.773 := by
      nlinarith [Real.pi_lt_d4, Real.sq_sqrt Real.pi_pos.le, Real.sqrt_nonneg Real.pi]
    have hsp2 : Real.sqrt (2 * Real.pi) ≤ 2.507 := by
      nlinarith [Real.pi_lt_d4, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 * Real.pi), Real.sqrt_nonneg (2 * Real.pi)]
    have he_exp : Real.exp e ≤ 1.007 := by
      have := Real.exp_bound (x := e) (by rw [abs_of_pos he]; linarith) (by norm_num : 0 < 2)
      simp [Finset.sum_range_succ, Nat.factorial] at this
      have hsq : e ^ 2 ≤ 0.0001 := by nlinarith
      linarith [(abs_le.mp this).2]
    have h2e_exp : Real.exp (2 * e) ≤ 1.014 := by
      have hpos2 : 0 < 2 * e := by linarith
      have := Real.exp_bound (x := 2 * e) (by rw [abs_of_pos hpos2]; linarith) (by norm_num : 0 < 2)
      simp [Finset.sum_range_succ, Nat.factorial] at this
      rw [abs_of_pos he] at this
      have hsq : (2 * e) ^ 2 ≤ 0.0002 := by
        have hm := mul_le_mul (by linarith : 2 * e ≤ 0.013) (by linarith : 2 * e ≤ 0.013) hpos2.le (by norm_num)
        linarith [sq (2 * e)]
      have hb := (abs_le.mp this).2
      linarith
    have he1_gt : (2.71 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hm2_1 : Real.sqrt (Real.pi / e) / (4 * e) + 2 / (e * Real.exp 1) ≤ (0.504) / (e * Real.sqrt e) := by
      rw [Real.sqrt_div Real.pi_pos.le]
      have h1 : Real.sqrt Real.pi / Real.sqrt e / (4 * e) = (Real.sqrt Real.pi / 4) / (e * Real.sqrt e) := by
        field_simp [ne_of_gt he, ne_of_gt (Real.sqrt_pos.mpr he)]
      have h2 : 2 / (e * Real.exp 1) = (2 * Real.sqrt e / Real.exp 1) / (e * Real.sqrt e) := by
        field_simp [ne_of_gt he, ne_of_gt (Real.sqrt_pos.mpr he), ne_of_gt (Real.exp_pos 1)]
      have h3 : 2 * Real.sqrt e / Real.exp 1 ≤ 0.06 := by rw [div_le_iff₀ (Real.exp_pos 1)]; linarith
      rw [h1, h2, ← add_div]
      exact div_le_div_of_nonneg_right (by linarith only [hsp, hsp2, h3]) (by positivity)
    have hm2_2 : Real.sqrt (Real.pi / (e / 2)) / (2 * e) + 4 / (e * Real.exp 1) ≤ (1.38) / (e * Real.sqrt e) := by
      rw [show Real.pi / (e / 2) = 2 * Real.pi / e by ring, Real.sqrt_div (by positivity)]
      have h1 : Real.sqrt (2 * Real.pi) / Real.sqrt e / (2 * e) = (Real.sqrt (2 * Real.pi) / 2) / (e * Real.sqrt e) := by
        field_simp [ne_of_gt he, ne_of_gt (Real.sqrt_pos.mpr he)]
      have h2 : 4 / (e * Real.exp 1) = (4 * Real.sqrt e / Real.exp 1) / (e * Real.sqrt e) := by
        field_simp [ne_of_gt he, ne_of_gt (Real.sqrt_pos.mpr he), ne_of_gt (Real.exp_pos 1)]
      have h3 : 4 * Real.sqrt e / Real.exp 1 ≤ 0.12 := by rw [div_le_iff₀ (Real.exp_pos 1)]; linarith
      rw [h1, h2, ← add_div]
      exact div_le_div_of_nonneg_right (by linarith only [hsp, hsp2, h3]) (by positivity)
    have hmul_e : e ^ 2 * (1 / (e * Real.sqrt e)) = Real.sqrt e := by
      have hsq : Real.sqrt e * Real.sqrt e = e := Real.mul_self_sqrt he.le
      have hne_s : Real.sqrt e ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr he)
      field_simp [ne_of_gt he, hne_s]; rw [sq]; exact hsq.symm
    have hmul3 : e * Real.sqrt (Real.pi / e) = Real.sqrt Real.pi * Real.sqrt e := by
      rw [Real.sqrt_div Real.pi_pos.le]
      have hsq : Real.sqrt e * Real.sqrt e = e := Real.mul_self_sqrt he.le
      have hne_s : Real.sqrt e ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr he)
      field_simp [hne_s]; rw [sq]; exact hsq.symm
    have hterm2 : (4 * (1 + (1 : ℝ) ^ 2) * e ^ 2 * Real.exp e / (3 / 5)) *
          ((3 / 4 : ℝ) * (Real.sqrt (Real.pi / e) / (4 * e) + 2 / (e * Real.exp 1)) +
           (1 / 4 : ℝ) * (100000 * e ^ 4 * (Real.sqrt (Real.pi / (e / 2)) / (2 * e) + 4 / (e * Real.exp 1)))) ≤ 0.42 := by
      have hbr : (3 / 4 : ℝ) * (Real.sqrt (Real.pi / e) / (4 * e) + 2 / (e * Real.exp 1)) +
          (1 / 4 : ℝ) * (100000 * e ^ 4 * (Real.sqrt (Real.pi / (e / 2)) / (2 * e) + 4 / (e * Real.exp 1))) ≤
          0.38 / (e * Real.sqrt e) := by
        have he2 : e ^ 2 ≤ 0.000042 := by
          have hm := mul_le_mul he_hi he_hi he.le (by norm_num)
          have hsq : e ^ 2 = e * e := sq e
          linarith only [hm, hsq]
        have he4 : 100000 * e ^ 4 ≤ 0.00018 := by
          have hm := mul_le_mul he2 he2 (sq_nonneg e) (by norm_num)
          have h4 : e ^ 4 = e ^ 2 * e ^ 2 := by ring
          linarith only [hm, h4]
        have h1 : (3 / 4 : ℝ) * (Real.sqrt (Real.pi / e) / (4 * e) + 2 / (e * Real.exp 1)) ≤ 0.379 / (e * Real.sqrt e) :=
          calc (3 / 4 : ℝ) * (Real.sqrt (Real.pi / e) / (4 * e) + 2 / (e * Real.exp 1))
              ≤ (3 / 4 : ℝ) * (0.504 / (e * Real.sqrt e)) :=
                mul_le_mul_of_nonneg_left hm2_1 (by norm_num)
            _ = 0.378 / (e * Real.sqrt e) := by ring
            _ ≤ 0.379 / (e * Real.sqrt e) := div_le_div_of_nonneg_right (by norm_num) (by positivity)
        have h2 : (1 / 4 : ℝ) * (100000 * e ^ 4 * (Real.sqrt (Real.pi / (e / 2)) / (2 * e) + 4 / (e * Real.exp 1))) ≤ 0.0002 / (e * Real.sqrt e) :=
          calc (1 / 4 : ℝ) * (100000 * e ^ 4 * (Real.sqrt (Real.pi / (e / 2)) / (2 * e) + 4 / (e * Real.exp 1)))
              ≤ (1 / 4 : ℝ) * (0.00018 * (1.38 / (e * Real.sqrt e))) :=
                mul_le_mul_of_nonneg_left (mul_le_mul he4 hm2_2 (by positivity) (by norm_num)) (by norm_num)
            _ = 0.0000621 / (e * Real.sqrt e) := by ring
            _ ≤ 0.0002 / (e * Real.sqrt e) := div_le_div_of_nonneg_right (by norm_num) (by positivity)
        have hrhs : 0.379 / (e * Real.sqrt e) + 0.0002 / (e * Real.sqrt e) ≤ 0.38 / (e * Real.sqrt e) := by
          rw [← add_div]; exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
        exact le_trans (add_le_add h1 h2) hrhs
      have hfac : 4 * (1 + (1 : ℝ) ^ 2) * e ^ 2 * Real.exp e / (3 / 5) ≤
          4 * 2 * e ^ 2 * 1.007 / (3 / 5) := by
        have h1 : (1 + (1 : ℝ) ^ 2) = (2 : ℝ) := by norm_num
        rw [h1]
        have hm := mul_le_mul_of_nonneg_left he_exp (by positivity : 0 ≤ 4 * (2 : ℝ) * e ^ 2)
        exact div_le_div_of_nonneg_right hm (by norm_num)
      calc (4 * (1 + (1 : ℝ) ^ 2) * e ^ 2 * Real.exp e / (3 / 5)) * _
          ≤ (4 * 2 * e ^ 2 * 1.007 / (3 / 5)) * (0.38 / (e * Real.sqrt e)) :=
            mul_le_mul hfac hbr (by positivity) (by positivity)
        _ = (4 * 2 * 1.007 / (3 / 5) * 0.38) * (e ^ 2 * (1 / (e * Real.sqrt e))) := by ring
        _ = (4 * 2 * 1.007 / (3 / 5) * 0.38) * Real.sqrt e := by rw [hmul_e]
        _ ≤ (4 * 2 * 1.007 / (3 / 5) * 0.38) * 0.0802 :=
            mul_le_mul_of_nonneg_left hsn (by norm_num)
        _ ≤ 0.42 := by norm_num
    have hterm3 : (Real.sqrt (1 + (1 : ℝ) ^ 2) * e * Real.exp (2 * e) / (3 / 5) ^ 2) *
          (Real.sqrt (Real.pi / e) / 2) ≤ 0.29 := by
      have hf1 : Real.sqrt (1 + (1 : ℝ) ^ 2) * Real.exp (2 * e) / (2 * (3 / 5) ^ 2) ≤
          1.42 * 1.014 / (2 * (3 / 5) ^ 2) :=
        div_le_div_of_nonneg_right
          (mul_le_mul hsq2 h2e_exp (Real.exp_pos _).le (by norm_num)) (by norm_num)
      have hf2 : Real.sqrt Real.pi * Real.sqrt e ≤ 1.773 * 0.0802 :=
        mul_le_mul hsp hsn (Real.sqrt_nonneg _) (by norm_num)
      calc _ = (Real.sqrt (1 + (1 : ℝ) ^ 2) * Real.exp (2 * e) / (2 * (3 / 5) ^ 2)) *
              (e * Real.sqrt (Real.pi / e)) := by ring
        _ = (Real.sqrt (1 + (1 : ℝ) ^ 2) * Real.exp (2 * e) / (2 * (3 / 5) ^ 2)) *
              (Real.sqrt Real.pi * Real.sqrt e) := by rw [hmul3]
        _ ≤ (1.42 * 1.014 / (2 * (3 / 5) ^ 2)) * (1.773 * 0.0802) :=
            mul_le_mul hf1 hf2 (by positivity) (by norm_num)
        _ ≤ 0.29 := by norm_num
    have hterm1 : Real.sqrt (1 + (1 : ℝ) ^ 2) * e / (3 / 5) ≤ 0.02 := by
      have := mul_le_mul hsq2 he_hi he.le (by norm_num : (0 : ℝ) ≤ 1.42)
      linarith
    linarith only [hterm1, hterm2, hterm3]
  refine le_trans (norm_add_le _ _) ?_
  linarith only [hS1_norm, hS2, hnum]

end Tripod

end

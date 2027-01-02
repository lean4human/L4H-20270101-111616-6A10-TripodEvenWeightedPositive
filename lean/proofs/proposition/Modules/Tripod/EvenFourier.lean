import Tripod.EvenCircle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

open scoped BigOperators
open Filter Topology MeasureTheory

noncomputable section

namespace Tripod

/-!  Elementary decay and Gaussian tail helpers -/

private lemma cube_mul_exp_neg_le {x x0 : ℝ} (hx0 : 3 ≤ x0) (hx : x0 ≤ x) :
    x ^ 3 * Real.exp (-x) ≤ x0 ^ 3 * Real.exp (-x0) := by
  have hx0_pos : 0 < x0 := by linarith
  have h1 : x / x0 ≤ Real.exp ((x - x0) / x0) := by
    have := Real.add_one_le_exp ((x - x0) / x0)
    have heq : (x - x0) / x0 + 1 = x / x0 := by field_simp [hx0_pos.ne']; ring
    linarith
  have h3 : (x / x0) ^ 3 ≤ Real.exp (3 * ((x - x0) / x0)) := by
    calc (x / x0) ^ 3 ≤ (Real.exp ((x - x0) / x0)) ^ 3 :=
          pow_le_pow_left₀ (div_nonneg (le_trans hx0_pos.le hx) hx0_pos.le) h1 3
      _ = Real.exp (3 * ((x - x0) / x0)) := by rw [← Real.exp_nat_mul]; norm_num
  have hlin : 3 * ((x - x0) / x0) ≤ x - x0 := by
    have : 3 / x0 ≤ 1 := (div_le_one hx0_pos).mpr hx0
    calc 3 * ((x - x0) / x0) = (3 / x0) * (x - x0) := by ring
      _ ≤ 1 * (x - x0) := mul_le_mul_of_nonneg_right this (by linarith)
      _ = x - x0 := one_mul _
  have hexp : (x / x0) ^ 3 ≤ Real.exp (x - x0) := le_trans h3 (Real.exp_le_exp.mpr hlin)
  have hm := mul_le_mul_of_nonneg_right hexp (show (0 : ℝ) ≤ x0 ^ 3 * Real.exp (-x) by positivity)
  have hl : (x / x0) ^ 3 * (x0 ^ 3 * Real.exp (-x)) = x ^ 3 * Real.exp (-x) := by
    field_simp [hx0_pos.ne']
  have hr : Real.exp (x - x0) * (x0 ^ 3 * Real.exp (-x)) = x0 ^ 3 * Real.exp (-x0) := by
    rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
  linarith

private lemma sq_mul_exp_neg_le {x x0 : ℝ} (hx0 : 2 ≤ x0) (hx : x0 ≤ x) :
    x ^ 2 * Real.exp (-x) ≤ x0 ^ 2 * Real.exp (-x0) := by
  have hx0_pos : 0 < x0 := by linarith
  have h1 : x / x0 ≤ Real.exp ((x - x0) / x0) := by
    have := Real.add_one_le_exp ((x - x0) / x0)
    have heq : (x - x0) / x0 + 1 = x / x0 := by field_simp [hx0_pos.ne']; ring
    linarith
  have h2 : (x / x0) ^ 2 ≤ Real.exp (2 * ((x - x0) / x0)) := by
    calc (x / x0) ^ 2 ≤ (Real.exp ((x - x0) / x0)) ^ 2 :=
          pow_le_pow_left₀ (div_nonneg (le_trans hx0_pos.le hx) hx0_pos.le) h1 2
      _ = Real.exp (2 * ((x - x0) / x0)) := by rw [← Real.exp_nat_mul]; norm_num
  have hlin : 2 * ((x - x0) / x0) ≤ x - x0 := by
    have : 2 / x0 ≤ 1 := (div_le_one hx0_pos).mpr hx0
    calc 2 * ((x - x0) / x0) = (2 / x0) * (x - x0) := by ring
      _ ≤ 1 * (x - x0) := mul_le_mul_of_nonneg_right this (by linarith)
      _ = x - x0 := one_mul _
  have hexp : (x / x0) ^ 2 ≤ Real.exp (x - x0) := le_trans h2 (Real.exp_le_exp.mpr hlin)
  have hm := mul_le_mul_of_nonneg_right hexp (show (0 : ℝ) ≤ x0 ^ 2 * Real.exp (-x) by positivity)
  have hl : (x / x0) ^ 2 * (x0 ^ 2 * Real.exp (-x)) = x ^ 2 * Real.exp (-x) := by
    field_simp [hx0_pos.ne']
  have hr : Real.exp (x - x0) * (x0 ^ 2 * Real.exp (-x)) = x0 ^ 2 * Real.exp (-x0) := by
    rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
  linarith

private lemma integral_exp_neg_sq_tail_le {a b c : ℝ} (hc : 0 < c) (ha : 0 < a) (hab : a ≤ b) :
    ∫ t in a..b, Real.exp (-c * t ^ 2) ≤ Real.exp (-c * a ^ 2) / (2 * c * a) := by
  have hmono : ∀ t ∈ Set.Icc a b,
      Real.exp (-c * t ^ 2) ≤ (t / a) * Real.exp (-c * t ^ 2) := by
    intro t ht
    have h1 : 1 ≤ t / a := (one_le_div ha).mpr ht.1
    simpa only [one_mul] using mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
  have hderiv : ∀ t ∈ Set.uIcc a b,
      HasDerivAt (fun x : ℝ => -Real.exp (-c * x ^ 2) / (2 * c * a))
        ((t / a) * Real.exp (-c * t ^ 2)) t := by
    intro t _
    have h1 : HasDerivAt (fun x : ℝ => -c * x ^ 2) (-2 * c * t) t :=
      ((hasDerivAt_pow 2 t).const_mul (-c)).congr_deriv (by ring)
    have h2 := (h1.exp.neg).div_const (2 * c * a)
    refine h2.congr_deriv ?_
    field_simp [hc.ne', ha.ne']
  have hce : Continuous (fun t : ℝ => Real.exp (-c * t ^ 2)) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2))
  have hcte : Continuous (fun t : ℝ => (t / a) * Real.exp (-c * t ^ 2)) :=
    (continuous_id.div_const a).mul hce
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcte.intervalIntegrable a b)
  calc ∫ t in a..b, Real.exp (-c * t ^ 2)
      ≤ ∫ t in a..b, (t / a) * Real.exp (-c * t ^ 2) :=
        intervalIntegral.integral_mono_on (μ := volume) hab
          (hce.intervalIntegrable a b) (hcte.intervalIntegrable a b) hmono
    _ = -Real.exp (-c * b ^ 2) / (2 * c * a) - (-Real.exp (-c * a ^ 2) / (2 * c * a)) := hftc
    _ = Real.exp (-c * a ^ 2) / (2 * c * a) - Real.exp (-c * b ^ 2) / (2 * c * a) := by ring
    _ ≤ Real.exp (-c * a ^ 2) / (2 * c * a) := by
        linarith [show (0 : ℝ) ≤ Real.exp (-c * b ^ 2) / (2 * c * a) by positivity]

private lemma abs_arctan_le (x : ℝ) : |Real.arctan x| ≤ |x| := by
  have hpos : ∀ y : ℝ, 0 ≤ y → Real.arctan y ≤ y := by
    intro y hy
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) y,
        HasDerivAt (fun s => s - Real.arctan s) (1 - 1 / (1 + t ^ 2)) t := fun t _ =>
      (hasDerivAt_id t).sub (Real.hasDerivAt_arctan t)
    have hcont : Continuous (fun t : ℝ => 1 - 1 / (1 + t ^ 2)) :=
      continuous_const.sub (continuous_const.div (continuous_const.add (continuous_pow 2)) fun x => by positivity)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 y)
    have hnn : 0 ≤ ∫ t in (0 : ℝ)..y, (1 - 1 / (1 + t ^ 2)) :=
      intervalIntegral.integral_nonneg hy fun t _ => by
        have h1 : 1 / (1 + t ^ 2) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith [sq_nonneg t])
        linarith
    have hftc' := hftc
    simp only [Real.arctan_zero, sub_zero] at hftc'
    linarith
  rcases le_or_gt 0 x with h0 | h0
  · rw [abs_of_nonneg (Real.arctan_nonneg.mpr h0), abs_of_nonneg h0]
    exact hpos x h0
  · have := hpos (-x) (by linarith)
    rw [Real.arctan_neg] at this
    have hneg : Real.arctan x ≤ 0 := by rw [← Real.arctan_zero]; exact Real.arctan_mono h0.le
    rw [abs_of_nonpos hneg, abs_of_neg h0]
    exact this

private lemma saddle_re_im {n : ℕ} (hn : 0 < n) {e θ : ℝ} (he : 0 < e)
    (he_eq : e = Real.sqrt (a0 / (n : ℝ))) :
    let z : ℂ := ⟨e, θ⟩
    ((a0 : ℂ) / z + (n : ℂ) * z).re = 2 * a0 / e - a0 * θ ^ 2 / (e * (e ^ 2 + θ ^ 2)) ∧
    ((a0 : ℂ) / z + (n : ℂ) * z).im = a0 * θ ^ 3 / (e ^ 2 * (e ^ 2 + θ ^ 2)) := by
  intro z
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hne2 : e ^ 2 = a0 / (n : ℝ) := by
    rw [he_eq, Real.sq_sqrt (div_nonneg (by linarith [a0_gt]) hn_pos.le)]
  have hn_eq : (n : ℝ) = a0 / e ^ 2 := by
    field_simp [he.ne', hn_pos.ne'] at hne2 ⊢; linarith
  have hden : 0 < e ^ 2 + θ ^ 2 := by positivity
  constructor
  · have h1 : ((a0 : ℂ) / z).re = a0 * e / (e ^ 2 + θ ^ 2) := by
      rw [div_eq_mul_inv, Complex.re_ofReal_mul, re_inv_eq]; simp [z]; ring
    have h2 : ((n : ℂ) * z).re = (n : ℝ) * e := by simp [z]
    rw [Complex.add_re, h1, h2, hn_eq]
    field_simp [he.ne', hden.ne']; ring
  · have h1 : ((a0 : ℂ) / z).im = -a0 * θ / (e ^ 2 + θ ^ 2) := by
      rw [div_eq_mul_inv, Complex.im_ofReal_mul, im_inv_eq]; simp [z]; ring
    have h2 : ((n : ℂ) * z).im = (n : ℝ) * θ := by simp [z]
    rw [Complex.add_im, h1, h2, hn_eq]
    field_simp [he.ne', hden.ne']; ring

private lemma lead_eq_polar {e θ : ℝ} (he : 0 < e) :
    let z : ℂ := ⟨e, θ⟩
    (1 / 2 : ℂ) * (1 / (z / (2 * Real.pi)) ^ (1 / 2 : ℂ)) =
      (((1 / 2 : ℝ) * Real.sqrt (2 * Real.pi / ‖z‖) : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((-(1 / 2) * z.arg : ℝ) : ℂ)) := by
  intro z
  have hz_ne : z ≠ 0 := by intro h; have := congrArg Complex.re h; simp [z] at this; linarith
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have hq_ne : z / (2 * Real.pi : ℂ) ≠ 0 := div_ne_zero hz_ne (by exact_mod_cast h2pi_pos.ne')
  have harg_eq : (z / (2 * Real.pi : ℂ)).arg = z.arg := by
    rw [show z / (2 * Real.pi : ℂ) = ((1 / (2 * Real.pi) : ℝ) : ℂ) * z by push_cast; ring,
      Complex.arg_real_mul z (by positivity)]
  have hlog : Complex.log (z / (2 * Real.pi : ℂ)) =
      ((Real.log (‖z‖ / (2 * Real.pi)) : ℝ) : ℂ) + (z.arg : ℂ) * Complex.I := by
    rw [Complex.log, harg_eq]
    congr 2
    rw [norm_div, show ‖(2 * Real.pi : ℂ)‖ = 2 * Real.pi by
      rw [show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos h2pi_pos]]
  have hpow : (1 : ℂ) / (z / (2 * Real.pi : ℂ)) ^ (1 / 2 : ℂ) =
      Complex.exp (-(1 / 2 : ℂ) * Complex.log (z / (2 * Real.pi : ℂ))) := by
    rw [one_div, Complex.cpow_def_of_ne_zero hq_ne, ← Complex.exp_neg]; congr 1; ring
  have hexp_split : Complex.exp (-(1 / 2 : ℂ) * Complex.log (z / (2 * Real.pi : ℂ))) =
      ((Real.sqrt (2 * Real.pi / ‖z‖) : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((-(1 / 2) * z.arg : ℝ) : ℂ)) := by
    rw [hlog]
    have hsplit : -(1 / 2 : ℂ) * (((Real.log (‖z‖ / (2 * Real.pi)) : ℝ) : ℂ) + (z.arg : ℂ) * Complex.I) =
        ((-(1 / 2) * Real.log (‖z‖ / (2 * Real.pi)) : ℝ) : ℂ) +
          Complex.I * ((-(1 / 2) * z.arg : ℝ) : ℂ) := by push_cast; ring
    rw [hsplit, Complex.exp_add, ← Complex.ofReal_exp]
    congr 1; congr 1
    have hpos_r : 0 < ‖z‖ / (2 * Real.pi) := by positivity
    calc Real.exp (-(1 / 2) * Real.log (‖z‖ / (2 * Real.pi)))
        = Real.exp ((1 / 2) * Real.log (2 * Real.pi / ‖z‖)) := by
          congr 1; rw [Real.log_div h2pi_pos.ne' (norm_pos_iff.mpr hz_ne).ne',
            Real.log_div (norm_pos_iff.mpr hz_ne).ne' h2pi_pos.ne']; ring
      _ = Real.sqrt (2 * Real.pi / ‖z‖) := by
          rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (by positivity)]; ring
  rw [hpow, hexp_split]; push_cast; ring

private lemma norm_lead_bounds {e θ : ℝ} (he : 0 < e) (_hθ : |θ| ≤ e) :
    let z : ℂ := ⟨e, θ⟩
    let lead : ℂ := (1 / 2 : ℂ) * (1 / (z / (2 * Real.pi)) ^ (1 / 2 : ℂ))
    ‖lead‖ ≤ (1 / 2 : ℝ) * Real.sqrt (2 * Real.pi / e) ∧
    (|θ| ≤ e / 4 → (0.98 / 2 : ℝ) * Real.sqrt (2 * Real.pi / e) ≤ ‖lead‖) := by
  intro z lead
  have hnorm_lead : ‖lead‖ = (1 / 2 : ℝ) * Real.sqrt (2 * Real.pi / ‖z‖) := by
    dsimp only [lead]; rw [lead_eq_polar he, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2 * Real.sqrt (2 * Real.pi / ‖z‖)), Complex.norm_exp_I_mul_ofReal, mul_one]
  constructor
  · rw [hnorm_lead]
    have hge : e ≤ ‖z‖ := by
      have := Complex.re_le_norm z; simpa [z] using this
    exact mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (div_le_div_of_nonneg_left (by positivity) he hge)) (by norm_num)
  · intro hθ4
    rw [hnorm_lead]
    have hnorm_le : ‖z‖ ≤ 1.04 * e := by
      have hsq : ‖z‖ ^ 2 = e ^ 2 + θ ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [z, sq]
      have hθ2 : θ ^ 2 ≤ (e / 4) ^ 2 := by
        rw [← sq_abs θ]; exact pow_le_pow_left₀ (abs_nonneg θ) hθ4 2
      exact le_of_sq_le_sq (by nlinarith [sq_nonneg e]) (by positivity)
    have hdiv : (0.98 : ℝ) ^ 2 * (2 * Real.pi / e) ≤ 2 * Real.pi / ‖z‖ := by
      have hz_pos : 0 < ‖z‖ := by
        have := Complex.re_le_norm z; simp [z] at this; linarith
      calc (0.98 : ℝ) ^ 2 * (2 * Real.pi / e)
          = (2 * Real.pi) * ((0.98 : ℝ) ^ 2 / e) := by ring
        _ ≤ (2 * Real.pi) * (1 / (1.04 * e)) :=
            mul_le_mul_of_nonneg_left (by rw [div_le_div_iff₀ he (by positivity)]; nlinarith) (by positivity)
        _ = 2 * Real.pi / (1.04 * e) := by ring
        _ ≤ 2 * Real.pi / ‖z‖ := div_le_div_of_nonneg_left (by positivity) hz_pos hnorm_le
    have hsq : 0.98 * Real.sqrt (2 * Real.pi / e) ≤ Real.sqrt (2 * Real.pi / ‖z‖) := by
      rw [show (0.98 : ℝ) * Real.sqrt (2 * Real.pi / e) = Real.sqrt ((0.98 : ℝ) ^ 2 * (2 * Real.pi / e)) by
        rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt hdiv
    linarith

private lemma abs_arg_le_of_re_pos {e θ : ℝ} (he : 0 < e) :
    |(⟨e, θ⟩ : ℂ).arg| ≤ |θ| / e := by
  have hz_re : (⟨e, θ⟩ : ℂ).re = e := rfl
  have hz_im : (⟨e, θ⟩ : ℂ).im = θ := rfl
  have habs_lt : |(⟨e, θ⟩ : ℂ).arg| < Real.pi / 2 :=
    Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (by rw [hz_re]; exact he))
  have hlt := abs_lt.mp habs_lt
  have harg : (⟨e, θ⟩ : ℂ).arg = Real.arctan (θ / e) := by
    have htan : Real.tan (⟨e, θ⟩ : ℂ).arg = θ / e := by
      rw [Complex.tan_arg, hz_im, hz_re]
    rw [← htan, Real.arctan_tan hlt.1 hlt.2]
  rw [harg]
  calc |Real.arctan (θ / e)| ≤ |θ / e| := abs_arctan_le _
    _ = |θ| / e := by rw [abs_div, abs_of_pos he]

private lemma integrable_integrand (n : ℕ) {e : ℝ} (he : 0 < e) :
    Continuous (fun θ : ℝ =>
      (G_eval ⟨e, θ⟩ * R_eval ⟨e, θ⟩ * Complex.exp ((n : ℂ) * ⟨e, θ⟩)).re) := by
  let f : ℕ → ℝ → ℂ := fun m θ =>
    (rc (G_ser * R_ser) m : ℂ) * Complex.exp (((n : ℂ) - (m : ℂ)) * ⟨e, θ⟩)
  have hbound : ∀ m : ℕ, ∀ θ : ℝ,
      ‖f m θ‖ ≤ (|rc (G_ser * R_ser) m| * Real.exp (-e * (m : ℝ))) * Real.exp (e * (n : ℝ)) := by
    intro m θ; dsimp only [f]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
    have hre : (((n : ℂ) - (m : ℂ)) * (⟨e, θ⟩ : ℂ)).re = -e * (m : ℝ) + e * (n : ℝ) := by
      simp [Complex.mul_re]; ring
    rw [hre, Real.exp_add]; ring_nf; exact le_rfl
  have hmaj : Summable (fun m : ℕ => (|rc (G_ser * R_ser) m| * Real.exp (-e * (m : ℝ))) * Real.exp (e * (n : ℝ))) :=
    (summable_norm_G_mul_R he).mul_right _
  have hcont_f : ∀ m : ℕ, Continuous (f m) := by
    intro m; dsimp only [f]
    refine continuous_const.mul (Complex.continuous_exp.comp (continuous_const.mul ?_))
    have : (fun θ : ℝ => (⟨e, θ⟩ : ℂ)) = (fun θ : ℝ => (e : ℂ) + Complex.I * (θ : ℂ)) := by
      funext θ; apply Complex.ext <;> simp
    change Continuous (fun θ : ℝ => (⟨e, θ⟩ : ℂ))
    rw [this]; exact continuous_const.add (continuous_const.mul Complex.continuous_ofReal)
  have hcont_g : Continuous (fun θ : ℝ => ∑' m : ℕ, f m θ) :=
    continuous_tsum hcont_f hmaj hbound
  have htsum_eq : ∀ θ : ℝ,
      G_eval ⟨e, θ⟩ * R_eval ⟨e, θ⟩ * Complex.exp ((n : ℂ) * ⟨e, θ⟩) = ∑' m : ℕ, f m θ := by
    intro θ
    rw [G_mul_R_eval_eq_tsum he, ← tsum_mul_right]
    refine tsum_congr fun m => ?_
    dsimp only [f]; rw [mul_assoc, ← Complex.exp_add]; congr 2; ring
  exact Complex.continuous_re.comp (hcont_g.congr fun θ => (htsum_eq θ).symm)

/-!  5-arc uniform positivity theorem for `n ≥ 10000` -/

private noncomputable def F_ev (n : ℕ) (e θ : ℝ) : ℝ :=
  (G_eval ⟨e, θ⟩ * R_eval ⟨e, θ⟩ * Complex.exp ((n : ℂ) * ⟨e, θ⟩)).re

private lemma even_basic_params {n : ℕ} (hn : 10000 ≤ n) :
    let e := Real.sqrt (a0 / (n : ℝ))
    0 < e ∧ e ^ 2 = a0 / (n : ℝ) ∧ e ≤ 0.00642 ∧ 64 ≤ a0 / e ∧
    Real.sqrt (e / a0) ≤ 0.126 ∧ 8 ≤ Real.sqrt (a0 / e) := by
  intro e
  have hn_pos : 0 < n := by omega
  have hn_real : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have ha0_gt := a0_gt
  have ha0_lt := a0_lt
  have he : 0 < e := Real.sqrt_pos.mpr (by positivity)
  have he_sq : e ^ 2 = a0 / (n : ℝ) := Real.sq_sqrt (by positivity)
  have he_hi : e ≤ 0.00642 := by
    have : a0 / (n : ℝ) ≤ 0.00642 ^ 2 := by
      rw [div_le_iff₀ (by linarith : (0 : ℝ) < (n : ℝ))]
      nlinarith
    exact le_of_sq_le_sq (by rw [he_sq]; exact this) (by norm_num)
  have ha0_div_e : 64 ≤ a0 / e := by
    have hsq : (a0 / e) ^ 2 = a0 * (n : ℝ) := by
      rw [div_pow, he_sq]; field_simp [hn_pos.ne', (by linarith : a0 ≠ 0)]
    exact le_of_sq_le_sq (by rw [hsq]; nlinarith) (by positivity)
  have hsqrt_ea0 : Real.sqrt (e / a0) ≤ 0.126 := by
    have h1 : e / a0 ≤ 0.126 ^ 2 := by rw [div_le_iff₀ (by linarith)]; nlinarith
    exact le_of_sq_le_sq (by rw [Real.sq_sqrt (by positivity)]; exact h1) (by norm_num)
  have hsqrt_a0e : 8 ≤ Real.sqrt (a0 / e) :=
    le_of_sq_le_sq (by rw [Real.sq_sqrt (by positivity)]; linarith) (by positivity)
  exact ⟨he, he_sq, he_hi, ha0_div_e, hsqrt_ea0, hsqrt_a0e⟩

private lemma even_scale_identities {e : ℝ} (he : 0 < e) :
    let S : ℝ := e * Real.exp (2 * a0 / e)
    let σ : ℝ := e * Real.sqrt (e / a0)
    (1 / (2 * Real.pi)) * ((1 / Real.sqrt 2) * ((1 / 2 : ℝ) * Real.sqrt (2 * Real.pi / e))) *
      σ * Real.exp (2 * a0 / e) = (1 / (4 * Real.sqrt (Real.pi * a0))) * S ∧
    (0.218 : ℝ) ≤ 1 / (4 * Real.sqrt (Real.pi * a0)) ∧
    1 / (4 * Real.sqrt (Real.pi * a0)) ≤ (0.221 : ℝ) := by
  intro S σ
  have ha0_gt := a0_gt
  have ha0_lt := a0_lt
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [σ, S]
    have hs1 : Real.sqrt (2 * Real.pi / e) * Real.sqrt (e / a0) = Real.sqrt (2 * Real.pi / a0) := by
      rw [← Real.sqrt_mul (by positivity)]; congr 1; field_simp [he.ne']
    have hs2 : Real.sqrt (2 * Real.pi / a0) / Real.sqrt 2 = Real.sqrt (Real.pi / a0) := by
      rw [← Real.sqrt_div (by positivity)]; congr 1; ring
    have hs3 : Real.sqrt (Real.pi / a0) / Real.pi = 1 / Real.sqrt (Real.pi * a0) := by
      rw [Real.sqrt_div Real.pi_pos.le, Real.sqrt_mul Real.pi_pos.le]
      have hsq : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi := Real.mul_self_sqrt Real.pi_pos.le
      field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne', (Real.sqrt_pos.mpr (by linarith : 0 < a0)).ne']
      rw [sq]; exact hsq
    calc (1 / (2 * Real.pi)) * ((1 / Real.sqrt 2) * ((1 / 2 : ℝ) * Real.sqrt (2 * Real.pi / e))) *
            (e * Real.sqrt (e / a0)) * Real.exp (2 * a0 / e)
        = (1 / 4) * ((Real.sqrt (2 * Real.pi / e) * Real.sqrt (e / a0)) / Real.sqrt 2 / Real.pi) *
            (e * Real.exp (2 * a0 / e)) := by ring
      _ = (1 / 4) * (1 / Real.sqrt (Real.pi * a0)) * (e * Real.exp (2 * a0 / e)) := by
            rw [hs1, hs2, hs3]
      _ = (1 / (4 * Real.sqrt (Real.pi * a0))) * (e * Real.exp (2 * a0 / e)) := by ring
  · have h1 : Real.pi * a0 ≤ 1.305 := by nlinarith [Real.pi_lt_d4]
    have h2 : Real.sqrt (Real.pi * a0) ≤ 1.143 :=
      le_of_sq_le_sq (by rw [Real.sq_sqrt (by positivity)]; linarith) (by norm_num)
    rw [le_div_iff₀ (by positivity)]; linarith [h2]
  · have h1 : 1.288 ≤ Real.pi * a0 := by nlinarith [Real.pi_gt_d4]
    have h2 : 1.134 ≤ Real.sqrt (Real.pi * a0) :=
      le_of_sq_le_sq (by rw [Real.sq_sqrt (by positivity)]; linarith) (by positivity)
    rw [div_le_iff₀ (by positivity)]; linarith [h2]

private lemma even_near_norm_bounds {e : ℝ} (he : 0 < e) (he_hi : e ≤ 0.00642) :
    (∀ θ : ℝ, |θ| ≤ e → ‖D_eval ⟨e, θ⟩‖ ≤ (101 / 100 : ℝ) / Real.sqrt 2 * Real.exp ((a0 : ℂ) / ⟨e, θ⟩).re) ∧
    (∀ θ : ℝ, |θ| ≤ e → ‖Psi_eval ⟨e, θ⟩‖ ≤ (101 / 100 : ℝ) * ((1 / 2 : ℝ) * Real.sqrt (2 * Real.pi / e))) := by
  constructor
  · intro θ hθ
    have hD := D_eval_near_zero he he_hi hθ
    have hne : Complex.exp ((a0 : ℂ) / ⟨e, θ⟩) / (Real.sqrt 2 : ℂ) ≠ 0 :=
      div_ne_zero (Complex.exp_ne_zero _) (by exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne')
    have htri := norm_add_le (D_eval ⟨e, θ⟩ / (Complex.exp ((a0 : ℂ) / ⟨e, θ⟩) / (Real.sqrt 2 : ℂ)) - 1) 1
    rw [sub_add_cancel, norm_one] at htri
    have hq : ‖D_eval ⟨e, θ⟩ / (Complex.exp ((a0 : ℂ) / ⟨e, θ⟩) / (Real.sqrt 2 : ℂ))‖ ≤ 101 / 100 := by linarith
    rw [norm_div, norm_div, Complex.norm_exp,
      show ‖(Real.sqrt 2 : ℂ)‖ = Real.sqrt 2 by
        rw [show (Real.sqrt 2 : ℂ) = ((Real.sqrt 2 : ℝ) : ℂ) by rfl,
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.sqrt_pos.mpr (by norm_num))]] at hq
    have hm := mul_le_mul_of_nonneg_right hq (show (0 : ℝ) ≤ Real.exp ((a0 : ℂ) / ⟨e, θ⟩).re / Real.sqrt 2 by positivity)
    rw [div_mul_cancel₀ _ (by positivity)] at hm
    calc ‖D_eval ⟨e, θ⟩‖ ≤ (101 / 100 : ℝ) * (Real.exp ((a0 : ℂ) / ⟨e, θ⟩).re / Real.sqrt 2) := hm
      _ = (101 / 100 : ℝ) / Real.sqrt 2 * Real.exp ((a0 : ℂ) / ⟨e, θ⟩).re := by ring
  · intro θ hθ
    have hP := Psi_eval_near_zero he he_hi hθ
    let z : ℂ := ⟨e, θ⟩
    let lead : ℂ := (1 / 2 : ℂ) * (1 / (z / (2 * Real.pi)) ^ (1 / 2 : ℂ))
    have htri := norm_add_le (Psi_eval z - lead) lead
    rw [sub_add_cancel] at htri
    have hnl := (norm_lead_bounds he hθ).1
    calc ‖Psi_eval z‖ ≤ (101 / 100 : ℝ) * ‖lead‖ := by linarith
      _ ≤ (101 / 100 : ℝ) * ((1 / 2 : ℝ) * Real.sqrt (2 * Real.pi / e)) :=
          mul_le_mul_of_nonneg_left hnl (by norm_num)

private lemma even_circle_PR {e : ℝ} (he : 0 < e) (he_hi : e ≤ 0.00642) (θ : ℝ) :
    ‖Psi_eval ⟨e, θ⟩‖ * ‖R_eval ⟨e, θ⟩‖ ≤ 6 / e ^ 2 := by
  calc ‖Psi_eval ⟨e, θ⟩‖ * ‖R_eval ⟨e, θ⟩‖
      ≤ (2 / Real.sqrt e) * (3 / (e * Real.sqrt e)) :=
        mul_le_mul (Psi_eval_circle_le he he_hi θ) (R_eval_circle_le he he_hi θ) (norm_nonneg _) (by positivity)
    _ = 6 / e ^ 2 := by
        have hsq : Real.sqrt e * Real.sqrt e = e := Real.mul_self_sqrt he.le
        field_simp [he.ne', (Real.sqrt_pos.mpr he).ne']; rw [sq, hsq]; ring

private lemma even_central_pt_ge {n : ℕ} (hn : 10000 ≤ n) :
    let e := Real.sqrt (a0 / (n : ℝ))
    let σ := e * Real.sqrt (e / a0)
    let θ0 := (3 / 2 : ℝ) * σ
    ∀ θ ∈ Set.Icc (-θ0) θ0,
      (0.98 * 0.125 : ℝ) * ((1 / Real.sqrt 2) * ((1 / 2 : ℝ) * Real.sqrt (2 * Real.pi / e))) *
        Real.exp (2 * a0 / e) * Real.exp (-a0 * θ ^ 2 / e ^ 3) ≤ F_ev n e θ := by
  intro e σ θ0
  have hn_pos : 0 < n := by omega
  have ha0_gt := a0_gt
  obtain ⟨he, _, he_hi, _, hsqrt_ea0, _⟩ := even_basic_params hn
  change 0 < e at he; change e ≤ 0.00642 at he_hi; change Real.sqrt (e / a0) ≤ 0.126 at hsqrt_ea0
  have hσ_pos : 0 < σ := by positivity
  have hθ0_le_e4 : θ0 ≤ e / 4 := by dsimp only [θ0, σ]; nlinarith
  let F := F_ev n e
  intro θ hθm
  have hθa : |θ| ≤ θ0 := abs_le.mpr hθm
  have hθ4 : |θ| ≤ e / 4 := le_trans hθa hθ0_le_e4
  have hθe : |θ| ≤ e := le_trans hθ4 (by linarith)
  let z : ℂ := ⟨e, θ⟩
  let M0 : ℂ := Complex.exp ((a0 : ℂ) / z) / (Real.sqrt 2 : ℂ)
  let lead : ℂ := (1 / 2 : ℂ) * (1 / (z / (2 * Real.pi)) ^ (1 / 2 : ℂ))
  let epsD : ℂ := D_eval z / M0 - 1
  let epsP : ℂ := (Psi_eval z - lead) / lead
  let epsR : ℂ := R_eval z - (1 / 4 : ℂ)
  have hM0_ne : M0 ≠ 0 :=
    div_ne_zero (Complex.exp_ne_zero _) (by exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne')
  have hlead_ne : lead ≠ 0 := by
    intro h0
    have h1 := (norm_lead_bounds he hθe).2 hθ4
    change 1 / 2 * (1 / ((⟨e, θ⟩ : ℂ) / (2 * ↑Real.pi)) ^ (1 / 2 : ℂ)) = 0 at h0
    rw [h0, norm_zero] at h1; linarith [show 0 < (0.98 / 2 : ℝ) * Real.sqrt (2 * Real.pi / e) by positivity]
  have hD_err : ‖epsD‖ ≤ 1 / 100 := D_eval_near_zero he he_hi hθe
  have hP_err : ‖epsP‖ ≤ 1 / 100 := by
    dsimp only [epsP]; rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr hlead_ne)]
    exact Psi_eval_near_zero he he_hi hθe
  have hR_err : ‖epsR‖ ≤ 8 / 100 := R_eval_near_zero_small he he_hi hθ4
  have hfac_eq : G_eval z * R_eval z * Complex.exp ((n : ℂ) * z) =
      (M0 * lead * Complex.exp ((n : ℂ) * z)) * ((1 + epsD) * (1 + epsP) * (1 / 4 + epsR)) := by
    have hD_eq : D_eval z = M0 * (1 + epsD) := by dsimp only [epsD]; field_simp [hM0_ne]; ring
    have hP_eq : Psi_eval z = lead * (1 + epsP) := by dsimp only [epsP]; field_simp [hlead_ne]; ring
    have hR_eq : R_eval z = 1 / 4 + epsR := by dsimp only [epsR]; ring
    unfold G_eval; rw [hD_eq, hP_eq, hR_eq]; ring
  have hprod_err : ‖(1 + epsD) * (1 + epsP) * (1 / 4 + epsR) - (1 / 4 : ℂ)‖ ≤ 9 / 100 := by
    have hrew : (1 + epsD) * (1 + epsP) * (1 / 4 + epsR) - (1 / 4 : ℂ) =
        epsD * (1 + epsP) * (1 / 4 + epsR) + epsP * (1 / 4 + epsR) + epsR := by ring
    rw [hrew]
    have h1p : ‖1 + epsP‖ ≤ 101 / 100 := by
      have := norm_add_le (1 : ℂ) epsP; rw [norm_one] at this; linarith
    have h1r : ‖1 / 4 + epsR‖ ≤ 33 / 100 := by
      have := norm_add_le (1 / 4 : ℂ) epsR; rw [show ‖(1 / 4 : ℂ)‖ = (1 / 4 : ℝ) by norm_num] at this; linarith
    have ht1 : ‖epsD * (1 + epsP) * (1 / 4 + epsR)‖ ≤ (1 / 100) * (101 / 100) * (33 / 100) := by
      rw [norm_mul, norm_mul]
      exact mul_le_mul (mul_le_mul hD_err h1p (norm_nonneg _) (by norm_num)) h1r (norm_nonneg _) (by norm_num)
    have ht2 : ‖epsP * (1 / 4 + epsR)‖ ≤ (1 / 100) * (33 / 100) := by
      rw [norm_mul]; exact mul_le_mul hP_err h1r (norm_nonneg _) (by norm_num)
    have htri := calc ‖epsD * (1 + epsP) * (1 / 4 + epsR) + epsP * (1 / 4 + epsR) + epsR‖
        ≤ ‖epsD * (1 + epsP) * (1 / 4 + epsR) + epsP * (1 / 4 + epsR)‖ + ‖epsR‖ := norm_add_le _ _
      _ ≤ ‖epsD * (1 + epsP) * (1 / 4 + epsR)‖ + ‖epsP * (1 / 4 + epsR)‖ + ‖epsR‖ := add_le_add (norm_add_le _ _) le_rfl
    linarith
  -- Polar form of main factor
  set sadd : ℂ := (a0 : ℂ) / z + (n : ℂ) * z
  set φ : ℝ := sadd.im - (1 / 2 : ℝ) * z.arg
  set A : ℝ := (1 / Real.sqrt 2) * ((1 / 2 : ℝ) * Real.sqrt (2 * Real.pi / ‖z‖)) * Real.exp sadd.re
  have hmain_eq : M0 * lead * Complex.exp ((n : ℂ) * z) =
      (A : ℂ) * Complex.exp (Complex.I * (φ : ℂ)) := by
    dsimp only [M0, lead, A, φ, sadd]
    rw [lead_eq_polar he]
    have he_comb : Complex.exp ((a0 : ℂ) / z) * Complex.exp ((n : ℂ) * z) =
        ((Real.exp ((a0 : ℂ) / z + (n : ℂ) * z).re : ℝ) : ℂ) *
          Complex.exp (Complex.I * (((a0 : ℂ) / z + (n : ℂ) * z).im : ℂ)) := by
      rw [← Complex.exp_add]
      have hsp : (a0 : ℂ) / z + (n : ℂ) * z =
          (((a0 : ℂ) / z + (n : ℂ) * z).re : ℂ) + Complex.I * (((a0 : ℂ) / z + (n : ℂ) * z).im : ℂ) := by
        apply Complex.ext <;> simp
      rw [hsp, Complex.exp_add, ← Complex.ofReal_exp]
      simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul, one_mul, sub_zero, add_zero, zero_add]
    calc Complex.exp ((a0 : ℂ) / z) / (Real.sqrt 2 : ℂ) *
          ((((1 / 2 : ℝ) * Real.sqrt (2 * Real.pi / ‖z‖) : ℝ) : ℂ) *
            Complex.exp (Complex.I * ((-(1 / 2) * z.arg : ℝ) : ℂ))) * Complex.exp ((n : ℂ) * z)
        = (Complex.exp ((a0 : ℂ) / z) * Complex.exp ((n : ℂ) * z)) / (Real.sqrt 2 : ℂ) *
            ((((1 / 2 : ℝ) * Real.sqrt (2 * Real.pi / ‖z‖) : ℝ) : ℂ) *
              Complex.exp (Complex.I * ((-(1 / 2) * z.arg : ℝ) : ℂ))) := by ring
      _ = (((1 / Real.sqrt 2) * ((1 / 2 : ℝ) * Real.sqrt (2 * Real.pi / ‖z‖)) *
              Real.exp ((a0 : ℂ) / z + (n : ℂ) * z).re : ℝ) : ℂ) *
            (Complex.exp (Complex.I * (((a0 : ℂ) / z + (n : ℂ) * z).im : ℂ)) *
              Complex.exp (Complex.I * ((-(1 / 2) * z.arg : ℝ) : ℂ))) := by
          rw [he_comb]; push_cast; ring
      _ = _ := by rw [← Complex.exp_add]; congr 2; push_cast; ring
  have hre_lb : 0.125 * A ≤ F θ := by
    dsimp only [F, F_ev]
    rw [hfac_eq, hmain_eq]
    set err : ℂ := (1 + epsD) * (1 + epsP) * (1 / 4 + epsR) - (1 / 4 : ℂ)
    have hrew2 : (A : ℂ) * Complex.exp (Complex.I * (φ : ℂ)) * ((1 + epsD) * (1 + epsP) * (1 / 4 + epsR)) =
        (A : ℂ) * ((1 / 4 : ℂ) * Complex.exp (Complex.I * (φ : ℂ)) +
          Complex.exp (Complex.I * (φ : ℂ)) * err) := by dsimp only [err]; ring
    rw [hrew2, Complex.re_ofReal_mul, Complex.add_re]
    have hmain_re : ((1 / 4 : ℂ) * Complex.exp (Complex.I * (φ : ℂ))).re = (1 / 4 : ℝ) * Real.cos φ := by
      rw [show (1 / 4 : ℂ) = ((1 / 4 : ℝ) : ℂ) by norm_num, Complex.re_ofReal_mul,
        mul_comm Complex.I (φ : ℂ), Complex.exp_mul_I]
      simp [Complex.cos_ofReal_re]
    have herr_re : -‖err‖ ≤ (Complex.exp (Complex.I * (φ : ℂ)) * err).re := by
      have := Complex.abs_re_le_norm (Complex.exp (Complex.I * (φ : ℂ)) * err)
      rw [norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul] at this
      linarith [(abs_le.mp this).1]
    have hφ_bd : |φ| ≤ 0.521 := by
      have him := (saddle_re_im (θ := θ) hn_pos he rfl).2
      have him_bd : |sadd.im| ≤ 0.426 := by
        dsimp only [sadd]; rw [him, abs_div, abs_mul, abs_of_pos (by linarith : 0 < a0),
          abs_of_pos (by positivity : 0 < e ^ 2 * (e ^ 2 + θ ^ 2)), abs_pow]
        calc a0 * |θ| ^ 3 / (e ^ 2 * (e ^ 2 + θ ^ 2))
            ≤ a0 * θ0 ^ 3 / (e ^ 2 * e ^ 2) :=
              div_le_div₀ (by positivity)
                (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg θ) hθa 3) (by linarith))
                (by positivity) (by nlinarith [sq_nonneg θ, sq_nonneg e])
          _ = (27 / 8 : ℝ) * Real.sqrt (e / a0) := by
              dsimp only [θ0, σ]
              have hsq : Real.sqrt (e / a0) ^ 2 = e / a0 := Real.sq_sqrt (by positivity)
              rw [show (3 / 2 * (e * Real.sqrt (e / a0))) ^ 3 =
                  27 / 8 * e ^ 3 * (Real.sqrt (e / a0) ^ 2 * Real.sqrt (e / a0)) by ring, hsq]
              field_simp [he.ne', (by linarith : a0 ≠ 0)]
          _ ≤ 0.426 := by linarith
      have harg_bd : |(1 / 2 : ℝ) * z.arg| ≤ 0.095 := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        have h1 := abs_arg_le_of_re_pos (θ := θ) he
        have h2 : |θ| / e ≤ (3 / 2 : ℝ) * Real.sqrt (e / a0) := by
          rw [div_le_iff₀ he]; dsimp only [θ0, σ] at hθa; linarith
        linarith
      calc |φ| = |sadd.im - (1 / 2 : ℝ) * z.arg| := rfl
        _ ≤ |sadd.im| + |(1 / 2 : ℝ) * z.arg| := abs_sub _ _
        _ ≤ 0.521 := by linarith
    have hcos_lb : 0.864 ≤ Real.cos φ := by
      have h1 := Real.one_sub_sq_div_two_le_cos (x := φ)
      have hsq : φ ^ 2 ≤ 0.521 ^ 2 := by rw [← sq_abs φ]; exact pow_le_pow_left₀ (abs_nonneg φ) hφ_bd 2
      linarith
    rw [hmain_re]
    have hre_ge : (0.125 : ℝ) ≤ 1 / 4 * Real.cos φ + (Complex.exp (Complex.I * ↑φ) * err).re := by linarith [hcos_lb, herr_re, hprod_err]
    simpa only [mul_comm A] using mul_le_mul_of_nonneg_left hre_ge (by positivity : 0 ≤ A)
  have hA_lb : 0.98 * ((1 / Real.sqrt 2) * ((1 / 2 : ℝ) * Real.sqrt (2 * Real.pi / e))) *
      Real.exp (2 * a0 / e) * Real.exp (-a0 * θ ^ 2 / e ^ 3) ≤ A := by
    have hnl := (norm_lead_bounds he hθe).2 hθ4
    have hre_s : 2 * a0 / e - a0 * θ ^ 2 / e ^ 3 ≤ sadd.re := by
      have hre := (saddle_re_im (θ := θ) hn_pos he rfl).1
      dsimp only [sadd]; rw [hre]
      have hdiv : a0 * θ ^ 2 / (e * (e ^ 2 + θ ^ 2)) ≤ a0 * θ ^ 2 / e ^ 3 :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith [sq_nonneg θ, sq_nonneg e])
      linarith
    have hexp_lb : Real.exp (2 * a0 / e) * Real.exp (-a0 * θ ^ 2 / e ^ 3) ≤ Real.exp sadd.re := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by rw [neg_mul, neg_div]; linarith)
    have hnl' : 0.98 * ((1 / 2 : ℝ) * Real.sqrt (2 * Real.pi / e)) ≤
        (1 / 2 : ℝ) * Real.sqrt (2 * Real.pi / ‖z‖) := by
      have := lead_eq_polar (θ := θ) he
      have hnorm := congrArg norm this
      rw [show ‖((1 / 2 * Real.sqrt (2 * Real.pi / ‖z‖) : ℝ) : ℂ) * Complex.exp (Complex.I * ((-(1 / 2) * z.arg : ℝ) : ℂ))‖ =
          (1 / 2 : ℝ) * Real.sqrt (2 * Real.pi / ‖z‖) by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2 * Real.sqrt (2 * Real.pi / ‖z‖)),
          Complex.norm_exp_I_mul_ofReal, mul_one]] at hnorm
      rw [show (1 / 2 : ℂ) * (1 / (z / (2 * ↑Real.pi)) ^ (1 / 2 : ℂ)) = lead from rfl] at hnorm
      linarith
    dsimp only [A]
    calc _ = (1 / Real.sqrt 2) * (0.98 * ((1 / 2 : ℝ) * Real.sqrt (2 * Real.pi / e))) *
            (Real.exp (2 * a0 / e) * Real.exp (-a0 * θ ^ 2 / e ^ 3)) := by ring
      _ ≤ (1 / Real.sqrt 2) * ((1 / 2 : ℝ) * Real.sqrt (2 * Real.pi / ‖z‖)) * Real.exp sadd.re :=
          mul_le_mul (mul_le_mul_of_nonneg_left hnl' (by positivity)) hexp_lb (by positivity) (by positivity)
  calc _ = 0.125 * (0.98 * ((1 / Real.sqrt 2) * ((1 / 2 : ℝ) * Real.sqrt (2 * Real.pi / e))) *
          Real.exp (2 * a0 / e) * Real.exp (-a0 * θ ^ 2 / e ^ 3)) := by ring
    _ ≤ 0.125 * A := mul_le_mul_of_nonneg_left hA_lb (by norm_num)
    _ ≤ F θ := hre_lb

private lemma even_central_arc_ge {n : ℕ} (hn : 10000 ≤ n) :
    let e := Real.sqrt (a0 / (n : ℝ))
    let S := e * Real.exp (2 * a0 / e)
    let θ0 := (3 / 2 : ℝ) * (e * Real.sqrt (e / a0))
    (38 / 1000 : ℝ) * S ≤ (1 / (2 * Real.pi)) * ∫ θ in (-θ0)..θ0, F_ev n e θ := by
  intro e S θ0
  have ha0_gt := a0_gt
  obtain ⟨he, _, _, _, _, _⟩ := even_basic_params hn
  change 0 < e at he
  set σ : ℝ := e * Real.sqrt (e / a0)
  have hσ_pos : 0 < σ := by positivity
  have hθ0_pos : 0 < θ0 := by positivity
  obtain ⟨hscale, hP0_lo, _⟩ := even_scale_identities he
  let F := F_ev n e
  have hF_cont : Continuous F := integrable_integrand n he
  have hF_int : ∀ a b : ℝ, IntervalIntegrable F volume a b := fun a b => hF_cont.intervalIntegrable a b
  have hpt := even_central_pt_ge hn
  -- 6-box lower bound on int_{-θ0}^{θ0} exp(-a0*θ^2/e^3) dθ >= 1.472 * σ
  have hbox : ∀ a b lb : ℝ, 0 ≤ a → a ≤ b → b ≤ 1.5 → lb ≤ Real.exp (-b ^ 2) →
      (b - a) * σ * lb ≤ ∫ θ in (a * σ)..(b * σ), Real.exp (-a0 * θ ^ 2 / e ^ 3) := by
    intro a b lb ha hab _ hlb
    have hcont_g : Continuous (fun θ : ℝ => Real.exp (-a0 * θ ^ 2 / e ^ 3)) := Real.continuous_exp.comp ((continuous_const.mul (continuous_pow 2)).div_const _)
    have h1 := intervalIntegral.integral_mono_on (μ := volume)
      (by nlinarith : a * σ ≤ b * σ) intervalIntegrable_const
      (hcont_g.intervalIntegrable _ _)
      fun θ hθ => by
        have hsq : θ ^ 2 ≤ (b * σ) ^ 2 := by nlinarith [hθ.1, hθ.2, mul_nonneg ha hσ_pos.le]
        have harg : a0 * θ ^ 2 / e ^ 3 ≤ b ^ 2 := by
          have hsig_sq : σ ^ 2 = e ^ 3 / a0 := by
            have hσ2 : σ ^ 2 = e ^ 2 * (e / a0) := by
              have hpos_ea : 0 ≤ e / a0 := by positivity
              change (e * Real.sqrt (e / a0)) ^ 2 = e ^ 2 * (e / a0)
              rw [mul_pow, Real.sq_sqrt hpos_ea]
            rw [hσ2]; ring
          calc a0 * θ ^ 2 / e ^ 3 ≤ a0 * (b * σ) ^ 2 / e ^ 3 :=
                div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq (by linarith)) (by positivity)
            _ = b ^ 2 * (a0 * σ ^ 2 / e ^ 3) := by ring
            _ = b ^ 2 := by rw [hsig_sq]; field_simp [he.ne', (by linarith : a0 ≠ 0)]
        exact le_trans hlb (Real.exp_le_exp.mpr (by rw [neg_mul, neg_div]; linarith))
    simp only [intervalIntegral.integral_const, smul_eq_mul] at h1
    linarith
  have hhalf_int : (0.736 : ℝ) * σ ≤ ∫ θ in (0 : ℝ)..θ0, Real.exp (-a0 * θ ^ 2 / e ^ 3) := by
    have hexp_neg_cubic : ∀ u : ℝ, 0 ≤ u → 1 - u + u ^ 2 / 2 - u ^ 3 / 6 ≤ Real.exp (-u) := by
      intro u hu
      have hf2 : ∀ t : ℝ, 0 ≤ t → 0 ≤ Real.exp (-t) - (1 - t) := fun t _ => by
        linarith [Real.add_one_le_exp (-t)]
      have hf1 : ∀ t : ℝ, 0 ≤ t → 0 ≤ -Real.exp (-t) + (1 - t + t ^ 2 / 2) := fun t ht => by
        have hd : ∀ s ∈ Set.uIcc (0 : ℝ) t,
            HasDerivAt (fun x => -Real.exp (-x) + (1 - x + x ^ 2 / 2)) (Real.exp (-s) - (1 - s)) s := fun s _ => by
          have h1 := ((hasDerivAt_id s).neg.exp).neg
          have h2 := ((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)).add ((hasDerivAt_pow 2 s).div_const 2)
          exact (h1.add h2).congr_deriv (by simp only [Pi.neg_apply, id_eq, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; ring)
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((by fun_prop : Continuous (fun s : ℝ => Real.exp (-s) - (1 - s))).intervalIntegrable 0 t)
        have hnn := intervalIntegral.integral_nonneg (μ := volume) ht (fun s hs => hf2 s hs.1)
        have hftc' := hftc; simp only [neg_zero, Real.exp_zero] at hftc'; linarith
      have hd : ∀ s ∈ Set.uIcc (0 : ℝ) u,
          HasDerivAt (fun x => Real.exp (-x) - (1 - x + x ^ 2 / 2 - x ^ 3 / 6)) (-Real.exp (-s) + (1 - s + s ^ 2 / 2)) s := fun s _ => by
        have h1 := (hasDerivAt_id s).neg.exp
        have h2 := (((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)).add ((hasDerivAt_pow 2 s).div_const 2)).sub ((hasDerivAt_pow 3 s).div_const 6)
        exact (h1.sub h2).congr_deriv (by simp only [Pi.neg_apply, id_eq, Nat.cast_ofNat]; ring)
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((by fun_prop : Continuous (fun s : ℝ => -Real.exp (-s) + (1 - s + s ^ 2 / 2))).intervalIntegrable 0 u)
      have hnn := intervalIntegral.integral_nonneg (μ := volume) hu (fun s hs => hf1 s hs.1)
      have hftc' := hftc; simp only [neg_zero, Real.exp_zero] at hftc'; linarith
    have hexp_ge : ∀ x y : ℝ, 0 ≤ x → 0 ≤ 1 - x / 4 + (x / 4) ^ 2 / 2 - (x / 4) ^ 3 / 6 →
        y ≤ (1 - x / 4 + (x / 4) ^ 2 / 2 - (x / 4) ^ 3 / 6) ^ 4 →
        y ≤ Real.exp (-x) := fun x y hx hnn hchk => by
      calc y ≤ (1 - x / 4 + (x / 4) ^ 2 / 2 - (x / 4) ^ 3 / 6) ^ 4 := hchk
        _ ≤ (Real.exp (-(x / 4))) ^ 4 := pow_le_pow_left₀ hnn (hexp_neg_cubic (x / 4) (by linarith)) 4
        _ = Real.exp (-x) := by rw [← Real.exp_nat_mul]; congr 1; ring
    have hb1 := hbox 0 0.3 0.91 (by norm_num) (by norm_num) (by norm_num) (hexp_ge (0.3^2) 0.91 (by norm_num) (by norm_num) (by norm_num))
    have hb2 := hbox 0.3 0.5 0.77 (by norm_num) (by norm_num) (by norm_num) (hexp_ge (0.5^2) 0.77 (by norm_num) (by norm_num) (by norm_num))
    have hb3 := hbox 0.5 0.7 0.61 (by norm_num) (by norm_num) (by norm_num) (hexp_ge (0.7^2) 0.61 (by norm_num) (by norm_num) (by norm_num))
    have hb4 := hbox 0.7 0.9 0.44 (by norm_num) (by norm_num) (by norm_num) (hexp_ge (0.9^2) 0.44 (by norm_num) (by norm_num) (by norm_num))
    have hb5 := hbox 0.9 1.2 0.23 (by norm_num) (by norm_num) (by norm_num) (hexp_ge (1.2^2) 0.23 (by norm_num) (by norm_num) (by norm_num))
    have hb6 := hbox 1.2 1.5 0.10 (by norm_num) (by norm_num) (by norm_num) (hexp_ge (1.5^2) 0.10 (by norm_num) (by norm_num) (by norm_num))
    have hci : ∀ a b : ℝ, IntervalIntegrable (fun θ : ℝ => Real.exp (-a0 * θ ^ 2 / e ^ 3)) volume a b :=
      fun a b => (Real.continuous_exp.comp ((continuous_const.mul (continuous_pow 2)).div_const _)).intervalIntegrable a b
    have hsum : ∫ θ in (0 : ℝ)..θ0, Real.exp (-a0 * θ ^ 2 / e ^ 3) =
        (∫ θ in (0 * σ)..(0.3 * σ), Real.exp (-a0 * θ ^ 2 / e ^ 3)) +
        (∫ θ in (0.3 * σ)..(0.5 * σ), Real.exp (-a0 * θ ^ 2 / e ^ 3)) +
        (∫ θ in (0.5 * σ)..(0.7 * σ), Real.exp (-a0 * θ ^ 2 / e ^ 3)) +
        (∫ θ in (0.7 * σ)..(0.9 * σ), Real.exp (-a0 * θ ^ 2 / e ^ 3)) +
        (∫ θ in (0.9 * σ)..(1.2 * σ), Real.exp (-a0 * θ ^ 2 / e ^ 3)) +
        (∫ θ in (1.2 * σ)..(1.5 * σ), Real.exp (-a0 * θ ^ 2 / e ^ 3)) := by
      rw [show (0 * σ : ℝ) = 0 by ring, show (1.5 * σ : ℝ) = θ0 by dsimp only [θ0, σ]; ring]
      have s1 := intervalIntegral.integral_add_adjacent_intervals (hci 0 (0.3 * σ)) (hci (0.3 * σ) (0.5 * σ))
      have s2 := intervalIntegral.integral_add_adjacent_intervals (hci 0 (0.5 * σ)) (hci (0.5 * σ) (0.7 * σ))
      have s3 := intervalIntegral.integral_add_adjacent_intervals (hci 0 (0.7 * σ)) (hci (0.7 * σ) (0.9 * σ))
      have s4 := intervalIntegral.integral_add_adjacent_intervals (hci 0 (0.9 * σ)) (hci (0.9 * σ) (1.2 * σ))
      have s5 := intervalIntegral.integral_add_adjacent_intervals (hci 0 (1.2 * σ)) (hci (1.2 * σ) θ0)
      rw [← s5, ← s4, ← s3, ← s2, ← s1]
    rw [hsum]; linarith
  have heven_int : ∫ θ in (-θ0)..θ0, Real.exp (-a0 * θ ^ 2 / e ^ 3) =
      2 * ∫ θ in (0 : ℝ)..θ0, Real.exp (-a0 * θ ^ 2 / e ^ 3) := by
    have hcg : Continuous (fun θ : ℝ => Real.exp (-a0 * θ ^ 2 / e ^ 3)) := Real.continuous_exp.comp ((continuous_const.mul (continuous_pow 2)).div_const _)
    have hsp := (intervalIntegral.integral_add_adjacent_intervals
      (hcg.intervalIntegrable (μ := volume) (-θ0) 0)
      (hcg.intervalIntegrable (μ := volume) 0 θ0)).symm
    have hneg : ∫ θ in (-θ0)..(0 : ℝ), Real.exp (-a0 * θ ^ 2 / e ^ 3) =
        ∫ θ in (0 : ℝ)..θ0, Real.exp (-a0 * θ ^ 2 / e ^ 3) := by
      have := intervalIntegral.integral_comp_neg (f := fun θ : ℝ => Real.exp (-a0 * θ ^ 2 / e ^ 3)) (a := 0) (b := θ0)
      simpa only [neg_zero, neg_sq] using this.symm
    rw [hsp, hneg]; ring
  have hgauss : (1.472 : ℝ) * σ ≤ ∫ θ in (-θ0)..θ0, Real.exp (-a0 * θ ^ 2 / e ^ 3) := by
    rw [heven_int]; linarith
  have hcg0 : Continuous (fun θ : ℝ => 0.98 * 0.125 * (1 / Real.sqrt 2 * (1 / 2 * Real.sqrt (2 * Real.pi / e))) * Real.exp (2 * a0 / e) * Real.exp (-a0 * θ ^ 2 / e ^ 3)) := continuous_const.mul (Real.continuous_exp.comp ((continuous_const.mul (continuous_pow 2)).div_const _))
  have hmono := intervalIntegral.integral_mono_on (μ := volume)
    (by linarith : -θ0 ≤ θ0) (hcg0.intervalIntegrable _ _) (hF_int _ _) hpt
  rw [intervalIntegral.integral_const_mul] at hmono
  calc (38 / 1000 : ℝ) * S
      ≤ (0.218 * 1.472 * 0.98 * 0.125 : ℝ) * S := by
        exact mul_le_mul_of_nonneg_right (by norm_num : (38 / 1000 : ℝ) ≤ 0.218 * 1.472 * 0.98 * 0.125) (by positivity)
    _ ≤ (1 / (4 * Real.sqrt (Real.pi * a0))) * (1.472 * 0.98 * 0.125) * S := by
        have := mul_le_mul_of_nonneg_right hP0_lo (show (0 : ℝ) ≤ 1.472 * 0.98 * 0.125 * S by positivity)
        linarith
    _ = (0.98 * 0.125 : ℝ) * ((1 / (2 * Real.pi)) * ((1 / Real.sqrt 2) * ((1 / 2 : ℝ) * Real.sqrt (2 * Real.pi / e)))) *
          Real.exp (2 * a0 / e) * (1.472 * σ) := by
        have hs := congrArg (fun t => (1.472 * 0.98 * 0.125 : ℝ) * t) hscale.symm
        linarith
    _ ≤ (0.98 * 0.125 : ℝ) * ((1 / (2 * Real.pi)) * ((1 / Real.sqrt 2) * ((1 / 2 : ℝ) * Real.sqrt (2 * Real.pi / e)))) *
          Real.exp (2 * a0 / e) * (∫ θ in (-θ0)..θ0, Real.exp (-a0 * θ ^ 2 / e ^ 3)) :=
        mul_le_mul_of_nonneg_left hgauss (by positivity)
    _ = (1 / (2 * Real.pi)) * ((0.98 * 0.125 : ℝ) * ((1 / Real.sqrt 2) * ((1 / 2 : ℝ) * Real.sqrt (2 * Real.pi / e))) *
          Real.exp (2 * a0 / e) * ∫ θ in (-θ0)..θ0, Real.exp (-a0 * θ ^ 2 / e ^ 3)) := by ring
    _ ≤ (1 / (2 * Real.pi)) * ∫ θ in (-θ0)..θ0, F θ :=
        mul_le_mul_of_nonneg_left hmono (by positivity)

private lemma even_tail_slab_le {n : ℕ} (hn : 10000 ≤ n) {a b k Rbd : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hbe : b ≤ Real.sqrt (a0 / (n : ℝ))) (hk : 0 < k)
    (hbk : b ^ 2 ≤ (k - 1) * (Real.sqrt (a0 / (n : ℝ))) ^ 2)
    (hRp : ∀ θ : ℝ, a ≤ θ → θ ≤ b → ‖R_eval ⟨Real.sqrt (a0 / (n : ℝ)), θ⟩‖ ≤ Rbd)
    (hRn : ∀ θ : ℝ, a ≤ θ → θ ≤ b → ‖R_eval ⟨Real.sqrt (a0 / (n : ℝ)), -θ⟩‖ ≤ Rbd) :
    let e := Real.sqrt (a0 / (n : ℝ))
    let S := e * Real.exp (2 * a0 / e)
    let σ := e * Real.sqrt (e / a0)
    (1 / (2 * Real.pi)) * ((∫ θ in a..b, |F_ev n e θ|) + (∫ θ in (-b)..(-a), |F_ev n e θ|)) ≤
      (0.221 * 1.01 * 1.01 * Rbd * (k * Real.exp (-a ^ 2 / (k * σ ^ 2)) / (a / σ))) * S := by
  intro e S σ
  have hn_pos : 0 < n := by omega
  have ha0_gt := a0_gt
  obtain ⟨he, _, he_hi, _, _, _⟩ := even_basic_params hn
  change 0 < e at he; change e ≤ 0.00642 at he_hi
  change b ≤ e at hbe; change b ^ 2 ≤ (k - 1) * e ^ 2 at hbk
  have hσ_pos : 0 < σ := by positivity
  obtain ⟨hscale, _, hP0_hi⟩ := even_scale_identities he
  change 1 / (2 * Real.pi) * (1 / Real.sqrt 2 * (1 / 2 * Real.sqrt (2 * Real.pi / e))) * σ *
      Real.exp (2 * a0 / e) = 1 / (4 * Real.sqrt (Real.pi * a0)) * S at hscale
  obtain ⟨hD_near_norm, hPsi_near_norm⟩ := even_near_norm_bounds he he_hi
  let F := F_ev n e
  have hF_cont : Continuous F := integrable_integrand n he
  have hRnn : 0 ≤ Rbd := le_trans (norm_nonneg _) (hRp a le_rfl hab)
  have hpt_abs : ∀ θ : ℝ, a ≤ |θ| → |θ| ≤ b → ‖R_eval ⟨e, θ⟩‖ ≤ Rbd →
      |F θ| ≤ (101 / 100 : ℝ) * (101 / 100 : ℝ) * Rbd *
        ((1 / Real.sqrt 2) * ((1 / 2 : ℝ) * Real.sqrt (2 * Real.pi / e))) *
        Real.exp (2 * a0 / e) * Real.exp (-(a0 / (k * e ^ 3)) * θ ^ 2) := by
    intro θ _ hθb hRb
    have hθe : |θ| ≤ e := le_trans hθb hbe
    have hre_s : ((a0 : ℂ) / ⟨e, θ⟩ + (n : ℂ) * ⟨e, θ⟩).re ≤ 2 * a0 / e - (a0 / (k * e ^ 3)) * θ ^ 2 := by
      rw [(saddle_re_im hn_pos he rfl).1]
      have hθ2 : θ ^ 2 ≤ b ^ 2 := by rw [← sq_abs θ]; exact pow_le_pow_left₀ (abs_nonneg θ) hθb 2
      have hd : e ^ 2 + θ ^ 2 ≤ k * e ^ 2 := by linarith
      have hdiv : (a0 / (k * e ^ 3)) * θ ^ 2 ≤ a0 * θ ^ 2 / (e * (e ^ 2 + θ ^ 2)) := by
        calc (a0 / (k * e ^ 3)) * θ ^ 2 = a0 * θ ^ 2 / (e * (k * e ^ 2)) := by ring
          _ ≤ a0 * θ ^ 2 / (e * (e ^ 2 + θ ^ 2)) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) (mul_le_mul_of_nonneg_left hd he.le)
      linarith
    calc |F θ| ≤ ‖G_eval ⟨e, θ⟩ * R_eval ⟨e, θ⟩ * Complex.exp ((n : ℂ) * ⟨e, θ⟩)‖ := Complex.abs_re_le_norm _
      _ = ‖D_eval ⟨e, θ⟩‖ * ‖Psi_eval ⟨e, θ⟩‖ * ‖R_eval ⟨e, θ⟩‖ * Real.exp ((n : ℂ) * ⟨e, θ⟩).re := by
          unfold G_eval; rw [norm_mul, norm_mul, norm_mul, Complex.norm_exp]
      _ ≤ ((101 / 100 : ℝ) / Real.sqrt 2 * Real.exp ((a0 : ℂ) / ⟨e, θ⟩).re) *
          ((101 / 100 : ℝ) * ((1 / 2 : ℝ) * Real.sqrt (2 * Real.pi / e))) * Rbd *
          Real.exp ((n : ℂ) * ⟨e, θ⟩).re :=
          mul_le_mul (mul_le_mul (mul_le_mul (hD_near_norm θ hθe) (hPsi_near_norm θ hθe) (norm_nonneg _) (by positivity))
            hRb (norm_nonneg _) (by positivity)) le_rfl (Real.exp_pos _).le (by positivity)
      _ = (101 / 100 : ℝ) * (101 / 100 : ℝ) * Rbd *
            ((1 / Real.sqrt 2) * ((1 / 2 : ℝ) * Real.sqrt (2 * Real.pi / e))) *
            Real.exp ((a0 : ℂ) / ⟨e, θ⟩ + (n : ℂ) * ⟨e, θ⟩).re := by
          rw [Complex.add_re, Real.exp_add]; ring
      _ ≤ (101 / 100 : ℝ) * (101 / 100 : ℝ) * Rbd *
            ((1 / Real.sqrt 2) * ((1 / 2 : ℝ) * Real.sqrt (2 * Real.pi / e))) *
            Real.exp (2 * a0 / e + -(a0 / (k * e ^ 3)) * θ ^ 2) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)
      _ = _ := by rw [Real.exp_add]; ring
  set C0 : ℝ := (101 / 100 : ℝ) * (101 / 100 : ℝ) * Rbd *
    ((1 / Real.sqrt 2) * ((1 / 2 : ℝ) * Real.sqrt (2 * Real.pi / e))) * Real.exp (2 * a0 / e)
  have hcont_rhs : Continuous (fun θ : ℝ => C0 * Real.exp (-(a0 / (k * e ^ 3)) * θ ^ 2)) :=
    continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2)))
  have hpos_i : ∫ θ in a..b, |F θ| ≤ C0 * ∫ θ in a..b, Real.exp (-(a0 / (k * e ^ 3)) * θ ^ 2) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on (μ := volume) hab
      ((hF_cont.abs).intervalIntegrable a b) (hcont_rhs.intervalIntegrable a b)
      fun θ hθ => hpt_abs θ (by rw [abs_of_pos (lt_of_lt_of_le ha hθ.1)]; exact hθ.1)
        (by rw [abs_of_pos (lt_of_lt_of_le ha hθ.1)]; exact hθ.2) (hRp θ hθ.1 hθ.2)
  have hneg_i : ∫ θ in (-b)..(-a), |F θ| ≤ C0 * ∫ θ in a..b, Real.exp (-(a0 / (k * e ^ 3)) * θ ^ 2) := by
    have h1 : ∫ θ in (-b)..(-a), |F θ| ≤ C0 * ∫ θ in (-b)..(-a), Real.exp (-(a0 / (k * e ^ 3)) * θ ^ 2) := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_mono_on (μ := volume) (by linarith)
        ((hF_cont.abs).intervalIntegrable (-b) (-a)) (hcont_rhs.intervalIntegrable (-b) (-a))
        fun θ hθ => hpt_abs θ (by rw [abs_of_neg (by linarith [hθ.1, hθ.2])]; linarith [hθ.1, hθ.2])
          (by rw [abs_of_neg (by linarith [hθ.1, hθ.2])]; linarith [hθ.1, hθ.2])
          (by have := hRn (-θ) (by linarith [hθ.1, hθ.2]) (by linarith [hθ.1, hθ.2]); rwa [neg_neg] at this)
    have hsym : ∫ θ in (-b)..(-a), Real.exp (-(a0 / (k * e ^ 3)) * θ ^ 2) =
        ∫ θ in a..b, Real.exp (-(a0 / (k * e ^ 3)) * θ ^ 2) := by
      have := intervalIntegral.integral_comp_neg (f := fun θ : ℝ => Real.exp (-(a0 / (k * e ^ 3)) * θ ^ 2)) (a := a) (b := b)
      simpa only [neg_sq] using this.symm
    rwa [hsym] at h1
  have htail_g := integral_exp_neg_sq_tail_le (c := a0 / (k * e ^ 3)) (by positivity) ha hab
  have hsig_sq : σ ^ 2 = e ^ 3 / a0 := by
    have hσ2 : σ ^ 2 = e ^ 2 * (e / a0) := by
      change (e * Real.sqrt (e / a0)) ^ 2 = e ^ 2 * (e / a0)
      rw [mul_pow, Real.sq_sqrt (show 0 ≤ e / a0 by positivity)]
    rw [hσ2]; ring
  have harg_eq : -(a0 / (k * e ^ 3)) * a ^ 2 = -a ^ 2 / (k * σ ^ 2) := by
    rw [hsig_sq]; field_simp [he.ne', (by linarith : a0 ≠ 0), hk.ne']
  have hden_eq : Real.exp (-(a0 / (k * e ^ 3)) * a ^ 2) / (2 * (a0 / (k * e ^ 3)) * a) =
      (k * Real.exp (-a ^ 2 / (k * σ ^ 2)) / (2 * (a / σ))) * σ := by
    rw [harg_eq]
    field_simp [he.ne', (by linarith : a0 ≠ 0), hk.ne', ha.ne', hσ_pos.ne']
    rw [hsig_sq]; field_simp [he.ne', (by linarith : a0 ≠ 0)]
  calc (1 / (2 * Real.pi)) * ((∫ θ in a..b, |F θ|) + (∫ θ in (-b)..(-a), |F θ|))
      ≤ (1 / (2 * Real.pi)) * (2 * C0 * (Real.exp (-(a0 / (k * e ^ 3)) * a ^ 2) / (2 * (a0 / (k * e ^ 3)) * a))) := by
        have : 2 * C0 * ∫ θ in a..b, Real.exp (-(a0 / (k * e ^ 3)) * θ ^ 2) ≤ _ :=
          mul_le_mul_of_nonneg_left htail_g (by positivity)
        exact mul_le_mul_of_nonneg_left (by linarith [this, hpos_i, hneg_i] : (∫ θ in a..b, |F θ|) + (∫ θ in (-b)..(-a), |F θ|) ≤ 2 * C0 * (Real.exp (-(a0 / (k * e ^ 3)) * a ^ 2) / (2 * (a0 / (k * e ^ 3)) * a))) (by positivity)
    _ = (1 / (4 * Real.sqrt (Real.pi * a0))) *
          (1.01 * 1.01 * Rbd * (k * Real.exp (-a ^ 2 / (k * σ ^ 2)) / (a / σ))) * S := by
        rw [hden_eq]; dsimp only [C0]
        calc (1 / (2 * Real.pi)) * (2 * ((101 / 100 : ℝ) * (101 / 100 : ℝ) * Rbd *
                ((1 / Real.sqrt 2) * ((1 / 2 : ℝ) * Real.sqrt (2 * Real.pi / e))) * Real.exp (2 * a0 / e)) *
              (k * Real.exp (-a ^ 2 / (k * σ ^ 2)) / (2 * (a / σ)) * σ))
            = (1.01 * 1.01 * Rbd * (k * Real.exp (-a ^ 2 / (k * σ ^ 2)) / (a / σ))) *
                (1 / (2 * Real.pi) * (1 / Real.sqrt 2 * (1 / 2 * Real.sqrt (2 * Real.pi / e))) * σ * Real.exp (2 * a0 / e)) := by ring
          _ = (1.01 * 1.01 * Rbd * (k * Real.exp (-a ^ 2 / (k * σ ^ 2)) / (a / σ))) *
                (1 / (4 * Real.sqrt (Real.pi * a0)) * S) := by rw [hscale]
          _ = _ := by ring
    _ ≤ (0.221 * 1.01 * 1.01 * Rbd * (k * Real.exp (-a ^ 2 / (k * σ ^ 2)) / (a / σ))) * S := by
        have := mul_le_mul_of_nonneg_right hP0_hi
          (show (0 : ℝ) ≤ 1.01 * 1.01 * Rbd * (k * Real.exp (-a ^ 2 / (k * σ ^ 2)) / (a / σ)) * S by positivity)
        linarith

private lemma exp_neg_le_of_taylor7 {x ub : ℝ} (hx : 0 ≤ x) (hub : 0 < ub)
    (hchk : 1 / ub ≤ 1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 120 + x ^ 6 / 720) :
    Real.exp (-x) ≤ ub := by
  have hs := Real.sum_le_exp_of_nonneg hx 7
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.factorial, Nat.cast_one, pow_zero, div_one, pow_one] at hs
  norm_num at hs
  rw [Real.exp_neg]
  have hinv := inv_anti₀ (by positivity : (0 : ℝ) < 1 / ub) (le_trans hchk hs)
  simpa only [one_div, inv_inv] using hinv

private lemma even_tail_arcs_le {n : ℕ} (hn : 10000 ≤ n) :
    let e := Real.sqrt (a0 / (n : ℝ))
    let S := e * Real.exp (2 * a0 / e)
    let θ0 := (3 / 2 : ℝ) * (e * Real.sqrt (e / a0))
    ((1 / (2 * Real.pi)) * ((∫ θ in θ0..(e / 4), |F_ev n e θ|) + (∫ θ in (-(e / 4))..(-θ0), |F_ev n e θ|)) ≤ (7 / 1000 : ℝ) * S) ∧
    ((1 / (2 * Real.pi)) * ((∫ θ in (e / 4)..(e / 2), |F_ev n e θ|) + (∫ θ in (-(e / 2))..(-(e / 4)), |F_ev n e θ|)) ≤ (3 / 1000 : ℝ) * S) ∧
    ((1 / (2 * Real.pi)) * ((∫ θ in (e / 2)..e, |F_ev n e θ|) + (∫ θ in (-e)..(-(e / 2)), |F_ev n e θ|)) ≤ (1 / 1000 : ℝ) * S) := by
  intro e S θ0
  have ha0_gt := a0_gt
  obtain ⟨he, _, he_hi, _, hsqrt_ea0, hsqrt_a0e⟩ := even_basic_params hn
  change 0 < e at he; change e ≤ 0.00642 at he_hi
  change Real.sqrt (e / a0) ≤ 0.126 at hsqrt_ea0; change 8 ≤ Real.sqrt (a0 / e) at hsqrt_a0e
  set σ : ℝ := e * Real.sqrt (e / a0)
  have hσ_pos : 0 < σ := by positivity
  have hθ0_eq : θ0 = (3 / 2 : ℝ) * σ := rfl
  have hθ0_pos : 0 < θ0 := by rw [hθ0_eq]; positivity
  have hθ0_le_e4 : θ0 ≤ e / 4 := by dsimp only [θ0, σ]; nlinarith
  have hR_small_bd : ∀ θ : ℝ, |θ| ≤ e / 4 → ‖R_eval ⟨e, θ⟩‖ ≤ 33 / 100 := by
    intro θ hθ
    have h := R_eval_near_zero_small he he_hi hθ
    have htri := norm_add_le (R_eval ⟨e, θ⟩ - (1 / 4 : ℂ)) (1 / 4 : ℂ)
    rw [sub_add_cancel, show ‖(1 / 4 : ℂ)‖ = (1 / 4 : ℝ) by norm_num] at htri; linarith
  have htail1 : (1 / (2 * Real.pi)) * ((∫ θ in θ0..(e / 4), |F_ev n e θ|) + (∫ θ in (-(e / 4))..(-θ0), |F_ev n e θ|)) ≤
      (7 / 1000 : ℝ) * S := by
    have h := even_tail_slab_le hn hθ0_pos hθ0_le_e4 (by linarith) (by norm_num : (0 : ℝ) < 17 / 16)
      (by nlinarith [sq_nonneg e])
      (fun θ h1 h2 => hR_small_bd θ (by rw [abs_of_pos (lt_of_lt_of_le hθ0_pos h1)]; exact h2))
      (fun θ h1 h2 => hR_small_bd (-θ) (by rw [abs_neg, abs_of_pos (lt_of_lt_of_le hθ0_pos h1)]; exact h2))
    dsimp only [] at h
    have hrat : θ0 / σ = 3 / 2 := by rw [hθ0_eq]; field_simp [hσ_pos.ne']
    have harg : -θ0 ^ 2 / ((17 / 16 : ℝ) * σ ^ 2) = -(36 / 17 : ℝ) := by
      rw [hθ0_eq]; field_simp [hσ_pos.ne']; ring
    rw [hrat, harg] at h
    have hexp : Real.exp (-(36 / 17 : ℝ)) ≤ 0.125 := exp_neg_le_of_taylor7 (by norm_num) (by norm_num) (by norm_num)
    have hnum : 0.221 * 1.01 * 1.01 * (33 / 100 : ℝ) * ((17 / 16 : ℝ) * Real.exp (-(36 / 17 : ℝ)) / (3 / 2)) ≤ 7 / 1000 := by
      nlinarith
    exact le_trans h (mul_le_mul_of_nonneg_right hnum (by positivity))
  have htail2 : (1 / (2 * Real.pi)) * ((∫ θ in (e / 4)..(e / 2), |F_ev n e θ|) + (∫ θ in (-(e / 2))..(-(e / 4)), |F_ev n e θ|)) ≤
      (3 / 1000 : ℝ) * S := by
    have h := even_tail_slab_le hn (a := e / 4) (b := e / 2) (k := 5 / 4) (Rbd := 45 / 100)
      (by linarith) (by linarith) (by linarith) (by norm_num)
      (by nlinarith [sq_nonneg e])
      (fun θ h1 h2 => R_eval_near_zero_le he he_hi (by rw [abs_of_pos (by linarith)]; linarith))
      (fun θ h1 h2 => R_eval_near_zero_le he he_hi (by rw [abs_neg, abs_of_pos (by linarith)]; linarith))
    dsimp only [] at h
    have hratio : 2 ≤ (e / 4) / σ := by
      have : (e / 4) / σ = Real.sqrt (a0 / e) / 4 := by
        dsimp only [σ]; rw [Real.sqrt_div (by linarith : 0 ≤ a0), Real.sqrt_div he.le]
        field_simp [he.ne', (Real.sqrt_pos.mpr he).ne', (Real.sqrt_pos.mpr (by linarith : 0 < a0)).ne']
      rw [this]; linarith
    have hsq_ge : 4 ≤ (e / 4) ^ 2 / σ ^ 2 := by
      have : ((e / 4) / σ) ^ 2 = (e / 4) ^ 2 / σ ^ 2 := by ring
      nlinarith
    have hexp : Real.exp (-(e / 4) ^ 2 / ((5 / 4 : ℝ) * σ ^ 2)) ≤ 0.045 := by
      have h1 : Real.exp (-(e / 4) ^ 2 / ((5 / 4 : ℝ) * σ ^ 2)) ≤ Real.exp (-(16 / 5 : ℝ)) := by
        apply Real.exp_le_exp.mpr
        rw [show -(e / 4) ^ 2 / ((5 / 4 : ℝ) * σ ^ 2) = -((4 / 5 : ℝ) * ((e / 4) ^ 2 / σ ^ 2)) by ring]
        linarith
      exact le_trans h1 (exp_neg_le_of_taylor7 (by norm_num) (by norm_num) (by norm_num))
    have hdiv : (5 / 4 : ℝ) * Real.exp (-(e / 4) ^ 2 / ((5 / 4 : ℝ) * σ ^ 2)) / ((e / 4) / σ) ≤ (5 / 4 : ℝ) * 0.045 / 2 :=
      div_le_div₀ (by norm_num) (mul_le_mul_of_nonneg_left hexp (by norm_num)) (by norm_num) hratio
    have hnum : 0.221 * 1.01 * 1.01 * (45 / 100 : ℝ) * ((5 / 4 : ℝ) * Real.exp (-(e / 4) ^ 2 / ((5 / 4 : ℝ) * σ ^ 2)) / ((e / 4) / σ)) ≤ 3 / 1000 := by
      nlinarith
    exact le_trans h (mul_le_mul_of_nonneg_right hnum (by positivity))
  have htail3 : (1 / (2 * Real.pi)) * ((∫ θ in (e / 2)..e, |F_ev n e θ|) + (∫ θ in (-e)..(-(e / 2)), |F_ev n e θ|)) ≤
      (1 / 1000 : ℝ) * S := by
    have h := even_tail_slab_le hn (a := e / 2) (b := e) (k := 2) (Rbd := 45 / 100)
      (by linarith) (by linarith) le_rfl (by norm_num)
      (by nlinarith [sq_nonneg e])
      (fun θ h1 h2 => R_eval_near_zero_le he he_hi (by rw [abs_of_pos (by linarith)]; linarith))
      (fun θ h1 h2 => R_eval_near_zero_le he he_hi (by rw [abs_neg, abs_of_pos (by linarith)]; linarith))
    dsimp only [] at h
    have hratio : 4 ≤ (e / 2) / σ := by
      have : (e / 2) / σ = Real.sqrt (a0 / e) / 2 := by
        dsimp only [σ]; rw [Real.sqrt_div (by linarith : 0 ≤ a0), Real.sqrt_div he.le]
        field_simp [he.ne', (Real.sqrt_pos.mpr he).ne', (Real.sqrt_pos.mpr (by linarith : 0 < a0)).ne']
      rw [this]; linarith
    have hsq_ge : 16 ≤ (e / 2) ^ 2 / σ ^ 2 := by
      have : ((e / 2) / σ) ^ 2 = (e / 2) ^ 2 / σ ^ 2 := by ring
      nlinarith
    have hexp : Real.exp (-(e / 2) ^ 2 / (2 * σ ^ 2)) ≤ 0.002 := by
      have h1 : Real.exp (-(e / 2) ^ 2 / (2 * σ ^ 2)) ≤ Real.exp (-8) := by
        apply Real.exp_le_exp.mpr
        rw [show -(e / 2) ^ 2 / (2 * σ ^ 2) = -((1 / 2 : ℝ) * ((e / 2) ^ 2 / σ ^ 2)) by ring]
        linarith
      exact le_trans h1 (exp_neg_le_of_taylor7 (by norm_num) (by norm_num) (by norm_num))
    have hdiv : 2 * Real.exp (-(e / 2) ^ 2 / (2 * σ ^ 2)) / ((e / 2) / σ) ≤ 2 * 0.002 / 4 :=
      div_le_div₀ (by norm_num) (mul_le_mul_of_nonneg_left hexp (by norm_num)) (by norm_num) hratio
    have hnum : 0.221 * 1.01 * 1.01 * (45 / 100 : ℝ) * (2 * Real.exp (-(e / 2) ^ 2 / (2 * σ ^ 2)) / ((e / 2) / σ)) ≤ 1 / 1000 := by
      nlinarith
    exact le_trans h (mul_le_mul_of_nonneg_right hnum (by positivity))
  exact ⟨htail1, htail2, htail3⟩

private lemma even_mid_arc_le {n : ℕ} (hn : 10000 ≤ n) :
    let e := Real.sqrt (a0 / (n : ℝ))
    let S := e * Real.exp (2 * a0 / e)
    (1 / (2 * Real.pi)) * ((∫ θ in e..(4 * e), |F_ev n e θ|) + (∫ θ in (-(4 * e))..(-e), |F_ev n e θ|)) ≤ (1 / 1000 : ℝ) * S := by
  intro e S
  have ha0_gt := a0_gt
  obtain ⟨he, he_sq, he_hi, ha0_div_e, _, _⟩ := even_basic_params hn
  change 0 < e at he; change e ^ 2 = a0 / (n : ℝ) at he_sq
  change e ≤ 0.00642 at he_hi; change 64 ≤ a0 / e at ha0_div_e
  have hne_eq : (n : ℝ) * e = a0 / e := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    field_simp [he.ne', hn_pos.ne'] at he_sq ⊢; nlinarith
  have hcircle_PR := even_circle_PR he he_hi
  let F := F_ev n e
  have hF_cont : Continuous F := integrable_integrand n he
  -- 3. Mid arc: e <= |θ| <= 4e
  have hmid_pt : ∀ θ : ℝ, e ≤ |θ| → |θ| ≤ 4 * e →
      |F θ| ≤ (6 / e ^ 2) * Real.exp (a0 / (2 * e)) * Real.exp (a0 / e) := by
    intro θ h1 h2
    have hD := D_eval_cone_le he he_hi h2
    have hre : ((a0 : ℂ) / ⟨e, θ⟩).re ≤ a0 / (2 * e) := by
      rw [div_eq_mul_inv, Complex.re_ofReal_mul, re_inv_eq]; simp
      have hθ2 : e ^ 2 ≤ θ ^ 2 := by rw [← sq_abs θ]; exact pow_le_pow_left₀ he.le h1 2
      have hden : 2 * e ^ 2 ≤ e ^ 2 + θ ^ 2 := by linarith
      calc a0 * (e / (e ^ 2 + θ ^ 2)) ≤ a0 * (e / (2 * e ^ 2)) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left he.le (by positivity) hden) (by linarith)
        _ = a0 / (2 * e) := by field_simp [he.ne']
    calc |F θ| ≤ ‖D_eval ⟨e, θ⟩‖ * (‖Psi_eval ⟨e, θ⟩‖ * ‖R_eval ⟨e, θ⟩‖) * Real.exp (a0 / e) := by
          dsimp only [F]
          refine le_trans (Complex.abs_re_le_norm _) ?_
          unfold G_eval; rw [norm_mul, norm_mul, norm_mul, Complex.norm_exp,
            show ((n : ℂ) * ⟨e, θ⟩).re = a0 / e by simp [hne_eq]]; ring_nf; exact le_rfl
      _ ≤ Real.exp (a0 / (2 * e)) * (6 / e ^ 2) * Real.exp (a0 / e) :=
          mul_le_mul (mul_le_mul (le_trans hD (Real.exp_le_exp.mpr hre)) (hcircle_PR θ) (by positivity) (by positivity))
            le_rfl (Real.exp_pos _).le (by positivity)
      _ = _ := by ring
  have hmid_bd : (1 / (2 * Real.pi)) * ((∫ θ in e..(4 * e), |F θ|) + (∫ θ in (-(4 * e))..(-e), |F θ|)) ≤
      (1 / 1000 : ℝ) * S := by
    have hp := intervalIntegral.integral_mono_on (μ := volume) (by linarith : e ≤ 4 * e)
      (hF_cont.abs.intervalIntegrable _ _) intervalIntegrable_const
      fun θ hθ => hmid_pt θ (by rw [abs_of_pos (by linarith [hθ.1])]; exact hθ.1) (by rw [abs_of_pos (by linarith [hθ.1])]; exact hθ.2)
    have hn' := intervalIntegral.integral_mono_on (μ := volume) (by linarith : -(4 * e) ≤ -e)
      (hF_cont.abs.intervalIntegrable _ _) intervalIntegrable_const
      fun θ hθ => hmid_pt θ (by rw [abs_of_neg (by linarith [hθ.2])]; linarith [hθ.2]) (by rw [abs_of_neg (by linarith [hθ.2])]; linarith [hθ.1])
    simp only [intervalIntegral.integral_const, smul_eq_mul] at hp hn'
    set x : ℝ := a0 / (2 * e)
    have hx_ge : 32 ≤ x := by dsimp only [x]; rw [show a0 / (2 * e) = (a0 / e) / 2 by ring]; linarith
    have hdec := sq_mul_exp_neg_le (by norm_num : (2 : ℝ) ≤ 32) hx_ge
    have hexp32 : Real.exp (-32) ≤ 1 / 1000000000 := by
      have hs := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 32) 13
      have hterm : (32 : ℝ) ^ 12 / Nat.factorial 12 ≤ Real.exp 32 := by
        have := Finset.single_le_sum (f := fun i => (32 : ℝ) ^ i / Nat.factorial i)
          (fun _ _ => by positivity) (by norm_num : 12 ∈ Finset.range 13)
        linarith
      rw [Real.exp_neg]
      exact le_trans (inv_anti₀ (by norm_num : (0 : ℝ) < 1000000000) (le_trans (by norm_num [Nat.factorial]) hterm)) (by norm_num)
    have hinv_e2 : 1 / e ^ 2 = (2 / a0) ^ 2 * x ^ 2 := by dsimp only [x]; field_simp [he.ne', (by linarith : a0 ≠ 0)]
    have hcoeff : (1 / (2 * Real.pi)) * (6 * (6 / e ^ 2) * Real.exp (-x)) ≤ 1 / 1000 := by
      calc (1 / (2 * Real.pi)) * (6 * (6 / e ^ 2) * Real.exp (-x))
          = (18 / Real.pi) * (2 / a0) ^ 2 * (x ^ 2 * Real.exp (-x)) := by
              rw [show (6 : ℝ) / e ^ 2 = 6 * (1 / e ^ 2) by ring, hinv_e2]; ring
        _ ≤ (18 / 3) * (2 / 0.41) ^ 2 * (32 ^ 2 * (1 / 1000000000)) := by
            have h1 : 18 / Real.pi ≤ 18 / 3 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) Real.pi_gt_three.le
            have h2 : (2 / a0) ^ 2 ≤ (2 / 0.41) ^ 2 :=
              pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_left (by norm_num) (by norm_num) ha0_gt.le) 2
            have h3 : x ^ 2 * Real.exp (-x) ≤ 32 ^ 2 * (1 / 1000000000) :=
              le_trans hdec (mul_le_mul_of_nonneg_left hexp32 (by norm_num))
            exact mul_le_mul (mul_le_mul h1 h2 (by positivity) (by norm_num)) h3 (by positivity) (by norm_num)
        _ ≤ 1 / 1000 := by norm_num
    have hexp_eq : Real.exp (a0 / (2 * e)) * Real.exp (a0 / e) = Real.exp (-x) * Real.exp (2 * a0 / e) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; dsimp only [x]; ring
    calc (1 / (2 * Real.pi)) * ((∫ θ in e..(4 * e), |F θ|) + (∫ θ in (-(4 * e))..(-e), |F θ|))
        ≤ (1 / (2 * Real.pi)) * (6 * (6 / e ^ 2) * Real.exp (-x)) * S := by
          dsimp only [S]
          have : (∫ θ in e..(4 * e), |F θ|) + (∫ θ in (-(4 * e))..(-e), |F θ|) ≤
              6 * e * ((6 / e ^ 2) * (Real.exp (-x) * Real.exp (2 * a0 / e))) := by rw [← hexp_eq]; linarith
          calc _ ≤ (1 / (2 * Real.pi)) * (6 * e * ((6 / e ^ 2) * (Real.exp (-x) * Real.exp (2 * a0 / e)))) :=
                mul_le_mul_of_nonneg_left this (by positivity)
            _ = _ := by ring
      _ ≤ (1 / 1000 : ℝ) * S := mul_le_mul_of_nonneg_right hcoeff (by positivity)
  exact hmid_bd

private lemma even_pi_arc_le {n : ℕ} (hn : 10000 ≤ n) :
    let e := Real.sqrt (a0 / (n : ℝ))
    let S := e * Real.exp (2 * a0 / e)
    (1 / (2 * Real.pi)) * ((∫ θ in (Real.pi - 4 * e)..Real.pi, |F_ev n e θ|) + (∫ θ in (-Real.pi)..(-Real.pi + 4 * e), |F_ev n e θ|)) ≤ (1 / 1000 : ℝ) * S := by
  intro e S
  have ha0_gt := a0_gt
  obtain ⟨he, he_sq, he_hi, ha0_div_e, _, _⟩ := even_basic_params hn
  change 0 < e at he; change e ^ 2 = a0 / (n : ℝ) at he_sq
  change e ≤ 0.00642 at he_hi; change 64 ≤ a0 / e at ha0_div_e
  have hne_eq : (n : ℝ) * e = a0 / e := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    field_simp [he.ne', hn_pos.ne'] at he_sq ⊢; nlinarith
  have hcircle_PR := even_circle_PR he he_hi
  let F := F_ev n e
  have hF_cont : Continuous F := integrable_integrand n he
  -- 4. Near-π arc: |θ - π| <= 4e and |θ + π| <= 4e
  have hpi_pt : ∀ δ : ℝ, |δ| ≤ 4 * e →
      |F (Real.pi - δ)| ≤ (18 * Real.sqrt (Real.pi / (8 * e)) / (e * Real.sqrt e)) * Real.exp (a0 / e) := by
    intro δ hδ
    have hD_per : D_eval ⟨e, Real.pi - δ⟩ = D_eval ⟨e, -δ⟩ := by
      have := D_eval_add_pi_I ⟨e, -δ⟩
      have heq : (⟨e, -δ⟩ : ℂ) + Real.pi * Complex.I = ⟨e, Real.pi - δ⟩ := by
        apply Complex.ext <;> simp; ring
      rw [heq] at this; exact this
    have hD := D_eval_cone_le he he_hi (by rwa [abs_neg] : |-δ| ≤ 4 * e)
    have hP := Psi_eval_near_pi he he_hi hδ
    have hw_nn : 0 ≤ ((a0 : ℂ) / ⟨e, -δ⟩).re := by
      rw [div_eq_mul_inv, Complex.re_ofReal_mul, re_inv_eq]; simp; positivity
    have hDP : ‖D_eval ⟨e, Real.pi - δ⟩‖ * ‖Psi_eval ⟨e, Real.pi - δ⟩‖ ≤
        6 * Real.sqrt (Real.pi / (8 * e)) := by
      rw [hD_per]
      calc _ ≤ Real.exp ((a0 : ℂ) / ⟨e, -δ⟩).re *
              (6 * Real.sqrt (Real.pi / (8 * e)) * Real.exp (-3 * ((a0 : ℂ) / ⟨e, -δ⟩).re)) :=
            mul_le_mul hD hP (norm_nonneg _) (by positivity)
        _ = 6 * Real.sqrt (Real.pi / (8 * e)) * Real.exp (-2 * ((a0 : ℂ) / ⟨e, -δ⟩).re) := by
            rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
        _ ≤ 6 * Real.sqrt (Real.pi / (8 * e)) * 1 :=
            mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr (by linarith)) (by positivity)
        _ = _ := mul_one _
    calc |F (Real.pi - δ)|
        ≤ (‖D_eval ⟨e, Real.pi - δ⟩‖ * ‖Psi_eval ⟨e, Real.pi - δ⟩‖) * ‖R_eval ⟨e, Real.pi - δ⟩‖ * Real.exp (a0 / e) := by
          dsimp only [F]; refine le_trans (Complex.abs_re_le_norm _) ?_
          unfold G_eval; rw [norm_mul, norm_mul, norm_mul, Complex.norm_exp,
            show ((n : ℂ) * ⟨e, Real.pi - δ⟩).re = a0 / e by simp [hne_eq]]
      _ ≤ (6 * Real.sqrt (Real.pi / (8 * e))) * (3 / (e * Real.sqrt e)) * Real.exp (a0 / e) :=
          mul_le_mul (mul_le_mul hDP (R_eval_circle_le he he_hi _) (norm_nonneg _) (by positivity))
            le_rfl (Real.exp_pos _).le (by positivity)
      _ = _ := by ring
  have hpi_bd : (1 / (2 * Real.pi)) *
      ((∫ θ in (Real.pi - 4 * e)..Real.pi, |F θ|) + (∫ θ in (-Real.pi)..(-Real.pi + 4 * e), |F θ|)) ≤
      (1 / 1000 : ℝ) * S := by
    have hp := intervalIntegral.integral_mono_on (μ := volume) (by linarith : Real.pi - 4 * e ≤ Real.pi)
      (hF_cont.abs.intervalIntegrable _ _) intervalIntegrable_const
      fun θ hθ => by
        have := hpi_pt (Real.pi - θ) (by rw [abs_of_nonneg (by linarith [hθ.2])]; linarith [hθ.1])
        simpa only [sub_sub_cancel] using this
    have hn' := intervalIntegral.integral_mono_on (μ := volume) (by linarith : -Real.pi ≤ -Real.pi + 4 * e)
      (hF_cont.abs.intervalIntegrable _ _) intervalIntegrable_const
      fun θ hθ => by
        have hper_F : F θ = F (θ + 2 * Real.pi) := by
          dsimp only [F, F_ev]
          have heq : (⟨e, θ + 2 * Real.pi⟩ : ℂ) = ⟨e, θ⟩ + 2 * Real.pi * Complex.I := by
            apply Complex.ext <;> simp
          have hG := G_eval_eq_tsum (e := e) (θ := θ + 2 * Real.pi) he
          have hR := R_eval_eq_tsum (e := e) (θ := θ + 2 * Real.pi) he
          have hexp_p : ∀ m : ℕ, Complex.exp (-(⟨e, θ + 2 * Real.pi⟩ : ℂ) * (m : ℂ)) =
              Complex.exp (-(⟨e, θ⟩ : ℂ) * (m : ℂ)) := fun m => by
            have h1 : -((⟨e, θ⟩ : ℂ) + 2 * Real.pi * Complex.I) * (m : ℂ) =
                -(⟨e, θ⟩ : ℂ) * (m : ℂ) + (((-(m : ℤ)) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
              push_cast; ring
            rw [heq, h1, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
          have hexp_n : Complex.exp ((n : ℂ) * ⟨e, θ + 2 * Real.pi⟩) = Complex.exp ((n : ℂ) * ⟨e, θ⟩) := by
            have h1 : (n : ℂ) * ((⟨e, θ⟩ : ℂ) + 2 * Real.pi * Complex.I) =
                (n : ℂ) * ⟨e, θ⟩ + (((n : ℤ)) : ℂ) * (2 * Real.pi * Complex.I) := by
              push_cast; ring
            rw [heq, h1, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
          rw [hG, hR, G_eval_eq_tsum he, R_eval_eq_tsum he, hexp_n]
          simp_rw [hexp_p]
        rw [hper_F]
        have := hpi_pt (-Real.pi - θ) (by rw [abs_of_nonpos (by linarith [hθ.1])]; linarith [hθ.2])
        rw [show Real.pi - (-Real.pi - θ) = θ + 2 * Real.pi by ring] at this
        exact this
    simp only [intervalIntegral.integral_const, smul_eq_mul] at hp hn'
    have hsqrt_simp : Real.sqrt (Real.pi / (8 * e)) / (e * Real.sqrt e) =
        Real.sqrt (Real.pi / 8) / e ^ 2 := by
      rw [show Real.pi / (8 * e) = (Real.pi / 8) / e by ring, Real.sqrt_div (by positivity)]
      have hsq : Real.sqrt e * Real.sqrt e = e := Real.mul_self_sqrt he.le
      field_simp [he.ne', (Real.sqrt_pos.mpr he).ne']; rw [sq, hsq]
    set x : ℝ := a0 / e
    have hdec := sq_mul_exp_neg_le (by norm_num : (2 : ℝ) ≤ 64) ha0_div_e
    have hexp64 : Real.exp (-64) ≤ 1 / 1000000000 := by
      have hs := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 64) 10
      have hterm : (64 : ℝ) ^ 9 / Nat.factorial 9 ≤ Real.exp 64 := by
        have := Finset.single_le_sum (f := fun i => (64 : ℝ) ^ i / Nat.factorial i)
          (fun _ _ => by positivity) (by norm_num : 9 ∈ Finset.range 10)
        linarith
      rw [Real.exp_neg]
      exact le_trans (inv_anti₀ (by norm_num : (0 : ℝ) < 1000000000) (le_trans (by norm_num [Nat.factorial]) hterm)) (by norm_num)
    have hinv_e2 : 1 / e ^ 2 = (1 / a0) ^ 2 * x ^ 2 := by dsimp only [x]; field_simp [he.ne', (by linarith : a0 ≠ 0)]
    have hsp8 : Real.sqrt (Real.pi / 8) ≤ 1 :=
      le_of_sq_le_sq (by rw [Real.sq_sqrt (by positivity)]; linarith [Real.pi_lt_four]) zero_le_one
    have hcoeff : (1 / (2 * Real.pi)) * (8 * (18 * Real.sqrt (Real.pi / 8) / e ^ 2) * Real.exp (-x)) ≤ 1 / 1000 := by
      calc _ = (72 * Real.sqrt (Real.pi / 8) / Real.pi) * (1 / a0) ^ 2 * (x ^ 2 * Real.exp (-x)) := by
              rw [show 18 * Real.sqrt (Real.pi / 8) / e ^ 2 = 18 * Real.sqrt (Real.pi / 8) * (1 / e ^ 2) by ring, hinv_e2]; ring
        _ ≤ (72 * 1 / 3) * (1 / 0.41) ^ 2 * (64 ^ 2 * (1 / 1000000000)) := by
            have h1 : 72 * Real.sqrt (Real.pi / 8) / Real.pi ≤ 72 * 1 / 3 :=
              div_le_div₀ (by norm_num) (by linarith) (by norm_num) Real.pi_gt_three.le
            have h2 : (1 / a0) ^ 2 ≤ (1 / 0.41) ^ 2 :=
              pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_left (by norm_num) (by norm_num) ha0_gt.le) 2
            have h3 : x ^ 2 * Real.exp (-x) ≤ 64 ^ 2 * (1 / 1000000000) :=
              le_trans hdec (mul_le_mul_of_nonneg_left hexp64 (by norm_num))
            exact mul_le_mul (mul_le_mul h1 h2 (by positivity) (by norm_num)) h3 (by positivity) (by norm_num)
        _ ≤ 1 / 1000 := by norm_num
    have hexp_eq : Real.exp (a0 / e) = Real.exp (-x) * Real.exp (2 * a0 / e) := by
      rw [← Real.exp_add]; congr 1; dsimp only [x]; ring
    calc (1 / (2 * Real.pi)) * ((∫ θ in (Real.pi - 4 * e)..Real.pi, |F θ|) +
            (∫ θ in (-Real.pi)..(-Real.pi + 4 * e), |F θ|))
        ≤ (1 / (2 * Real.pi)) * (8 * (18 * Real.sqrt (Real.pi / 8) / e ^ 2) * Real.exp (-x)) * S := by
          dsimp only [S]
          have hsum_le : (∫ θ in (Real.pi - 4 * e)..Real.pi, |F θ|) +
              (∫ θ in (-Real.pi)..(-Real.pi + 4 * e), |F θ|) ≤
              8 * e * ((18 * Real.sqrt (Real.pi / 8) / e ^ 2) * (Real.exp (-x) * Real.exp (2 * a0 / e))) := by
            rw [← hexp_eq]
            have hrew : 18 * Real.sqrt (Real.pi / (8 * e)) / (e * Real.sqrt e) =
                18 * Real.sqrt (Real.pi / 8) / e ^ 2 := by rw [mul_div_assoc, hsqrt_simp, mul_div_assoc]
            rw [hrew] at hp hn'
            linarith
          calc _ ≤ (1 / (2 * Real.pi)) * (8 * e * ((18 * Real.sqrt (Real.pi / 8) / e ^ 2) * (Real.exp (-x) * Real.exp (2 * a0 / e)))) :=
                mul_le_mul_of_nonneg_left hsum_le (by positivity)
            _ = _ := by ring
      _ ≤ (1 / 1000 : ℝ) * S := mul_le_mul_of_nonneg_right hcoeff (by positivity)
  exact hpi_bd

private lemma even_far_arc_le {n : ℕ} (hn : 10000 ≤ n) :
    let e := Real.sqrt (a0 / (n : ℝ))
    let S := e * Real.exp (2 * a0 / e)
    (1 / (2 * Real.pi)) * ((∫ θ in (4 * e)..(Real.pi - 4 * e), |F_ev n e θ|) + (∫ θ in (-(Real.pi - 4 * e))..(-(4 * e)), |F_ev n e θ|)) ≤ (1 / 1000 : ℝ) * S := by
  intro e S
  have ha0_gt := a0_gt
  obtain ⟨he, he_sq, he_hi, ha0_div_e, _, _⟩ := even_basic_params hn
  change 0 < e at he; change e ^ 2 = a0 / (n : ℝ) at he_sq
  change e ≤ 0.00642 at he_hi; change 64 ≤ a0 / e at ha0_div_e
  have hne_eq : (n : ℝ) * e = a0 / e := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    field_simp [he.ne', hn_pos.ne'] at he_sq ⊢; nlinarith
  have hcircle_PR := even_circle_PR he he_hi
  let F := F_ev n e
  have hF_cont : Continuous F := integrable_integrand n he
  -- 5. Far arc: 4e <= |θ| <= π - 4e
  have hfar_pt : ∀ θ : ℝ, 4 * e ≤ |θ| → |θ| ≤ Real.pi - 4 * e →
      |F θ| ≤ (6 * Real.exp (1 / 10) / e ^ 2) * Real.exp (-(157 / 1000) / e) * Real.exp (2 * a0 / e) := by
    intro θ h1 h2
    have hD := D_eval_far_arc_le he he_hi h1 h2
    calc |F θ| ≤ ‖D_eval ⟨e, θ⟩‖ * (‖Psi_eval ⟨e, θ⟩‖ * ‖R_eval ⟨e, θ⟩‖) * Real.exp (a0 / e) := by
          dsimp only [F]; refine le_trans (Complex.abs_re_le_norm _) ?_
          unfold G_eval; rw [norm_mul, norm_mul, norm_mul, Complex.norm_exp,
            show ((n : ℂ) * ⟨e, θ⟩).re = a0 / e by simp [hne_eq]]; ring_nf; exact le_rfl
      _ ≤ Real.exp (a0 / e - (157 / 1000) / e + 1 / 10) * (6 / e ^ 2) * Real.exp (a0 / e) :=
          mul_le_mul (mul_le_mul hD (hcircle_PR θ) (by positivity) (by positivity))
            le_rfl (Real.exp_pos _).le (by positivity)
      _ = _ := by
          have hexp : Real.exp (a0 / e - (157 / 1000) / e + 1 / 10) * Real.exp (a0 / e) =
              Real.exp (1 / 10) * Real.exp (-(157 / 1000) / e) * Real.exp (2 * a0 / e) := by
            rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
          calc _ = (6 / e ^ 2) * (Real.exp (a0 / e - (157 / 1000) / e + 1 / 10) * Real.exp (a0 / e)) := by ring
            _ = _ := by rw [hexp]; ring
  have hfar_bd : (1 / (2 * Real.pi)) *
      ((∫ θ in (4 * e)..(Real.pi - 4 * e), |F θ|) + (∫ θ in (-(Real.pi - 4 * e))..(-(4 * e)), |F θ|)) ≤
      (1 / 1000 : ℝ) * S := by
    have h4e_le : 4 * e ≤ Real.pi - 4 * e := by linarith [Real.pi_gt_three]
    have hp := intervalIntegral.integral_mono_on (μ := volume) h4e_le
      (hF_cont.abs.intervalIntegrable _ _) intervalIntegrable_const
      fun θ hθ => hfar_pt θ (by rw [abs_of_pos (by linarith [hθ.1])]; exact hθ.1) (by rw [abs_of_pos (by linarith [hθ.1])]; exact hθ.2)
    have hn' := intervalIntegral.integral_mono_on (μ := volume) (by linarith : -(Real.pi - 4 * e) ≤ -(4 * e))
      (hF_cont.abs.intervalIntegrable _ _) intervalIntegrable_const
      fun θ hθ => hfar_pt θ (by rw [abs_of_neg (by linarith [hθ.2])]; linarith [hθ.2]) (by rw [abs_of_neg (by linarith [hθ.2])]; linarith [hθ.1])
    simp only [intervalIntegral.integral_const, smul_eq_mul] at hp hn'
    set x : ℝ := (157 / 1000 : ℝ) / e
    have hx_ge : (24.45 : ℝ) ≤ x := by dsimp only [x]; rw [le_div_iff₀ he]; linarith
    have hdec := cube_mul_exp_neg_le (by norm_num : (3 : ℝ) ≤ 24.45) hx_ge
    have hexp24 : Real.exp (-24.45) ≤ 3.5e-11 := by
      have hs := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 24.45) 31
      rw [Real.exp_neg]
      have hlb : (1 / 3.5e-11 : ℝ) ≤ ∑ i ∈ Finset.range 31, (24.45 : ℝ) ^ i / Nat.factorial i := by
        have hsub : ({19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30} : Finset ℕ) ⊆ Finset.range 31 := by
          intro k hk; simp only [Finset.mem_insert, Finset.mem_singleton] at hk; simp only [Finset.mem_range]; omega
        have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
          (f := fun i => (24.45 : ℝ) ^ i / Nat.factorial i)
        calc (1 / 3.5e-11 : ℝ)
            ≤ ∑ i ∈ ({19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30} : Finset ℕ), (24.45 : ℝ) ^ i / Nat.factorial i := by
              norm_num [Nat.factorial]
          _ ≤ _ := h1
      have hinv := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 3.5e-11) (le_trans hlb hs)
      simpa only [one_div, inv_inv] using hinv
    have he01 : Real.exp (1 / 10) ≤ 1.11 := by
      have := Real.exp_bound (x := 1 / 10) (by norm_num) (by norm_num : 0 < 3)
      simp [Finset.sum_range_succ, Nat.factorial] at this
      linarith [(abs_le.mp this).2]
    have hinv_e3 : 1 / e ^ 3 = (1 / (157 / 1000 : ℝ)) ^ 3 * x ^ 3 := by
      dsimp only [x]; field_simp [he.ne']
    have hcoeff : 6 * Real.exp (1 / 10) / e ^ 3 * Real.exp (-x) ≤ 1 / 1000 := by
      calc 6 * Real.exp (1 / 10) / e ^ 3 * Real.exp (-x)
          = 6 * Real.exp (1 / 10) * (1 / (157 / 1000 : ℝ)) ^ 3 * (x ^ 3 * Real.exp (-x)) := by
              rw [show 6 * Real.exp (1 / 10) / e ^ 3 = 6 * Real.exp (1 / 10) * (1 / e ^ 3) by ring, hinv_e3]; ring
        _ ≤ 6 * 1.11 * (1 / (157 / 1000 : ℝ)) ^ 3 * ((24.45 : ℝ) ^ 3 * 3.5e-11) :=
            mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he01 (by norm_num)) (by norm_num))
              (le_trans hdec (mul_le_mul_of_nonneg_left hexp24 (by norm_num)))
              (by positivity) (by norm_num)
        _ ≤ 1 / 1000 := by norm_num
    have hlen_le : ((Real.pi - 4 * e) - 4 * e) + (-(4 * e) - -(Real.pi - 4 * e)) ≤ 2 * Real.pi := by linarith
    calc (1 / (2 * Real.pi)) * ((∫ θ in (4 * e)..(Real.pi - 4 * e), |F θ|) +
            (∫ θ in (-(Real.pi - 4 * e))..(-(4 * e)), |F θ|))
        ≤ (1 / (2 * Real.pi)) * (2 * Real.pi * ((6 * Real.exp (1 / 10) / e ^ 2) * Real.exp (-x) * Real.exp (2 * a0 / e))) := by
          have : -(157 / 1000 : ℝ) / e = -x := by dsimp only [x]; ring
          rw [this] at hp hn'
          have hsum_le : (∫ θ in (4 * e)..(Real.pi - 4 * e), |F θ|) +
              (∫ θ in (-(Real.pi - 4 * e))..(-(4 * e)), |F θ|) ≤
              2 * Real.pi * ((6 * Real.exp (1 / 10) / e ^ 2) * Real.exp (-x) * Real.exp (2 * a0 / e)) := by
            have hm := mul_le_mul_of_nonneg_right hlen_le
              (show (0 : ℝ) ≤ (6 * Real.exp (1 / 10) / e ^ 2) * Real.exp (-x) * Real.exp (2 * a0 / e) by positivity)
            linarith
          exact mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = (6 * Real.exp (1 / 10) / e ^ 3 * Real.exp (-x)) * S := by
          dsimp only [S]; field_simp [Real.pi_pos.ne', he.ne']
      _ ≤ (1 / 1000 : ℝ) * S := mul_le_mul_of_nonneg_right hcoeff (by positivity)
  exact hfar_bd

theorem coeff_G_mul_R_ge_of_ge_10000 {n : ℕ} (hn : 10000 ≤ n) :
    let e := Real.sqrt (a0 / (n : ℝ))
    (20 / 1000 : ℝ) * e * Real.exp (2 * a0 / e) ≤ rc (G_ser * R_ser) n := by
  intro e
  have ha0_gt := a0_gt
  obtain ⟨he, _, he_hi, _, hsqrt_ea0, _⟩ := even_basic_params hn
  change 0 < e at he; change e ≤ 0.00642 at he_hi; change Real.sqrt (e / a0) ≤ 0.126 at hsqrt_ea0
  set S : ℝ := e * Real.exp (2 * a0 / e)
  set σ : ℝ := e * Real.sqrt (e / a0)
  set θ0 : ℝ := (3 / 2 : ℝ) * σ
  have hσ_pos : 0 < σ := by positivity
  have hθ0_pos : 0 < θ0 := by positivity
  have hθ0_le_e4 : θ0 ≤ e / 4 := by dsimp only [θ0, σ]; nlinarith
  let F := F_ev n e
  have hF_cont : Continuous F := integrable_integrand n he
  have hF_int : ∀ a b : ℝ, IntervalIntegrable F volume a b := fun a b => hF_cont.intervalIntegrable a b
  have hGR : rc (G_ser * R_ser) n = (1 / (2 * Real.pi)) * ∫ θ in (-Real.pi)..Real.pi, F θ :=
    rc_G_mul_R_eq_integral n he
  have hcentral : (38 / 1000 : ℝ) * S ≤ (1 / (2 * Real.pi)) * ∫ θ in (-θ0)..θ0, F θ := even_central_arc_ge hn
  obtain ⟨htail1, htail2, htail3⟩ := even_tail_arcs_le hn
  change (1 / (2 * Real.pi)) * ((∫ θ in θ0..(e / 4), |F θ|) + (∫ θ in (-(e / 4))..(-θ0), |F θ|)) ≤ (7 / 1000 : ℝ) * S at htail1
  change (1 / (2 * Real.pi)) * ((∫ θ in (e / 4)..(e / 2), |F θ|) + (∫ θ in (-(e / 2))..(-(e / 4)), |F θ|)) ≤ (3 / 1000 : ℝ) * S at htail2
  change (1 / (2 * Real.pi)) * ((∫ θ in (e / 2)..e, |F θ|) + (∫ θ in (-e)..(-(e / 2)), |F θ|)) ≤ (1 / 1000 : ℝ) * S at htail3
  have hmid_bd : (1 / (2 * Real.pi)) * ((∫ θ in e..(4 * e), |F θ|) + (∫ θ in (-(4 * e))..(-e), |F θ|)) ≤ (1 / 1000 : ℝ) * S := even_mid_arc_le hn
  have hpi_bd : (1 / (2 * Real.pi)) * ((∫ θ in (Real.pi - 4 * e)..Real.pi, |F θ|) + (∫ θ in (-Real.pi)..(-Real.pi + 4 * e), |F θ|)) ≤ (1 / 1000 : ℝ) * S := even_pi_arc_le hn
  have hfar_bd : (1 / (2 * Real.pi)) * ((∫ θ in (4 * e)..(Real.pi - 4 * e), |F θ|) + (∫ θ in (-(Real.pi - 4 * e))..(-(4 * e)), |F θ|)) ≤ (1 / 1000 : ℝ) * S := even_far_arc_le hn
  -- Assemble all arcs on [-π, π]
  have hsplit : ∫ θ in (-Real.pi)..Real.pi, F θ =
      (∫ θ in (-θ0)..θ0, F θ) +
      ((∫ θ in θ0..(e / 4), F θ) + (∫ θ in (-(e / 4))..(-θ0), F θ)) +
      ((∫ θ in (e / 4)..(e / 2), F θ) + (∫ θ in (-(e / 2))..(-(e / 4)), F θ)) +
      ((∫ θ in (e / 2)..e, F θ) + (∫ θ in (-e)..(-(e / 2)), F θ)) +
      ((∫ θ in e..(4 * e), F θ) + (∫ θ in (-(4 * e))..(-e), F θ)) +
      ((∫ θ in (4 * e)..(Real.pi - 4 * e), F θ) + (∫ θ in (-(Real.pi - 4 * e))..(-(4 * e)), F θ)) +
      ((∫ θ in (Real.pi - 4 * e)..Real.pi, F θ) + (∫ θ in (-Real.pi)..(-Real.pi + 4 * e), F θ)) := by
    have hL : ∫ θ in (-Real.pi)..(-θ0), F θ =
        (∫ θ in (-Real.pi)..(-Real.pi + 4 * e), F θ) +
        (∫ θ in (-(Real.pi - 4 * e))..(-(4 * e)), F θ) +
        (∫ θ in (-(4 * e))..(-e), F θ) +
        (∫ θ in (-e)..(-(e / 2)), F θ) +
        (∫ θ in (-(e / 2))..(-(e / 4)), F θ) +
        (∫ θ in (-(e / 4))..(-θ0), F θ) := by
      rw [show -(Real.pi - 4 * e) = -Real.pi + 4 * e by ring]
      have s1 := intervalIntegral.integral_add_adjacent_intervals (hF_int (-Real.pi) (-Real.pi + 4 * e)) (hF_int (-Real.pi + 4 * e) (-(4 * e)))
      have s2 := intervalIntegral.integral_add_adjacent_intervals (hF_int (-Real.pi) (-(4 * e))) (hF_int (-(4 * e)) (-e))
      have s3 := intervalIntegral.integral_add_adjacent_intervals (hF_int (-Real.pi) (-e)) (hF_int (-e) (-(e / 2)))
      have s4 := intervalIntegral.integral_add_adjacent_intervals (hF_int (-Real.pi) (-(e / 2))) (hF_int (-(e / 2)) (-(e / 4)))
      have s5 := intervalIntegral.integral_add_adjacent_intervals (hF_int (-Real.pi) (-(e / 4))) (hF_int (-(e / 4)) (-θ0))
      rw [← s5, ← s4, ← s3, ← s2, ← s1]
    have hR : ∫ θ in θ0..Real.pi, F θ =
        (∫ θ in θ0..(e / 4), F θ) +
        (∫ θ in (e / 4)..(e / 2), F θ) +
        (∫ θ in (e / 2)..e, F θ) +
        (∫ θ in e..(4 * e), F θ) +
        (∫ θ in (4 * e)..(Real.pi - 4 * e), F θ) +
        (∫ θ in (Real.pi - 4 * e)..Real.pi, F θ) := by
      have s1 := intervalIntegral.integral_add_adjacent_intervals (hF_int θ0 (e / 4)) (hF_int (e / 4) (e / 2))
      have s2 := intervalIntegral.integral_add_adjacent_intervals (hF_int θ0 (e / 2)) (hF_int (e / 2) e)
      have s3 := intervalIntegral.integral_add_adjacent_intervals (hF_int θ0 e) (hF_int e (4 * e))
      have s4 := intervalIntegral.integral_add_adjacent_intervals (hF_int θ0 (4 * e)) (hF_int (4 * e) (Real.pi - 4 * e))
      have s5 := intervalIntegral.integral_add_adjacent_intervals (hF_int θ0 (Real.pi - 4 * e)) (hF_int (Real.pi - 4 * e) Real.pi)
      rw [← s5, ← s4, ← s3, ← s2, ← s1]
    have htot := (intervalIntegral.integral_add_adjacent_intervals (hF_int (-Real.pi) (-θ0)) (hF_int (-θ0) θ0)).symm
    have htot2 := (intervalIntegral.integral_add_adjacent_intervals (hF_int (-Real.pi) θ0) (hF_int θ0 Real.pi)).symm
    rw [htot2, htot, hL, hR]; ring
  have hneg_ge : ∀ a b : ℝ, a ≤ b → -(∫ θ in a..b, |F θ|) ≤ ∫ θ in a..b, F θ := by
    intro a b hab
    rw [← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_mono_on (μ := volume) hab
      ((hF_cont.abs.neg).intervalIntegrable a b) (hF_int a b)
      fun θ _ => neg_abs_le (F θ)
  have hpair : ∀ a b c d : ℝ, a ≤ b → c ≤ d →
      -((1 / (2 * Real.pi)) * ((∫ θ in a..b, |F θ|) + (∫ θ in c..d, |F θ|))) ≤
        (1 / (2 * Real.pi)) * ((∫ θ in a..b, F θ) + (∫ θ in c..d, F θ)) := fun a b c d hab hcd => by
    have h := mul_le_mul_of_nonneg_left (add_le_add (hneg_ge a b hab) (hneg_ge c d hcd)) (by positivity : (0 : ℝ) ≤ 1 / (2 * Real.pi))
    rwa [← neg_add, mul_neg] at h
  have h1 := hpair θ0 (e / 4) (-(e / 4)) (-θ0) hθ0_le_e4 (by linarith)
  have h2 := hpair (e / 4) (e / 2) (-(e / 2)) (-(e / 4)) (by linarith) (by linarith)
  have h3 := hpair (e / 2) e (-e) (-(e / 2)) (by linarith) (by linarith)
  have h4 := hpair e (4 * e) (-(4 * e)) (-e) (by linarith) (by linarith)
  have h5 := hpair (4 * e) (Real.pi - 4 * e) (-(Real.pi - 4 * e)) (-(4 * e)) (by linarith [Real.pi_gt_three]) (by linarith [Real.pi_gt_three])
  have h6 := hpair (Real.pi - 4 * e) Real.pi (-Real.pi) (-Real.pi + 4 * e) (by linarith) (by linarith)
  rw [hGR, hsplit]
  simp only [mul_add]
  have hS_pos : 0 < S := by positivity
  have hgoal_eq : (20 / 1000 : ℝ) * e * Real.exp (2 * a0 / e) = (20 / 1000 : ℝ) * S := by dsimp only [S]; ring
  rw [hgoal_eq]
  linarith

theorem H2_coeff_nonneg_of_ge_10000 :
    ∀ n : ℕ, 10000 ≤ n → 0 ≤ PowerSeries.coeff (R := ℤ) n H2_ser := by
  intro n hn
  have hgr := coeff_G_mul_R_ge_of_ge_10000 hn
  obtain ⟨hA, hB⟩ := abs_coeff_PA_and_PDB_le hn
  set e := Real.sqrt (a0 / (n : ℝ))
  have hrc : rc H2_ser n = 4 * rc (G_ser * R_ser) n - 4 * rc (P_inf * A_ser) n +
      rc (P_inf * invD_inf * B_ser) n := by
    have hd := congrArg (fun f : PS => (PowerSeries.coeff (R := ℤ) n f : ℝ)) H2_decomposition
    simp only [map_add, map_sub] at hd
    have h4 : PowerSeries.coeff (R := ℤ) n ((4 : PS) * (G_ser * R_ser)) =
        4 * PowerSeries.coeff (R := ℤ) n (G_ser * R_ser) := by
      change PowerSeries.coeff n (PowerSeries.C (4 : ℤ) * (G_ser * R_ser)) = _
      rw [PowerSeries.coeff_C_mul]
    have h4' : PowerSeries.coeff (R := ℤ) n ((4 : PS) * (P_inf * A_ser)) =
        4 * PowerSeries.coeff (R := ℤ) n (P_inf * A_ser) := by
      change PowerSeries.coeff n (PowerSeries.C (4 : ℤ) * (P_inf * A_ser)) = _
      rw [PowerSeries.coeff_C_mul]
    rw [mul_assoc (4 : PS) G_ser R_ser, mul_assoc (4 : PS) P_inf A_ser, h4, h4'] at hd
    push_cast at hd
    simpa only [rc] using hd
  have hnn_r : 0 ≤ rc H2_ser n := by
    rw [hrc]
    have hA_hi := (abs_le.mp hA).2
    have hB_lo := (abs_le.mp hB).1
    have hS_nn : 0 ≤ e * Real.exp (2 * a0 / e) := by positivity
    linarith
  exact_mod_cast (show (0 : ℝ) ≤ (PowerSeries.coeff (R := ℤ) n H2_ser : ℝ) from hnn_r)

end Tripod

end

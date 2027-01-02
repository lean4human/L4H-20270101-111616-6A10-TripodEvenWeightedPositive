import Tripod.EvenLocalR
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

open scoped BigOperators
open Filter Topology MeasureTheory

noncomputable section

namespace Tripod

/-!  Part 1: Power-series evaluation identities on `z = ⟨e, θ⟩` (`0 < e`) -/

private lemma summable_norm_D_fin_term {z : ℂ} (hz : 0 < z.re) :
    Summable (fun m : ℕ => ‖Complex.exp (-2 * z * ((m + 1 : ℕ) : ℂ))‖) := by
  have hρ0 : 0 ≤ Real.exp (-2 * z.re) := (Real.exp_pos _).le
  have hρ1 : Real.exp (-2 * z.re) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hgeom : Summable (fun m : ℕ => Real.exp (-2 * z.re) ^ (m + 1)) :=
    (summable_geometric_of_lt_one hρ0 hρ1).comp_injective Nat.succ_injective
  refine hgeom.congr fun m => ?_
  rw [← Real.exp_nat_mul]
  have hre : (-2 * z * ((m + 1 : ℕ) : ℂ)).re = ((m + 1 : ℕ) : ℝ) * (-2 * z.re) := by
    simp [mul_comm, mul_left_comm]
  rw [Complex.norm_exp, hre]

private def D_fin (N : ℕ) : PS :=
  qPoch (-(qX ^ 2)) 2 N

private lemma D_fin_eq_prod (N : ℕ) :
    D_fin N = ∏ j ∈ Finset.range N, (1 + qX ^ (2 * (j + 1))) := by
  unfold D_fin qPoch
  refine Finset.prod_congr rfl fun j _ => ?_
  simp only [neg_mul, sub_neg_eq_add, qX, ← pow_add]
  congr 2; ring

private lemma coeff_D_fin_nonneg (N m : ℕ) :
    0 ≤ PowerSeries.coeff (R := ℤ) m (D_fin N) := by
  induction N generalizing m with
  | zero =>
    rw [D_fin_eq_prod, Finset.prod_range_zero, PowerSeries.coeff_one]
    split_ifs <;> norm_num
  | succ N ih =>
    rw [D_fin_eq_prod, Finset.prod_range_succ, ← D_fin_eq_prod, mul_add, mul_one, map_add]
    have h1 := ih m
    have h2 : 0 ≤ PowerSeries.coeff (R := ℤ) m (D_fin N * qX ^ (2 * (N + 1))) := by
      rw [mul_comm, show qX ^ (2 * (N + 1)) = (PowerSeries.X : PowerSeries ℤ) ^ (2 * (N + 1)) from rfl,
        PowerSeries.coeff_X_pow_mul']
      split_ifs
      · exact ih _
      · norm_num
    omega

private lemma coeff_D_fin_mono {N M m : ℕ} (hNM : N ≤ M) :
    PowerSeries.coeff (R := ℤ) m (D_fin N) ≤ PowerSeries.coeff (R := ℤ) m (D_fin M) := by
  induction hNM with
  | refl => exact le_rfl
  | step _ ih =>
    rename_i k _
    have hstep : PowerSeries.coeff (R := ℤ) m (D_fin k) ≤ PowerSeries.coeff (R := ℤ) m (D_fin (k + 1)) := by
      rw [show D_fin (k + 1) = D_fin k * (1 + qX ^ (2 * (k + 1))) by rw [D_fin_eq_prod, Finset.prod_range_succ, ← D_fin_eq_prod], mul_add, mul_one, map_add]
      have h2 : 0 ≤ PowerSeries.coeff (R := ℤ) m (D_fin k * qX ^ (2 * (k + 1))) := by
        rw [mul_comm, show qX ^ (2 * (k + 1)) = (PowerSeries.X : PowerSeries ℤ) ^ (2 * (k + 1)) from rfl,
          PowerSeries.coeff_X_pow_mul']
        split_ifs
        · exact coeff_D_fin_nonneg k _
        · norm_num
      omega
    exact le_trans ih hstep

private lemma coeff_D_fin_eq_zero_of_gt (N m : ℕ) (hm : N * (N + 1) < m) :
    PowerSeries.coeff (R := ℤ) m (D_fin N) = 0 := by
  induction N generalizing m with
  | zero =>
    rw [D_fin_eq_prod, Finset.prod_range_zero, PowerSeries.coeff_one]
    have hne : m ≠ 0 := by omega
    simp [hne]
  | succ N ih =>
    rw [D_fin_eq_prod, Finset.prod_range_succ, ← D_fin_eq_prod, mul_add, mul_one, map_add]
    have h1 : PowerSeries.coeff (R := ℤ) m (D_fin N) = 0 :=
      ih m (by nlinarith)
    have h2 : PowerSeries.coeff (R := ℤ) m (D_fin N * qX ^ (2 * (N + 1))) = 0 := by
      rw [mul_comm, show qX ^ (2 * (N + 1)) = (PowerSeries.X : PowerSeries ℤ) ^ (2 * (N + 1)) from rfl,
        PowerSeries.coeff_X_pow_mul']
      split_ifs with hle
      · have heq : (N + 1) * (N + 1 + 1) = N * (N + 1) + 2 * (N + 1) := by ring
        exact ih (m - 2 * (N + 1)) (by omega)
      · rfl
    rw [h1, h2, add_zero]

private lemma coeff_D_fin_eq_D_inf {N m : ℕ} (hm : m ≤ N) :
    PowerSeries.coeff (R := ℤ) m (D_fin N) = PowerSeries.coeff (R := ℤ) m D_inf := by
  have ha : PowerSeries.coeff (R := ℤ) 0 (-(qX ^ 2)) = 0 := by
    simp [qX]
  have hsp : D_inf = D_fin N * qPochInf (-(qX ^ 2) * qX ^ (2 * N)) 2 := by
    unfold D_inf D_fin
    exact qPochInf_split ha (by norm_num : 1 ≤ 2) N
  have htail : ∀ k : ℕ, 1 ≤ k → k ≤ N →
      PowerSeries.coeff (R := ℤ) k (qPochInf (-(qX ^ 2) * qX ^ (2 * N)) 2) = 0 := by
    intro k hk1 hkN
    have heq : qPochInf (-(qX ^ 2) * qX ^ (2 * N)) 2 =
        infProd (fun j => 1 - (-(qX ^ 2) * qX ^ (2 * N)) * qX ^ (2 * j)) := rfl
    have hfac : ∀ j : ℕ, ∀ d : ℕ, d ≤ N →
        PowerSeries.coeff (R := ℤ) d (1 - (-(qX ^ 2) * qX ^ (2 * N)) * qX ^ (2 * j)) =
        PowerSeries.coeff (R := ℤ) d (1 : PS) := by
      intro j d hd
      rw [map_sub]
      have hterm : (-(qX ^ 2) * qX ^ (2 * N)) * qX ^ (2 * j) = -(qX ^ (2 * N + 2 + 2 * j)) := by
        simp only [neg_mul, ← pow_add]; congr 2; ring
      rw [hterm, map_neg]
      have hz : PowerSeries.coeff (R := ℤ) d (qX ^ (2 * N + 2 + 2 * j)) = 0 := by
        rw [qX, PowerSeries.coeff_X_pow]; exact ite_eq_right (by omega : d ≠ 2 * N + 2 + 2 * j)
      rw [hz, neg_zero, sub_zero]
    have hst : ProdStable (fun j => 1 - (-(qX ^ 2) * qX ^ (2 * N)) * qX ^ (2 * j)) := by
      intro j d hdj
      rw [map_sub]
      have hterm : (-(qX ^ 2) * qX ^ (2 * N)) * qX ^ (2 * j) = -(qX ^ (2 * N + 2 + 2 * j)) := by
        simp only [neg_mul, ← pow_add]; congr 2; ring
      rw [hterm, map_neg]
      have hz : PowerSeries.coeff (R := ℤ) d (qX ^ (2 * N + 2 + 2 * j)) = 0 := by
        rw [qX, PowerSeries.coeff_X_pow]; exact ite_eq_right (by omega : d ≠ 2 * N + 2 + 2 * j)
      rw [hz, neg_zero, sub_zero]
    have hprod1 : EqMod N (qPochInf (-(qX ^ 2) * qX ^ (2 * N)) 2) 1 := by
      rw [heq]
      have h2 := infProd_eqMod_prod_range hst (N := N) (M := N + 1) (Nat.le_succ N)
      intro d hd
      rw [h2 d hd]
      have heq_p : ∀ M : ℕ, EqMod N (∏ j ∈ Finset.range M, (1 - (-(qX ^ 2) * qX ^ (2 * N)) * qX ^ (2 * j))) 1 := by
        intro M; induction M with
        | zero => simp [EqMod]
        | succ M ih =>
          rw [Finset.prod_range_succ]
          intro d' hd'
          rw [PowerSeries.coeff_mul, show PowerSeries.coeff (R := ℤ) d' 1 = PowerSeries.coeff (R := ℤ) d' (1 * 1) by simp, PowerSeries.coeff_mul]
          refine Finset.sum_congr rfl fun p hp => ?_
          have hs := Finset.mem_antidiagonal.mp hp
          rw [ih p.1 (by omega), hfac M p.2 (by omega)]
      exact heq_p (N + 1) d hd
    rw [hprod1 k hkN, PowerSeries.coeff_one]
    simp [show k ≠ 0 by omega]
  have h0 : PowerSeries.coeff (R := ℤ) 0 (qPochInf (-(qX ^ 2) * qX ^ (2 * N)) 2) = 1 := by
    unfold qPochInf
    have hst : ProdStable (fun j => 1 - (-(qX ^ 2) * qX ^ (2 * N)) * qX ^ (2 * j)) := by
      intro j d hdj
      rw [map_sub]
      have hterm : (-(qX ^ 2) * qX ^ (2 * N)) * qX ^ (2 * j) = -(qX ^ (2 * N + 2 + 2 * j)) := by
        simp only [neg_mul, ← pow_add]; congr 2; ring
      rw [hterm, map_neg]
      have hz : PowerSeries.coeff (R := ℤ) d (qX ^ (2 * N + 2 + 2 * j)) = 0 := by
        rw [qX, PowerSeries.coeff_X_pow]; exact ite_eq_right (by omega : d ≠ 2 * N + 2 + 2 * j)
      rw [hz, neg_zero, sub_zero]
    have h2 := infProd_eqMod_prod_range hst (N := 0) (M := 1) (by omega)
    rw [h2 0 le_rfl, Finset.prod_range_one, map_sub, PowerSeries.coeff_one]
    have hterm : (-(qX ^ 2) * qX ^ (2 * N)) * qX ^ (2 * 0) = -(qX ^ (2 * N + 2)) := by
      simp only [mul_zero, pow_zero, mul_one, neg_mul, ← pow_add]; congr 2; ring
    rw [hterm, map_neg, qX, PowerSeries.coeff_X_pow]
    simp
  rw [hsp, PowerSeries.coeff_mul]
  rw [Finset.sum_eq_single (m, 0)]
  · rw [h0, mul_one]
  · intro p hp hne
    rw [Finset.mem_antidiagonal] at hp
    have hp2 : 1 ≤ p.2 := by
      by_contra h
      push Not at h
      have : p.2 = 0 := by omega
      exact hne (Prod.ext (by omega) this)
    rw [htail p.2 hp2 (by omega), mul_zero]
  · intro h; exfalso; exact h (Finset.mem_antidiagonal.mpr (by omega))

private lemma coeff_D_inf_nonneg (m : ℕ) :
    0 ≤ PowerSeries.coeff (R := ℤ) m D_inf := by
  rw [← coeff_D_fin_eq_D_inf le_rfl]
  exact coeff_D_fin_nonneg m m

private lemma eval_D_fin_eq_prod (N : ℕ) (z : ℂ) :
    ∑' m : ℕ, (rc (D_fin N) m : ℂ) * Complex.exp (-z * (m : ℂ)) =
      ∏ j ∈ Finset.range N, (1 + Complex.exp (-2 * z * ((j + 1 : ℕ) : ℂ))) := by
  induction N with
  | zero =>
    rw [Finset.prod_range_zero, D_fin_eq_prod, Finset.prod_range_zero]
    rw [tsum_eq_single 0]
    · simp [rc]
    · intro m hm; simp [rc, PowerSeries.coeff_one, hm]
  | succ N ih =>
    have hfin_N : ∀ m : ℕ, N * (N + 1) < m →
        (rc (D_fin N) m : ℂ) * Complex.exp (-z * (m : ℂ)) = 0 := by
      intro m hm; simp [rc, coeff_D_fin_eq_zero_of_gt N m hm]
    have hs_N : Summable (fun m : ℕ => (rc (D_fin N) m : ℂ) * Complex.exp (-z * (m : ℂ))) :=
      summable_of_ne_finset_zero (s := Finset.range (N * (N + 1) + 1)) fun m hm =>
        hfin_N m (by simp only [Finset.mem_range, not_lt] at hm; omega)
    set k := 2 * (N + 1)
    have hshift : ∑' m : ℕ, (rc (D_fin N * qX ^ k) m : ℂ) * Complex.exp (-z * (m : ℂ)) =
        Complex.exp (-z * (k : ℂ)) * ∑' m : ℕ, (rc (D_fin N) m : ℂ) * Complex.exp (-z * (m : ℂ)) := by
      rw [← tsum_mul_left]
      have hs_N' : Summable (fun m : ℕ => Complex.exp (-z * (k : ℂ)) *
          ((rc (D_fin N) m : ℂ) * Complex.exp (-z * (m : ℂ)))) := hs_N.mul_left _
      have heq_f : ∀ m : ℕ, (rc (D_fin N * qX ^ k) (m + k) : ℂ) * Complex.exp (-z * ((m + k : ℕ) : ℂ)) =
          Complex.exp (-z * (k : ℂ)) * ((rc (D_fin N) m : ℂ) * Complex.exp (-z * (m : ℂ))) := by
        intro m
        have hc : PowerSeries.coeff (R := ℤ) (m + k) (D_fin N * qX ^ k) =
            PowerSeries.coeff (R := ℤ) m (D_fin N) := by
          rw [mul_comm, show qX ^ k = (PowerSeries.X : PowerSeries ℤ) ^ k from rfl,
            PowerSeries.coeff_X_pow_mul']
          simp
        rw [show rc (D_fin N * qX ^ k) (m + k) = rc (D_fin N) m by simp [rc, hc]]
        have hexp : Complex.exp (-z * ((m + k : ℕ) : ℂ)) =
            Complex.exp (-z * (k : ℂ)) * Complex.exp (-z * (m : ℂ)) := by
          rw [← Complex.exp_add]; congr 1; push_cast; ring
        rw [hexp]; ring
      have hzero : ∀ m < k, (rc (D_fin N * qX ^ k) m : ℂ) * Complex.exp (-z * (m : ℂ)) = 0 := by
        intro m hm
        have hc : PowerSeries.coeff (R := ℤ) m (D_fin N * qX ^ k) = 0 := by
          rw [mul_comm, show qX ^ k = (PowerSeries.X : PowerSeries ℤ) ^ k from rfl,
            PowerSeries.coeff_X_pow_mul']
          simp [show ¬(k ≤ m) by omega]
        simp [rc, hc]
      have hsplit : ∑' m : ℕ, (rc (D_fin N * qX ^ k) m : ℂ) * Complex.exp (-z * (m : ℂ)) =
          (∑ m ∈ Finset.range k, (rc (D_fin N * qX ^ k) m : ℂ) * Complex.exp (-z * (m : ℂ))) +
          ∑' m : ℕ, (rc (D_fin N * qX ^ k) (m + k) : ℂ) * Complex.exp (-z * ((m + k : ℕ) : ℂ)) := by
        have hs_shift : Summable (fun m : ℕ => (rc (D_fin N * qX ^ k) (m + k) : ℂ) * Complex.exp (-z * ((m + k : ℕ) : ℂ))) :=
          hs_N'.congr fun m => (heq_f m).symm
        have hs_all : Summable (fun m : ℕ => (rc (D_fin N * qX ^ k) m : ℂ) * Complex.exp (-z * (m : ℂ))) :=
          (summable_nat_add_iff k).mp hs_shift
        exact (hs_all.sum_add_tsum_nat_add k).symm
      rw [hsplit, Finset.sum_eq_zero (fun m hm => hzero m (Finset.mem_range.mp hm)), zero_add]
      exact tsum_congr heq_f
    have hs_sh : Summable (fun m : ℕ => (rc (D_fin N * qX ^ k) m : ℂ) * Complex.exp (-z * (m : ℂ))) := by
      refine summable_of_ne_finset_zero (s := Finset.range ((N + 1) * (N + 2) + 1)) fun m hm => ?_
      simp only [Finset.mem_range, not_lt] at hm
      have hc : PowerSeries.coeff (R := ℤ) m (D_fin N * qX ^ k) = 0 := by
        rw [mul_comm, show qX ^ k = (PowerSeries.X : PowerSeries ℤ) ^ k from rfl, PowerSeries.coeff_X_pow_mul']
        split_ifs with hle
        · exact coeff_D_fin_eq_zero_of_gt N (m - k) (by
            have : (N + 1) * (N + 2) = N * (N + 1) + 2 * (N + 1) := by ring
            dsimp only [k] at hle ⊢; omega)
        · rfl
      simp [rc, hc]
    have hD_add : ∀ m : ℕ, (rc (D_fin (N + 1)) m : ℂ) * Complex.exp (-z * (m : ℂ)) =
        (rc (D_fin N) m : ℂ) * Complex.exp (-z * (m : ℂ)) +
        (rc (D_fin N * qX ^ k) m : ℂ) * Complex.exp (-z * (m : ℂ)) := by
      intro m
      rw [D_fin_eq_prod, Finset.prod_range_succ, ← D_fin_eq_prod, mul_add, mul_one]
      simp only [rc, map_add, Int.cast_add, Complex.ofReal_add, add_mul, k]
    rw [tsum_congr hD_add, hs_N.tsum_add hs_sh, hshift, ih, Finset.prod_range_succ]
    have hk_eq : Complex.exp (-z * (k : ℂ)) = Complex.exp (-2 * z * ((N + 1 : ℕ) : ℂ)) := by
      congr 1; dsimp only [k]; push_cast; ring
    rw [hk_eq]; ring

lemma summable_norm_D_inf {e : ℝ} (he : 0 < e) :
    Summable (fun m : ℕ => |rc D_inf m| * Real.exp (-e * (m : ℝ))) := by
  have hprod_le : ∀ N : ℕ, ∏ j ∈ Finset.range N, (1 + Real.exp (-2 * e * ((j + 1 : ℕ) : ℝ))) ≤
      ‖D_eval ⟨e, 0⟩‖ := by
    intro N
    rw [norm_D_eval_eq_exp_re he 0]
    have hlog_eq : ∀ j : ℕ, Real.log (1 + Real.exp (-2 * e * ((j + 1 : ℕ) : ℝ))) =
        (D_log_term ⟨e, 0⟩ j).re := by
      intro j
      unfold D_log_term
      have harg : -2 * (⟨e, 0⟩ : ℂ) * ((j + 1 : ℕ) : ℂ) = ((-2 * e * ((j + 1 : ℕ) : ℝ) : ℝ) : ℂ) := by
        apply Complex.ext <;> simp
      rw [harg, ← Complex.ofReal_exp, ← Complex.ofReal_one, ← Complex.ofReal_add,
        ← Complex.ofReal_log (by positivity), Complex.ofReal_re]
    have hterm_nn : ∀ j : ℕ, 0 ≤ (D_log_term ⟨e, 0⟩ j).re := by
      intro j; rw [← hlog_eq j]
      exact Real.log_nonneg (by linarith [Real.exp_pos (-2 * e * ((j + 1 : ℕ) : ℝ))])
    have hs_re : Summable (fun j : ℕ => (D_log_term ⟨e, 0⟩ j).re) :=
      Complex.reCLM.summable (summable_D_log_term (z := ⟨e, 0⟩) he)
    calc ∏ j ∈ Finset.range N, (1 + Real.exp (-2 * e * ((j + 1 : ℕ) : ℝ)))
        = Real.exp (∑ j ∈ Finset.range N, Real.log (1 + Real.exp (-2 * e * ((j + 1 : ℕ) : ℝ)))) := by
          rw [Real.exp_sum]
          refine Finset.prod_congr rfl fun j _ => (Real.exp_log (by positivity)).symm
      _ = Real.exp (∑ j ∈ Finset.range N, (D_log_term ⟨e, 0⟩ j).re) := by
          congr 1; exact Finset.sum_congr rfl fun j _ => hlog_eq j
      _ ≤ Real.exp (∑' j : ℕ, (D_log_term ⟨e, 0⟩ j).re) :=
          Real.exp_le_exp.mpr (hs_re.sum_le_tsum (Finset.range N) (fun j _ => hterm_nn j))
  refine summable_of_range_le (fun m => by positivity) (c := ‖D_eval ⟨e, 0⟩‖) fun N => ?_
  have h1 : ∑ m ∈ Finset.range N, |rc D_inf m| * Real.exp (-e * (m : ℝ)) =
      ∑ m ∈ Finset.range N, rc (D_fin N) m * Real.exp (-e * (m : ℝ)) := by
    refine Finset.sum_congr rfl fun m hm => ?_
    have hmN : m ≤ N := by exact le_of_lt (Finset.mem_range.mp hm)
    have hnn : 0 ≤ rc D_inf m := by unfold rc; exact_mod_cast coeff_D_inf_nonneg m
    rw [abs_of_nonneg hnn]
    congr 1
    simp only [rc, coeff_D_fin_eq_D_inf hmN]
  have h2 : ∑ m ∈ Finset.range N, rc (D_fin N) m * Real.exp (-e * (m : ℝ)) ≤
      ∑' m : ℕ, rc (D_fin N) m * Real.exp (-e * (m : ℝ)) := by
    have hs : Summable (fun m : ℕ => rc (D_fin N) m * Real.exp (-e * (m : ℝ))) :=
      summable_of_ne_finset_zero (s := Finset.range (N * (N + 1) + 1)) fun m hm => by
        simp only [Finset.mem_range, not_lt] at hm
        simp [rc, coeff_D_fin_eq_zero_of_gt N m (by omega)]
    exact hs.sum_le_tsum (Finset.range N) fun m _ =>
      mul_nonneg (by unfold rc; exact_mod_cast coeff_D_fin_nonneg N m) (Real.exp_pos _).le
  have h3 : (∑' m : ℕ, rc (D_fin N) m * Real.exp (-e * (m : ℝ))) =
      ∏ j ∈ Finset.range N, (1 + Real.exp (-2 * e * ((j + 1 : ℕ) : ℝ))) := by
    have hc := eval_D_fin_eq_prod N ⟨e, 0⟩
    have hre := congrArg Complex.re hc
    have hhs : Summable (fun m : ℕ => (rc (D_fin N) m : ℂ) * Complex.exp (-(⟨e, 0⟩ : ℂ) * (m : ℂ))) :=
      summable_of_ne_finset_zero (s := Finset.range (N * (N + 1) + 1)) fun m hm => by
        simp only [Finset.mem_range, not_lt] at hm
        simp [rc, coeff_D_fin_eq_zero_of_gt N m (by omega)]
    rw [Complex.re_tsum hhs] at hre
    have hlhs : ∑' m : ℕ, ((rc (D_fin N) m : ℂ) * Complex.exp (-(⟨e, 0⟩ : ℂ) * (m : ℂ))).re =
        ∑' m : ℕ, rc (D_fin N) m * Real.exp (-e * (m : ℝ)) := by
      refine tsum_congr fun m => ?_
      have harg : -(⟨e, 0⟩ : ℂ) * (m : ℂ) = ((-e * (m : ℝ) : ℝ) : ℂ) := by
        apply Complex.ext <;> simp
      rw [harg, ← Complex.ofReal_exp, ← Complex.ofReal_mul, Complex.ofReal_re]
    have hrhs : (∏ j ∈ Finset.range N, (1 + Complex.exp (-2 * (⟨e, 0⟩ : ℂ) * ((j + 1 : ℕ) : ℂ)))).re =
        ∏ j ∈ Finset.range N, (1 + Real.exp (-2 * e * ((j + 1 : ℕ) : ℝ))) := by
      have : ∏ j ∈ Finset.range N, (1 + Complex.exp (-2 * (⟨e, 0⟩ : ℂ) * ((j + 1 : ℕ) : ℂ))) =
          ((∏ j ∈ Finset.range N, (1 + Real.exp (-2 * e * ((j + 1 : ℕ) : ℝ))) : ℝ) : ℂ) := by
        rw [Complex.ofReal_prod]
        refine Finset.prod_congr rfl fun j _ => ?_
        have harg : -2 * (⟨e, 0⟩ : ℂ) * ((j + 1 : ℕ) : ℂ) = ((-2 * e * ((j + 1 : ℕ) : ℝ) : ℝ) : ℂ) := by
          apply Complex.ext <;> simp
        rw [harg, ← Complex.ofReal_exp, ← Complex.ofReal_one, ← Complex.ofReal_add]
      rw [this, Complex.ofReal_re]
    rw [hlhs, hrhs] at hre
    exact hre
  rw [h1]
  exact le_trans h2 (h3.symm ▸ hprod_le N)

lemma D_eval_eq_tsum {e θ : ℝ} (he : 0 < e) :
    D_eval ⟨e, θ⟩ = ∑' m : ℕ, (rc D_inf m : ℂ) * Complex.exp (-(⟨e, θ⟩ : ℂ) * (m : ℂ)) := by
  let z : ℂ := ⟨e, θ⟩
  have ht1 : Tendsto (fun N => ∑' m : ℕ, (rc (D_fin N) m : ℂ) * Complex.exp (-z * (m : ℂ)))
      atTop (nhds (D_eval z)) := by
    have h := (D_eval_eq_tprod (z := z) he).tendsto_prod_nat
    exact h.congr fun N => (eval_D_fin_eq_prod N z).symm
  have ht2 : Tendsto (fun N => ∑' m : ℕ, (rc (D_fin N) m : ℂ) * Complex.exp (-z * (m : ℂ)))
      atTop (nhds (∑' m : ℕ, (rc D_inf m : ℂ) * Complex.exp (-z * (m : ℂ)))) := by
    refine tendsto_tsum_of_dominated_convergence (summable_norm_D_inf he) ?_ ?_
    · intro m
      refine tendsto_atTop_of_eventually_const (i₀ := m) fun N hN => ?_
      simp only [rc, coeff_D_fin_eq_D_inf hN]
    · refine Eventually.of_forall fun N m => ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_cexp_neg_mul_nat]
      have h1 : 0 ≤ rc (D_fin N) m := by unfold rc; exact_mod_cast coeff_D_fin_nonneg N m
      have h2 : rc (D_fin N) m ≤ rc D_inf m := by
        unfold rc
        rw [← coeff_D_fin_eq_D_inf (le_max_left m N)]
        exact_mod_cast coeff_D_fin_mono (le_max_right m N)
      have h3 : 0 ≤ rc D_inf m := le_trans h1 h2
      rw [abs_of_nonneg h1, abs_of_nonneg h3]
      exact mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
  exact tendsto_nhds_unique ht1 ht2

/-!  `Psi_eval` and `G_eval` evaluation identities -/

private lemma tri_strictMono : StrictMono (fun k : ℕ => k * (k + 1) / 2) := by
  intro a b hab
  show a * (a + 1) / 2 < b * (b + 1) / 2
  have h1 : a * (a + 1) + 2 ≤ b * (b + 1) := by nlinarith
  omega

private lemma coeff_Psi_eq (m : ℕ) :
    PowerSeries.coeff (R := ℤ) m Psi = @ite ℤ (∃ k : ℕ, k * (k + 1) / 2 = m) (Classical.propDecidable _) 1 0 := by
  classical
  have hst : SumStable (fun k => qX ^ (k * (k + 1) / 2)) := by
    intro k d hdk
    rw [qX, PowerSeries.coeff_X_pow]
    have hge : k ≤ k * (k + 1) / 2 := by
      have : 2 * k ≤ k * (k + 1) := by nlinarith
      omega
    exact ite_eq_right (by omega)
  have hval := infSum_eqMod_sum_range hst (N := m) (M := m + 1) le_rfl m le_rfl
  unfold Psi
  rw [hval, map_sum]
  by_cases hex : ∃ k : ℕ, k * (k + 1) / 2 = m
  · simp only [hex, ↓reduceIte]
    rcases hex with ⟨k0, hk0⟩
    have hk0_lt : k0 < m + 1 := by
      have : k0 ≤ k0 * (k0 + 1) / 2 := by
        cases k0 with
        | zero => simp
        | succ k =>
          have h2 : 2 * (k + 1) ≤ (k + 1) * (k + 1 + 1) := by nlinarith
          omega
      omega
    rw [Finset.sum_eq_single k0]
    · rw [qX, PowerSeries.coeff_X_pow, ite_eq_left hk0.symm]
    · intro k _ hne
      rw [qX, PowerSeries.coeff_X_pow]
      exact ite_eq_right fun heq => hne (tri_strictMono.injective (by omega))
    · intro h; exfalso; exact h (Finset.mem_range.mpr hk0_lt)
  · simp only [hex, ↓reduceIte]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [qX, PowerSeries.coeff_X_pow]
    exact ite_eq_right fun heq => hex ⟨k, heq.symm⟩

lemma summable_norm_Psi {e : ℝ} (he : 0 < e) :
    Summable (fun m : ℕ => |rc Psi m| * Real.exp (-e * (m : ℝ))) := by
  have hgeom : Summable (fun m : ℕ => Real.exp (-e) ^ m) :=
    summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by linarith))
  refine hgeom.of_nonneg_of_le (fun _ => by positivity) fun m => ?_
  have hc : |rc Psi m| ≤ 1 := by
    classical
    simp only [rc, coeff_Psi_eq]
    split_ifs <;> norm_num
  have hexp : Real.exp (-e * (m : ℝ)) = Real.exp (-e) ^ m := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  rw [hexp]
  exact mul_le_of_le_one_left (pow_nonneg (Real.exp_pos _).le m) hc

lemma Psi_eval_eq_tsum {e θ : ℝ} (_he : 0 < e) :
    Psi_eval ⟨e, θ⟩ = ∑' m : ℕ, (rc Psi m : ℂ) * Complex.exp (-(⟨e, θ⟩ : ℂ) * (m : ℂ)) := by
  unfold Psi_eval
  have hinj : Function.Injective (fun k : ℕ => k * (k + 1) / 2) := tri_strictMono.injective
  have hsupp : Function.support (fun m : ℕ => (rc Psi m : ℂ) * Complex.exp (-(⟨e, θ⟩ : ℂ) * (m : ℂ))) ⊆
      Set.range (fun k : ℕ => k * (k + 1) / 2) := by
    intro m hm
    by_contra hnot
    apply hm
    have hc : PowerSeries.coeff (R := ℤ) m Psi = 0 := by
      classical rw [coeff_Psi_eq]; exact ite_eq_right fun hex => hnot hex
    simp [rc, hc]
  symm
  calc ∑' m : ℕ, (rc Psi m : ℂ) * Complex.exp (-(⟨e, θ⟩ : ℂ) * (m : ℂ))
      = ∑' k : ℕ, (rc Psi (k * (k + 1) / 2) : ℂ) * Complex.exp (-(⟨e, θ⟩ : ℂ) * ((k * (k + 1) / 2 : ℕ) : ℂ)) :=
        (hinj.tsum_eq (f := fun m : ℕ => (rc Psi m : ℂ) * Complex.exp (-(⟨e, θ⟩ : ℂ) * (m : ℂ))) hsupp).symm
    _ = ∑' k : ℕ, Complex.exp (-(⟨e, θ⟩ : ℂ) * ((k * (k + 1) / 2 : ℕ) : ℂ)) := by
        refine tsum_congr fun k => ?_
        have hc : PowerSeries.coeff (R := ℤ) (k * (k + 1) / 2) Psi = 1 := by
          classical rw [coeff_Psi_eq]; exact ite_eq_left ⟨k, rfl⟩
        simp [rc, hc]

private lemma cauchy_eval_mul {f g : PS} {e θ : ℝ}
    (hf : Summable (fun m : ℕ => |rc f m| * Real.exp (-e * (m : ℝ))))
    (hg : Summable (fun m : ℕ => |rc g m| * Real.exp (-e * (m : ℝ)))) :
    Summable (fun m : ℕ => |rc (f * g) m| * Real.exp (-e * (m : ℝ))) ∧
    (∑' m : ℕ, (rc f m : ℂ) * Complex.exp (-(⟨e, θ⟩ : ℂ) * (m : ℂ))) *
      (∑' m : ℕ, (rc g m : ℂ) * Complex.exp (-(⟨e, θ⟩ : ℂ) * (m : ℂ))) =
    ∑' m : ℕ, (rc (f * g) m : ℂ) * Complex.exp (-(⟨e, θ⟩ : ℂ) * (m : ℂ)) := by
  let z : ℂ := ⟨e, θ⟩
  have hfn : Summable (fun m : ℕ => ‖(rc f m : ℂ) * Complex.exp (-z * (m : ℂ))‖) :=
    hf.congr fun m => by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_cexp_neg_mul_nat]
  have hgn : Summable (fun m : ℕ => ‖(rc g m : ℂ) * Complex.exp (-z * (m : ℂ))‖) :=
    hg.congr fun m => by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_cexp_neg_mul_nat]
  have hanti : ∀ m : ℕ,
      ∑ p ∈ Finset.antidiagonal m,
        ((rc f p.1 : ℂ) * Complex.exp (-z * (p.1 : ℂ))) *
        ((rc g p.2 : ℂ) * Complex.exp (-z * (p.2 : ℂ))) =
      (rc (f * g) m : ℂ) * Complex.exp (-z * (m : ℂ)) := by
    intro m
    calc ∑ p ∈ Finset.antidiagonal m,
            ((rc f p.1 : ℂ) * Complex.exp (-z * (p.1 : ℂ))) *
            ((rc g p.2 : ℂ) * Complex.exp (-z * (p.2 : ℂ)))
        = ∑ p ∈ Finset.antidiagonal m,
            ((rc f p.1 * rc g p.2 : ℝ) : ℂ) * Complex.exp (-z * (m : ℂ)) := by
          refine Finset.sum_congr rfl fun p hp => ?_
          rw [Finset.mem_antidiagonal] at hp
          have hexp : Complex.exp (-z * (p.1 : ℂ)) * Complex.exp (-z * (p.2 : ℂ)) =
              Complex.exp (-z * (m : ℂ)) := by
            rw [← Complex.exp_add]; congr 1
            rw [show (m : ℂ) = (p.1 : ℂ) + (p.2 : ℂ) by exact_mod_cast hp.symm]; ring
          push_cast; rw [← hexp]; ring
      _ = (∑ p ∈ Finset.antidiagonal m, ((rc f p.1 * rc g p.2 : ℝ) : ℂ)) * Complex.exp (-z * (m : ℂ)) :=
          (Finset.sum_mul ..).symm
      _ = (rc (f * g) m : ℂ) * Complex.exp (-z * (m : ℂ)) := by
          congr 1; simp only [rc, PowerSeries.coeff_mul, Int.cast_sum, Int.cast_mul,
            Complex.ofReal_sum, Complex.ofReal_mul]
  constructor
  · have hprod : Summable (fun p : ℕ × ℕ => (|rc f p.1| * Real.exp (-e * (p.1 : ℝ))) *
        (|rc g p.2| * Real.exp (-e * (p.2 : ℝ)))) :=
      hf.mul_of_nonneg hg (fun _ => by positivity) (fun _ => by positivity)
    have hdiag : Summable (fun m : ℕ => ∑ p ∈ Finset.antidiagonal m,
        (|rc f p.1| * Real.exp (-e * (p.1 : ℝ))) * (|rc g p.2| * Real.exp (-e * (p.2 : ℝ)))) := by
      refine summable_of_range_le (fun _ => Finset.sum_nonneg fun _ _ => by positivity)
        (c := (∑' i : ℕ, |rc f i| * Real.exp (-e * (i : ℝ))) * (∑' j : ℕ, |rc g j| * Real.exp (-e * (j : ℝ))))
        fun M => ?_
      have hsub : (Finset.range M).biUnion Finset.antidiagonal ⊆ Finset.range M ×ˢ Finset.range M := by
        intro p hp; simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_antidiagonal] at hp
        simp only [Finset.mem_product, Finset.mem_range]; omega
      calc ∑ m ∈ Finset.range M, ∑ p ∈ Finset.antidiagonal m,
              (|rc f p.1| * Real.exp (-e * (p.1 : ℝ))) * (|rc g p.2| * Real.exp (-e * (p.2 : ℝ)))
          = ∑ p ∈ (Finset.range M).biUnion Finset.antidiagonal,
              (|rc f p.1| * Real.exp (-e * (p.1 : ℝ))) * (|rc g p.2| * Real.exp (-e * (p.2 : ℝ))) := by
            rw [Finset.sum_biUnion]; intro a _ b _ hab; change Disjoint _ _; rw [Finset.disjoint_left]
            intro p h1 h2; simp only [Finset.mem_antidiagonal] at h1 h2; omega
        _ ≤ ∑ p ∈ Finset.range M ×ˢ Finset.range M,
              (|rc f p.1| * Real.exp (-e * (p.1 : ℝ))) * (|rc g p.2| * Real.exp (-e * (p.2 : ℝ))) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
        _ = (∑ i ∈ Finset.range M, |rc f i| * Real.exp (-e * (i : ℝ))) *
            (∑ j ∈ Finset.range M, |rc g j| * Real.exp (-e * (j : ℝ))) := by
            rw [Finset.sum_product, Finset.sum_mul]; simp_rw [Finset.mul_sum]
        _ ≤ _ := mul_le_mul (hf.sum_le_tsum _ fun _ _ => by positivity)
            (hg.sum_le_tsum _ fun _ _ => by positivity)
            (Finset.sum_nonneg fun _ _ => by positivity) (tsum_nonneg fun _ => by positivity)
    refine hdiag.of_nonneg_of_le (fun _ => by positivity) fun m => ?_
    calc |rc (f * g) m| * Real.exp (-e * (m : ℝ))
        = |∑ p ∈ Finset.antidiagonal m, rc f p.1 * rc g p.2| * Real.exp (-e * (m : ℝ)) := by
          congr 1; simp [rc, PowerSeries.coeff_mul]
      _ ≤ (∑ p ∈ Finset.antidiagonal m, |rc f p.1 * rc g p.2|) * Real.exp (-e * (m : ℝ)) :=
          mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (Real.exp_pos _).le
      _ = ∑ p ∈ Finset.antidiagonal m, (|rc f p.1| * Real.exp (-e * (p.1 : ℝ))) *
            (|rc g p.2| * Real.exp (-e * (p.2 : ℝ))) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun p hp => ?_
          rw [Finset.mem_antidiagonal] at hp
          rw [abs_mul, show (m : ℝ) = (p.1 : ℝ) + (p.2 : ℝ) by exact_mod_cast hp.symm,
            show -e * ((p.1 : ℝ) + (p.2 : ℝ)) = -e * (p.1 : ℝ) + -e * (p.2 : ℝ) by ring,
            Real.exp_add]; ring
  · rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hfn hgn]
    exact tsum_congr hanti

lemma summable_norm_G {e : ℝ} (he : 0 < e) :
    Summable (fun m : ℕ => |rc G_ser m| * Real.exp (-e * (m : ℝ))) :=
  (cauchy_eval_mul (θ := 0) (summable_norm_D_inf he) (summable_norm_Psi he)).1

lemma G_eval_eq_tsum {e θ : ℝ} (he : 0 < e) :
    G_eval ⟨e, θ⟩ = ∑' m : ℕ, (rc G_ser m : ℂ) * Complex.exp (-(⟨e, θ⟩ : ℂ) * (m : ℂ)) := by
  unfold G_eval G_ser
  rw [D_eval_eq_tsum he, Psi_eval_eq_tsum he]
  exact (cauchy_eval_mul (summable_norm_D_inf he) (summable_norm_Psi he)).2

/-!  `R_eval` evaluation identity -/

private def R_term (j : ℕ) : PS :=
  PowerSeries.C ((-1 : ℤ) ^ j) * qX ^ (j * (j + 2)) * geom (-1) (2 * j + 1)

private lemma coeff_R_term (j m : ℕ) :
    PowerSeries.coeff (R := ℤ) m (R_term j) =
      if j * (j + 2) ≤ m ∧ (2 * j + 1) ∣ (m - j * (j + 2))
      then (-1 : ℤ) ^ j * (-1 : ℤ) ^ ((m - j * (j + 2)) / (2 * j + 1))
      else 0 := by
  unfold R_term
  rw [mul_assoc, PowerSeries.coeff_C_mul, qX, PowerSeries.coeff_X_pow_mul']
  by_cases h1 : j * (j + 2) ≤ m
  · simp only [h1, ↓reduceIte, true_and, geom, PowerSeries.coeff_mk]
    split_ifs <;> ring
  · simp [h1]

private lemma summable_R_double {e : ℝ} (he : 0 < e) :
    Summable (fun p : ℕ × ℕ => |rc (R_term p.1) p.2| * Real.exp (-e * (p.2 : ℝ))) := by
  have hρ0 : 0 ≤ Real.exp (-e) := (Real.exp_pos _).le
  have hρ1 : Real.exp (-e) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hden_pos : 0 < 1 - Real.exp (-e) := by linarith
  have hrow : ∀ j : ℕ, Summable (fun m : ℕ => |rc (R_term j) m| * Real.exp (-e * (m : ℝ))) := by
    intro j
    have hg : Summable (fun m : ℕ => Real.exp (-e) ^ m) := summable_geometric_of_lt_one hρ0 hρ1
    refine hg.of_nonneg_of_le (fun _ => by positivity) fun m => ?_
    have hc : |rc (R_term j) m| ≤ 1 := by
      simp only [rc, coeff_R_term]
      split_ifs
      · push_cast; simp [abs_mul]
      · norm_num
    rw [show Real.exp (-e * (m : ℝ)) = Real.exp (-e) ^ m by rw [← Real.exp_nat_mul]; congr 1; ring]
    exact mul_le_of_le_one_left (pow_nonneg hρ0 m) hc
  have hrow_sum : ∀ j : ℕ,
      ∑' m : ℕ, |rc (R_term j) m| * Real.exp (-e * (m : ℝ)) ≤
        Real.exp (-e * (j : ℝ) ^ 2) / (1 - Real.exp (-e)) := by
    intro j
    let d := 2 * j + 1
    let a := j * (j + 2)
    have hd_pos : 0 < d := by omega
    have hgeom_k : Summable (fun k : ℕ => Real.exp (-e * (a : ℝ)) * Real.exp (-e * (d : ℝ)) ^ k) :=
      (summable_geometric_of_lt_one (Real.exp_pos _).le
        (Real.exp_lt_one_iff.mpr (by dsimp only [d]; push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) j]))).mul_left _
    have hinj : Function.Injective (fun k : ℕ => a + k * d) := by
      intro k1 k2 h; dsimp only at h; exact Nat.eq_of_mul_eq_mul_right hd_pos (by omega)
    have hsupp : Function.support (fun m : ℕ => |rc (R_term j) m| * Real.exp (-e * (m : ℝ))) ⊆
        Set.range (fun k : ℕ => a + k * d) := by
      intro m hm; by_contra hnot; apply hm
      have hc : PowerSeries.coeff (R := ℤ) m (R_term j) = 0 := by
        rw [coeff_R_term]
        refine ite_eq_right fun ⟨hle, hdv⟩ => hnot ?_
        rcases hdv with ⟨k, hk⟩
        exact ⟨k, by dsimp only [a, d] at hle hk ⊢; rw [mul_comm k (2 * j + 1)]; omega⟩
      simp [rc, hc]
    calc ∑' m : ℕ, |rc (R_term j) m| * Real.exp (-e * (m : ℝ))
        = ∑' k : ℕ, |rc (R_term j) (a + k * d)| * Real.exp (-e * ((a + k * d : ℕ) : ℝ)) :=
          (hinj.tsum_eq hsupp).symm
      _ ≤ ∑' k : ℕ, Real.exp (-e * (a : ℝ)) * Real.exp (-e * (d : ℝ)) ^ k := by
          refine ((hrow j).comp_injective hinj).tsum_le_tsum (fun k => ?_) hgeom_k
          have hc : |rc (R_term j) (a + k * d)| ≤ 1 := by
            simp only [rc, coeff_R_term]; split_ifs
            · push_cast; simp [abs_mul]
            · norm_num
          have hexp : Real.exp (-e * ((a + k * d : ℕ) : ℝ)) =
              Real.exp (-e * (a : ℝ)) * Real.exp (-e * (d : ℝ)) ^ k := by
            rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
          rw [hexp]
          exact mul_le_of_le_one_left (by positivity) hc
      _ = Real.exp (-e * (a : ℝ)) / (1 - Real.exp (-e * (d : ℝ))) := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one (Real.exp_pos _).le
            (Real.exp_lt_one_iff.mpr (by dsimp only [d]; push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) j])), div_eq_mul_inv]
      _ ≤ Real.exp (-e * (j : ℝ) ^ 2) / (1 - Real.exp (-e)) := by
          refine div_le_div₀ (Real.exp_pos _).le ?_ hden_pos ?_
          · apply Real.exp_le_exp.mpr; dsimp only [a]; push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) j]
          · have : Real.exp (-e * (d : ℝ)) ≤ Real.exp (-e) := by
              apply Real.exp_le_exp.mpr; dsimp only [d]; push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) j]
            linarith
  have hsum_rows : Summable (fun j : ℕ => ∑' m : ℕ, |rc (R_term j) m| * Real.exp (-e * (m : ℝ))) :=
    ((summable_exp_neg_mul_nat_sq he).div_const (1 - Real.exp (-e))).of_nonneg_of_le
      (fun j => tsum_nonneg fun _ => mul_nonneg (abs_nonneg _) (Real.exp_pos _).le) hrow_sum
  exact (summable_prod_of_nonneg (fun _ => by positivity)).mpr ⟨hrow, hsum_rows⟩

private lemma coeff_R_ser_eq (m : ℕ) :
    PowerSeries.coeff (R := ℤ) m R_ser =
      ∑ j ∈ Finset.range (m + 1), PowerSeries.coeff (R := ℤ) m (R_term j) := by
  have hval := infSum_eqMod_sum_range sumStable_R_term (N := m) (M := m + 1) le_rfl m le_rfl
  change PowerSeries.coeff (R := ℤ) m R_ser =
    PowerSeries.coeff (R := ℤ) m (∑ j ∈ Finset.range (m + 1), R_term j) at hval
  rw [hval, map_sum]

lemma summable_norm_R {e : ℝ} (he : 0 < e) :
    Summable (fun m : ℕ => |rc R_ser m| * Real.exp (-e * (m : ℝ))) := by
  have hd : Summable (fun p : ℕ × ℕ => |rc (R_term p.1) p.2| * Real.exp (-e * (p.2 : ℝ))) :=
    summable_R_double he
  have hcol : Summable (fun m : ℕ => ∑' j : ℕ, |rc (R_term j) m| * Real.exp (-e * (m : ℝ))) := by
    have hswap : Summable (fun p : ℕ × ℕ => |rc (R_term p.2) p.1| * Real.exp (-e * (p.1 : ℝ))) :=
      (Equiv.prodComm ℕ ℕ).summable_iff.mpr hd
    exact (summable_prod_of_nonneg (fun p : ℕ × ℕ => mul_nonneg (abs_nonneg (rc (R_term p.2) p.1)) (Real.exp_pos (-e * (p.1 : ℝ))).le)).mp hswap |>.2
  refine hcol.of_nonneg_of_le (fun _ => mul_nonneg (abs_nonneg _) (Real.exp_pos _).le) fun m => ?_
  have hc_eq : PowerSeries.coeff (R := ℤ) m R_ser = ∑ j ∈ Finset.range (m + 1), PowerSeries.coeff (R := ℤ) m (R_term j) :=
    coeff_R_ser_eq m
  have hsupp_j : ∀ j : ℕ, m + 1 ≤ j → PowerSeries.coeff (R := ℤ) m (R_term j) = 0 := by
    intro j hj; rw [coeff_R_term]; exact ite_eq_right fun ⟨hle, _⟩ => by nlinarith
  have hcol_m : Summable (fun j : ℕ => |rc (R_term j) m| * Real.exp (-e * (m : ℝ))) :=
    summable_of_ne_finset_zero (s := Finset.range (m + 1)) fun j hj => by
      simp only [Finset.mem_range, not_lt] at hj; simp [rc, hsupp_j j hj]
  calc |rc R_ser m| * Real.exp (-e * (m : ℝ))
      = |∑ j ∈ Finset.range (m + 1), rc (R_term j) m| * Real.exp (-e * (m : ℝ)) := by
        congr 1; simp [rc, hc_eq]
    _ ≤ (∑ j ∈ Finset.range (m + 1), |rc (R_term j) m|) * Real.exp (-e * (m : ℝ)) :=
        mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (Real.exp_pos _).le
    _ = ∑ j ∈ Finset.range (m + 1), |rc (R_term j) m| * Real.exp (-e * (m : ℝ)) := Finset.sum_mul ..
    _ ≤ ∑' j : ℕ, |rc (R_term j) m| * Real.exp (-e * (m : ℝ)) :=
        hcol_m.sum_le_tsum (Finset.range (m + 1)) fun _ _ => by positivity

lemma R_eval_eq_tsum {e θ : ℝ} (he : 0 < e) :
    R_eval ⟨e, θ⟩ = ∑' m : ℕ, (rc R_ser m : ℂ) * Complex.exp (-(⟨e, θ⟩ : ℂ) * (m : ℂ)) := by
  let z : ℂ := ⟨e, θ⟩
  let g : ℕ → ℕ → ℂ := fun j m => (rc (R_term j) m : ℂ) * Complex.exp (-z * (m : ℂ))
  have hg_sum : Summable (Function.uncurry g) :=
    Summable.of_norm_bounded (summable_R_double he) fun p => by
      dsimp only [Function.uncurry, g]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_cexp_neg_mul_nat]
  have hrow_eq : ∀ j : ℕ, ∑' m : ℕ, g j m =
      (-1 : ℂ) ^ j * Complex.exp (-z * ((j * (j + 2) : ℕ) : ℂ)) /
        (1 + Complex.exp (-z * ((2 * j + 1 : ℕ) : ℂ))) := by
    intro j
    let d := 2 * j + 1
    let a := j * (j + 2)
    have hd_pos : 0 < d := by omega
    have hinj : Function.Injective (fun k : ℕ => a + k * d) := by
      intro k1 k2 h; dsimp only at h; exact Nat.eq_of_mul_eq_mul_right hd_pos (by omega)
    have hsupp : Function.support (g j) ⊆ Set.range (fun k : ℕ => a + k * d) := by
      intro m hm; by_contra hnot; apply hm
      have hc : PowerSeries.coeff (R := ℤ) m (R_term j) = 0 := by
        rw [coeff_R_term]
        refine ite_eq_right fun ⟨hle, hdv⟩ => hnot ?_
        rcases hdv with ⟨k, hk⟩
        exact ⟨k, by dsimp only [a, d] at hle hk ⊢; rw [mul_comm k (2 * j + 1)]; omega⟩
      simp [g, rc, hc]
    have hq_norm : ‖-Complex.exp (-z * (d : ℂ))‖ < 1 := by
      rw [norm_neg, norm_cexp_neg_mul_nat]
      have hzre : z.re = e := rfl; rw [hzre]; dsimp only [d]; push_cast; exact Real.exp_lt_one_iff.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) j])
    calc ∑' m : ℕ, g j m
        = ∑' k : ℕ, g j (a + k * d) := (hinj.tsum_eq hsupp).symm
      _ = ∑' k : ℕ, ((-1 : ℂ) ^ j * Complex.exp (-z * (a : ℂ))) * (-Complex.exp (-z * (d : ℂ))) ^ k := by
          refine tsum_congr fun k => ?_
          have hsub : (a + k * d) - a = k * d := Nat.add_sub_cancel_left a (k * d)
          have hdv : d ∣ k * d := dvd_mul_left d k
          have hdiv : k * d / d = k := Nat.mul_div_cancel k hd_pos
          have hc : PowerSeries.coeff (R := ℤ) (a + k * d) (R_term j) = (-1 : ℤ) ^ j * (-1 : ℤ) ^ k := by
            rw [coeff_R_term]; dsimp only [a, d] at hsub hdv hdiv ⊢
            rw [ite_eq_left ⟨Nat.le_add_right _ _, by rwa [hsub]⟩, hsub, hdiv]
          have hexp : Complex.exp (-z * ((a + k * d : ℕ) : ℂ)) =
              Complex.exp (-z * (a : ℂ)) * Complex.exp (-z * (d : ℂ)) ^ k := by
            rw [← Complex.exp_nat_mul, ← Complex.exp_add]; congr 1; push_cast; ring
          dsimp only [g]
          rw [show (rc (R_term j) (a + k * d) : ℂ) = (-1 : ℂ) ^ j * (-1 : ℂ) ^ k by
            simp [rc, hc], hexp, neg_eq_neg_one_mul (Complex.exp (-z * (d : ℂ))), mul_pow]; ring
      _ = ((-1 : ℂ) ^ j * Complex.exp (-z * (a : ℂ))) * (1 - (-Complex.exp (-z * (d : ℂ))))⁻¹ := by
          rw [tsum_mul_left, tsum_geometric_of_norm_lt_one hq_norm]
      _ = (-1 : ℂ) ^ j * Complex.exp (-z * (a : ℂ)) / (1 + Complex.exp (-z * (d : ℂ))) := by
          rw [sub_neg_eq_add, div_eq_mul_inv]
  have hcol_eq : ∀ m : ℕ, ∑' j : ℕ, g j m = (rc R_ser m : ℂ) * Complex.exp (-z * (m : ℂ)) := by
    intro m
    have hc_eq := coeff_R_ser_eq m
    rw [tsum_eq_sum (s := Finset.range (m + 1))]
    · rw [← Finset.sum_mul]; congr 1; simp [rc, hc_eq]
    · intro j hj
      simp only [Finset.mem_range, not_lt] at hj
      have hc : PowerSeries.coeff (R := ℤ) m (R_term j) = 0 := by
        rw [coeff_R_term]; exact ite_eq_right fun ⟨hle, _⟩ => by nlinarith
      simp [g, rc, hc]
  unfold R_eval
  calc ∑' j : ℕ, (-1 : ℂ) ^ j * Complex.exp (-z * ((j * (j + 2) : ℕ) : ℂ)) /
          (1 + Complex.exp (-z * ((2 * j + 1 : ℕ) : ℂ)))
      = ∑' j : ℕ, ∑' m : ℕ, g j m := tsum_congr fun j => (hrow_eq j).symm
    _ = ∑' m : ℕ, ∑' j : ℕ, g j m := hg_sum.tsum_comm.symm
    _ = ∑' m : ℕ, (rc R_ser m : ℂ) * Complex.exp (-z * (m : ℂ)) := tsum_congr hcol_eq

lemma summable_norm_G_mul_R {e : ℝ} (he : 0 < e) :
    Summable (fun m : ℕ => |rc (G_ser * R_ser) m| * Real.exp (-e * (m : ℝ))) :=
  (cauchy_eval_mul (θ := 0) (summable_norm_G he) (summable_norm_R he)).1

lemma G_mul_R_eval_eq_tsum {e θ : ℝ} (he : 0 < e) :
    G_eval ⟨e, θ⟩ * R_eval ⟨e, θ⟩ =
      ∑' m : ℕ, (rc (G_ser * R_ser) m : ℂ) * Complex.exp (-(⟨e, θ⟩ : ℂ) * (m : ℂ)) := by
  rw [G_eval_eq_tsum he, R_eval_eq_tsum he]
  exact (cauchy_eval_mul (summable_norm_G he) (summable_norm_R he)).2

/-!  Part 2: Fourier coefficient extraction on `[-π, π]` -/

private lemma integral_cexp_int_I (k : ℤ) :
    ∫ θ in (-Real.pi)..Real.pi, Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)) =
      if k = 0 then (2 * Real.pi : ℂ) else 0 := by
  by_cases hk : k = 0
  · subst hk
    simp only [Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero, ↓reduceIte,
      intervalIntegral.integral_const, Complex.real_smul, mul_one]
    push_cast; ring
  · rw [ite_eq_right hk]
    have hc_ne : Complex.I * (k : ℂ) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hk)
    rw [integral_exp_mul_complex hc_ne]
    have h1 : Complex.exp (Complex.I * (k : ℂ) * (Real.pi : ℂ)) = (-1 : ℂ) ^ k := by
      have : Complex.I * (k : ℂ) * (Real.pi : ℂ) = (k : ℂ) * (Real.pi * Complex.I) := by ring
      rw [this, Complex.exp_int_mul, Complex.exp_pi_mul_I]
    have h2 : Complex.exp (Complex.I * (k : ℂ) * ((-Real.pi : ℝ) : ℂ)) = (-1 : ℂ) ^ k := by
      have : Complex.I * (k : ℂ) * ((-Real.pi : ℝ) : ℂ) = ((-k : ℤ) : ℂ) * (Real.pi * Complex.I) := by
        push_cast; ring
      rw [this, Complex.exp_int_mul, Complex.exp_pi_mul_I, zpow_neg]
      rcases Int.even_or_odd k with hev | hod
      · rw [hev.neg_one_zpow]; simp
      · rw [hod.neg_one_zpow]; simp
    rw [h1, h2, sub_self, zero_div]

theorem rc_G_mul_R_eq_integral (n : ℕ) {e : ℝ} (he : 0 < e) :
    rc (G_ser * R_ser) n =
      (1 / (2 * Real.pi)) *
        ∫ θ in (-Real.pi)..Real.pi,
          (G_eval ⟨e, θ⟩ * R_eval ⟨e, θ⟩ * Complex.exp ((n : ℂ) * ⟨e, θ⟩)).re := by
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
    change Continuous (fun θ : ℝ => (⟨e, θ⟩ : ℂ))
    have : (fun θ : ℝ => (⟨e, θ⟩ : ℂ)) = (fun θ : ℝ => (e : ℂ) + Complex.I * (θ : ℂ)) := by
      funext θ; apply Complex.ext <;> simp
    rw [this]; exact continuous_const.add (continuous_const.mul Complex.continuous_ofReal)
  have htsum_eq : ∀ θ : ℝ,
      G_eval ⟨e, θ⟩ * R_eval ⟨e, θ⟩ * Complex.exp ((n : ℂ) * ⟨e, θ⟩) = ∑' m : ℕ, f m θ := by
    intro θ
    rw [G_mul_R_eval_eq_tsum he, ← tsum_mul_right]
    refine tsum_congr fun m => ?_
    dsimp only [f]
    rw [mul_assoc, ← Complex.exp_add]; congr 2; ring
  have hswap : ∫ θ in (-Real.pi)..Real.pi, ∑' m : ℕ, f m θ =
      ∑' m : ℕ, ∫ θ in (-Real.pi)..Real.pi, f m θ := by
    rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi)]
    simp_rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi)]
    exact MeasureTheory.integral_tsum
      (fun m => (hcont_f m).aestronglyMeasurable.mono_measure Measure.restrict_le_self)
      (by
        have hs : Summable (fun m : ℕ => ((|rc (G_ser * R_ser) m| * Real.exp (-e * (m : ℝ))) * Real.exp (e * (n : ℝ))) *
            (2 * Real.pi)) := hmaj.mul_right _
        refine ne_top_of_le_ne_top (b := ENNReal.ofReal (∑' m : ℕ, ((|rc (G_ser * R_ser) m| * Real.exp (-e * (m : ℝ))) * Real.exp (e * (n : ℝ))) * (2 * Real.pi))) ENNReal.ofReal_ne_top ?_
        calc ∑' m : ℕ, ∫⁻ θ in Set.Ioc (-Real.pi) Real.pi, ‖f m θ‖ₑ
            ≤ ∑' m : ℕ, ∫⁻ _θ in Set.Ioc (-Real.pi) Real.pi,
                ENNReal.ofReal ((|rc (G_ser * R_ser) m| * Real.exp (-e * (m : ℝ))) * Real.exp (e * (n : ℝ))) :=
              ENNReal.tsum_le_tsum fun m => lintegral_mono fun θ => by
                rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hbound m θ)
          _ = ∑' m : ℕ, ENNReal.ofReal (((|rc (G_ser * R_ser) m| * Real.exp (-e * (m : ℝ))) * Real.exp (e * (n : ℝ))) * (2 * Real.pi)) := by
              refine tsum_congr fun m => ?_
              rw [lintegral_const, Measure.restrict_apply_univ,
                Real.volume_Ioc,
                show Real.pi - -Real.pi = 2 * Real.pi by ring,
                ← ENNReal.ofReal_mul (by positivity)]
          _ = ENNReal.ofReal (∑' m : ℕ, ((|rc (G_ser * R_ser) m| * Real.exp (-e * (m : ℝ))) * Real.exp (e * (n : ℝ))) * (2 * Real.pi)) := by
              rw [ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hs]
          _ ≤ _ := le_rfl)
  have heval_m : ∀ m : ℕ, ∫ θ in (-Real.pi)..Real.pi, f m θ =
      if m = n then (rc (G_ser * R_ser) n : ℂ) * (2 * Real.pi : ℂ) else 0 := by
    intro m; dsimp only [f]
    have hsep : ∀ θ : ℝ,
        Complex.exp (((n : ℂ) - (m : ℂ)) * ⟨e, θ⟩) =
          Complex.exp (((n : ℂ) - (m : ℂ)) * (e : ℂ)) *
          Complex.exp (Complex.I * (((n : ℤ) - (m : ℤ) : ℤ) : ℂ) * (θ : ℂ)) := by
      intro θ
      rw [← Complex.exp_add]; congr 1
      have hz : (⟨e, θ⟩ : ℂ) = (e : ℂ) + Complex.I * (θ : ℂ) := by apply Complex.ext <;> simp
      rw [hz]; push_cast; ring
    simp_rw [hsep, ← mul_assoc]
    rw [intervalIntegral.integral_const_mul, integral_cexp_int_I]
    by_cases hmn : m = n
    · subst hmn; simp; ring
    · have hne : (n : ℤ) - (m : ℤ) ≠ 0 := by omega
      simp [hmn, hne]
  have hint_c : ∫ θ in (-Real.pi)..Real.pi,
      G_eval ⟨e, θ⟩ * R_eval ⟨e, θ⟩ * Complex.exp ((n : ℂ) * ⟨e, θ⟩) =
      (rc (G_ser * R_ser) n : ℂ) * (2 * Real.pi : ℂ) := by
    simp_rw [htsum_eq]
    rw [hswap, tsum_congr heval_m, tsum_eq_single n (fun m hm => ite_eq_right hm), ite_eq_left rfl]
  have hre_int : ∫ θ in (-Real.pi)..Real.pi,
      (G_eval ⟨e, θ⟩ * R_eval ⟨e, θ⟩ * Complex.exp ((n : ℂ) * ⟨e, θ⟩)).re =
      rc (G_ser * R_ser) n * (2 * Real.pi) := by
    have hci : IntervalIntegrable (fun θ : ℝ => G_eval ⟨e, θ⟩ * R_eval ⟨e, θ⟩ * Complex.exp ((n : ℂ) * ⟨e, θ⟩))
        volume (-Real.pi) Real.pi := by
      have hcont_g : Continuous (fun θ : ℝ => ∑' m : ℕ, f m θ) :=
        continuous_tsum hcont_f hmaj hbound
      exact (hcont_g.congr fun θ => (htsum_eq θ).symm).intervalIntegrable _ _
    have hcomp := Complex.reCLM.intervalIntegral_comp_comm hci
    rw [show (fun θ : ℝ => (G_eval ⟨e, θ⟩ * R_eval ⟨e, θ⟩ * Complex.exp ((n : ℂ) * ⟨e, θ⟩)).re) =
        (fun θ : ℝ => Complex.reCLM (G_eval ⟨e, θ⟩ * R_eval ⟨e, θ⟩ * Complex.exp ((n : ℂ) * ⟨e, θ⟩))) from rfl]
    rw [hcomp, hint_c]; simp [Complex.reCLM]
  rw [hre_int]
  field_simp [ne_of_gt Real.pi_pos]

/-!  Part 3: 5-cut integer far-arc bound on `D_eval` -/

private lemma sin_lb_far_arc {e θ : ℝ} (he : 0 < e) (he_hi : e ≤ 0.00642)
    (hθ1 : 4 * e ≤ |θ|) (hθ2 : |θ| ≤ Real.pi - 4 * e) :
    3.996 * e ≤ |Real.sin θ| := by
  have h4e_le : 4 * e ≤ Real.pi / 2 := by linarith [Real.pi_gt_three]
  have habs_sin : Real.sin (4 * e) ≤ |Real.sin θ| := by
    have hsin_abs : |Real.sin θ| = Real.sin |θ| := by
      rcases le_or_gt 0 θ with h0 | h0
      · rw [abs_of_nonneg h0, abs_of_nonneg (Real.sin_nonneg_of_mem_Icc ⟨h0, by linarith [abs_of_nonneg h0]⟩)]
      · rw [abs_of_neg h0, show Real.sin θ = -Real.sin (-θ) by rw [Real.sin_neg, neg_neg], abs_neg,
          abs_of_nonneg (Real.sin_nonneg_of_mem_Icc ⟨by linarith, by linarith [abs_of_neg h0]⟩)]
    rw [hsin_abs]
    by_cases hhalf : |θ| ≤ Real.pi / 2
    · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) hhalf hθ1
    · rw [← Real.sin_pi_sub |θ|]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
  have hsin_poly : 4 * e - (4 * e) ^ 3 / 6 ≤ Real.sin (4 * e) := by
    have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) (4 * e),
        HasDerivAt (fun t => Real.sin t - (t - t ^ 3 / 6)) (Real.cos x - (1 - x ^ 2 / 2)) x := by
      intro x _
      exact ((Real.hasDerivAt_sin x).sub ((hasDerivAt_id x).sub (((hasDerivAt_pow 3 x).div_const 6)))).congr_deriv (by ring)
    have hnn : ∀ x ∈ Set.Icc (0 : ℝ) (4 * e), 0 ≤ Real.cos x - (1 - x ^ 2 / 2) := by
      intro x hx
      have := Real.one_sub_sq_div_two_le_cos (x := x); linarith
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv ((by fun_prop : Continuous _).intervalIntegrable 0 (4 * e))
    have hint := intervalIntegral.integral_nonneg (μ := MeasureTheory.volume) (by linarith : (0 : ℝ) ≤ 4 * e) hnn
    simp at hftc; linarith
  have hcub : (4 * e) ^ 3 / 6 ≤ 0.004 * e := by
    have he2 : e ^ 2 ≤ (0.00642) ^ 2 := pow_le_pow_left₀ he.le he_hi 2
    nlinarith
  linarith

private lemma sum_sin_sq_mul_ge (M : ℕ) {θ : ℝ} (hsin : Real.sin θ ≠ 0) :
    (M : ℝ) / 2 + 1 / 4 - 1 / (4 * |Real.sin θ|) ≤
      ∑ m ∈ Finset.range M, Real.sin (((m + 1 : ℕ) : ℝ) * θ) ^ 2 := by
  have htel : 2 * Real.sin θ * ∑ m ∈ Finset.range M, Real.cos (2 * ((m + 1 : ℕ) : ℝ) * θ) =
      Real.sin ((2 * (M : ℝ) + 1) * θ) - Real.sin θ := by
    induction M with
    | zero => simp
    | succ M ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      have hprod : 2 * Real.sin θ * Real.cos (2 * ((M + 1 : ℕ) : ℝ) * θ) =
          Real.sin ((2 * ((M + 1 : ℕ) : ℝ) + 1) * θ) - Real.sin ((2 * (M : ℝ) + 1) * θ) := by
        have h1 := Real.sin_add (2 * ((M + 1 : ℕ) : ℝ) * θ) θ
        have h2 := Real.sin_sub (2 * ((M + 1 : ℕ) : ℝ) * θ) θ
        have hadd : 2 * ((M + 1 : ℕ) : ℝ) * θ + θ = (2 * ((M + 1 : ℕ) : ℝ) + 1) * θ := by ring
        have hsub : 2 * ((M + 1 : ℕ) : ℝ) * θ - θ = (2 * (M : ℝ) + 1) * θ := by push_cast; ring
        rw [hadd] at h1; rw [hsub] at h2; linarith
      linarith
  have hcos_sum : ∑ m ∈ Finset.range M, Real.cos (2 * ((m + 1 : ℕ) : ℝ) * θ) =
      Real.sin ((2 * (M : ℝ) + 1) * θ) / (2 * Real.sin θ) - 1 / 2 := by
    field_simp [hsin]; rw [show θ * (2 * (M : ℝ) + 1) = (2 * (M : ℝ) + 1) * θ by ring]; linarith [htel]
  have hsum_eq : ∑ m ∈ Finset.range M, Real.sin (((m + 1 : ℕ) : ℝ) * θ) ^ 2 =
      (M : ℝ) / 2 + 1 / 4 - Real.sin ((2 * (M : ℝ) + 1) * θ) / (4 * Real.sin θ) := by
    have hpt : ∀ m : ℕ, Real.sin (((m + 1 : ℕ) : ℝ) * θ) ^ 2 =
        1 / 2 - Real.cos (2 * ((m + 1 : ℕ) : ℝ) * θ) / 2 := by
      intro m
      have := Real.cos_two_mul (((m + 1 : ℕ) : ℝ) * θ)
      have hsq := Real.sin_sq_add_cos_sq (((m + 1 : ℕ) : ℝ) * θ)
      have harg : 2 * (((m + 1 : ℕ) : ℝ) * θ) = 2 * ((m + 1 : ℕ) : ℝ) * θ := by ring
      rw [harg] at this; linarith
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, ← Finset.sum_div, hcos_sum]
    ring
  have hbd : Real.sin ((2 * (M : ℝ) + 1) * θ) / (4 * Real.sin θ) ≤ 1 / (4 * |Real.sin θ|) := by
    calc Real.sin ((2 * (M : ℝ) + 1) * θ) / (4 * Real.sin θ)
        ≤ |Real.sin ((2 * (M : ℝ) + 1) * θ) / (4 * Real.sin θ)| := le_abs_self _
      _ = |Real.sin ((2 * (M : ℝ) + 1) * θ)| / (4 * |Real.sin θ|) := by
          rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      _ ≤ 1 / (4 * |Real.sin θ|) :=
          div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (by positivity)
  rw [hsum_eq]; linarith

private lemma weight_anti {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) :
    2 * Real.exp (-v) / (1 + Real.exp (-v)) ^ 2 ≤ 2 * Real.exp (-u) / (1 + Real.exp (-u)) ^ 2 := by
  set x := Real.exp (-v)
  set y := Real.exp (-u)
  have hx0 : 0 < x := Real.exp_pos _
  have hy1 : y ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hxy : x ≤ y := Real.exp_le_exp.mpr (by linarith)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hfac : 2 * y * (1 + x) ^ 2 - 2 * x * (1 + y) ^ 2 = 2 * (y - x) * (1 - x * y) := by ring
  have hprod : x * y ≤ 1 := by nlinarith
  nlinarith

private lemma weight_lb_int :
    (0.39 : ℝ) ≤ 2 * Real.exp (-1) / (1 + Real.exp (-1)) ^ 2 ∧
    (0.20 : ℝ) ≤ 2 * Real.exp (-2) / (1 + Real.exp (-2)) ^ 2 ∧
    (0.09 : ℝ) ≤ 2 * Real.exp (-3) / (1 + Real.exp (-3)) ^ 2 ∧
    (0.035 : ℝ) ≤ 2 * Real.exp (-4) / (1 + Real.exp (-4)) ^ 2 ∧
    (0.013 : ℝ) ≤ 2 * Real.exp (-5) / (1 + Real.exp (-5)) ^ 2 := by
  have he_lo : (2.718 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have he_hi : Real.exp 1 < (2.719 : ℝ) := by linarith [Real.exp_one_lt_d9]
  have hstep : ∀ k : ℕ, ∀ (lb lo hi : ℝ), 0 < lb → 0 < lo → lo ≤ Real.exp k → Real.exp k ≤ hi →
      lb * (1 + 1 / lo) ^ 2 ≤ 2 / hi →
      lb ≤ 2 * Real.exp (-(k : ℝ)) / (1 + Real.exp (-(k : ℝ))) ^ 2 := by
    intro k lb lo hi hlb hlo h1 h2 hchk
    rw [Real.exp_neg, le_div_iff₀ (by positivity)]
    have hinv_hi : (Real.exp k)⁻¹ ≤ 1 / lo := by simpa [one_div] using inv_anti₀ hlo h1
    have hinv_lo : 2 / hi ≤ 2 * (Real.exp k)⁻¹ := by
      have := inv_anti₀ (Real.exp_pos _) h2; simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left this (by norm_num : (0 : ℝ) ≤ 2)
    have hsq : (1 + (Real.exp k)⁻¹) ^ 2 ≤ (1 + 1 / lo) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 2
    calc lb * (1 + (Real.exp k)⁻¹) ^ 2 ≤ lb * (1 + 1 / lo) ^ 2 := mul_le_mul_of_nonneg_left hsq hlb.le
      _ ≤ 2 / hi := hchk
      _ ≤ 2 * (Real.exp k)⁻¹ := hinv_lo
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa using hstep 1 0.39 2.718 2.719 (by norm_num) (by norm_num) (by simpa using he_lo.le) (by simpa using he_hi.le) (by norm_num)
  · have h1 : (2.718 : ℝ) ^ 2 ≤ Real.exp 2 := by rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]; exact pow_le_pow_left₀ (by norm_num) he_lo.le 2
    have h2 : Real.exp 2 ≤ (2.719 : ℝ) ^ 2 := by rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]; exact pow_le_pow_left₀ (Real.exp_pos 1).le he_hi.le 2
    simpa using hstep 2 0.20 (2.718 ^ 2) (2.719 ^ 2) (by norm_num) (by norm_num) (by simpa using h1) (by simpa using h2) (by norm_num)
  · have h1 : (2.718 : ℝ) ^ 3 ≤ Real.exp 3 := by rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]; exact pow_le_pow_left₀ (by norm_num) he_lo.le 3
    have h2 : Real.exp 3 ≤ (2.719 : ℝ) ^ 3 := by rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]; exact pow_le_pow_left₀ (Real.exp_pos 1).le he_hi.le 3
    simpa using hstep 3 0.09 (2.718 ^ 3) (2.719 ^ 3) (by norm_num) (by norm_num) (by simpa using h1) (by simpa using h2) (by norm_num)
  · have h1 : (2.718 : ℝ) ^ 4 ≤ Real.exp 4 := by rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]; exact pow_le_pow_left₀ (by norm_num) he_lo.le 4
    have h2 : Real.exp 4 ≤ (2.719 : ℝ) ^ 4 := by rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]; exact pow_le_pow_left₀ (Real.exp_pos 1).le he_hi.le 4
    simpa using hstep 4 0.035 (2.718 ^ 4) (2.719 ^ 4) (by norm_num) (by norm_num) (by simpa using h1) (by simpa using h2) (by norm_num)
  · have h1 : (2.718 : ℝ) ^ 5 ≤ Real.exp 5 := by rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]; exact pow_le_pow_left₀ (by norm_num) he_lo.le 5
    have h2 : Real.exp 5 ≤ (2.719 : ℝ) ^ 5 := by rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]; exact pow_le_pow_left₀ (Real.exp_pos 1).le he_hi.le 5
    simpa using hstep 5 0.013 (2.718 ^ 5) (2.719 ^ 5) (by norm_num) (by norm_num) (by simpa using h1) (by simpa using h2) (by norm_num)

theorem D_eval_far_arc_le {e θ : ℝ} (he : 0 < e) (he_hi : e ≤ 0.00642)
    (hθ1 : 4 * e ≤ |θ|) (hθ2 : |θ| ≤ Real.pi - 4 * e) :
    ‖D_eval ⟨e, θ⟩‖ ≤ Real.exp (a0 / e - (157 / 1000) / e + 1 / 10) := by
  have hlog_pt : ∀ m : ℕ,
      (D_log_term ⟨e, θ⟩ m).re ≤ (D_log_term ⟨e, 0⟩ m).re -
        (2 * Real.exp (-2 * e * ((m + 1 : ℕ) : ℝ)) / (1 + Real.exp (-2 * e * ((m + 1 : ℕ) : ℝ))) ^ 2) *
          Real.sin (((m + 1 : ℕ) : ℝ) * θ) ^ 2 := by
    intro m
    set r := Real.exp (-2 * e * ((m + 1 : ℕ) : ℝ))
    set α := ((m + 1 : ℕ) : ℝ) * θ
    have hr0 : 0 < r := Real.exp_pos _
    have hre_m : (D_log_term ⟨e, θ⟩ m).re = Real.log ‖1 + Complex.exp (-2 * ⟨e, θ⟩ * ((m + 1 : ℕ) : ℂ))‖ := by
      unfold D_log_term; exact Complex.log_re _
    have hre_0 : (D_log_term ⟨e, 0⟩ m).re = Real.log (1 + r) := by
      unfold D_log_term; rw [Complex.log_re]
      have harg : -2 * (⟨e, 0⟩ : ℂ) * ((m + 1 : ℕ) : ℂ) = ((-2 * e * ((m + 1 : ℕ) : ℝ) : ℝ) : ℂ) := by
        apply Complex.ext <;> simp
      rw [harg, ← Complex.ofReal_exp, ← Complex.ofReal_one, ← Complex.ofReal_add,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have hnorm_sq : ‖1 + Complex.exp (-2 * ⟨e, θ⟩ * ((m + 1 : ℕ) : ℂ))‖ ^ 2 =
        (1 + r) ^ 2 * (1 - 4 * r / (1 + r) ^ 2 * Real.sin α ^ 2) := by
      have harg : -2 * (⟨e, θ⟩ : ℂ) * ((m + 1 : ℕ) : ℂ) =
          ((-2 * e * ((m + 1 : ℕ) : ℝ) : ℝ) : ℂ) + ((-2 * α : ℝ) : ℂ) * Complex.I := by
        apply Complex.ext <;> simp [α]
        ring
      rw [harg, Complex.exp_add, Complex.exp_mul_I, ← Complex.ofReal_exp]
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      have hcos2 : Real.cos (-2 * α) = 1 - 2 * Real.sin α ^ 2 := by
        rw [show -2 * α = -(2 * α) by ring, Real.cos_neg, Real.cos_two_mul]
        linarith [Real.sin_sq_add_cos_sq α]
      have hsc := Real.sin_sq_add_cos_sq (-2 * α)
      simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.cos_ofReal_re, Complex.sin_ofReal_im, Complex.I_re, Complex.I_im,
        Complex.add_im, Complex.one_im, Complex.mul_im, Complex.cos_ofReal_im, Complex.sin_ofReal_re,
        mul_zero, sub_zero, zero_mul, add_zero, mul_one, zero_add]
      have hsimp : (1 + r * Real.cos (-2 * α)) ^ 2 + (r * Real.sin (-2 * α)) ^ 2 =
          1 + 2 * r * Real.cos (-2 * α) + r ^ 2 := by nlinarith
      calc (1 + r * Real.cos (-2 * α)) * (1 + r * Real.cos (-2 * α)) +
              r * Real.sin (-2 * α) * (r * Real.sin (-2 * α))
          = (1 + r * Real.cos (-2 * α)) ^ 2 + (r * Real.sin (-2 * α)) ^ 2 := by ring
        _ = 1 + 2 * r * Real.cos (-2 * α) + r ^ 2 := hsimp
        _ = (1 + r) ^ 2 * (1 - 4 * r / (1 + r) ^ 2 * Real.sin α ^ 2) := by
            rw [hcos2]; field_simp [ne_of_gt (by positivity : 0 < 1 + r)]; ring
    have hnorm_pos : 0 < ‖1 + Complex.exp (-2 * ⟨e, θ⟩ * ((m + 1 : ℕ) : ℂ))‖ := by
      refine norm_pos_iff.mpr fun h0 => ?_
      have hre_pos : 0 < (1 + Complex.exp (-2 * ⟨e, θ⟩ * ((m + 1 : ℕ) : ℂ))).re := by
        have := one_add_cexp_re_pos (w := 2 * ⟨e, θ⟩ * ((m + 1 : ℕ) : ℂ)) (by simp; positivity)
        simpa only [show -(2 * (⟨e, θ⟩ : ℂ) * ((m + 1 : ℕ) : ℂ)) = -2 * ⟨e, θ⟩ * ((m + 1 : ℕ) : ℂ) by ring] using this
      rw [h0] at hre_pos; simp at hre_pos
    have hfac_pos : 0 < 1 - 4 * r / (1 + r) ^ 2 * Real.sin α ^ 2 := by
      have : 0 < ‖1 + Complex.exp (-2 * ⟨e, θ⟩ * ((m + 1 : ℕ) : ℂ))‖ ^ 2 := by positivity
      rw [hnorm_sq] at this
      exact pos_of_mul_pos_right this (by positivity)
    have hlog_bd : Real.log (1 - 4 * r / (1 + r) ^ 2 * Real.sin α ^ 2) ≤
        -(4 * r / (1 + r) ^ 2 * Real.sin α ^ 2) := by
      have := Real.log_le_sub_one_of_pos hfac_pos; linarith
    rw [hre_m, hre_0]
    have h2log : 2 * Real.log ‖1 + Complex.exp (-2 * ⟨e, θ⟩ * ((m + 1 : ℕ) : ℂ))‖ =
        2 * Real.log (1 + r) + Real.log (1 - 4 * r / (1 + r) ^ 2 * Real.sin α ^ 2) := by
      have hp : ∀ t : ℝ, 2 * Real.log t = Real.log (t ^ 2) := fun t => by rw [Real.log_pow]; norm_num
      rw [hp, hp, hnorm_sq, Real.log_mul (by positivity) hfac_pos.ne']
    have hr4 : 4 * r / (1 + r) ^ 2 = 2 * (2 * r / (1 + r) ^ 2) := by ring
    rw [hr4] at hlog_bd h2log
    linarith only [h2log, hlog_bd]
  have hs_re : Summable (fun m : ℕ => (D_log_term ⟨e, θ⟩ m).re) :=
    Complex.reCLM.summable (summable_D_log_term (z := ⟨e, θ⟩) he)
  have hs_0 : Summable (fun m : ℕ => (D_log_term ⟨e, 0⟩ m).re) :=
    Complex.reCLM.summable (summable_D_log_term (z := ⟨e, 0⟩) he)
  have hw_nn : ∀ m : ℕ, 0 ≤ (2 * Real.exp (-2 * e * ((m + 1 : ℕ) : ℝ)) / (1 + Real.exp (-2 * e * ((m + 1 : ℕ) : ℝ))) ^ 2) *
      Real.sin (((m + 1 : ℕ) : ℝ) * θ) ^ 2 := fun _ => by positivity
  have hs_w : Summable (fun m : ℕ =>
      (2 * Real.exp (-2 * e * ((m + 1 : ℕ) : ℝ)) / (1 + Real.exp (-2 * e * ((m + 1 : ℕ) : ℝ))) ^ 2) *
        Real.sin (((m + 1 : ℕ) : ℝ) * θ) ^ 2) := by
    have hgeom : Summable (fun m : ℕ => 2 * Real.exp (-2 * e) ^ (m + 1)) :=
      ((summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by linarith))).comp_injective Nat.succ_injective).mul_left 2
    refine hgeom.of_nonneg_of_le hw_nn fun m => ?_
    have hexp : Real.exp (-2 * e * ((m + 1 : ℕ) : ℝ)) = Real.exp (-2 * e) ^ (m + 1) := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    have hdiv : 2 * Real.exp (-2 * e * ((m + 1 : ℕ) : ℝ)) / (1 + Real.exp (-2 * e * ((m + 1 : ℕ) : ℝ))) ^ 2 ≤
        2 * Real.exp (-2 * e) ^ (m + 1) := by
      rw [hexp]; exact div_le_self (by positivity) (by nlinarith [pow_nonneg (Real.exp_pos (-2 * e)).le (m + 1)])
    exact le_trans (mul_le_of_le_one_right (by positivity) (Real.sin_sq_le_one _)) hdiv
  let M : ℕ → ℕ := fun k => Nat.floor ((k : ℝ) / (2 * e))
  have hM_le : ∀ k m : ℕ, m ∈ Finset.range (M k) → 2 * e * ((m + 1 : ℕ) : ℝ) ≤ (k : ℝ) := by
    intro k m hm
    have hlt : m + 1 ≤ M k := Finset.mem_range.mp hm
    have hfl : (M k : ℝ) ≤ (k : ℝ) / (2 * e) := Nat.floor_le (by positivity)
    have hcast : ((m + 1 : ℕ) : ℝ) ≤ (M k : ℝ) := by exact_mod_cast hlt
    have := mul_le_mul_of_nonneg_left (le_trans hcast hfl) (by linarith : (0 : ℝ) ≤ 2 * e)
    rwa [mul_div_cancel₀ _ (by linarith : 2 * e ≠ 0)] at this
  have hM_ge : ∀ k : ℕ, (k : ℝ) / (2 * e) - 1 ≤ (M k : ℝ) := by
    intro k; have := Nat.lt_floor_add_one ((k : ℝ) / (2 * e)); linarith
  have hmono_M : ∀ {a b : ℕ}, a ≤ b → M a ≤ M b := fun h =>
    Nat.floor_mono (div_le_div_of_nonneg_right (by exact_mod_cast h) (by linarith))
  obtain ⟨hw1, hw2, hw3, hw4, hw5⟩ := weight_lb_int
  have hsum_step : (0.19 : ℝ) * (∑ m ∈ Finset.range (M 1), Real.sin (((m + 1 : ℕ) : ℝ) * θ) ^ 2) +
      (0.11 : ℝ) * (∑ m ∈ Finset.range (M 2), Real.sin (((m + 1 : ℕ) : ℝ) * θ) ^ 2) +
      (0.055 : ℝ) * (∑ m ∈ Finset.range (M 3), Real.sin (((m + 1 : ℕ) : ℝ) * θ) ^ 2) +
      (0.022 : ℝ) * (∑ m ∈ Finset.range (M 4), Real.sin (((m + 1 : ℕ) : ℝ) * θ) ^ 2) +
      (0.013 : ℝ) * (∑ m ∈ Finset.range (M 5), Real.sin (((m + 1 : ℕ) : ℝ) * θ) ^ 2) ≤
      ∑' m : ℕ, (2 * Real.exp (-2 * e * ((m + 1 : ℕ) : ℝ)) / (1 + Real.exp (-2 * e * ((m + 1 : ℕ) : ℝ))) ^ 2) *
        Real.sin (((m + 1 : ℕ) : ℝ) * θ) ^ 2 := by
    have hfin : ∀ m ∈ Finset.range (M 5),
        (if m < M 1 then (0.19 : ℝ) else 0) + (if m < M 2 then (0.11 : ℝ) else 0) +
        (if m < M 3 then (0.055 : ℝ) else 0) + (if m < M 4 then (0.022 : ℝ) else 0) +
        (if m < M 5 then (0.013 : ℝ) else 0) ≤
        2 * Real.exp (-2 * e * ((m + 1 : ℕ) : ℝ)) / (1 + Real.exp (-2 * e * ((m + 1 : ℕ) : ℝ))) ^ 2 := by
      intro m _
      have h12 : M 1 ≤ M 2 := hmono_M (by norm_num)
      have h23 : M 2 ≤ M 3 := hmono_M (by norm_num)
      have h34 : M 3 ≤ M 4 := hmono_M (by norm_num)
      have h45 : M 4 ≤ M 5 := hmono_M (by norm_num)
      by_cases c1 : m < M 1
      · simp only [c1, show m < M 2 by omega, show m < M 3 by omega, show m < M 4 by omega, show m < M 5 by omega, ↓reduceIte]
        have hu := hM_le 1 m (Finset.mem_range.mpr c1)
        have hu' : 2 * e * ((m + 1 : ℕ) : ℝ) ≤ (1 : ℝ) := by exact_mod_cast hu
        exact le_trans (by convert hw1 using 1; norm_num) (by convert weight_anti (u := 2 * e * ((m + 1 : ℕ) : ℝ)) (v := 1) (by positivity) hu' using 1; ring_nf)
      · by_cases c2 : m < M 2
        · simp only [c1, c2, show m < M 3 by omega, show m < M 4 by omega, show m < M 5 by omega, ↓reduceIte]
          have hu := hM_le 2 m (Finset.mem_range.mpr c2)
          have hu' : 2 * e * ((m + 1 : ℕ) : ℝ) ≤ (2 : ℝ) := by exact_mod_cast hu
          exact le_trans (by convert hw2 using 1; norm_num) (by convert weight_anti (u := 2 * e * ((m + 1 : ℕ) : ℝ)) (v := 2) (by positivity) hu' using 1; ring_nf)
        · by_cases c3 : m < M 3
          · simp only [c1, c2, c3, show m < M 4 by omega, show m < M 5 by omega, ↓reduceIte]
            have hu := hM_le 3 m (Finset.mem_range.mpr c3)
            have hu' : 2 * e * ((m + 1 : ℕ) : ℝ) ≤ (3 : ℝ) := by exact_mod_cast hu
            exact le_trans (by convert hw3 using 1; norm_num) (by convert weight_anti (u := 2 * e * ((m + 1 : ℕ) : ℝ)) (v := 3) (by positivity) hu' using 1; ring_nf)
          · by_cases c4 : m < M 4
            · simp only [c1, c2, c3, c4, show m < M 5 by omega, ↓reduceIte]
              have hu := hM_le 4 m (Finset.mem_range.mpr c4)
              have hu' : 2 * e * ((m + 1 : ℕ) : ℝ) ≤ (4 : ℝ) := by exact_mod_cast hu
              exact le_trans (by convert hw4 using 1; norm_num) (by convert weight_anti (u := 2 * e * ((m + 1 : ℕ) : ℝ)) (v := 4) (by positivity) hu' using 1; ring_nf)
            · by_cases c5 : m < M 5
              · simp only [c1, c2, c3, c4, c5, ↓reduceIte]
                have hu := hM_le 5 m (Finset.mem_range.mpr c5)
                have hu' : 2 * e * ((m + 1 : ℕ) : ℝ) ≤ (5 : ℝ) := by exact_mod_cast hu
                exact le_trans (by convert hw5 using 1; norm_num) (by convert weight_anti (u := 2 * e * ((m + 1 : ℕ) : ℝ)) (v := 5) (by positivity) hu' using 1; ring_nf)
              · simp only [c1, c2, c3, c4, c5, ↓reduceIte]; norm_num; positivity
    have hind : ∀ k ≤ 5, ∀ c : ℝ,
        c * ∑ m ∈ Finset.range (M k), Real.sin (((m + 1 : ℕ) : ℝ) * θ) ^ 2 =
        ∑ m ∈ Finset.range (M 5), (if m < M k then c else 0) * Real.sin (((m + 1 : ℕ) : ℝ) * θ) ^ 2 := by
      intro k hk c
      have hsub : Finset.range (M k) ⊆ Finset.range (M 5) := Finset.range_mono (hmono_M hk)
      rw [Finset.mul_sum, ← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun m hm => by simp [Finset.mem_range.mp hm]
      · intro m _ hnot; simp [Finset.mem_range.not.mp hnot]
    calc (0.19 : ℝ) * _ + (0.11 : ℝ) * _ + (0.055 : ℝ) * _ + (0.022 : ℝ) * _ + (0.013 : ℝ) * _
        = ∑ m ∈ Finset.range (M 5),
            ((if m < M 1 then (0.19 : ℝ) else 0) + (if m < M 2 then (0.11 : ℝ) else 0) +
             (if m < M 3 then (0.055 : ℝ) else 0) + (if m < M 4 then (0.022 : ℝ) else 0) +
             (if m < M 5 then (0.013 : ℝ) else 0)) * Real.sin (((m + 1 : ℕ) : ℝ) * θ) ^ 2 := by
          rw [hind 1 (by norm_num), hind 2 (by norm_num), hind 3 (by norm_num),
            hind 4 (by norm_num), hind 5 le_rfl]
          simp_rw [← Finset.sum_add_distrib, ← add_mul]
      _ ≤ ∑ m ∈ Finset.range (M 5),
            (2 * Real.exp (-2 * e * ((m + 1 : ℕ) : ℝ)) / (1 + Real.exp (-2 * e * ((m + 1 : ℕ) : ℝ))) ^ 2) *
              Real.sin (((m + 1 : ℕ) : ℝ) * θ) ^ 2 :=
          Finset.sum_le_sum fun m hm => mul_le_mul_of_nonneg_right (hfin m hm) (sq_nonneg _)
      _ ≤ ∑' m : ℕ, _ := hs_w.sum_le_tsum (Finset.range (M 5)) fun m _ => hw_nn m
  have hsin_lb := sin_lb_far_arc he he_hi hθ1 hθ2
  have hsin_ne : Real.sin θ ≠ 0 := by
    intro h0; rw [h0, abs_zero] at hsin_lb; linarith
  have hinv_sin : 1 / (4 * |Real.sin θ|) ≤ 1 / (15.984 * e) := by
    have := one_div_le_one_div_of_le (by positivity : (0 : ℝ) < 15.984 * e) (by linarith : 15.984 * e ≤ 4 * |Real.sin θ|)
    exact this
  have hMk_lb : ∀ k : ℕ, (k : ℝ) / (4 * e) - 1 / 4 - 1 / (15.984 * e) ≤
      ∑ m ∈ Finset.range (M k), Real.sin (((m + 1 : ℕ) : ℝ) * θ) ^ 2 := by
    intro k
    have h1 := sum_sin_sq_mul_ge (M k) hsin_ne
    have h2 := hM_ge k
    have h3 : (k : ℝ) / (2 * e) / 2 = (k : ℝ) / (4 * e) := by ring
    linarith only [h1, h2, hinv_sin, h3]
  have hloss : (157 / 1000 : ℝ) / e - 1 / 10 ≤
      ∑' m : ℕ, (2 * Real.exp (-2 * e * ((m + 1 : ℕ) : ℝ)) / (1 + Real.exp (-2 * e * ((m + 1 : ℕ) : ℝ))) ^ 2) *
        Real.sin (((m + 1 : ℕ) : ℝ) * θ) ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left (hMk_lb 1) (by norm_num : (0 : ℝ) ≤ 0.19)
    have h2 := mul_le_mul_of_nonneg_left (hMk_lb 2) (by norm_num : (0 : ℝ) ≤ 0.11)
    have h3 := mul_le_mul_of_nonneg_left (hMk_lb 3) (by norm_num : (0 : ℝ) ≤ 0.055)
    have h4 := mul_le_mul_of_nonneg_left (hMk_lb 4) (by norm_num : (0 : ℝ) ≤ 0.022)
    have h5 := mul_le_mul_of_nonneg_left (hMk_lb 5) (by norm_num : (0 : ℝ) ≤ 0.013)
    have halg : (157 / 1000 : ℝ) / e - 1 / 10 ≤
        0.19 * (1 / (4 * e) - 1 / 4 - 1 / (15.984 * e)) +
        0.11 * (2 / (4 * e) - 1 / 4 - 1 / (15.984 * e)) +
        0.055 * (3 / (4 * e) - 1 / 4 - 1 / (15.984 * e)) +
        0.022 * (4 / (4 * e) - 1 / 4 - 1 / (15.984 * e)) +
        0.013 * (5 / (4 * e) - 1 / 4 - 1 / (15.984 * e)) := by
      have hpos : 0 ≤ (1 / e) := by positivity
      have hrew : 0.19 * (1 / (4 * e) - 1 / 4 - 1 / (15.984 * e)) +
          0.11 * (2 / (4 * e) - 1 / 4 - 1 / (15.984 * e)) +
          0.055 * (3 / (4 * e) - 1 / 4 - 1 / (15.984 * e)) +
          0.022 * (4 / (4 * e) - 1 / 4 - 1 / (15.984 * e)) +
          0.013 * (5 / (4 * e) - 1 / 4 - 1 / (15.984 * e)) =
          (0.728 / 4 - 0.39 / 15.984) * (1 / e) - 0.0975 := by ring
      rw [hrew, div_eq_mul_one_div]
      have hc : (157 / 1000 : ℝ) ≤ 0.728 / 4 - 0.39 / 15.984 := by norm_num
      have hm := mul_le_mul_of_nonneg_right hc hpos
      linarith only [hm]
    push_cast at h1 h2 h3 h4 h5
    simp only [Nat.cast_add, Nat.cast_one] at hsum_step ⊢
    linarith only [h1, h2, h3, h4, h5, halg, hsum_step]
  have htsum_bd : ∑' m : ℕ, (D_log_term ⟨e, θ⟩ m).re ≤
      (∑' m : ℕ, (D_log_term ⟨e, 0⟩ m).re) - ((157 / 1000 : ℝ) / e - 1 / 10) := by
    have h1 := hs_re.tsum_le_tsum hlog_pt (hs_0.sub hs_w)
    rw [hs_0.tsum_sub hs_w] at h1
    linarith
  have h0_bd : ∑' m : ℕ, (D_log_term ⟨e, 0⟩ m).re ≤ a0 / e := by
    have h := D_eval_real_le he he_hi
    rw [norm_D_eval_eq_exp_re he 0] at h
    exact Real.exp_le_exp.mp h
  rw [norm_D_eval_eq_exp_re he θ]
  exact Real.exp_le_exp.mpr (by linarith only [htsum_bd, h0_bd, hloss])

end Tripod

end

import Tripod.Jacobi

open scoped BigOperators

namespace Tripod

/-- Primary even-center tripod formal power series `W2_ser = E_{-1,-1,1}(q)`. -/
noncomputable def W2_ser : PS :=
  infSum (fun m => infSum (fun n =>
    qX ^ (2 * m + 2 * n) *
      invQPochMon (-1) 2 2 m *
      invQPochMon (-1) 2 2 n *
      invQPochInfMon 1 (2 * (m + n) + 1) 2))

/-- Weighted even-center tripod series `H2_ser = (q^4; q^4)_inf * E_{-1,-1,1}(q)`. -/
noncomputable def H2_ser : PS := P4_inf * W2_ser

/-- Helper: `(1 + qX^k) * geom (-1) k = 1` for `k > 0`. -/
lemma even_one_add_mul_geom_neg (k : ℕ) (hk : 0 < k) :
    (1 + qX ^ k) * geom (-1) k = 1 := by
  have h := one_sub_mul_geom (-1) k hk
  have hrew : (1 - PowerSeries.C (-1 : ℤ) * qX ^ k) = 1 + qX ^ k := by
    rw [map_neg, map_one, neg_mul, one_mul, sub_neg_eq_add]
  rwa [hrew] at h

/-- Helper: `(1 - qX^k) * geom 1 k = 1` for `k > 0`. -/
lemma even_one_sub_mul_geom_one (k : ℕ) (hk : 0 < k) :
    (1 - qX ^ k) * geom 1 k = 1 := by
  have h := one_sub_mul_geom 1 k hk
  rwa [map_one, one_mul] at h

/-- Helper: `invQPochInfMon s c step = geom s c * invQPochInfMon s (c + step) step`. -/
lemma even_invQPochInfMon_cons (s : ℤ) {c step : ℕ} (hc : 1 ≤ c) (hstep : 1 ≤ step) :
    invQPochInfMon s c step = geom s c * invQPochInfMon s (c + step) step := by
  unfold invQPochInfMon
  rw [infProd_cons (prodStable_invQPochMon s hc hstep)]
  simp only [mul_zero, add_zero]
  congr 1
  apply PowerSeries.ext
  intro d
  simp only [infProd, PowerSeries.coeff_mk]
  congr 1
  apply Finset.prod_congr rfl
  intro j _
  have : c + step * (j + 1) = (c + step) + step * j := by ring
  rw [this]

/-- Helper: `EqMod N (invQPochInfMon s c step) 1` whenever `N < c`. -/
lemma even_eqMod_invQPochInfMon_one (s : ℤ) {c step N : ℕ} (hstep : 1 ≤ step) (hNc : N < c) :
    EqMod N (invQPochInfMon s c step) 1 := by
  have hc : 1 ≤ c := by omega
  have h1 := infProd_eqMod_prod_range (prodStable_invQPochMon s hc hstep) (N := N) (M := N) le_rfl
  have h2 : EqMod N (∏ j ∈ Finset.range N, geom s (c + step * j)) 1 := by
    have hprod := prod_range_eqMod_of_ge (f := fun j => geom s (c + step * j)) (N := N) (M := 0) (K := N)
      (Nat.zero_le N) (fun j _ _ => eqMod_geom_one s (c + step * j) N (by omega))
    simpa using hprod
  exact eqMod_trans h1 h2

/-- Helper: `O_inf * invQPochInfMon 1 (2 * m + 1) 2 = qPoch qX 2 m`. -/
lemma even_O_inf_mul_invQPochInf_odd (m : ℕ) :
    O_inf * invQPochInfMon 1 (2 * m + 1) 2 = qPoch qX 2 m := by
  have h1 : PowerSeries.coeff 0 qX = 0 := by simp [qX, PowerSeries.coeff_X]
  have hsplit := qPochInf_split h1 (by omega : 1 ≤ 2) m
  have hpow : qX * qX ^ (2 * m) = PowerSeries.C (1 : ℤ) * qX ^ (2 * m + 1) := by
    rw [map_one, one_mul, pow_succ']
  have hmul : qPochInf (PowerSeries.C (1 : ℤ) * qX ^ (2 * m + 1)) 2 *
      invQPochInfMon 1 (2 * m + 1) 2 = 1 :=
    qPochInf_mul_invQPochInfMon 1 (by omega) (by omega)
  calc
    O_inf * invQPochInfMon 1 (2 * m + 1) 2
        = qPoch qX 2 m * (qPochInf (qX * qX ^ (2 * m)) 2 * invQPochInfMon 1 (2 * m + 1) 2) := by
          unfold O_inf; rw [hsplit, mul_assoc]
    _ = qPoch qX 2 m * 1 := by rw [hpow, hmul]
    _ = qPoch qX 2 m := mul_one _

/-- Helper: `P4_inf * invQPochInfMon 1 (2 * m + 1) 2 = G_ser * qPoch qX 2 m`. -/
lemma even_P4_inf_mul_invQPochInf_odd (m : ℕ) :
    P4_inf * invQPochInfMon 1 (2 * m + 1) 2 = G_ser * qPoch qX 2 m := by
  calc
    P4_inf * invQPochInfMon 1 (2 * m + 1) 2
        = G_ser * (O_inf * invQPochInfMon 1 (2 * m + 1) 2) := by
          rw [← O_inf_mul_G_ser]; ring
    _ = G_ser * qPoch qX 2 m := by rw [even_O_inf_mul_invQPochInf_odd]

/-- Helper: `P4_inf * invD_inf = P_inf`. -/
lemma even_P4_inf_mul_invD_inf : P4_inf * invD_inf = P_inf := by
  calc
    P4_inf * invD_inf = P_inf * (D_inf * invD_inf) := by rw [← P_inf_mul_D_inf, mul_assoc]
    _ = P_inf * 1 := by rw [D_inf_mul_invD_inf]
    _ = P_inf := mul_one _

/-- Inner Lambert sum `L_h = sum_{n >= 0} q^{2n} / (D_n (q^{2h+2n+1}; q^2)_inf)`. -/
noncomputable def L_ser (h : ℕ) : PS :=
  infSum (fun n => qX ^ (2 * n) * invQPochMon (-1) 2 2 n * invQPochInfMon 1 (2 * (h + n) + 1) 2)

/-- Single-side telescoping collapse `(1 + q^{2h+1}) L_h = 2 / (q^{2h+1}; q^2)_inf - 1/D`. -/
lemma L_ser_collapse (h : ℕ) :
    L_ser h = geom (-1) (2 * h + 1) * (2 * invQPochInfMon 1 (2 * h + 1) 2 - invD_inf) := by
  let u : ℕ → PS := fun n => invQPochMon (-1) 2 2 n * invQPochInfMon 1 (2 * (h + n) + 1) 2
  let t : ℕ → PS := fun n => qX ^ (2 * n) * u n
  have hrel : ∀ n : ℕ, u n - u (n + 1) = qX ^ (2 * h + 1) * t n + t (n + 1) := by
    intro n
    have hstep1 : (1 - qX ^ (2 * (h + n) + 1)) * u n =
        invQPochMon (-1) 2 2 n * invQPochInfMon 1 (2 * (h + (n + 1)) + 1) 2 := by
      dsimp only [u]
      rw [even_invQPochInfMon_cons 1 (c := 2 * (h + n) + 1) (step := 2) (by omega) (by omega)]
      have hidx : 2 * (h + n) + 1 + 2 = 2 * (h + (n + 1)) + 1 := by ring
      rw [hidx]
      calc
        (1 - qX ^ (2 * (h + n) + 1)) *
            (invQPochMon (-1) 2 2 n *
              (geom 1 (2 * (h + n) + 1) * invQPochInfMon 1 (2 * (h + (n + 1)) + 1) 2))
            = ((1 - qX ^ (2 * (h + n) + 1)) * geom 1 (2 * (h + n) + 1)) *
              (invQPochMon (-1) 2 2 n * invQPochInfMon 1 (2 * (h + (n + 1)) + 1) 2) := by ring
        _ = 1 * (invQPochMon (-1) 2 2 n * invQPochInfMon 1 (2 * (h + (n + 1)) + 1) 2) := by
              rw [even_one_sub_mul_geom_one _ (by omega)]
        _ = invQPochMon (-1) 2 2 n * invQPochInfMon 1 (2 * (h + (n + 1)) + 1) 2 := one_mul _
    have hstep2 : (1 + qX ^ (2 * (n + 1))) * u (n + 1) =
        invQPochMon (-1) 2 2 n * invQPochInfMon 1 (2 * (h + (n + 1)) + 1) 2 := by
      dsimp only [u]
      unfold invQPochMon
      rw [Finset.prod_range_succ]
      have hidx : 2 + 2 * n = 2 * (n + 1) := by ring
      rw [hidx]
      calc
        (1 + qX ^ (2 * (n + 1))) *
            ((∏ j ∈ Finset.range n, geom (-1) (2 + 2 * j)) * geom (-1) (2 * (n + 1)) *
              invQPochInfMon 1 (2 * (h + (n + 1)) + 1) 2)
            = ((1 + qX ^ (2 * (n + 1))) * geom (-1) (2 * (n + 1))) *
              ((∏ j ∈ Finset.range n, geom (-1) (2 + 2 * j)) *
                invQPochInfMon 1 (2 * (h + (n + 1)) + 1) 2) := by ring
        _ = 1 * ((∏ j ∈ Finset.range n, geom (-1) (2 + 2 * j)) *
              invQPochInfMon 1 (2 * (h + (n + 1)) + 1) 2) := by
              rw [even_one_add_mul_geom_neg _ (by omega)]
        _ = (∏ j ∈ Finset.range n, geom (-1) (2 + 2 * j)) *
              invQPochInfMon 1 (2 * (h + (n + 1)) + 1) 2 := one_mul _
    have heq : (1 - qX ^ (2 * (h + n) + 1)) * u n = (1 + qX ^ (2 * (n + 1))) * u (n + 1) :=
      hstep1.trans hstep2.symm
    have hpow : qX ^ (2 * (h + n) + 1) = qX ^ (2 * h + 1) * qX ^ (2 * n) := by
      rw [← pow_add]; congr 1; ring
    dsimp only [t]
    rw [hpow] at heq
    have h1 : u n - qX ^ (2 * h + 1) * (qX ^ (2 * n) * u n) =
        u (n + 1) + qX ^ (2 * (n + 1)) * u (n + 1) := by
      calc
        u n - qX ^ (2 * h + 1) * (qX ^ (2 * n) * u n)
            = (1 - qX ^ (2 * h + 1) * qX ^ (2 * n)) * u n := by ring
        _ = (1 + qX ^ (2 * (n + 1))) * u (n + 1) := heq
        _ = u (n + 1) + qX ^ (2 * (n + 1)) * u (n + 1) := by ring
    calc
      u n - u (n + 1)
          = (u n - qX ^ (2 * h + 1) * (qX ^ (2 * n) * u n)) - u (n + 1) +
            qX ^ (2 * h + 1) * (qX ^ (2 * n) * u n) := by ring
      _ = qX ^ (2 * h + 1) * (qX ^ (2 * n) * u n) + qX ^ (2 * (n + 1)) * u (n + 1) := by
            rw [h1]; ring
  have hu_lim : ∀ n : ℕ, EqMod n (u n) invD_inf := by
    intro n
    have h1 : EqMod n (invQPochMon (-1) 2 2 n) invD_inf :=
      eqMod_symm (infProd_eqMod_prod_range (prodStable_invQPochMon (-1) (by omega) (by omega))
        (N := n) (M := n) le_rfl)
    have h2 : EqMod n (invQPochInfMon 1 (2 * (h + n) + 1) 2) 1 :=
      even_eqMod_invQPochInfMon_one 1 (by omega) (by omega)
    simpa [u, mul_one] using eqMod_mul h1 h2
  have htel : infSum (fun n => u n - u (n + 1)) = u 0 - invD_inf :=
    infSum_telescope hu_lim
  have ht_stable : SumStable t := by
    intro n d hdn; exact coeff_X_pow_mul_zero (u n) (by omega)
  have ht_cons : infSum t = u 0 + infSum (fun n => t (n + 1)) := by
    rw [infSum_cons ht_stable]; simp [t]
  have hmul : (1 + qX ^ (2 * h + 1)) * infSum t = 2 * u 0 - invD_inf := by
    have hsum : infSum (fun n => u n - u (n + 1)) =
        qX ^ (2 * h + 1) * infSum t + infSum (fun n => t (n + 1)) := by
      rw [infSum_congr hrel, infSum_add, infSum_mul_left _ ht_stable]
    have hshift : infSum (fun n => t (n + 1)) = infSum t - u 0 := by
      calc
        infSum (fun n => t (n + 1)) = (u 0 + infSum (fun n => t (n + 1))) - u 0 := by ring
        _ = infSum t - u 0 := by rw [← ht_cons]
    rw [hshift] at hsum
    have heq : qX ^ (2 * h + 1) * infSum t + (infSum t - u 0) = u 0 - invD_inf :=
      hsum.symm.trans htel
    calc
      (1 + qX ^ (2 * h + 1)) * infSum t
          = (qX ^ (2 * h + 1) * infSum t + (infSum t - u 0)) + u 0 := by ring
      _ = (u 0 - invD_inf) + u 0 := by rw [heq]
      _ = 2 * u 0 - invD_inf := by ring
  have hu0 : u 0 = invQPochInfMon 1 (2 * h + 1) 2 := by simp [u, invQPochMon]
  have hmain : infSum t = geom (-1) (2 * h + 1) * (2 * invQPochInfMon 1 (2 * h + 1) 2 - invD_inf) := by
    calc
      infSum t = ((1 + qX ^ (2 * h + 1)) * geom (-1) (2 * h + 1)) * infSum t := by
        rw [even_one_add_mul_geom_neg _ (by omega), one_mul]
      _ = geom (-1) (2 * h + 1) * ((1 + qX ^ (2 * h + 1)) * infSum t) := by ring
      _ = geom (-1) (2 * h + 1) * (2 * invQPochInfMon 1 (2 * h + 1) 2 - invD_inf) := by
        rw [hmul, hu0]
  unfold L_ser
  have ht_eq : (fun n =>
      qX ^ (2 * n) * invQPochMon (-1) 2 2 n * invQPochInfMon 1 (2 * (h + n) + 1) 2) = t := by
    funext n; dsimp only [t, u]; ring
  rw [ht_eq]
  exact hmain

/-- Helper: `sum_{m >= 0} q^{2m} / D_m = 2 - 1/D`. -/
lemma invD_geom_sum :
    infSum (fun m => qX ^ (2 * m) * invQPochMon (-1) 2 2 m) = 2 - invD_inf := by
  have hrel : ∀ m : ℕ, invQPochMon (-1) 2 2 m - invQPochMon (-1) 2 2 (m + 1) =
      qX ^ (2 * (m + 1)) * invQPochMon (-1) 2 2 (m + 1) := by
    intro m
    have hstep : (1 + qX ^ (2 * (m + 1))) * invQPochMon (-1) 2 2 (m + 1) =
        invQPochMon (-1) 2 2 m := by
      unfold invQPochMon
      rw [Finset.prod_range_succ]
      have hidx : 2 + 2 * m = 2 * (m + 1) := by ring
      rw [hidx]
      calc
        (1 + qX ^ (2 * (m + 1))) *
            ((∏ j ∈ Finset.range m, geom (-1) (2 + 2 * j)) * geom (-1) (2 * (m + 1)))
            = ((1 + qX ^ (2 * (m + 1))) * geom (-1) (2 * (m + 1))) *
              ∏ j ∈ Finset.range m, geom (-1) (2 + 2 * j) := by ring
        _ = 1 * ∏ j ∈ Finset.range m, geom (-1) (2 + 2 * j) := by
              rw [even_one_add_mul_geom_neg _ (by omega)]
        _ = ∏ j ∈ Finset.range m, geom (-1) (2 + 2 * j) := one_mul _
    rw [← hstep]; ring
  have hlim : ∀ m : ℕ, EqMod m (invQPochMon (-1) 2 2 m) invD_inf := fun m =>
    eqMod_symm (infProd_eqMod_prod_range (prodStable_invQPochMon (-1) (by omega) (by omega))
      (N := m) (M := m) le_rfl)
  have htel := infSum_telescope hlim
  have hstab : SumStable (fun m => qX ^ (2 * m) * invQPochMon (-1) 2 2 m) := by
    intro m d hdm; exact coeff_X_pow_mul_zero _ (by omega)
  rw [infSum_cons hstab]
  have h0 : qX ^ (2 * 0) * invQPochMon (-1) 2 2 0 = (1 : PS) := by simp [invQPochMon]
  rw [h0, infSum_congr (fun m => (hrel m).symm), htel]
  have hd0 : invQPochMon (-1) 2 2 0 = (1 : PS) := by simp [invQPochMon]
  rw [hd0]; ring

/-- Auxiliary series `F_h = sum_{m >= 0} q^{2m} D_m^{-1} L_{h+m}` and `V_h`. -/
noncomputable def F_ser (h : ℕ) : PS :=
  infSum (fun m => qX ^ (2 * m) * invQPochMon (-1) 2 2 m * L_ser (h + m))

noncomputable def V_ser (h : ℕ) : PS :=
  infSum (fun m => qX ^ (4 * m) * invQPochMon (-1) 2 2 m * L_ser (h + m))

lemma F_ser_zero : F_ser 0 = W2_ser := by
  unfold F_ser W2_ser L_ser
  apply infSum_congr; intro m
  simp only [zero_add]
  have hstab : SumStable (fun n => qX ^ (2 * n) * invQPochMon (-1) 2 2 n *
      invQPochInfMon 1 (2 * (m + n) + 1) 2) := by
    intro n d hdn
    dsimp only; rw [mul_assoc]; exact coeff_X_pow_mul_zero _ (by omega)
  rw [infSum_mul_left _ hstab]
  apply infSum_congr; intro n
  rw [show 2 * m + 2 * n = 2 * m + 2 * n from rfl, pow_add]; ring

/-- Fundamental recurrence (5): `(1 - q^{2h+1}) F_h + q^{2h+3} F_{h+1} = 2(1 - q^{2h+1}) L_h - 2/D + 1/D^2`. -/
lemma F_ser_rec (h : ℕ) :
    (1 - qX ^ (2 * h + 1)) * F_ser h + qX ^ (2 * h + 3) * F_ser (h + 1) =
      2 * (1 - qX ^ (2 * h + 1)) * L_ser h - 2 * invD_inf + invD_inf ^ 2 := by
  have hstabL : ∀ m d, d < 2 * m → PowerSeries.coeff d
      (qX ^ (2 * m) * invQPochMon (-1) 2 2 m * L_ser (h + m)) = 0 := by
    intro m d hdm; rw [mul_assoc]; exact coeff_X_pow_mul_zero _ (by omega)
  have hstabV : SumStable (fun m => qX ^ (4 * m) * invQPochMon (-1) 2 2 m * L_ser (h + m)) := by
    intro m d hdm; dsimp only; rw [mul_assoc]; exact coeff_X_pow_mul_zero _ (by omega)
  have hstabF : SumStable (fun m => qX ^ (2 * m) * invQPochMon (-1) 2 2 m * L_ser (h + m)) :=
    fun m d hdm => hstabL m d (by omega)
  have hstabD : SumStable (fun m => qX ^ (2 * m) * invQPochMon (-1) 2 2 m) := by
    intro m d hdm; exact coeff_X_pow_mul_zero _ (by omega)
  -- Identity A: `F_h + q^{2h+1} V_h = 2 L_h - 2/D + 1/D^2`
  have hA : F_ser h + qX ^ (2 * h + 1) * V_ser h =
      2 * L_ser h - 2 * invD_inf + invD_inf ^ 2 := by
    have hsum_term : ∀ m : ℕ,
        qX ^ (2 * m) * invQPochMon (-1) 2 2 m * L_ser (h + m) +
        qX ^ (2 * h + 1) * (qX ^ (4 * m) * invQPochMon (-1) 2 2 m * L_ser (h + m)) =
        qX ^ (2 * m) * invQPochMon (-1) 2 2 m *
          (2 * invQPochInfMon 1 (2 * (h + m) + 1) 2 - invD_inf) := by
      intro m
      have hmul := congrArg (fun x => (1 + qX ^ (2 * (h + m) + 1)) * x) (L_ser_collapse (h + m))
      have hcancel : (1 + qX ^ (2 * (h + m) + 1)) * L_ser (h + m) =
          2 * invQPochInfMon 1 (2 * (h + m) + 1) 2 - invD_inf := by
        rw [hmul, ← mul_assoc, even_one_add_mul_geom_neg _ (by omega), one_mul]
      have hpow : qX ^ (2 * h + 1) * qX ^ (4 * m) = qX ^ (2 * m) * qX ^ (2 * (h + m) + 1) := by
        rw [← pow_add, ← pow_add]; congr 1; ring
      calc
        qX ^ (2 * m) * invQPochMon (-1) 2 2 m * L_ser (h + m) +
          qX ^ (2 * h + 1) * (qX ^ (4 * m) * invQPochMon (-1) 2 2 m * L_ser (h + m))
            = qX ^ (2 * m) * invQPochMon (-1) 2 2 m * L_ser (h + m) +
              (qX ^ (2 * h + 1) * qX ^ (4 * m)) * (invQPochMon (-1) 2 2 m * L_ser (h + m)) := by ring
        _ = qX ^ (2 * m) * invQPochMon (-1) 2 2 m * L_ser (h + m) +
              (qX ^ (2 * m) * qX ^ (2 * (h + m) + 1)) * (invQPochMon (-1) 2 2 m * L_ser (h + m)) := by
              rw [hpow]
        _ = qX ^ (2 * m) * invQPochMon (-1) 2 2 m *
              ((1 + qX ^ (2 * (h + m) + 1)) * L_ser (h + m)) := by ring
        _ = qX ^ (2 * m) * invQPochMon (-1) 2 2 m *
              (2 * invQPochInfMon 1 (2 * (h + m) + 1) 2 - invD_inf) := by rw [hcancel]
    have hsplit : F_ser h + qX ^ (2 * h + 1) * V_ser h =
        2 * infSum (fun m => qX ^ (2 * m) * invQPochMon (-1) 2 2 m *
              invQPochInfMon 1 (2 * (h + m) + 1) 2) -
        infSum (fun m => qX ^ (2 * m) * invQPochMon (-1) 2 2 m) * invD_inf := by
      unfold F_ser V_ser
      rw [infSum_mul_left _ hstabV, ← infSum_add, infSum_congr hsum_term]
      have hterm2 : ∀ m, qX ^ (2 * m) * invQPochMon (-1) 2 2 m *
            (2 * invQPochInfMon 1 (2 * (h + m) + 1) 2 - invD_inf) =
          (2 : PS) * (qX ^ (2 * m) * invQPochMon (-1) 2 2 m *
              invQPochInfMon 1 (2 * (h + m) + 1) 2) -
          (qX ^ (2 * m) * invQPochMon (-1) 2 2 m) * invD_inf := fun m => by ring
      have hstab1 : SumStable (fun m => qX ^ (2 * m) * invQPochMon (-1) 2 2 m *
            invQPochInfMon 1 (2 * (h + m) + 1) 2) := by
        intro m d hdm; dsimp only; rw [mul_assoc]; exact coeff_X_pow_mul_zero _ (by omega)
      rw [infSum_congr hterm2, infSum_sub, infSum_mul_left (2 : PS) hstab1,
        infSum_mul_right invD_inf hstabD]
    rw [hsplit, show infSum (fun m => qX ^ (2 * m) * invQPochMon (-1) 2 2 m *
          invQPochInfMon 1 (2 * (h + m) + 1) 2) = L_ser h from rfl, invD_geom_sum]
    ring
  -- Identity B: `q^2 F_{h+1} = F_h + V_h - 2 L_h`
  have hB : qX ^ 2 * F_ser (h + 1) = F_ser h + V_ser h - 2 * L_ser h := by
    have hstabF1 : SumStable (fun m => qX ^ (2 * m) * invQPochMon (-1) 2 2 m * L_ser (h + 1 + m)) := by
      intro m d hdm; dsimp only; rw [mul_assoc]; exact coeff_X_pow_mul_zero _ (by omega)
    have hconsF : F_ser h = L_ser h + infSum (fun m =>
        qX ^ (2 * (m + 1)) * invQPochMon (-1) 2 2 (m + 1) * L_ser (h + (m + 1))) := by
      unfold F_ser; rw [infSum_cons hstabF]; simp [invQPochMon]
    have hconsV : V_ser h = L_ser h + infSum (fun m =>
        qX ^ (4 * (m + 1)) * invQPochMon (-1) 2 2 (m + 1) * L_ser (h + (m + 1))) := by
      unfold V_ser; rw [infSum_cons hstabV]; simp [invQPochMon]
    have hcombine : ∀ m : ℕ,
        qX ^ (2 * (m + 1)) * invQPochMon (-1) 2 2 (m + 1) * L_ser (h + (m + 1)) +
        qX ^ (4 * (m + 1)) * invQPochMon (-1) 2 2 (m + 1) * L_ser (h + (m + 1)) =
        qX ^ 2 * (qX ^ (2 * m) * invQPochMon (-1) 2 2 m * L_ser (h + 1 + m)) := by
      intro m
      have hstep : (1 + qX ^ (2 * (m + 1))) * invQPochMon (-1) 2 2 (m + 1) =
          invQPochMon (-1) 2 2 m := by
        unfold invQPochMon; rw [Finset.prod_range_succ]
        have hidx : 2 + 2 * m = 2 * (m + 1) := by ring
        rw [hidx]
        calc
          (1 + qX ^ (2 * (m + 1))) *
              ((∏ j ∈ Finset.range m, geom (-1) (2 + 2 * j)) * geom (-1) (2 * (m + 1)))
              = ((1 + qX ^ (2 * (m + 1))) * geom (-1) (2 * (m + 1))) *
                ∏ j ∈ Finset.range m, geom (-1) (2 + 2 * j) := by ring
          _ = 1 * ∏ j ∈ Finset.range m, geom (-1) (2 + 2 * j) := by
                rw [even_one_add_mul_geom_neg _ (by omega)]
          _ = ∏ j ∈ Finset.range m, geom (-1) (2 + 2 * j) := one_mul _
      have hidx : h + (m + 1) = h + 1 + m := by ring
      have hp1 : qX ^ (4 * (m + 1)) = qX ^ (2 * (m + 1)) * qX ^ (2 * (m + 1)) := by
        rw [← pow_add]; congr 1; ring
      have hp2 : qX ^ (2 * (m + 1)) = qX ^ 2 * qX ^ (2 * m) := by
        rw [← pow_add]; congr 1; ring
      rw [hidx, hp1]
      calc
        qX ^ (2 * (m + 1)) * invQPochMon (-1) 2 2 (m + 1) * L_ser (h + 1 + m) +
          qX ^ (2 * (m + 1)) * qX ^ (2 * (m + 1)) * invQPochMon (-1) 2 2 (m + 1) * L_ser (h + 1 + m)
            = qX ^ (2 * (m + 1)) * ((1 + qX ^ (2 * (m + 1))) * invQPochMon (-1) 2 2 (m + 1)) *
                L_ser (h + 1 + m) := by ring
        _ = qX ^ (2 * (m + 1)) * invQPochMon (-1) 2 2 m * L_ser (h + 1 + m) := by rw [hstep]
        _ = qX ^ 2 * (qX ^ (2 * m) * invQPochMon (-1) 2 2 m * L_ser (h + 1 + m)) := by rw [hp2]; ring
    rw [hconsF, hconsV]
    have hsum : infSum (fun m =>
          qX ^ (2 * (m + 1)) * invQPochMon (-1) 2 2 (m + 1) * L_ser (h + (m + 1))) +
        infSum (fun m =>
          qX ^ (4 * (m + 1)) * invQPochMon (-1) 2 2 (m + 1) * L_ser (h + (m + 1))) =
        qX ^ 2 * F_ser (h + 1) := by
      rw [← infSum_add, infSum_congr hcombine, ← infSum_mul_left _ hstabF1]
      rfl
    symm
    calc
      (L_ser h + infSum (fun m =>
            qX ^ (2 * (m + 1)) * invQPochMon (-1) 2 2 (m + 1) * L_ser (h + (m + 1)))) +
        (L_ser h + infSum (fun m =>
            qX ^ (4 * (m + 1)) * invQPochMon (-1) 2 2 (m + 1) * L_ser (h + (m + 1)))) -
        2 * L_ser h
          = infSum (fun m =>
              qX ^ (2 * (m + 1)) * invQPochMon (-1) 2 2 (m + 1) * L_ser (h + (m + 1))) +
            infSum (fun m =>
              qX ^ (4 * (m + 1)) * invQPochMon (-1) 2 2 (m + 1) * L_ser (h + (m + 1))) := by ring
      _ = qX ^ 2 * F_ser (h + 1) := hsum
  -- Eliminate `V_ser h`: `(A) - q^{2h+1} (B)`!
  have hp3 : qX ^ (2 * h + 1) * qX ^ 2 = qX ^ (2 * h + 3) := by rw [← pow_add]
  calc
    (1 - qX ^ (2 * h + 1)) * F_ser h + qX ^ (2 * h + 3) * F_ser (h + 1)
        = (1 - qX ^ (2 * h + 1)) * F_ser h + qX ^ (2 * h + 1) * (qX ^ 2 * F_ser (h + 1)) := by
          rw [← hp3]; ring
    _ = (1 - qX ^ (2 * h + 1)) * F_ser h +
          qX ^ (2 * h + 1) * (F_ser h + V_ser h - 2 * L_ser h) := by rw [hB]
    _ = (F_ser h + qX ^ (2 * h + 1) * V_ser h) - 2 * qX ^ (2 * h + 1) * L_ser h := by ring
    _ = (2 * L_ser h - 2 * invD_inf + invD_inf ^ 2) - 2 * qX ^ (2 * h + 1) * L_ser h := by rw [hA]
    _ = 2 * (1 - qX ^ (2 * h + 1)) * L_ser h - 2 * invD_inf + invD_inf ^ 2 := by ring

/-- The three series in equation (6): `R_ser`, `A_ser`, `B_ser`. -/
noncomputable def R_ser : PS :=
  infSum (fun j => PowerSeries.C ((-1 : ℤ) ^ j) * qX ^ (j * (j + 2)) * geom (-1) (2 * j + 1))

noncomputable def A_ser : PS :=
  infSum (fun j => PowerSeries.C ((-1 : ℤ) ^ j) * qX ^ (j * (j + 2)) *
    invQPochMon 1 1 2 j * geom 1 (4 * j + 2))

noncomputable def B_ser : PS :=
  infSum (fun j => PowerSeries.C ((-1 : ℤ) ^ j) * qX ^ (j * (j + 2)) *
    invQPochMon 1 1 2 (j + 1))

lemma sumStable_R_term : SumStable (fun j =>
    PowerSeries.C ((-1 : ℤ) ^ j) * qX ^ (j * (j + 2)) * geom (-1) (2 * j + 1)) := by
  intro j d hdj
  have hlt : d < j * (j + 2) := by nlinarith
  dsimp only; rw [mul_assoc, PowerSeries.coeff_C_mul, coeff_X_pow_mul_zero _ hlt, mul_zero]

lemma sumStable_A_term : SumStable (fun j =>
    PowerSeries.C ((-1 : ℤ) ^ j) * qX ^ (j * (j + 2)) *
      invQPochMon 1 1 2 j * geom 1 (4 * j + 2)) := by
  intro j d hdj
  have hlt : d < j * (j + 2) := by nlinarith
  dsimp only; rw [mul_assoc, mul_assoc, PowerSeries.coeff_C_mul, coeff_X_pow_mul_zero _ hlt, mul_zero]

lemma sumStable_B_term : SumStable (fun j =>
    PowerSeries.C ((-1 : ℤ) ^ j) * qX ^ (j * (j + 2)) *
      invQPochMon 1 1 2 (j + 1)) := by
  intro j d hdj
  have hlt : d < j * (j + 2) := by nlinarith
  dsimp only; rw [mul_assoc, PowerSeries.coeff_C_mul, coeff_X_pow_mul_zero _ hlt, mul_zero]

/-- Exact three-series decomposition (equation (6) of Cahill 2027):
`H2_ser = 4 * G_ser * R_ser - 4 * P_inf * A_ser + (P_inf * invD_inf) * B_ser`. -/
theorem H2_decomposition :
    H2_ser = 4 * G_ser * R_ser - 4 * P_inf * A_ser + (P_inf * invD_inf) * B_ser := by
  let u : ℕ → PS := fun j =>
    PowerSeries.C ((-1 : ℤ) ^ j) * qX ^ (j * (j + 2)) * invQPochMon 1 1 2 j * F_ser j
  have hrel : ∀ j : ℕ, u j - u (j + 1) =
      PowerSeries.C ((-1 : ℤ) ^ j) * qX ^ (j * (j + 2)) * invQPochMon 1 1 2 (j + 1) *
        (2 * (1 - qX ^ (2 * j + 1)) * L_ser j - 2 * invD_inf + invD_inf ^ 2) := by
    intro j
    have hO : (1 - qX ^ (2 * j + 1)) * invQPochMon 1 1 2 (j + 1) = invQPochMon 1 1 2 j := by
      unfold invQPochMon; rw [Finset.prod_range_succ]
      have hidx : 1 + 2 * j = 2 * j + 1 := by ring
      rw [hidx]
      calc
        (1 - qX ^ (2 * j + 1)) *
            ((∏ i ∈ Finset.range j, geom 1 (1 + 2 * i)) * geom 1 (2 * j + 1))
            = ((1 - qX ^ (2 * j + 1)) * geom 1 (2 * j + 1)) *
              ∏ i ∈ Finset.range j, geom 1 (1 + 2 * i) := by ring
        _ = 1 * ∏ i ∈ Finset.range j, geom 1 (1 + 2 * i) := by
              rw [even_one_sub_mul_geom_one _ (by omega)]
        _ = ∏ i ∈ Finset.range j, geom 1 (1 + 2 * i) := one_mul _
    have hpow : qX ^ ((j + 1) * ((j + 1) + 2)) = qX ^ (j * (j + 2)) * qX ^ (2 * j + 3) := by
      rw [← pow_add]; congr 1; ring
    have hsgn : PowerSeries.C ((-1 : ℤ) ^ (j + 1)) = -(PowerSeries.C ((-1 : ℤ) ^ j)) := by
      rw [pow_succ, map_mul, map_neg, map_one]; ring
    have hu_eq : u j - u (j + 1) =
        PowerSeries.C ((-1 : ℤ) ^ j) * qX ^ (j * (j + 2)) * invQPochMon 1 1 2 (j + 1) *
          ((1 - qX ^ (2 * j + 1)) * F_ser j + qX ^ (2 * j + 3) * F_ser (j + 1)) := by
      dsimp only [u]
      rw [hsgn, hpow, ← hO]
      ring
    rw [hu_eq, F_ser_rec j]
  have hlim : ∀ j : ℕ, EqMod j (u (j + 1)) 0 := by
    intro j d hdj
    dsimp only [u]
    have hlt : d < (j + 1) * (j + 1 + 2) := by nlinarith
    rw [mul_assoc, mul_assoc, PowerSeries.coeff_C_mul, coeff_X_pow_mul_zero _ hlt, mul_zero]
    simp
  have htel1 := infSum_telescope hlim
  have hu0 : u 0 = W2_ser := by simp [u, invQPochMon, F_ser_zero]
  have htel : infSum (fun j => u j - u (j + 1)) = u 0 := by
    have hst : SumStable (fun j => u j - u (j + 1)) := by
      intro j d hdj
      dsimp only
      rw [hrel j]
      have hlt : d < j * (j + 2) := by nlinarith
      rw [mul_assoc, mul_assoc, PowerSeries.coeff_C_mul, coeff_X_pow_mul_zero _ hlt, mul_zero]
    rw [infSum_cons hst]
    have h1 : infSum (fun j => u (j + 1) - u (j + 1 + 1)) = u 1 - 0 := htel1
    rw [h1]; ring
  rw [hu0] at htel
  have hW : W2_ser = infSum (fun j =>
      PowerSeries.C ((-1 : ℤ) ^ j) * qX ^ (j * (j + 2)) * invQPochMon 1 1 2 (j + 1) *
        (2 * (1 - qX ^ (2 * j + 1)) * L_ser j - 2 * invD_inf + invD_inf ^ 2)) := by
    rw [← htel, infSum_congr hrel]
  -- Multiply by `P4_inf` term by term!
  have hterm_stab : SumStable (fun j =>
      PowerSeries.C ((-1 : ℤ) ^ j) * qX ^ (j * (j + 2)) * invQPochMon 1 1 2 (j + 1) *
        (2 * (1 - qX ^ (2 * j + 1)) * L_ser j - 2 * invD_inf + invD_inf ^ 2)) := by
    intro j d hdj
    have hlt : d < j * (j + 2) := by nlinarith
    dsimp only; rw [mul_assoc, mul_assoc, PowerSeries.coeff_C_mul, coeff_X_pow_mul_zero _ hlt, mul_zero]
  have hO_inv : ∀ j : ℕ, P4_inf * invQPochMon 1 1 2 j = G_ser * qPochInf (qX * qX ^ (2 * j)) 2 := by
    intro j
    have h1 : PowerSeries.coeff 0 qX = 0 := by simp [qX, PowerSeries.coeff_X]
    have hsplit := qPochInf_split h1 (by omega : 1 ≤ 2) j
    have hmul : qPoch qX 2 j * invQPochMon 1 1 2 j = 1 := by
      have := qPoch_mul_invQPochMon 1 1 2 j (by omega)
      rwa [map_one, one_mul, pow_one] at this
    calc
      P4_inf * invQPochMon 1 1 2 j
          = G_ser * (O_inf * invQPochMon 1 1 2 j) := by rw [← O_inf_mul_G_ser]; ring
      _ = G_ser * ((qPoch qX 2 j * invQPochMon 1 1 2 j) * qPochInf (qX * qX ^ (2 * j)) 2) := by
            unfold O_inf; rw [hsplit]; ring
      _ = G_ser * qPochInf (qX * qX ^ (2 * j)) 2 := by rw [hmul, one_mul]
  have hO_inv_odd : ∀ j : ℕ,
      qPochInf (qX * qX ^ (2 * j)) 2 * invQPochInfMon 1 (2 * j + 1) 2 = 1 := by
    intro j
    have hpow : qX * qX ^ (2 * j) = PowerSeries.C (1 : ℤ) * qX ^ (2 * j + 1) := by
      rw [map_one, one_mul, pow_succ']
    rw [hpow]
    exact qPochInf_mul_invQPochInfMon 1 (by omega) (by omega)
  have hP4_cancel : ∀ j : ℕ,
      P4_inf * (invQPochMon 1 1 2 (j + 1) *
        (2 * (1 - qX ^ (2 * j + 1)) * L_ser j - 2 * invD_inf + invD_inf ^ 2)) =
      4 * G_ser * geom (-1) (2 * j + 1) -
      4 * P_inf * (invQPochMon 1 1 2 j * geom 1 (4 * j + 2)) +
      (P_inf * invD_inf) * invQPochMon 1 1 2 (j + 1) := by
    intro j
    have hO_step : (1 - qX ^ (2 * j + 1)) * invQPochMon 1 1 2 (j + 1) = invQPochMon 1 1 2 j := by
      unfold invQPochMon; rw [Finset.prod_range_succ]
      have hidx : 1 + 2 * j = 2 * j + 1 := by ring
      rw [hidx]
      calc
        (1 - qX ^ (2 * j + 1)) *
            ((∏ i ∈ Finset.range j, geom 1 (1 + 2 * i)) * geom 1 (2 * j + 1))
            = ((1 - qX ^ (2 * j + 1)) * geom 1 (2 * j + 1)) *
              ∏ i ∈ Finset.range j, geom 1 (1 + 2 * i) := by ring
        _ = 1 * ∏ i ∈ Finset.range j, geom 1 (1 + 2 * i) := by
              rw [even_one_sub_mul_geom_one _ (by omega)]
        _ = ∏ i ∈ Finset.range j, geom 1 (1 + 2 * i) := one_mul _
    have h4j : (1 - qX ^ (2 * j + 1)) * (1 + qX ^ (2 * j + 1)) = 1 - qX ^ (4 * j + 2) := by
      have : qX ^ (2 * j + 1) * qX ^ (2 * j + 1) = qX ^ (4 * j + 2) := by
        rw [← pow_add]; congr 1; ring
      calc
        (1 - qX ^ (2 * j + 1)) * (1 + qX ^ (2 * j + 1))
            = 1 - qX ^ (2 * j + 1) * qX ^ (2 * j + 1) := by ring
        _ = 1 - qX ^ (4 * j + 2) := by rw [this]
    have hgeom_eq : geom (-1) (2 * j + 1) = (1 - qX ^ (2 * j + 1)) * geom 1 (4 * j + 2) := by
      apply mul_left_cancel_unit (u := 1 + qX ^ (2 * j + 1))
      · simp [qX]
      · rw [even_one_add_mul_geom_neg _ (by omega)]
        symm
        calc
          (1 + qX ^ (2 * j + 1)) * ((1 - qX ^ (2 * j + 1)) * geom 1 (4 * j + 2))
              = ((1 - qX ^ (2 * j + 1)) * (1 + qX ^ (2 * j + 1))) * geom 1 (4 * j + 2) := by ring
          _ = (1 - qX ^ (4 * j + 2)) * geom 1 (4 * j + 2) := by rw [h4j]
          _ = 1 := even_one_sub_mul_geom_one _ (by omega)
    have ht1 : P4_inf * (invQPochMon 1 1 2 j * geom (-1) (2 * j + 1) *
          invQPochInfMon 1 (2 * j + 1) 2) = G_ser * geom (-1) (2 * j + 1) := by
      calc
        P4_inf * (invQPochMon 1 1 2 j * geom (-1) (2 * j + 1) * invQPochInfMon 1 (2 * j + 1) 2)
            = (P4_inf * invQPochMon 1 1 2 j) * invQPochInfMon 1 (2 * j + 1) 2 *
                geom (-1) (2 * j + 1) := by ring
        _ = G_ser * (qPochInf (qX * qX ^ (2 * j)) 2 * invQPochInfMon 1 (2 * j + 1) 2) *
                geom (-1) (2 * j + 1) := by rw [hO_inv j]; ring
        _ = G_ser * geom (-1) (2 * j + 1) := by rw [hO_inv_odd j, mul_one]
    have ht2 : invQPochMon 1 1 2 j * geom (-1) (2 * j + 1) + invQPochMon 1 1 2 (j + 1) =
        2 * (invQPochMon 1 1 2 j * geom 1 (4 * j + 2)) := by
      unfold invQPochMon; rw [Finset.prod_range_succ]
      have hidx : 1 + 2 * j = 2 * j + 1 := by ring
      rw [hidx]
      have hsum_g : geom (-1) (2 * j + 1) + geom 1 (2 * j + 1) = 2 * geom 1 (4 * j + 2) := by
        apply mul_left_cancel_unit (u := 1 - qX ^ (4 * j + 2))
        · simp [qX]
        · rw [← h4j]
          calc
            (1 - qX ^ (2 * j + 1)) * (1 + qX ^ (2 * j + 1)) *
                (geom (-1) (2 * j + 1) + geom 1 (2 * j + 1))
                = (1 - qX ^ (2 * j + 1)) * ((1 + qX ^ (2 * j + 1)) * geom (-1) (2 * j + 1)) +
                  (1 + qX ^ (2 * j + 1)) * ((1 - qX ^ (2 * j + 1)) * geom 1 (2 * j + 1)) := by ring
            _ = (1 - qX ^ (2 * j + 1)) * 1 + (1 + qX ^ (2 * j + 1)) * 1 := by
                  rw [even_one_add_mul_geom_neg _ (by omega), even_one_sub_mul_geom_one _ (by omega)]
            _ = 2 := by ring
            _ = 2 * ((1 - qX ^ (4 * j + 2)) * geom 1 (4 * j + 2)) := by
                  rw [even_one_sub_mul_geom_one _ (by omega), mul_one]
            _ = (1 - qX ^ (2 * j + 1)) * (1 + qX ^ (2 * j + 1)) * (2 * geom 1 (4 * j + 2)) := by
                  rw [h4j]; ring
      calc
        (∏ i ∈ Finset.range j, geom 1 (1 + 2 * i)) * geom (-1) (2 * j + 1) +
          (∏ i ∈ Finset.range j, geom 1 (1 + 2 * i)) * geom 1 (2 * j + 1)
            = (∏ i ∈ Finset.range j, geom 1 (1 + 2 * i)) *
                (geom (-1) (2 * j + 1) + geom 1 (2 * j + 1)) := by ring
        _ = (∏ i ∈ Finset.range j, geom 1 (1 + 2 * i)) * (2 * geom 1 (4 * j + 2)) := by rw [hsum_g]
        _ = 2 * ((∏ i ∈ Finset.range j, geom 1 (1 + 2 * i)) * geom 1 (4 * j + 2)) := by ring
    rw [L_ser_collapse j]
    calc
      P4_inf * (invQPochMon 1 1 2 (j + 1) *
          (2 * (1 - qX ^ (2 * j + 1)) *
            (geom (-1) (2 * j + 1) * (2 * invQPochInfMon 1 (2 * j + 1) 2 - invD_inf)) -
            2 * invD_inf + invD_inf ^ 2))
          = 4 * (P4_inf * ((((1 - qX ^ (2 * j + 1)) * invQPochMon 1 1 2 (j + 1)) *
                geom (-1) (2 * j + 1)) * invQPochInfMon 1 (2 * j + 1) 2)) -
            2 * (P4_inf * invD_inf) *
              (((1 - qX ^ (2 * j + 1)) * invQPochMon 1 1 2 (j + 1)) * geom (-1) (2 * j + 1) +
                invQPochMon 1 1 2 (j + 1)) +
            (P4_inf * invD_inf) * invD_inf * invQPochMon 1 1 2 (j + 1) := by ring
      _ = 4 * (P4_inf * (invQPochMon 1 1 2 j * geom (-1) (2 * j + 1) *
              invQPochInfMon 1 (2 * j + 1) 2)) -
            2 * P_inf * (invQPochMon 1 1 2 j * geom (-1) (2 * j + 1) +
              invQPochMon 1 1 2 (j + 1)) +
            (P_inf * invD_inf) * invQPochMon 1 1 2 (j + 1) := by
              rw [hO_step, even_P4_inf_mul_invD_inf]
      _ = 4 * (G_ser * geom (-1) (2 * j + 1)) -
            2 * P_inf * (2 * (invQPochMon 1 1 2 j * geom 1 (4 * j + 2))) +
            (P_inf * invD_inf) * invQPochMon 1 1 2 (j + 1) := by rw [ht1, ht2]
      _ = 4 * G_ser * geom (-1) (2 * j + 1) -
            4 * P_inf * (invQPochMon 1 1 2 j * geom 1 (4 * j + 2)) +
            (P_inf * invD_inf) * invQPochMon 1 1 2 (j + 1) := by ring
  unfold H2_ser
  rw [hW, infSum_mul_left P4_inf hterm_stab]
  have hrew : ∀ j : ℕ,
      P4_inf * (PowerSeries.C ((-1 : ℤ) ^ j) * qX ^ (j * (j + 2)) * invQPochMon 1 1 2 (j + 1) *
        (2 * (1 - qX ^ (2 * j + 1)) * L_ser j - 2 * invD_inf + invD_inf ^ 2)) =
      (4 * G_ser) * (PowerSeries.C ((-1 : ℤ) ^ j) * qX ^ (j * (j + 2)) * geom (-1) (2 * j + 1)) -
      (4 * P_inf) * (PowerSeries.C ((-1 : ℤ) ^ j) * qX ^ (j * (j + 2)) *
        invQPochMon 1 1 2 j * geom 1 (4 * j + 2)) +
      (P_inf * invD_inf) * (PowerSeries.C ((-1 : ℤ) ^ j) * qX ^ (j * (j + 2)) *
        invQPochMon 1 1 2 (j + 1)) := by
    intro j
    calc
      P4_inf * (PowerSeries.C ((-1 : ℤ) ^ j) * qX ^ (j * (j + 2)) * invQPochMon 1 1 2 (j + 1) *
          (2 * (1 - qX ^ (2 * j + 1)) * L_ser j - 2 * invD_inf + invD_inf ^ 2))
          = PowerSeries.C ((-1 : ℤ) ^ j) * qX ^ (j * (j + 2)) *
              (P4_inf * (invQPochMon 1 1 2 (j + 1) *
                (2 * (1 - qX ^ (2 * j + 1)) * L_ser j - 2 * invD_inf + invD_inf ^ 2))) := by ring
      _ = PowerSeries.C ((-1 : ℤ) ^ j) * qX ^ (j * (j + 2)) *
            (4 * G_ser * geom (-1) (2 * j + 1) -
              4 * P_inf * (invQPochMon 1 1 2 j * geom 1 (4 * j + 2)) +
              (P_inf * invD_inf) * invQPochMon 1 1 2 (j + 1)) := by rw [hP4_cancel j]
      _ = _ := by ring
  rw [infSum_congr hrew, infSum_add, infSum_sub,
    ← infSum_mul_left _ sumStable_R_term,
    ← infSum_mul_left _ sumStable_A_term,
    ← infSum_mul_left _ sumStable_B_term]
  rfl

/-- Denominator-free form of `H2_decomposition` for the finite kernel certificate. -/
theorem D_mul_H2_decomposition :
    D_inf * H2_ser = 4 * D_inf * G_ser * R_ser - 4 * P4_inf * A_ser + P_inf * B_ser := by
  rw [H2_decomposition]
  calc
    D_inf * (4 * G_ser * R_ser - 4 * P_inf * A_ser + P_inf * invD_inf * B_ser)
        = 4 * D_inf * G_ser * R_ser - 4 * (P_inf * D_inf) * A_ser +
          P_inf * (D_inf * invD_inf) * B_ser := by ring
    _ = 4 * D_inf * G_ser * R_ser - 4 * P4_inf * A_ser + P_inf * B_ser := by
          rw [P_inf_mul_D_inf, D_inf_mul_invD_inf, mul_one]

/-- Factorization `P_inf = qPochInf (qX ^ 2) 4 * P4_inf` via even/odd index split. -/
lemma P_inf_eq_ev_odd : P_inf = qPochInf (qX ^ 2) 4 * P4_inf := by
  have h2 : PowerSeries.coeff 0 (qX ^ 2) = 0 := by simp [qX, PowerSeries.coeff_X_pow]
  have hst := prodStable_qPoch h2 (by omega : 1 ≤ 2)
  have hev : (fun i => 1 - qX ^ 2 * qX ^ (2 * (2 * i))) =
      (fun i => 1 - qX ^ 2 * qX ^ (4 * i)) := by
    funext i; congr 3; ring
  have hodd : (fun i => 1 - qX ^ 2 * qX ^ (2 * (2 * i + 1))) =
      (fun i => 1 - qX ^ 4 * qX ^ (4 * i)) := by
    funext i; rw [← pow_add, ← pow_add]; congr 2; ring
  change infProd (fun j => 1 - qX ^ 2 * qX ^ (2 * j)) =
    infProd (fun i => 1 - qX ^ 2 * qX ^ (4 * i)) *
    infProd (fun i => 1 - qX ^ 4 * qX ^ (4 * i))
  rw [infProd_even_odd hst, hev, hodd]

/-- Difference of squares `qPoch (qX ^ 2) 4 m = qPoch qX 2 m * qPoch (-qX) 2 m`. -/
lemma qPoch_sq_eq_mul_neg (m : ℕ) :
    qPoch (qX ^ 2) 4 m = qPoch qX 2 m * qPoch (-qX) 2 m := by
  unfold qPoch; rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl; intro i _
  have hp : (qX * qX ^ (2 * i)) * (qX * qX ^ (2 * i)) = qX ^ 2 * qX ^ (4 * i) := by
    rw [← pow_succ', ← pow_add, ← pow_add]; congr 1; ring
  calc
    1 - qX ^ 2 * qX ^ (4 * i)
        = 1 - (qX * qX ^ (2 * i)) * (qX * qX ^ (2 * i)) := by rw [hp]
    _ = (1 - qX * qX ^ (2 * i)) * (1 - -qX * qX ^ (2 * i)) := by ring

/-- Exact product cancellation identity for `P_inf * A_ser` (Section 3.1 of Cahill 2027). -/
lemma P_inf_A_term_cancel (j : ℕ) :
    P_inf * (invQPochMon 1 1 2 j * geom 1 (4 * j + 2)) =
      P4_inf * qPoch (-qX) 2 j * qPochInf (qX ^ (4 * j + 6)) 4 := by
  have h2 : PowerSeries.coeff 0 (qX ^ 2) = 0 := by simp [qX, PowerSeries.coeff_X_pow]
  have hP_split : P_inf = qPoch (qX ^ 2) 4 j * (1 - qX ^ (4 * j + 2)) *
      qPochInf (qX ^ (4 * j + 6)) 4 * P4_inf := by
    rw [P_inf_eq_ev_odd, qPochInf_split h2 (by omega : 1 ≤ 4) (j + 1)]
    have hprod : qPoch (qX ^ 2) 4 (j + 1) = qPoch (qX ^ 2) 4 j * (1 - qX ^ (4 * j + 2)) := by
      unfold qPoch; rw [Finset.prod_range_succ, ← pow_add, add_comm]
    have htail : qX ^ 2 * qX ^ (4 * (j + 1)) = qX ^ (4 * j + 6) := by
      rw [← pow_add]; congr 1; ring
    rw [hprod, htail]

  have hmul_O : qPoch qX 2 j * invQPochMon 1 1 2 j = 1 := by
    have := qPoch_mul_invQPochMon 1 1 2 j (by omega)
    rwa [map_one, one_mul, pow_one] at this
  rw [hP_split, qPoch_sq_eq_mul_neg j]
  calc
    qPoch qX 2 j * qPoch (-qX) 2 j * (1 - qX ^ (4 * j + 2)) *
        qPochInf (qX ^ (4 * j + 6)) 4 * P4_inf *
        (invQPochMon 1 1 2 j * geom 1 (4 * j + 2))
        = (qPoch qX 2 j * invQPochMon 1 1 2 j) *
          ((1 - qX ^ (4 * j + 2)) * geom 1 (4 * j + 2)) *
          (P4_inf * qPoch (-qX) 2 j * qPochInf (qX ^ (4 * j + 6)) 4) := by ring
    _ = 1 * 1 * (P4_inf * qPoch (-qX) 2 j * qPochInf (qX ^ (4 * j + 6)) 4) := by
          rw [hmul_O, even_one_sub_mul_geom_one _ (by omega)]
    _ = P4_inf * qPoch (-qX) 2 j * qPochInf (qX ^ (4 * j + 6)) 4 := by ring

/-- Exact product cancellation identity for `(P_inf / D_inf) * B_ser` (Section 3.1 of Cahill 2027). -/
lemma P_inf_div_D_B_term_cancel (j : ℕ) :
    P_inf * invD_inf * invQPochMon 1 1 2 (j + 1) =
      P_inf * qPoch (-qX) 2 (j + 1) * qPochInf (qX ^ (4 * j + 6)) 4 := by
  have h2 : PowerSeries.coeff 0 (qX ^ 2) = 0 := by simp [qX, PowerSeries.coeff_X_pow]
  have hsplit : qPochInf (qX ^ 2) 4 = qPoch (qX ^ 2) 4 (j + 1) * qPochInf (qX ^ (4 * j + 6)) 4 := by
    rw [qPochInf_split h2 (by omega : 1 ≤ 4) (j + 1)]
    congr 2; rw [← pow_add]; congr 1; ring
  have hmul_O : qPoch qX 2 (j + 1) * invQPochMon 1 1 2 (j + 1) = 1 := by
    have := qPoch_mul_invQPochMon 1 1 2 (j + 1) (by omega)
    rwa [map_one, one_mul, pow_one] at this
  have hP_invD : P_inf * invD_inf = qPochInf (qX ^ 2) 4 * P_inf := by
    calc
      P_inf * invD_inf = qPochInf (qX ^ 2) 4 * (P4_inf * invD_inf) := by rw [P_inf_eq_ev_odd]; ring
      _ = qPochInf (qX ^ 2) 4 * P_inf := by rw [even_P4_inf_mul_invD_inf]
  rw [hP_invD, hsplit, qPoch_sq_eq_mul_neg (j + 1)]
  calc
    qPoch qX 2 (j + 1) * qPoch (-qX) 2 (j + 1) * qPochInf (qX ^ (4 * j + 6)) 4 *
        P_inf * invQPochMon 1 1 2 (j + 1)
        = (qPoch qX 2 (j + 1) * invQPochMon 1 1 2 (j + 1)) *
          (P_inf * qPoch (-qX) 2 (j + 1) * qPochInf (qX ^ (4 * j + 6)) 4) := by ring
    _ = P_inf * qPoch (-qX) 2 (j + 1) * qPochInf (qX ^ (4 * j + 6)) 4 := by rw [hmul_O, one_mul]

/-- Cancelled form of `P_inf * A_ser` and `(P_inf * invD_inf) * B_ser`. -/
lemma P_inf_mul_A_ser_eq :
    P_inf * A_ser = infSum (fun j => PowerSeries.C ((-1 : ℤ) ^ j) * qX ^ (j * (j + 2)) *
      (P4_inf * qPoch (-qX) 2 j * qPochInf (qX ^ (4 * j + 6)) 4)) := by
  unfold A_ser
  rw [infSum_mul_left _ sumStable_A_term]
  apply infSum_congr; intro j
  rw [← P_inf_A_term_cancel j]; ring

lemma P_inf_div_D_mul_B_ser_eq :
    P_inf * invD_inf * B_ser = infSum (fun j => PowerSeries.C ((-1 : ℤ) ^ j) * qX ^ (j * (j + 2)) *
      (P_inf * qPoch (-qX) 2 (j + 1) * qPochInf (qX ^ (4 * j + 6)) 4)) := by
  unfold B_ser
  rw [infSum_mul_left _ sumStable_B_term]
  apply infSum_congr; intro j
  rw [← P_inf_div_D_B_term_cancel j]; ring

end Tripod

import Mathlib.Data.ZMod.Basic
import Tripod.EvenDecomp
import Tripod.EvenCert

open scoped BigOperators

namespace Tripod

-- Basic arithmetic bridges from Nat bitwise ops to ZMod (2 ^ (Bb * Nfin))
private def Mfin : ℕ := 2 ^ (Bb * Nfin)
private lemma Mfin_eq_pow : Mfin = 2 ^ (Bb * Nfin) := rfl

private abbrev baseBM (M : ℕ) : ZMod M := ((2 ^ Bb : ℕ) : ZMod M)
private noncomputable def packPolyM (M : ℕ) (f : PS) : ZMod M :=
  ∑ i ∈ Finset.range Nfin, (PowerSeries.coeff (R := ℤ) i f : ZMod M) * baseBM M ^ i


private lemma maskB_add_one : maskB + 1 = Mfin := by
  unfold maskB Mfin
  rw [Nat.shiftLeft_eq, one_mul]
  have hp : 1 ≤ 2 ^ (Bb * Nfin) := Nat.one_le_two_pow
  omega

private lemma and_maskB_eq_mod (x : ℕ) : x &&& maskB = x % Mfin := by
  unfold maskB Mfin
  rw [Nat.shiftLeft_eq, one_mul, Nat.and_two_pow_sub_one_eq_mod]

private lemma cast_addB {M : ℕ} (hM : M = Mfin) (x y : ℕ) : ((addB x y : ℕ) : ZMod M) = (x : ZMod M) + (y : ZMod M) := by
  unfold addB
  rw [and_maskB_eq_mod, ← hM, ZMod.natCast_mod, Nat.cast_add]

private lemma cast_mulB {M : ℕ} (hM : M = Mfin) (x y : ℕ) : ((mulB x y : ℕ) : ZMod M) = (x : ZMod M) * (y : ZMod M) := by
  unfold mulB
  rw [and_maskB_eq_mod, ← hM, ZMod.natCast_mod, Nat.cast_mul]

private lemma cast_negB_le {M : ℕ} (hM : M = Mfin) {x : ℕ} (hx : x ≤ Mfin) : ((negB x : ℕ) : ZMod M) = -(x : ZMod M) := by
  unfold negB
  rw [and_maskB_eq_mod, ← hM, ZMod.natCast_mod, maskB_add_one, ← hM, Nat.cast_sub (hM ▸ hx), ZMod.natCast_self, zero_sub]

private lemma cast_subB_le {M : ℕ} (hM : M = Mfin) {x y : ℕ} (hy : y ≤ Mfin) : ((subB x y : ℕ) : ZMod M) = (x : ZMod M) - (y : ZMod M) := by
  unfold subB
  rw [and_maskB_eq_mod, ← hM, ZMod.natCast_mod, maskB_add_one, ← hM]
  have hle : y ≤ M + x := le_trans (hM ▸ hy) (Nat.le_add_right _ _)
  rw [Nat.cast_sub hle, Nat.cast_add, ZMod.natCast_self, zero_add]

private lemma addB_lt (x y : ℕ) : addB x y < Mfin := by
  rw [addB, and_maskB_eq_mod]; exact Nat.mod_lt _ (pow_pos (by omega) _)

private lemma mulB_lt (x y : ℕ) : mulB x y < Mfin := by
  rw [mulB, and_maskB_eq_mod]; exact Nat.mod_lt _ (pow_pos (by omega) _)

private lemma shlB_lt (x k : ℕ) : shlB x k < Mfin := by
  rw [shlB, and_maskB_eq_mod]; exact Nat.mod_lt _ (pow_pos (by omega) _)

private lemma cast_shlB {M : ℕ} (hM : M = Mfin) (x k : ℕ) : ((shlB x k : ℕ) : ZMod M) = (x : ZMod M) * baseBM M ^ k := by
  unfold shlB
  rw [and_maskB_eq_mod, ← hM, ZMod.natCast_mod, Nat.shiftLeft_eq, Nat.cast_mul, Nat.cast_pow]
  congr 1
  unfold baseBM
  push_cast; rw [← pow_mul, mul_comm]

private lemma geom_div_mul (B N c : ℕ) (hB : 1 < B) :
    ((B ^ N - 1) / (B - 1)) * c = ∑ i ∈ Finset.range N, c * B ^ i := by
  have hgeom : (B - 1) * ∑ i ∈ Finset.range N, B ^ i = B ^ N - 1 := by
    induction N with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      have h1 : 1 ≤ B ^ n := Nat.one_le_pow _ _ (by omega)
      have h2 : 1 ≤ B := by omega
      have h3 : 1 ≤ B ^ (n + 1) := Nat.one_le_pow _ _ (by omega)
      zify [h1, h2, h3]
      rw [pow_succ]; ring
  rw [← hgeom, Nat.mul_div_cancel_left _ (by omega : 0 < B - 1), Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

private lemma repB_eq (c : ℕ) : repB c = ∑ i ∈ Finset.range Nfin, c * (2 ^ Bb) ^ i := by
  unfold repB maskB
  have h1 : 1 <<< (Bb * Nfin) = (2 ^ Bb) ^ Nfin := by rw [Nat.shiftLeft_eq, one_mul, pow_mul]
  have h2 : 1 <<< Bb = 2 ^ Bb := by rw [Nat.shiftLeft_eq, one_mul]
  have hB : 1 < 2 ^ Bb := Nat.one_lt_pow (by decide : Bb ≠ 0) (by decide : 1 < 2)
  rw [h1, h2]
  exact geom_div_mul (2 ^ Bb) Nfin c hB

private lemma cast_onesB {M : ℕ} : (onesB : ZMod M) = ∑ i ∈ Finset.range Nfin, baseBM M ^ i := by
  unfold onesB; rw [repB_eq]; push_cast; simp

private lemma onesB_le_Mfin : onesB ≤ Mfin := by
  unfold onesB repB maskB
  have hdiv : ((1 <<< (Bb * Nfin)) - 1) / ((1 <<< Bb) - 1) ≤ (1 <<< (Bb * Nfin)) - 1 := Nat.div_le_self _ _
  rw [mul_one]
  exact le_trans hdiv (by have := maskB_add_one; unfold maskB at this; omega)

-- Slot extraction and bitwise upper-bound verification
private def slotB (x i : ℕ) : ℕ := (x / (2 ^ Bb) ^ i) % 2 ^ Bb

private lemma testBit_sum_digits (c : ℕ) (hc : c < 2 ^ Bb) (i j : ℕ) (hi : i < Nfin) (hj : j < Bb) :
    Nat.testBit (∑ k ∈ Finset.range Nfin, c * (2 ^ Bb) ^ k) (i * Bb + j) = Nat.testBit c j := by
  have haux : ∀ M : ℕ, i < M →
      Nat.testBit (∑ k ∈ Finset.range M, c * (2 ^ Bb) ^ k) (i * Bb + j) = Nat.testBit c j := by
    intro M
    induction M generalizing i with
    | zero => intro h; omega
    | succ m ih =>
      intro hiM
      rw [Finset.sum_range_succ']
      have hshift : ∑ k ∈ Finset.range m, c * (2 ^ Bb) ^ (k + 1) =
          (∑ k ∈ Finset.range m, c * (2 ^ Bb) ^ k) * 2 ^ Bb := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [pow_succ]; ring
      rw [hshift, pow_zero, mul_one, add_comm]
      cases i with
      | zero =>
        simp only [zero_mul, zero_add]
        rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
        have hBsplit : 2 ^ Bb = 2 ^ j * 2 ^ (Bb - j) := by
          rw [← pow_add, show j + (Bb - j) = Bb by omega]
        set S := ∑ k ∈ Finset.range m, c * (2 ^ Bb) ^ k
        have hdiv : (c + S * 2 ^ Bb) / 2 ^ j = c / 2 ^ j + S * 2 ^ (Bb - j) := by
          rw [hBsplit, show S * (2 ^ j * 2 ^ (Bb - j)) = (S * 2 ^ (Bb - j)) * 2 ^ j by ring, Nat.add_mul_div_right _ _ (pow_pos (by omega) _)]
        rw [hdiv]
        rcases dvd_pow_self 2 (show Bb - j ≠ 0 by omega) with ⟨q, hq⟩
        rw [hq, show S * (2 * q) = 2 * (S * q) by ring, Nat.add_mul_mod_self_left]
      | succ i' =>
        rw [Nat.testBit_eq_decide_div_mod_eq]
        set S := ∑ k ∈ Finset.range m, c * (2 ^ Bb) ^ k
        have hdiv : (c + S * 2 ^ Bb) / 2 ^ ((i' + 1) * Bb + j) = S / 2 ^ (i' * Bb + j) := by
          rw [show (i' + 1) * Bb + j = Bb + (i' * Bb + j) by ring, pow_add,
            ← Nat.div_div_eq_div_mul, Nat.add_mul_div_right _ _ (pow_pos (by omega) _),
            Nat.div_eq_of_lt hc, zero_add]
        rw [hdiv, ← Nat.testBit_eq_decide_div_mod_eq]
        exact ih i' (by omega) (by omega)
  exact haux Nfin hi

private lemma slotB_lt_of_and_repB_zero {x K : ℕ} (hK : K ≤ Bb)
    (hand : x &&& repB ((1 <<< Bb) - (1 <<< K)) = 0) :
    ∀ i < Nfin, slotB x i < 2 ^ K := by
  intro i hi
  set c : ℕ := (1 <<< Bb) - (1 <<< K)
  have hc_lt : c < 2 ^ Bb := by
    dsimp only [c]; rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, one_mul, one_mul]
    have h1 : 1 ≤ 2 ^ K := Nat.one_le_two_pow
    have h2 : 2 ^ K ≤ 2 ^ Bb := Nat.pow_le_pow_right (by omega) hK
    omega
  have hc_bit : ∀ j, K ≤ j → j < Bb → Nat.testBit c j = true := by
    intro j hjK hjB
    dsimp only [c]; rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, one_mul, one_mul]
    rw [Nat.testBit_eq_decide_div_mod_eq]
    have hdiv_eq : (2 ^ Bb - 2 ^ K) / 2 ^ j = 2 ^ (Bb - j) - 1 := by
      have hBsplit : 2 ^ Bb = 2 ^ j * 2 ^ (Bb - j) := by
        rw [← pow_add, show j + (Bb - j) = Bb by omega]
      have hKsplit : 2 ^ K ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) hjK
      have hle_sum : 2 ^ j * (2 ^ (Bb - j) - 1) ≤ 2 ^ Bb - 2 ^ K := by
        rw [Nat.mul_sub_left_distrib, mul_one, ← hBsplit]; omega
      have hlt_sum : 2 ^ Bb - 2 ^ K < 2 ^ j * (2 ^ (Bb - j) - 1) + 2 ^ j := by
        rw [Nat.mul_sub_left_distrib, mul_one, ← hBsplit]
        have : 2 ^ j ≤ 2 ^ Bb := Nat.pow_le_pow_right (by omega) (by omega)
        have : 0 < 2 ^ K := pow_pos (by omega) _
        omega
      exact Nat.div_eq_of_lt_le (by linarith) (by linarith)
    rw [hdiv_eq]
    rcases dvd_pow_self 2 (show Bb - j ≠ 0 by omega) with ⟨q, hq⟩
    have hqpos : 1 ≤ q := by
      have : 2 ≤ 2 ^ (Bb - j) :=
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (Bb - j) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    rw [hq]; simp [show (2 * q - 1) % 2 = 1 by omega]
  have hzero_div : slotB x i / 2 ^ K = 0 := by
    apply Nat.eq_of_testBit_eq
    intro t
    rw [Nat.zero_testBit, Nat.testBit_div_two_pow]
    by_cases ht : t + K < Bb
    · have hbit_x : Nat.testBit x (i * Bb + (t + K)) = false := by
        have h0 : Nat.testBit (x &&& repB c) (i * Bb + (t + K)) = false := by
          rw [hand, Nat.zero_testBit]
        rw [Nat.testBit_and, repB_eq, testBit_sum_digits c hc_lt i (t + K) hi ht,
          hc_bit (t + K) (by omega) ht, Bool.and_true] at h0
        exact h0
      unfold slotB
      simp only [Nat.testBit_mod_two_pow, ht, decide_true, Bool.true_and, Nat.testBit_div_two_pow,
        show (2 ^ Bb) ^ i = 2 ^ (i * Bb) by rw [← pow_mul, mul_comm]]
      rw [show t + K + i * Bb = i * Bb + (t + K) by ring]; exact hbit_x
    · unfold slotB
      simp [Nat.testBit_mod_two_pow, ht]
  exact Nat.lt_of_div_eq_zero (pow_pos (by omega) _) hzero_div

private lemma eq_sum_slotB {x : ℕ} (hx : x < Mfin) :
    x = ∑ i ∈ Finset.range Nfin, slotB x i * (2 ^ Bb) ^ i := by
  have haux : ∀ M y : ℕ, y < (2 ^ Bb) ^ M →
      y = ∑ i ∈ Finset.range M, ((y / (2 ^ Bb) ^ i) % 2 ^ Bb) * (2 ^ Bb) ^ i := by
    intro M
    induction M with
    | zero =>
      intro y hy; simp only [pow_zero] at hy; simp [show y = 0 by omega]
    | succ m ih =>
      intro y hy
      have hdiv_lt : y / 2 ^ Bb < (2 ^ Bb) ^ m := by
        rw [pow_succ'] at hy; exact Nat.div_lt_of_lt_mul hy
      have hrec := ih (y / 2 ^ Bb) hdiv_lt
      rw [Finset.sum_range_succ']
      have hshift : ∑ i ∈ Finset.range m, (y / (2 ^ Bb) ^ (i + 1) % 2 ^ Bb) * (2 ^ Bb) ^ (i + 1) =
          2 ^ Bb * ∑ i ∈ Finset.range m, ((y / 2 ^ Bb) / (2 ^ Bb) ^ i % 2 ^ Bb) * (2 ^ Bb) ^ i := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [pow_succ', ← Nat.div_div_eq_div_mul]; ring
      rw [hshift, ← hrec, pow_zero, Nat.div_one, mul_one, add_comm]
      exact (Nat.mod_add_div y (2 ^ Bb)).symm
  rw [show Mfin = (2 ^ Bb) ^ Nfin by unfold Mfin; rw [← pow_mul]] at hx
  exact haux Nfin x hx

-- Kronecker packing ring homomorphism `PS → ZMod (2 ^ (Bb * Nfin))`
-- packPolyM defined above

section ModM
variable {M : ℕ}

private lemma packPoly_zero : packPolyM M 0 = 0 := by unfold packPolyM; simp

private lemma packPoly_one : packPolyM M 1 = 1 := by
  unfold packPolyM
  rw [Finset.sum_eq_single 0]
  · simp [PowerSeries.coeff_one]
  · intro i _ hi; simp [PowerSeries.coeff_one, hi]
  · intro h; exact absurd (Finset.mem_range.mpr (by decide : 0 < Nfin)) h

private lemma packPoly_C (c : ℤ) : packPolyM M (PowerSeries.C c) = (c : ZMod M) := by
  unfold packPolyM
  rw [Finset.sum_eq_single 0]
  · simp
  · intro i _ hi; rw [PowerSeries.coeff_C, ite_eq_right hi]; simp
  · intro h; exact absurd (Finset.mem_range.mpr (by decide : 0 < Nfin)) h

private lemma packPoly_X_pow (k : ℕ) :
    packPolyM M (qX ^ k) = if k < Nfin then baseBM M ^ k else 0 := by
  unfold packPolyM
  split_ifs with hk
  · rw [Finset.sum_eq_single k]
    · simp [qX, PowerSeries.coeff_X_pow]
    · intro i _ hi; simp [qX, PowerSeries.coeff_X_pow, hi]
    · intro h; exact absurd (Finset.mem_range.mpr hk) h
  · refine Finset.sum_eq_zero fun i hi => ?_
    rw [Finset.mem_range] at hi
    simp [qX, PowerSeries.coeff_X_pow, show i ≠ k by omega]

private lemma packPoly_add (f g : PS) : packPolyM M (f + g) = packPolyM M f + packPolyM M g := by
  unfold packPolyM
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_add, Int.cast_add, add_mul]

private lemma packPoly_neg (f : PS) : packPolyM M (-f) = -packPolyM M f := by
  unfold packPolyM
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_neg, Int.cast_neg, neg_mul]

private lemma packPoly_sub (f g : PS) : packPolyM M (f - g) = packPolyM M f - packPolyM M g := by
  rw [sub_eq_add_neg, packPoly_add, packPoly_neg, sub_eq_add_neg]

private lemma packPoly_sum {ι : Type*} (s : Finset ι) (f : ι → PS) :
    packPolyM M (∑ a ∈ s, f a) = ∑ a ∈ s, packPolyM M (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [packPoly_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, packPoly_add, ih, Finset.sum_insert ha]

private lemma baseB_pow_eq_zero_of_ge {M : ℕ} (hM : M = Mfin) {k : ℕ} (hk : Nfin ≤ k) : baseBM M ^ k = 0 := by
  unfold baseBM
  rw [← Nat.cast_pow, ← pow_mul]
  have hdvd : M ∣ 2 ^ (Bb * k) := hM ▸ Nat.pow_dvd_pow 2 (Nat.mul_le_mul_left Bb hk)
  exact (ZMod.natCast_eq_zero_iff _ _).mpr hdvd

private lemma packPoly_mul (hM : M = Mfin) (f g : PS) : packPolyM M (f * g) = packPolyM M f * packPolyM M g := by
  have hzero : ∀ k : ℕ, Nfin ≤ k → baseBM M ^ k = 0 := fun k hk => baseB_pow_eq_zero_of_ge hM hk
  unfold packPolyM
  generalize Nfin = N at hzero ⊢
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  have hrhs : ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
      (PowerSeries.coeff (R := ℤ) i f : ZMod M) * baseBM M ^ i *
        ((PowerSeries.coeff (R := ℤ) j g : ZMod M) * baseBM M ^ j) =
      ∑ p ∈ Finset.range N ×ˢ Finset.range N,
        ((PowerSeries.coeff (R := ℤ) p.1 f : ZMod M) * (PowerSeries.coeff (R := ℤ) p.2 g : ZMod M)) *
          baseBM M ^ (p.1 + p.2) := by
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [pow_add]; ring
  rw [hrhs]
  have hlhs : ∑ k ∈ Finset.range N, (PowerSeries.coeff (R := ℤ) k (f * g) : ZMod M) * baseBM M ^ k =
      ∑ p ∈ (Finset.range N).biUnion Finset.antidiagonal,
        ((PowerSeries.coeff (R := ℤ) p.1 f : ZMod M) * (PowerSeries.coeff (R := ℤ) p.2 g : ZMod M)) *
          baseBM M ^ (p.1 + p.2) := by
    rw [Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [PowerSeries.coeff_mul, Int.cast_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [Finset.mem_antidiagonal] at hp
      rw [Int.cast_mul, hp]
    · intro a _ b _ hab; change Disjoint _ _; rw [Finset.disjoint_left]
      intro p h1 h2; simp only [Finset.mem_antidiagonal] at h1 h2; omega
  rw [hlhs]
  have hsub : (Finset.range N).biUnion Finset.antidiagonal ⊆ Finset.range N ×ˢ Finset.range N := by
    intro p hp
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_antidiagonal] at hp
    simp only [Finset.mem_product, Finset.mem_range]; omega
  refine Finset.sum_subset hsub fun p _ hnot => ?_
  simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_antidiagonal, not_exists, not_and] at hnot
  have hge : N ≤ p.1 + p.2 := by
    by_contra hlt; push Not at hlt; exact hnot (p.1 + p.2) hlt rfl
  rw [hzero _ hge, mul_zero]

-- Injectivity of `packPolyM M` under per-coefficient absolute difference `< 2 ^ Bb`
private lemma eqMod_of_packPoly_eq (hM : M = Mfin) {f g : PS}
    (hp : packPolyM M f = packPolyM M g)
    (hbd : ∀ k < Nfin, |PowerSeries.coeff (R := ℤ) k f - PowerSeries.coeff (R := ℤ) k g| < (2 ^ Bb : ℤ)) :
    EqMod (Nfin - 1) f g := by
  set d : ℕ → ℤ := fun k => PowerSeries.coeff (R := ℤ) k f - PowerSeries.coeff (R := ℤ) k g
  have hsum0 : ∑ i ∈ Finset.range Nfin, (d i : ZMod M) * baseBM M ^ i = 0 := by
    have hsub : packPolyM M f - packPolyM M g = 0 := sub_eq_zero.mpr hp
    rw [← hsub]; unfold packPolyM
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [d, sub_mul]
  have hind : ∀ k : ℕ, k < Nfin → d k = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro hk
      have hcast : (((∑ i ∈ Finset.range Nfin, d i * ((2 ^ Bb : ℤ) ^ i)) : ℤ) : ZMod M) = 0 := by
        have : ∀ i, ((d i : ZMod M) * baseBM M ^ i) = ((d i * (2 ^ Bb : ℤ) ^ i : ℤ) : ZMod M) := fun i => by simp [baseBM]
        rw [← hsum0, Int.cast_sum]
        exact Finset.sum_congr rfl fun i _ => (this i).symm
      have hdvd : ((M : ℕ) : ℤ) ∣ ∑ i ∈ Finset.range Nfin, d i * (2 ^ Bb : ℤ) ^ i := by
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ M).mp hcast
      have hsplit : ∑ i ∈ Finset.range Nfin, d i * (2 ^ Bb : ℤ) ^ i =
          d k * (2 ^ Bb : ℤ) ^ k +
            ∑ i ∈ Finset.Ico (k + 1) Nfin, d i * (2 ^ Bb : ℤ) ^ i := by
        rw [← Finset.sum_range_add_sum_Ico _ (by omega : k + 1 ≤ Nfin), Finset.sum_range_succ]
        have hzero : ∑ i ∈ Finset.range k, d i * (2 ^ Bb : ℤ) ^ i = 0 :=
          Finset.sum_eq_zero fun i hi => by
            rw [Finset.mem_range] at hi; rw [ih i hi (by omega), zero_mul]
        rw [hzero, zero_add]
      have hdvd_k1 : ((2 ^ Bb : ℤ) ^ (k + 1)) ∣ (M : ℤ) := by
        have : (M : ℤ) = (2 ^ Bb : ℤ) ^ Nfin := by rw [hM]; unfold Mfin; push_cast; rw [← pow_mul]
        rw [this]; exact pow_dvd_pow _ (by omega)
      have hdvd_sum : ((2 ^ Bb : ℤ) ^ (k + 1)) ∣ ∑ i ∈ Finset.range Nfin, d i * (2 ^ Bb : ℤ) ^ i :=
        dvd_trans hdvd_k1 hdvd
      have hdvd_tail : ((2 ^ Bb : ℤ) ^ (k + 1)) ∣
          ∑ i ∈ Finset.Ico (k + 1) Nfin, d i * (2 ^ Bb : ℤ) ^ i := by
        refine Finset.dvd_sum fun i hi => ?_
        rw [Finset.mem_Ico] at hi
        exact dvd_mul_of_dvd_right (pow_dvd_pow _ hi.1) _
      rw [hsplit] at hdvd_sum
      have hdvd_term : ((2 ^ Bb : ℤ) ^ (k + 1)) ∣ d k * (2 ^ Bb : ℤ) ^ k :=
        (dvd_add_left hdvd_tail).mp hdvd_sum
      rw [pow_succ'] at hdvd_term
      have hne : ((2 ^ Bb : ℤ) ^ k) ≠ 0 := by positivity
      have hdvd_dk : (2 ^ Bb : ℤ) ∣ d k := by
        rcases hdvd_term with ⟨q, hq⟩
        exact ⟨q, mul_right_cancel₀ hne (by linarith)⟩
      rcases hdvd_dk with ⟨q, hq⟩
      have habs : |d k| < (2 ^ Bb : ℤ) := hbd k hk
      rw [hq, abs_mul, abs_of_pos (by positivity : (0 : ℤ) < 2 ^ Bb)] at habs
      have hq0 : q = 0 := by
        by_contra hne_q
        have : 1 ≤ |q| := Int.one_le_abs hne_q
        nlinarith [show (0 : ℤ) < 2 ^ Bb by positivity]
      simp [hq, hq0]
  intro k hk
  have := hind k (by unfold Nfin at hk ⊢; omega)
  dsimp only [d] at this; exact sub_eq_zero.mp this

-- `l1` norm for trivial no-carry bounds
private noncomputable def l1 (f : PS) : ℕ := ∑ i ∈ Finset.range Nfin, (PowerSeries.coeff (R := ℤ) i f).natAbs

private lemma coeff_natAbs_le_l1 {f : PS} {k : ℕ} (hk : k < Nfin) :
    (PowerSeries.coeff (R := ℤ) k f).natAbs ≤ l1 f := by
  unfold l1
  generalize Nfin = N at hk ⊢
  exact Finset.single_le_sum (f := fun i => (PowerSeries.coeff (R := ℤ) i f).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hk)

private lemma l1_zero : l1 0 = 0 := by simp [l1]

private lemma l1_one : l1 1 = 1 := by
  unfold l1
  rw [Finset.sum_eq_single 0]
  · simp [PowerSeries.coeff_one]
  · intro i _ hi; simp [PowerSeries.coeff_one, hi]
  · intro h; exact absurd (Finset.mem_range.mpr (by decide : 0 < Nfin)) h

private lemma l1_C (c : ℤ) : l1 (PowerSeries.C c) = c.natAbs := by
  unfold l1
  rw [Finset.sum_eq_single 0]
  · simp
  · intro i _ hi; rw [PowerSeries.coeff_C, ite_eq_right hi]; simp
  · intro h; exact absurd (Finset.mem_range.mpr (by decide : 0 < Nfin)) h

private lemma l1_X_pow_le (k : ℕ) : l1 (qX ^ k) ≤ 1 := by
  unfold l1
  by_cases hk : k < Nfin
  · rw [Finset.sum_eq_single k]
    · simp [qX, PowerSeries.coeff_X_pow]
    · intro i _ hi; simp [qX, PowerSeries.coeff_X_pow, hi]
    · intro h; exact absurd (Finset.mem_range.mpr hk) h
  · rw [Finset.sum_eq_zero fun i hi => by
      rw [Finset.mem_range] at hi; simp [qX, PowerSeries.coeff_X_pow, show i ≠ k by omega]]
    exact Nat.zero_le _

private lemma l1_add_le (f g : PS) : l1 (f + g) ≤ l1 f + l1 g := by
  unfold l1; rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [map_add]; exact Int.natAbs_add_le _ _

private lemma l1_neg (f : PS) : l1 (-f) = l1 f := by
  unfold l1; refine Finset.sum_congr rfl fun i _ => ?_; rw [map_neg, Int.natAbs_neg]

private lemma l1_sub_le (f g : PS) : l1 (f - g) ≤ l1 f + l1 g := by
  rw [sub_eq_add_neg]; exact (l1_add_le f (-g)).trans (by rw [l1_neg])

private lemma l1_sum_le {ι : Type*} (s : Finset ι) (f : ι → PS) :
    l1 (∑ a ∈ s, f a) ≤ ∑ a ∈ s, l1 (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [l1_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (l1_add_le _ _).trans (Nat.add_le_add_left ih _)

private lemma l1_mul_le (f g : PS) : l1 (f * g) ≤ l1 f * l1 g := by
  unfold l1
  have haux : ∀ N : ℕ,
      ∑ k ∈ Finset.range N, (PowerSeries.coeff (R := ℤ) k (f * g)).natAbs ≤
        (∑ i ∈ Finset.range N, (PowerSeries.coeff (R := ℤ) i f).natAbs) *
          (∑ j ∈ Finset.range N, (PowerSeries.coeff (R := ℤ) j g).natAbs) := by
    intro N
    have h1 : ∑ k ∈ Finset.range N, (PowerSeries.coeff (R := ℤ) k (f * g)).natAbs ≤
        ∑ k ∈ Finset.range N, ∑ p ∈ Finset.antidiagonal k,
          (PowerSeries.coeff (R := ℤ) p.1 f).natAbs * (PowerSeries.coeff (R := ℤ) p.2 g).natAbs := by
      refine Finset.sum_le_sum fun k _ => ?_
      rw [PowerSeries.coeff_mul]
      calc (∑ p ∈ Finset.antidiagonal k, PowerSeries.coeff (R := ℤ) p.1 f * PowerSeries.coeff (R := ℤ) p.2 g).natAbs
          ≤ ∑ p ∈ Finset.antidiagonal k, (PowerSeries.coeff (R := ℤ) p.1 f * PowerSeries.coeff (R := ℤ) p.2 g).natAbs :=
            Int.natAbs_sum_le _ _
        _ = ∑ p ∈ Finset.antidiagonal k, (PowerSeries.coeff (R := ℤ) p.1 f).natAbs * (PowerSeries.coeff (R := ℤ) p.2 g).natAbs :=
            Finset.sum_congr rfl fun _ _ => Int.natAbs_mul _ _
    have hsub : (Finset.range N).biUnion Finset.antidiagonal ⊆ Finset.range N ×ˢ Finset.range N := by
      intro p hp; simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_antidiagonal] at hp
      simp only [Finset.mem_product, Finset.mem_range]; omega
    calc ∑ k ∈ Finset.range N, (PowerSeries.coeff (R := ℤ) k (f * g)).natAbs
        ≤ ∑ k ∈ Finset.range N, ∑ p ∈ Finset.antidiagonal k,
            (PowerSeries.coeff (R := ℤ) p.1 f).natAbs * (PowerSeries.coeff (R := ℤ) p.2 g).natAbs := h1
      _ = ∑ p ∈ (Finset.range N).biUnion Finset.antidiagonal,
            (PowerSeries.coeff (R := ℤ) p.1 f).natAbs * (PowerSeries.coeff (R := ℤ) p.2 g).natAbs := by
          rw [Finset.sum_biUnion]; intro a _ b _ hab; change Disjoint _ _; rw [Finset.disjoint_left]
          intro p ha hb; simp only [Finset.mem_antidiagonal] at ha hb; omega
      _ ≤ ∑ p ∈ Finset.range N ×ˢ Finset.range N,
            (PowerSeries.coeff (R := ℤ) p.1 f).natAbs * (PowerSeries.coeff (R := ℤ) p.2 g).natAbs :=
          Finset.sum_le_sum_of_subset hsub
      _ = (∑ i ∈ Finset.range N, (PowerSeries.coeff (R := ℤ) i f).natAbs) *
          (∑ j ∈ Finset.range N, (PowerSeries.coeff (R := ℤ) j g).natAbs) := by
          rw [Finset.sum_product, Finset.sum_mul]; simp_rw [Finset.mul_sum]
  exact haux Nfin

private lemma l1_C_mul_X_pow_le (c : ℤ) (k : ℕ) : l1 (PowerSeries.C c * qX ^ k) ≤ c.natAbs :=
  (l1_mul_le _ _).trans (by rw [l1_C]; exact (Nat.mul_le_mul_left _ (l1_X_pow_le k)).trans_eq (mul_one _))

private lemma eqMod_of_packPoly_eq_l1 (hM : M = Mfin) {f g : PS}
    (hp : packPolyM M f = packPolyM M g) (hl1 : l1 f + l1 g < 2 ^ Bb) :
    EqMod (Nfin - 1) f g := by
  refine eqMod_of_packPoly_eq hM hp fun k hk => ?_
  have h1 : |PowerSeries.coeff (R := ℤ) k f - PowerSeries.coeff (R := ℤ) k g| ≤
      ((PowerSeries.coeff (R := ℤ) k f).natAbs + (PowerSeries.coeff (R := ℤ) k g).natAbs : ℕ) := by
    zify; exact abs_sub _ _
  have h2 : (PowerSeries.coeff (R := ℤ) k f).natAbs + (PowerSeries.coeff (R := ℤ) k g).natAbs ≤ l1 f + l1 g :=
    Nat.add_le_add (coeff_natAbs_le_l1 hk) (coeff_natAbs_le_l1 hk)
  have h3 : (((PowerSeries.coeff (R := ℤ) k f).natAbs + (PowerSeries.coeff (R := ℤ) k g).natAbs : ℕ) : ℤ) < (2 ^ Bb : ℤ) := by
    exact_mod_cast lt_of_le_of_lt h2 hl1
  exact lt_of_le_of_lt h1 h3

private lemma abs_coeff_mul_le_of_bound {f g : PS} {Bf Bg : ℕ}
    (hf : ∀ i < Nfin, (PowerSeries.coeff (R := ℤ) i f).natAbs ≤ Bf)
    (hg : ∀ i < Nfin, (PowerSeries.coeff (R := ℤ) i g).natAbs ≤ Bg) :
    ∀ k < Nfin, (PowerSeries.coeff (R := ℤ) k (f * g)).natAbs ≤ Nfin * Bf * Bg := by
  intro k hk
  rw [PowerSeries.coeff_mul]
  calc (∑ p ∈ Finset.antidiagonal k, PowerSeries.coeff (R := ℤ) p.1 f * PowerSeries.coeff (R := ℤ) p.2 g).natAbs
      ≤ ∑ p ∈ Finset.antidiagonal k, (PowerSeries.coeff (R := ℤ) p.1 f).natAbs * (PowerSeries.coeff (R := ℤ) p.2 g).natAbs :=
        (Int.natAbs_sum_le _ _).trans_eq (Finset.sum_congr rfl fun _ _ => Int.natAbs_mul _ _)
    _ ≤ ∑ _p ∈ Finset.antidiagonal k, Bf * Bg :=
        Finset.sum_le_sum fun p hp => by
          rw [Finset.mem_antidiagonal] at hp
          exact Nat.mul_le_mul (hf p.1 (by omega)) (hg p.2 (by omega))
    _ = (k + 1) * (Bf * Bg) := by rw [Finset.sum_const, Finset.Nat.card_antidiagonal, smul_eq_mul]
    _ ≤ Nfin * Bf * Bg := by rw [mul_assoc]; exact Nat.mul_le_mul_right _ (by omega)

-- Power series polynomials for the finite data, pentagonal factors, Psi, and binary trees
private noncomputable def polyOfNat (x : ℕ) : PS :=
  ∑ i ∈ Finset.range Nfin, PowerSeries.C (slotB x i : ℤ) * qX ^ i

private lemma coeff_polyOfNat {x k : ℕ} (hk : k < Nfin) :
    PowerSeries.coeff (R := ℤ) k (polyOfNat x) = (slotB x k : ℤ) := by
  unfold polyOfNat; rw [map_sum]
  rw [Finset.sum_eq_single k]
  · simp [qX, PowerSeries.coeff_X_pow]
  · intro i _ hi; simp [qX, PowerSeries.coeff_X_pow, hi.symm]
  · intro h; exact absurd (Finset.mem_range.mpr hk) h

private lemma packPoly_polyOfNat (hM : M = Mfin) {x : ℕ} (hx : x < Mfin) :
    packPolyM M (polyOfNat x) = (x : ZMod M) := by
  unfold polyOfNat
  rw [packPoly_sum]
  conv_rhs => rw [eq_sum_slotB hx]
  push_cast
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi
  rw [packPoly_mul hM, packPoly_C, packPoly_X_pow, ite_eq_left hi]
  simp

private noncomputable def D_poly : PS := polyOfNat D_raw384
private noncomputable def GR_poly : PS := polyOfNat GR_raw384 - ∑ i ∈ Finset.range Nfin, qX ^ i
private noncomputable def X_poly : PS := polyOfNat (addB X_384 (mulB 256 onesB)) - ∑ i ∈ Finset.range Nfin, PowerSeries.C (256 : ℤ) * qX ^ i

private noncomputable def P_poly : PS :=
  1 + ∑ k ∈ Finset.range 60,
    PowerSeries.C ((-1 : ℤ) ^ (k + 1)) * (qX ^ ((k + 1) * (3 * (k + 1) - 1)) + qX ^ ((k + 1) * (3 * (k + 1) + 1)))

private noncomputable def P4_poly : PS :=
  1 + ∑ k ∈ Finset.range 42,
    PowerSeries.C ((-1 : ℤ) ^ (k + 1)) * (qX ^ (2 * (k + 1) * (3 * (k + 1) - 1)) + qX ^ (2 * (k + 1) * (3 * (k + 1) + 1)))

private noncomputable def Psi_poly : PS :=
  ∑ k ∈ Finset.range 142, qX ^ (k * (k + 1) / 2)

private noncomputable def O_poly (l r : ℕ) : PS := ∏ k ∈ Finset.Ico l r, (1 - qX ^ (2 * k + 1))
private noncomputable def Z_poly (l r : ℕ) : PS := ∏ k ∈ Finset.Ico l r, (1 + qX ^ (2 * k + 1))

private noncomputable def r_poly (l r : ℕ) : PS :=
  ∑ k ∈ Finset.Ico l r, PowerSeries.C ((-1 : ℤ) ^ k) * qX ^ (k * (k + 2)) *
    ∏ j ∈ (Finset.Ico l r).erase k, (1 + qX ^ (2 * j + 1))

private noncomputable def a_poly (l r : ℕ) : PS :=
  ∑ k ∈ Finset.Ico l r, PowerSeries.C ((-1 : ℤ) ^ k) * qX ^ (k * (k + 2)) *
    (∏ j ∈ Finset.Ico (k + 1) r, (1 - qX ^ (2 * j + 1))) *
    (∏ j ∈ (Finset.Ico l r).erase k, (1 + qX ^ (2 * j + 1)))

private noncomputable def b_poly (l r : ℕ) : PS :=
  ∑ k ∈ Finset.Ico l r, PowerSeries.C ((-1 : ℤ) ^ k) * qX ^ (k * (k + 2)) *
    ∏ j ∈ Finset.Ico (k + 1) r, (1 - qX ^ (2 * j + 1))

-- Soundness of sumTreeBF
private lemma cast_sumTreeBF (hM : M = Mfin) (g : ℕ → ℕ) (f : ℕ → PS) (hg : ∀ k, ((g k : ℕ) : ZMod M) = packPolyM M (f k))
    (fuel l r : ℕ) (hlr : l < r) (hfuel : r - l ≤ 2 ^ fuel) :
    ((sumTreeBF g fuel l r : ℕ) : ZMod M) = packPolyM M (∑ k ∈ Finset.Ico l r, f k) := by
  induction fuel generalizing l r with
  | zero =>
    have hr : r = l + 1 := by simp at hfuel; omega
    subst hr; simp [sumTreeBF, hg l]
  | succ fuel ih =>
    unfold sumTreeBF
    split_ifs with hle
    · have hr : r = l + 1 := by omega
      subst hr; simp [hg l]
    · set m := (l + r) / 2
      have hlm : l < m := by omega
      have hmr : m < r := by omega
      have hf1 : m - l ≤ 2 ^ fuel := by rw [pow_succ] at hfuel; omega
      have hf2 : r - m ≤ 2 ^ fuel := by rw [pow_succ] at hfuel; omega
      rw [cast_addB hM, ih l m hlm hf1, ih m r hmr hf2, ← packPoly_add,
        ← Finset.sum_Ico_consecutive _ hlm.le hmr.le]

private lemma cast_P_nat (hM : M = Mfin) : (P_nat : ZMod M) = packPolyM M P_poly := by
  unfold P_nat P_poly
  rw [cast_addB hM, Nat.cast_one, packPoly_add, packPoly_one]
  refine congrArg (1 + ·) ?_
  have h := cast_sumTreeBF hM pentTerm
    (fun k => PowerSeries.C ((-1 : ℤ) ^ (k + 1)) * (qX ^ ((k + 1) * (3 * (k + 1) - 1)) + qX ^ ((k + 1) * (3 * (k + 1) + 1))))
    (fun k => by
      unfold pentTerm
      have hs : ((addB (shlB 1 ((k + 1) * (3 * (k + 1) - 1))) (shlB 1 ((k + 1) * (3 * (k + 1) + 1))) : ℕ) : ZMod M) =
          packPolyM M (qX ^ ((k + 1) * (3 * (k + 1) - 1)) + qX ^ ((k + 1) * (3 * (k + 1) + 1))) := by
        have hxp : ∀ t : ℕ, (if t < Nfin then baseBM M ^ t else 0) = baseBM M ^ t := fun t => by split_ifs with h; rfl; exact (baseB_pow_eq_zero_of_ge hM (by omega)).symm
        rw [cast_addB hM, cast_shlB hM, cast_shlB hM, Nat.cast_one, one_mul, one_mul, packPoly_add, packPoly_X_pow, packPoly_X_pow, hxp, hxp]
      rw [packPoly_mul hM, packPoly_C]
      by_cases hev : (k + 1) % 2 = 0
      · simp only [hev, beq_self_eq_true, ↓reduceIte, hs]
        rw [show (-1 : ℤ) ^ (k + 1) = 1 from Even.neg_one_pow (Nat.even_iff.mpr hev), Int.cast_one, one_mul]
      · simp only [hev, beq_iff_eq, ↓reduceIte]
        rw [cast_negB_le hM (addB_lt _ _).le, hs]
        rw [show (-1 : ℤ) ^ (k + 1) = -1 from Odd.neg_one_pow (Nat.odd_iff.mpr (by omega)), Int.cast_neg, Int.cast_one, neg_one_mul])
    7 0 60 (by omega) (by norm_num)
  simpa [Nat.Ico_zero_eq_range] using h

private lemma cast_P4_nat (hM : M = Mfin) : (P4_nat : ZMod M) = packPolyM M P4_poly := by
  unfold P4_nat P4_poly
  rw [cast_addB hM, Nat.cast_one, packPoly_add, packPoly_one]
  refine congrArg (1 + ·) ?_
  have h := cast_sumTreeBF hM pent4Term
    (fun k => PowerSeries.C ((-1 : ℤ) ^ (k + 1)) * (qX ^ (2 * (k + 1) * (3 * (k + 1) - 1)) + qX ^ (2 * (k + 1) * (3 * (k + 1) + 1))))
    (fun k => by
      unfold pent4Term
      have hs : ((addB (shlB 1 (2 * (k + 1) * (3 * (k + 1) - 1))) (shlB 1 (2 * (k + 1) * (3 * (k + 1) + 1))) : ℕ) : ZMod M) =
          packPolyM M (qX ^ (2 * (k + 1) * (3 * (k + 1) - 1)) + qX ^ (2 * (k + 1) * (3 * (k + 1) + 1))) := by
        have hxp : ∀ t : ℕ, (if t < Nfin then baseBM M ^ t else 0) = baseBM M ^ t := fun t => by split_ifs with h; rfl; exact (baseB_pow_eq_zero_of_ge hM (by omega)).symm
        rw [cast_addB hM, cast_shlB hM, cast_shlB hM, Nat.cast_one, one_mul, one_mul, packPoly_add, packPoly_X_pow, packPoly_X_pow, hxp, hxp]
      rw [packPoly_mul hM, packPoly_C]
      by_cases hev : (k + 1) % 2 = 0
      · simp only [hev, beq_self_eq_true, ↓reduceIte, hs]
        rw [show (-1 : ℤ) ^ (k + 1) = 1 from Even.neg_one_pow (Nat.even_iff.mpr hev), Int.cast_one, one_mul]
      · simp only [hev, beq_iff_eq, ↓reduceIte]
        rw [cast_negB_le hM (addB_lt _ _).le, hs]
        rw [show (-1 : ℤ) ^ (k + 1) = -1 from Odd.neg_one_pow (Nat.odd_iff.mpr (by omega)), Int.cast_neg, Int.cast_one, neg_one_mul])
    7 0 42 (by omega) (by norm_num)
  simpa [Nat.Ico_zero_eq_range] using h

private lemma cast_Psi_nat (hM : M = Mfin) : (Psi_nat : ZMod M) = packPolyM M Psi_poly := by
  unfold Psi_nat Psi_poly
  have h := cast_sumTreeBF hM psiTerm (fun k => qX ^ (k * (k + 1) / 2))
    (fun k => by
      unfold psiTerm
      rw [cast_shlB hM, Nat.cast_one, one_mul, packPoly_X_pow]
      split_ifs with hk
      · rfl
      · exact baseB_pow_eq_zero_of_ge hM (by omega))
    9 0 142 (by omega) (by norm_num)
  simpa [Nat.Ico_zero_eq_range] using h

-- Soundness of treeRF and treeABF
private lemma cast_signed_term (hM : M = Mfin) (l : ℕ) :
    (((if l % 2 == 0 then shlB 1 (l * (l + 2)) else negB (shlB 1 (l * (l + 2)))) : ℕ) : ZMod M) =
      packPolyM M (PowerSeries.C ((-1 : ℤ) ^ l) * qX ^ (l * (l + 2))) := by
  rw [packPoly_mul hM, packPoly_C, packPoly_X_pow]
  have hs : ((shlB 1 (l * (l + 2)) : ℕ) : ZMod M) = if l * (l + 2) < Nfin then baseBM M ^ (l * (l + 2)) else 0 := by
    rw [cast_shlB hM, Nat.cast_one, one_mul]
    split_ifs with h
    · rfl
    · exact baseB_pow_eq_zero_of_ge hM (by omega)
  by_cases hev : l % 2 = 0
  · simp only [hev, beq_self_eq_true, ↓reduceIte, hs]
    rw [show (-1 : ℤ) ^ l = 1 from Even.neg_one_pow (Nat.even_iff.mpr hev), Int.cast_one, one_mul]
  · simp only [hev, beq_iff_eq, ↓reduceIte]
    rw [cast_negB_le hM (shlB_lt _ _).le, hs]
    rw [show (-1 : ℤ) ^ l = -1 from Odd.neg_one_pow (Nat.odd_iff.mpr (by omega)), Int.cast_neg, Int.cast_one, neg_one_mul]

private lemma cast_treeRF (hM : M = Mfin) (fuel l r : ℕ) (hlr : l < r) (hfuel : r - l ≤ 2 ^ fuel) :
    ((treeRF fuel l r).1 : ZMod M) = packPolyM M (Z_poly l r) ∧
    ((treeRF fuel l r).2 : ZMod M) = packPolyM M (r_poly l r) := by
  induction fuel generalizing l r with
  | zero =>
    have hr : r = l + 1 := by simp at hfuel; omega
    subst hr
    constructor
    · simp only [treeRF, Z_poly, (show Finset.Ico l (l + 1) = {l} by ext x; simp), Finset.prod_singleton, cast_addB hM,
        Nat.cast_one, cast_shlB hM, one_mul, packPoly_add, packPoly_one, packPoly_X_pow]
      split_ifs with h
      · rfl
      · exact congrArg (1 + ·) (baseB_pow_eq_zero_of_ge hM (by omega))
    · simp only [treeRF, r_poly, (show Finset.Ico l (l + 1) = {l} by ext x; simp), Finset.sum_singleton,
        Finset.erase_singleton, Finset.prod_empty, mul_one]
      exact cast_signed_term hM l
  | succ fuel ih =>
    unfold treeRF
    by_cases hle : r ≤ l + 1
    · simp only [hle, ↓reduceIte]
      have hr : r = l + 1 := by omega
      subst hr
      constructor
      · simp only [Z_poly, (show Finset.Ico l (l + 1) = {l} by ext x; simp), Finset.prod_singleton, cast_addB hM,
          Nat.cast_one, cast_shlB hM, one_mul, packPoly_add, packPoly_one, packPoly_X_pow]
        split_ifs with h
        · rfl
        · exact congrArg (1 + ·) (baseB_pow_eq_zero_of_ge hM (by omega))
      · simp only [r_poly, (show Finset.Ico l (l + 1) = {l} by ext x; simp), Finset.sum_singleton,
          Finset.erase_singleton, Finset.prod_empty, mul_one]
        exact cast_signed_term hM l
    · simp only [hle, ↓reduceIte]
      set m := (l + r) / 2
      have hlm : l < m := by omega
      have hmr : m < r := by omega
      have ⟨ihZL, ihrL⟩ := ih l m hlm (by rw [pow_succ] at hfuel; omega)
      have ⟨ihZR, ihrR⟩ := ih m r hmr (by rw [pow_succ] at hfuel; omega)
      constructor
      · rw [cast_mulB hM, ihZL, ihZR, ← packPoly_mul hM]
        exact congrArg (packPolyM M) (by unfold Z_poly; exact Finset.prod_Ico_consecutive (fun k => (1 + qX ^ (2 * k + 1) : PS)) hlm.le hmr.le)
      · rw [cast_addB hM, cast_mulB hM, cast_mulB hM, ihrL, ihZR, ihrR, ihZL,
          ← packPoly_mul hM, ← packPoly_mul hM, ← packPoly_add]
        refine congrArg (packPolyM M) ?_
        unfold r_poly Z_poly
        rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_Ico_consecutive _ hlm.le hmr.le]
        congr 1
        · refine Finset.sum_congr rfl fun k hk => ?_
          rw [mul_assoc]; congr 1
          have hdisj : Disjoint ((Finset.Ico l m).erase k) (Finset.Ico m r) := by
            rw [Finset.disjoint_left]; intro j hj1 hj2
            simp only [Finset.mem_erase, Finset.mem_Ico] at hj1 hj2; omega
          have hunion : (Finset.Ico l m).erase k ∪ Finset.Ico m r = (Finset.Ico l r).erase k := by
            ext j; simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_Ico] at hk ⊢; omega
          rw [← Finset.prod_union hdisj, hunion]
        · refine Finset.sum_congr rfl fun k hk => ?_
          rw [mul_assoc]; congr 1
          have hdisj : Disjoint ((Finset.Ico m r).erase k) (Finset.Ico l m) := by
            rw [Finset.disjoint_left]; intro j hj1 hj2
            simp only [Finset.mem_erase, Finset.mem_Ico] at hj1 hj2; omega
          have hunion : (Finset.Ico m r).erase k ∪ Finset.Ico l m = (Finset.Ico l r).erase k := by
            ext j; simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_Ico] at hk ⊢; omega
          rw [← Finset.prod_union hdisj, hunion]

private lemma a_poly_merge {l m r : ℕ} (hlm : l ≤ m) (hmr : m ≤ r) :
    a_poly l m * (O_poly m r * Z_poly m r) + a_poly m r * Z_poly l m = a_poly l r := by
  unfold a_poly O_poly Z_poly
  rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_Ico_consecutive _ hlm hmr]
  apply congrArg₂ HAdd.hAdd
  · refine Finset.sum_congr rfl fun k hk => ?_
    simp only [Finset.mem_Ico] at hk
    have hO : (∏ j ∈ Finset.Ico (k + 1) m, (1 - qX ^ (2 * j + 1))) *
        (∏ j ∈ Finset.Ico m r, (1 - qX ^ (2 * j + 1))) =
        ∏ j ∈ Finset.Ico (k + 1) r, (1 - qX ^ (2 * j + 1)) :=
      Finset.prod_Ico_consecutive _ (by omega) hmr
    have hdisj : Disjoint ((Finset.Ico l m).erase k) (Finset.Ico m r) := by
      rw [Finset.disjoint_left]; intro j hj1 hj2
      simp only [Finset.mem_erase, Finset.mem_Ico] at hj1 hj2; omega
    have hunion : (Finset.Ico l m).erase k ∪ Finset.Ico m r = (Finset.Ico l r).erase k := by
      ext j; simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_Ico]; omega
    have hZ : (∏ j ∈ (Finset.Ico l m).erase k, (1 + qX ^ (2 * j + 1))) *
        (∏ j ∈ Finset.Ico m r, (1 + qX ^ (2 * j + 1))) =
        ∏ j ∈ (Finset.Ico l r).erase k, (1 + qX ^ (2 * j + 1)) := by
      rw [← Finset.prod_union hdisj, hunion]
    calc PowerSeries.C ((-1 : ℤ) ^ k) * qX ^ (k * (k + 2)) *
          (∏ j ∈ Finset.Ico (k + 1) m, (1 - qX ^ (2 * j + 1))) *
          (∏ j ∈ (Finset.Ico l m).erase k, (1 + qX ^ (2 * j + 1))) *
          ((∏ j ∈ Finset.Ico m r, (1 - qX ^ (2 * j + 1))) *
            (∏ j ∈ Finset.Ico m r, (1 + qX ^ (2 * j + 1))))
        = PowerSeries.C ((-1 : ℤ) ^ k) * qX ^ (k * (k + 2)) *
          ((∏ j ∈ Finset.Ico (k + 1) m, (1 - qX ^ (2 * j + 1))) *
            (∏ j ∈ Finset.Ico m r, (1 - qX ^ (2 * j + 1)))) *
          ((∏ j ∈ (Finset.Ico l m).erase k, (1 + qX ^ (2 * j + 1))) *
            (∏ j ∈ Finset.Ico m r, (1 + qX ^ (2 * j + 1)))) := by ring
      _ = _ := by rw [hO, hZ]
  · refine Finset.sum_congr rfl fun k hk => ?_
    simp only [Finset.mem_Ico] at hk
    have hdisj : Disjoint ((Finset.Ico m r).erase k) (Finset.Ico l m) := by
      rw [Finset.disjoint_left]; intro j hj1 hj2
      simp only [Finset.mem_erase, Finset.mem_Ico] at hj1 hj2; omega
    have hunion : (Finset.Ico m r).erase k ∪ Finset.Ico l m = (Finset.Ico l r).erase k := by
      ext j; simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_Ico]; omega
    have hZ : (∏ j ∈ (Finset.Ico m r).erase k, (1 + qX ^ (2 * j + 1))) *
        (∏ j ∈ Finset.Ico l m, (1 + qX ^ (2 * j + 1))) =
        ∏ j ∈ (Finset.Ico l r).erase k, (1 + qX ^ (2 * j + 1)) := by
      rw [← Finset.prod_union hdisj, hunion]
    rw [mul_assoc, hZ]

private lemma b_poly_merge {l m r : ℕ} (hlm : l ≤ m) (hmr : m ≤ r) :
    b_poly l m * O_poly m r + b_poly m r = b_poly l r := by
  unfold b_poly O_poly
  rw [Finset.sum_mul, ← Finset.sum_Ico_consecutive _ hlm hmr]
  congr 1
  refine Finset.sum_congr rfl fun k hk => ?_
  simp only [Finset.mem_Ico] at hk
  rw [mul_assoc, Finset.prod_Ico_consecutive _ (by omega) hmr]

private lemma cast_treeABF (hM : M = Mfin) (fuel l r : ℕ) (hlr : l < r) (hfuel : r - l ≤ 2 ^ fuel) :
    ((treeABF fuel l r).1 : ZMod M) = packPolyM M (O_poly l r) ∧
    ((treeABF fuel l r).2.1 : ZMod M) = packPolyM M (Z_poly l r) ∧
    ((treeABF fuel l r).2.2.1 : ZMod M) = packPolyM M (a_poly l r) ∧
    ((treeABF fuel l r).2.2.2 : ZMod M) = packPolyM M (b_poly l r) := by
  induction fuel generalizing l r with
  | zero =>
    have hr : r = l + 1 := by simp at hfuel; omega
    subst hr
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [treeABF, O_poly, (show Finset.Ico l (l + 1) = {l} by ext x; simp), Finset.prod_singleton]
      rw [cast_subB_le hM (shlB_lt _ _).le, Nat.cast_one, cast_shlB hM, packPoly_sub, packPoly_one, packPoly_X_pow]; simp only [Nat.cast_one, one_mul]
      split_ifs with h
      · rfl
      · exact congrArg (1 - ·) (baseB_pow_eq_zero_of_ge hM (by omega))
    · simp only [treeABF, Z_poly, (show Finset.Ico l (l + 1) = {l} by ext x; simp), Finset.prod_singleton, cast_addB hM,
        Nat.cast_one, cast_shlB hM, one_mul, packPoly_add, packPoly_one, packPoly_X_pow]
      split_ifs with h
      · rfl
      · exact congrArg (1 + ·) (baseB_pow_eq_zero_of_ge hM (by omega))
    · simp only [treeABF, a_poly, (show Finset.Ico l (l + 1) = {l} by ext x; simp), Finset.sum_singleton,
        Finset.Ico_self, Finset.erase_singleton, Finset.prod_empty, mul_one]
      exact cast_signed_term hM l
    · simp only [treeABF, b_poly, (show Finset.Ico l (l + 1) = {l} by ext x; simp), Finset.sum_singleton,
        Finset.Ico_self, Finset.prod_empty, mul_one]
      exact cast_signed_term hM l
  | succ fuel ih =>
    unfold treeABF
    by_cases hle : r ≤ l + 1
    · simp only [hle, ↓reduceIte]
      have hr : r = l + 1 := by omega
      subst hr
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp only [O_poly, (show Finset.Ico l (l + 1) = {l} by ext x; simp), Finset.prod_singleton]
        rw [cast_subB_le hM (shlB_lt _ _).le, Nat.cast_one, cast_shlB hM, packPoly_sub, packPoly_one, packPoly_X_pow]; simp only [Nat.cast_one, one_mul]
        split_ifs with h
        · rfl
        · exact congrArg (1 - ·) (baseB_pow_eq_zero_of_ge hM (by omega))
      · simp only [Z_poly, (show Finset.Ico l (l + 1) = {l} by ext x; simp), Finset.prod_singleton, cast_addB hM,
          Nat.cast_one, cast_shlB hM, one_mul, packPoly_add, packPoly_one, packPoly_X_pow]
        split_ifs with h
        · rfl
        · exact congrArg (1 + ·) (baseB_pow_eq_zero_of_ge hM (by omega))
      · simp only [a_poly, (show Finset.Ico l (l + 1) = {l} by ext x; simp), Finset.sum_singleton,
          Finset.Ico_self, Finset.erase_singleton, Finset.prod_empty, mul_one]
        exact cast_signed_term hM l
      · simp only [b_poly, (show Finset.Ico l (l + 1) = {l} by ext x; simp), Finset.sum_singleton,
          Finset.Ico_self, Finset.prod_empty, mul_one]
        exact cast_signed_term hM l
    · simp only [hle, ↓reduceIte]
      set m := (l + r) / 2
      have hlm : l < m := by omega
      have hmr : m < r := by omega
      have ⟨ihOL, ihZL, ihaL, ihbL⟩ := ih l m hlm (by rw [pow_succ] at hfuel; omega)
      have ⟨ihOR, ihZR, ihaR, ihbR⟩ := ih m r hmr (by rw [pow_succ] at hfuel; omega)
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [cast_mulB hM, ihOL, ihOR, ← packPoly_mul hM]
        exact congrArg (packPolyM M) (by unfold O_poly; exact Finset.prod_Ico_consecutive (fun k => (1 - qX ^ (2 * k + 1) : PS)) hlm.le hmr.le)
      · rw [cast_mulB hM, ihZL, ihZR, ← packPoly_mul hM]
        exact congrArg (packPolyM M) (by unfold Z_poly; exact Finset.prod_Ico_consecutive (fun k => (1 + qX ^ (2 * k + 1) : PS)) hlm.le hmr.le)
      · rw [cast_addB hM, cast_mulB hM, cast_mulB hM, cast_mulB hM, ihaL, ihOR, ihZR, ihaR, ihZL,
          ← packPoly_mul hM, ← packPoly_mul hM, ← packPoly_mul hM, ← packPoly_add]
        exact congrArg (packPolyM M) (a_poly_merge hlm.le hmr.le)
      · rw [cast_addB hM, cast_mulB hM, ihbL, ihOR, ihbR, ← packPoly_mul hM, ← packPoly_add]
        exact congrArg (packPolyM M) (b_poly_merge hlm.le hmr.le)

-- `l1` bounds for all polynomials in the certificates
private lemma l1_O_poly (l r : ℕ) : l1 (O_poly l r) ≤ 2 ^ (r - l) := by
  unfold O_poly
  have : ∀ s : Finset ℕ, l1 (∏ k ∈ s, (1 - qX ^ (2 * k + 1))) ≤ 2 ^ s.card := by
    intro s; induction s using Finset.induction_on with
    | empty => simp [l1_one]
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ]
      have hstep : l1 (1 - qX ^ (2 * a + 1)) ≤ 2 := (l1_sub_le _ _).trans (by rw [l1_one]; exact Nat.add_le_add_left (l1_X_pow_le _) _)
      calc l1 ((1 - qX ^ (2 * a + 1)) * ∏ x ∈ s, (1 - qX ^ (2 * x + 1))) ≤ 2 * 2 ^ s.card := (l1_mul_le _ _).trans (Nat.mul_le_mul hstep ih)
        _ = 2 ^ s.card * 2 := mul_comm _ _
  exact (this _).trans_eq (by rw [Nat.card_Ico])

private lemma l1_Z_poly (l r : ℕ) : l1 (Z_poly l r) ≤ 2 ^ (r - l) := by
  unfold Z_poly
  have : ∀ s : Finset ℕ, l1 (∏ k ∈ s, (1 + qX ^ (2 * k + 1))) ≤ 2 ^ s.card := by
    intro s; induction s using Finset.induction_on with
    | empty => simp [l1_one]
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ]
      have hstep : l1 (1 + qX ^ (2 * a + 1)) ≤ 2 := (l1_add_le _ _).trans (by rw [l1_one]; exact Nat.add_le_add_left (l1_X_pow_le _) _)
      calc l1 ((1 + qX ^ (2 * a + 1)) * ∏ x ∈ s, (1 + qX ^ (2 * x + 1))) ≤ 2 * 2 ^ s.card := (l1_mul_le _ _).trans (Nat.mul_le_mul hstep ih)
        _ = 2 ^ s.card * 2 := mul_comm _ _
  exact (this _).trans_eq (by rw [Nat.card_Ico])

private lemma l1_r_poly_Lfin : l1 (r_poly 0 Lfin) ≤ Lfin * 2 ^ Lfin := by
  unfold r_poly
  refine (l1_sum_le _ _).trans ?_
  calc ∑ k ∈ Finset.Ico 0 Lfin, l1 (PowerSeries.C ((-1 : ℤ) ^ k) * qX ^ (k * (k + 2)) *
        ∏ j ∈ (Finset.Ico 0 Lfin).erase k, (1 + qX ^ (2 * j + 1)))
      ≤ ∑ _k ∈ Finset.Ico 0 Lfin, 2 ^ Lfin := by
        refine Finset.sum_le_sum fun k _ => ?_
        have h1 : l1 (PowerSeries.C ((-1 : ℤ) ^ k) * qX ^ (k * (k + 2))) ≤ 1 :=
          (l1_C_mul_X_pow_le _ _).trans (by simp)
        have h2 : ∀ s : Finset ℕ, l1 (∏ j ∈ s, (1 + qX ^ (2 * j + 1))) ≤ 2 ^ s.card := by
          intro s; induction s using Finset.induction_on with
          | empty => simp [l1_one]
          | insert a s ha ih =>
            rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ]
            have hstep : l1 (1 + qX ^ (2 * a + 1)) ≤ 2 := (l1_add_le _ _).trans (by rw [l1_one]; exact Nat.add_le_add_left (l1_X_pow_le _) _)
            calc l1 ((1 + qX ^ (2 * a + 1)) * ∏ x ∈ s, (1 + qX ^ (2 * x + 1))) ≤ 2 * 2 ^ s.card := (l1_mul_le _ _).trans (Nat.mul_le_mul hstep ih)
              _ = 2 ^ s.card * 2 := mul_comm _ _
        exact (l1_mul_le _ _).trans ((Nat.mul_le_mul h1 (h2 _)).trans (by
          rw [one_mul]; exact Nat.pow_le_pow_right (by omega) ((Finset.card_erase_le).trans_eq (by simp))))
    _ = Lfin * 2 ^ Lfin := by simp

private lemma l1_a_poly_Lfin : l1 (a_poly 0 Lfin) ≤ Lfin * 2 ^ (2 * Lfin) := by
  unfold a_poly
  refine (l1_sum_le _ _).trans ?_
  have hprodZ : ∀ s : Finset ℕ, l1 (∏ j ∈ s, (1 + qX ^ (2 * j + 1))) ≤ 2 ^ s.card := by
    intro s; induction s using Finset.induction_on with
    | empty => simp [l1_one]
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ]
      have hstep : l1 (1 + qX ^ (2 * a + 1)) ≤ 2 := (l1_add_le _ _).trans (by rw [l1_one]; exact Nat.add_le_add_left (l1_X_pow_le _) _)
      calc l1 ((1 + qX ^ (2 * a + 1)) * ∏ x ∈ s, (1 + qX ^ (2 * x + 1))) ≤ 2 * 2 ^ s.card := (l1_mul_le _ _).trans (Nat.mul_le_mul hstep ih)
        _ = 2 ^ s.card * 2 := mul_comm _ _
  calc ∑ k ∈ Finset.Ico 0 Lfin, l1 (PowerSeries.C ((-1 : ℤ) ^ k) * qX ^ (k * (k + 2)) *
        (∏ j ∈ Finset.Ico (k + 1) Lfin, (1 - qX ^ (2 * j + 1))) *
        (∏ j ∈ (Finset.Ico 0 Lfin).erase k, (1 + qX ^ (2 * j + 1))))
      ≤ ∑ _k ∈ Finset.Ico 0 Lfin, 2 ^ (2 * Lfin) := by
        refine Finset.sum_le_sum fun k _ => ?_
        have h1 : l1 (PowerSeries.C ((-1 : ℤ) ^ k) * qX ^ (k * (k + 2))) ≤ 1 :=
          (l1_C_mul_X_pow_le _ _).trans (by simp)
        have hO : l1 (O_poly (k + 1) Lfin) ≤ 2 ^ Lfin :=
          (l1_O_poly _ _).trans (Nat.pow_le_pow_right (by omega) (by omega))
        have hZ : l1 (∏ j ∈ (Finset.Ico 0 Lfin).erase k, (1 + qX ^ (2 * j + 1))) ≤ 2 ^ Lfin :=
          (hprodZ _).trans (Nat.pow_le_pow_right (by omega) ((Finset.card_erase_le).trans_eq (by simp)))
        exact (l1_mul_le _ _).trans ((Nat.mul_le_mul ((l1_mul_le _ _).trans (Nat.mul_le_mul h1 hO)) hZ).trans
          (by rw [one_mul, ← pow_add, show Lfin + Lfin = 2 * Lfin by ring]))
    _ = Lfin * 2 ^ (2 * Lfin) := by simp

private lemma l1_b_poly_Lfin : l1 (b_poly 0 Lfin) ≤ Lfin * 2 ^ Lfin := by
  unfold b_poly
  refine (l1_sum_le _ _).trans ?_
  calc ∑ k ∈ Finset.Ico 0 Lfin, l1 (PowerSeries.C ((-1 : ℤ) ^ k) * qX ^ (k * (k + 2)) *
        ∏ j ∈ Finset.Ico (k + 1) Lfin, (1 - qX ^ (2 * j + 1)))
      ≤ ∑ _k ∈ Finset.Ico 0 Lfin, 2 ^ Lfin := by
        refine Finset.sum_le_sum fun k _ => ?_
        have h1 : l1 (PowerSeries.C ((-1 : ℤ) ^ k) * qX ^ (k * (k + 2))) ≤ 1 :=
          (l1_C_mul_X_pow_le _ _).trans (by simp)
        have hO : l1 (O_poly (k + 1) Lfin) ≤ 2 ^ Lfin :=
          (l1_O_poly _ _).trans (Nat.pow_le_pow_right (by omega) (by omega))
        exact (l1_mul_le _ _).trans ((Nat.mul_le_mul h1 hO).trans (by rw [one_mul]))
    _ = Lfin * 2 ^ Lfin := by simp

private lemma l1_P_poly : l1 P_poly ≤ 121 := by
  unfold P_poly
  refine (l1_add_le _ _).trans ?_
  rw [l1_one]
  have hs : l1 (∑ k ∈ Finset.range 60,
      PowerSeries.C ((-1 : ℤ) ^ (k + 1)) * (qX ^ ((k + 1) * (3 * (k + 1) - 1)) + qX ^ ((k + 1) * (3 * (k + 1) + 1)))) ≤ 120 := by
    refine (l1_sum_le _ _).trans ?_
    calc _ ≤ ∑ _k ∈ Finset.range 60, 2 := Finset.sum_le_sum fun k _ =>
          (l1_mul_le _ _).trans (by
            rw [l1_C, show ((-1 : ℤ) ^ (k + 1)).natAbs = 1 by simp, one_mul]
            exact (l1_add_le _ _).trans (Nat.add_le_add (l1_X_pow_le _) (l1_X_pow_le _)))
      _ = 120 := by simp
  omega

private lemma l1_P4_poly : l1 P4_poly ≤ 85 := by
  unfold P4_poly
  refine (l1_add_le _ _).trans ?_
  rw [l1_one]
  have hs : l1 (∑ k ∈ Finset.range 42,
      PowerSeries.C ((-1 : ℤ) ^ (k + 1)) * (qX ^ (2 * (k + 1) * (3 * (k + 1) - 1)) + qX ^ (2 * (k + 1) * (3 * (k + 1) + 1)))) ≤ 84 := by
    refine (l1_sum_le _ _).trans ?_
    calc _ ≤ ∑ _k ∈ Finset.range 42, 2 := Finset.sum_le_sum fun k _ =>
          (l1_mul_le _ _).trans (by
            rw [l1_C, show ((-1 : ℤ) ^ (k + 1)).natAbs = 1 by simp, one_mul]
            exact (l1_add_le _ _).trans (Nat.add_le_add (l1_X_pow_le _) (l1_X_pow_le _)))
      _ = 84 := by simp
  omega

private lemma l1_Psi_poly : l1 Psi_poly ≤ 142 := by
  unfold Psi_poly
  refine (l1_sum_le _ _).trans ?_
  calc _ ≤ ∑ _k ∈ Finset.range 142, 1 := Finset.sum_le_sum fun k _ => l1_X_pow_le _
    _ = 142 := by simp

-- Coefficient bounds extracted from kernel bitwise checks
private lemma D_raw384_lt : D_raw384 < Mfin := by
  have := Nat.blt_eq.mp check_D_lt; rwa [maskB_add_one] at this

private lemma GR_raw384_lt : GR_raw384 < Mfin := by
  have := Nat.blt_eq.mp check_GR_lt; rwa [maskB_add_one] at this

private lemma H2_sub_le : onesB ≤ H2_raw384 := Nat.ble_eq.mp check_H2_sub_ok

private lemma H2_sub_lt : H2_raw384 - onesB < Mfin := by
  have := Nat.blt_eq.mp check_H2_sub_lt; rwa [maskB_add_one] at this

private lemma coeff_D_poly_bounds : ∀ i < Nfin, 0 ≤ PowerSeries.coeff (R := ℤ) i D_poly ∧ PowerSeries.coeff (R := ℤ) i D_poly < (2 ^ 174 : ℤ) := by
  intro i hi
  rw [D_poly, coeff_polyOfNat hi]
  exact ⟨Nat.cast_nonneg _, by exact_mod_cast slotB_lt_of_and_repB_zero (by decide) check_D_raw384 i hi⟩

private lemma coeff_GR_poly_bounds : ∀ i < Nfin, -1 ≤ PowerSeries.coeff (R := ℤ) i GR_poly ∧ PowerSeries.coeff (R := ℤ) i GR_poly < (2 ^ 176 : ℤ) := by
  intro i hi
  unfold GR_poly
  rw [map_sub, coeff_polyOfNat hi, map_sum]
  have h1 : ∑ j ∈ Finset.range Nfin, PowerSeries.coeff (R := ℤ) i (qX ^ j) = 1 := by
    rw [Finset.sum_eq_single i]
    · simp [qX, PowerSeries.coeff_X_pow]
    · intro j _ hj; simp [qX, PowerSeries.coeff_X_pow, hj.symm]
    · intro h; exact absurd (Finset.mem_range.mpr hi) h
  rw [h1]
  have hs := slotB_lt_of_and_repB_zero (by decide) check_GR_raw384 i hi
  have hsi : (slotB GR_raw384 i : ℤ) < 2 ^ 176 := by exact_mod_cast hs
  constructor <;> omega

private lemma coeff_X_poly_bounds : ∀ i < Nfin, (PowerSeries.coeff (R := ℤ) i X_poly).natAbs ≤ 256 := by
  intro i hi
  unfold X_poly
  rw [map_sub, coeff_polyOfNat hi, map_sum]
  have h256 : ∑ j ∈ Finset.range Nfin, PowerSeries.coeff (R := ℤ) i (PowerSeries.C (256 : ℤ) * qX ^ j) = 256 := by
    rw [Finset.sum_eq_single i]
    · simp [qX, PowerSeries.coeff_X_pow]
    · intro j _ hj; simp [qX, PowerSeries.coeff_X_pow, hj.symm]
    · intro h; exact absurd (Finset.mem_range.mpr hi) h
  rw [h256]
  have hs := slotB_lt_of_and_repB_zero (by decide) check_X_small i hi
  have : slotB (addB X_384 (mulB 256 onesB)) i < 512 := by simpa using hs
  omega

private lemma packPoly_GR_poly (hM : M = Mfin) : packPolyM M GR_poly = (GR_n384 : ZMod M) := by
  unfold GR_poly GR_n384
  rw [packPoly_sub, packPoly_polyOfNat hM GR_raw384_lt, cast_subB_le hM onesB_le_Mfin, packPoly_sum, cast_onesB]
  have hsum_eq : (∑ j ∈ Finset.range Nfin, packPolyM M (qX ^ j)) = ∑ j ∈ Finset.range Nfin, baseBM M ^ j :=
    Finset.sum_congr rfl fun j hj => by rw [Finset.mem_range] at hj; rw [packPoly_X_pow, ite_eq_left hj]
  rw [hsum_eq]

private lemma packPoly_X_poly (hM : M = Mfin) : packPolyM M X_poly = (X_384 : ZMod M) := by
  unfold X_poly
  rw [packPoly_sub, packPoly_polyOfNat hM (addB_lt _ _), cast_addB hM, cast_mulB hM, Nat.cast_ofNat,
    packPoly_sum, cast_onesB, Finset.mul_sum]
  rw [show (∑ j ∈ Finset.range Nfin, packPolyM M (PowerSeries.C (256 : ℤ) * qX ^ j)) =
      ∑ j ∈ Finset.range Nfin, (256 : ZMod M) * baseBM M ^ j from
    Finset.sum_congr rfl fun j hj => by
      rw [Finset.mem_range] at hj; rw [packPoly_mul hM, packPoly_C, packPoly_X_pow, ite_eq_left hj]; simp]
  ring

-- Unit cancellation mod `q ^ d`
private lemma eqMod_cancel_unit_left {d : ℕ} {u f g : PS} (hu : PowerSeries.coeff (R := ℤ) 0 u = 1)
    (h : EqMod d (u * f) (u * g)) : EqMod d f g := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk
    have heq := h k hk
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul] at heq
    have hsplit : ∀ v : PS,
        ∑ p ∈ Finset.antidiagonal k, PowerSeries.coeff (R := ℤ) p.1 u * PowerSeries.coeff (R := ℤ) p.2 v =
        PowerSeries.coeff (R := ℤ) k v +
          ∑ p ∈ (Finset.antidiagonal k).erase (0, k),
            PowerSeries.coeff (R := ℤ) p.1 u * PowerSeries.coeff (R := ℤ) p.2 v := by
      intro v
      rw [← Finset.add_sum_erase _ _ (Finset.mem_antidiagonal.mpr (by dsimp; omega) : (0, k) ∈ Finset.antidiagonal k), hu, one_mul]
    rw [hsplit f, hsplit g] at heq
    have htail :
        ∑ p ∈ (Finset.antidiagonal k).erase (0, k),
          PowerSeries.coeff (R := ℤ) p.1 u * PowerSeries.coeff (R := ℤ) p.2 f =
        ∑ p ∈ (Finset.antidiagonal k).erase (0, k),
          PowerSeries.coeff (R := ℤ) p.1 u * PowerSeries.coeff (R := ℤ) p.2 g := by
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [Finset.mem_erase, Finset.mem_antidiagonal] at hp
      have hp2 : p.2 < k := by
        by_contra hge; push Not at hge
        have : p.1 = 0 ∧ p.2 = k := by omega
        exact hp.1 (Prod.ext this.1 this.2)
      rw [ih p.2 hp2 (by omega)]
    omega

-- Truncation identities up to `Nfin - 1 = 9999`
private lemma eqMod_P_poly : EqMod (Nfin - 1) P_inf P_poly := by
  rw [euler_pentagonal_P]
  have hst : SumStable (fun j =>
      PowerSeries.C ((-1 : ℤ) ^ (j + 1)) *
        (qX ^ ((j + 1) * (3 * (j + 1) - 1)) + qX ^ ((j + 1) * (3 * (j + 1) + 1)))) := by
    intro j d hdj
    rw [PowerSeries.coeff_C_mul, map_add, qX, PowerSeries.coeff_X_pow, PowerSeries.coeff_X_pow]
    have h1 : d ≠ (j + 1) * (3 * (j + 1) - 1) := by
      have : j + 1 ≤ (j + 1) * (3 * (j + 1) - 1) := Nat.le_mul_of_pos_right _ (by omega); omega
    have h2 : d ≠ (j + 1) * (3 * (j + 1) + 1) := by nlinarith
    simp [h1, h2]
  intro k hk
  unfold P_poly
  rw [map_add, map_add, infSum_eqMod_sum_range hst (N := Nfin - 1) (M := Nfin) (by decide) k hk]
  refine congrArg (PowerSeries.coeff (R := ℤ) k 1 + ·) ?_; rw [map_sum, map_sum]
  symm; refine Finset.sum_subset (Finset.range_mono (by decide : 60 ≤ Nfin)) fun j _ hj => ?_
  rw [Finset.mem_range, not_lt] at hj
  rw [PowerSeries.coeff_C_mul, map_add, qX, PowerSeries.coeff_X_pow, PowerSeries.coeff_X_pow]
  have h1 : 10000 ≤ (j + 1) * (3 * (j + 1) - 1) := le_trans (by decide : 10000 ≤ 61 * 182) (Nat.mul_le_mul (by omega) (by omega))
  have h2 : 10000 ≤ (j + 1) * (3 * (j + 1) + 1) := by nlinarith
  have hklt : k < 10000 := by unfold Nfin at hk; omega
  simp [show k ≠ (j + 1) * (3 * (j + 1) - 1) by omega, show k ≠ (j + 1) * (3 * (j + 1) + 1) by omega]

private lemma eqMod_P4_poly : EqMod (Nfin - 1) P4_inf P4_poly := by
  rw [euler_pentagonal_P4]
  have hst : SumStable (fun j =>
      PowerSeries.C ((-1 : ℤ) ^ (j + 1)) *
        (qX ^ (2 * (j + 1) * (3 * (j + 1) - 1)) + qX ^ (2 * (j + 1) * (3 * (j + 1) + 1)))) := by
    intro j d hdj
    rw [PowerSeries.coeff_C_mul, map_add, qX, PowerSeries.coeff_X_pow, PowerSeries.coeff_X_pow]
    have h1 : d ≠ 2 * (j + 1) * (3 * (j + 1) - 1) := by
      have : j + 1 ≤ 2 * (j + 1) * (3 * (j + 1) - 1) := by
        have : 1 ≤ 2 * (3 * (j + 1) - 1) := by omega
        nlinarith
      omega
    have h2 : d ≠ 2 * (j + 1) * (3 * (j + 1) + 1) := by nlinarith
    simp [h1, h2]
  intro k hk
  unfold P4_poly
  rw [map_add, map_add, infSum_eqMod_sum_range hst (N := Nfin - 1) (M := Nfin) (by decide) k hk]
  refine congrArg (PowerSeries.coeff (R := ℤ) k 1 + ·) ?_; rw [map_sum, map_sum]
  symm; refine Finset.sum_subset (Finset.range_mono (by decide : 42 ≤ Nfin)) fun j _ hj => ?_
  rw [Finset.mem_range, not_lt] at hj
  rw [PowerSeries.coeff_C_mul, map_add, qX, PowerSeries.coeff_X_pow, PowerSeries.coeff_X_pow]
  have h1 : 10000 ≤ 2 * (j + 1) * (3 * (j + 1) - 1) := le_trans (by decide : 10000 ≤ 86 * 128) (Nat.mul_le_mul (by omega) (by omega))
  have h2 : 10000 ≤ 2 * (j + 1) * (3 * (j + 1) + 1) := by nlinarith
  have hklt : k < 10000 := by unfold Nfin at hk; omega
  simp [show k ≠ 2 * (j + 1) * (3 * (j + 1) - 1) by omega, show k ≠ 2 * (j + 1) * (3 * (j + 1) + 1) by omega]

private lemma eqMod_Psi_poly : EqMod (Nfin - 1) Psi Psi_poly := by
  have hst : SumStable (fun k => qX ^ (k * (k + 1) / 2)) := by
    intro k d hdk
    rw [qX, PowerSeries.coeff_X_pow]
    have hlt : d < k * (k + 1) / 2 := by
      have : 2 * (d + 1) ≤ k * (k + 1) := by nlinarith
      omega
    exact ite_eq_right (by omega)
  intro k hk
  unfold Psi Psi_poly
  rw [infSum_eqMod_sum_range hst (N := Nfin - 1) (M := Nfin) (by decide) k hk, map_sum, map_sum]
  symm; refine Finset.sum_subset (Finset.range_mono (by decide : 142 ≤ Nfin)) fun j _ hj => ?_
  rw [Finset.mem_range, not_lt] at hj
  have h1 : 142 * 143 ≤ j * (j + 1) := Nat.mul_le_mul hj (by omega)
  have hklt : k < 10000 := by unfold Nfin at hk; omega
  rw [qX, PowerSeries.coeff_X_pow, ite_eq_right (by omega)]

private lemma eqMod_r_poly : EqMod (Nfin - 1) (Z_poly 0 Lfin * R_ser) (r_poly 0 Lfin) := by
  intro k hk
  have hR_tr : EqMod (Nfin - 1) R_ser
      (∑ j ∈ Finset.range Lfin, PowerSeries.C ((-1 : ℤ) ^ j) * qX ^ (j * (j + 2)) * geom (-1) (2 * j + 1)) := by
    intro t ht
    rw [show R_ser = infSum _ from rfl, infSum_eqMod_sum_range sumStable_R_term (N := Nfin - 1) (M := Nfin) (by decide) t ht, map_sum, map_sum]
    symm; refine Finset.sum_subset (Finset.range_mono (by decide : Lfin ≤ Nfin)) fun j _ hj => ?_
    rw [Finset.mem_range, not_lt] at hj; unfold Lfin at hj; unfold Nfin at ht
    rw [mul_assoc, PowerSeries.coeff_C_mul, coeff_X_pow_mul_zero _ (by nlinarith), mul_zero]
  have hmul := eqMod_mul (eqMod_refl (Nfin - 1) (Z_poly 0 Lfin)) hR_tr
  rw [hmul k hk]
  congr 1
  rw [Finset.mul_sum]
  unfold r_poly
  rw [Nat.Ico_zero_eq_range]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hZsplit : Z_poly 0 Lfin = (1 + qX ^ (2 * j + 1)) * ∏ i ∈ (Finset.range Lfin).erase j, (1 + qX ^ (2 * i + 1)) := by
    unfold Z_poly; rw [Nat.Ico_zero_eq_range]
    exact (Finset.mul_prod_erase _ _ hj).symm
  have hcancel : (1 + qX ^ (2 * j + 1)) * geom (-1) (2 * j + 1) = 1 :=
    even_one_add_mul_geom_neg (2 * j + 1) (by omega)
  calc Z_poly 0 Lfin * (PowerSeries.C ((-1 : ℤ) ^ j) * qX ^ (j * (j + 2)) * geom (-1) (2 * j + 1))
      = PowerSeries.C ((-1 : ℤ) ^ j) * qX ^ (j * (j + 2)) *
        ((1 + qX ^ (2 * j + 1)) * geom (-1) (2 * j + 1)) *
        ∏ i ∈ (Finset.range Lfin).erase j, (1 + qX ^ (2 * i + 1)) := by rw [hZsplit]; ring
    _ = PowerSeries.C ((-1 : ℤ) ^ j) * qX ^ (j * (j + 2)) *
        ∏ i ∈ (Finset.range Lfin).erase j, (1 + qX ^ (2 * i + 1)) := by rw [hcancel, mul_one]

private lemma eqMod_a_poly : EqMod (Nfin - 1) (O_poly 0 Lfin * Z_poly 0 Lfin * A_ser) (a_poly 0 Lfin) := by
  intro k hk
  have hA_tr : EqMod (Nfin - 1) A_ser
      (∑ j ∈ Finset.range Lfin, PowerSeries.C ((-1 : ℤ) ^ j) * qX ^ (j * (j + 2)) *
        invQPochMon 1 1 2 j * geom 1 (4 * j + 2)) := by
    intro t ht
    rw [show A_ser = infSum _ from rfl, infSum_eqMod_sum_range sumStable_A_term (N := Nfin - 1) (M := Nfin) (by decide) t ht, map_sum, map_sum]
    symm; refine Finset.sum_subset (Finset.range_mono (by decide : Lfin ≤ Nfin)) fun j _ hj => ?_
    rw [Finset.mem_range, not_lt] at hj; unfold Lfin at hj; unfold Nfin at ht
    rw [mul_assoc, mul_assoc, PowerSeries.coeff_C_mul, coeff_X_pow_mul_zero _ (by nlinarith), mul_zero]
  have hmul := eqMod_mul (eqMod_refl (Nfin - 1) (O_poly 0 Lfin * Z_poly 0 Lfin)) hA_tr
  rw [hmul k hk]
  congr 1
  rw [Finset.mul_sum]
  unfold a_poly
  rw [Nat.Ico_zero_eq_range]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_range] at hj
  have hOsplit : O_poly 0 Lfin =
      O_poly 0 j * (1 - qX ^ (2 * j + 1)) * ∏ i ∈ Finset.Ico (j + 1) Lfin, (1 - qX ^ (2 * i + 1)) := by
    unfold O_poly
    rw [← Finset.prod_Ico_consecutive _ (Nat.zero_le j) (by omega : j ≤ Lfin),
      show Finset.Ico j Lfin = insert j (Finset.Ico (j + 1) Lfin) by ext t; simp [Finset.mem_Ico]; omega,
      Finset.prod_insert (by simp)]
    ring
  have hZsplit : Z_poly 0 Lfin = (1 + qX ^ (2 * j + 1)) * ∏ i ∈ (Finset.range Lfin).erase j, (1 + qX ^ (2 * i + 1)) := by
    unfold Z_poly; rw [Nat.Ico_zero_eq_range]
    exact (Finset.mul_prod_erase _ _ (Finset.mem_range.mpr hj)).symm
  have hOcancel : O_poly 0 j * invQPochMon 1 1 2 j = 1 := by
    unfold O_poly invQPochMon
    rw [Nat.Ico_zero_eq_range, ← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun i _ => ?_
    simpa [show 1 + 2 * i = 2 * i + 1 by ring] using even_one_sub_mul_geom_one (2 * i + 1) (by omega)
  have h4cancel : (1 - qX ^ (2 * j + 1)) * (1 + qX ^ (2 * j + 1)) * geom 1 (4 * j + 2) = 1 := by
    have hsq : (1 - qX ^ (2 * j + 1)) * (1 + qX ^ (2 * j + 1)) = 1 - qX ^ (4 * j + 2) := by
      have : (qX ^ (2 * j + 1)) ^ 2 = qX ^ (4 * j + 2) := by rw [← pow_mul]; congr 1; ring
      calc (1 - qX ^ (2 * j + 1)) * (1 + qX ^ (2 * j + 1)) = 1 - (qX ^ (2 * j + 1)) ^ 2 := by ring
        _ = 1 - qX ^ (4 * j + 2) := by rw [this]
    rw [hsq]; exact even_one_sub_mul_geom_one (4 * j + 2) (by omega)
  calc O_poly 0 Lfin * Z_poly 0 Lfin *
        (PowerSeries.C ((-1 : ℤ) ^ j) * qX ^ (j * (j + 2)) * invQPochMon 1 1 2 j * geom 1 (4 * j + 2))
      = PowerSeries.C ((-1 : ℤ) ^ j) * qX ^ (j * (j + 2)) *
        (O_poly 0 j * invQPochMon 1 1 2 j) *
        ((1 - qX ^ (2 * j + 1)) * (1 + qX ^ (2 * j + 1)) * geom 1 (4 * j + 2)) *
        (∏ i ∈ Finset.Ico (j + 1) Lfin, (1 - qX ^ (2 * i + 1))) *
        (∏ i ∈ (Finset.range Lfin).erase j, (1 + qX ^ (2 * i + 1))) := by rw [hOsplit, hZsplit]; ring
    _ = _ := by rw [hOcancel, h4cancel, mul_one, mul_one]

private lemma eqMod_b_poly : EqMod (Nfin - 1) (O_poly 0 Lfin * B_ser) (b_poly 0 Lfin) := by
  intro k hk
  have hB_tr : EqMod (Nfin - 1) B_ser
      (∑ j ∈ Finset.range Lfin, PowerSeries.C ((-1 : ℤ) ^ j) * qX ^ (j * (j + 2)) *
        invQPochMon 1 1 2 (j + 1)) := by
    intro t ht
    rw [show B_ser = infSum _ from rfl, infSum_eqMod_sum_range sumStable_B_term (N := Nfin - 1) (M := Nfin) (by decide) t ht, map_sum, map_sum]
    symm; refine Finset.sum_subset (Finset.range_mono (by decide : Lfin ≤ Nfin)) fun j _ hj => ?_
    rw [Finset.mem_range, not_lt] at hj; unfold Lfin at hj; unfold Nfin at ht
    rw [mul_assoc, PowerSeries.coeff_C_mul, coeff_X_pow_mul_zero _ (by nlinarith), mul_zero]
  have hmul := eqMod_mul (eqMod_refl (Nfin - 1) (O_poly 0 Lfin)) hB_tr
  rw [hmul k hk]
  congr 1
  rw [Finset.mul_sum]
  unfold b_poly
  rw [Nat.Ico_zero_eq_range]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_range] at hj
  have hOsplit : O_poly 0 Lfin =
      O_poly 0 (j + 1) * ∏ i ∈ Finset.Ico (j + 1) Lfin, (1 - qX ^ (2 * i + 1)) := by
    unfold O_poly; exact (Finset.prod_Ico_consecutive _ (Nat.zero_le (j + 1)) (by omega)).symm
  have hOcancel : O_poly 0 (j + 1) * invQPochMon 1 1 2 (j + 1) = 1 := by
    unfold O_poly invQPochMon
    rw [Nat.Ico_zero_eq_range, ← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun i _ => ?_
    simpa [show 1 + 2 * i = 2 * i + 1 by ring] using even_one_sub_mul_geom_one (2 * i + 1) (by omega)
  calc O_poly 0 Lfin *
        (PowerSeries.C ((-1 : ℤ) ^ j) * qX ^ (j * (j + 2)) * invQPochMon 1 1 2 (j + 1))
      = PowerSeries.C ((-1 : ℤ) ^ j) * qX ^ (j * (j + 2)) *
        (O_poly 0 (j + 1) * invQPochMon 1 1 2 (j + 1)) *
        (∏ i ∈ Finset.Ico (j + 1) Lfin, (1 - qX ^ (2 * i + 1))) := by rw [hOsplit]; ring
    _ = _ := by rw [hOcancel, mul_one]

private lemma coeff_zero_O_poly : PowerSeries.coeff (R := ℤ) 0 (O_poly 0 Lfin) = 1 := by
  unfold O_poly; rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_prod]
  refine Finset.prod_eq_one fun k _ => ?_
  rw [map_sub, map_one, map_pow, show qX = PowerSeries.X from rfl, PowerSeries.constantCoeff_X, zero_pow (by omega), sub_zero]

private lemma coeff_zero_Z_poly : PowerSeries.coeff (R := ℤ) 0 (Z_poly 0 Lfin) = 1 := by
  unfold Z_poly; rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_prod]
  refine Finset.prod_eq_one fun k _ => ?_
  rw [map_add, map_one, map_pow, show qX = PowerSeries.X from rfl, PowerSeries.constantCoeff_X, zero_pow (by omega), add_zero]

private lemma coeff_zero_P_inf : PowerSeries.coeff (R := ℤ) 0 P_inf = 1 := by
  have := eqMod_P_poly 0 (by decide)
  rw [this]; unfold P_poly
  rw [map_add, PowerSeries.coeff_one, ite_eq_left rfl, map_sum,
    Finset.sum_eq_zero fun k _ => by
      rw [PowerSeries.coeff_C_mul, map_add, qX, PowerSeries.coeff_X_pow, PowerSeries.coeff_X_pow]
      have h1 : 0 ≠ (k + 1) * (3 * (k + 1) - 1) := by have : 1 ≤ (k + 1) * (3 * (k + 1) - 1) := Nat.mul_pos (by omega) (by omega); omega
      have h2 : 0 ≠ (k + 1) * (3 * (k + 1) + 1) := by nlinarith
      simp [h1, h2],
    add_zero]

private lemma coeff_zero_D_inf : PowerSeries.coeff (R := ℤ) 0 D_inf = 1 := by
  have h := P_inf_mul_D_inf
  have h0 := congrArg (PowerSeries.coeff (R := ℤ) 0) h
  rw [PowerSeries.coeff_mul, (show Finset.antidiagonal 0 = {(0, 0)} by decide), Finset.sum_singleton, coeff_zero_P_inf, one_mul] at h0
  have hP4 : PowerSeries.coeff (R := ℤ) 0 P4_inf = 1 := by
    have := eqMod_P4_poly 0 (by decide)
    rw [this]; unfold P4_poly
    rw [map_add, PowerSeries.coeff_one, ite_eq_left rfl, map_sum,
      Finset.sum_eq_zero fun k _ => by
        rw [PowerSeries.coeff_C_mul, map_add, qX, PowerSeries.coeff_X_pow, PowerSeries.coeff_X_pow]
        have h1 : 0 ≠ 2 * (k + 1) * (3 * (k + 1) - 1) := by have : 1 ≤ 2 * (k + 1) * (3 * (k + 1) - 1) := Nat.mul_pos (by omega) (by omega); omega
        have h2 : 0 ≠ 2 * (k + 1) * (3 * (k + 1) + 1) := by nlinarith
        simp [h1, h2],
      add_zero]
  rw [hP4] at h0; exact h0

-- Step 1: H2p = 1 + polyOfNat (H2_raw384 - onesB)
private noncomputable def H2p : PS :=
  polyOfNat (H2_raw384 - onesB) + ∑ j ∈ Finset.range Nfin, qX ^ j

private lemma step1_H2p_bounds : ∀ n < Nfin,
    1 ≤ PowerSeries.coeff (R := ℤ) n H2p ∧
    PowerSeries.coeff (R := ℤ) n H2p ≤ (2 ^ 177 : ℤ) := by
  intro n hn
  unfold H2p
  rw [map_add, coeff_polyOfNat hn, map_sum]
  have h1 : ∑ j ∈ Finset.range Nfin, PowerSeries.coeff (R := ℤ) n (qX ^ j) = 1 := by
    rw [Finset.sum_eq_single n]
    · simp [qX, PowerSeries.coeff_X_pow]
    · intro j _ hj; simp [qX, PowerSeries.coeff_X_pow, hj.symm]
    · intro h; exact absurd (Finset.mem_range.mpr hn) h
  rw [h1]
  have hs := slotB_lt_of_and_repB_zero (by decide) check_H2_ge_1 n hn
  have hsi : (slotB (H2_raw384 - onesB) n : ℤ) < 2 ^ 177 := by exact_mod_cast hs
  constructor <;> omega

private lemma step1_pack_H2p (hM : M = Mfin) : packPolyM M H2p = (H2_raw384 : ZMod M) := by
  unfold H2p
  rw [packPoly_add, packPoly_polyOfNat hM H2_sub_lt, packPoly_sum]
  have hones : ∑ j ∈ Finset.range Nfin, packPolyM M (qX ^ j) = (onesB : ZMod M) := by
    rw [cast_onesB]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj; rw [packPoly_X_pow, ite_eq_left hj]
  rw [hones, ← Nat.cast_add, Nat.sub_add_cancel H2_sub_le]

-- Step 3: D_poly ≡ D_inf
private lemma step3_D_eq (hM : M = Mfin) : EqMod (Nfin - 1) D_poly D_inf := by
  have hpack : packPolyM M (P_poly * D_poly) = packPolyM M P4_poly := by
    rw [packPoly_mul hM, ← cast_P_nat hM, D_poly, packPoly_polyOfNat hM D_raw384_lt, ← cast_mulB hM,
      check_stage2_D, cast_P4_nat hM]
  have hPD_natAbs : ∀ k < Nfin,
      |PowerSeries.coeff (R := ℤ) k (P_poly * D_poly) - PowerSeries.coeff (R := ℤ) k P4_poly| < (2 ^ Bb : ℤ) := by
    intro k hk
    have h1 : (PowerSeries.coeff (R := ℤ) k (P_poly * D_poly)).natAbs ≤ l1 P_poly * 2 ^ 174 := by
      rw [PowerSeries.coeff_mul]
      calc _ ≤ ∑ p ∈ Finset.antidiagonal k, (PowerSeries.coeff (R := ℤ) p.1 P_poly).natAbs * 2 ^ 174 :=
            (Int.natAbs_sum_le _ _).trans ((Finset.sum_congr rfl fun _ _ => Int.natAbs_mul _ _).le.trans
              (Finset.sum_le_sum fun p hp => Nat.mul_le_mul_left _ (by
                rw [Finset.mem_antidiagonal] at hp
                have hb := coeff_D_poly_bounds p.2 (by omega)
                exact Int.ofNat_le.mp (by rw [Int.natCast_natAbs, abs_of_nonneg hb.1]; simpa only [Nat.cast_pow, Nat.cast_ofNat] using hb.2.le))))
        _ = (∑ p ∈ Finset.antidiagonal k, (PowerSeries.coeff (R := ℤ) p.1 P_poly).natAbs) * 2 ^ 174 :=
            (Finset.sum_mul ..).symm
        _ ≤ l1 P_poly * 2 ^ 174 := by
            refine Nat.mul_le_mul_right _ ?_
            have hmap : Finset.image Prod.fst (Finset.antidiagonal k) ⊆ Finset.range Nfin := by
              intro i hi; rcases Finset.mem_image.mp hi with ⟨p, hp, rfl⟩
              rw [Finset.mem_antidiagonal] at hp; exact Finset.mem_range.mpr (by omega)
            calc _ = ∑ i ∈ Finset.image Prod.fst (Finset.antidiagonal k), (PowerSeries.coeff (R := ℤ) i P_poly).natAbs := by
                  symm; refine Finset.sum_image fun p1 hp1 p2 hp2 heq => ?_
                  rw [Finset.mem_coe, Finset.mem_antidiagonal] at hp1 hp2; exact Prod.ext heq (by omega)
              _ ≤ _ := Finset.sum_le_sum_of_subset hmap
    have h2 : (PowerSeries.coeff (R := ℤ) k P4_poly).natAbs ≤ l1 P4_poly := coeff_natAbs_le_l1 hk
    have hP := l1_P_poly; have hP4 := l1_P4_poly
    have hsum : l1 P_poly * 2 ^ 174 + l1 P4_poly < 2 ^ Bb := by
      have hstep : l1 P_poly * 2 ^ 174 + l1 P4_poly ≤ 121 * 2 ^ 174 + 85 :=
        Nat.add_le_add (Nat.mul_le_mul_right _ hP) hP4
      refine lt_of_le_of_lt hstep ?_
      have h182 : 121 * 2 ^ 174 + 85 < 2 ^ 182 := by
        calc 121 * 2 ^ 174 + 85 ≤ 121 * 2 ^ 174 + 2 ^ 174 :=
              Nat.add_le_add_left (le_trans (by decide : 85 ≤ 2 ^ 7) (Nat.pow_le_pow_right (by decide) (by decide : 7 ≤ 174))) _
          _ = 122 * 2 ^ 174 := by ring
          _ < 2 ^ 8 * 2 ^ 174 := Nat.mul_lt_mul_of_pos_right (by decide) (by positivity)
          _ = 2 ^ 182 := by rw [← pow_add]
      exact lt_trans h182 (Nat.pow_lt_pow_right (by decide) (show 182 < Bb by decide))
    have hnat : ((PowerSeries.coeff (R := ℤ) k (P_poly * D_poly) - PowerSeries.coeff (R := ℤ) k P4_poly).natAbs) < 2 ^ Bb :=
      lt_of_le_of_lt ((Int.natAbs_sub_le _ _).trans (Nat.add_le_add h1 h2)) hsum
    have hz : ((PowerSeries.coeff (R := ℤ) k (P_poly * D_poly) - PowerSeries.coeff (R := ℤ) k P4_poly).natAbs : ℤ) < ((2 ^ Bb : ℕ) : ℤ) := by
      exact_mod_cast hnat
    simpa only [Int.natCast_natAbs, Nat.cast_pow, Nat.cast_ofNat] using hz
  have hPD : EqMod (Nfin - 1) (P_poly * D_poly) P4_poly := eqMod_of_packPoly_eq hM hpack hPD_natAbs
  have hPD' : EqMod (Nfin - 1) (P_inf * D_poly) (P_inf * D_inf) := fun k hk => by
    rw [P_inf_mul_D_inf, eqMod_mul eqMod_P_poly (eqMod_refl _ _) k hk, hPD k hk, ← eqMod_P4_poly k hk]
  exact eqMod_cancel_unit_left coeff_zero_P_inf hPD'

-- Step 4: GR_poly ≡ G_ser * R_ser
private lemma step4_GR_eq (hM : M = Mfin) : EqMod (Nfin - 1) GR_poly (G_ser * R_ser) := by
  have hD_eq := step3_D_eq hM
  have ⟨_, hr_cast⟩ := cast_treeRF hM 8 0 Lfin (by decide) (by decide)
  have ⟨_, hZ_cast, _, _⟩ := cast_treeABF hM 8 0 Lfin (by decide) (by decide)
  have hpack : packPolyM M (Z_poly 0 Lfin * GR_poly) = packPolyM M (D_poly * Psi_poly * r_poly 0 Lfin) := by
    rw [packPoly_mul hM, packPoly_mul hM, packPoly_mul hM, ← hZ_cast, packPoly_GR_poly hM,
      D_poly, packPoly_polyOfNat hM D_raw384_lt, ← cast_Psi_nat hM, ← hr_cast, ← cast_mulB hM, ← cast_mulB hM, ← cast_mulB hM,
      check_stage2_GR]
  have hbd : ∀ k < Nfin,
      |PowerSeries.coeff (R := ℤ) k (Z_poly 0 Lfin * GR_poly) -
        PowerSeries.coeff (R := ℤ) k (D_poly * Psi_poly * r_poly 0 Lfin)| < (2 ^ Bb : ℤ) := by
    intro k hk
    have h1 : (PowerSeries.coeff (R := ℤ) k (Z_poly 0 Lfin * GR_poly)).natAbs ≤ l1 (Z_poly 0 Lfin) * 2 ^ 176 := by
      rw [PowerSeries.coeff_mul]
      calc _ ≤ ∑ p ∈ Finset.antidiagonal k, (PowerSeries.coeff (R := ℤ) p.1 (Z_poly 0 Lfin)).natAbs * 2 ^ 176 :=
            (Int.natAbs_sum_le _ _).trans ((Finset.sum_congr rfl fun _ _ => Int.natAbs_mul _ _).le.trans
              (Finset.sum_le_sum fun p hp => Nat.mul_le_mul_left _ (by
                rw [Finset.mem_antidiagonal] at hp
                have hb := coeff_GR_poly_bounds p.2 (by omega)
                exact Int.ofNat_le.mp (by rw [Int.natCast_natAbs, abs_le]; exact ⟨le_trans (neg_le_neg (by simpa only [Nat.cast_pow, Nat.cast_ofNat] using (by exact_mod_cast (Nat.one_le_two_pow : 1 ≤ 2 ^ 176) : (1 : ℤ) ≤ ((2 ^ 176 : ℕ) : ℤ)))) (by simpa only [Nat.cast_pow, Nat.cast_ofNat] using hb.1), by simpa only [Nat.cast_pow, Nat.cast_ofNat] using hb.2.le⟩))))
        _ = (∑ p ∈ Finset.antidiagonal k, (PowerSeries.coeff (R := ℤ) p.1 (Z_poly 0 Lfin)).natAbs) * 2 ^ 176 :=
            (Finset.sum_mul ..).symm
        _ ≤ l1 (Z_poly 0 Lfin) * 2 ^ 176 := by
            refine Nat.mul_le_mul_right _ ?_
            have hmap : Finset.image Prod.fst (Finset.antidiagonal k) ⊆ Finset.range Nfin := by
              intro i hi; rcases Finset.mem_image.mp hi with ⟨p, hp, rfl⟩
              rw [Finset.mem_antidiagonal] at hp; exact Finset.mem_range.mpr (by omega)
            calc _ = ∑ i ∈ Finset.image Prod.fst (Finset.antidiagonal k), (PowerSeries.coeff (R := ℤ) i (Z_poly 0 Lfin)).natAbs := by
                  symm; refine Finset.sum_image fun p1 hp1 p2 hp2 heq => ?_
                  rw [Finset.mem_coe, Finset.mem_antidiagonal] at hp1 hp2; exact Prod.ext heq (by omega)
              _ ≤ _ := Finset.sum_le_sum_of_subset hmap
    have hDPsi : ∀ i < Nfin, (PowerSeries.coeff (R := ℤ) i (D_poly * Psi_poly)).natAbs ≤ l1 Psi_poly * 2 ^ 174 := by
      intro i hi; rw [PowerSeries.coeff_mul]
      calc _ ≤ ∑ p ∈ Finset.antidiagonal i, 2 ^ 174 * (PowerSeries.coeff (R := ℤ) p.2 Psi_poly).natAbs :=
            (Int.natAbs_sum_le _ _).trans ((Finset.sum_congr rfl fun _ _ => Int.natAbs_mul _ _).le.trans
              (Finset.sum_le_sum fun p hp => Nat.mul_le_mul_right _ (by
                rw [Finset.mem_antidiagonal] at hp
                have hb := coeff_D_poly_bounds p.1 (by omega)
                exact Int.ofNat_le.mp (by rw [Int.natCast_natAbs, abs_of_nonneg hb.1]; simpa only [Nat.cast_pow, Nat.cast_ofNat] using hb.2.le))))
        _ = (∑ p ∈ Finset.antidiagonal i, (PowerSeries.coeff (R := ℤ) p.2 Psi_poly).natAbs) * 2 ^ 174 := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => mul_comm _ _
        _ ≤ l1 Psi_poly * 2 ^ 174 := by
            refine Nat.mul_le_mul_right _ ?_
            have hmap : Finset.image Prod.snd (Finset.antidiagonal i) ⊆ Finset.range Nfin := by
              intro j hj; rcases Finset.mem_image.mp hj with ⟨p, hp, rfl⟩
              rw [Finset.mem_antidiagonal] at hp; exact Finset.mem_range.mpr (by omega)
            calc _ = ∑ j ∈ Finset.image Prod.snd (Finset.antidiagonal i), (PowerSeries.coeff (R := ℤ) j Psi_poly).natAbs := by
                  symm; refine Finset.sum_image fun p1 hp1 p2 hp2 heq => ?_
                  rw [Finset.mem_coe, Finset.mem_antidiagonal] at hp1 hp2; exact Prod.ext (by omega) heq
              _ ≤ _ := Finset.sum_le_sum_of_subset hmap
    have h2 : (PowerSeries.coeff (R := ℤ) k (D_poly * Psi_poly * r_poly 0 Lfin)).natAbs ≤
        l1 (r_poly 0 Lfin) * (l1 Psi_poly * 2 ^ 174) := by
      rw [PowerSeries.coeff_mul]
      calc _ ≤ ∑ p ∈ Finset.antidiagonal k, (l1 Psi_poly * 2 ^ 174) * (PowerSeries.coeff (R := ℤ) p.2 (r_poly 0 Lfin)).natAbs :=
            (Int.natAbs_sum_le _ _).trans ((Finset.sum_congr rfl fun _ _ => Int.natAbs_mul _ _).le.trans
              (Finset.sum_le_sum fun p hp => Nat.mul_le_mul_right _ (by
                rw [Finset.mem_antidiagonal] at hp; exact hDPsi p.1 (by omega))))
        _ = (∑ p ∈ Finset.antidiagonal k, (PowerSeries.coeff (R := ℤ) p.2 (r_poly 0 Lfin)).natAbs) * (l1 Psi_poly * 2 ^ 174) := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => mul_comm _ _
        _ ≤ l1 (r_poly 0 Lfin) * (l1 Psi_poly * 2 ^ 174) := by
            refine Nat.mul_le_mul_right _ ?_
            have hmap : Finset.image Prod.snd (Finset.antidiagonal k) ⊆ Finset.range Nfin := by
              intro j hj; rcases Finset.mem_image.mp hj with ⟨p, hp, rfl⟩
              rw [Finset.mem_antidiagonal] at hp; exact Finset.mem_range.mpr (by omega)
            calc _ = ∑ j ∈ Finset.image Prod.snd (Finset.antidiagonal k), (PowerSeries.coeff (R := ℤ) j (r_poly 0 Lfin)).natAbs := by
                  symm; refine Finset.sum_image fun p1 hp1 p2 hp2 heq => ?_
                  rw [Finset.mem_coe, Finset.mem_antidiagonal] at hp1 hp2; exact Prod.ext (by omega) heq
              _ ≤ _ := Finset.sum_le_sum_of_subset hmap
    have hZ := l1_Z_poly 0 Lfin; have hr := l1_r_poly_Lfin; have hPsi := l1_Psi_poly
    have htot : l1 (Z_poly 0 Lfin) * 2 ^ 176 + l1 (r_poly 0 Lfin) * (l1 Psi_poly * 2 ^ 174) < 2 ^ Bb := by
      have hstep : l1 (Z_poly 0 Lfin) * 2 ^ 176 + l1 (r_poly 0 Lfin) * (l1 Psi_poly * 2 ^ 174) ≤
          2 ^ Lfin * 2 ^ 176 + (Lfin * 2 ^ Lfin) * (142 * 2 ^ 174) :=
        Nat.add_le_add (Nat.mul_le_mul_right _ (by simpa using hZ))
          (Nat.mul_le_mul hr (Nat.mul_le_mul_right _ hPsi))
      refine lt_of_le_of_lt hstep ?_
      have h176 : (2 ^ 176 : ℕ) = 4 * 2 ^ 174 := by
        rw [show (176 : ℕ) = 2 + 174 by decide, pow_add]; norm_num
      have h14 : 4 + Lfin * 142 < 2 ^ 14 := by decide
      have hmul : 2 ^ Lfin * 2 ^ 176 + Lfin * 2 ^ Lfin * (142 * 2 ^ 174) < 2 ^ Lfin * 2 ^ 174 * 2 ^ 14 := by
        rw [show 2 ^ Lfin * 2 ^ 176 + Lfin * 2 ^ Lfin * (142 * 2 ^ 174) = 2 ^ Lfin * 2 ^ 174 * (4 + Lfin * 142) by rw [h176]; ring]
        exact Nat.mul_lt_mul_of_pos_left h14 (by positivity)
      have hpow : ∀ m : ℕ, m = Lfin → 2 ^ m * 2 ^ 174 * 2 ^ 14 < 2 ^ Bb := fun m hm => by
        rw [← pow_add, ← pow_add]
        exact Nat.pow_lt_pow_right (by decide) (by subst hm; decide)
      exact lt_trans hmul (hpow Lfin rfl)
    have hnat : ((PowerSeries.coeff (R := ℤ) k (Z_poly 0 Lfin * GR_poly) - PowerSeries.coeff (R := ℤ) k (D_poly * Psi_poly * r_poly 0 Lfin)).natAbs) < 2 ^ Bb :=
      lt_of_le_of_lt ((Int.natAbs_sub_le _ _).trans (Nat.add_le_add h1 h2)) htot
    have hz : ((PowerSeries.coeff (R := ℤ) k (Z_poly 0 Lfin * GR_poly) - PowerSeries.coeff (R := ℤ) k (D_poly * Psi_poly * r_poly 0 Lfin)).natAbs : ℤ) < ((2 ^ Bb : ℕ) : ℤ) := by
      exact_mod_cast hnat
    simpa only [Int.natCast_natAbs, Nat.cast_pow, Nat.cast_ofNat] using hz
  have heq := eqMod_of_packPoly_eq hM hpack hbd
  have hZGR : EqMod (Nfin - 1) (Z_poly 0 Lfin * GR_poly) (Z_poly 0 Lfin * (G_ser * R_ser)) := by
    intro k hk
    rw [heq k hk]
    have h1 := eqMod_mul (eqMod_mul hD_eq (eqMod_refl (Nfin - 1) Psi_poly)) (eqMod_refl (Nfin - 1) (r_poly 0 Lfin)) k hk
    rw [h1]
    have h1b := eqMod_mul (eqMod_mul (eqMod_refl (Nfin - 1) D_inf) eqMod_Psi_poly) (eqMod_refl (Nfin - 1) (r_poly 0 Lfin)) k hk
    rw [← h1b]
    have h2 := eqMod_mul (eqMod_refl (Nfin - 1) (D_inf * Psi)) eqMod_r_poly k hk
    rw [show D_inf * Psi * (Z_poly 0 Lfin * R_ser) = Z_poly 0 Lfin * (G_ser * R_ser) by unfold G_ser; ring] at h2
    exact h2.symm
  exact eqMod_cancel_unit_left coeff_zero_Z_poly hZGR

-- Step 5: X_poly ≡ D_poly * H2p - 4 * D_poly * GR_poly
private lemma step5_X_def (hM : M = Mfin) :
    EqMod (Nfin - 1) X_poly (D_poly * H2p - PowerSeries.C (4 : ℤ) * (D_poly * GR_poly)) := by
  have hpack : packPolyM M X_poly = packPolyM M (D_poly * H2p - PowerSeries.C (4 : ℤ) * (D_poly * GR_poly)) := by
    rw [packPoly_X_poly hM, packPoly_sub, packPoly_mul hM, packPoly_mul hM, packPoly_mul hM, packPoly_C,
      D_poly, packPoly_polyOfNat hM D_raw384_lt, step1_pack_H2p hM, packPoly_GR_poly hM]
    unfold X_384
    rw [cast_subB_le hM (mulB_lt _ _).le, cast_mulB hM, cast_mulB hM, cast_mulB hM]
    simp
  have hbd : ∀ k < Nfin,
      |PowerSeries.coeff (R := ℤ) k X_poly -
        PowerSeries.coeff (R := ℤ) k (D_poly * H2p - PowerSeries.C (4 : ℤ) * (D_poly * GR_poly))| < (2 ^ Bb : ℤ) := by
    intro k hk
    have h1 := coeff_X_poly_bounds k hk
    have hDH2 := abs_coeff_mul_le_of_bound (Bf := 2 ^ 174) (Bg := 2 ^ 177)
      (fun i hi => by have h := coeff_D_poly_bounds i hi; exact Int.ofNat_le.mp (by rw [Int.natCast_natAbs, abs_of_nonneg h.1]; simpa only [Nat.cast_pow, Nat.cast_ofNat] using h.2.le))
      (fun i hi => by have h := step1_H2p_bounds i hi; exact Int.ofNat_le.mp (by rw [Int.natCast_natAbs, abs_of_nonneg (le_trans (by decide) h.1)]; simpa only [Nat.cast_pow, Nat.cast_ofNat] using h.2)) k hk
    have hDGR := abs_coeff_mul_le_of_bound (Bf := 2 ^ 174) (Bg := 2 ^ 176)
      (fun i hi => by have h := coeff_D_poly_bounds i hi; exact Int.ofNat_le.mp (by rw [Int.natCast_natAbs, abs_of_nonneg h.1]; simpa only [Nat.cast_pow, Nat.cast_ofNat] using h.2.le))
      (fun i hi => by have h := coeff_GR_poly_bounds i hi; exact Int.ofNat_le.mp (by rw [Int.natCast_natAbs, abs_le]; exact ⟨le_trans (neg_le_neg (by simpa only [Nat.cast_pow, Nat.cast_ofNat] using (by exact_mod_cast (Nat.one_le_two_pow : 1 ≤ 2 ^ 176) : (1 : ℤ) ≤ ((2 ^ 176 : ℕ) : ℤ)))) (by simpa only [Nat.cast_pow, Nat.cast_ofNat] using h.1), by simpa only [Nat.cast_pow, Nat.cast_ofNat] using h.2.le⟩)) k hk
    have hsub_bd : (PowerSeries.coeff (R := ℤ) k (D_poly * H2p - PowerSeries.C (4 : ℤ) * (D_poly * GR_poly))).natAbs ≤
        Nfin * 2 ^ 174 * 2 ^ 177 + 4 * (Nfin * 2 ^ 174 * 2 ^ 176) := by
      rw [map_sub, PowerSeries.coeff_C_mul]
      exact (Int.natAbs_sub_le _ _).trans (Nat.add_le_add hDH2 (by
        rw [Int.natAbs_mul]; exact Nat.mul_le_mul_left 4 hDGR))
    have htot : 256 + (Nfin * 2 ^ 174 * 2 ^ 177 + 4 * (Nfin * 2 ^ 174 * 2 ^ 176)) < 2 ^ Bb := by
      have hNfin : Nfin = 10000 := rfl
      have hle : 256 + (Nfin * 2 ^ 174 * 2 ^ 177 + 4 * (Nfin * 2 ^ 174 * 2 ^ 176)) ≤ 2 ^ 174 * 2 ^ 177 * 60000 := by
        have h1' : 256 ≤ 2 ^ 174 * 2 ^ 177 := Nat.le_trans (by decide : 256 ≤ 2 ^ 174) (Nat.le_mul_of_pos_right _ (by positivity))
        have h2' : 4 * (Nfin * 2 ^ 174 * 2 ^ 176) = 20000 * (2 ^ 174 * 2 ^ 177) := by
          rw [hNfin, show (2 ^ 177 : ℕ) = 2 * 2 ^ 176 by rw [pow_succ']]; ring
        rw [h2', hNfin]; linarith
      have h16 : 2 ^ 174 * 2 ^ 177 * 60000 < 2 ^ 174 * 2 ^ 177 * 2 ^ 16 :=
        Nat.mul_lt_mul_of_pos_left (by decide) (by positivity)
      have hpow : ∀ m : ℕ, m = 174 → 2 ^ m * 2 ^ 177 * 2 ^ 16 < 2 ^ Bb := fun m hm => by
        rw [← pow_add, ← pow_add]
        exact Nat.pow_lt_pow_right (by decide) (by subst hm; decide)
      exact lt_trans (lt_of_le_of_lt hle h16) (hpow 174 rfl)
    have hnat : ((PowerSeries.coeff (R := ℤ) k X_poly - PowerSeries.coeff (R := ℤ) k (D_poly * H2p - PowerSeries.C (4 : ℤ) * (D_poly * GR_poly))).natAbs) < 2 ^ Bb :=
      lt_of_le_of_lt ((Int.natAbs_sub_le _ _).trans (Nat.add_le_add h1 hsub_bd)) htot
    have hz : ((PowerSeries.coeff (R := ℤ) k X_poly - PowerSeries.coeff (R := ℤ) k (D_poly * H2p - PowerSeries.C (4 : ℤ) * (D_poly * GR_poly))).natAbs : ℤ) < ((2 ^ Bb : ℕ) : ℤ) := by
      exact_mod_cast hnat
    simpa only [Int.natCast_natAbs, Nat.cast_pow, Nat.cast_ofNat] using hz
  exact eqMod_of_packPoly_eq hM hpack hbd

-- Step 6: O_L * Z_L * X_poly ≡ P_poly * Z_L * b_L - 4 * P4_poly * a_L
private lemma step6_X_eq (hM : M = Mfin) :
    EqMod (Nfin - 1) X_poly (P_inf * B_ser - PowerSeries.C (4 : ℤ) * (P4_inf * A_ser)) := by
  have ⟨hO_cast, hZ_cast, ha_cast, hb_cast⟩ := cast_treeABF hM 8 0 Lfin (by decide) (by decide)
  have hpack : packPolyM M (O_poly 0 Lfin * Z_poly 0 Lfin * X_poly) =
      packPolyM M (P_poly * (Z_poly 0 Lfin * b_poly 0 Lfin) - PowerSeries.C (4 : ℤ) * (P4_poly * a_poly 0 Lfin)) := by
    rw [packPoly_mul hM, packPoly_mul hM, packPoly_sub, packPoly_mul hM, packPoly_mul hM, packPoly_mul hM, packPoly_mul hM, packPoly_C,
      ← hO_cast, ← hZ_cast, packPoly_X_poly hM, ← cast_P_nat hM, ← hb_cast, ← cast_P4_nat hM, ← ha_cast]
    rw [← cast_mulB hM, ← cast_mulB hM, check_X_eq, cast_subB_le hM (mulB_lt _ _).le,
      cast_mulB hM, cast_mulB hM, cast_mulB hM, cast_mulB hM]
    simp
  have hlhs_l1 : l1 (O_poly 0 Lfin * Z_poly 0 Lfin * X_poly) ≤ 2 ^ Lfin * 2 ^ Lfin * (Nfin * 256) := by
    have hX_l1 : l1 X_poly ≤ Nfin * 256 := by
      unfold l1
      calc _ ≤ ∑ _i ∈ Finset.range Nfin, 256 := Finset.sum_le_sum fun i hi =>
            coeff_X_poly_bounds i (Finset.mem_range.mp hi)
        _ = Nfin * 256 := by simp
    exact (l1_mul_le _ _).trans (Nat.mul_le_mul ((l1_mul_le _ _).trans
      (Nat.mul_le_mul (by simpa using l1_O_poly 0 Lfin) (by simpa using l1_Z_poly 0 Lfin))) hX_l1)
  have hrhs_l1 : l1 (P_poly * (Z_poly 0 Lfin * b_poly 0 Lfin) - PowerSeries.C (4 : ℤ) * (P4_poly * a_poly 0 Lfin)) ≤
      121 * (2 ^ Lfin * (Lfin * 2 ^ Lfin)) + 4 * (85 * (Lfin * 2 ^ (2 * Lfin))) := by
    refine (l1_sub_le _ _).trans (Nat.add_le_add ?_ ?_)
    · exact (l1_mul_le _ _).trans (Nat.mul_le_mul l1_P_poly ((l1_mul_le _ _).trans
        (Nat.mul_le_mul (by simpa using l1_Z_poly 0 Lfin) l1_b_poly_Lfin)))
    · exact (l1_mul_le _ _).trans (Nat.mul_le_mul (by rw [l1_C]; decide) ((l1_mul_le _ _).trans
        (Nat.mul_le_mul l1_P4_poly l1_a_poly_Lfin)))
  have hlt : l1 (O_poly 0 Lfin * Z_poly 0 Lfin * X_poly) +
      l1 (P_poly * (Z_poly 0 Lfin * b_poly 0 Lfin) - PowerSeries.C (4 : ℤ) * (P4_poly * a_poly 0 Lfin)) < 2 ^ Bb :=
    lt_of_le_of_lt (Nat.add_le_add hlhs_l1 hrhs_l1) (by
      have hLfin : Lfin = 100 := rfl
      have hNfin : Nfin = 10000 := rfl
      have h222 : 2 ^ Lfin * 2 ^ Lfin * (Nfin * 256) + (121 * (2 ^ Lfin * (Lfin * 2 ^ Lfin)) + 4 * (85 * (Lfin * 2 ^ (2 * Lfin)))) < 2 ^ 222 := by
        rw [hLfin, hNfin]
        calc 2 ^ 100 * 2 ^ 100 * (10000 * 256) + (121 * (2 ^ 100 * (100 * 2 ^ 100)) + 4 * (85 * (100 * 2 ^ (2 * 100))))
            = 2 ^ 200 * 2606100 := by rw [show (2 ^ 200 : ℕ) = 2 ^ 100 * 2 ^ 100 by rw [← pow_add]]; ring
          _ < 2 ^ 200 * 2 ^ 22 := Nat.mul_lt_mul_of_pos_left (by decide) (by positivity)
          _ = 2 ^ 222 := by rw [← pow_add]
      exact lt_trans h222 (Nat.pow_lt_pow_right (by decide) (show 222 < Bb by decide)))
  have heq := eqMod_of_packPoly_eq_l1 hM hpack hlt
  have hOZ_eq : EqMod (Nfin - 1)
      (O_poly 0 Lfin * Z_poly 0 Lfin * X_poly)
      (O_poly 0 Lfin * Z_poly 0 Lfin * (P_inf * B_ser - PowerSeries.C (4 : ℤ) * (P4_inf * A_ser))) := by
    intro k hk
    rw [heq k hk]
    have hsub1 : EqMod (Nfin - 1)
        (P_poly * (Z_poly 0 Lfin * b_poly 0 Lfin) - PowerSeries.C (4 : ℤ) * (P4_poly * a_poly 0 Lfin))
        (P_inf * (Z_poly 0 Lfin * (O_poly 0 Lfin * B_ser)) -
          PowerSeries.C (4 : ℤ) * (P4_inf * (O_poly 0 Lfin * Z_poly 0 Lfin * A_ser))) := by
      intro j hj
      have hb1 := (eqMod_mul eqMod_P_poly (eqMod_mul (eqMod_refl (Nfin - 1) (Z_poly 0 Lfin)) eqMod_b_poly) j hj).symm
      have ha1 := (eqMod_mul (eqMod_refl (Nfin - 1) (PowerSeries.C (4 : ℤ))) (eqMod_mul eqMod_P4_poly eqMod_a_poly) j hj).symm
      simp only [map_sub, hb1, ha1]
    rw [hsub1 k hk]
    exact congrArg (PowerSeries.coeff (R := ℤ) k) (by ring)
  have h0_OZ : PowerSeries.coeff (R := ℤ) 0 (O_poly 0 Lfin * Z_poly 0 Lfin) = 1 := by
    rw [PowerSeries.coeff_mul, (show Finset.antidiagonal 0 = {(0, 0)} by decide), Finset.sum_singleton, coeff_zero_O_poly, coeff_zero_Z_poly, mul_one]
  exact eqMod_cancel_unit_left h0_OZ hOZ_eq

-- Step 7: Combine with D_mul_H2_decomposition and cancel D_inf
private lemma H2_coeff_nonneg_of_lt_10000_aux (hM : M = Mfin) :
    ∀ n : ℕ, n < 10000 → 0 ≤ PowerSeries.coeff (R := ℤ) n H2_ser := by
  have hD_eq := step3_D_eq hM
  have hGR_eq := step4_GR_eq hM
  have hX_def := step5_X_def hM
  have hX_eq := step6_X_eq hM
  have hDH2_eq : EqMod (Nfin - 1) (D_inf * H2p) (D_inf * H2_ser) := by
    intro k hk
    have h1 := eqMod_mul hD_eq (eqMod_refl (Nfin - 1) H2p) k hk
    have h2 := eqMod_mul hD_eq hGR_eq k hk
    have h3 : PowerSeries.coeff (R := ℤ) k (D_poly * H2p - PowerSeries.C (4 : ℤ) * (D_poly * GR_poly)) =
        PowerSeries.coeff (R := ℤ) k (D_inf * H2p - PowerSeries.C (4 : ℤ) * (D_inf * (G_ser * R_ser))) := by
      simp only [map_sub, PowerSeries.coeff_C_mul, h1, h2]
    have h4 : PowerSeries.coeff (R := ℤ) k (D_inf * H2p - PowerSeries.C (4 : ℤ) * (D_inf * (G_ser * R_ser))) =
        PowerSeries.coeff (R := ℤ) k (P_inf * B_ser - PowerSeries.C (4 : ℤ) * (P4_inf * A_ser)) := by
      rw [← h3, ← hX_def k hk, hX_eq k hk]
    have hdec := D_mul_H2_decomposition
    have h5 : D_inf * H2_ser - PowerSeries.C (4 : ℤ) * (D_inf * (G_ser * R_ser)) =
        P_inf * B_ser - PowerSeries.C (4 : ℤ) * (P4_inf * A_ser) := by
      rw [hdec, show PowerSeries.C (4 : ℤ) = (4 : PS) by simp]; ring
    rw [← h5] at h4
    simp only [map_sub, PowerSeries.coeff_C_mul] at h4
    omega
  have hH2_eq : EqMod (Nfin - 1) H2p H2_ser := eqMod_cancel_unit_left coeff_zero_D_inf hDH2_eq
  intro n hn
  rw [← hH2_eq n (by unfold Nfin; omega)]
  exact le_trans (by decide : (0 : ℤ) ≤ 1) (step1_H2p_bounds n hn).1

end ModM

theorem H2_coeff_nonneg_of_lt_10000 :
    ∀ n : ℕ, n < 10000 → 0 ≤ PowerSeries.coeff (R := ℤ) n H2_ser :=
  H2_coeff_nonneg_of_lt_10000_aux (M := Mfin) rfl

end Tripod

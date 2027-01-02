import Tripod.EvenDataD
import Tripod.EvenDataGR
import Tripod.EvenDataH2

namespace Tripod

def Nfin : Nat := 10000
def Lfin : Nat := 100
def Bb : Nat := 384

def maskB : Nat := (1 <<< (Bb * Nfin)) - 1
def repB (c : Nat) : Nat := (maskB / ((1 <<< Bb) - 1)) * c
def onesB : Nat := repB 1

def addB (x y : Nat) : Nat := (x + y) &&& maskB
def subB (x y : Nat) : Nat := (maskB + 1 + x - y) &&& maskB
def negB (x : Nat) : Nat := (maskB + 1 - x) &&& maskB
def mulB (x y : Nat) : Nat := (x * y) &&& maskB
def shlB (x k : Nat) : Nat := (x <<< (k * Bb)) &&& maskB

def treeRF : Nat → Nat → Nat → Nat × Nat
  | 0, l, _ =>
    (addB 1 (shlB 1 (2 * l + 1)),
     if l % 2 == 0 then shlB 1 (l * (l + 2)) else negB (shlB 1 (l * (l + 2))))
  | f + 1, l, r =>
    if r ≤ l + 1 then
      (addB 1 (shlB 1 (2 * l + 1)),
       if l % 2 == 0 then shlB 1 (l * (l + 2)) else negB (shlB 1 (l * (l + 2))))
    else
      let m := (l + r) / 2
      let pL := treeRF f l m
      let pR := treeRF f m r
      (mulB pL.1 pR.1, addB (mulB pL.2 pR.1) (mulB pR.2 pL.1))

def treeABF : Nat → Nat → Nat → Nat × Nat × Nat × Nat
  | 0, l, _ =>
    let s := if l % 2 == 0 then shlB 1 (l * (l + 2)) else negB (shlB 1 (l * (l + 2)))
    (subB 1 (shlB 1 (2 * l + 1)), addB 1 (shlB 1 (2 * l + 1)), s, s)
  | f + 1, l, r =>
    if r ≤ l + 1 then
      let s := if l % 2 == 0 then shlB 1 (l * (l + 2)) else negB (shlB 1 (l * (l + 2)))
      (subB 1 (shlB 1 (2 * l + 1)), addB 1 (shlB 1 (2 * l + 1)), s, s)
    else
      let m := (l + r) / 2
      let pL := treeABF f l m
      let pR := treeABF f m r
      let ozR := mulB pR.1 pR.2.1
      (mulB pL.1 pR.1, mulB pL.2.1 pR.2.1,
       addB (mulB pL.2.2.1 ozR) (mulB pR.2.2.1 pL.2.1),
       addB (mulB pL.2.2.2 pR.1) pR.2.2.2)

def sumTreeBF (g : Nat → Nat) : Nat → Nat → Nat → Nat
  | 0, l, _ => g l
  | f + 1, l, r =>
    if r ≤ l + 1 then g l
    else
      let m := (l + r) / 2
      addB (sumTreeBF g f l m) (sumTreeBF g f m r)

def pentTerm (k : Nat) : Nat :=
  let j := k + 1
  let s := addB (shlB 1 (j * (3 * j - 1))) (shlB 1 (j * (3 * j + 1)))
  if j % 2 == 0 then s else negB s

def pent4Term (k : Nat) : Nat :=
  let j := k + 1
  let s := addB (shlB 1 (2 * j * (3 * j - 1))) (shlB 1 (2 * j * (3 * j + 1)))
  if j % 2 == 0 then s else negB s

def psiTerm (k : Nat) : Nat := shlB 1 (k * (k + 1) / 2)

def P_nat : Nat := addB 1 (sumTreeBF pentTerm 7 0 60)
def P4_nat : Nat := addB 1 (sumTreeBF pent4Term 7 0 42)
def Psi_nat : Nat := sumTreeBF psiTerm 9 0 142

def GR_n384 : Nat := subB GR_raw384 onesB
def X_384 : Nat := subB (mulB D_raw384 H2_raw384) (mulB 4 (mulB D_raw384 GR_n384))

theorem check_D_lt : Nat.blt D_raw384 (maskB + 1) = true := by rfl
theorem check_GR_lt : Nat.blt GR_raw384 (maskB + 1) = true := by rfl
theorem check_H2_sub_ok : Nat.ble onesB H2_raw384 = true := by rfl
theorem check_H2_sub_lt : Nat.blt (H2_raw384 - onesB) (maskB + 1) = true := by rfl

theorem check_D_raw384 : D_raw384 &&& repB ((1 <<< Bb) - (1 <<< 174)) = 0 := by rfl
theorem check_GR_raw384 : GR_raw384 &&& repB ((1 <<< Bb) - (1 <<< 176)) = 0 := by rfl
theorem check_H2_ge_1 : (H2_raw384 - onesB) &&& repB ((1 <<< Bb) - (1 <<< 177)) = 0 := by rfl
theorem check_X_small : addB X_384 (mulB 256 onesB) &&& repB ((1 <<< Bb) - (1 <<< 9)) = 0 := by rfl

theorem check_stage2_D : mulB P_nat D_raw384 = P4_nat := by rfl
theorem check_stage2_GR :
    mulB (treeABF 8 0 Lfin).2.1 GR_n384 =
      mulB (mulB D_raw384 Psi_nat) (treeRF 8 0 Lfin).2 := by rfl
theorem check_X_eq :
    mulB (mulB (treeABF 8 0 Lfin).1 (treeABF 8 0 Lfin).2.1) X_384 =
      subB (mulB P_nat (mulB (treeABF 8 0 Lfin).2.1 (treeABF 8 0 Lfin).2.2.2))
           (mulB 4 (mulB P4_nat (treeABF 8 0 Lfin).2.2.1)) := by rfl

end Tripod

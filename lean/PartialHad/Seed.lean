import PartialHad.Basic

namespace PartialHad

open Matrix

/-- Row masks of the 18 by 32 seed array. -/
def mask : Fin 18 → ℕ :=
  ![0, 65535, 1846784684, 1038104290, 1390773965, 458462550, 484214974, 1658460883, 230085209,
    66740716, 1370200874, 191707701, 2064434160, 648980246, 913392443, 506194115, 2017210703,
    1806748711]

/-- The seed array: entry `-1` where the bit of the mask is set. -/
def E : Matrix (Fin 18) (Fin 32) ℤ :=
  Matrix.of fun i j => if Nat.testBit (mask i) j.val then -1 else 1

/-- Certificate coefficients. -/
def cert : Fin 18 → ℤ :=
  ![-79, -370, 102, -644, -738, -587, 53, 567, 159, 126, 746, 108, 322, -39, -213, 582, 135, -230]

/-- `cert ᵥ* E = 16 • certU`. -/
def certU : Fin 32 → ℤ :=
  ![0, 0, 180, 0, 0, 0, 56, 0, -15, 0, 326, -182, -27, 0, -47, 0, 0, -207, 0, -325, -14, 1, 166,
    0, 0, 0, 0, 0, 43, 0, -113, 0]

theorem E_orth : E * Eᵀ = (32 : ℤ) • (1 : Matrix (Fin 18) (Fin 18) ℤ) := by
  sorry

theorem E_cert : Matrix.vecMul cert E = (16 : ℤ) • certU := by
  sorry

/-- No signed sum of the entries of `certU` vanishes. -/
theorem certU_signed_ne_zero (x : Fin 32 → ℤ) (hx : IsSignVec x) : certU ⬝ᵥ x ≠ 0 := by
  sorry

theorem E_isMaximal : IsMaximal E := by
  sorry

end PartialHad

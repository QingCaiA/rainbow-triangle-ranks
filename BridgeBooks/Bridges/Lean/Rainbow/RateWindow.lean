import Rainbow.EightStock
import Rainbow.TwoStocks

open Finset Filter
namespace Rainbow.Dual
open ChainRate Damage
variable {k p J r L n : ℕ}

noncomputable def window (k r : ℕ) := min (rate k) (Real.sqrt ((k:ℝ)^3/r))

theorem rate_cube (reg : Regular k) : rate k ^ 3 * Real.log k = (k:ℝ)^4 := by
  rw [rate,mul_pow,mul_assoc,reg.eq]
  ring

theorem le_cube (reg : Regular k) : rate k ≤ cubeScale k := by
  apply le_of_pow_le_pow_left₀ (by decide : (3:ℕ) ≠ 0) (by unfold cubeScale;positivity)
  rw [cubeScale_pow,← rate_cube reg]
  have pos : 0 ≤ rate k := zero_le_one.trans reg.one
  exact le_mul_of_one_le_right (by positivity) reg.lower

theorem half (reg : Regular k) (small : Regular p) (pk : p ≤ k) (kp : k ≤ 3*p) :
    rate k ≤ 6*rate p := by
  have pl : 0 < Real.log p := lt_of_lt_of_le zero_lt_one small.lower
  have po : 0 ≤ rate p := zero_le_one.trans small.one
  have ko : 0 ≤ rate k := zero_le_one.trans reg.one
  have log : Real.log p ≤ Real.log k :=
    Real.log_le_log (Nat.cast_pos.mpr small.pos) (Nat.cast_le.mpr pk)
  have le : (k:ℝ) ≤ 3*p := by exact_mod_cast kp
  apply le_of_pow_le_pow_left₀ (by decide : (3:ℕ) ≠ 0) (by positivity)
  apply le_of_mul_le_mul_right _ pl
  rw [mul_pow,mul_assoc ((6:ℝ)^3),rate_cube small]
  linarith only [mul_le_mul_of_nonneg_left log (by positivity : 0 ≤ rate k ^ 3),
    rate_cube reg,pow_le_pow_left₀ (Nat.cast_nonneg k) le 4,show 0 ≤ (p:ℝ)^4 by positivity]

theorem one_book (reg : Regular k) : window k 1 = rate k := by
  apply min_eq_left
  rw [Nat.cast_one,div_one]
  apply (le_cube reg).trans
  apply Real.le_sqrt_of_sq_le
  apply le_of_pow_le_pow_left₀ (by decide : (3:ℕ) ≠ 0) (by positivity)
  calc
    ((cubeScale k)^2)^3 = ((cubeScale k)^3)^2 := by ring
    _ = (k:ℝ)^8 := by rw [cubeScale_pow];ring
    _ ≤ (k:ℝ)^9 := pow_le_pow_right₀ (by exact_mod_cast reg.pos) (by decide)
    _ = _ := by ring

theorem room (reg : Regular k) (jp : 0 < J) (hu : 2*(J:ℝ) ≤ unit k)
    (hk : (2*J)^3 ≤ k) (rp : 1 ≤ r) (few : r*(2*J)^2 ≤ k) :
    let n := ⌊window k r / J⌋₊
    2*k ≤ n ∧ n^3*J^3 ≤ k^4 ∧ r*J^2*n^2 ≤ k^3 := by
  obtain ⟨low,hi,paid⟩ := joint_floor jp hk rp few
  have aux : window k r ≤ joint k r := min_le_min (le_cube reg) le_rfl
  have bd := Nat.floor_mono (div_le_div_of_nonneg_right aux (Nat.cast_nonneg J))
  refine ⟨?_,(Nat.mul_le_mul_right _ (Nat.pow_le_pow_left bd 3)).trans hi,
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left bd 2)).trans paid⟩
  apply Nat.le_floor
  have pos : 0 < (J:ℝ) := Nat.cast_pos.mpr jp
  rw [le_div_iff₀ pos]
  apply le_min
  · unfold rate
    push_cast
    linarith only [mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg k)]
  exact ((le_div_iff₀ pos).mp ((Nat.cast_le.mpr low).trans
    (Nat.floor_le (div_nonneg (joint_pos ..) pos.le)))).trans (min_le_right ..)

theorem use_half (reg : Regular k) (small : Regular (k/2))
    (lp : 0 < L) (allow : 6*L ≤ J) :
    ⌊window k r / J⌋₊ ≤ ⌊rate (k/2) / L⌋₊ := by
  have kp := small.pos
  have j : (6:ℝ)*L ≤ J := by exact_mod_cast allow
  have h := half reg small (by omega) (by omega)
  have pos : 0 ≤ rate (k/2) := zero_le_one.trans small.one
  apply Nat.floor_mono
  rw [div_le_div_iff₀ (Nat.cast_pos.mpr (by omega : 0 < J)) (Nat.cast_pos.mpr lp)]
  have b : window k r ≤ rate k := min_le_left ..
  linarith only [mul_le_mul_of_nonneg_right (b.trans h) (Nat.cast_nonneg L),
    mul_le_mul_of_nonneg_left j pos]

end Rainbow.Dual

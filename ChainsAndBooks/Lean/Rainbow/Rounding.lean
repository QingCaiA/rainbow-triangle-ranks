import Rainbow.Shared

namespace Rainbow.Shared
open Finset
variable {r q k z Z L : ℕ}

/-- Choose the largest integer z with fee * z^(4r+2) ≤ k. -/
theorem round_down (zp : 1 ≤ Z) (hk : fee r q*base r Z ≤ k) :
    ∃ z, Z ≤ z ∧ fee r q*base r z ≤ k ∧ k ≤ ratio r q*base r z := by
  classical
  have fp := fee_four r q
  have ex : ∃ j : ℕ, k < fee r q*base r (j+1) := by
    refine ⟨k,?_⟩
    have a : k+1 ≤ base r (k+1) := Nat.le_self_pow (by omega) _
    exact a.trans (Nat.le_mul_of_pos_left _ (by omega))
  let z := Nat.find ex
  have high : k < fee r q*base r (z+1) := Nat.find_spec ex
  have low : Z ≤ z := by
    by_contra! no
    have e : base r (z+1) ≤ base r Z := Nat.pow_le_pow_left no _
    exact not_le_of_gt high ((Nat.mul_le_mul_left _ e).trans hk)
  have pos := zp.trans low
  have lower := Nat.find_min ex (m:=z-1) (show z-1 < z by omega)
  rw [Nat.sub_add_cancel pos] at lower
  refine ⟨z,low,le_of_not_gt lower,high.le.trans ?_⟩
  unfold ratio base
  rw [mul_assoc,← mul_pow]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)

lemma order_eq (r z : ℕ) : order r z = base r z*z^2 := by
  unfold base order
  rw [← pow_add]

lemma kfloor (zp : 1 ≤ z) (lo : fee r q*base r z ≤ k) :
    1 ≤ base r z ∧ base r z ≤ k := by
  have f := fee_four r q
  exact ⟨show 0 < z^(4*r+2) from pow_pos zp _,(Nat.le_mul_of_pos_left _ (by omega)).trans lo⟩

lemma can_fund (zp : 1 ≤ z) (room : 20*ratio r q ≤ z)
    (hi : k ≤ ratio r q*base r z) : 20*k ≤ order r z := by
  apply (Nat.mul_le_mul_left _ hi).trans
  rw [← mul_assoc,mul_comm _ (base r z),order_eq]
  exact Nat.mul_le_mul_left _ (room.trans (by simpa using Nat.pow_le_pow_right zp (show 1 ≤ 2 by decide)))

/-- The same scale provides the integer parameter for the all-orders upper bound. -/
theorem upper_input (zp : 1 ≤ z) (wide : (ratio r q)^r ≤ z)
    (lo : fee r q*base r z ≤ k) (hi : k ≤ ratio r q*base r z) :
    (ratio r q*z^2)^r ≤ k ∧ k ≤ (ratio r q*z^2)^(2*r+1) := by
  constructor
  · apply le_trans _ (kfloor zp lo).2
    rw [mul_pow,← pow_mul]
    apply (Nat.mul_le_mul_right _ wide).trans
    rw [← pow_succ']
    exact Nat.pow_le_pow_right zp (by omega)
  apply hi.trans
  rw [mul_pow,← pow_mul,show 2*(2*r+1)=4*r+2 by omega]
  exact Nat.mul_le_mul_right _ (Nat.le_self_pow (by omega) _)

noncomputable def magnitude (r k : ℕ) : ℝ :=
  (k:ℝ) * (k:ℝ)^(((2*r+1 : ℕ) : ℝ)⁻¹)

theorem between (zp : 1 ≤ z) (wide : (ratio r q)^r ≤ z)
    (lo : fee r q*base r z ≤ k) (hi : k ≤ ratio r q*base r z) :
    (order r z : ℝ) ≤ magnitude r k ∧
    magnitude r k ≤ (ratio r q : ℝ)^2 * (order r z : ℝ) ∧
    (((8*r+12)*k*(ratio r q*z^2) : ℕ) : ℝ) ≤
      (((8*r+12)*ratio r q : ℕ) : ℝ) * magnitude r k := by
  let a := 2*r+1
  have pa : a ≠ 0 := Nat.succ_ne_zero _
  have kd := (kfloor zp lo).2
  have low : (z^2 : ℕ)^a ≤ k := by
    rw [← pow_mul,show 2*a=4*r+2 by unfold a;omega];exact kd
  have lowR : ((z^2 : ℕ) : ℝ) ≤ (k:ℝ)^((a:ℝ)⁻¹) := by
    have h : ((z^2 : ℕ) : ℝ)^a ≤ k := by exact_mod_cast low
    have e := Real.rpow_le_rpow (by positivity) h (by positivity : 0 ≤ (a:ℝ)⁻¹)
    rwa [Real.pow_rpow_inv_natCast (by positivity) pa] at e
  have highR : (k:ℝ)^((a:ℝ)⁻¹) ≤ ((ratio r q*z^2 : ℕ) : ℝ) := by
    have h : (k:ℝ) ≤ ((ratio r q*z^2 : ℕ) : ℝ)^a := by
      exact_mod_cast (upper_input zp wide lo hi).2
    have e := Real.rpow_le_rpow (by positivity) h (by positivity : 0 ≤ (a:ℝ)⁻¹)
    rwa [Real.pow_rpow_inv_natCast (by positivity) pa] at e
  have lower : ((k*z^2 : ℕ) : ℝ) ≤ magnitude r k := by
    rw [Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left lowR (by positivity)
  refine ⟨le_trans (Nat.cast_le.mpr (by rw [order_eq];exact Nat.mul_le_mul_right _ kd)) lower,?_,?_⟩
  · apply le_trans (mul_le_mul_of_nonneg_left highR (show (0:ℝ) ≤ k by positivity))
    rw [← Nat.cast_mul,← Nat.cast_pow,← Nat.cast_mul]
    apply Nat.cast_le.mpr
    exact (Nat.mul_le_mul_right _ hi).trans_eq (by rw [order_eq];ring)
  apply le_trans _ (mul_le_mul_of_nonneg_left lower (by positivity))
  rw [← Nat.cast_mul]
  exact Nat.cast_le.mpr (le_of_eq (by ring))

end Rainbow.Shared

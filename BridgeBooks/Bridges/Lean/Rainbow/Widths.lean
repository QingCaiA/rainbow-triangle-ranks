import Rainbow.LowerB2
import Rainbow.Interval

open Finset Filter
namespace Rainbow.Bridge
open Damage Link
variable {W : Type*} {G : W → W → Prop} {p q L T R k n s m r a b J : ℕ}

def Strip (G : W → W → Prop) (L : ℕ) :=
  ∀ᶠ k : ℕ in atTop, ∀ n, 2*k ≤ n → n^3*L^3 ≤ k^4 → Window G L k n

theorem of_grid (h : FromGrid G p q) : ∃ L, 4 ≤ L ∧ Strip G L :=
  interval h

theorem of_test (h : Fault.Test G p R T) : ∃ L, 4 ≤ L ∧ Strip G L := by
  obtain ⟨L,hl,g⟩ := h.interval
  refine ⟨L,hl,?_⟩
  unfold Strip
  filter_upwards [g,grow_ratio 1] with k w big n lo hi
  apply w n lo
  apply Nat.le_floor
  rw [le_div_iff₀ (show (0:ℝ) < L by exact_mod_cast (show 0 < L by omega))]
  rw [one_mul] at big
  apply le_trans _ big
  apply le_of_pow_le_pow_left₀ (by decide : (3:ℕ) ≠ 0) (by unfold cubeScale;positivity)
  rw [mul_pow,cubeScale_pow]
  exact_mod_cast hi

/-- All expenses are charged on the half palette. -/
noncomputable def cost (L a b : ℕ) := 27*(4*L*(1+a^2)*(b+1)^2)+27*(2*L*a)+5*L+1

theorem pay (allow : cost L a b ≤ J) (ms : m ≤ s) (rs : r ≤ s)
    (kp : 1 ≤ k/2) (lo : 2*k ≤ n) (hi : n^3*J^3 ≤ k^4) (paid : s*J^2*n^2 ≤ k^3) :
    n^3*L^3 ≤ (k/2)^4 ∧
    4*L*(r+m*a^2)*(b+1)^2*n^2 ≤ (k/2)^3 ∧ 2*L*(m*a)*n ≤ (k/2)^2 := by
  let d := k/2
  have kd : k ≤ 3*d := by unfold d;omega
  have j : 5*L ≤ J := by unfold cost at allow;omega
  have j' : 27*(4*L*(1+a^2)*(b+1)^2) ≤ J^2 :=
    le_trans (by unfold cost at allow;omega : 27*(4*L*(1+a^2)*(b+1)^2) ≤ J)
      (Nat.le_self_pow (by decide) _)
  have j'' : 27*(2*L*a) ≤ J^2 :=
    le_trans (by unfold cost at allow;omega : 27*(2*L*a) ≤ J)
      (Nat.le_self_pow (by decide) _)
  refine ⟨?_,?_,?_⟩
  · have w := hi.trans (Nat.pow_le_pow_left kd 4)
    have z := Nat.mul_le_mul_left (n^3) (Nat.pow_le_pow_left j 3)
    change n^3*L^3 ≤ d^4
    linarith only [w,z,Nat.zero_le (d^4)]
  · have w := paid.trans (Nat.pow_le_pow_left kd 3)
    have z := Nat.mul_le_mul_right (n^2) (Nat.mul_le_mul_left s j')
    have z' := Nat.mul_le_mul_right (n^2) (Nat.mul_le_mul_right ((b+1)^2)
      (Nat.mul_le_mul_left (4*L) (Nat.add_le_add rs (Nat.mul_le_mul_right (a^2) ms))))
    change _ ≤ d^3
    linarith only [w,z,z']
  have dpos : 0 < d := kp
  have dn : d ≤ n := by unfold d;omega
  have w := paid.trans (Nat.pow_le_pow_left kd 3)
  have z := Nat.mul_le_mul_right (n^2) (Nat.mul_le_mul ms j'')
  have t := Nat.mul_le_mul_left (2*L*(m*a)*n) dn
  apply Nat.le_of_mul_le_mul_right _ dpos
  change _ ≤ d^2*d
  linarith only [w,z,t]

end Rainbow.Bridge

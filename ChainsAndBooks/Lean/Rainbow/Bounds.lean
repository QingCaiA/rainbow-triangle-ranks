import Rainbow.Variable
import Rainbow.Large

open Finset
namespace Rainbow.Shared
open Folio.Damage
variable {W : Type*} [Fintype W] {G : W → W → Prop}
    {m k n q r z y s P J D : ℕ}

noncomputable def capacity (k s : ℕ) := Real.sqrt ((k:ℝ)^3/s)
noncomputable def blend (r k s : ℕ) := min (magnitude r k) (capacity k s)
noncomputable def lowerCost (J P : ℕ) := J^2 + J^3*(4*P)
noncomputable def upperCost (r J : ℕ) := (8*r+12)*J + 4

lemma within_capacity (hs : 1 ≤ s) (pp : 1 ≤ P) (paid : P*s*y^2 ≤ D)
    (dk : D ≤ k) : ((D*y : ℕ) : ℝ) ≤ capacity k s := by
  have a : s*y^2 ≤ D := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ pp)).trans paid
  have e : (D*y)^2*s ≤ k^3 := by
    rw [show (D*y)^2*s = D^2*(s*y^2) by ring,pow_succ k 2]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left dk 2) (a.trans dk)
  apply Real.le_sqrt_of_sq_le
  apply (le_div_iff₀ (Nat.cast_pos.mpr hs : (0:ℝ) < s)).mpr
  exact_mod_cast e

lemma above_capacity (hs : 1 ≤ s) (hi : k ≤ J*D) (spent : D ≤ 4*P*s*y^2) :
    capacity k s ≤ (lowerCost J P : ℝ)*((D*y : ℕ) : ℝ) := by
  have cost : J^3*(4*P) ≤ (lowerCost J P)^2 :=
    (Nat.le_add_left _ _).trans (Nat.le_self_pow (by decide) _)
  have e : k^3 ≤ (lowerCost J P*(D*y))^2*s := by
    calc
      _ ≤ (J*D)^3 := Nat.pow_le_pow_left hi _
      _ = J^3*D^2*D := by ring
      _ ≤ J^3*D^2*(4*P*s*y^2) := Nat.mul_le_mul_left _ spent
      _ = (J^3*(4*P))*(D*y)^2*s := by ring
      _ ≤ _ := by rw [mul_pow (lowerCost _ _)];exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ cost)
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,(div_le_iff₀ (Nat.cast_pos.mpr hs : (0:ℝ) < s)).mpr ?_⟩
  exact_mod_cast e

lemma scaled (zp : 1 ≤ z) (wide : (ratio r q)^r ≤ z)
    (low : fee r q*base r z ≤ k) (high : k ≤ ratio r q*base r z)
    (hs : 1 ≤ s) (pp : 1 ≤ P) (yz : y ≤ z^2)
    (paid : P*s*y^2 ≤ base r z)
    (spent : y = z^2 ∨ base r z ≤ 4*P*s*y^2) :
    let n := base r z*y
    (n:ℝ) ≤ blend r k s ∧ blend r k s ≤ (lowerCost (ratio r q) P : ℝ)*n := by
  obtain ⟨sm,bg,_⟩ := between zp wide low high
  have ord : base r z*y ≤ order r z := by rw [order_eq];exact Nat.mul_le_mul_left _ yz
  refine ⟨le_min ((Nat.cast_le.mpr ord).trans sm)
    (within_capacity hs pp paid (kfloor zp low).2),?_⟩
  rcases spent with full|cut
  · have e : base r z*y = order r z := by rw [full,order_eq]
    change blend r k s ≤ _ * ((base r z*y : ℕ) : ℝ)
    rw [e]
    apply le_trans (min_le_left _ _) (bg.trans ?_)
    rw [← Nat.cast_pow]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_add_right ..)) (by positivity)
  exact le_trans (min_le_right ..) (above_capacity hs high cut)

lemma one_capacity (hr : 2 ≤ r) (hk : 1 ≤ k) :
    magnitude r k ≤ capacity k 1 := by
  unfold magnitude capacity
  rw [Nat.cast_one,div_one]
  apply Real.le_sqrt_of_sq_le
  have p : (2:ℝ) ≤ ((2*r+1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ 2*r+1)
  have t : (((2*r+1:ℕ):ℝ)⁻¹)*((2:ℕ):ℝ) ≤ 1 := by
    rw [inv_mul_le_iff₀ (by linarith : (0:ℝ) < ((2*r+1:ℕ):ℝ)),mul_one]
    exact_mod_cast p
  have h := Real.rpow_le_rpow_of_exponent_le (show (1:ℝ) ≤ k by exact_mod_cast hk) t
  rw [Real.rpow_mul_natCast (by positivity),Real.rpow_one] at h
  rw [mul_pow,pow_succ (k:ℝ) 2]
  exact mul_le_mul_of_nonneg_left h (by positivity)


theorem project_right {c : Fin n → Fin n → Fin k} (hit : Graph.Copy c univ (unionGraph m G)) :
    Graph.Copy c univ G := by
  obtain ⟨g,inj,a⟩ := hit
  refine ⟨fun i => g (.inr i),fun _ _ _ _ e => Sum.inr.inj (inj (mem_univ _) (mem_univ _) e),?_⟩
  intro x _ y _ h v _ w _ t e
  rcases a (.inr x) (mem_univ _) (.inr y) (mem_univ _) h
    (.inr v) (mem_univ _) (.inr w) (mem_univ _) t e with b|b
  · exact .inl ⟨Sum.inr.inj b.1,Sum.inr.inj b.2⟩
  exact .inr ⟨Sum.inr.inj b.1,Sum.inr.inj b.2⟩

theorem upper_blend (cy : Large.Cyclic G) (hr : 2 ≤ r) (hm : 2*r ≤ m)
    (zp : 1 ≤ z) (wide : (ratio r q)^r ≤ z)
    (low : fee r q*base r z ≤ k) (high : k ≤ ratio r q*base r z)
    (hs : 1 ≤ s) (sk : s ≤ k) :
    ∃ N : ℕ, Graph.Universal univ (unionGraph m (many G s)) k N ∧
      (N:ℝ) ≤ (upperCost r (ratio r q) : ℝ)*blend r k s := by
  unfold blend
  by_cases h : magnitude r k ≤ capacity k s
  · rw [min_eq_left h]
    have rp := ratio_pos r q
    obtain ⟨a,b⟩ := upper_input zp wide low high
    refine ⟨_,project_upper hr hm (Nat.mul_pos rp (pow_pos zp _)) a b,?_⟩
    apply (between zp wide low high).2.2.trans
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_add_right ..))
      (by unfold magnitude;positivity)
  rw [min_eq_right (le_of_not_ge h)]
  have two : 2 ≤ s := by
    by_contra! no
    rw [show s=1 by omega] at h
    exact h (one_capacity hr (hs.trans sk))
  have g := Large.many_sqrt cy two sk
  have pos : 1 ≤ capacity k s := by
    apply Real.le_sqrt_of_sq_le
    rw [one_pow,one_le_div (Nat.cast_pos.mpr hs)]
    exact_mod_cast sk.trans (Nat.le_self_pow (by decide : 3 ≠ 0) k)
  refine ⟨⌈2*capacity k s⌉₊+1,?_,?_⟩
  · intro n hn w ws
    obtain ⟨c,a,b,no⟩ := g n hn w ws
    exact ⟨c,a,b,fun hit => no (project_right hit)⟩
  have four : (4:ℝ) ≤ (upperCost r (ratio r q) : ℝ) := by
    exact_mod_cast (show 4 ≤ upperCost r (ratio r q) by unfold upperCost;omega)
  rw [Nat.cast_add,Nat.cast_one]
  apply le_trans _ (mul_le_mul_of_nonneg_right four (show 0 ≤ capacity k s by linarith))
  linarith only [pos,Nat.ceil_lt_add_one (show 0 ≤ 2*capacity k s by linarith)]

end Rainbow.Shared

import Rainbow.Combine
import Rainbow.Widths

open Finset Filter
namespace Rainbow.Bridge
open Damage
variable {A B : Type*} [Fintype A] [Fintype B] {G : A → A → Prop} {H : B → B → Prop}
  {p k n m r J L D s : ℕ}

def sumGraph (G : A → A → Prop) (H : B → B → Prop) (m r : ℕ) :=
  Overlay.union (many G m) (many H r)

theorem two_windows (wa : Window G L p n) (wb : Window H D p n)
    (hp : 1 ≤ p) (fit : p+p ≤ k+1) (lo : p ≤ n)
    (ga : 4*L*m*(Fintype.card A+1)^2*n^2 ≤ p^3)
    (ha : 4*D*(r+m*(Fintype.card A)^2)*(Fintype.card B+1)^2*n^2 ≤ p^3)
    (t : 2*D*(m*Fintype.card A)*n ≤ p^2) :
    Overlay.Failure (sumGraph G H m r) k n := by
  have a : Overlay.Stock (many G m) p n 0 0 := by
    obtain ⟨e,w,_,h⟩ := held wa hp lo ga (t:=0) (by simp)
    exact ⟨e,w,fun c hc => h c hc m 0 (by omega)⟩
  have b : Overlay.Stock (many H r) p n (m*Fintype.card A) (m*(Fintype.card A)^2) := by
    obtain ⟨e,w,_,h⟩ := held wb hp lo ha t
    exact ⟨e,w,fun c hc => h c hc r _ (le_refl _)⟩
  obtain ⟨e,w,z,force⟩ := Overlay.twin hp hp fit a b
  refine ⟨e,w,z,?_⟩
  intro c hc
  obtain ⟨l,h⟩ := force c hc
  obtain ⟨g,i,_,d,_⟩ := l ∅ ∅ (by simp) (by simp)
  let U := univ.image g
  let F := univ.image fun z : Fin m × A × A => c (g (z.1,z.2.1)) (g (z.1,z.2.2))
  have small : U.card ≤ m*Fintype.card A := card_image_le.trans (by simp)
  have few : F.card ≤ m*(Fintype.card A)^2 := card_image_le.trans (by simp [sq])
  apply Overlay.splice i (fun x => mem_image_of_mem g (mem_univ x)) d (h U F small few)
  rintro ⟨x,a⟩ ⟨y,b⟩ ⟨e,_⟩
  change x = y at e
  subst y
  exact mem_image.mpr ⟨(x,a,b),mem_univ _,rfl⟩

theorem lower (a : Strip G L) (b : Strip H D) :
    ∃ J : ℕ, 1 ≤ J ∧ ∀ᶠ k : ℕ in atTop, ∀ s : ℕ, 1 ≤ s → s*(2*J)^2 ≤ k →
      ∀ m r : ℕ, m ≤ s → r ≤ s →
      Overlay.Failure (sumGraph G H m r) k ⌊joint k s / J⌋₊ := by
  let J := cost L 0 (Fintype.card A) + cost D (Fintype.card A) (Fintype.card B)
  have jp : 1 ≤ J := by unfold J cost;omega
  have tend : Tendsto (fun k : ℕ => k/2) atTop atTop := by
    apply tendsto_atTop.2
    intro u
    filter_upwards [eventually_ge_atTop (2*u)] with k h
    omega
  refine ⟨J,jp,?_⟩
  filter_upwards [tend.eventually a,tend.eventually b,eventually_ge_atTop ((2*J)^3),
    eventually_ge_atTop 2] with k wa wb wide kp s sp sk m r ms rs
  obtain ⟨lo,hi,paid⟩ := joint_floor jp wide sp sk
  have hp : 1 ≤ k/2 := by omega
  obtain ⟨x,y,_⟩ := pay (show cost L 0 (Fintype.card A) ≤ J from Nat.le_add_right ..)
    (Nat.zero_le _) ms hp lo hi paid
  obtain ⟨u,v,t⟩ := pay (show cost D (Fintype.card A) (Fintype.card B) ≤ J from Nat.le_add_left ..)
    ms rs hp lo hi paid
  apply two_windows (wa _ (by omega) x) (wb _ (by omega) u) hp (by omega) (by omega) _ v t
  simpa only [zero_mul,add_zero] using y

theorem upper (gcy : Damage.Cyclic G) (hcy : Damage.Cyclic H) (up : Routes.Middle G) :
    ∀ᶠ k : ℕ in atTop, ∀ m r : ℕ, 1 ≤ m → 1 ≤ r → max m r ≤ k →
      ∃ N : ℕ, Graph.Universal univ (sumGraph G H m r) k N ∧
        (N:ℝ) ≤ 12289*joint k (max m r) := by
  filter_upwards [many_upper gcy up] with k cap m r mp rp le
  obtain ⟨N,g,gn⟩ := cap m mp (le_trans (le_max_left ..) le)
  by_cases h : r ≤ m
  · rw [max_eq_left h]
    exact ⟨N,Overlay.left_tail _ g,gn⟩
  rw [max_eq_right (le_of_not_ge h)] at le ⊢
  unfold joint
  by_cases d : cubeScale k ≤ Real.sqrt ((k:ℝ)^3/r)
  · rw [min_eq_left d]
    exact ⟨N,Overlay.left_tail _ g,gn.trans (mul_le_mul_of_nonneg_left (min_le_left ..) (by norm_num))⟩
  rw [min_eq_right (le_of_not_ge d)]
  have pos : 1 ≤ Real.sqrt ((k:ℝ)^3/r) := by
    apply Real.le_sqrt_of_sq_le
    rw [one_pow,one_le_div (Nat.cast_pos.mpr rp)]
    exact_mod_cast le.trans (Nat.le_self_pow (by decide : 3 ≠ 0) k)
  refine ⟨_,Overlay.right_tail _ (many_sqrt hcy (by omega : 2 ≤ r) le),?_⟩
  rw [Nat.cast_add,Nat.cast_one]
  linarith only [pos,Nat.ceil_lt_add_one (show 0 ≤ 2*Real.sqrt ((k:ℝ)^3/r) by positivity)]

def Law (G : A → A → Prop) (H : B → B → Prop) :=
  ∃ J K : ℕ, 1 ≤ J ∧ (2*J)^2 ≤ K ∧ ∀ k ≥ K, ∀ m r : ℕ, 1 ≤ m → 1 ≤ r →
    max m r*(2*J)^2 ≤ k →
    let R := joint k (max m r)
    Overlay.Failure (sumGraph G H m r) k ⌊R/J⌋₊ ∧
    ∃ N : ℕ, IsLeast {i | Graph.Universal univ (sumGraph G H m r) k i} N ∧
      R / J < N ∧ (N:ℝ) ≤ 12289*R

theorem paired (a : Strip G L) (b : Strip H D)
    (gcy : Damage.Cyclic G) (hcy : Damage.Cyclic H) (up : Routes.Middle G) :
    Law G H := by
  obtain ⟨J,jp,z⟩ := lower a b
  obtain ⟨K,hK⟩ := eventually_atTop.1 (z.and (upper gcy hcy up))
  refine ⟨J,max K ((2*J)^2),jp,le_max_right ..,?_⟩
  intro k hk m r mp rp small
  obtain ⟨l,u⟩ := hK k ((le_max_left ..).trans hk)
  have w := l (max m r) (mp.trans (le_max_left ..)) small m r (le_max_left ..) (le_max_right ..)
  obtain ⟨_,un,ub⟩ := u m r mp rp ((Nat.le_mul_of_pos_right _ (by positivity : 0 < (2*J)^2)).trans small)
  obtain ⟨N,v,e,f⟩ := Overlay.finish w un
  exact ⟨w,N,v,(Nat.floor_lt (div_nonneg (joint_pos ..) (Nat.cast_nonneg _))).mp e,
    (Nat.cast_le.mpr f).trans ub⟩

end Rainbow.Bridge

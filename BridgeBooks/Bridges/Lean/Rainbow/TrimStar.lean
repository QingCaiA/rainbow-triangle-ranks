import Rainbow.TwinStep

open Finset
namespace Rainbow.Fault
variable {V C : Type*} [DecidableEq V] [DecidableEq C] {c : V → V → C}
  {S : Finset V} {B : Finset C} {o : C} {b A R T K : ℕ}

/-- An induced obstruction can be checked at bounded exceptional degree.
Small incidences at the discarded vertices are paid exactly once per endpoint. -/
theorem pay_once (H : Caps c S B b (b^2)) (ordinary : ∀ i ≠ o, mass c S {i} ≤ 2*A)
    (row : ∀ x ∈ S, (nbr c S B x).card ≤ K*b)
    (test : ∀ Y ⊆ S, Sharp o c Y b A →
      (mass c Y B : ℝ) ≤ (R:ℝ)*b^2 + T*(A:ℝ)*(1+Real.log Y.card)) :
    (mass c S B : ℝ) ≤ (R:ℝ)*b^2 + T*(A:ℝ)*(1+Real.log S.card) +
      2*K*(mass c S {o} : ℝ) := by
  let Y := S.filter fun x => (nbr c S {o} x).card ≤ b
  have sub : Y ⊆ S := filter_subset _ _
  have sharp : Sharp o c Y b A := ⟨fun i e =>
    (mass_mono sub Subset.rfl).trans (ordinary i e),
    fun x hx => (card_le_card (filter_subset_filter _ sub)).trans (mem_filter.mp hx).2⟩
  have cost : (∑ x ∈ S \ Y, (nbr c S B x).card) ≤ K * mass c S {o} := by
    rw [mass_rows,mul_sum]
    apply le_trans _ (sum_le_sum_of_subset (show S \ Y ⊆ S from sdiff_subset))
    apply sum_le_sum
    intro x hx
    obtain ⟨xs,xy⟩ := mem_sdiff.mp hx
    exact (row x xs).trans (Nat.mul_le_mul_left _ (le_of_not_ge fun e => xy (mem_filter.mpr ⟨xs,e⟩)))
  have paid : (mass c S B : ℝ) ≤ mass c Y B + 2*(K*(mass c S {o} : ℝ)) := by
    exact_mod_cast (mass_drop H.sym B sub).trans (Nat.add_le_add_left (Nat.mul_le_mul_left 2 cost) _)
  linarith only [paid,test Y sub sharp,
    mul_le_mul_of_nonneg_left (log_sub sub) (by positivity : (0:ℝ) ≤ T*(A:ℝ))]

theorem twin_count (H : Caps c S B b (b^2)) (J : Sharp o c S b A)
    (ha : A ≤ b^2) (bo : o ∉ B) (bad : ¬ Twin o c S) :
    (mass c S B : ℝ) ≤ 2000000000000*(b:ℝ)^2 + 2400000000*A*(1+Real.log S.card) := by
  classical
  obtain ⟨D,E,G⟩ := guards H.sym bad
  let Y := S.filter fun v => ¬ Active B E v
  have sub : Y ⊆ S := filter_subset _ _
  have inside := harmonic H.sym Y B (1000000*b) (600000000*A)
    (fun U hu big => butterfly_step H J G (hu.trans sub) (hu.trans sub) ha bo big
      (Or.inl ⟨Subset.rfl,fun _ hw => (mem_filter.mp (hu hw)).2⟩))
  have outside := active_sum H J ha bo G (T := S \ Y) sdiff_subset (by
    intro y hy
    obtain ⟨ys,yn⟩ := mem_sdiff.mp hy
    exact of_not_not fun h => yn (mem_filter.mpr ⟨ys,h⟩))
  have drop : (mass c S B : ℝ) ≤ mass c Y B + 2*∑ y ∈ S \ Y, ((nbr c S B y).card : ℝ) := by
    exact_mod_cast mass_drop H.sym B sub
  push_cast at inside
  linarith only [drop,inside,outside,sq_nonneg (b:ℝ),
    mul_le_mul_of_nonneg_left (log_sub sub) (Nat.cast_nonneg (α := ℝ) A),
    mul_le_mul_of_nonneg_left (log_sub (show S \ Y ⊆ S from sdiff_subset))
      (Nat.cast_nonneg (α := ℝ) A)]

end Rainbow.Fault

import Rainbow.TrimStar
import Rainbow.Hist
import Rainbow.LocalLoss

noncomputable section
open Finset Filter
namespace Rainbow.Fault
open Link Damage Routes
open scoped Classical

/-- Two local tests only on hosts without a surviving single copy. The ordinary
colour cap enters the second test, never the entire exceptional mass. -/
structure Test {W : Type*} (G : W → W → Prop) (K R T : ℕ) : Prop where
  rows : ∀ {V C : Type} [DecidableEq V] [DecidableEq C] {c : V → V → C}
      {S : Finset V} {B : Finset C} {o : C} {b : ℕ},
    Caps c S B b (b^2) → S.card^2 ≤ b^3 → o ∉ B → ¬ Protected c S {o} G →
    ∀ x ∈ S, (nbr c S B x).card ≤ K*b
  count : ∀ {V C : Type} [DecidableEq V] [DecidableEq C] {c : V → V → C}
      {S : Finset V} {B : Finset C} {o : C} {b A : ℕ},
    Caps c S B b (b^2) → S.card^2 ≤ b^3 → o ∉ B → ¬ Protected c S {o} G →
    b ≤ A → A ≤ b^2 → Sharp o c S b A →
    (mass c S B : ℝ) ≤ (R:ℝ)*b^2 + T*(A:ℝ)*(1+Real.log S.card)

variable {W : Type*} {G : W → W → Prop} {K R T b A : ℕ}
    {V C : Type} [DecidableEq V] [DecidableEq C] {c : V → V → C}
    {S : Finset V} {B F : Finset C} {Z : V → V → Prop}

theorem Test.void_bound (rule : Test G K R T) {o : C}
    (H : Caps c S B b (b^2)) (size : S.card^2 ≤ b^3) (bo : o ∉ B)
    (bad : ¬ Protected c S {o} G) (ba : b ≤ A) (ha : A ≤ b^2)
    (normal : ∀ i ≠ o, mass c S {i} ≤ 2*A) :
    (mass c S B : ℝ) ≤ (R:ℝ)*b^2 + T*(A:ℝ)*(1+Real.log S.card) +
      2*K*(mass c S {o} : ℝ) := by
  apply pay_once H normal (rule.rows H size bo bad)
  intro Y sub J
  apply rule.count (H.sub sub Subset.rfl)
    ((Nat.pow_le_pow_left (card_le_card sub) 2).trans size) bo _ ba ha J
  rintro ⟨f,i,loc,uniq,ok⟩
  exact bad ⟨f,i,fun x => sub (loc x),uniq,ok⟩

/-- The row cost may be far smaller than the number of damaged incidences. -/
theorem Test.force (rule : Test G K R T) (H : Caps c S B b A)
    (size : S.card^2 ≤ b^3) (ba : b ≤ A) (sym : ∀ x y, Z x y ↔ Z y x)
    (loss : chargeRows c S B (spoil c F Z) ≤ 2*b^2)
    (enough : ((R + 4*K + 2 : ℕ):ℝ)*b^2 + T*(A:ℝ)*(1+Real.log S.card) <
      mass c S B) : hit c S F Z G := by
  let P := spoil c F Z
  have ps : ∀ x y, P x y ↔ P y x := by intro x y; simp only [P,spoil,H.sym x y,sym x y]
  obtain ⟨Y,sub,cost,left⟩ := trim H.sym S B P
  obtain ⟨h,ctrl,drop⟩ := mask_control (H.sub sub Subset.rfl) ps (cost.trans loss)
  suffices Protected (masked c P) Y {none} G by
    obtain ⟨f,i,loc,u,a,d⟩ := recover this
    exact ⟨f,i,fun x => sub (loc x),u,a,d⟩
  by_contra bad
  have count := rule.void_bound h ((Nat.pow_le_pow_left (card_le_card sub) 2).trans size)
    (by simp : (none : Option C) ∉ B.image some) bad ba H.sq
    (fun i hi => ctrl.rest i (fun q => hi (mem_singleton.mp q)))
  have rem : (mass c S B : ℝ) ≤ mass (masked c P) Y (B.image some) + 2*(b:ℝ)^2 := by
    exact_mod_cast (show mass c S B ≤ mass (masked c P) Y (B.image some) + 2*b^2 by
      change chargeRows c S B P ≤ _ at loss
      omega)
  have cap : (mass (masked c P) Y {none} : ℝ) ≤ 2*(b:ℝ)^2 := by exact_mod_cast ctrl.total
  push_cast at enough
  linarith only [count,rem,enough,mul_le_mul_of_nonneg_left cap (Nat.cast_nonneg (α:=ℝ) K),
    mul_le_mul_of_nonneg_left (log_sub sub) (by positivity : (0:ℝ) ≤ T*(A:ℝ))]

end Rainbow.Fault

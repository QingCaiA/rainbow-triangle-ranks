import Rainbow.RimStep
import Rainbow.Roots
import Rainbow.Balance

/-! An available centre, one free bridge, and a triangle at the far end. -/
open Finset
open scoped Classical
namespace Rainbow.Dual
variable {V C : Type*} [DecidableEq V] [DecidableEq C]
  {c : V → V → C} {S R : Finset V} {D F : Finset C} {v w y : V} {h d A a : ℕ}

def Seed (c : V → V → C) (S : Finset V) (F : Finset C) (h : ℕ) :=
  ∃ w ∈ S, RootSupply c S w h ∧ ∃ y ∈ S, w ≠ y ∧ c w y ∉ F ∧
    RootCycle c (S \ {w}) (insert (c w y) F) y 3

theorem inside (no : ¬ Seed c S F h) (hf : F.card + 2 ≤ h) (hh : 3 ≤ h)
    (hv : v ∈ abundant c S h) (hw : w ∈ abundant c S h) (ne : w ≠ v) :
    c w v ∈ F := by
  by_contra out
  obtain ⟨vs,rv⟩ := mem_abundant.mp hv
  obtain ⟨ws,rw⟩ := mem_abundant.mp hw
  exact no ⟨w,ws,rw,v,vs,ne,out,rv _ _ (by simp;omega)
    ((card_insert_le _ _).trans (by omega)) (by simp [ne.symm]) _ le_rfl hh⟩

/-- If v-y has a robust triangle completion, a bridge from a different
available centre to y has to repeat v-y or use an excluded colour. -/
theorem column (H : Caps c S D d A) (no : ¬ Seed c S F h) (hf : F.card + 2 ≤ h)
    (hh : 3 ≤ h) (ok : ∀ i ∈ D, i ∉ F) (hv : v ∈ abundant c S h)
    (hy : y ∈ Crown.good c (nbr c S D v) (nbr c S D v) v h)
    (hw : w ∈ abundant c S h) :
    w ∈ nbr c S {c v y} y ∪ nbr c S F y := by
  obtain ⟨yn,fin⟩ := mem_filter.mp hy
  obtain ⟨ys,vy,col⟩ := mem_nbr.mp yn
  have yf := ok _ col
  have wy : w ≠ y := by
    rintro rfl
    exact yf (inside no hf hh hw hv vy)
  obtain ⟨ws,rw⟩ := mem_abundant.mp hw
  by_cases hit : c w y ∈ F
  · exact mem_union_right _ (mem_nbr.mpr ⟨ws,wy.symm,by rwa [H.sym]⟩)
  by_cases e : c v y = c w y
  · exact mem_union_left _ (mem_nbr.mpr ⟨ws,wy.symm,mem_singleton.mpr ((H.sym _ _).trans e.symm)⟩)
  have vw : v ≠ w := fun eq => e (congrArg (fun u => c u y) eq)
  let U : Finset V := {w,y}
  let L := insert (c w y) F
  have u : U.card ≤ h := (card_insert_le _ _).trans (by rw [card_singleton];omega)
  have f : (insert (c v y) L).card ≤ h := (card_insert_le _ _).trans
    (Nat.add_le_add_right (card_insert_le _ _) 1 |>.trans (by omega))
  obtain ⟨z,hz,zu,yz,vz,diff⟩ := fin U _ u f
  obtain ⟨zs,ne,_⟩ := mem_nbr.mp hz
  simp only [U,mem_insert,mem_singleton,not_or] at zu
  have clean : c v y ∉ L := fun t => (mem_insert.mp t).elim e yf
  exact (no ⟨w,ws,rw,y,ys,wy,hit,rim H.sym
    (mem_sdiff.mpr ⟨(mem_abundant.mp hv).1,by simp [vw]⟩)
    (mem_sdiff.mpr ⟨ys,by simp [wy.symm]⟩) (mem_sdiff.mpr ⟨zs,by simp [zu.1]⟩)
    vy.symm (Ne.symm zu.2) ne clean vz yz diff⟩).elim

theorem root_bound (H : Caps c S D d A) (no : ¬ Seed c S F h) (hf : F.card + 2 ≤ h)
    (hh : 3 ≤ h) (eq : R = abundant c S h) : R.card ≤ (2*h+1)*d := by
  have rs : R ⊆ S := fun _ hx => (mem_abundant.mp (eq ▸ hx : _ ∈ abundant c S h)).1
  have per (v) (hv : v ∈ R) : R.card ≤ (nbr c S F v).card + 1 := by
    have sub : R ⊆ insert v (nbr c S F v) := by
      intro w hw
      by_cases e : w = v
      · exact mem_insert.mpr (.inl e)
      exact mem_insert_of_mem (mem_nbr.mpr ⟨rs hw,Ne.symm e,inside no hf hh
        (show w ∈ abundant c S h by rwa [← eq]) (show v ∈ abundant c S h by rwa [← eq]) (Ne.symm e)⟩)
    exact (card_le_card sub).trans (card_insert_le ..)
  have total := sum_le_sum per
  rw [sum_const,smul_eq_mul,sum_add_distrib,sum_const,smul_eq_mul,mul_one] at total
  have fee := (row_sum_le Subset.rfl rs c F).trans ((mass_bound c S F A
    (fun i _ => H.all i)).trans (Nat.mul_le_mul (show F.card ≤ h by omega)
      (Nat.mul_le_mul_left _ H.sq)))
  by_cases le : R.card ≤ d
  · exact le.trans (Nat.le_mul_of_pos_left _ (by omega))
  apply Nat.le_of_mul_le_mul_right _ (show 0 < R.card by omega)
  linarith only [total,fee,Nat.mul_le_mul_left (2*h*d) (le_of_not_ge le),
    Nat.mul_le_mul_right R.card H.pos]

/-- Double count usable incidences. The whole forbidden palette is charged
only O(1) times after cancelling the number of roots. -/
theorem root_rows (H : Caps c S D d A) (no : ¬ Seed c S F h) (hf : F.card + 2 ≤ h)
    (hh : 3 ≤ h) (ok : ∀ i ∈ D, i ∉ F) (tiny : ∀ i ∈ D, mass c S {i} ≤ 2*a)
    (eq : R = abundant c S h) (big : 2*a < R.card) :
    (∑ v ∈ R, (nbr c S D v).card) ≤ (4*h+Crown.cost h*(2*h+1))*d^2 := by
  have cap := (mass_bound c S F A (fun i _ => H.all i)).trans
    (Nat.mul_le_mul (show F.card ≤ h by omega) (Nat.mul_le_mul_left _ H.sq))
  let N := nbr c S D
  let G := fun v => Crown.good c (N v) (N v) v h
  have bound (v) (hv : v ∈ R) : (G v).card*R.card ≤ 4*h*d^2 := by
    have sub : G v ⊆ S := (filter_subset _ _).trans (filter_subset _ _)
    have per (y) (hy : y ∈ G v) : R.card ≤ a + (nbr c S F y).card := by
      have cover : R ⊆ nbr c S {c v y} y ∪ nbr c S F y := by
        rw [eq] at hv ⊢
        exact fun _ hw => column H no hf hh ok hv hy hw
      exact (card_le_card cover).trans ((card_union_le ..).trans
        (Nat.add_le_add_right (degree_bound H.sym (sub hy)
          (tiny _ (mem_nbr.mp (mem_filter.mp hy).1).2.2)) _))
    have cnt := sum_le_sum per
    rw [sum_add_distrib,sum_const,sum_const,smul_eq_mul,smul_eq_mul] at cnt
    linarith only [cnt,(row_sum_le Subset.rfl sub c F).trans cap,
      Nat.mul_le_mul_left (G v).card big.le]
  have total := sum_le_sum bound
  rw [← sum_mul,sum_const,smul_eq_mul] at total
  have few : (∑ v ∈ R, (G v).card) ≤ 4*h*d^2 :=
    Nat.le_of_mul_le_mul_right (by rw [mul_comm (4*h*d^2)];exact total) (by omega : 0 < R.card)
  have rows (v) (hv : v ∈ R) : (N v).card ≤ (G v).card + Crown.cost h*d := by
    rw [eq] at hv
    have vs := (mem_abundant.mp hv).1
    exact or_self_iff.mp (Crown.compare H vs vs Subset.rfl Subset.rfl h)
  have cnt := sum_le_sum rows
  rw [sum_add_distrib,sum_const,smul_eq_mul] at cnt
  change (∑ v ∈ R, (N v).card) ≤ _
  linarith only [cnt,few,Nat.mul_le_mul_right (Crown.cost h*d) (root_bound H no hf hh eq)]

end Rainbow.Dual

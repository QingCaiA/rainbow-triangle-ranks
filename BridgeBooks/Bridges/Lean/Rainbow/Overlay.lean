import Rainbow.Counts
import Mathlib.Algebra.BigOperators.Fin

namespace Rainbow.Overlay
open Finset
variable {p q k : ℕ}

noncomputable def count (e : Fin p → ℕ) := (univ.filter fun i => 0 < e i).card

def Cut (e : Fin p → ℕ) (w : Fin k → ℕ) (f : Fin k → Fin p) :=
  ∀ i, (∑ j, if f j = i then w j else 0) = e i

noncomputable def debit (e : Fin p → ℕ) (x : Fin p) (d : ℕ) (i : Fin p) :=
  e i - if x = i then d else 0

theorem reduce (e : Fin p → ℕ) (x : Fin p) (d : ℕ) (le : d ≤ e x) :
    (∑ i, debit e x d i) + d = ∑ i, e i := by
  have h (i) : debit e x d i + (if x = i then d else 0) = e i := by
    unfold debit
    split
    · subst i;omega
    omega
  simpa only [sum_add_distrib,sum_ite_eq,mem_univ,if_true] using
    (sum_congr (s₁:=univ) rfl fun i _ => h i)

theorem fewer (e : Fin p → ℕ) (x : Fin p) (d : ℕ) (pos : 0 < e x) :
    count (debit e x d) ≤ count e ∧ (d = e x → count (debit e x d) < count e) := by
  have sub : (univ.filter fun i => 0 < debit e x d i) ⊆ (univ.filter fun i => 0 < e i) :=
    fun i hi => mem_filter.mpr ⟨mem_univ _,lt_of_lt_of_le (mem_filter.mp hi).2 (Nat.sub_le ..)⟩
  refine ⟨card_le_card sub, fun h => card_lt_card ⟨sub,fun rev => ?_⟩⟩
  have hh := (mem_filter.mp (rev (mem_filter.mpr ⟨mem_univ x,pos⟩))).2
  simp [debit,h] at hh

theorem pay {e : Fin p → ℕ} {x : Fin p} {d : ℕ} {w : Fin k → ℕ} {f : Fin k → Fin p}
    (h : Cut (debit e x d) w f) (le : d ≤ e x) :
    Cut e (Fin.cons d w) (Fin.cons x f) := by
  intro i
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero,Fin.cons_succ,h i,debit]
  split
  · subst i;omega
  omega

theorem live {e : Fin p → ℕ} (h : 0 < ∑ i, e i) : 0 < count e ∧ ∃ i, 0 < e i := by
  have a : ∃ i, 0 < e i := by
    by_contra! no
    have z : ∀ i, e i = 0 := fun i => Nat.eq_zero_of_le_zero (no i)
    simp [z] at h
  obtain ⟨i,t⟩ := a
  exact ⟨card_pos.mpr ⟨_,mem_filter.mpr ⟨mem_univ _,t⟩⟩,i,t⟩

/-- Integral sparse transportation with zeros, including unused new labels. -/
theorem overlay (hp : 1 ≤ p) (hq : 1 ≤ q) (e : Fin p → ℕ) (u : Fin q → ℕ)
    (eq : (∑ i,e i) = ∑ j,u j) (cap : count e + count u ≤ k+1) :
    ∃ (w : Fin k → ℕ) (f : Fin k → Fin p) (g : Fin k → Fin q),
      (∑ l,w l) = ∑ i,e i ∧ Cut e w f ∧ Cut u w g := by
  induction k generalizing e u
  all_goals
    by_cases h : (∑ i,e i) = 0
    · have z := sum_eq_zero_iff_of_nonneg (s:=univ) (f:=e) (fun i _ => Nat.zero_le _) |>.mp h
      have t := sum_eq_zero_iff_of_nonneg (s:=univ) (f:=u) (fun i _ => Nat.zero_le _) |>.mp (eq.symm.trans h)
      refine ⟨fun _ => 0,fun _ => ⟨0,hp⟩,fun _ => ⟨0,hq⟩,by simp [h],?_,?_⟩
      · intro i;simp [z i (mem_univ _)]
      intro j;simp [t j (mem_univ _)]
    obtain ⟨ep,x,hx⟩ := live (Nat.pos_of_ne_zero h)
    obtain ⟨up,y,hy⟩ := live (Nat.pos_of_ne_zero (show (∑ j,u j) ≠ 0 from fun l => h (eq.trans l)))
  · omega
  · rename_i k ih
    let d := min (e x) (u y)
    have a := reduce e x d (min_le_left ..)
    have b := reduce u y d (min_le_right ..)
    have m := fewer e x d hx
    have n := fewer u y d hy
    have small : count (debit e x d) + count (debit u y d) ≤ k+1 := by
      rcases min_choice (e x) (u y) with l|l
      · have := m.2 l;omega
      have := n.2 l;omega
    obtain ⟨w,f,g,ws,wf,wg⟩ := ih _ _ (by omega) small
    exact ⟨Fin.cons d w,Fin.cons x f,Fin.cons y g,by
      rw [Fin.sum_univ_succ];simp only [Fin.cons_zero,Fin.cons_succ,ws];omega,
      pay wf (min_le_left ..),pay wg (min_le_right ..)⟩
end Rainbow.Overlay

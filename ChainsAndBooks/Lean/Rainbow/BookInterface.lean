import Rainbow.Holes
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
/- Selected interfaces from Simultaneous, Model, Assembly, RootGrid, CrossTrail and BookGraph. -/
noncomputable section
open Finset
namespace Folio
def Matches {k n : ℕ} (w : Fin k → ℕ) (c : Fin n → Fin n → Fin k) : Prop :=
  (∀ x y, c x y = c y x) ∧ ∀ i, mass c univ {i} = 2*w i


namespace Link
open Routes
open scoped Classical
variable {V C A : Type*}
noncomputable def Unique (c : V → V → C) (G : A → A → Prop) (f : A → V) :=
  ∀ x y, G x y → ∀ u v, G u v → c (f x) (f y) = c (f u) (f v) →
    (x=u ∧ y=v) ∨ (x=v ∧ y=u)

noncomputable def Avoid (c : V → V → C) (G : A → A → Prop) (f : A → V) (F : Finset C) :=
  ∀ x y, G x y → c (f x) (f y) ∉ F

noncomputable def Protected (c : V → V → C) (S : Finset V) (F : Finset C) {W : Type*} (K : W → W → Prop) :=
  ∃ k : W → V, Function.Injective k ∧ (∀ i, k i ∈ S) ∧ Unique c K k ∧ Avoid c K k F


variable {c : V → V → C} {S : Finset V} {q : ℕ} {x y : V}
noncomputable def Pair (c : V → V → C) (S : Finset V) (q : ℕ) (x y : V) :=
  ∀ F : Finset C, F.card ≤ q → ∃ z ∈ S, x ≠ z ∧ y ≠ z ∧
    c x z ≠ c y z ∧ c x z ∉ F ∧ c y z ∉ F

theorem pair_flip (p : Pair c S q x y) : Pair c S q y x := by
  intro F k
  obtain ⟨z,s,a,b,d,l,r⟩ := p F k
  exact ⟨z,s,b,a,d.symm,r,l⟩

theorem pair_ne (p : Pair c S q x y) : x ≠ y := by
  rintro rfl
  obtain ⟨_,_,_,_,n,_⟩ := p ∅ (by simp)
  exact n rfl

theorem local_lists (c : V → V → C) (S : Finset V) (q : ℕ) :
    Nonempty (Outside c S q (Pair c S q)) := by
  have get (x y : V) : ∃ F : Finset C, F.card ≤ q ∧
      (¬ Pair c S q x y → ∀ z ∈ S, x ≠ z → y ≠ z → c x z = c y z ∨
        c x z ∈ F ∨ c y z ∈ F) := by
    by_cases p : Pair c S q x y
    · exact ⟨∅,by simp,fun t => (t p).elim⟩
    unfold Pair at p
    push_neg at p
    obtain ⟨F,small,u⟩ := p
    refine ⟨F,small,fun _ z hz xz yz => ?_⟩
    by_contra! fail
    exact fail.2.2 (u z hz xz yz fail.1 fail.2.1)
  choose L h using get
  exact ⟨L,fun x _ y _ => (h x y).1,fun x _ y _ => (h x y).2⟩


end Link
namespace Damage
open Routes Link
variable {W : Type*}
def FromGrid (G : W → W → Prop) (p q : ℕ) : Prop :=
  ∀ {V C : Type} [DecidableEq V] [DecidableEq C] {c : V → V → C} {S : Finset V}
    {e : C}, (∀ x y, c x y = c y x) →
    Block (fun x y => Pair c S q x y ∧ c x y ≠ e) S p p → Protected c S {e} G

def many (G : W → W → Prop) (r : ℕ) (x y : Fin r × W) :=
  x.1 = y.1 ∧ G x.2 y.2


end Damage
end Folio
end
set_option linter.unusedSectionVars false
noncomputable section
open Finset
namespace Folio.Book
variable {V C : Type*} [DecidableEq V] [DecidableEq C] {c : V → V → C}
  {S T W X Y : Finset V} {B : Finset C} {b A q m n s t : ℕ} {x y v w z : V}

open scoped Classical

abbrev Node (t : ℕ) := Option (Option (Fin t))
noncomputable abbrev l : Node t := none
noncomputable abbrev r : Node t := some none
noncomputable abbrev leaf (i : Fin t) : Node t := some (some i)

def arc (x y : Node t) :=
  (x = l ∧ y = r) ∨ (∃ i, x = l ∧ y = leaf i) ∨ (∃ i, x = r ∧ y = leaf i)

/-- K₂ joined to an independent set of size t. The spine is l--r. -/
def adj (t : ℕ) (x y : Node t) := arc x y ∨ arc y x

theorem simple (t : ℕ) : (∀ x y, adj t x y → adj t y x) ∧ ∀ x, ¬ adj t x x := by
  refine ⟨fun _ _ h => Or.symm h,?_⟩
  rintro (_|(_|i)) <;> simp [adj,arc,l,r,leaf]

theorem diamond_graph :
    ∀ x y : Node 2, adj 2 x y ↔
      x ≠ y ∧ ¬ (x = leaf 0 ∧ y = leaf 1) ∧ ¬ (x = leaf 1 ∧ y = leaf 0) := by
  rintro (_|(_|i)) (_|(_|j)) <;> simp [adj,arc,l,r,leaf]
  all_goals omega

structure Page (c : V → V → C) (x y v : V) : Prop where
  xv : x ≠ v
  yv : y ≠ v
  diff : c x v ≠ c y v
  left : c x v ≠ c x y
  right : c y v ≠ c x y

noncomputable def inks (c : V → V → C) (x y v : V) : Finset C := {c x v,c y v}


end Folio.Book

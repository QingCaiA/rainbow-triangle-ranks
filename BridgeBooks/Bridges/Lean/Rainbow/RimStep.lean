import Rainbow.Connect
import Rainbow.Root

/-! The closing triangle from R52 Fork.rim.
-/
namespace Rainbow.Dual
open Finset
variable {V C : Type*} [DecidableEq V] [DecidableEq C]
  {c : V → V → C} {S T : Finset V} {B : Finset C} {v w y z : V} {h b A : ℕ}

lemma rim {F : Finset C} (sym : ∀ x y, c x y = c y x)
    (hv : v ∈ T) (hy : y ∈ T) (hz : z ∈ T) (yv : y ≠ v) (yz : y ≠ z) (vz : v ≠ z)
    (a : c v y ∉ F) (d : c v z ∉ insert (c v y) F)
    (e : c y z ∉ insert (c v y) F) (diff : c y z ≠ c v z) :
    RootCycle c T F y 3 := by
  simp only [mem_insert,not_or] at d e
  obtain ⟨f,p,f0,f2,cols,_⟩ := seed hy hv yv (by rwa [sym] : c y v ∉ F) hz yz vz d.2
    (by rw [sym y v]; exact d.1)
  have ca : c (f 2) (f 0) ∉ F := by rw [f0,f2,sym z y];exact e.2
  have ne : c (f 2) (f 0) ∉ links c f 2 := by
    rw [f0,f2,sym z y,cols,sym y v,mem_insert,mem_singleton]
    exact fun j => j.elim diff e.1
  refine ⟨snoc f 2 (f 0),(snoc_old _ _ (Nat.zero_le 2)).trans f0,
    by rw [snoc_last,snoc_old _ _ (Nat.zero_le 2)],?_,p.diff_snoc ne,?_⟩
  · intro i hi j hj eq
    simp only [mem_coe,mem_range] at hi hj
    rw [snoc_old _ _ (by omega : i ≤ 2),snoc_old _ _ (by omega : j ≤ 2)] at eq
    exact p.inj (mem_range.mpr hi) (mem_range.mpr hj) eq
  · intro i hi
    rw [snoc_old _ _ (by omega : i ≤ 2)]
    refine ⟨p.sub _ (by omega),?_⟩
    rcases Nat.lt_or_eq_of_le (show i ≤ 2 by omega) with il | rfl
    · rw [snoc_old _ _ il]; exact p.ok i il
    · rw [snoc_last]; exact ca

end Rainbow.Dual

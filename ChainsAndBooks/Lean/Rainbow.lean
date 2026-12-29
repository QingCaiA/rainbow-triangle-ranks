import Rainbow.Growth

open Finset
namespace Rainbow.Shared

def target : (Fin 11 ⊕ Folio.Book.Node 3) → (Fin 11 ⊕ Folio.Book.Node 3) → Prop :=
  unionGraph 5 (Folio.Book.adj 3)

/-- Least tail threshold for the specific 16-vertex graph. -/
theorem t5_b3_threshold :
    ∃ C D K : ℕ, 1 ≤ C ∧ 1 ≤ D ∧ ∀ k ≥ K,
      ∃ g : ℕ, IsLeast {N | Graph.Universal univ target k N} g ∧
        (k:ℝ)^((6:ℝ)/5) < (C:ℝ)*g ∧ (g:ℝ) ≤ (D:ℝ)*(k:ℝ)^((6:ℝ)/5) := by
  obtain ⟨C,D,K,h,j,all⟩ := t5_b3
  exact ⟨C,D,K,h,j,fun k hk => ⟨_,(all k hk).2⟩⟩

end Rainbow.Shared

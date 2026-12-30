import Rainbow.WithBooks

open Finset Filter
namespace Rainbow.Dual
open Crown.Eight Damage ChainRate

abbrev Vertex := (Fin 2 × P) ⊕ (Fin 1 × Book.Node 3)
def target : Vertex → Vertex → Prop := Bridge.sumGraph graph (Book.adj 3) 2 1

noncomputable def scaleD (k : ℕ) : ℝ := ((k:ℝ)^4 / Real.log k)^((1:ℝ)/3)

theorem literal_eight :
    e3 = ({(0,5),(0,1),(1,2),(2,0),(0,3),(3,4),(4,0),(5,6),(6,7),(7,5)}
        : Finset (P × P)) := by decide

theorem literal_book (x y : Book.Node 3) :
    Book.adj 3 x y ↔ x ≠ y ∧ (x = Book.l ∨ x = Book.r ∨ y = Book.l ∨ y = Book.r) := by
  rcases x with (_|(_|i)) <;> rcases y with (_|(_|j)) <;>
    simp [Book.adj,Book.arc,Book.l,Book.r,Book.leaf]

theorem literal_union :
    (∀ (i j : Fin 2) (x y : P), target (.inl (i,x)) (.inl (j,y)) ↔ i = j ∧ graph x y) ∧
    (∀ (i j : Fin 1) (x y : Book.Node 3), target (.inr (i,x)) (.inr (j,y)) ↔ Book.adj 3 x y) ∧
    (∀ x y, ¬ target (.inl x) (.inr y) ∧ ¬ target (.inr y) (.inl x)) := by
  refine ⟨fun _ _ _ _ => Iff.rfl,?_,fun _ _ => ⟨id,id⟩⟩
  intro i j x y
  exact ⟨fun e => e.2,fun e => ⟨Subsingleton.elim i j,e⟩⟩

/-- Exact order in the original full-tail semantics. The failed vector
also permits arbitrary deletion of 16 vertices and 256 colours for the book.
M and N are the actual least starts before and after adjoining the book. -/
theorem exact_order :
    ∃ J K : ℕ, 0 < J ∧ 1 ≤ K ∧ ∀ k ≥ K,
      let n := ⌊scaleD k / J⌋₊
      2*k ≤ n ∧
      (∃ w : Fin k → ℕ, (∑ i, w i) = n.choose 2 ∧
        (∃ c : Fin n → Fin n → Fin k, Matches w c) ∧
        ∀ c : Fin n → Fin n → Fin k, Matches w c →
          Graph.Copy c univ (many graph 2) ∧
          Overlay.Fresh c (many (Book.adj 3) 1) 16 256 ∧ Graph.Copy c univ target) ∧
      ∃ M N : ℕ,
        IsLeast {i | Graph.Universal univ (many graph 2) k i} M ∧
        IsLeast {i | Graph.Universal univ target k i} N ∧
        n < N ∧ N ≤ M ∧ scaleD k / J < N ∧ (M:ℝ) ≤ 131*scaleD k ∧
        (N:ℝ) ≤ 131*scaleD k ∧ M < 131*J*N := by
  obtain ⟨J,K,jp,jk,ok⟩ := law 2 3 (by decide) (by decide)
  obtain ⟨l,base⟩ := eventually_atTop.1 (regular.and (repeated_top 2 (by decide)))
  refine ⟨J,max K (l+1),jp,by omega,?_⟩
  intro k hk
  obtain ⟨reg,M,g,cap⟩ := base k (by omega)
  have b := ok k (by omega) 1 le_rfl (by rw [one_mul];omega)
  rw [one_book reg,show rate k = scaleD k from formula reg] at b
  rw [show rate k = scaleD k from formula reg] at cap
  obtain ⟨lo,w,N,f,fail,low,up⟩ := b
  have nm : N ≤ M := f.2 (Overlay.left_tail _ g.1)
  have cut : scaleD k < (N:ℝ)*J := (div_lt_iff₀ (Nat.cast_pos.mpr jp)).mp low
  have bound : (M:ℝ) < 131*J*N := by linarith only [cap,cut]
  refine ⟨lo,?_,M,N,g,f,fail,nm,low,cap,up,by exact_mod_cast bound⟩
  unfold Together at w
  rw [show Fintype.card (Fin 2 × P) = 16 by simp [P]] at w
  exact w

end Rainbow.Dual

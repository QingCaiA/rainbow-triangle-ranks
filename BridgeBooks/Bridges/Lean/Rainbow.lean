import Rainbow.ExactTarget
import Mathlib.Data.Fintype.Sum

/-! A separate edge list on 0,...,20. Check semantic agreement with the
R49 target, even on arbitrary host colourings. -/
open Finset Filter
namespace Rainbow.Dual
noncomputable section

noncomputable def code : Vertex → Fin 21 :=
  Sum.elim (fun z => ⟨8*z.1.val + z.2.val, by omega⟩)
    (fun z => z.2.elim 16 fun j => j.elim 17 fun i => ⟨18+i.val, by omega⟩)

noncomputable def edges21 : Finset (Fin 21 × Fin 21) :=
  {(0,1),(0,2),(1,2),(0,3),(0,4),(3,4),(0,5),(5,6),(5,7),(6,7),
   (8,9),(8,10),(9,10),(8,11),(8,12),(11,12),(8,13),(13,14),(13,15),(14,15),
   (16,17),(16,18),(17,18),(16,19),(17,19),(16,20),(17,20)}

def G21 (x y : Fin 21) := (x,y) ∈ edges21 ∨ (y,x) ∈ edges21

private lemma left_code (i : Fin 2) (x : Fin 8) :
    (code (.inl (i,x))).val = 8*i.val+x.val := rfl
private lemma spine_a (i : Fin 1) : (code (.inr (i,none))).val = 16 := rfl
private lemma spine_b (i : Fin 1) : (code (.inr (i,some none))).val = 17 := rfl
private lemma page_code (i : Fin 1) (x : Fin 3) :
    (code (.inr (i,some (some x)))).val = 18+x.val := rfl

theorem bijective : Function.Bijective code := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  constructor
  · rintro (⟨i,x⟩|⟨j,(_|(_|x))⟩) (⟨l,y⟩|⟨m,(_|(_|y))⟩) e <;>
      have z := congrArg Fin.val e <;> simp [left_code,spine_a,spine_b,page_code] at z ⊢ <;> try omega
    have il : i = l := by
      by_contra ne
      rcases lt_or_gt_of_ne ne with a|a <;> omega
    subst l
    simp_all
    exact Fin.ext z
  simp [Vertex,Crown.Eight.P,Book.Node]

set_option maxHeartbeats 1000000 in
theorem count_edges : edges21.card = 27 ∧ Graph.Oriented edges21 := by
  unfold Graph.Oriented
  decide

private theorem opt_forall {A : Type} (p : Option A → Prop) :
    (∀ i, p i) ↔ p none ∧ ∀ x, p (some x) := by
  constructor
  · exact fun e => ⟨e none,fun _ => e _⟩
  rintro ⟨a,b⟩ (_|i)
  · exact a
  exact b i

set_option maxHeartbeats 3200000 in
set_option synthInstance.maxSize 4096 in
theorem adjacency : ∀ x y, target x y ↔ G21 (code x) (code y) := by
  suffices z : (∀ i u j v, (i = j ∧ Crown.Eight.graph u v) ↔
        G21 (code (.inl (i,u))) (code (.inl (j,v)))) ∧
      (∀ i u j v, ¬ G21 (code (.inl (i,u))) (code (.inr (j,v)))) ∧
      (∀ i u j v, (u ≠ v ∧ (u = Book.l ∨ u = Book.r ∨ v = Book.l ∨ v = Book.r)) ↔
        G21 (code (.inr (i,u))) (code (.inr (j,v)))) by
    rintro (⟨i,u⟩|⟨i,u⟩) (⟨j,v⟩|⟨j,v⟩)
    · exact (literal_union.1 i j u v).trans (z.1 i u j v)
    · exact iff_of_false (literal_union.2.2 _ _).1 (z.2.1 i u j v)
    · exact iff_of_false (literal_union.2.2 _ _).2 (fun t => z.2.1 j v i u (Or.symm t))
    exact (literal_union.2.1 i j u v).trans ((literal_book u v).trans (z.2.2 i u j v))
  unfold G21 Book.Node
  refine ⟨?_,?_,?_⟩
  · decide
  · simp only [opt_forall]
    decide
  simp [opt_forall,Book.l,Book.r]
  decide

theorem copies_iff {V C : Type*} {c : V → V → C} :
    Graph.Copy c univ target ↔ Graph.Copy c univ G21 := by
  let e := Equiv.ofBijective code bijective
  have law (x y : Vertex) : target x y ↔ G21 (e x) (e y) := adjacency _ _
  have back (i j : Fin 21) : target (e.symm i) (e.symm j) ↔ G21 i j := by
    rw [law,e.apply_symm_apply,e.apply_symm_apply]
  constructor
  · rintro ⟨f,inj,p⟩
    refine ⟨fun i => f (e.symm i),fun _ _ _ _ h => e.symm.injective (inj (mem_univ _) (mem_univ _) h),?_⟩
    intro x _ y _ a u _ v _ b h
    rcases p _ (mem_univ _) _ (mem_univ _) ((back x y).mpr a) _ (mem_univ _) _ (mem_univ _)
        ((back u v).mpr b) h with z|z
    · exact .inl ⟨e.symm.injective z.1,e.symm.injective z.2⟩
    exact .inr ⟨e.symm.injective z.1,e.symm.injective z.2⟩
  rintro ⟨f,inj,p⟩
  refine ⟨fun i => f (e i),fun _ _ _ _ h => e.injective (inj (mem_univ _) (mem_univ _) h),?_⟩
  intro x _ y _ a u _ v _ b h
  rcases p _ (mem_univ _) _ (mem_univ _) ((law x y).mp a) _ (mem_univ _) _ (mem_univ _)
      ((law u v).mp b) h with z|z
  · exact .inl ⟨e.injective z.1,e.injective z.2⟩
  exact .inr ⟨e.injective z.1,e.injective z.2⟩

theorem all_colours {V C : Type*} {c : V → V → C} (sym : ∀ x y, c x y = c y x) :
    Graph.Copy c univ target ↔
    ∃ f : Fin 21 → V, Function.Injective f ∧ Set.InjOn (tint c f) ↑edges21 := by
  have cov : Graph.Covers G21 univ edges21 := by
    intro x y
    simp [G21]
  rw [copies_iff,Graph.copy_iff cov count_edges.2 sym]
  exact ⟨fun ⟨f,i,j⟩ => ⟨f,fun _ _ h => i (mem_univ _) (mem_univ _) h,j⟩,
    fun ⟨f,i,j⟩ => ⟨f,i.injOn,j⟩⟩

theorem tails_iff (k N : ℕ) :
    Graph.Universal univ target k N ↔ Graph.Universal univ G21 k N := by
  unfold Graph.Universal
  simp only [copies_iff]

theorem numbered :
    ∃ J K : ℕ, 0 < J ∧ 1 ≤ K ∧ ∀ k ≥ K,
      let n := ⌊scaleD k / J⌋₊
      Overlay.Failure G21 k n ∧ ∃ N : ℕ, IsLeast {i | Graph.Universal univ G21 k i} N ∧
        n < N ∧ scaleD k / J < N ∧ (N:ℝ) ≤ 131*scaleD k := by
  obtain ⟨J,K,jp,kp,ok⟩ := exact_order
  refine ⟨J,K,jp,kp,?_⟩
  intro k hk
  obtain ⟨_,⟨w,ws,ex,hit⟩,_,N,_,l,a,_,b,_,d,_⟩ := ok k hk
  exact ⟨⟨w,ws,ex,fun c hc => copies_iff.mp (hit c hc).2.2⟩,N,
    ⟨(tails_iff k N).mp l.1,fun _ h => l.2 ((tails_iff _ _).mpr h)⟩,a,b,d⟩

end
end Rainbow.Dual

import Rainbow.Shared

open Finset
namespace Rainbow.Shared
open Long ChainRate Folio.Link Folio.Damage
variable {W : Type*} {G : W → W → Prop} {m k n u f s : ℕ}
    {c : Fin n → Fin n → Fin k}

/-- The disjoint union. There are no edges between the two summands. -/
noncomputable def unionGraph (m : ℕ) (G : W → W → Prop) :
    (Fin (2*m+1) ⊕ W) → (Fin (2*m+1) ⊕ W) → Prop :=
  Sum.elim (fun i => Sum.elim (fun j => loose m i.val j.val) (fun _ => False))
    (fun x => Sum.elim (fun _ => False) (G x))

def Fresh (c : Fin n → Fin n → Fin k) (G : W → W → Prop) (u f : ℕ) :=
  ∀ (U : Finset (Fin n)) (F : Finset (Fin k)), U.card ≤ u → F.card ≤ f →
    Protected c (univ \ U) F G

/-- Keep the chain ordered. Banning even the colours of all nonedges among
its vertices, and the diagonal values, is affordable. -/
theorem combine [Fintype W] (one : Inside c univ m)
    (rest : Fresh c G (2*m+1) ((2*m+1)^2)) :
    Graph.Copy c univ (unionGraph m G) := by
  obtain ⟨g,_,inj,rain⟩ := one
  let a (i : Fin (2*m+1)) := g i.val
  let d (t : Fin (2*m+1) × Fin (2*m+1)) := c (a t.1) (a t.2)
  let U := univ.image a
  let F := univ.image d
  have hu : U.card ≤ 2*m+1 := card_image_le.trans (by simp)
  have hf : F.card ≤ (2*m+1)^2 := card_image_le.trans (by simp [sq])
  obtain ⟨b,bi,bv,bc,bf⟩ := rest U F hu hf
  have sep (i : Fin (2*m+1)) (y : W) : a i ≠ b y :=
    fun h => (mem_sdiff.mp (bv y)).2 (mem_image.mpr ⟨i,mem_univ _,h⟩)
  have paint (i j : Fin (2*m+1)) (v w : W) (h : G v w) : c (a i) (a j) ≠ c (b v) (b w) :=
    fun t => bf v w h (mem_image.mpr ⟨(i,j),mem_univ _,t⟩)
  have idx (i : Fin (2*m+1)) : i.val ∈ range (2*m+1) := mem_range.mpr i.isLt
  refine ⟨Sum.elim a b,?_,?_⟩
  · rintro (i|x) _ (j|y) _ e
    · exact congrArg Sum.inl (Fin.ext (inj (idx i) (idx j) e))
    · exact (sep i y e).elim
    · exact (sep j x e.symm).elim
    exact congrArg Sum.inr (bi e)
  rintro (i|x) _ (j|y) _ h (v|l) _ (w|t) _ z e <;>
    simp only [unionGraph,Sum.elim] at h z <;> try contradiction
  · rcases rain _ (idx i) _ (idx j) h _ (idx v) _ (idx w) z e with eq|eq
    · exact .inl ⟨congrArg Sum.inl (Fin.ext eq.1),congrArg Sum.inl (Fin.ext eq.2)⟩
    exact .inr ⟨congrArg Sum.inl (Fin.ext eq.1),congrArg Sum.inl (Fin.ext eq.2)⟩
  · exact (paint i j l t z e).elim
  · exact (paint v w x y h e.symm).elim
  rcases bc x y h l t z e with eq|eq
  · exact .inl ⟨congrArg Sum.inr eq.1,congrArg Sum.inr eq.2⟩
  exact .inr ⟨congrArg Sum.inr eq.1,congrArg Sum.inr eq.2⟩

theorem batch [Fintype W] (rest : Fresh c G (u+(s-1)*Fintype.card W)
    (f+(s-1)*(Fintype.card W)^2)) : Fresh c (many G s) u f := by
  intro U F hu hf
  apply packB
  intro X Y hx hy
  exact rest _ _ ((card_union_le ..).trans (Nat.add_le_add hu hx))
    ((card_union_le ..).trans (Nat.add_le_add hf hy))

theorem restrict [Fintype W] (hit : Graph.Copy c univ (unionGraph m G)) :
    Graph.Copy c (range (2*m+1)) (loose m) := by
  obtain ⟨g,inj,rain⟩ := hit
  let a (i : ℕ) : Fin (2*m+1) := if h : i < 2*m+1 then ⟨i,h⟩ else ⟨0,by omega⟩
  have val (i) (hi : i ∈ range (2*m+1)) : (a i).val = i := by simp [a,mem_range.mp hi]
  have left (i j) (h : Sum.inl (a i) = (Sum.inl (a j) : Fin (2*m+1) ⊕ W))
      (hi : i ∈ range (2*m+1)) (hj : j ∈ range (2*m+1)) : i = j :=
    (val i hi).symm.trans ((congrArg Fin.val (Sum.inl.inj h)).trans (val j hj))
  have edge (i) (hi : i ∈ range (2*m+1)) (j) (hj : j ∈ range (2*m+1)) (h : loose m i j) :
      unionGraph m G (.inl (a i)) (.inl (a j)) := by
    simpa only [unionGraph,Sum.elim,val i hi,val j hj] using h
  refine ⟨fun i => g (.inl (a i)),fun i hi j hj e =>
    left i j (inj (mem_univ _) (mem_univ _) e) hi hj,?_⟩
  intro i hi j hj ij x hx y hy xy e
  rcases rain _ (mem_univ _) _ (mem_univ _) (edge _ hi _ hj ij)
    _ (mem_univ _) _ (mem_univ _) (edge _ hx _ hy xy) e with t|t
  · exact .inl ⟨left _ _ t.1 hi hx,left _ _ t.2 hj hy⟩
  exact .inr ⟨left _ _ t.1 hi hy,left _ _ t.2 hj hx⟩

theorem project_upper [Fintype W] {r x : ℕ} (hr : 2 ≤ r) (hm : 2*r ≤ m)
    (xp : 1 ≤ x) (small : x^r ≤ k) (large : k ≤ x^(2*r+1)) :
    Graph.Universal univ (unionGraph m G) k ((8*r+12)*k*x) := by
  intro n hn e he
  obtain ⟨d,sc,mt,no⟩ := (original m k _).mp
    (Cascade.deepUpper hr hm xp small large) n hn e he
  exact ⟨d,sc,mt,fun copy => no (restrict copy)⟩

end Rainbow.Shared

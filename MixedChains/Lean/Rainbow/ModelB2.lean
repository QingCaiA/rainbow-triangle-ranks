import Rainbow.Tail

open Finset
namespace Rainbow.Loose
open ChainRate Long Packing
variable {k n l m d t f r i : ℕ} {c : Fin n → Fin n → Fin k}
  {T U S : Finset (Fin n)} {P Q F : Finset (Fin k)} {L : ℕ → ℕ}

/-- T and P are resource supersets. The witness uses only the displayed indices and edges. -/
def Row (c : Fin n → Fin n → Fin k) (l : ℕ) (T : Finset (Fin n)) (P : Finset (Fin k)) :=
  ∃ u : ℕ → Fin n, (∀ i ∈ range (2*l+1), u i ∈ T) ∧ Set.InjOn u ↑(range (2*l+1)) ∧
    (∀ i j, loose l i j → c (u i) (u j) ∈ P) ∧
    ∀ a ∈ range (2*l+1), ∀ b ∈ range (2*l+1), loose l a b →
    ∀ v ∈ range (2*l+1), ∀ w ∈ range (2*l+1), loose l v w →
      c (u a) (u b) = c (u v) (u w) → (a=v ∧ b=w) ∨ (a=w ∧ b=v)

inductive Batch (c : Fin n → Fin n → Fin k) (L : ℕ → ℕ) :
    ℕ → Finset (Fin n) → Finset (Fin k) → Prop
  | nil : Batch c L 0 ∅ ∅
  | add {i T U P Q} : Batch c L i T P → Row c (L i) U Q →
      Disjoint T U → Disjoint P Q → Batch c L (i+1) (T ∪ U) (P ∪ Q)

def Has (c : Fin n → Fin n → Fin k) (S : Finset (Fin n)) (F : Finset (Fin k))
    (L : ℕ → ℕ) (m : ℕ) :=
  ∃ T P, Batch c L m T P ∧ T ⊆ S ∧ Disjoint P F

def Works (L : ℕ → ℕ) (m k t f N : ℕ) :=
  ∀ n ≥ N, ∀ e : Fin k → ℕ, (∑ i,e i) = n.choose 2 →
    ∃ c : Fin n → Fin n → Fin k, Matches e c ∧
      ∃ S : Finset (Fin n), ∃ F : Finset (Fin k), n-S.card ≤ t ∧ F.card ≤ f ∧ ¬Has c S F L m

noncomputable def G (L : ℕ → ℕ) (m k t f : ℕ) := sInf {N | Works L m k t f N}
noncomputable def dep (l : ℕ) := (l+1)/2

/-- r indexes the last full level of the quota vector. A sole top odd chain
    can use group zero when no colour is forbidden. -/
def Profile (r : ℕ) (L : ℕ → ℕ) (m f : ℕ) :=
  2 ≤ r ∧ 1 ≤ m ∧ (∀ i < m, 3 ≤ L i) ∧
  (∀ i j, i ≤ j → j < m → L j ≤ L i) ∧
  (∀ i < m, dep (L i) ≤ r ∨ (i = 0 ∧ f = 0 ∧ L 0 = 2*r+1)) ∧
  (2*r ≤ L 0 ∨ ∃ i < m, r = dep (L i) ∧ 1 ≤ f+i)

def Fits (r : ℕ) (L : ℕ → ℕ) (m f t k x C : ℕ) :=
  C*(t+1)*x^dep (L 0) ≤ k ∧ C*x^(2*r+1) ≤ k ∧
  ∀ i < m, dep (L i) ≤ r → C*(f+i+1)*x^(2*dep (L i)+1) ≤ k

lemma Row.inside (row : Row c l T P) (sub : T ⊆ S) : Inside c S l := by
  obtain ⟨u,a,b,_,d⟩ := row
  exact ⟨u,fun i h => sub (a i h),b,d⟩

lemma Row.change {b : Fin n → Fin n → Fin k} (row : Row c l T P)
    (same : ∀ x y, c x y ∈ P → b x y = c x y) : Row b l T P := by
  obtain ⟨u,a,g,h,z⟩ := row
  refine ⟨u,a,g,fun i j e => ?_,?_⟩
  · rw [same _ _ (h i j e)]; exact h i j e
  intro i hi j hj e v hv w hw y eq
  rw [same _ _ (h i j e),same _ _ (h v w y)] at eq
  exact z _ hi _ hj e _ hv _ hw y eq

lemma Batch.first (h : Batch c L m T P) (mp : 1 ≤ m) (sub : T ⊆ S) :
    Inside c S (L 0) := by
  induction h with
  | nil => omega
  | @add i A B I J h row _ _ ih =>
    by_cases z : i = 0
    · subst i; exact row.inside (subset_union_right.trans sub)
    exact ih (by omega) (subset_union_left.trans sub)

lemma Batch.prefix (h : Batch c L m T P) (le : i ≤ m) :
    ∃ U Q, Batch c L i U Q ∧ U ⊆ T ∧ Q ⊆ P := by
  induction h with
  | nil => rw [show i=0 by omega];exact ⟨_,_,.nil,Subset.rfl,Subset.rfl⟩
  | @add j A B I J h row a b ih =>
    by_cases z : i = j+1
    · subst i; exact ⟨_,_,.add h row a b,Subset.rfl,Subset.rfl⟩
    obtain ⟨_,_,g,s,t⟩ := ih (by omega)
    exact ⟨_,_,g,s.trans subset_union_left,t.trans subset_union_left⟩

lemma Batch.hit (h : Batch c L m T P)
    (meet : ∀ i < m, ∀ U Q, Row c (L i) U Q → ¬Disjoint Q F) :
    m ≤ (P ∩ F).card := by
  induction h with
  | nil => exact Nat.zero_le _
  | @add i A B I J _ row _ dis ih =>
    obtain ⟨j,u,v⟩ := not_disjoint_iff.mp (meet _ (by omega) _ _ row)
    have sub : insert j (I ∩ F) ⊆ (I ∪ J) ∩ F := insert_subset
      (mem_inter.mpr ⟨mem_union_right _ u,v⟩) (inter_subset_inter subset_union_left Subset.rfl)
    have out : j ∉ I ∩ F := fun z => disjoint_left.mp dis (mem_inter.mp z).1 u
    have a := card_le_card sub
    rw [card_insert_of_not_mem out] at a
    have b := ih (fun l z => meet l (by omega))
    omega

theorem pieceRow (sc : ∀ u v, c u v = c v u) (g : Piece c S d false T P) (len : l ≤ 2*d) :
    Row c l T P ∧ T ⊆ S := by
  refine ⟨?_,(g.expand Subset.rfl).1⟩
  cases g with
  | one twin =>
    obtain ⟨_,_,p⟩ := twin.run sc
    obtain ⟨u,_,im,inj,col,rain⟩ := label sc p
    have sort (i j) (e : loose l i j) : Ordered (2*d) i j ∨ Ordered (2*d) j i := by
      obtain ⟨ne,k,h,a,b,v,w⟩ := e
      rcases lt_or_gt_of_ne ne with z|z
      · exact .inl ⟨⟨ne,k,h.trans_le len,a,b,v,w⟩,z⟩
      exact .inr ⟨⟨ne.symm,k,h.trans_le len,v,w,a,b⟩,z⟩
    refine ⟨u,fun i h => im i (by have := mem_range.mp h;omega),?_,?_,?_⟩
    · intro i a j b e
      have := mem_range.mp a
      have := mem_range.mp b
      exact inj i (by omega) j (by omega) e
    · intro i j e
      rcases sort i j e with a|a
      · exact col i j a
      rw [sc];exact col j i a
    intro i _ j _ a v _ y _ b e
    rcases sort i j a with q|q <;> rcases sort v y b with z|z
    · exact .inl (rain _ _ q _ _ z e)
    · exact .inr (rain _ _ q _ _ z (e.trans (sc ..)))
    · exact .inr (rain _ _ q _ _ z ((sc ..).trans e)).symm
    exact .inl (rain _ _ q _ _ z ((sc ..).trans (e.trans (sc ..)))).symm

noncomputable def slot (r : ℕ) := (4*r+3)^2 + 12*(r+1)

theorem firstRow (g : Inside c S (2*r+1)) :
    ∃ T P, Row c (2*r+1) T P ∧ T ⊆ S ∧ T.card ≤ slot r ∧ P.card ≤ slot r := by
  obtain ⟨u,mem,inj,rain⟩ := g
  let T := (range (2*(2*r+1)+1)).image u
  let P := T.biUnion fun v => T.image (c v)
  have im (i) (h : i ∈ range (2*(2*r+1)+1)) : u i ∈ T := mem_image_of_mem _ h
  have sz : T.card ≤ 4*r+3 := card_image_le.trans (by rw [card_range];omega)
  refine ⟨T,P,⟨u,im,inj,?_,rain⟩,?_,by unfold slot;omega,?_⟩
  · rintro i j ⟨_,v,hv,_,_,_,_⟩
    exact mem_biUnion.mpr ⟨u i,im i (mem_range.mpr (by omega)),
      mem_image_of_mem _ (im j (mem_range.mpr (by omega)))⟩
  · intro v hv
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
    exact mem i hi
  apply (card_biUnion_le_card_mul T _ T.card (fun _ _ => card_image_le)).trans
  rw [← pow_two]
  exact (Nat.pow_le_pow_left sz 2).trans (Nat.le_add_right ..)

end Rainbow.Loose

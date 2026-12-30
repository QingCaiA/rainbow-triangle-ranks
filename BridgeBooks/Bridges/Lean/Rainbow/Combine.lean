import Rainbow.Overlay
import Rainbow.Assembly
import Rainbow.Simultaneous
import Rainbow.AnyBudget

open Finset
namespace Rainbow.Overlay
open Link
variable {p q k n u v N : ℕ} {A B : Type*} {G : A → A → Prop} {H : B → B → Prop}
  {c : Fin n → Fin n → Fin k}

noncomputable def merge (f : Fin k → Fin p) (c : Fin n → Fin n → Fin k) (x y : Fin n) := f (c x y)

theorem exact_merge {e : Fin p → ℕ} {w : Fin k → ℕ} {f : Fin k → Fin p}
    (cut : Cut e w f) (h : Matches w c) : Matches e (merge f c) := by
  refine ⟨fun x y => congrArg f (h.1 x y),?_⟩
  intro i
  let S := univ.filter fun j => f j = i
  have same : pairs (merge f c) univ {i} = pairs c univ S := by
    ext ⟨x,y⟩
    simp [S,merge]
  rw [mass,same,← mass,mass_sum,← cut i,mul_sum]
  unfold S
  rw [sum_filter]
  apply sum_congr rfl
  intro j _
  rw [h.2]
  split <;> simp

def Fresh (c : Fin n → Fin n → Fin k) (G : A → A → Prop) (u v : ℕ) :=
  ∀ U : Finset (Fin n), ∀ F : Finset (Fin k), U.card ≤ u → F.card ≤ v →
    Protected c (univ \ U) F G

def Stock (G : A → A → Prop) (p n u v : ℕ) :=
  ∃ e : Fin p → ℕ, (∑ i,e i) = n.choose 2 ∧
    ∀ c : Fin n → Fin n → Fin p, Matches e c → Fresh c G u v

def Joint (G : A → A → Prop) (H : B → B → Prop) (k n x y u v : ℕ) :=
  ∃ w : Fin k → ℕ, (∑ i,w i) = n.choose 2 ∧
    (∃ c : Fin n → Fin n → Fin k, Matches w c) ∧
    ∀ c : Fin n → Fin n → Fin k, Matches w c → Fresh c G x y ∧ Fresh c H u v

theorem lift_fresh (f : Fin k → Fin p) (h : Fresh (merge f c) G u v) :
    Fresh c G u v := by
  intro U F a b
  obtain ⟨g,i,s,z,r⟩ := h U (F.image f) a (card_image_le.trans b)
  exact ⟨g,i,s,fun x y e w t l d => z x y e w t l (congrArg f d),
    fun x y e d => r x y e (mem_image_of_mem f d)⟩

theorem twin {x y : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) (fit : p+q ≤ k+1)
    (a : Stock G p n x y) (b : Stock H q n u v) :
    Joint G H k n x y u v := by
  obtain ⟨e,es,eh⟩ := a
  obtain ⟨t,ts,th⟩ := b
  have bound (m : ℕ) (z : Fin m → ℕ) : count z ≤ m :=
    (card_filter_le ..).trans (by simp)
  obtain ⟨w,f,g,s,l,r⟩ := overlay hp hq e t (es.trans ts.symm)
    ((Nat.add_le_add (bound p e) (bound q t)).trans fit)
  exact ⟨w,s.trans es,any_budget (by omega) _ (s.trans es),fun c h =>
    ⟨lift_fresh f (eh _ (exact_merge l h)),lift_fresh g (th _ (exact_merge r h))⟩⟩

def union (G : A → A → Prop) (H : B → B → Prop) : A ⊕ B → A ⊕ B → Prop :=
  Sum.elim (fun x => Sum.elim (G x) (fun _ => False))
    (fun y => Sum.elim (fun _ => False) (H y))

theorem splice [Fintype A] [Fintype B] {U : Finset (Fin n)} {F : Finset (Fin k)}
    {g : A → Fin n} (i : Function.Injective g) (s : ∀ x, g x ∈ U) (d : Link.Unique c G g)
    (b : Protected c (univ \ U) F H) (cover : ∀ x y, G x y → c (g x) (g y) ∈ F) :
    Graph.Copy c univ (union G H) := by
  obtain ⟨h,j,t,e,r⟩ := b
  have apart (x y) : g x ≠ h y := fun l => (mem_sdiff.mp (t y)).2 (l ▸ s x)
  refine ⟨Sum.elim g h,?_,?_⟩
  · rintro (x|x) _ (y|y) _ l
    · exact congrArg Sum.inl (i l)
    · exact (apart _ _ l).elim
    · exact (apart _ _ l.symm).elim
    exact congrArg Sum.inr (j l)
  rintro (x|x) _ (y|y) _ xy (a|a) _ (b|b) _ ab l <;>
    simp only [union,Sum.elim] at xy ab l <;> try contradiction
  · rcases d x y xy a b ab l with w|w
    · exact .inl ⟨congrArg Sum.inl w.1,congrArg Sum.inl w.2⟩
    exact .inr ⟨congrArg Sum.inl w.1,congrArg Sum.inl w.2⟩
  · exact (r a b ab (l ▸ cover _ _ xy)).elim
  · exact (r x y xy (l.symm ▸ cover _ _ ab)).elim
  rcases e x y xy a b ab l with w|w
  · exact .inl ⟨congrArg Sum.inr w.1,congrArg Sum.inr w.2⟩
  exact .inr ⟨congrArg Sum.inr w.1,congrArg Sum.inr w.2⟩

theorem left_tail [Fintype A] [Fintype B] (H : B → B → Prop)
    (up : Graph.Universal univ G k N) : Graph.Universal univ (union G H) k N := by
  intro n hn w s
  obtain ⟨c,h,e,z⟩ := up n hn w s
  refine ⟨c,h,e,?_⟩
  rintro ⟨a,inj,d⟩
  refine z ⟨fun x => a (.inl x),fun _ _ _ _ l => Sum.inl.inj
    (inj (mem_univ _) (mem_univ _) l),?_⟩
  intro x _ y _ xy u _ v _ uv l
  rcases d (.inl x) (mem_univ _) (.inl y) (mem_univ _) xy
    (.inl u) (mem_univ _) (.inl v) (mem_univ _) uv l with t|t
  · exact .inl ⟨Sum.inl.inj t.1,Sum.inl.inj t.2⟩
  exact .inr ⟨Sum.inl.inj t.1,Sum.inl.inj t.2⟩
theorem right_tail [Fintype A] [Fintype B] (G : A → A → Prop)
    (up : Graph.Universal univ H k N) : Graph.Universal univ (union G H) k N := by
  intro n hn w s
  obtain ⟨c,h,e,z⟩ := up n hn w s
  refine ⟨c,h,e,?_⟩
  rintro ⟨a,inj,d⟩
  refine z ⟨fun x => a (.inr x),fun _ _ _ _ l => Sum.inr.inj
    (inj (mem_univ _) (mem_univ _) l),?_⟩
  intro x _ y _ xy u _ v _ uv l
  rcases d (.inr x) (mem_univ _) (.inr y) (mem_univ _) xy
    (.inr u) (mem_univ _) (.inr v) (mem_univ _) uv l with t|t
  · exact .inl ⟨Sum.inr.inj t.1,Sum.inr.inj t.2⟩
  exact .inr ⟨Sum.inr.inj t.1,Sum.inr.inj t.2⟩

def Failure (G : A → A → Prop) [Fintype A] (k n : ℕ) :=
  ∃ w : Fin k → ℕ, (∑ i,w i) = n.choose 2 ∧
    (∃ c : Fin n → Fin n → Fin k, Matches w c) ∧
    ∀ c : Fin n → Fin n → Fin k, Matches w c → Graph.Copy c univ G

theorem glue [Fintype A] [Fintype B] (hp : 1 ≤ p) (hq : 1 ≤ q) (fit : p+q ≤ k+1)
    (a : Failure G p n) (b : Stock H q n (Fintype.card A) (Fintype.card A^2)) :
    Failure (union G H) k n := by
  obtain ⟨w,s,_,h⟩ := a
  have low : Stock G p n 0 0 := by
    refine ⟨w,s,?_⟩
    intro c mt U F hu hf
    rw [card_eq_zero.mp (by omega : U.card = 0),card_eq_zero.mp (by omega : F.card = 0),
      sdiff_empty]
    obtain ⟨g,i,d⟩ := h c mt
    exact ⟨g,fun _ _ e => i (mem_univ _) (mem_univ _) e,fun _ => mem_univ _,
      fun _ _ e _ _ z => d _ (mem_univ _) _ (mem_univ _) e _ (mem_univ _) _ (mem_univ _) z,
      fun _ _ _ => by simp⟩
  obtain ⟨t,ts,ex,both⟩ := twin hp hq fit low b
  refine ⟨t,ts,ex,?_⟩
  intro c mt
  obtain ⟨l,r⟩ := both c mt
  obtain ⟨g,i,_,d,_⟩ := l ∅ ∅ (by simp) (by simp)
  let U := univ.image g
  let F := univ.image fun z : A × A => c (g z.1) (g z.2)
  exact splice i (fun x => mem_image_of_mem g (mem_univ x)) d
    (r U F (card_image_le.trans (by simp)) (card_image_le.trans (by simp [sq])))
    (fun x y _ => mem_image.mpr ⟨(x,y),mem_univ _,rfl⟩)

theorem finish [Fintype A] (w : Failure G k n) (up : Graph.Universal univ G k N) :
    ∃ M : ℕ, IsLeast {i | Graph.Universal univ G k i} M ∧ n < M ∧ M ≤ N := by
  classical
  have ex : ∃ i, Graph.Universal univ G k i := ⟨_,up⟩
  refine ⟨Nat.find ex,Nat.isLeast_find ex,?_,Nat.find_min' ex up⟩
  by_contra! h
  obtain ⟨e,s,_,force⟩ := w
  obtain ⟨c,a,b,z⟩ := Nat.find_spec ex _ h e s
  exact z (force _ ⟨a,b⟩)

end Rainbow.Overlay

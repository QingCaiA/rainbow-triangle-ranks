import Rainbow.Pack92
import Rainbow.Labels
import Rainbow.Upper92

/-! The disjoint union has a single colour budget. A collision may come
    from two central edges in one component or one in each of two components. -/

open Finset
namespace Rainbow.Ranks
open ChainRate PruneRank
variable {V C : Type*} [DecidableEq V] [DecidableEq C]
  {S : Finset V} {c : V → V → C} {q r k i j x y d : ℕ} {m : ℕ → ℕ}

/-- Component i has m i triangles. Zero gives a single isolated vertex. -/
noncomputable def chainSet (q : ℕ) (m : ℕ → ℕ) : Finset (ℕ × ℕ) :=
  (range q).biUnion fun i => (range (2*m i+1)).image (Prod.mk i)

def chains (m : ℕ → ℕ) (x y : ℕ × ℕ) := x.1 = y.1 ∧ loose (m x.1) x.2 y.2

lemma mem_chainSet : (i,x) ∈ chainSet q m ↔ i < q ∧ x ≤ 2*m i := by
  simp [chainSet,Nat.lt_succ_iff]

lemma chains_loop (m : ℕ → ℕ) (x : ℕ × ℕ) : ¬ chains m x x := fun h => h.2.1 rfl

lemma chains_sym (m : ℕ → ℕ) (x y : ℕ × ℕ) (e : chains m x y) : chains m y x :=
  ⟨e.1.symm,by rw [← e.1]; exact loose_sym _ _ _ e.2⟩

/- The support sets certify global injectivity, including across components. -/
set_option maxHeartbeats 1200000 in
lemma assemble (sc : ∀ u v, c u v = c v u)
    (point : ∃ v, v ∈ S) (T : ℕ → Finset V) (P : ℕ → Finset C)
    (runs : ∀ i < q, ∃ n ≥ m i, ∃ X v w, Long.Run c X n v w (T i) (P i))
    (vertices : ∀ i < q, ∀ j < q, i ≠ j → Disjoint (T i) (T j))
    (colours : ∀ i < q, ∀ j < q, i ≠ j → Disjoint (P i) (P j)) :
    Graph.Copy c (chainSet q m) (chains m) := by
  have labs (i : ℕ) : ∃ f : ℕ → V, i < q →
      (∀ x ≤ 2*m i, f x ∈ T i) ∧ (∀ x ≤ 2*m i, ∀ y ≤ 2*m i, f x = f y → x=y) ∧
      (∀ x y, loose (m i) x y → c (f x) (f y) ∈ P i) ∧
      ∀ x y, loose (m i) x y → ∀ z w, loose (m i) z w →
        c (f x) (f y) = c (f z) (f w) → (x=z ∧ y=w) ∨ (x=w ∧ y=z) := by
    by_cases hi : i < q
    · obtain ⟨n,lim,X,v,w,p⟩ := runs i hi
      obtain ⟨f,_,im,inj,pay,rain⟩ := Long.label sc p
      have sort (x y) (e : loose (m i) x y) :
          Long.Ordered n x y ∨ Long.Ordered n y x := by
        obtain ⟨ne,t,h,a,b,d,g⟩ := e
        rcases lt_or_gt_of_ne ne with l|l
        · exact .inl ⟨⟨ne,t,h.trans_le lim,a,b,d,g⟩,l⟩
        exact .inr ⟨⟨ne.symm,t,h.trans_le lim,d,g,a,b⟩,l⟩
      refine ⟨f,fun _ => ⟨fun x e => im _ (by omega),
        fun x e y g => inj _ (by omega) _ (by omega),?_,?_⟩⟩
      · intro x y e
        rcases sort x y e with l|l
        · exact pay _ _ l
        rw [sc]; exact pay _ _ l
      intro x y a z w b e
      rcases sort x y a with l|l <;> rcases sort z w b with t|t
      · exact .inl (rain _ _ l _ _ t e)
      · exact .inr (rain _ _ l _ _ t (e.trans (sc ..)))
      · exact .inr (rain _ _ l _ _ t ((sc ..).trans e)).symm
      exact .inl (rain _ _ l _ _ t ((sc ..).trans (e.trans (sc ..)))).symm
    obtain ⟨v,_⟩ := point
    exact ⟨fun _ => v,fun e => (hi e).elim⟩
  choose f h using labs
  refine ⟨fun a => f a.1 a.2,?_,?_⟩
  · rintro ⟨i,x⟩ hi ⟨j,y⟩ hj e
    obtain ⟨pi,xi⟩ := mem_chainSet.mp hi
    obtain ⟨pj,yj⟩ := mem_chainSet.mp hj
    change f i x = f j y at e
    have eq : i=j := by
      by_contra ne
      exact disjoint_left.mp (vertices i pi j pj ne) ((h i pi).1 x xi)
        (e.symm ▸ (h j pj).1 y yj)
    subst j
    exact Prod.ext rfl ((h i pi).2.1 _ xi _ yj e)
  rintro ⟨i,x⟩ hi ⟨j,y⟩ _ a ⟨l,z⟩ hl ⟨u,w⟩ _ b e
  change i=j ∧ loose (m i) x y at a
  change l=u ∧ loose (m l) z w at b
  obtain ⟨rfl,a⟩ := a
  obtain ⟨rfl,b⟩ := b
  have pi := (mem_chainSet.mp hi).1
  have pl := (mem_chainSet.mp hl).1
  change c (f i x) (f i y) = c (f l z) (f l w) at e
  have eq : i=l := by
    by_contra ne
    exact disjoint_left.mp (colours i pi l pl ne) ((h i pi).2.2.1 x y a)
      (e.symm ▸ (h l pl).2.2.1 z w b)
  subst l
  rcases (h i pi).2.2.2 _ _ a _ _ b e with d|d
  · exact .inl ⟨Prod.ext rfl d.1,Prod.ext rfl d.2⟩
  exact .inr ⟨Prod.ext rfl d.1,Prod.ext rfl d.2⟩

/-- Arbitrary lengths up to 2r require the store alone. -/
theorem Store.union_copy (s : Store c S r (reserve r q)) (sc : ∀ u v, c u v = c v u)
    (small : ∀ i < q, m i ≤ 2*r) : Graph.Copy c (chainSet q m) (chains m) := by
  obtain ⟨T,P,_,runs,vertices,colours⟩ := s.packClear sc (A:=∅) (B:=∅) (by simp) (by simp)
  obtain ⟨v,hv,_⟩ := s ∅ (by simp)
  apply assemble sc (S:=S) ⟨v,(mem_sdiff.mp hv).1⟩ T P _ vertices colours
  intro i hi
  obtain ⟨X,_,x,y,p⟩ := runs i hi
  exact ⟨_,small i hi,_,_,_,p⟩

lemma replace_disjoint {W : Type*} [DecidableEq W] {T : ℕ → Finset W} {A : Finset W}
    (clear : ∀ i < q, Disjoint (T i) A)
    (sep : ∀ i < q, ∀ j < q, i ≠ j → Disjoint (T i) (T j)) (l : ℕ) :
    ∀ i < q, ∀ j < q, i ≠ j →
      Disjoint (if i=l then A else T i) (if j=l then A else T j) := by
  intro i hi j hj ne
  split_ifs with a b b
  · omega
  · exact (clear j hj).symm
  · exact clear i hi
  exact sep i hi j hj ne

lemma chains_hub (a : Hub (chainSet q m) (chains m) (i,x)) :
    Hub (range (2*m i+1)) (loose (m i)) x := by
  obtain ⟨hi,hx⟩ := mem_chainSet.mp a.1
  refine ⟨mem_range.mpr (by omega),?_⟩
  rintro ⟨w,hw,hit⟩
  refine a.2 ⟨(i,w),mem_chainSet.mpr ⟨hi,by have := mem_range.mp hw; omega⟩,?_⟩
  rintro ⟨j,y⟩ ⟨l,z⟩ ⟨_,hy,hz,xy,xz,yz⟩
  have ij : i=j := xy.1
  have il : i=l := xz.1
  subst j l
  have th := hit y z ⟨mem_range.mpr (by omega),
    mem_range.mpr (Nat.lt_succ_of_le (mem_chainSet.mp hy).2),
    mem_range.mpr (Nat.lt_succ_of_le (mem_chainSet.mp hz).2),xy.2,xz.2,yz.2⟩
  exact th.imp (fun e => Prod.ext rfl e) (fun e => Prod.ext rfl e)

lemma chains_project (a : Peels (chainSet q m) (chains m) d (i,x) (i,y)) :
    Peels (range (2*m i+1)) (loose (m i)) d x y := by
  induction d generalizing x y with
  | zero =>
    obtain ⟨p,t,⟨j,z⟩,hx,hy,hz,xy,xz,yz⟩ := a.start
    have ij : i=j := xz.1
    subst j
    exact ⟨chains_hub p,chains_hub t,z,
      mem_range.mpr (Nat.lt_succ_of_le (mem_chainSet.mp hx).2),
      mem_range.mpr (Nat.lt_succ_of_le (mem_chainSet.mp hy).2),
      mem_range.mpr (Nat.lt_succ_of_le (mem_chainSet.mp hz).2),xy.2,xz.2,yz.2⟩
  | succ d ih =>
    have side (u : ℕ) (h : Branch (Peels (chainSet q m) (chains m) d) (i,u)) :
        Branch (Peels (range (2*m i+1)) (loose (m i)) d) u := by
      obtain ⟨⟨j,z⟩,⟨l,w⟩,ne,a,b⟩ := h
      have ij : i=j := a.edge.1
      have il : i=l := b.edge.1
      subst j l
      exact ⟨z,w,fun e => ne (Prod.ext rfl e),ih a,ih b⟩
    obtain ⟨p,s,t⟩ := step.mp a
    exact step.mpr ⟨ih p,side _ s,side _ t⟩

theorem chains_peels :
    Peels (chainSet q m) (chains m) d (i,x) (j,y) ↔
      i=j ∧ i < q ∧ Peels (range (2*m i+1)) (loose (m i)) d x y := by
  constructor
  · intro h
    have ij : i=j := h.edge.1
    subst j
    exact ⟨rfl,(mem_chainSet.mp h.start.1.1).1,chains_project h⟩
  rintro ⟨rfl,hi,h⟩
  exact h.lift (Prod.mk i) (fun _ _ _ _ e => (Prod.mk.inj e).2)
    (fun _ hx => mem_chainSet.mpr ⟨hi,Nat.le_of_lt_succ (mem_range.mp hx)⟩)
    (fun _ _ _ _ e => ⟨rfl,e⟩)

/-- At the scale indexed by r, a single chain of length 2r suffices,
    or two distinct components of length at least 2r−1. -/
def Collision (r q : ℕ) (m : ℕ → ℕ) :=
  (∃ i < q, 2*r ≤ m i) ∨
  ∃ i < q, ∃ j < q, i ≠ j ∧ 2*r-1 ≤ m i ∧ 2*r-1 ≤ m j

/-- At most one component may extend to 2r+1 when the next collision test
    fails. Reserve this component first and avoid all its vertices and colours. -/
theorem Store.mixed_copy {v w : V} {n : ℕ} {X : Finset V} {F : Finset C}
    (s : Store c S r (reserve r q)) (sc : ∀ u v, c u v = c v u)
    (p : Long.Run c S n v w X F) (long : 2*r+1 ≤ n)
    (next : ¬ Collision (r+1) q m) : Graph.Copy c (chainSet q m) (chains m) := by
  by_cases small : ∀ i < q, m i ≤ 2*r
  · exact s.union_copy sc small
  push_neg at small
  obtain ⟨l,hl,big⟩ := small
  have top : m l ≤ 2*r+1 := by
    by_contra! e
    exact next (.inl ⟨l,hl,by omega⟩)
  obtain ⟨x,y,A,B,g⟩ := suffix_run p long
  have := g.count
  obtain ⟨T,P,clear,runs,vertices,colours⟩ := s.packClear sc (A:=A) (B:=B) (by omega) (by omega)
  obtain ⟨u,hu,_⟩ := s ∅ (by simp)
  apply assemble sc (S:=S) ⟨u,(mem_sdiff.mp hu).1⟩
    (fun i => if i=l then A else T i) (fun i => if i=l then B else P i) _
    (replace_disjoint (fun i hi => (clear i hi).1) vertices l)
    (replace_disjoint (fun i hi => (clear i hi).2) colours l)
  intro i hi
  by_cases e : i=l
  · subst i
    simp only [if_pos rfl]
    exact ⟨_,top,_,_,_,g⟩
  have lim : m i ≤ 2*r := by
    by_contra! h
    exact next (.inr ⟨i,hi,l,hl,e,by omega,by omega⟩)
  simp only [if_neg e]
  obtain ⟨Y,_,a,b,z⟩ := runs i hi
  exact ⟨_,lim,_,_,_,z⟩

theorem chains_cutoff (hr : 2 ≤ r) :
    ¬ PruneRank.Unique (chainSet q m) (chains m) (r-2) ↔ Collision r q m := by
  constructor
  · intro no
    by_contra bad
    apply no
    rintro ⟨i,x⟩ ⟨j,y⟩ ⟨l,z⟩ ⟨u,w⟩ p t
    obtain ⟨rfl,hi,a⟩ := chains_peels.mp p
    obtain ⟨rfl,hl,b⟩ := chains_peels.mp t
    have len {i x y} (g : Peels (range (2*m i+1)) (loose (m i)) (r-2) x y) :
        2*r-1 ≤ m i := by
      obtain ⟨j,hj,s,_⟩ := loose_exact.mp g
      omega
    have il : i=l := by
      by_contra ne
      exact bad (.inr ⟨i,hi,l,hl,ne,len a,len b⟩)
    subst l
    have unique : PruneRank.Unique (range (2*m i+1)) (loose (m i)) (r-2) := by
      by_contra fail
      exact bad (.inl ⟨i,hi,(loose_cutoff hr).mp fail⟩)
    rcases unique x y z w a b with g|g
    · exact .inl ⟨Prod.ext rfl g.1,Prod.ext rfl g.2⟩
    exact .inr ⟨Prod.ext rfl g.1,Prod.ext rfl g.2⟩
  rintro (⟨i,hi,big⟩|⟨i,hi,j,hj,ne,l,u⟩) only
  · apply (loose_cutoff hr).mpr big
    intro x y z w a b
    have h := only (i,x) (i,y) (i,z) (i,w)
      (chains_peels.mpr ⟨rfl,hi,a⟩) (chains_peels.mpr ⟨rfl,hi,b⟩)
    exact h.imp (fun e => ⟨(Prod.mk.inj e.1).2,(Prod.mk.inj e.2).2⟩)
      (fun e => ⟨(Prod.mk.inj e.1).2,(Prod.mk.inj e.2).2⟩)
  have t := only (i,2*(r-1)) (i,2*r) (j,2*(r-1)) (j,2*r)
    (chains_peels.mpr ⟨rfl,hi,center hr l⟩) (chains_peels.mpr ⟨rfl,hj,center hr u⟩)
  exact ne (t.elim (fun e => (Prod.mk.inj e.1).1) (fun e => (Prod.mk.inj e.1).1))

theorem chains_upper (hr : 2 ≤ r) (hit : Collision r q m) (hk : 1 ≤ k) :
    ∃ N : ℕ, IsLeast {a | Graph.Universal (chainSet q m) (chains m) k a} N ∧
      (N:ℝ) ≤ (16*(r:ℝ)+11)*(k:ℝ)^(1 + 1 / (2*(r:ℝ)+1)) :=
  PruneRank.upper hr (chains_loop m) ((chains_cutoff hr).mpr hit) hk

theorem repeated_hit (r : ℕ) (hq : 2 ≤ q) : Collision r q (fun _ => 2*r-1) :=
  .inr ⟨0,by omega,1,by omega,by decide,le_rfl,le_rfl⟩

lemma Collision.lower {a : ℕ} (h : Collision r q m) (ar : a ≤ r) : Collision a q m := by
  rcases h with ⟨i,hi,_⟩|⟨i,hi,j,hj,ne,_,_⟩
  · exact .inl ⟨i,hi,by omega⟩
  exact .inr ⟨i,hi,j,hj,ne,by omega,by omega⟩

/-- A finite profile triggering the first test has exactly one last collision. -/
theorem collision_depth (start : Collision 2 q m) :
    ∃! r, 2 ≤ r ∧ Collision r q m ∧ ¬ Collision (r+1) q m := by
  classical
  let total := ∑ i ∈ range q, m i
  have cap (i) (hi : i < q) : m i ≤ total :=
    single_le_sum (f:=m) (fun _ _ => Nat.zero_le _) (mem_range.mpr hi)
  have ex : ∃ r, ¬ Collision (r+1) q m := by
    refine ⟨total,?_⟩
    rintro (⟨i,hi,_⟩|⟨i,hi,j,hj,_,_,_⟩) <;> have := cap i hi <;> omega
  let r := Nat.find ex
  have no : ¬ Collision (r+1) q m := Nat.find_spec ex
  have lo : 2 ≤ r := by
    by_contra! lt
    exact no (start.lower (by omega))
  have yes : Collision r q m := by
    by_contra n
    apply Nat.find_min ex (m:=r-1) (by change _ < r; omega)
    rwa [Nat.sub_add_cancel (show 1 ≤ r by omega)]
  refine ⟨r,⟨lo,yes,no⟩,?_⟩
  rintro s ⟨_,h,b⟩
  rcases lt_trichotomy s r with lt|e|gt
  · exact (b (yes.lower lt)).elim
  · exact e
  exact (no (h.lower gt)).elim

end Rainbow.Ranks

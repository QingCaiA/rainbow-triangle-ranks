import Rainbow.Law
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Data.Fintype.BigOperators

/- B2 Bridge.Colour, Converse, UpperMany and BookB2 excerpts.
   Use the chain project's identical assignEdges, upper_half and Cuts.cross.
   Project identities and source hashes are recorded in provenance/parents.json. -/
noncomputable section
namespace Rainbow.Large
open Finset Folio.Link Folio.Damage
variable {k n : ℕ}

/-- Pack demands into the distinct star sizes 0,...,n-1.
Each bin has a single owner, and an owner may leave space unused. -/
theorem star_capacity {C : Type*} [DecidableEq C] (d : C)
    (I : Finset C) (w : C → ℕ) (budget : (I.card-1).choose 2 + ∑ i ∈ I, w i ≤ n.choose 2) :
    ∃ f : ℕ → C, ∀ i ∈ I, w i ≤ ∑ x ∈ range n, if f x = i then x else 0 := by
  induction n generalizing I w with
  | zero =>
    refine ⟨fun _ => d, fun i hi => ?_⟩
    have := single_le_sum (f := w) (fun _ _ => Nat.zero_le _) hi
    have hz : Nat.choose 0 2 = 0 := rfl
    omega
  | succ n ih =>
    by_cases he : I.Nonempty
    · obtain ⟨i,hi,top⟩ := exists_max_image I w he
      have step (m : ℕ) : (m+1).choose 2 = m.choose 2 + m := by
        simp [Nat.choose_succ_succ,add_comm]
      rw [step] at budget
      let v : C → ℕ := fun j => if j = i then w i - n else w j
      let J := I.erase i
      have whole : (∑ j ∈ J, w j) + w i = ∑ j ∈ I, w j := sum_erase_add _ _ hi
      have rest : ∃ f : ℕ → C, ∀ j ∈ I,
          v j ≤ ∑ x ∈ range n, if f x = j then x else 0 := by
        by_cases full : n ≤ w i
        · apply ih
          have same : ∑ j ∈ J, v j = ∑ j ∈ J, w j :=
            sum_congr rfl fun j hj => if_neg (mem_erase.mp hj).1
          have bill : (∑ j ∈ J, v j) + v i = ∑ j ∈ I, v j := sum_erase_add _ _ hi
          rw [same,show v i = w i - n by simp [v]] at bill
          omega
        have card : J.card+1 = I.card := card_erase_add_one hi
        rw [← card,Nat.add_sub_cancel] at budget
        have diff : J.card.choose 2 = (J.card-1).choose 2 + (J.card-1) := by
          cases J.card with
          | zero => rfl
          | succ a => simpa using step a
        have enough : (J.card-1).choose 2 + ∑ j ∈ J, w j ≤ n.choose 2 := by
          by_cases close : n ≤ (J.card-1) + w i
          · omega
          have bound : ∑ j ∈ J, w j ≤ J.card * (n-J.card) := by
            have h : (∑ j ∈ J, w j) ≤ ∑ _j ∈ J, (n-J.card) := by
              apply sum_le_sum
              intro j hj
              have := top j (mem_erase.mp hj).2
              omega
            simpa using h
          have cut := Cuts.cross J.card (n-J.card)
          rw [Nat.add_sub_of_le (show J.card ≤ n by omega)] at cut
          unfold Cuts.edges at cut
          omega
        obtain ⟨f,hf⟩ := ih J w enough
        refine ⟨f,fun j hj => ?_⟩
        by_cases eq : j = i
        · simp [v,eq,Nat.sub_eq_zero_of_le (le_of_not_ge full)]
        simpa [v,eq] using hf j (mem_erase.mpr ⟨eq,hj⟩)
      obtain ⟨f,hf⟩ := rest
      refine ⟨fun x => if x = n then i else f x,fun j hj => ?_⟩
      simp only [sum_range_succ,if_true]
      have low : (∑ x ∈ range n, if (if x = n then i else f x) = j then x else 0) =
          ∑ x ∈ range n, if f x = j then x else 0 := by
        apply sum_congr rfl
        intro x hx
        rw [if_neg (mem_range.mp hx).ne]
      rw [low]
      have a := hf j hj
      by_cases eq : i = j
      · subst j
        rw [if_pos rfl]
        simp only [v,if_true] at a
        omega
      rw [if_neg eq, add_zero]
      simpa [v,Ne.symm eq] using a
    exact ⟨fun _ => d,fun _ hi => (he ⟨_,hi⟩).elim⟩

/-- Each allowed colour trims its assigned positions to the exact quota.
The unclaimed positions can then be assigned arbitrarily to the forbidden palette. -/
private theorem trim_capacity {V : Type*} [DecidableEq V] (hk : 1 ≤ k)
    (U : Finset V) (w : Fin k → ℕ) (ws : (∑ i, w i) = U.card)
    (F : Finset (Fin k)) (h : V → Fin k)
    (cap : ∀ i ∉ F, w i ≤ (U.filter fun p => h p = i).card) :
    ∃ g : V → Fin k, (∀ i, (U.filter fun p => g p = i).card = w i) ∧
      ∀ p ∈ U, g p ∉ F → g p = h p := by
  have pick (i : Fin k) : ∃ T ⊆ U.filter (fun p => h p = i),
      T.card = if i ∈ F then 0 else w i := by
    apply exists_subset_card_eq
    split
    · exact Nat.zero_le _
    exact cap i ‹i ∉ F›
  choose T sub cnt using pick
  let X := U.filter fun p => p ∈ T (h p)
  have xu : X ⊆ U := filter_subset _ _
  have piece (i : Fin k) : X.filter (fun p => h p = i) = T i := by
    ext p
    constructor
    · intro hp
      obtain ⟨a,b⟩ := mem_filter.mp hp
      exact b ▸ (mem_filter.mp a).2
    intro hp
    obtain ⟨a,b⟩ := mem_filter.mp (sub i hp)
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨a,by rwa [b]⟩,b⟩
  have cx : X.card + ∑ i ∈ F, w i = U.card := by
    have fibers := sum_card_fiberwise_eq_card_filter X univ h
    simp [piece,cnt] at fibers
    rw [← fibers,← ws]
    rw [show (∑ i ∈ F, w i) = ∑ i, if i ∈ F then w i else 0 by
      rw [← sum_filter]
      simp]
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    by_cases hi : i ∈ F <;> simp [hi]
  obtain ⟨e,he⟩ := assignEdges ⟨0,hk⟩ w F (U \ X) (by rw [card_sdiff xu]; omega)
  let g := fun p => if p ∈ X then h p else e p
  refine ⟨g,fun i => ?_,fun p hp ng => ?_⟩
  · have a : X.filter (fun p => g p = i) = X.filter (fun p => h p = i) := by
      apply filter_congr
      intro p hp
      simp [g,hp]
    have b : (U \ X).filter (fun p => g p = i) = (U \ X).filter (fun p => e p = i) := by
      apply filter_congr
      intro p hp
      simp [g,(mem_sdiff.mp hp).2]
    rw [← union_sdiff_of_subset xu,filter_union,card_union_of_disjoint
      (Disjoint.mono (filter_subset _ _) (filter_subset _ _) disjoint_sdiff),a,b,piece,cnt,he]
    by_cases hi : i ∈ F <;> simp [hi]
  · by_cases a : p ∈ X
    · exact if_pos a
    have hz : e p ∉ F := by simpa [g,a] using ng
    have emp : (U \ X).filter (fun t => e t = e p) = ∅ :=
      card_eq_zero.mp ((he _).trans (if_neg hz))
    exact (filter_eq_empty_iff.mp emp (mem_sdiff.mpr ⟨hp,a⟩) rfl).elim

/-- The incident edges directed towards smaller vertices form a star of size x. -/
private theorem star_count (f : ℕ → Fin k) (i : Fin k) :
    ((((univ : Finset (Fin n)) ×ˢ univ).filter fun p => p.1 < p.2).filter
      (fun p => f p.2.val = i)).card =
    ∑ x ∈ range n, if f x = i then x else 0 := by
  rw [filter_filter,card_filter,sum_product,sum_comm,← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro x _
  have low : univ.filter (fun y : Fin n => y < x) = Iio x := by ext y; simp
  by_cases hi : f x.val = i
  · simp only [hi,and_true,if_true]
    rw [← card_filter,low,Fin.card_Iio]
  simp [hi]

/-- A forbidden palette with mass at least the triangular number immediately below
the one for the surviving colour count allows a realisation in which the surviving edges at each vertex
towards smaller vertices all have one colour. -/
theorem sharp_colour_converse (hk : 1 ≤ k) (w : Fin k → ℕ) (ws : (∑ i, w i) = n.choose 2)
    (F : Finset (Fin k)) (big : (k - F.card - 1).choose 2 ≤ ∑ i ∈ F, w i) :
    ∃ c : Fin n → Fin n → Fin k, Matches w c ∧
      ∀ x y z, y < x → z < x → c x y ∉ F → c x z ∉ F → c x y = c x z := by
  have bill : (Fᶜ.card-1).choose 2 + ∑ i ∈ Fᶜ, w i ≤ n.choose 2 := by
    rw [card_compl,Fintype.card_fin,← ws,← sum_add_sum_compl F w]
    exact Nat.add_le_add_right big _
  obtain ⟨f,hf⟩ := star_capacity ⟨0,hk⟩ Fᶜ w bill
  let U := ((univ : Finset (Fin n)) ×ˢ univ).filter fun p => p.1 < p.2
  let P := (univ : Finset (Fin n)).offDiag
  have count : U.card = n.choose 2 := by
    have ht : P.card = 2*(P.filter (fun p => p.1 < p.2)).card := upper_half P (by
      intro x y hp
      have ne := (mem_offDiag.mp hp).2.2
      exact ⟨mem_offDiag.mpr ⟨mem_univ _,mem_univ _,ne.symm⟩,ne⟩)
    have eq : P.filter (fun p => p.1 < p.2) = U := by
      ext ⟨x,y⟩
      simp [U,P,and_iff_right_of_imp (fun a : x < y => a.ne)]
    rw [eq] at ht
    unfold P at ht
    rw [offDiag_card,card_univ,Fintype.card_fin] at ht
    rw [Nat.choose_two_right,Nat.mul_sub,mul_one,ht,Nat.mul_div_cancel_left _ (by decide)]
  obtain ⟨g,hg,own⟩ := trim_capacity hk U w (ws.trans count.symm) F (fun p => f p.2.val)
    (fun i hi => (hf i (mem_compl.mpr hi)).trans_eq (star_count f i).symm)
  let c : Fin n → Fin n → Fin k := fun x y => g (min x y,max x y)
  have sym (x y : Fin n) : c x y = c y x := by unfold c; rw [min_comm,max_comm]
  refine ⟨c,⟨sym,fun i => ?_⟩,?_⟩
  · have h : ∀ x y, (x,y) ∈ pairs c univ {i} → (y,x) ∈ pairs c univ {i} ∧ x ≠ y := by
      intro x y he
      obtain ⟨hx,hy,hn,hc⟩ := mem_pairs.mp he
      exact ⟨mem_pairs.mpr ⟨hy,hx,hn.symm,by rwa [sym]⟩,hn⟩
    have he : (pairs c univ {i}).filter (fun p => p.1 < p.2) = U.filter (fun p => g p = i) := by
      ext ⟨x,y⟩
      by_cases hxy : x < y
      · simp [U,c,hxy,hxy.ne,min_eq_left hxy.le,max_eq_right hxy.le]
      simp [U,hxy]
    rw [mass,upper_half _ h,he,hg]
  · have stable (x y : Fin n) (lt : y < x) (ok : c x y ∉ F) : c x y = f x.val := by
      have val : c x y = g (y,x) := by simp [c,min_eq_right lt.le,max_eq_left lt.le]
      rw [val] at ok ⊢
      exact own (y,x) (by simp [U,lt]) ok
    exact fun x y z hy hz a b => (stable x y hy a).trans (stable x z hz b).symm


def Cyclic {W : Type*} (G : W → W → Prop) : Prop :=
  ∃ X : Finset W, X.Nonempty ∧ ∀ x ∈ X, ∃ y ∈ X, ∃ z ∈ X,
    y ≠ z ∧ x ≠ y ∧ x ≠ z ∧ G x y ∧ G x z

variable {W : Type*} {G : W → W → Prop} {q r : ℕ}

private theorem top_mass (w : Fin k → ℕ) (few : q ≤ k) :
    ∃ F : Finset (Fin k), F.card = q ∧ q*(∑ i, w i) ≤ k*∑ i ∈ F, w i := by
  have pick : ∃ F : Finset (Fin k), F.card = q ∧ ∀ i ∈ F, ∀ j ∉ F, w j ≤ w i := by
    induction q with
    | zero => exact ⟨∅,by simp⟩
    | succ q ih =>
      obtain ⟨F,sz,best⟩ := ih (by omega)
      have pos : 0 < Fᶜ.card := by rw [card_compl,Fintype.card_fin,sz]; omega
      obtain ⟨x,hx,top⟩ := exists_max_image Fᶜ w (card_pos.mp pos)
      refine ⟨insert x F,by rw [card_insert_of_not_mem (mem_compl.mp hx),sz],?_⟩
      intro i hi j hj
      have out : j ∉ F := fun h => hj (mem_insert_of_mem h)
      rcases mem_insert.mp hi with rfl|h
      · exact top _ (mem_compl.mpr out)
      exact best i h j out
  obtain ⟨F,sz,best⟩ := pick
  refine ⟨F,sz,?_⟩
  have tail : q*(∑ i ∈ Fᶜ, w i) ≤ (k-q)*∑ i ∈ F, w i := by
    have ct : Fᶜ.card = k-q := by rw [card_compl,Fintype.card_fin,sz]
    rw [mul_sum,← ct,← sz]
    apply Folio.Book.times
    exact fun j hj => Folio.Book.below F _ (fun i hi => best i hi j (mem_compl.mp hj))
  rw [← sum_add_sum_compl F w,mul_add]
  refine (Nat.add_le_add_left tail _).trans ?_
  rw [← add_mul,Nat.add_sub_of_le few]

/-- For every distribution there is a realisation with a q-colour
transversal of all rainbow copies. The palette may depend on the distribution. -/
theorem colour_block (cy : Cyclic G) (hk : 1 ≤ k) (w : Fin k → ℕ)
    (ws : (∑ i, w i) = n.choose 2) (few : q ≤ k)
    (big : k*((k-q-1).choose 2) ≤ q*(n.choose 2)) :
    ∃ F : Finset (Fin k), F.card = q ∧ ∃ c : Fin n → Fin n → Fin k,
      Matches w c ∧ ¬ Protected c univ F G := by
  obtain ⟨F,sz,top⟩ := top_mass w few
  rw [ws] at top
  obtain ⟨c,hw,rule⟩ := sharp_colour_converse hk w ws F (by
    rw [sz]
    exact Nat.le_of_mul_le_mul_left (big.trans top) hk)
  refine ⟨F,sz,c,hw,?_⟩
  rintro ⟨f,inj,_,diff,live⟩
  obtain ⟨X,ne,core⟩ := cy
  obtain ⟨x,hx,top⟩ := exists_max_image X f ne
  obtain ⟨y,hy,z,hz,yz,xy,xz,a,b⟩ := core x hx
  have collision := rule _ _ _ ((top _ hy).lt_of_ne (inj.ne xy.symm))
    ((top _ hz).lt_of_ne (inj.ne xz.symm)) (live _ _ a) (live _ _ b)
  rcases diff x y a x z b collision with h|h
  · exact yz h.2
  exact xz h.1

/-- Each component must use a different member of every transversal. -/
theorem transversal [Fintype W] {c : Fin n → Fin n → Fin k} {F : Finset (Fin k)}
    (block : ¬ Protected c univ F G) (copies : Graph.Copy c univ (many G r)) :
    r ≤ F.card := by
  obtain ⟨f,inj,diff⟩ := copies
  have hit (i : Fin r) : ∃ x y : W, G x y ∧ c (f (i,x)) (f (i,y)) ∈ F := by
    by_contra! miss
    apply block
    refine ⟨fun x => f (i,x),fun _ _ e => (Prod.mk.inj
      (inj (mem_univ _) (mem_univ _) e)).2,fun _ => mem_univ _,?_,miss⟩
    intro x y xy u v uv e
    rcases diff (i,x) (mem_univ _) (i,y) (mem_univ _) ⟨rfl,xy⟩
      (i,u) (mem_univ _) (i,v) (mem_univ _) ⟨rfl,uv⟩ e with h|h
    · exact .inl ⟨(Prod.mk.inj h.1).2,(Prod.mk.inj h.2).2⟩
    exact .inr ⟨(Prod.mk.inj h.1).2,(Prod.mk.inj h.2).2⟩
  choose x y h using hit
  let a (i : Fin r) : ↥F := ⟨c (f (i,x i)) (f (i,y i)),(h i).2⟩
  have ai : Function.Injective a := by
    intro i j e
    rcases diff (i,x i) (mem_univ _) (i,y i) (mem_univ _) ⟨rfl,(h i).1⟩
      (j,x j) (mem_univ _) (j,y j) (mem_univ _) ⟨rfl,(h j).1⟩
      (congrArg Subtype.val e) with p|p
    · exact (Prod.mk.inj p.1).1
    exact (Prod.mk.inj p.1).1
  simpa using Fintype.card_le_of_injective a ai

theorem uniform_many [Fintype W] (cy : Cyclic G) (hk : 1 ≤ k)
    (low : q < r) (few : q ≤ k) (big : k*((k-q-1).choose 2) ≤ q*(n.choose 2)) :
    Graph.Universal univ (many G r) k n := by
  intro m hm w ws
  obtain ⟨F,sz,c,hw,block⟩ := colour_block cy hk w ws few
    (big.trans (Nat.mul_le_mul_left _ (Nat.choose_le_choose 2 hm)))
  refine ⟨c,hw.1,hw.2,fun copies => ?_⟩
  exact not_le_of_gt low ((transversal block copies).trans_eq sz)

private theorem price_large (hr : 2 ≤ r)
    (hn : 2*Real.sqrt ((k:ℝ)^3/r) ≤ (n:ℝ)) :
    k*((k-(r-1)-1).choose 2) ≤ (r-1)*((n+1).choose 2) := by
  have rp : (0:ℝ) < r := Nat.cast_pos.mpr (by omega)
  have sq := pow_le_pow_left₀ (by positivity) hn 2
  rw [mul_pow,Real.sq_sqrt (by positivity),← mul_div_assoc,div_le_iff₀ rp] at sq
  have pay : 4*k^3 ≤ n^2*r := by
    exact_mod_cast (show (4:ℝ)*k^3 ≤ (n:ℝ)^2*r by linarith only [sq])
  have twice (x : ℕ) : x.choose 2 * 2 = x*(x-1) := by
    simpa using Nat.choose_succ_right_eq x 1
  apply Nat.le_of_mul_le_mul_right _ (by decide : 0 < 2)
  rw [mul_assoc,mul_assoc,twice,twice,Nat.add_sub_cancel]
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 2)
  calc
    _ ≤ 2*(k*(k*k)) := Nat.mul_le_mul_left _
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) (by omega)))
    _ ≤ 4*k^3 := by ring_nf; omega
    _ ≤ n^2*r := pay
    _ ≤ n^2*(2*(r-1)) := Nat.mul_le_mul_left _ (by omega)
    _ ≤ _ := by
      linarith only [Nat.zero_le (n*(r-1))]

theorem many_sqrt [Fintype W] (cy : Cyclic G) (hr : 2 ≤ r) (le : r ≤ k) :
    Graph.Universal univ (many G r) k (⌈2*Real.sqrt ((k:ℝ)^3/r)⌉₊+1) :=
  uniform_many cy (by omega) (by omega : r-1 < r) (by omega)
    (price_large hr (Nat.le_ceil _))


end Rainbow.Large

namespace Folio.Book
open Finset
variable {t : ℕ}

theorem bookCycle (ht : 1 ≤ t) : Rainbow.Large.Cyclic (adj t) := by
  let i : Fin t := ⟨0,ht⟩
  let X : Finset (Node t) := {l,r,leaf i}
  have a : adj t l r := .inl (.inl ⟨rfl,rfl⟩)
  have b : adj t l (leaf i) := .inl (.inr (.inl ⟨i,rfl,rfl⟩))
  have d : adj t r (leaf i) := .inl (.inr (.inr ⟨i,rfl,rfl⟩))
  have u : l ∈ X := by simp [X]
  have v : r ∈ X := by simp [X]
  have w : leaf i ∈ X := by simp [X]
  refine ⟨X,⟨_,u⟩,?_⟩
  intro z hz
  simp only [X,mem_insert,mem_singleton] at hz
  rcases hz with rfl|rfl|rfl
  · exact ⟨_,v,_,w,by simp [r,leaf],by simp [l,r],by simp [l,leaf],a,b⟩
  · exact ⟨_,u,_,w,by simp [l,leaf],by simp [l,r],by simp [r,leaf],(simple t).1 _ _ a,d⟩
  exact ⟨_,u,_,v,by simp [l,r],by simp [l,leaf],by simp [r,leaf],
    (simple t).1 _ _ b,(simple t).1 _ _ d⟩


end Folio.Book

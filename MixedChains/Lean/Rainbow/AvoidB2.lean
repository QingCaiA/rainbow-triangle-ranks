import Rainbow.CentreB2

open Finset
namespace Rainbow.Loose
open Packing Cascade ChainRate Long
variable {k n r x i m t f d : ℕ} {L : ℕ → ℕ}

theorem cover (hd : 2 ≤ d) (xp : 1 ≤ x) (small : x^d ≤ k)
    (hn : (8*d+12)*k*x ≤ n) (tm : 1 ≤ m) (enough : k ≤ m*x^(2*d+1))
    (e : Fin k → ℕ) (he : (∑ j,e j) = n.choose 2) :
    ∃ c : Fin n → Fin n → Fin k, Matches e c ∧
      ∃ F : Finset (Fin k), F.card ≤ m ∧
      ∀ l, 2*d ≤ l+1 → ∀ T P, Row c l T P → ¬Disjoint P F := by
  have hk : 1 ≤ k := (show 0 < x^d by positivity).trans_le small
  have fit : 8*k*x ≤ n := (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right k
    (show 8 ≤ 8*d+12 by omega))).trans hn
  rw [show 2*d+1=2*d-1+2 by omega] at enough
  obtain ⟨F,sz,j,inF,pay⟩ := basePrice xp hk tm fit enough he
  obtain ⟨c,mt,g⟩ := centrePeak hd xp small hn _ ((poolSize e inF).trans he) j pay
  obtain ⟨b,ok,same⟩ := refinePool inF mt
  refine ⟨b,ok,F,sz,?_⟩
  intro l len T P row dis
  have a := row.change (b:=c) (fun u v h => same u v (disjoint_left.mp dis h))
  exact disjoint_left.mp dis (g l len T P a) inF

lemma sizeAt (le : d ≤ r+1) (hn : (8*(r+1)+12)*k*x ≤ n) :
    (8*d+12)*k*x ≤ n :=
  (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))).trans hn

theorem prefixStop (prof : Profile r L m f) (xp : 1 ≤ x) (small : x^(r+1) ≤ k)
    (im : i < m) (dr : dep (L i) ≤ r) (pos : 1 ≤ f+i)
    (enough : k ≤ (f+i)*x^(2*dep (L i)+1)) :
    Works L m k t f ((8*(r+1)+12)*k*x) := by
  intro n hn e he
  obtain ⟨_,_,lens,order,_⟩ := prof
  have hd : 2 ≤ dep (L i) := by have := lens i im;unfold dep;omega
  obtain ⟨c,mt,B,sz,each⟩ := cover hd xp
    ((Nat.pow_le_pow_right xp (by omega)).trans small) (sizeAt (by omega) hn) pos enough e he
  obtain ⟨F,fb,num⟩ := exists_subset_card_eq (min_le_right f B.card)
  refine ⟨c,mt,univ,F,by simp,by omega,?_⟩
  rintro ⟨T,P,pack,_,clean⟩
  obtain ⟨U,Q,g,_,sub⟩ := pack.prefix (show i+1 ≤ m from im)
  have used := g.hit (F:=B) fun j hj => each (L j) (by
    have := order j i (by omega) im
    unfold dep;omega)
  have rest : Q ∩ B ⊆ B \ F := fun _ a =>
    mem_sdiff.mpr ⟨(mem_inter.mp a).2,disjoint_left.mp clean (sub (mem_inter.mp a).1)⟩
  have count := used.trans (card_le_card rest)
  rw [card_sdiff fb] at count
  omega

theorem topStop (prof : Profile r L m f) (xp : 1 ≤ x) (small : x^(r+1) ≤ k)
    (enough : k ≤ x^(2*r+1)) : Works L m k t f ((8*(r+1)+12)*k*x) := by
  rcases prof.2.2.2.2.2 with main|⟨i,im,h,pos⟩
  · intro n hn e he
    have fit : x^r ≤ k := (Nat.pow_le_pow_right xp (Nat.le_succ _)).trans small
    obtain ⟨c,mt,no⟩ := deepUpper prof.1 main xp fit enough n
      (sizeAt (Nat.le_succ _) hn) e he ⟨univ,by simp,by simp⟩
    refine ⟨c,mt,univ,∅,by simp,by simp,?_⟩
    rintro ⟨_,_,g,s,_⟩
    exact no (g.first prof.2.1 s).copy
  apply prefixStop prof xp small im h.ge pos
  rw [← h]
  exact enough.trans (Nat.le_mul_of_pos_left _ pos)

lemma depthTop (prof : Profile r L m f) : 2 ≤ dep (L 0) ∧ dep (L 0) ≤ r+1 := by
  have a := prof.2.2.1 0 prof.2.1
  have z := prof.2.2.2.2.1 0 prof.2.1
  unfold dep at *
  omega

theorem cutStop (prof : Profile r L m f) (xp : 1 ≤ x) (small : x^(r+1) ≤ k)
    (enough : 2*k ≤ t*x^dep (L 0)) : Works L m k t f ((8*(r+1)+12)*k*x) := by
  intro n hn e he
  obtain ⟨a,b⟩ := depthTop prof
  obtain ⟨c,mt,Z,_,law⟩ := nestedCuts (Nat.succ_pos r) xp small hn e he
  obtain ⟨bound,_,_,no⟩ := law _ b (by omega)
  have u := le_of_mul_le_mul_right (bound.trans enough) (show 0 < x^dep (L 0) by positivity)
  refine ⟨c,mt,univ \ Z (dep (L 0)),∅,?_,by simp,?_⟩
  · rw [card_sdiff (subset_univ _),card_univ,Fintype.card_fin];omega
  rintro ⟨_,_,g,s,_⟩
  have len := prof.2.2.1 0 prof.2.1
  exact no _ (by omega) (by unfold dep;omega) (g.first prof.2.1 s)

theorem block (prof : Profile r L m f) (xp : 1 ≤ x) (small : x^(r+1) ≤ k)
    (high : ¬Fits r L m f t (4*k) x 1) : Works L m k t f ((8*(r+1)+12)*k*x) := by
  by_cases top : k ≤ x^(2*r+1)
  · exact topStop prof xp small top
  by_cases cut : 2*k ≤ t*x^dep (L 0)
  · exact cutStop prof xp small cut
  by_contra no
  apply high
  simp only [Fits,one_mul]
  have a := (Nat.pow_le_pow_right xp (depthTop prof).2).trans small
  refine ⟨by rw [add_mul,one_mul];omega,by omega,?_⟩
  intro i im dr
  have b : (f+i)*x^(2*dep (L i)+1) < k := by
    by_contra! enough
    have pos : 1 ≤ f+i := by
      by_contra! z
      rw [show f+i=0 by omega,zero_mul] at enough
      omega
    exact no (prefixStop prof xp small im dr pos enough)
  have c := Nat.pow_le_pow_right xp (show 2*dep (L i)+1 ≤ 2*r+1 by omega)
  rw [add_mul,one_mul]
  omega

end Rainbow.Loose

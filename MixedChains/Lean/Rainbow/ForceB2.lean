import Rainbow.ModelB2
import Rainbow.ReserveB2

open Finset
namespace Rainbow.Loose
open Packing Long
variable {k n r x i j m t f C d R : ℕ} {L : ℕ → ℕ}
  {c : Fin n → Fin n → Fin k} {e : Fin k → ℕ}
  {S : Finset (Fin n)} {F : Finset (Fin k)}

noncomputable def unit (r : ℕ) := rate r*(slot r+1)

lemma funds (r : ℕ) : 1 ≤ charge r ∧ charge r ≤ rate r ∧
    startCost r ≤ unit r ∧ 1 ≤ unit r := by
  obtain ⟨p,a,_,q⟩ := prices r
  have u : rate r ≤ unit r := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  exact ⟨p,a,(q.trans a).trans u,(p.trans a).trans u⟩

lemma nextRow (full : Full R n x e) (mt : Matches e c) (xp : 1 ≤ x)
    (money : unit R ≤ C) (dr : d ≤ R) (pd : 1 ≤ d)
    (del : n-S.card ≤ t+slot R*i) (col : F.card ≤ f+slot R*i)
    (area : C*(t+1)*x^d ≤ k) (price : C*(f+i+1)*x^(2*d+1) ≤ k) :
    ∀ l ≤ 2*d, ∃ T P, Row c l T P ∧ T ⊆ S ∧ Disjoint P F ∧
      T.card ≤ slot R ∧ P.card ≤ slot R := by
  obtain ⟨_,cr,_,_⟩ := funds R
  have fv : F.card+1 ≤ (slot R+1)*(f+i+1) := by
    linarith only [col,Nat.zero_le (slot R*f),Nat.zero_le (slot R),Nat.zero_le i]
  have good : rate R*(F.card+1)*x^exponent false d ≤ k := by
    apply le_trans _ price
    change _ * x^(2*d+1) ≤ _
    apply Nat.mul_le_mul_right
    exact (Nat.mul_le_mul_left _ fv).trans
      (by rw [← mul_assoc];exact Nat.mul_le_mul_right _ money)
  let M := max (t+1) (f+i+1)
  have z : C*M*x^d ≤ k := by
    unfold M
    rw [mul_max_of_nonneg _ _ (Nat.zero_le _),max_mul_of_nonneg _ _ (Nat.zero_le _)]
    exact max_le area ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_right xp (by omega))).trans price)
  have bound : n-S.card ≤ (slot R+1)*M := by
    have hi : i ≤ M := (show i ≤ f+i+1 by omega).trans (le_max_right ..)
    have lo : t ≤ M := (Nat.le_succ t).trans (le_max_left ..)
    rw [add_mul,one_mul]
    have := Nat.mul_le_mul_left (slot R) hi
    omega
  have safe : charge R*(n-S.card)*x^d ≤ k := by
    apply le_trans _ z
    apply Nat.mul_le_mul_right
    apply (Nat.mul_le_mul cr bound).trans
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ money
  obtain ⟨T,P,g,h⟩ := (full.1 c mt d dr pd S F).2.1 false safe good
  have sz := g.size
  intro l len
  obtain ⟨row,sub⟩ := pieceRow mt.1 g len
  exact ⟨T,P,row,sub,h,by unfold slot;omega,by unfold slot;omega⟩

lemma afterDrop {a b n u v : ℕ} (h : n-a ≤ u) (q : b ≤ v) : n-(a-b) ≤ u+v := by omega

set_option maxHeartbeats 1200000 in
theorem assemble (full : Full R n x e) (mt : Matches e c) (xp : 1 ≤ x)
    (money : unit R ≤ C) (rr : r ≤ R) (room : C*x^(2*R+1) ≤ k)
    (prof : Profile r L m f) (fit : Fits r L m f t k x C)
    (del : n-S.card ≤ t) (col : F.card ≤ f) : Has c S F L m := by
  obtain ⟨_,mp,lens,order,bounds,_⟩ := prof
  have aux (j : ℕ) (jm : j ≤ m) : ∃ T P, Batch c L j T P ∧ T ⊆ S ∧ Disjoint P F ∧
      T.card ≤ slot R*j ∧ P.card ≤ slot R*j := by
    induction j with
    | zero => exact ⟨_,_,.nil,empty_subset _,disjoint_empty_left _,by simp,by simp⟩
    | succ i ih =>
      have choose : ∃ U Q, Row c (L i) U Q ∧ U ⊆ S ∧ Disjoint Q F ∧
          U.card ≤ slot R ∧ Q.card ≤ slot R ∧
          ∃ T P, Batch c L i T P ∧ T ⊆ S ∧ Disjoint P F ∧
            T.card ≤ slot R*i ∧ P.card ≤ slot R*i ∧ Disjoint T U ∧ Disjoint P Q := by
        have lead := bounds i jm
        by_cases normal : dep (L i) ≤ R
        · obtain ⟨T,P,g,sub,ok,u,v⟩ := ih (by omega)
          have damage : n-(S \ T).card ≤ t+slot R*i := by rw [card_sdiff sub];exact afterDrop del u
          have pigment : (F ∪ P).card ≤ f+slot R*i :=
            (card_union_le ..).trans (Nat.add_le_add col v)
          have price : C*(f+i+1)*x^(2*dep (L i)+1) ≤ k := by
            rcases lead with small|⟨z,h,_⟩
            · exact fit.2.2 i jm small
            rw [z] at normal
            rw [z,h,show 0+0+1=1 from rfl,mul_one]
            exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right xp (by omega))).trans room
          have area : C*(t+1)*x^dep (L i) ≤ k := by
            have h := order 0 i (Nat.zero_le _) jm
            exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right xp
              (show dep (L i) ≤ dep (L 0) by unfold dep;omega))).trans fit.1
          have len := lens i jm
          obtain ⟨U,Q,row,free,dis,a,b⟩ := nextRow full mt xp money normal
            (by unfold dep;omega) damage pigment area price (L i) (by unfold dep;omega)
          have parts := disjoint_union_right.mp dis
          exact ⟨U,Q,row,free.trans sdiff_subset,parts.1,a,b,T,P,g,sub,ok,u,v,
            disjoint_left.mpr fun _ l y => (mem_sdiff.mp (free y)).2 l,parts.2.symm⟩
        obtain ⟨z,h,top⟩ := lead.resolve_left (fun l => normal (l.trans rr))
        have eq : r = R := by subst i;rw [top] at normal;unfold dep at normal;omega
        subst i R
        have cheap : charge r*(n-S.card)*x^(r+1) ≤ k := by
          obtain ⟨_,a,_,_⟩ := funds r
          have cp : charge r ≤ C := a.trans
            ((Nat.le_mul_of_pos_right _ (Nat.succ_pos (slot r))).trans money)
          have b := fit.1
          rw [top,show dep (2*r+1) = r+1 by unfold dep;omega] at b
          exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul cp (by omega))).trans b
        obtain ⟨U,Q,row,sub,a,b⟩ := firstRow (full.2 c mt S cheap)
        rw [top]
        have ez := card_eq_zero.mp (show F.card = 0 by omega)
        exact ⟨U,Q,row,sub,by rw [ez];exact disjoint_empty_right _,a,b,_,_,.nil,empty_subset _,
          disjoint_empty_left _,by simp,by simp,disjoint_empty_left _,disjoint_empty_left _⟩
      obtain ⟨U,Q,row,free,dis,a,b,T,P,g,sub,ok,u,v,points,paint⟩ := choose
      refine ⟨_,_,.add g row points paint,union_subset sub free,
        disjoint_union_left.mpr ⟨ok,dis⟩,?_,?_⟩
      · rw [Nat.mul_succ]; exact (card_union_le ..).trans (Nat.add_le_add u a)
      rw [Nat.mul_succ];exact (card_union_le ..).trans (Nat.add_le_add v b)
  obtain ⟨T,P,g,u,v,_⟩ := aux m le_rfl
  exact ⟨T,P,g,u,v⟩

/-- The quota is chosen before all the bounded-depth requests and both bans. -/
theorem common (hr : 2 ≤ R) (xp : 1 ≤ x) (money : unit R ≤ C)
    (room : C*x^(2*R+1) ≤ k) (lo : 20*k ≤ n) (hi : n ≤ space R*k*x) :
    ∃ e : Fin k → ℕ, (∑ i,e i) = n.choose 2 ∧
      (∃ c : Fin n → Fin n → Fin k, Matches e c) ∧
      ∀ c : Fin n → Fin n → Fin k, Matches e c →
      ∀ r ≤ R, ∀ L m f t, Profile r L m f → Fits r L m f t k x C →
      ∀ (S : Finset (Fin n)) (F : Finset (Fin k)), n-S.card ≤ t → F.card ≤ f → Has c S F L m := by
  have cheap := (funds R).2.2.1.trans money
  obtain ⟨e,s,yes,full⟩ := stockBoth hr xp ((Nat.mul_le_mul_right _ cheap).trans room) lo hi
  exact ⟨e,s,yes,fun _ mt _ rr _ _ _ _ prof fit => fun _ _ => assemble full mt xp money rr room prof fit⟩

end Rainbow.Loose

import Rainbow.HierarchyAll
import Rainbow.DeepUpper
import Rainbow.PagesB2
import Rainbow.BatchB2

/- Common multiscale quotas. The last group is used twice, in the same colouring. -/
open Finset
namespace Rainbow.Shared
open Long ChainRate
open Folio.Damage Folio.Link
variable {W : Type*} {G : W → W → Prop} {r p q z k n b A h : ℕ}
    {c : Fin n → Fin n → Fin k} {e : Fin k → ℕ}

/-- The two copies of the matching condition are definitionally equal. -/
theorem matches_iff : Matches e c ↔ Folio.Matches e c := Iff.rfl

theorem mass_eq (c : Fin n → Fin n → Fin k) (S : Finset (Fin n)) (B : Finset (Fin k)) :
    mass c S B = Folio.mass c S B := rfl

/-- All losses are measured in the original colouring. The special colour in
survive_grid is accounted for separately from the bound A on ordinary colours. -/
theorem after_damage (rule : FromGrid G p q) (mt : Matches e c)
    (cap : ∀ i, e i ≤ A) (B : Finset (Fin k)) (small : ∀ i ∈ B, e i ≤ b)
    (total : (Folio.Routes.factor q+2)*b^2 ≤ mass c univ B)
    (bp : 1 ≤ b) (sq : A ≤ b^2) (na : n ≤ A) (an : A*n ≤ b^3) (room : n^3 ≤ b^4)
    (big : 4*p ≤ b) (few : Folio.Routes.price q p p ≤ b)
    (fit : Folio.Routes.price q p p*n ≤ b^2)
    (U : Finset (Fin n)) (F : Finset (Fin k))
    (hu : 4*U.card*n ≤ b^2) (hf : 4*F.card*A ≤ b^2) :
    Protected c (univ \ U) F G := by
  have hc := matches_iff.mp mt
  have H : Folio.Caps c univ B b A :=
    ⟨hc.1,bp,sq,fun i => (hc.2 i).le.trans (Nat.mul_le_mul_left _ (cap i)),
      fun i hi => (hc.2 i).le.trans (Nat.mul_le_mul_left _ (small i hi))⟩
  let S := univ \ U
  have sub : S ⊆ univ := sdiff_subset
  have sn : S.card ≤ n := by simpa using card_le_univ S
  have drop := Folio.remove_loss H _ Subset.rfl U ∅
  simp only [sdiff_empty,card_empty,mul_zero,zero_mul,add_zero,card_univ,Fintype.card_fin] at drop
  change Folio.mass c univ B ≤ Folio.mass c S B + 2*U.card*n at drop
  let Z := fun _ _ : Fin n => False
  have cost := combined_cost c S F Z
  have free : load S Z = 0 := by simp [load,Z,Folio.Routes.volume,Folio.Book.count,Folio.Book.sel]
  rw [free,zero_add] at cost
  have loss : 2*load S (spoil c F Z) ≤ b^2 := by
    have bd := cost.trans (Folio.mass_bound c S F A fun i _ => (H.sub sub Subset.rfl).all i)
    linarith only [bd,hf]
  have excess : Folio.Routes.factor q*b^2 + load S (spoil c F Z) < Folio.mass c S B := by
    rw [mass_eq] at total
    have pos : 0 < b^2 := by positivity
    linarith only [drop,total,hu,loss,pos]
  obtain ⟨f,i,s,u,a,_⟩ := survive_grid rule (H.sub sub Subset.rfl) (sn.trans na)
    ((Nat.mul_le_mul_left _ sn).trans an) ((Nat.pow_le_pow_left sn 3).trans room)
    big few ((Nat.mul_le_mul_left _ sn).trans fit) (fun _ _ => Iff.rfl) loss excess
  exact ⟨f,i,s,u,a⟩

/-- Fixed multiplicity, colour cost, and largest rounding ratio. -/
noncomputable def mult (r q : ℕ) := coefficient r + Folio.Routes.factor q + 2
noncomputable def fee (r q : ℕ) := 2*((r+1)*mult r q) + 4
noncomputable def ratio (r q : ℕ) := fee r q * 2^(4*r+2)
noncomputable def base (r z : ℕ) := z^(4*r+2)
noncomputable def order (r z : ℕ) := z^(4*r+4)
noncomputable def top (r z : ℕ) := z^(4*r+6)

lemma fee_four (r q : ℕ) : 4 ≤ fee r q := by unfold fee; omega
lemma ratio_pos (r q : ℕ) : 1 ≤ ratio r q := by
  have := fee_four r q
  unfold ratio
  exact show 0 < _ from by positivity

/-- One vector before all realisations. No extra set of slots is reserved for G. -/
theorem finance_at (r q : ℕ) (zp : 1 ≤ z) (enough : fee r q*base r z ≤ k)
    (lo : 20*k ≤ n) (Ap : 0 < A) (square : n^2 = base r z*A) :
    ∃ (e : Fin k → ℕ) (B : ℕ → Finset (Fin k)), (∑ i, e i) = n.choose 2 ∧
      (∃ c : Fin n → Fin n → Fin k, Matches e c) ∧
      (∀ i, e i ≤ A) ∧ ∀ j ≤ r, (B j).card = mult r q*base r z ∧
        ∀ i ∈ B j, e i = amount 1 z r j := by
  have dp : 0 < base r z := by unfold base; positivity
  have floorK : 4*base r z ≤ k :=
    (Nat.mul_le_mul_right _ (fee_four r q)).trans enough
  have slots : 2*((r+1)*(mult r q*base r z)) ≤ k := by
    have e : 2*((r+1)*mult r q) ≤ fee r q := Nat.le_add_right _ 4
    simpa only [mul_assoc] using (Nat.mul_le_mul_right (base r z) e).trans enough
  have bound (j) (hj : j < r+1) : amount 1 z r j ≤ k := by
    have last : amount 1 z r r = base r z := by rw [amountLast];simp [scale,base]
    exact ((amountLe zp r (show j ≤ r by omega)).trans_eq last).trans (by omega)
  have room : 3*n^2 < k*A := by
    rw [square,← mul_assoc]
    exact Nat.mul_lt_mul_of_pos_right (by omega) Ap
  obtain ⟨e,B,s,_,cap,groups⟩ := finance (amount 1 z r) (p:=k)
    (by omega) le_rfl lo slots bound room
  exact ⟨e,B,s,any_budget (by omega) _ s,cap,fun j hj => groups j (by omega)⟩

theorem finance_all (r q : ℕ) (zp : 1 ≤ z) (enough : fee r q*base r z ≤ k)
    (lo : 20*k ≤ order r z) :
    ∃ (e : Fin k → ℕ) (B : ℕ → Finset (Fin k)), (∑ i, e i) = (order r z).choose 2 ∧
      (∃ c : Fin (order r z) → Fin (order r z) → Fin k, Matches e c) ∧
      (∀ i, e i ≤ top r z) ∧ ∀ j ≤ r, (B j).card = mult r q*base r z ∧
        ∀ i ∈ B j, e i = amount 1 z r j := by
  apply finance_at r q zp enough lo (by unfold top;positivity)
  unfold order base top
  rw [← pow_mul,← pow_add,show (4*r+4)*2=4*r+2+(4*r+6) by omega]

theorem first_component (hr : 2 ≤ r) (zp : 1 ≤ z) (hn : n ≤ order r z)
    (mt : Matches e c) (cap : ∀ i, e i ≤ top r z)
    (B : ℕ → Finset (Fin k))
    (groups : ∀ j ≤ r, (B j).card = mult r q*base r z ∧ ∀ i ∈ B j, e i = amount 1 z r j) :
    ∀ m ≤ 2*r+1, Inside c univ m := by
  have subsets (j : ℕ) (hj : j ≤ r) :
      ∃ I : Finset (Fin k), I.card = (coefficient r+1)*scale 1 z (4*r+2) ∧
        ∀ i ∈ I, e i = amount 1 z r j := by
    obtain ⟨len,eq⟩ := groups j hj
    have le : (coefficient r+1)*scale 1 z (4*r+2) ≤ (B j).card := by
      rw [len,scale,one_mul]
      exact Nat.mul_le_mul_right _ (by unfold mult; omega)
    obtain ⟨I,sub,num⟩ := exists_subset_card_eq le
    exact ⟨I,num,fun i hi => eq i (sub hi)⟩
  choose! I num eq using subsets
  have full (j) (hj : j ≤ r) := totalGroup mt (num j hj) (eq j hj)
  apply hierarchy hr (le_refl 1) zp (by simpa [order,scale] using hn) mt.1 _ I _ _
    (show 0 ≤ 1 by decide)
  · intro j hj _
    rw [full j hj]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_succ _)))
  · intro i
    rw [mt.2]
    exact Nat.mul_le_mul_left _ (by simpa [peak,top] using cap i)
  · intro j hj i hi
    rw [mt.2,eq j hj i hi]
  intro j hj
  exact (full j hj).le

theorem last_at (hr : 2 ≤ r) (zp : 1 ≤ z) (hn : n ≤ order r z)
    (mt : Matches e c) (cap : ∀ i, e i ≤ A) (na : n ≤ A) (atop : A ≤ top r z)
    (B : Finset (Fin k)) (num : B.card = mult r q*base r z)
    (eq : ∀ i ∈ B, e i = amount 1 z r r)
    (rule : FromGrid G p q) (big : 4*p ≤ z) (few : Folio.Routes.price q p p ≤ z)
    (U : Finset (Fin n)) (F : Finset (Fin k))
    (hu : 4*U.card*n ≤ base r z^2) (hf : 4*F.card*A ≤ base r z^2) :
    Protected c (univ \ U) F G := by
  have same (i) (hi : i ∈ B) : e i = base r z := by
    rw [eq i hi,amountLast]; simp [scale,base]
  have a : z ≤ base r z := Nat.le_self_pow (by omega) _
  have total : (Folio.Routes.factor q+2)*base r z^2 ≤ mass c univ B := by
    rw [totalGroup mt num same]
    have enough : Folio.Routes.factor q+2 ≤ 2*mult r q := by unfold mult;omega
    simp only [pow_two,← mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ enough)
  refine after_damage rule mt cap B (fun i hi => (same i hi).le) total (zp.trans a)
    ?_ na ?_ ?_ (big.trans a) (few.trans a) ?_ U F hu hf
  · apply atop.trans
    unfold top base
    rw [← pow_mul]
    exact Nat.pow_le_pow_right zp (by omega)
  · apply (Nat.mul_le_mul atop hn).trans
    unfold order top base
    rw [← pow_add,← pow_mul]
    exact Nat.pow_le_pow_right zp (by omega)
  · apply (Nat.pow_le_pow_left hn 3).trans
    unfold order base
    rw [← pow_mul,← pow_mul]
    exact Nat.pow_le_pow_right zp (by omega)
  apply (Nat.mul_le_mul few hn).trans
  unfold order base
  rw [← pow_succ',← pow_mul]
  exact Nat.pow_le_pow_right zp (by omega)

theorem last_component (hr : 2 ≤ r) (zp : 1 ≤ z) (hn : n = order r z)
    (mt : Matches e c) (cap : ∀ i, e i ≤ top r z)
    (B : Finset (Fin k)) (num : B.card = mult r q*base r z)
    (eq : ∀ i ∈ B, e i = amount 1 z r r)
    (rule : FromGrid G p q) (big : 4*p ≤ z) (few : Folio.Routes.price q p p ≤ z)
    (U : Finset (Fin n)) (F : Finset (Fin k))
    (hu : 4*U.card ≤ z^(4*r)) (hf : 4*F.card ≤ z^(4*r-2)) :
    Protected c (univ \ U) F G := by
  apply last_at hr zp hn.le mt cap (hn.le.trans (Nat.pow_le_pow_right zp (by omega)))
    le_rfl B num eq rule big few U F
  · apply (Nat.mul_le_mul_right _ hu).trans
    rw [hn]
    unfold order base
    rw [← pow_add,← pow_mul]
    exact Nat.pow_le_pow_right zp (by omega)
  apply (Nat.mul_le_mul_right _ hf).trans
  unfold top base
  rw [← pow_add,← pow_mul]
  exact Nat.pow_le_pow_right zp (by omega)

end Rainbow.Shared

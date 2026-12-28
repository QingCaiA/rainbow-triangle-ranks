import Rainbow.Tail

/- The same grid retains group zero, in addition to the positive groups.
   Adapted from Grid.whole, Joint.hard, and the R103 damage estimate. -/
open Finset
namespace Rainbow.Loose
open Long Packing
variable {k n r d x L R : ℕ}

lemma fundAll (pl : 1 ≤ L) (pr : 1 ≤ R)
    (pay : fee r*bulk L R r ≤ k) (lo : 20*k ≤ n) (fit : n ≤ scale L R (4*r+4)) :
    ∃ e : Fin k → ℕ, (∑ i,e i) = n.choose 2 ∧
      (∃ c : Fin n → Fin n → Fin k, Matches e c) ∧
      (∀ i ≤ r, ∃ B : Finset (Fin k), B.card = (coefficient r+1)*bulk L R r ∧
        ∀ l ∈ B, e l = amount L R r i) ∧ (∀ i, e i ≤ ceilingAt L R r) ∧
      ∀ d ≤ r, Stock r d (shift L R r d) R n e := by
  let D := bulk L R r
  let M := (coefficient r+6)*D
  have dp : 0 < D := by unfold D bulk scale;positivity
  have hk : 4*D ≤ k := (Nat.mul_le_mul_right _ (feePos _)).trans pay
  have enough : 2*((r+1)*M) ≤ k := by
    unfold M D
    simpa only [fee,mul_assoc] using pay
  have small (i : ℕ) (hi : i < r+1) : amount L R r i ≤ k :=
    ((amountLe pr r (show i ≤ r by omega)).trans_eq (amountLast L R r)).trans
      (show D ≤ k by omega)
  have eq : scale L R (4*r+4)^2 = D*ceilingAt L R r := by
    have v : scale L R (4*r+4) = D*R^2 := by unfold D bulk scale;rw [mul_assoc,← pow_add]
    rw [v,mul_pow,← pow_mul]
    change D^2*R^4 = D*(D*R^4)
    ring
  have room : 3*n^2 < k*ceilingAt L R r := by
    apply (Nat.mul_le_mul_left 3 ((Nat.pow_le_pow_left fit 2).trans_eq eq)).trans_lt
    rw [← mul_assoc]
    exact Nat.mul_lt_mul_of_pos_right (by omega) (by unfold ceilingAt bulk scale;positivity)
  obtain ⟨e,B,sum,_,cap,groups⟩ := finance (amount L R r) (p:=k) (by omega) le_rfl lo enough small room
  refine ⟨e,sum,any_budget (by omega) e sum,?_,cap,?_⟩
  · intro i h
    obtain ⟨len,ok⟩ := groups i (by omega)
    obtain ⟨I,sub,num⟩ := exists_subset_card_eq
      ((Nat.mul_le_mul_right D (show coefficient r+1 ≤ coefficient r+6 by omega)).trans_eq len.symm)
    exact ⟨I,num,fun l hl => ok l (sub hl)⟩
  intro d dr
  obtain ⟨a,b,g⟩ := reindex dr L R
  refine ⟨by rwa [b],by unfold ceilingAt;rw [a];exact cap,?_⟩
  intro i hi _
  rw [a,g]
  exact ⟨B _,groups (r-d+i) (by omega)⟩

def Full (r n x : ℕ) (e : Fin k → ℕ) :=
  Strong r n x e ∧ ∀ c : Fin n → Fin n → Fin k, Matches e c →
    ∀ S : Finset (Fin n), charge r*(n-S.card)*x^(r+1) ≤ k → Inside c S (2*r+1)

lemma auxRate (g : Grid r k n x L R) :
    k ≤ charge r*(scale L R (2*r)*x^(r+1)) := by
  have eq : bulk L R r = scale L R (2*r)*(R^2)^(r+1) := by
    unfold bulk scale
    rw [mul_assoc,← pow_mul,← pow_add,show 2*r+2*(r+1)=4*r+2 by omega]
  have z : 1 ≤ stretchBy r := show 0 < _ from by
    have := feePos r;unfold stretchBy ratio space;positivity
  have b := Nat.pow_le_pow_left g.hi (r+1)
  rw [mul_pow] at b
  have t := b.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right z
    (show r+1 ≤ 2*r+1 by omega)))
  apply g.price.trans
  rw [eq]
  unfold charge
  linarith only [Nat.mul_le_mul_left (2*fee r*scale L R (2*r)) t]

theorem stockBoth (hr : 2 ≤ r) (xp : 1 ≤ x) (large : startCost r*x^(2*r+1) ≤ k)
    (lo : 20*k ≤ n) (hi : n ≤ space r*k*x) :
    ∃ e : Fin k → ℕ, (∑ i,e i) = n.choose 2 ∧
      (∃ c : Fin n → Fin n → Fin k, Matches e c) ∧ Full r n x e := by
  obtain ⟨L,R,g⟩ := grid xp large hi
  have hk : 1 ≤ k := (Nat.mul_pos (costPos _) (pow_pos xp _)).trans_le large
  obtain ⟨e,s,yes,groups,cap,all⟩ := fundAll g.pl g.pr g.pay lo g.fit
  refine ⟨e,s,yes,?_,?_⟩
  case refine_2 =>
    intro c mt S budget
    choose! B num same using groups
    have rem : n-S.card ≤ scale L R (2*r) :=
      le_of_mul_le_mul_right (le_of_mul_le_mul_left
        (by rw [mul_assoc] at budget;exact budget.trans (auxRate g)) (prices r).1)
        (show 0 < x^(r+1) by positivity)
    have top (i : ℕ) (h : i ≤ r) :
        mass c univ (B i) = 2*((coefficient r+1)*bulk L R r*amount L R r i) :=
      totalGroup mt (num i h) (same i h)
    have sn : S.card ≤ n := by simpa using card_le_univ S
    have peakOK : ceilingAt L R r ≤ peak L R r := by
      have a := g.pl
      unfold ceilingAt bulk scale peak
      rw [mul_assoc,← pow_add,show 4*r+2+4=4*r+6 by omega,pow_two]
      exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ a)
    apply hierarchy hr g.pl g.pr (sn.trans g.fit) mt.1
      (fun i => (mass_mono (subset_univ S) Subset.rfl).trans
        ((mt.2 i).le.trans (Nat.mul_le_mul_left _ ((cap i).trans peakOK)))) B _
      (fun i h => (mass_mono (subset_univ S) Subset.rfl).trans_eq (top i h))
      (show 0 ≤ 1 by decide) _ _ le_rfl
    · intro i hi l hl
      apply (mass_mono (subset_univ S) Subset.rfl).trans
      rw [mt.2,same i hi l hl]
    intro i hi _
    have drop := mass_drop mt.1 (B i) (subset_univ S)
    have a (v) (_ : v ∈ univ \ S) : (nbr c univ (B i) v).card ≤ n := by
      simpa using card_le_univ (nbr c univ (B i) v)
    have z := sum_le_sum a
    rw [sum_const,smul_eq_mul,card_sdiff (subset_univ S),card_univ,Fintype.card_fin] at z
    rw [top i hi] at drop
    have price : (n-S.card)*n ≤ bulk L R r*amount L R r i := by
      apply (Nat.mul_le_mul rem g.fit).trans
      unfold bulk amount
      apply pairMono g.pr;omega
    change 2*(coefficient r*bulk L R r*amount L R r i) ≤ _
    linarith only [z,drop,price]
  intro c mt d dr pd S F
  have stock := all d dr
  obtain ⟨pl,area,col⟩ := g.rates dr
  have pos := (prices r).1
  have pay (a) (h : charge r*a*x^d ≤ k) : a ≤ widthAt (shift L R r d) R d := by
    rw [mul_assoc] at h
    exact le_of_mul_le_mul_right (le_of_mul_le_mul_left (h.trans area) pos) (by positivity)
  refine ⟨?_,?_,?_⟩
  · intro v f
    rw [mul_assoc] at f
    have budgetF : F.card < shift L R r d :=
      le_of_mul_le_mul_right (le_of_mul_le_mul_left (f.trans col) pos) (by positivity)
    have a := reservoir hk dr pd pl g.pr (h:=9*d+4) (by unfold budget;omega) stock mt (pay _ v) budgetF
    rw [mul_assoc]
    apply area.trans_lt
    exact Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)) pos
  · intro link v f
    have t := g.payable dr xp f
    have p : 0 < surcharge link R := by have := g.pr;unfold surcharge;split <;> positivity
    rw [Nat.succ_mul] at t
    exact findPiece hk pd dr pl g.pr stock mt (pay _ v) (by omega)
  intro link t v f
  exact greedy hk pd dr pl g.pr stock mt (pay _ v) (g.payable dr xp f)

end Rainbow.Loose

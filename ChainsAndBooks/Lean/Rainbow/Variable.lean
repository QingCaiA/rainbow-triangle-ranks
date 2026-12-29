import Rainbow.Law

/- The order and global cap may shrink without changing any prescribed group.
   This permits a growing number of copies of the second graph. -/
open Finset
namespace Rainbow.Shared
open Long Folio.Damage
variable {W : Type*} [Fintype W] {G : W → W → Prop}
    {m k p q r z y s P J D Y a b : ℕ}

noncomputable def rate (m v : ℕ) := 4*((2*m+1)^2+(v+1)^2)

lemma rate_pos (m v : ℕ) : 1 ≤ rate m v := by
  unfold rate
  exact show 0 < _ from by positivity

lemma rate_covers {v : ℕ} (hs : 1 ≤ s)
    (ha : a ≤ (2*m+1)^2) (hb : b ≤ (v+1)^2) :
    4*(a+(s-1)*b) ≤ rate m v*s := by
  have x := ha.trans (Nat.le_mul_of_pos_left _ hs)
  have t := Nat.mul_le_mul (Nat.sub_le s 1) hb
  unfold rate
  rw [mul_assoc 4 _ s,mul_comm _ s, mul_add s]
  exact Nat.mul_le_mul_left 4 (Nat.add_le_add x t)

lemma choose_width (yp : 1 ≤ Y) (width : Y ≤ z^2)
    (paid : P*s*Y^2 ≤ D) :
    ∃ y : ℕ, Y ≤ y ∧ y ≤ z^2 ∧ P*s*y^2 ≤ D ∧
      (y = z^2 ∨ D ≤ 4*P*s*y^2) := by
  classical
  have ex : ∃ i : ℕ, ¬(i+1 ≤ z^2 ∧ P*s*(i+1)^2 ≤ D) := ⟨z^2,by omega⟩
  let y := Nat.find ex
  have hi : ¬(y+1 ≤ z^2 ∧ P*s*(y+1)^2 ≤ D) := Nat.find_spec ex
  have low : Y ≤ y := by
    by_contra! bad
    have le : y+1 ≤ Y := bad
    exact hi ⟨le.trans width,(Nat.mul_le_mul_left _ (Nat.pow_le_pow_left le 2)).trans paid⟩
  have ok := Nat.find_min ex (m:=y-1) (show y-1 < y by omega)
  rw [Nat.sub_add_cancel (yp.trans low),not_not] at ok
  refine ⟨y,low,ok.1,ok.2,?_⟩
  by_cases full : y = z^2
  · exact .inl full
  right
  have h : D < P*s*(y+1)^2 := lt_of_not_ge (fun e => hi ⟨by omega,e⟩)
  exact h.le.trans ((Nat.mul_le_mul_left (P*s)
    (Nat.pow_le_pow_left (by omega : y+1 ≤ 2*y) 2)).trans_eq (by ring))

lemma pay_rows (paid : P*s*y^2 ≤ D) (bound : 4*a ≤ P*s)
    (cap : b ≤ D*y^2) : 4*a*b ≤ D^2 := by
  apply (Nat.mul_le_mul bound cap).trans
  rw [show P*s*(D*y^2) = D*(P*s*y^2) by ring,pow_two D]
  exact Nat.mul_le_mul_left _ paid

theorem at_width (rule : FromGrid G p q) (hr : 2 ≤ r) (hm : m ≤ 2*r+1)
    (hs : 1 ≤ s) (zp : 1 ≤ z) (big : 4*p ≤ z) (few : Folio.Routes.price q p p ≤ z)
    (low : fee r q*base r z ≤ k) (high : k ≤ ratio r q*base r z)
    (yp : 20*ratio r q ≤ y) (yz : y ≤ z^2)
    (paid : rate m (Fintype.card W)*s*y^2 ≤ base r z) :
    let n := base r z*y
    ∃ e : Fin k → ℕ, (∑ i,e i) = n.choose 2 ∧
      (∃ c : Fin n → Fin n → Fin k, Matches e c) ∧
      ∀ c : Fin n → Fin n → Fin k, Matches e c →
        Inside c univ m ∧ Fresh c (many G s) (2*m+1) ((2*m+1)^2) := by
  let D := base r z
  let A := D*y^2
  let n := D*y
  have dp : 0 < D := (kfloor zp low).1
  have pos : 1 ≤ y := by have := ratio_pos r q;omega
  have ap : 0 < A := by unfold A;positivity
  have lo : 20*k ≤ n := by
    apply (Nat.mul_le_mul_left _ high).trans
    rw [← mul_assoc,mul_comm _ (base r z)]
    exact Nat.mul_le_mul_left _ yp
  have na : n ≤ A := Nat.mul_le_mul_left D (Nat.le_self_pow (by decide) _)
  have hn : n ≤ order r z := by rw [order_eq];exact Nat.mul_le_mul_left D yz
  have atop : A ≤ top r z := by
    apply (Nat.mul_le_mul_left D (Nat.pow_le_pow_left yz 2)).trans
    unfold D base top
    rw [← pow_mul,← pow_add]
  obtain ⟨e,B,total,ex,cap,fixed⟩ :=
    finance_at r q zp low lo ap (by unfold n A D;ring)
  refine ⟨e,total,ex,fun c mt =>
    ⟨first_component hr zp hn mt (fun i => (cap i).trans atop) B fixed m hm,?_⟩⟩
  apply batch
  intro U F hu hf
  have t := rate_covers (m:=m) (v:=Fintype.card W) hs
    (Nat.le_self_pow (by decide : 2 ≠ 0) (2*m+1))
    ((Nat.le_succ _).trans (Nat.le_self_pow (by decide : 2 ≠ 0) _))
  have w := rate_covers (m:=m) (v:=Fintype.card W) hs le_rfl
    (Nat.pow_le_pow_left (Nat.le_succ _) _)
  exact last_at hr zp hn mt cap na atop (B r) (fixed r le_rfl).1 (fixed r le_rfl).2
    rule big few U F (pay_rows paid ((Nat.mul_le_mul_left _ hu).trans t) na)
    (pay_rows paid ((Nat.mul_le_mul_left _ hf).trans w) le_rfl)

end Rainbow.Shared

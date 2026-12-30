import Rainbow.BadRows
import Rainbow.RobustOrder

noncomputable section
open Finset Filter
namespace Rainbow.Fault
open Link Damage Routes
open scoped Classical
variable {W : Type*} {G : W → W → Prop} {K R T L P k n : ℕ}

private lemma charge_limit {u e b : ℕ} (kp : 1 ≤ P)
    (pk : k ≤ 2*P*b) (ll : (4*P)^2 ≤ L) (hu : L*u ≤ k^2)
    (he : L*e ≤ 2*k^2) : 2*u ≤ b^2 ∧ e ≤ 2*b^2 := by
  have h := Nat.pow_le_pow_left pk 2
  have p : 0 < (4*P)^2 := by positivity
  constructor
  · apply Nat.le_of_mul_le_mul_left _ p
    linarith only [h,hu,Nat.mul_le_mul_right u ll,Nat.zero_le (P^2*b^2)]
  apply Nat.le_of_mul_le_mul_left _ p
  linarith only [h,he,Nat.mul_le_mul_right e ll,Nat.zero_le (P^2*b^2)]

theorem Test.interval (rule : Test G K R T) :
    ∃ L : ℕ, 4 ≤ L ∧ ∀ᶠ k : ℕ in atTop,
      ∀ n, 2*k ≤ n → n ≤ ⌊scale k / L⌋₊ → Window G L k n := by
  let R' := R + 4*K + 10
  let P := 18*R'+1
  let D := 24*P*(3*T+1)
  let L := (4*P)^2 + D + 4
  have pp : 1 ≤ P := Nat.succ_pos _
  have dp : 0 < D := by unfold D; positivity
  have dl : D ≤ L := by unfold L; omega
  have hT : 24*P*(3*T+1) ≤ D^2 := Nat.le_self_pow (by decide) D
  refine ⟨L,by unfold L;omega,?_⟩
  filter_upwards [hist R' T P D pp dp (Nat.le_succ _) hT, eventually_ge_atTop 1]
    with k ex kp n nk top
  have mid : n ≤ ⌊scale k / D⌋₊ := top.trans (Nat.floor_mono
    (div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (by exact_mod_cast dp : (0:ℝ) < D)
      (Nat.cast_le.mpr dl)))
  obtain ⟨b,w,B,ws,ns,bp,pk,ba,ab,wa,wb,large⟩ := ex n nk mid
  refine ⟨w,B,ws,wa,any_budget kp w ws,?_⟩
  intro c hc U F Z hu sym he
  let A := n^2/k+1
  let S := (univ : Finset (Fin n)) \ U
  have sub : S ⊆ univ := subset_univ _
  have sn : S.card ≤ n := by simpa using card_le_card sub
  have H : Caps c univ B b A :=
    ⟨hc.1,bp,ab,fun i => (hc.2 i).le.trans (Nat.mul_le_mul_left _ (wa i)),
      fun i hi => (hc.2 i).le.trans (Nat.mul_le_mul_left _ (wb i hi))⟩
  obtain ⟨cu,ce⟩ := charge_limit pp pk (by unfold L;omega) hu he
  apply rule.force (H.sub sub Subset.rfl) ((Nat.pow_le_pow_left sn 2).trans ns) ba sym ce
  have full : mass c univ B = 2 * ∑ i ∈ B, w i := by
    rw [mass_sum,mul_sum]
    exact sum_congr rfl fun i _ => hc.2 i
  have pay : mass c univ B ≤ mass c S B + b^2 := by
    have h := remove_loss H univ Subset.rfl U ∅
    rw [sdiff_empty,card_empty,card_univ,Fintype.card_fin] at h
    change mass c univ B ≤ mass c S B + 2*U.card*n + 2*0*b at h
    rw [mul_assoc 2 U.card] at h
    omega
  have e : (∑ i ∈ B, (w i : ℝ)) ≤ mass c S B + (b:ℝ)^2 := by
    rw [← Nat.cast_sum]
    exact_mod_cast (show (∑ i ∈ B, w i) ≤ mass c S B + b^2 by omega)
  have sl : Real.log S.card ≤ Real.log n := by
    simpa using log_sub sub
  change (R':ℝ)*b^2 + T*(A:ℝ)*(1+Real.log n) < _ at large
  unfold R' at large
  push_cast at large ⊢
  have bp' : (0:ℝ) < b := Nat.cast_pos.mpr bp
  linarith only [large,e,sq_pos_of_pos bp',
    mul_le_mul_of_nonneg_left sl (by positivity : (0:ℝ) ≤ T*(A:ℝ))]

end Rainbow.Fault

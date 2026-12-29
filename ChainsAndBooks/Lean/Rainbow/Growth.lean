import Rainbow.Bounds

open Finset
namespace Rainbow.Shared
open Folio.Damage
variable {W : Type*} [Fintype W] {G : W → W → Prop}
    {m k p q r s : ℕ}

noncomputable def windowCost (J P : ℕ) := J*P*(20*J)^2

lemma window_pos {J P : ℕ} (jp : 1 ≤ J) (pp : 1 ≤ P) : 1 ≤ windowCost J P := by
  unfold windowCost
  exact show 0 < _ from by positivity

/-- Uniform in the number s of copies. The small linear window depends only
on the fixed chain and the fixed grid data of G. -/
theorem growth (rule : FromGrid G p q) (cy : Large.Cyclic G)
    (hr : 2 ≤ r) (lm : 2*r ≤ m) (um : m ≤ 2*r+1) (hk : startK r m p q ≤ k)
    (hs : 1 ≤ s) (small : windowCost (ratio r q) (rate m (Fintype.card W))*s ≤ k) :
    Conclusion m (many G s) k (lowerCost (ratio r q) (rate m (Fintype.card W)))
      (upperCost r (ratio r q)) (blend r k s) := by
  let J := ratio r q
  let P := rate m (Fintype.card W)
  have jp : 1 ≤ J := ratio_pos r q
  have pp : 1 ≤ P := rate_pos ..
  have sk := (Nat.le_mul_of_pos_left s (window_pos jp pp)).trans small
  have pos : 1 ≤ startZ r m p q := by unfold startZ;omega
  obtain ⟨z,hz,low,high⟩ := round_down pos hk
  have zp := pos.trans hz
  unfold startZ at hz
  have wide : (ratio r q)^r ≤ z := by omega
  have width : 20*J ≤ z^2 :=
    (show 20*J ≤ z by unfold J;omega).trans (Nat.le_self_pow (by decide) _)
  have pay : P*s*(20*J)^2 ≤ base r z := by
    apply Nat.le_of_mul_le_mul_left _ jp
    rw [show J*(P*s*(20*J)^2) = windowCost J P*s by unfold windowCost;ring]
    exact small.trans high
  obtain ⟨y,lo,hi,paid,spent⟩ := choose_width (Nat.mul_pos (by decide) jp) width pay
  obtain ⟨a,b⟩ := scaled zp wide low high hs pp hi paid spent
  obtain ⟨_,up,limit⟩ := upper_blend cy hr lm zp wide low high hs sk
  have lp : 1 ≤ lowerCost J P := (show 0 < J^2 from pow_pos jp _).trans_le (Nat.le_add_right ..)
  exact finish lp a b (at_width rule hr um hs zp (by omega) (by omega)
    low high lo hi paid) up limit

theorem chain_books {t : ℕ} (ht : 1 ≤ t) (hr : 2 ≤ r) (lm : 2*r ≤ m) (um : m ≤ 2*r+1) :
    ∃ C D E K : ℕ, 1 ≤ C ∧ 1 ≤ D ∧ 1 ≤ E ∧
      ∀ k ≥ K, ∀ s : ℕ, 1 ≤ s → E*s ≤ k →
        Conclusion m (many (Folio.Book.adj t) s) k C D (blend r k s) := by
  let J := ratio r (2*t+2)
  let P := rate m (Fintype.card (Folio.Book.Node t))
  have jp : 1 ≤ J := ratio_pos ..
  have pp : 1 ≤ P := rate_pos ..
  refine ⟨lowerCost J P, upperCost r J, windowCost J P, startK r m 1 (2*t+2),
    ?_,?_,window_pos jp pp,fun k hk s hs h =>
    growth (Folio.Book.bookGrid t) (Folio.Book.bookCycle ht) hr lm um hk hs h⟩
  · exact (show 0 < J^2 from pow_pos jp _).trans_le (Nat.le_add_right ..)
  unfold upperCost
  omega

theorem t5_many_b3 :
    ∃ C D E K : ℕ, 1 ≤ C ∧ 1 ≤ D ∧ 1 ≤ E ∧
      ∀ k ≥ K, ∀ s : ℕ, 1 ≤ s → E*s ≤ k →
        Conclusion 5 (many (Folio.Book.adj 3) s) k C D
          (min ((k:ℝ)^((6:ℝ)/5)) (Real.sqrt ((k:ℝ)^3/s))) := by
  obtain ⟨C,D,E,K,a,b,h,d⟩ := chain_books (t:=3) (m:=5) (r:=2)
    (by decide) (by decide) (by decide) (by decide)
  refine ⟨C,D,E,K,a,b,h,fun k hk s hs w => ?_⟩
  have kp := hs.trans ((Nat.le_mul_of_pos_left s h).trans w)
  rw [← six_fifths k kp]
  exact d k hk s hs w

end Rainbow.Shared

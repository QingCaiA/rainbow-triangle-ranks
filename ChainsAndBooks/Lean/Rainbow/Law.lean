import Rainbow.Rounding
import Rainbow.Splice

open Finset
namespace Rainbow.Shared
open Long Folio.Damage
variable {W : Type*} {G : W → W → Prop} {m k n p q r z : ℕ}

/-- The vector and the order are independent of the colouring, of the choice
of the first chain and of all the subsequently forbidden sets. -/
theorem common (hr : 2 ≤ r) (zp : 1 ≤ z) (enough : fee r q*base r z ≤ k)
    (lo : 20*k ≤ order r z) :
    ∃ e : Fin k → ℕ, (∑ i, e i) = (order r z).choose 2 ∧
      (∃ c : Fin (order r z) → Fin (order r z) → Fin k, Matches e c) ∧
      ∀ c : Fin (order r z) → Fin (order r z) → Fin k, Matches e c →
        (∀ m ≤ 2*r+1, Inside c univ m) ∧
        ∀ (G : W → W → Prop) (p : ℕ), FromGrid G p q → 4*p ≤ z →
          Folio.Routes.price q p p ≤ z →
          Fresh c G (z^(4*r)/4) (z^(4*r-2)/4) := by
  obtain ⟨e,B,s,ex,cap,groups⟩ := finance_all r q zp enough lo
  refine ⟨e,s,ex,fun c mt => ⟨first_component hr zp le_rfl mt cap B groups,?_⟩⟩
  intro H p rule big few U F hu hf
  have times4 (a b : ℕ) (l : a ≤ b/4) : 4*a ≤ b := by
    rw [mul_comm]
    exact (Nat.le_div_iff_mul_le (by decide : 0 < 4)).mp l
  exact last_component hr zp rfl mt cap (B r) (groups r le_rfl).1
    (groups r le_rfl).2 rule big few U F (times4 _ _ hu) (times4 _ _ hf)

noncomputable def startZ (r m p q : ℕ) :=
  1 + 20*ratio r q + (ratio r q)^r + 4*p + Folio.Routes.price q p p + 4*(2*m+1)^2

noncomputable def startK (r m p q : ℕ) := fee r q*base r (startZ r m p q)

noncomputable def threshold (m : ℕ) (G : W → W → Prop) [Fintype W] (k : ℕ) :=
  sInf {N | Graph.Universal univ (unionGraph m G) k N}

/-- We record the actual bad order, with the stronger point-and-colour
guarantee, alongside the least universal threshold. -/
def Conclusion (m : ℕ) (G : W → W → Prop) [Fintype W] (k C D : ℕ) (v : ℝ) :=
  (∃ n : ℕ, (n:ℝ) ≤ v ∧ v ≤ (C:ℝ)*n ∧
    ∃ e : Fin k → ℕ, (∑ i, e i) = n.choose 2 ∧
      (∃ c : Fin n → Fin n → Fin k, Matches e c) ∧
      ∀ c : Fin n → Fin n → Fin k, Matches e c →
        Inside c univ m ∧ Fresh c G (2*m+1) ((2*m+1)^2) ∧
          Graph.Copy c univ (unionGraph m G)) ∧
  IsLeast {N | Graph.Universal univ (unionGraph m G) k N} (threshold m G k) ∧
  v < (C:ℝ)*threshold m G k ∧ (threshold m G k : ℝ) ≤ (D:ℝ)*v

theorem finish [Fintype W] {C D N : ℕ} {v : ℝ} (cp : 1 ≤ C)
    (lo : (n:ℝ) ≤ v) (hi : v ≤ (C:ℝ)*n)
    (bad : ∃ e : Fin k → ℕ, (∑ i, e i) = n.choose 2 ∧
      (∃ c : Fin n → Fin n → Fin k, Matches e c) ∧
      ∀ c : Fin n → Fin n → Fin k, Matches e c →
        Inside c univ m ∧ Fresh c G (2*m+1) ((2*m+1)^2))
    (up : Graph.Universal univ (unionGraph m G) k N) (cut : (N:ℝ) ≤ D*v) :
    Conclusion m G k C D v := by
  obtain ⟨e,s,ex,force⟩ := bad
  have all (c : Fin n → Fin n → Fin k) (mt : Matches e c) : Graph.Copy c univ (unionGraph m G) :=
    combine (force c mt).1 (force c mt).2
  have least : IsLeast {i | Graph.Universal univ (unionGraph m G) k i} (threshold m G k) :=
    ⟨Nat.sInf_mem ⟨_,up⟩,fun _ h => Nat.sInf_le h⟩
  have low : n < threshold m G k := by
    apply lt_of_not_ge
    intro h
    obtain ⟨c,sym,cnt,no⟩ := least.1 n h e s
    exact no (all c ⟨sym,cnt⟩)
  have pos : (0:ℝ) < C := Nat.cast_pos.mpr cp
  exact ⟨⟨n,lo,hi,e,s,ex,fun c mt =>
    ⟨(force c mt).1,(force c mt).2,all c mt⟩⟩,least,
    hi.trans_lt (mul_lt_mul_of_pos_left (Nat.cast_lt.mpr low) pos),
    (Nat.cast_le.mpr (least.2 up)).trans cut⟩

theorem law [Fintype W] (rule : FromGrid G p q)
    (hr : 2 ≤ r) (lm : 2*r ≤ m) (um : m ≤ 2*r+1) (hk : startK r m p q ≤ k) :
    Conclusion m G k ((ratio r q)^2) ((8*r+12)*ratio r q) (magnitude r k) := by
  have pos : 1 ≤ startZ r m p q := by unfold startZ;omega
  obtain ⟨z,hz,low,high⟩ := round_down pos hk
  have zp := pos.trans hz
  unfold startZ at hz
  have wide : (ratio r q)^r ≤ z := by omega
  obtain ⟨lower,upper,limit⟩ := between zp wide low high
  obtain ⟨small,large⟩ := upper_input zp wide low high
  have rp := ratio_pos r q
  have up := project_upper (G:=G) hr lm (Nat.mul_pos rp (pow_pos zp _)) small large
  rw [← Nat.cast_pow] at upper
  refine finish (show 0 < (ratio r q)^2 from pow_pos rp _) lower upper ?_ up limit
  obtain ⟨e,s,ex,each⟩ := common (W:=W) hr zp low (can_fund zp (by omega) high)
  refine ⟨e,s,ex,fun c mt => ⟨(each c mt).1 _ um,?_⟩⟩
  have live := (each c mt).2 G p rule (by omega) (by omega)
  have a : z ≤ z^(4*r) := Nat.le_self_pow (by omega) _
  have b : z ≤ z^(4*r-2) := Nat.le_self_pow (by omega) _
  have t : 2*m+1 ≤ (2*m+1)^2 := Nat.le_self_pow (by decide) _
  intro U F u f
  exact live U F (by omega) (by omega)

theorem six_fifths (k : ℕ) (hk : 1 ≤ k) :
    magnitude 2 k = (k:ℝ)^((6:ℝ)/5) := by
  have pos : (0:ℝ) < k := Nat.cast_pos.mpr hk
  unfold magnitude
  rw [show (6:ℝ)/5 = 1 + (((2*2+1:ℕ):ℝ)⁻¹) by norm_num,Real.rpow_add pos,Real.rpow_one]

/-- Fixed H first. The constants and threshold in k do not depend on the realisation. -/
theorem t5_b3 :
    ∃ C D K : ℕ, 1 ≤ C ∧ 1 ≤ D ∧ ∀ k ≥ K,
      Conclusion 5 (Folio.Book.adj 3) k C D ((k:ℝ)^((6:ℝ)/5)) := by
  have hp := ratio_pos 2 8
  refine ⟨(ratio 2 8)^2,(8*2+12)*ratio 2 8,startK 2 5 1 8 + 1,
    show 0 < (ratio 2 8)^2 from pow_pos hp _,Nat.mul_pos (by decide) hp,?_⟩
  intro k hk
  rw [← six_fifths k (by omega)]
  exact law (Folio.Book.bookGrid 3) (r:=2) (by decide) (by decide) (by decide)
    (show startK 2 5 1 8 ≤ k by omega)

theorem requested_witness :
    ∃ C K : ℕ, 1 ≤ C ∧ ∀ k ≥ K, ∃ n : ℕ,
      (n:ℝ) ≤ (k:ℝ)^((6:ℝ)/5) ∧ (k:ℝ)^((6:ℝ)/5) ≤ (C:ℝ)*n ∧
      ∃ e : Fin k → ℕ, (∑ i, e i) = n.choose 2 ∧
        (∃ c : Fin n → Fin n → Fin k, Matches e c) ∧
        ∀ c : Fin n → Fin n → Fin k, Matches e c →
          Inside c univ 5 ∧ Fresh c (Folio.Book.adj 3) 11 15 ∧
            Graph.Copy c univ (unionGraph 5 (Folio.Book.adj 3)) := by
  obtain ⟨C,_,K,pos,_,good⟩ := t5_b3
  refine ⟨C,K,pos,fun k hk => ?_⟩
  obtain ⟨n,a,b,e,s,ex,each⟩ := (good k hk).1
  refine ⟨n,a,b,e,s,ex,fun c mt => ?_⟩
  obtain ⟨one,rest,together⟩ := each c mt
  exact ⟨one,fun U F u h => rest U F u (h.trans (by decide)),together⟩

end Rainbow.Shared

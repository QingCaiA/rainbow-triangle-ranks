import Rainbow.BridgeCount
import Rainbow.Parameters

open Finset
namespace Rainbow.Dual
open Layer
variable {V C : Type*} [DecidableEq V] [DecidableEq C]
  {c : V → V → C} {S : Finset V} {D B F : Finset C} {h n b d A a : ℕ}

noncomputable def outsideCost (h : ℕ) :=
  4*crown_quadratic (crown_rootRate h) + crown_logarithmic (crown_rootRate h)

noncomputable def bill (h : ℕ) :=
  outsideCost h + 8*(4*h+Crown.cost h*(2*h+1)) + 5

/-- A cap b for the large group and d for the tiny group may be distinct.
Use only the *actual* cap a in the column argument and the double count. -/
theorem outside (H : Caps c S D d A) (hh : 3 ≤ h)
    (tiny : ∀ i ∈ D, mass c S {i} ≤ 2*a) (da : d ≤ A)
    (nA : S.card ≤ A) (ns : S.card^2*a ≤ d^4)
    (ds : d^2 ≤ 4*b*a) (logs : (A:ℝ)*(1+Real.log S.card) ≤ (b:ℝ)*a) :
    mass c S D ≤ outsideCost h*b*a +
      2*∑ v ∈ abundant c S h, (nbr c S D v).card := by
  let R := abundant c S h
  let X := S \ R
  have rs : R ⊆ S := fun _ e => (mem_abundant.mp e).1
  have xs : X ⊆ S := sdiff_subset
  have no (v) (hv : v ∈ X) (p : RootSupply c X v h) : False :=
    (mem_sdiff.mp hv).2 (mem_abundant.mpr ⟨xs hv,supply_mono p xs⟩)
  have low := no_roots (H.sub xs Subset.rfl) hh no da
    (fun i hi => (mass_mono xs Subset.rfl).trans (tiny i hi))
    ((card_le_card xs).trans (nA.trans H.sq))
    ((Nat.mul_le_mul_right a (Nat.pow_le_pow_left (card_le_card xs) 2)).trans ns)
  have drop := mass_drop H.sym D xs
  have eq : S \ X = R := by
    ext v
    simp only [X,mem_sdiff]
    exact ⟨fun p => by by_contra e;exact p.2 ⟨p.1,e⟩,fun e => ⟨rs e,fun p => p.2 e⟩⟩
  rw [eq] at drop
  apply drop.trans
  apply Nat.add_le_add_right
  have lx : (A:ℝ)*(1+Real.log X.card) ≤ (b:ℝ)*a :=
    (mul_le_mul_of_nonneg_left (add_le_add_left (logCard_mono xs) 1)
      (Nat.cast_nonneg (α:=ℝ) A)).trans logs
  have dr : (d:ℝ)^2 ≤ 4*(b:ℝ)*a := by exact_mod_cast ds
  apply Nat.cast_le (α := ℝ) |>.mp
  unfold outsideCost
  push_cast
  linarith only [low,mul_le_mul_of_nonneg_left dr
    (by positivity : (0:ℝ) ≤ crown_quadratic (crown_rootRate h)),mul_le_mul_of_nonneg_left lx
    (by positivity : (0:ℝ) ≤ crown_logarithmic (crown_rootRate h))]

/-- This certificate is valid on every retained set of size at most n.
Only D has to be disjoint from F. -/
theorem force_seed (H : Caps c S B b A) (hh : 3 ≤ h)
    (small : ∀ i ∈ D, mass c S {i} ≤ 2*a) (sz : ChainRate.Sizes n a b d A)
    (size : S.card ≤ n) (hf : F.card + 2 ≤ h) (ok : ∀ i ∈ D, i ∉ F)
    (many : bill h*b*b < mass c S B) (many' : bill h*b*a < mass c S D) :
    Seed c S F h := by
  let R := abundant c S h
  have logs : (A:ℝ)*(1+Real.log S.card) ≤ (b:ℝ)*a := by
    have x : Real.log S.card ≤ Real.log n := by
      have l : range S.card ⊆ range n := range_mono size
      simpa using logCard_mono l
    exact (mul_le_mul_of_nonneg_left (add_le_add_left x 1) (Nat.cast_nonneg A)).trans sz.logs
  have large : 2*a < R.card := by
    have charge := outside (b:=b) H hh H.small sz.ba (size.trans sz.order)
      ((Nat.mul_le_mul_right _ (Nat.pow_le_pow_left size 2)).trans sz.med)
      (show b^2 ≤ 4*b*b by nlinarith) (logs.trans
        (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr sz.ab) (by positivity)))
    by_contra! few
    have rows : (∑ v ∈ R, (nbr c S B v).card) ≤ 2*a*n := by
      apply (sum_le_sum (s:=R) (fun v _ =>
        (show (nbr c S B v).card ≤ n from (card_filter_le _ _).trans size))).trans
      rw [sum_const,smul_eq_mul]
      exact Nat.mul_le_mul_right _ few
    have pay : (outsideCost h+5)*b*b ≤ bill h*b*b :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by unfold bill;omega))
    unfold R at rows
    linarith only [charge,rows,sz.width,pay,many,Nat.zero_le (b*b)]
  have K : Caps c S D d A := ⟨H.sym,sz.ap.trans sz.ad,sz.cap,H.all,
    fun i hi => (small i hi).trans (Nat.mul_le_mul_left _ sz.ad)⟩
  have tiny := outside K hh small sz.da (size.trans sz.order)
    ((Nat.mul_le_mul_right _ (Nat.pow_le_pow_left size 2)).trans sz.tiny) sz.ds logs
  by_contra no
  have rows := root_rows K no hf hh ok small rfl large
  have pay := Nat.mul_le_mul_left (4*h+Crown.cost h*(2*h+1)) sz.ds
  unfold bill at many'
  linarith only [tiny,rows,pay,many',Nat.zero_le (b*a)]

end Rainbow.Dual

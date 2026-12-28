import Rainbow.ForceB2
import Rainbow.AvoidB2

open Finset
namespace Rainbow.Loose
variable {k n r x i m t f C a b y : ℕ} {L : ℕ → ℕ}

noncomputable def tasks (r : ℕ) (L : ℕ → ℕ) (m f t : ℕ) : Finset (ℕ × ℕ) :=
  insert (t+1,dep (L 0)) (insert (1,2*r+1)
    (((range m).filter (fun i => dep (L i) ≤ r)).image (fun i => (f+i+1,2*dep (L i)+1))))

lemma tasksNE (r : ℕ) (L : ℕ → ℕ) (m f t : ℕ) : (tasks r L m f t).Nonempty :=
  ⟨_,mem_insert_self ..⟩

lemma taskPos (prof : Profile r L m f) {p : ℕ × ℕ} (h : p ∈ tasks r L m f t) :
    1 ≤ p.1 ∧ 1 ≤ p.2 := by
  rcases mem_insert.mp h with rfl|h
  · exact ⟨Nat.succ_pos _,le_trans (by decide : 1 ≤ 2) (depthTop prof).1⟩
  rcases mem_insert.mp h with rfl|h
  · exact ⟨le_rfl,Nat.succ_pos _⟩
  obtain ⟨_,_,rfl⟩ := mem_image.mp h
  exact ⟨Nat.succ_pos _,Nat.succ_pos _⟩

theorem fits_iff :
    Fits r L m f t k x C ↔ ∀ p ∈ tasks r L m f t, C*p.1*x^p.2 ≤ k := by
  simp only [tasks,forall_mem_insert,forall_mem_image,mem_filter,mem_range,and_imp,mul_one,Fits]

lemma dilate (xp : 1 ≤ x) (ap : 1 ≤ a) (cp : 1 ≤ C)
    (h : 1*b*(8*C*x)^a ≤ 4*k) : C*b*(x+1)^a ≤ k := by
  have weak : 4*C ≤ (4*C)^a := by
    simpa only [pow_one] using Nat.pow_le_pow_right (show 1 ≤ 4*C by omega) ap
  have z := Nat.pow_le_pow_left (show (4*C)*(x+1) ≤ 8*C*x by
    linarith only [Nat.le_mul_of_pos_right C xp]) a
  rw [mul_pow] at z
  have l := Nat.mul_le_mul_left b ((Nat.mul_le_mul_right _ weak).trans z)
  linarith only [l,h]

lemma breakPoint (prof : Profile r L m f) (cp : 1 ≤ C) (v : C*(t+1) ≤ k)
    (u : C*(m+f) ≤ k) :
    ∃ x : ℕ, 1 ≤ x ∧ Fits r L m f t k x C ∧ ¬Fits r L m f t (4*k) (8*C*x) 1 := by
  classical
  have small : Fits r L m f t k 1 C := by
    simp only [Fits,one_pow,mul_one]
    exact ⟨v,(Nat.le_mul_of_pos_right _ (Nat.succ_pos t)).trans v,
      fun _ h _ => (Nat.mul_le_mul_left C (by omega)).trans u⟩
  have ex : ∃ i, ¬Fits r L m f t k (i+1) C := by
    refine ⟨k,fun ok => ?_⟩
    have z := (Nat.le_self_pow (Nat.succ_ne_zero (2*r)) (k+1)).trans
      ((Nat.le_mul_of_pos_left _ cp).trans ok.2.1)
    omega
  let x := Nat.find ex
  have high : ¬Fits r L m f t k (x+1) C := Nat.find_spec ex
  have xp : 1 ≤ x := by
    by_contra! z
    rw [show x=0 by omega] at high
    exact high small
  have low := Nat.find_min ex (m:=x-1) (show x-1 < x by omega)
  rw [Nat.sub_add_cancel xp] at low
  refine ⟨x,xp,not_not.mp low,fun h => high (fits_iff.mpr ?_)⟩
  intro p hp
  exact dilate xp (taskPos prof hp).2 cp (fits_iff.mp h p hp)

lemma capScale (hr : 2 ≤ r) (xp : 1 ≤ x) (cp : 1 ≤ C)
    (large : (8*C)^(3*(r+1)) ≤ k) (fit : C*x^(2*r+1) ≤ k) :
    (8*C*x)^(r+1) ≤ k := by
  have small := (Nat.le_mul_of_pos_left _ cp).trans fit
  have a := Nat.pow_le_pow_right xp (show 3*(r+1) ≤ (2*r+1)*2 by omega)
  rw [pow_mul x (2*r+1)] at a
  apply le_of_pow_le_pow_left₀ (by decide : (3:ℕ) ≠ 0) (Nat.zero_le _)
  rw [← pow_mul,mul_comm (r+1) 3,mul_pow,pow_succ' k 2]
  exact Nat.mul_le_mul large (a.trans (Nat.pow_le_pow_left small 2))

noncomputable def upperFactor (r C : ℕ) := (8*(r+1)+12)*(8*C)

theorem window (prof : Profile r L m f) (money : unit r ≤ C)
    (large : (8*C)^(3*(r+1)) ≤ k) (v : C*(t+1) ≤ k) (u : C*(m+f) ≤ k) :
    let g := G L m k t f
    IsLeast {N | Works L m k t f N} g ∧
    ∃ x : ℕ, 1 ≤ x ∧ Fits r L m f t k x C ∧ ¬Fits r L m f t (4*k) (8*C*x) 1 ∧
      20*k*x < g ∧ g ≤ upperFactor r C*k*x := by
  have cp := (funds _).2.2.2.trans money
  obtain ⟨x,xp,fit,high⟩ := breakPoint prof cp v u
  have small := capScale prof.1 xp cp large fit.2.1
  have stop := block prof (show 0 < 8*C*x by positivity) small high
  have least : IsLeast {N | Works L m k t f N} (G L m k t f) :=
    ⟨Nat.sInf_mem ⟨_,stop⟩,fun _ h => Nat.sInf_le h⟩
  refine ⟨least,x,xp,fit,high,?_,(least.2 stop).trans_eq (by unfold upperFactor;ring)⟩
  obtain ⟨e,s,_,all⟩ := common prof.1 xp money fit.2.1
    (Nat.le_mul_of_pos_right (20*k) xp)
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right k (by unfold Packing.space;omega)))
  apply lt_of_not_ge
  intro no
  obtain ⟨c,mt,S,F,del,col,h⟩ := least.1 _ no e s
  exact h (all c mt r le_rfl L m f t prof fit S F del col)

noncomputable def rootAt (d s k : ℕ) : ℝ := ((k:ℝ)/s)^((d:ℝ)⁻¹)
noncomputable def size (r : ℕ) (L : ℕ → ℕ) (m f t k : ℕ) : ℝ :=
  (k:ℝ)*(tasks r L m f t).inf' (tasksNE r L m f t) (fun p => rootAt p.2 p.1 k)

lemma below (pd : 1 ≤ a) (sp : 1 ≤ b) (h : b*x^a ≤ k) :
    (x:ℝ) ≤ rootAt a b k := by
  have ps : 0 < (b:ℝ) := by exact_mod_cast sp
  have z : (x:ℝ)^a ≤ (k:ℝ)/b := by
    apply (le_div_iff₀ ps).mpr
    rw [mul_comm];exact_mod_cast h
  have l := Real.rpow_le_rpow (by positivity) z (by positivity : 0 ≤ (a:ℝ)⁻¹)
  rwa [Real.pow_rpow_inv_natCast (by positivity) (by omega)] at l

lemma above (pd : 1 ≤ a) (sp : 1 ≤ b) (h : k ≤ b*x^a) :
    rootAt a b k ≤ (x:ℝ) := by
  have ps : 0 < (b:ℝ) := by exact_mod_cast sp
  have z : (k:ℝ)/b ≤ (x:ℝ)^a := by
    apply (div_le_iff₀ ps).mpr
    rw [mul_comm];exact_mod_cast h
  have l := Real.rpow_le_rpow (by positivity) z (by positivity : 0 ≤ (a:ℝ)⁻¹)
  rwa [Real.pow_rpow_inv_natCast (by positivity) (by omega)] at l

lemma readSize (prof : Profile r L m f) (cp : 1 ≤ C)
    (fit : Fits r L m f t k x C) (high : ¬Fits r L m f t (4*k) y 1) :
    (k:ℝ)*x ≤ size r L m f t k ∧ size r L m f t k ≤ (k:ℝ)*y := by
  unfold size
  constructor
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply le_inf'
    intro p h
    obtain ⟨a,b⟩ := taskPos prof h
    exact below b a ((Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ cp)).trans
      (fits_iff.mp fit p h))
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [fits_iff] at high
  push_neg at high
  obtain ⟨p,h,w⟩ := high
  obtain ⟨a,b⟩ := taskPos prof h
  rw [one_mul] at w
  exact (inf'_le _ h).trans (above b a (by omega))

theorem mixedLaw (prof : Profile r L m f) (money : unit r ≤ C)
    (large : (8*C)^(3*(r+1)) ≤ k) (v : C*(t+1) ≤ k) (u : C*(m+f) ≤ k) :
    let g := G L m k t f
    IsLeast {N | Works L m k t f N} g ∧
      size r L m f t k < (8*(C:ℝ))*g ∧ (g:ℝ) ≤ (upperFactor r C:ℝ)*size r L m f t k := by
  obtain ⟨least,x,_,fit,high,lo,hi⟩ := window prof money large v u
  have cp := (funds _).2.2.2.trans money
  obtain ⟨a,b⟩ := readSize prof cp fit high
  refine ⟨least,b.trans_lt ?_,?_⟩
  · have z : k*(8*C*x) < 8*C*G L m k t f := by
      have w : k*x < G L m k t f := by linarith only [lo,Nat.zero_le (k*x)]
      simpa only [mul_assoc,mul_left_comm,mul_comm] using
        Nat.mul_lt_mul_of_pos_left w (show 0 < 8*C by omega)
    exact_mod_cast z
  have h : G L m k t f ≤ upperFactor r C*(k*x) := hi.trans_eq (by ring)
  exact (by exact_mod_cast h : (G L m k t f:ℝ) ≤ (upperFactor r C:ℝ)*(k*(x:ℝ))).trans
    (mul_le_mul_of_nonneg_left a (by positivity))

end Rainbow.Loose

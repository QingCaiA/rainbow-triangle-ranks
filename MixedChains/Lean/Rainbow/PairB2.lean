import Rainbow.ScaleB2

open Finset
namespace Rainbow.Loose
variable {l m f t r k C x a b s : ℕ} {L : ℕ → ℕ}

noncomputable def rank (L : ℕ → ℕ) (m f : ℕ) :=
  if f = 0 then max (L 0/2) (if 2 ≤ m then dep (L 1) else 0) else dep (L 0)

theorem ranked (mp : 1 ≤ m) (lens : ∀ i < m, 3 ≤ L i)
    (order : ∀ i j, i ≤ j → j < m → L j ≤ L i)
    (scope : 4 ≤ L 0 ∨ 2 ≤ m+f) : Profile (rank L m f) L m f := by
  have a := lens 0 mp
  refine ⟨?_,mp,lens,order,?_,?_⟩
  · unfold rank dep
    by_cases two : 2 ≤ m
    · have := lens 1 two
      rw [if_pos two]
      split <;> omega
    rw [if_neg two];split <;> omega
  · intro i hi
    have h := order 0 i (Nat.zero_le i) hi
    have h' : 1 ≤ i → 2 ≤ m ∧ L i ≤ L 1 := fun g => ⟨by omega,order 1 i g hi⟩
    unfold rank dep
    split_ifs <;> omega
  unfold rank dep
  by_cases hz : f = 0
  · rw [if_pos hz]
    by_cases two : 2 ≤ m
    · rw [if_pos two]
      by_cases small : (L 1+1)/2 ≤ L 0/2
      · exact .inl (by omega)
      exact .inr ⟨1,two,by omega,by omega⟩
    rw [if_neg two];exact .inl (by omega)
  rw [if_neg hz]
  exact .inr ⟨0,mp,rfl,by omega⟩

noncomputable def stage (l s : ℕ) := if s=1 then l/2 else dep l
noncomputable def capacity (l s : ℕ) := 2*stage l s+1

lemma repeated (mp : 1 ≤ m) (len : 3 ≤ l) (scope : 4 ≤ l ∨ 2 ≤ m+f) :
    Profile (stage l (m+f)) (fun _ => l) m f := by
  have h : rank (fun _ => l) m f = stage l (m+f) := by
    simp only [rank,stage,dep]
    split_ifs <;> omega
  rw [← h]
  exact ranked mp (fun _ _ => len) (fun _ _ _ _ => le_rfl) scope

theorem flatFits (mp : 1 ≤ m) :
    Fits (stage l (m+f)) (fun _ => l) m f t k x C ↔
    C*(t+1)*x^dep l ≤ k ∧ C*(m+f)*x^capacity l (m+f) ≤ k := by
  unfold Fits capacity
  constructor
  · rintro ⟨v,p,u⟩
    refine ⟨v,?_⟩
    by_cases single : m+f=1
    · rw [single,mul_one]
      rw [single] at p
      exact p
    have h := u (m-1) (by omega) (by unfold stage;rw [if_neg single])
    rw [show f+(m-1)+1=m+f by omega] at h
    simpa only [stage,if_neg single] using h
  rintro ⟨v,u⟩
  refine ⟨v,(Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (by omega))).trans u,?_⟩
  intro i hi h
  change dep l ≤ stage l (m+f) at h
  change C*(f+i+1)*x^(2*dep l+1) ≤ k
  have eq : dep l = stage l (m+f) := by unfold stage dep at *;split_ifs at * <;> omega
  rw [eq]
  exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))).trans u

noncomputable def value (l s k t : ℕ) :=
  (k:ℝ)*min (rootAt (capacity l s) s k) (rootAt (dep l) (t+1) k)

theorem pairLaw (mp : 1 ≤ m) (len : 3 ≤ l) (scope : 4 ≤ l ∨ 2 ≤ m+f)
    (money : unit (stage l (m+f)) ≤ C)
    (large : (8*C)^(3*(stage l (m+f)+1)) ≤ k) (v : C*(t+1) ≤ k) (u : C*(m+f) ≤ k) :
    let g := G (fun _ => l) m k t f
    IsLeast {N | Works (fun _ => l) m k t f N} g ∧
      value l (m+f) k t < (8*(C:ℝ))*g ∧
      (g:ℝ) ≤ (upperFactor (stage l (m+f)) C:ℝ)*value l (m+f) k t := by
  have prof := repeated mp len scope
  obtain ⟨least,x,_,fit,high,lo,hi⟩ := window prof money large v u
  have cp := (funds _).2.2.2.trans money
  have dp : 1 ≤ dep l := by unfold dep;omega
  have ap : 1 ≤ capacity l (m+f) := Nat.succ_pos _
  have sp : 1 ≤ m+f := by omega
  have a : (k:ℝ)*x ≤ value l (m+f) k t := by
    obtain ⟨p,q⟩ := (flatFits mp).mp fit
    unfold value
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact le_min (below ap sp ((Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ cp)).trans q))
      (below dp (Nat.succ_pos _) ((Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ cp)).trans p))
  have b : value l (m+f) k t ≤ (k:ℝ)*(↑(8*C*x) : ℝ) := by
    rw [flatFits mp,one_mul,one_mul] at high
    unfold value
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    by_cases low : (t+1)*(8*C*x)^dep l ≤ 4*k
    · have h := mt (And.intro low) high
      exact min_le_of_left_le (above ap sp (by omega))
    exact min_le_of_right_le (above dp (Nat.succ_pos _) (by omega))
  refine ⟨least,b.trans_lt ?_,?_⟩
  · have z : k*(8*C*x) < 8*C*G (fun _ => l) m k t f := by
      have w : k*x < G (fun _ => l) m k t f := by linarith only [lo,Nat.zero_le (k*x)]
      rw [mul_left_comm k]
      exact Nat.mul_lt_mul_of_pos_left w (by omega)
    exact_mod_cast z
  let bnd := upperFactor (stage l (m+f)) C
  have h : G (fun _ => l) m k t f ≤ bnd*(k*x) := hi.trans_eq (by unfold bnd;ring)
  exact (by exact_mod_cast h : (G (fun _ => l) m k t f:ℝ) ≤ (bnd:ℝ)*(k*(x:ℝ))).trans
    (mul_le_mul_of_nonneg_left a (by positivity))

theorem even (r s : ℕ) : dep (2*r) = r ∧ capacity (2*r) s = 2*r+1 := by
  unfold dep capacity stage
  unfold dep
  split <;> omega

theorem odd (r s : ℕ) : dep (2*r+1) = r+1 ∧
    capacity (2*r+1) s = if s=1 then 2*r+1 else 2*r+3 := by
  unfold dep capacity stage
  unfold dep
  split <;> omega

lemma rootPow (pd : 1 ≤ a) (s k : ℕ) :
    rootAt a s k ^ a = (k:ℝ)/s :=
  Real.rpow_inv_natCast_pow (by positivity) (by omega)

theorem phase (pr : 1 ≤ b) (rd : b ≤ a) (pk : 1 ≤ k) (ps : 1 ≤ s) :
    rootAt a s k ≤ rootAt b (t+1) k ↔ (t+1)^a ≤ s^b*k^(a-b) := by
  have pd : 1 ≤ a := by omega
  have kp : (0:ℝ) < k := by exact_mod_cast pk
  have sp : (0:ℝ) < s := by exact_mod_cast ps
  have bp : (0:ℝ) < (↑(t+1) : ℝ) := by positivity
  have l : 0 ≤ rootAt a s k := by unfold rootAt;positivity
  have u : 0 ≤ rootAt b (t+1) k := by unfold rootAt;positivity
  rw [← pow_le_pow_iff_left₀ l u (by positivity : a*b ≠ 0),pow_mul,rootPow pd,
    mul_comm a b,pow_mul,rootPow pr,div_pow,div_pow,
    div_le_div_iff₀ (pow_pos sp b) (pow_pos bp a)]
  have e : (k:ℝ)^a * s^b = k^b * ((s:ℝ)^b*k^(a-b)) := by
    calc
      _ = ((k:ℝ)^b * k^(a-b)) * s^b := by rw [← pow_add,Nat.add_sub_of_le rd]
      _ = _ := by ring
  rw [e]
  constructor
  · intro h
    exact_mod_cast (le_of_mul_le_mul_left h (pow_pos kp b))
  intro h
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast h) (pow_nonneg kp.le b)

end Rainbow.Loose

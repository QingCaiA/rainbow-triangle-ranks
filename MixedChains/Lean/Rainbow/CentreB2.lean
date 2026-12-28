import Rainbow.ModelB2

/- Adapted from Trim.flexible and DeepUpper.atPeak. Keep one edge. -/
open Finset
namespace Rainbow.Loose
open Cascade Nested Long ChainRate Cuts Packing
variable {k n r m z x : ℕ} {Y : Finset (Fin n)} {c : Fin n → Fin n → Fin k}
  {j : Fin k} {p q : Fin n → Fin k} {a : Fin n → ℕ} {w : ℕ → ℕ}

set_option maxHeartbeats 1000000 in
theorem centre (h : Bands c univ Y w (w z) a j q p)
    (mono : Monotone w) (hr : 2 ≤ r) (all : ∀ y ∈ Y, a y < w (z+(r-2))) (hm : 2*r ≤ m+1) :
    ∀ T P, Row c m T P → j ∈ P := by
  rintro T P ⟨f,_,hf,col,rain⟩
  have mem (a : ℕ) (u : a ≤ 2*m) : a ∈ range (2*m+1) := mem_range.mpr (by omega)
  have diff {a b d e : ℕ} (aa : a ≤ 2*m) (bb : b ≤ 2*m) (dd : d ≤ 2*m) (ee : e ≤ 2*m)
      (ab : loose m a b) (de : loose m d e) (ne : (a≠d ∨ b≠e) ∧ (a≠e ∨ b≠d)) :
      c (f a) (f b) ≠ c (f d) (f e) := by
    intro eq
    rcases rain _ (mem _ aa) _ (mem _ bb) ab _ (mem _ dd) _ (mem _ ee) de eq with r|r <;> omega
  have tri (i a b d : ℕ) (hi : i < m) (ha : 2*i ≤ a ∧ a ≤ 2*i+2)
      (hb : 2*i ≤ b ∧ b ≤ 2*i+2) (hd : 2*i ≤ d ∧ d ≤ 2*i+2)
      (ne : a≠b ∧ a≠d ∧ b≠d) : Blade c univ (f a) (f b,f d) := by
    have ab : loose m a b := ⟨ne.1,i,by omega,ha.1,ha.2,hb⟩
    have ad : loose m a d := ⟨ne.2.1,i,by omega,ha.1,ha.2,hd⟩
    have bd : loose m b d := ⟨ne.2.2,i,by omega,hb.1,hb.2,hd⟩
    refine ⟨mem_univ _,mem_univ _,fun e => ne.1 (hf (mem _ (by omega)) (mem _ (by omega)) e),
      fun e => ne.2.1 (hf (mem _ (by omega)) (mem _ (by omega)) e),
      fun e => ne.2.2 (hf (mem _ (by omega)) (mem _ (by omega)) e),?_,?_,?_⟩
    · exact diff (by omega) (by omega) (by omega) (by omega) ab ad (by omega)
    · exact diff (by omega) (by omega) (by omega) (by omega) ab bd (by omega)
    · exact diff (by omega) (by omega) (by omega) (by omega) ad bd (by omega)
  have joint (i : ℕ) (lo : 1 ≤ i) (hi : i < m) : f (2*i) ∈ Y := by
    by_contra out
    have left := h.out _ (mem_univ _) out _ _
      (tri (i-1) (2*i) (2*i-2) (2*i-1) (by omega) (by omega) (by omega) (by omega) (by omega))
    have right := h.out _ (mem_univ _) out _ _
      (tri i (2*i) (2*i+1) (2*i+2) (by omega) (by omega) (by omega) (by omega) (by omega))
    have dis (b d : ℕ) (hb : 2*i-2 ≤ b ∧ b < 2*i) (hd : 2*i < d ∧ d ≤ 2*i+2) :
        c (f (2*i)) (f b) ≠ c (f (2*i)) (f d) :=
      diff (by omega) (by omega) (by omega) (by omega)
        ⟨by omega,i-1,by omega,by omega,by omega,by omega,by omega⟩
        ⟨by omega,i,by omega,by omega,by omega,by omega,by omega⟩ (by omega)
    rcases left with l|l <;> rcases right with r|r <;>
      exact dis _ _ (by omega) (by omega) (l.trans r.symm)

  have edge (i : ℕ) (lo : 1 ≤ i) (hi : i+1 < m) :
      Live w (w z) a j q (f (2*i)) (f (2*(i+1))) (c (f (2*i)) (f (2*(i+1)))) :=
    h.hub _ (joint i lo (by omega)) _ (joint (i+1) (by omega) (by omega)) _
      (tri i (2*i) (2*(i+1)) (2*i+1) (by omega) (by omega) (by omega) (by omega) (by omega))
  have neq (i : ℕ) (lo : 1 ≤ i) (hi : i+2 < m) :
      c (f (2*i)) (f (2*(i+1))) ≠ c (f (2*(i+1))) (f (2*(i+1+1))) :=
    diff (by omega) (by omega) (by omega) (by omega)
      ⟨by omega,i,by omega,by omega,by omega,by omega,by omega⟩
      ⟨by omega,i+1,by omega,by omega,by omega,by omega,by omega⟩ (by omega)
  have trim (b : ℕ) (hb : b+2 ≤ r) (i : ℕ) (lo : b+1 ≤ i) (hi : i+b < m) :
      a (f (2*i)) < w (z+(r-2)-b) := by
    induction b generalizing i with
    | zero => exact all _ (joint i lo (by omega))
    | succ b ih =>
      let d := z+(r-2)-(b+1)
      have l := ih (by omega) (i-1) (by omega) (by omega)
      have t := ih (by omega) (i+1) (by omega) (by omega)
      rw [show z+(r-2)-b=d+1 by unfold d;omega] at l t
      have e := edge (i-1) (by omega) (by omega)
      have ne := neq (i-1) (by omega) (by omega)
      rw [show i-1+1=i by omega] at e ne
      by_contra! high
      have ld : z ≤ d := by unfold d;omega
      exact ne ((e.flip.charge mono ld high l).trans
        ((edge i (by omega) (by omega)).charge mono ld high t).symm)
  have central (i) (lo : r-1 ≤ i) (hi : i ≤ r) : a (f (2*i)) < w z := by
    rw [show z=z+(r-2)-(r-2) by omega]
    exact trim (r-2) (by omega) i (by omega) (by omega)
  have lock := (edge (r-1) (by omega) (by omega)).locked
    (central _ le_rfl (by omega)) (central _ (by omega) (by omega))
  rw [← lock]
  exact col _ _ ⟨by omega,r-1,by omega,by omega,by omega,by omega,by omega⟩

theorem centrePeak (hr : 2 ≤ r) (xp : 1 ≤ x) (fit : x^r ≤ k)
    (hn : (8*r+12)*k*x ≤ n) (e : Money k) (sum : (∑ i, e i) = n.choose 2)
    (j : Fin k) (pay : 4*k^2 ≤ e j*x^(2*r-1)) :
    ∃ c : Fin n → Fin n → Fin k, Matches e c ∧
      ∀ m, 2*r ≤ m+1 → ∀ T P, Row c m T P → j ∈ P := by
  let s := k/x^r+1
  let M := k*x
  let N := 8*M
  let w := fun i : ℕ => s*x^(i+1)
  let h := r-2
  let W := fun i : ℕ => if i ≤ s then i else w (i-(s+1))
  have pr : 0 < x^r := by positivity
  have hk := pr.trans_le fit
  have sp : 0 < s := Nat.succ_pos _
  have km : k ≤ M := Nat.le_mul_of_pos_right k xp
  have a : k ≤ s*x^r := by
    unfold s
    rw [Nat.succ_mul]
    exact (show k < k/x^r*x^r+x^r from Nat.lt_div_mul_add pr).le
  have b : s*x^r ≤ 2*k := by unfold s;rw [Nat.succ_mul];have := Nat.div_mul_le_self k (x^r);omega
  have pos (i) : 0 < w i := by unfold w;positivity
  have mono : Monotone w := fun _ _ z => Nat.mul_le_mul_left _ (Nat.pow_le_pow_right xp (by omega))
  have sv : s ≤ w 0 := by simpa [w] using Nat.le_mul_of_pos_right s xp
  have read (i) : W (s+1+i) = w i := by simp [W,show ¬s+1+i ≤ s by omega]
  have mid : W (s+1) = w 0 := read 0
  have gap (i) : W i ≤ s ∨ w 0 ≤ W i := by
    unfold W
    split
    · exact .inl (by assumption)
    exact .inr (mono (Nat.zero_le _))
  have mw : Monotone W := by
    intro i j ij
    unfold W
    split_ifs with a b
    · exact ij
    · exact a.trans (sv.trans (mono (Nat.zero_le _)))
    · omega
    exact mono (by omega)
  have eq : w h*x = s*x^r := by
    unfold w
    rw [mul_assoc,← pow_succ,show h+1+1=r by unfold h;omega]
  have room : w h ≤ 2*k := (Nat.le_mul_of_pos_right _ xp).trans (eq.le.trans b)
  have size : w h + (N+h*N+2*M) ≤ n := by
    change (8*r+12)*k*x ≤ n at hn
    unfold N M h
    unfold h at room
    unfold M at km
    linarith only [Nat.mul_le_mul_right (8*(k*x)) (Nat.sub_le r 2),hn,room,km,
      Nat.zero_le (k*x)]
  let y := n-(w h+h*N+2*M)
  have ny : N ≤ y := by unfold y;omega
  have len : n = w h+(y+h*N+2*M) := by unfold y;omega
  have big : k*k ≤ y*w h := by
    have my : k*x ≤ y := by unfold N M at *;omega
    linarith only [Nat.mul_le_mul_right (w h) my,Nat.mul_le_mul_left k (a.trans_eq eq.symm)]
  have ratio (i) : k*w (i+1) ≤ N*w i := by
    have e : w (i+1) = x*w i := by unfold w;rw [pow_succ];ring
    rw [e,← mul_assoc]
    exact Nat.mul_le_mul_right _ (show k*x ≤ 8*(k*x) by omega)
  have lock : toll (w 0) s ≤ e j := by
    have le : toll (w 0) s ≤ s^2*x := by
      unfold toll
      have e : w 0 = s*x := by simp [w]
      linarith only [twice s,Nat.zero_le s,congrArg (s*·) (Nat.sub_add_cancel sv),
        congrArg (s*·) e,Nat.zero_le (s*s)]
    apply le_of_mul_le_mul_right _ (show 0 < x^(2*r-1) by positivity)
    apply (Nat.mul_le_mul_right _ le).trans
    apply le_trans _ pay
    rw [mul_assoc,← pow_succ',show 2*r-1+1=r*2 by omega,pow_mul,← mul_pow]
    simpa [mul_pow] using Nat.pow_le_pow_left b 2
  have bn : 4*k ≤ N := by unfold N;omega
  have start : k*w 0 ≤ M*s := by simp [w,M];exact le_of_eq (by ring)
  obtain ⟨f,l,plan,paid⟩ := exchangeBank (W:=W) hk km ny bn ny sp sv start pos mono ratio big
    (fun i hi => ⟨i,by simp [W,hi]⟩) (fun i => ⟨_,(read i).symm⟩) e sum len j lock
  obtain ⟨_,c,Y,a,p,q,sc,count,band,all,_⟩ := build j sv gap plan
    (univ : Finset (Fin n)) (by simpa using len)
  refine ⟨c,⟨sc,fun i => by rw [count,paid]⟩,?_⟩
  intro m hm
  rw [← mid] at band
  apply centre band mw hr _ hm
  rw [read]
  exact all

end Rainbow.Loose

import Rainbow.DrawEight
import Rainbow.ForceSeed
import Rainbow.Quotas
import Rainbow.Combine
import Rainbow.BatchB2

open Finset Filter
namespace Rainbow.Dual
open Crown.Eight ChainRate Damage
variable {k n N a b d s m h : ℕ}

private theorem balance {x y u : ℕ} (sz : ChainRate.Sizes N a b d (N^2/k+1))
    (lim : n ≤ N) (ex : a ≤ x)
    (lower : 2*(k/4*x) ≤ y)
    (drop : y ≤ u + 2*s*n + 2*s*b)
    (save : (bill h + 10*s)*b < k/4) :
    bill h*b*x < u := by
  have pos := sz.ap.trans ex
  have nx : n ≤ 4*b*x := (lim.trans sz.order).trans
    (sz.cap.trans (sz.ds.trans (Nat.mul_le_mul_left _ ex)))
  have bx : b ≤ b*x := Nat.le_mul_of_pos_right _ pos
  linarith only [lower,drop,Nat.mul_lt_mul_of_pos_right save pos,
    Nat.mul_le_mul_left s nx,Nat.mul_le_mul_left s bx,Nat.zero_le (k/4*x)]

/-- One histogram for every retained set and every excluded palette of the
specified size. N is the reference order for the estimates. -/
theorem stock_at (sz : ChainRate.Sizes N a b d (N^2/k+1))
    (hk : 1 ≤ k) (lo : 2*k ≤ n) (lim : n ≤ N) (bk : b ≤ k)
    (save : (bill (s+10) + 10*s)*b < k/4) :
    Overlay.Stock graph k n s s := by
  obtain ⟨w,B,D,ws,all,med,tiny,mb,mt⟩ := distribute_two k n a b sz.ab hk lo bk
  refine ⟨w,ws,?_⟩
  intro c hc U F hu hf
  let A := N^2/k+1
  let S := (univ : Finset (Fin n)) \ U
  have sub : S ⊆ univ := sdiff_subset
  have wide : S.card ≤ N := le_trans (by simpa using card_le_card sub : S.card ≤ n) lim
  have H : Caps c univ B b A :=
    ⟨hc.1,sz.ap.trans sz.ab,sz.cap',fun i => (hc.2 i).le.trans
      (Nat.mul_le_mul_left _ ((all i).trans
        (Nat.add_le_add_right (Nat.div_le_div_right (Nat.pow_le_pow_left lim 2)) 1))),
      fun i hi => (hc.2 i).le.trans (Nat.mul_le_mul_left _ (med _ hi))⟩
  have small (i) (hi : i ∈ D) : mass c univ {i} ≤ 2*a :=
    (hc.2 i).le.trans (Nat.mul_le_mul_left _ (tiny _ hi))
  have K : Caps c univ D b A :=
    ⟨H.sym,H.pos,H.sq,H.all,fun i hi => (small i hi).trans (Nat.mul_le_mul_left _ sz.ab)⟩
  have total (I : Finset (Fin k)) : mass c univ I = 2*∑ i ∈ I, w i := by
    rw [mass_sum,mul_sum]
    exact sum_congr rfl fun i _ => hc.2 i
  have pay (I : Finset (Fin k)) (cap : Caps c univ I b A) :
      mass c univ I ≤ mass c S (I \ F) + 2*s*n + 2*s*b := by
    have drop := remove_loss cap _ Subset.rfl U F
    rw [card_univ,Fintype.card_fin] at drop
    exact drop.trans (Nat.add_le_add (Nat.add_le_add_left
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hu)) _)
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hf)))
  apply draw H.sym (h:=s+10) _ (by omega)
  apply force_seed (H.sub sub (show B \ F ⊆ B from sdiff_subset)) (by omega)
    (D:=D \ F) (fun i hi => (mass_mono sub Subset.rfl).trans (small i (mem_sdiff.mp hi).1))
    sz wide (by omega) (fun _ hi => (mem_sdiff.mp hi).2)
  · exact balance sz lim sz.ab
      ((Nat.mul_le_mul_left 2 mb).trans_eq (total B).symm) (pay B H) save
  exact balance sz lim le_rfl (by rw [total,mt]) (pay D K) save

theorem robust_interval (s : ℕ) :
    ∃ L : ℕ, 0 < L ∧ ∀ᶠ k : ℕ in atTop, 2*k ≤ ⌊rate k/L⌋₊ ∧
      ∀ n, 2*k ≤ n → n ≤ ⌊rate k/L⌋₊ → Overlay.Stock graph k n s s := by
  obtain ⟨L,hl,par⟩ := parameters (bill (s+10)+10*s)
  refine ⟨L,hl,?_⟩
  filter_upwards [par] with k z
  obtain ⟨a,b,d,hk,hn,bk,save,sz⟩ := z
  exact ⟨hn,fun n lo lim => stock_at sz hk lo lim bk save⟩

theorem repeated_stock (m s : ℕ) :
    ∃ L : ℕ, 0 < L ∧ ∀ᶠ k : ℕ in atTop, 2*k ≤ ⌊rate k/L⌋₊ ∧
      ∀ n, 2*k ≤ n → n ≤ ⌊rate k/L⌋₊ → Overlay.Stock (many graph m) k n s s := by
  let v := Fintype.card P
  obtain ⟨L,hl,stock⟩ := robust_interval (s+(m-1)*v+(m-1)*v^2)
  refine ⟨L,hl,?_⟩
  filter_upwards [stock] with k z
  refine ⟨z.1,?_⟩
  intro n lo hi
  obtain ⟨w,ws,all⟩ := z.2 n lo hi
  refine ⟨w,ws,?_⟩
  intro c hc U F hu hf
  apply packB
  intro X Y hx hy
  exact all c hc _ _ ((card_union_le ..).trans ((Nat.add_le_add hu hx).trans
    (Nat.le_add_right ..))) ((card_union_le ..).trans ((Nat.add_le_add hf hy).trans
      (Nat.add_le_add_right (Nat.le_add_right ..) _)))

theorem repeated_top (m : ℕ) (hm : 2 ≤ m) :
    ∀ᶠ k : ℕ in atTop, ∃ N : ℕ,
      IsLeast {i | Graph.Universal univ (many graph m) k i} N ∧ (N:ℝ) ≤ 131*rate k := by
  haveI : Nontrivial (Fin m) := ⟨⟨⟨0,by omega⟩,⟨1,by omega⟩,
    fun e => (by decide : 0 ≠ (1:ℕ)) (congrArg Fin.val e)⟩⟩
  filter_upwards [(counterexample (Fin m)).2.2.2.2] with k h
  obtain ⟨N,u,small⟩ := h
  unfold Crown.repeatSet at u
  rw [univ_product_univ] at u
  exact ⟨N,u,small⟩

theorem plain (m : ℕ) (hm : 2 ≤ m) :
    ∃ L : ℕ, 0 < L ∧ ∀ᶠ k : ℕ in atTop,
      Overlay.Failure (many graph m) k ⌊rate k/L⌋₊ ∧
      ∃ N : ℕ, IsLeast {i | Graph.Universal univ (many graph m) k i} N ∧
        rate k / L < N ∧ (N:ℝ) ≤ 131*rate k := by
  obtain ⟨L,hl,st⟩ := repeated_stock m 0
  refine ⟨L,hl,?_⟩
  filter_upwards [st,repeated_top m hm,regular] with k stock top reg
  obtain ⟨N,up,cap⟩ := top
  obtain ⟨w,ws,hit⟩ := stock.2 _ stock.1 le_rfl
  have bad : Overlay.Failure (many graph m) k ⌊rate k/L⌋₊ :=
    ⟨w,ws,any_budget reg.pos w ws,fun c hc => Link.copy (hit _ hc ∅ ∅ (by simp) (by simp))⟩
  obtain ⟨M,least,low,_⟩ := Overlay.finish bad up.1
  have eq : M = N := least.unique up
  subst M
  have pos : 0 ≤ rate k := le_trans zero_le_one reg.one
  exact ⟨bad,N,up,(Nat.floor_lt (by positivity)).mp low,cap⟩

end Rainbow.Dual

import Rainbow.RateWindow
import Rainbow.BookB2

open Finset Filter
namespace Rainbow.Dual
open ChainRate Damage Crown.Eight
variable {k n r t m : ℕ} {X Y : Type*} [Fintype X] [Fintype Y]
  {G : X → X → Prop} {H : Y → Y → Prop}

/-- One fine histogram. The second guarantee works for arbitrary point and
colour sets chosen after the colouring and after the first embedding. -/
def Together (G : X → X → Prop) (H : Y → Y → Prop) (k n : ℕ) :=
  ∃ w : Fin k → ℕ, (∑ i, w i) = n.choose 2 ∧
    (∃ c : Fin n → Fin n → Fin k, Matches w c) ∧
    ∀ c : Fin n → Fin n → Fin k, Matches w c →
      Graph.Copy c univ G ∧ Overlay.Fresh c H (Fintype.card X) ((Fintype.card X)^2) ∧
      Graph.Copy c univ (Overlay.union G H)

theorem together_of_joint
    (h : Overlay.Joint G H k n 0 0 (Fintype.card X) ((Fintype.card X)^2)) :
    Together G H k n := by
  obtain ⟨w,ws,ex,hit⟩ := h
  refine ⟨w,ws,ex,?_⟩
  intro c hc
  obtain ⟨l,z⟩ := hit c hc
  have g := l ∅ ∅ (by simp) (by simp)
  refine ⟨Link.copy g,z,?_⟩
  obtain ⟨f,i,_,d,_⟩ := g
  let U := univ.image f
  let F := univ.image fun e : X × X => c (f e.1) (f e.2)
  exact Overlay.splice i (fun x => mem_image_of_mem f (mem_univ x)) d
    (z U F (card_image_le.trans (by simp)) (card_image_le.trans (by simp [sq])))
    (fun x y _ => mem_image.mpr ⟨(x,y),mem_univ _,rfl⟩)

theorem Together.bad (h : Together G H k n) : Overlay.Failure (Overlay.union G H) k n := by
  obtain ⟨w,ws,ex,hit⟩ := h
  exact ⟨w,ws,ex,fun c hc => (hit c hc).2.2⟩

theorem lower (m t : ℕ) :
    ∃ J : ℕ, 0 < J ∧ ∀ᶠ k : ℕ in atTop, ∀ r : ℕ, 1 ≤ r → r*(2*J)^2 ≤ k →
      let n := ⌊window k r / J⌋₊
      2*k ≤ n ∧ Together (many graph m) (many (Book.adj t) r) k n := by
  obtain ⟨L,lp,stock⟩ := repeated_stock m 0
  obtain ⟨D,_,strip⟩ := Bridge.of_grid (Book.bookGrid t)
  let a := Fintype.card (Fin m × P)
  let b := Fintype.card (Book.Node t)
  let J := 6*L + Bridge.cost D a b
  have jp : 0 < J := by unfold J;omega
  have tend : Tendsto (fun k : ℕ => k/2) atTop atTop := by
    apply tendsto_atTop.2
    intro u
    filter_upwards [eventually_ge_atTop (2*u)] with k h
    omega
  have logs : Tendsto (fun k : ℕ => Real.log k) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine ⟨J,jp,?_⟩
  filter_upwards [regular,tend.eventually regular,tend.eventually stock,tend.eventually strip,
    logs.eventually (eventually_ge_atTop (2*(J:ℝ))),eventually_ge_atTop ((2*J)^3)]
    with k reg small st book lg width
  intro r rp few
  let n := ⌊window k r / J⌋₊
  have kp := small.pos
  obtain ⟨lo,hi,paid⟩ := room reg jp (lg.trans reg.upper) width rp few
  have hiD := use_half (r:=r) reg small lp (show 6*L ≤ J from Nat.le_add_right ..)
  have left := st.2 n (by unfold n;omega) hiD
  obtain ⟨cap,space,cut⟩ := Bridge.pay (show Bridge.cost D a b ≤ J from Nat.le_add_left ..)
    rp (le_refl _) kp lo hi paid
  rw [one_mul] at space cut
  have nk : 2*(k/2) ≤ n := by unfold n;omega
  have wt := book n nk cap
  have right : Overlay.Stock (many (Book.adj t) r) (k/2) n a (a^2) := by
    obtain ⟨w,ws,_,hit⟩ := held wt kp (by omega) space cut
    exact ⟨w,ws,fun c hc => hit c hc r _ le_rfl⟩
  exact ⟨lo,together_of_joint (Overlay.twin kp kp (by omega) left right)⟩

theorem upper (hm : 2 ≤ m) (ht : 1 ≤ t) :
    ∀ᶠ k : ℕ in atTop, ∀ r : ℕ, 1 ≤ r → r ≤ k → ∃ N : ℕ,
      Graph.Universal univ (Bridge.sumGraph graph (Book.adj t) m r) k N ∧
      (N:ℝ) ≤ 131*window k r := by
  filter_upwards [regular,repeated_top m hm] with k reg ceiling
  intro r rp rk
  let s := Real.sqrt ((k:ℝ)^3/r)
  by_cases cut : rate k ≤ s
  · obtain ⟨M,least,cap⟩ := ceiling
    exact ⟨M,Overlay.left_tail _ least.1,by unfold window;rw [min_eq_left cut];exact cap⟩
  have two : 2 ≤ r := by
    by_contra! bad
    have one : r = 1 := by omega
    subst r
    exact cut (min_eq_left_iff.mp (one_book reg))
  have pos : 1 ≤ s := by
    apply Real.le_sqrt_of_sq_le
    rw [one_pow,one_le_div (Nat.cast_pos.mpr rp)]
    exact_mod_cast rk.trans (Nat.le_self_pow (by decide : 3 ≠ 0) k)
  refine ⟨_,Overlay.right_tail _ (many_sqrt (Book.bookCycle ht) two rk),?_⟩
  unfold window
  rw [min_eq_right (le_of_not_ge cut),Nat.cast_add,Nat.cast_one]
  change (⌈2*s⌉₊:ℝ)+1 ≤ 131*s
  linarith only [pos,Nat.ceil_lt_add_one (show 0 ≤ 2*s by linarith)]

/-- Fixed multiplicity m at least two. The number of books ranges over
a sufficiently small linear interval, with constants independent of r. -/
theorem law (m t : ℕ) (hm : 2 ≤ m) (ht : 1 ≤ t) :
    ∃ J K : ℕ, 0 < J ∧ (2*J)^2 ≤ K ∧ ∀ k ≥ K, ∀ r : ℕ, 1 ≤ r → r*(2*J)^2 ≤ k →
      let n := ⌊window k r / J⌋₊
      2*k ≤ n ∧ Together (many graph m) (many (Book.adj t) r) k n ∧
      ∃ N : ℕ, IsLeast {i | Graph.Universal univ (Bridge.sumGraph graph (Book.adj t) m r) k i} N ∧
        n < N ∧ window k r / J < N ∧ (N:ℝ) ≤ 131*window k r := by
  obtain ⟨J,jp,w⟩ := lower m t
  obtain ⟨K,base⟩ := eventually_atTop.1 (w.and (upper hm ht))
  refine ⟨J,max K ((2*J)^2),jp,le_max_right ..,?_⟩
  intro k hk r rp few
  obtain ⟨l,u⟩ := base k ((le_max_left ..).trans hk)
  obtain ⟨wide,hit⟩ := l r rp few
  obtain ⟨M,tail,cap⟩ := u r rp ((Nat.le_mul_of_pos_right _ (by positivity : 0 < (2*J)^2)).trans few)
  obtain ⟨N,least,fail,ub⟩ := Overlay.finish hit.bad tail
  refine ⟨wide,hit,N,least,fail,?_,(Nat.cast_le.mpr ub).trans cap⟩
  exact (Nat.lt_of_floor_lt fail)

end Rainbow.Dual

import Rainbow.Choice
import Rainbow.Harmonic
/- Adapt R31's two deletions to sparse exceptional edges. -/
open Finset
namespace Rainbow.Fault
section
variable {V C : Type*} {o : C} [DecidableEq V] [DecidableEq C]
  {S T R U : Finset V} {B I : Finset C} {b A : ℕ}
  {c : V → V → C} {D E : V → Finset C} {v u : V} {r : C}

def Active (B : Finset C) (E : V → Finset C) (y : V) : Prop :=
  ∃ d ∈ E y, d ∈ B

private lemma leaf (H : Caps c S B b (b^2)) (G : Guard o c S D E)
    (ht : T ⊆ S) (hv : v ∈ T) (hu : u ∈ nbr c S B v)
    (hr : r ∉ B) (alt : (c v u ∉ E u ∧ r ∉ D u) ∨ ∀ y ∈ T, Active B E y)
    {y : V} (hy : y ∈ nbr c T {r} v)
    (nr : r ∉ D y) (nd : c v u ∉ D y) (small : c u y ∉ B)
    (nf : c u y ∉ insert r (frequent D T)) (bo : o ∉ B) (good : c u y ≠ o) (live : r ≠ o) :
    y ∈ (D u \ frequent D T).biUnion (mentions D T) := by
  obtain ⟨us,vu,d⟩ := mem_nbr.mp hu
  obtain ⟨yt,vy,re⟩ := mem_nbr.mp hy
  have red := mem_singleton.mp re
  have uy : u ≠ y := fun e => hr (red ▸ (e ▸ d : c v y ∈ B))
  have a : c v u ≠ r := fun e => hr (e ▸ d)
  have f : c u y ≠ r := fun e => nf (mem_insert.mpr (.inl e))
  have g : c u y ≠ c v u := fun e => small (e.symm ▸ d)
  have bv : Blade c S y (v,u) :=
    ⟨ht hv,us,vy.symm,uy.symm,vu,by simpa only [H.sym y v,H.sym y u,red] using f.symm,
      by simpa only [H.sym y v,red] using a.symm,by simpa only [H.sym y u] using g⟩
  have iy : c u y ∈ D y := by
    have w := G.cover y (ht yt) v (ht hv) u us bv
    rw [H.sym y v, H.sym y u, red] at w
    exact (w.resolve_left nr).resolve_right nd
  rcases alt with ⟨e,h⟩|z
  · have bu : Blade c S u (v,y) :=
      ⟨ht hv,ht yt,vu.symm,uy,vy,by simpa only [H.sym u v] using g.symm,
        by simpa only [H.sym u v,red] using a,by simpa only [red] using f⟩
    have iu := G.avoid u us v (ht hv) y (ht yt) bu
      (by rw [H.sym u v];exact fun e => bo (e ▸ d)) good (by rwa [red]) (by rwa [H.sym u v])
    rw [red] at iu
    exact mem_biUnion.mpr ⟨c u y,mem_sdiff.mpr ⟨iu.resolve_right h,
      fun i => nf (mem_insert_of_mem i)⟩,mem_filter.mpr ⟨yt,iy⟩⟩
  obtain ⟨i,ie,ib⟩ := z y yt
  have w := G.common y (ht yt) v (ht hv) u us bv
    (by rwa [H.sym y v,red]) (by rwa [H.sym y u]) (fun e => bo (e ▸ d)) i ie
  rw [H.sym y v, H.sym y u, red] at w
  rcases w with rfl|rfl|rfl
  · exact (hr ib).elim
  · exact (small ib).elim
  · exact (nd (G.sub y ie)).elim

private lemma many_leaves (H : Caps c S B b (b^2)) (J : Sharp o c S b A) (G : Guard o c S D E)
    (ht : T ⊆ S) (hv : v ∈ T) (hu : u ∈ nbr c S B v)
    (ha : A ≤ b^2) (bo : o ∉ B) (big : 1000000*b < T.card)
    (star : T.card < 400*(nbr c T {r} v).card)
    (cost : T.card * (mentions D T r).card ≤ 1000000*A)
    (clean : c v u ∉ frequent D T)
    (alt : (c v u ∉ E u ∧ r ∉ D u) ∨ ∀ y ∈ T, Active B E y) :
    T.card ≤ 2000*(nbr c S ((insert r (frequent D T)).erase o) u).card := by
  let R := nbr c T {r} v
  let P := insert r (frequent D T)
  let W := (D u \ frequent D T).biUnion (mentions D T)
  have hr : r ∉ B := by
    intro h
    have k := (card_le_card (show R ⊆ nbr c S {r} v from filter_subset_filter _ ht)).trans
      (degree_bound H.sym (ht hv) (H.small _ h))
    change T.card < 400*R.card at star
    omega
  have no : r ≠ o := by
    intro e
    subst r
    have k := (J.sub ht).row v hv
    omega
  have sub : R ⊆ (((mentions D T r ∪ mentions D T (c v u)) ∪ nbr c S B u) ∪
      nbr c S (P.erase o) u) ∪ W ∪ nbr c S {o} u := by
    intro y hy
    obtain ⟨yt,_,re⟩ := mem_nbr.mp hy
    have uy : u ≠ y := by
      intro e
      subst y
      exact hr ((mem_singleton.mp re) ▸ (mem_nbr.mp hu).2.2)
    by_cases g : c u y = o
    · exact mem_union_right _ (mem_nbr.mpr ⟨ht yt,uy,mem_singleton.mpr g⟩)
    apply mem_union_left
    by_cases nr : r ∈ D y
    · exact mem_union_left _ (mem_union_left _ (mem_union_left _
        (mem_union_left _ (mem_filter.mpr ⟨yt,nr⟩))))
    by_cases nd : c v u ∈ D y
    · exact mem_union_left _ (mem_union_left _ (mem_union_left _
        (mem_union_right _ (mem_filter.mpr ⟨yt,nd⟩))))
    by_cases sm : c u y ∈ B
    · exact mem_union_left _ (mem_union_left _ (mem_union_right _
        (mem_nbr.mpr ⟨ht yt,uy,sm⟩)))
    by_cases z : c u y ∈ P
    · exact mem_union_left _ (mem_union_right _ (mem_nbr.mpr ⟨ht yt,uy,mem_erase.mpr ⟨g,z⟩⟩))
    exact mem_union_right _ (leaf H G ht hv hu hr alt hy nr nd sm z bo g no)
  have q := J.row u (mem_nbr.mp hu).1
  have a := (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_right ((card_union_le _ _).trans (Nat.add_le_add_right
    ((card_union_le _ _).trans (Nat.add_le_add_right ((card_union_le _ _).trans
      (Nat.add_le_add_right (card_union_le _ _) _)) _)) _)) _))
  have rr : 10000*(mentions D T r).card ≤ T.card := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < T.card by omega)
    nlinarith only [cost,ha,Nat.mul_le_mul big.le big.le,Nat.zero_le (b^2)]
  have ru : 10000*W.card ≤ 13*T.card := rare_union G T u
  have z := small_row H G (mem_nbr.mp hu).1
  have d := rare clean
  change T.card < 400*R.card at star
  change T.card ≤ 2000*(nbr c S (P.erase o) u).card
  omega

/-- The two inductions differ only in their allowed targets U. -/
theorem butterfly_step (H : Caps c S B b (b^2)) (J : Sharp o c S b A) (G : Guard o c S D E)
    (ht : T ⊆ S) (hu : U ⊆ S) (ha : A ≤ b^2) (bo : o ∉ B) (big : 1000000*b < T.card)
    (alt : (U ⊆ T ∧ ∀ u ∈ U, ¬ Active B E u) ∨ ∀ y ∈ T, Active B E y) :
    ∃ v ∈ T, T.card*(nbr c U B v).card ≤ 600000000*A := by
  obtain ⟨v,hv,r,star,cost,clean⟩ := listed_star H J G ht big
  let P := insert r (frequent D T)
  let M := mentions D T r
  let Z := nbr c U B v \ M
  have zs : Z ⊆ S := sdiff_subset.trans ((filter_subset _ _).trans hu)
  have hit (u : V) (hz : u ∈ Z) : T.card ≤ 2000*(nbr c S (P.erase o) u).card := by
    obtain ⟨e,w⟩ := mem_sdiff.mp hz
    obtain ⟨ut,vu,d⟩ := mem_nbr.mp e
    have us : u ∈ nbr c S B v := mem_nbr.mpr ⟨hu ut,vu,d⟩
    apply many_leaves H J G ht hv us ha bo big star cost (clean _ us)
    rcases alt with ⟨sub,no⟩|z
    · exact Or.inl ⟨fun i => no u ut ⟨_,i,d⟩,fun i => w (mem_filter.mpr ⟨sub ut,i⟩)⟩
    · exact Or.inr z
  have cp : P.card ≤ 130001 :=
    (card_insert_le ..).trans (Nat.add_le_add_right (frequent_card G T (by omega)) 1)
  have z : T.card*Z.card ≤ 2000*(130001*(2*A)) := by
    calc
      _ = ∑ _u ∈ Z, T.card := by simp [mul_comm]
      _ ≤ ∑ u ∈ Z, 2000*(nbr c S (P.erase o) u).card := sum_le_sum hit
      _ ≤ 2000*mass c S (P.erase o) := by
        rw [← mul_sum]
        exact Nat.mul_le_mul_left _ (row_sum_le Subset.rfl zs c (P.erase o))
      _ ≤ _ := Nat.mul_le_mul_left _ ((fee J P).trans
        (Nat.mul_le_mul_right _ cp))
  have num : (nbr c U B v).card ≤ Z.card + M.card := card_le_card_sdiff_add_card
  refine ⟨v,hv,(Nat.mul_le_mul_left _ num).trans ?_⟩
  rw [Nat.mul_add]
  change T.card * M.card ≤ 1000000*A at cost
  omega


end
variable {V C : Type*} {o : C} [DecidableEq V] [DecidableEq C]
  {S T R U : Finset V} {B I : Finset C} {b A : ℕ}
  {c : V → V → C} {D E : V → Finset C} {v u : V} {r : C}

private lemma log_step (x y z L : ℝ)
    (hy : 0 < y) (hxy : y+1 = x) (hL : 0 ≤ L) (hz : x*z ≤ L) :
    z ≤ L * (Real.log x - Real.log y) := by
  have hx : 0 < x := by linarith
  have he := Real.log_le_sub_one_of_pos (div_pos hy hx)
  rw [Real.log_div hy.ne' hx.ne'] at he
  have ht := mul_le_mul_of_nonneg_right he hx.le
  rw [sub_mul, sub_mul, div_mul_cancel₀ _ hx.ne', one_mul] at ht
  have h : 1 ≤ (Real.log x - Real.log y) * x := by linarith only [ht,hxy]
  apply le_of_mul_le_mul_right _ hx
  linarith only [mul_le_mul_of_nonneg_left h hL, hz]

omit [DecidableEq V] in
lemma log_sub (ht : T ⊆ S) : Real.log T.card ≤ Real.log S.card := by
  by_cases a : T.card = 0
  · rw [a,Nat.cast_zero,Real.log_zero]
    by_cases h : S.card = 0
    · simp [h]
    exact Real.log_nonneg (by exact_mod_cast (Nat.pos_of_ne_zero h))
  exact Real.log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero a))
    (Nat.cast_le.mpr (card_le_card ht))

theorem active_sum (H : Caps c S B b (b^2)) (J : Sharp o c S b A) (ha : A ≤ b^2) (bo : o ∉ B) (G : Guard o c S D E)
    (ht : T ⊆ S) (yes : ∀ y ∈ T, Active B E y) :
    (∑ y ∈ T, ((nbr c S B y).card : ℝ)) ≤
      100000000*(b:ℝ)^2 + 600000000*A*(1+Real.log T.card) := by
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    by_cases sm : T.card ≤ 1000000*b
    · have hlog : 0 ≤ Real.log T.card := by
        simpa using log_sub (empty_subset T)
      apply le_add_of_le_of_nonneg _ (by positivity)
      have total : (∑ y ∈ T, (nbr c S B y).card) ≤ 100000000*b^2 := by
        calc
          _ ≤ ∑ _y ∈ T, 100*b := sum_le_sum fun y hy => small_row H G (ht hy)
          _ = T.card*(100*b) := by simp
          _ ≤ (1000000*b)*(100*b) := Nat.mul_le_mul_right _ sm
          _ = _ := by ring
      exact_mod_cast total
    obtain ⟨v,hv,step⟩ := butterfly_step H J G ht Subset.rfl ha bo (lt_of_not_ge sm) (Or.inr yes)
    have h := ih (T.erase v) (erase_ssubset hv) ((erase_subset _ _).trans ht)
      (fun y hy => yes y (mem_erase.mp hy).2)
    have e := card_erase_add_one hv
    have p := H.pos
    have inc := log_step T.card (T.erase v).card (nbr c S B v).card (600000000*A)
      (by exact_mod_cast (show 0 < (T.erase v).card by omega))
      (by exact_mod_cast e) (by positivity) (by exact_mod_cast step)
    rw [← add_sum_erase _ _ hv]
    linarith only [h,inc]


end Rainbow.Fault

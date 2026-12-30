import Rainbow.Windmill
import Rainbow.Counts

/- Derived from R31 Guard and SmallRow. Only surviving triangles enter the
intersection argument. The exceptional colour is added after taking witnesses. -/
namespace Rainbow.Fault
open Finset

variable {V C : Type*} {c : V → V → C} {S : Finset V} {v : V}

/-- E lists the colours common to every rainbow triangle at a centre.
D also includes witnesses to avoid each non-common spoke colour. -/
structure Guard (o : C) (c : V → V → C) (S : Finset V) (D E : V → Finset C) : Prop where
  size : ∀ v, (D v).card ≤ 13
  sub : ∀ v, E v ⊆ D v
  cover : ∀ v ∈ S, ∀ u ∈ S, ∀ y ∈ S, Blade c S v (u,y) →
    c v u ∈ D v ∨ c v y ∈ D v ∨ c u y ∈ D v
  avoid : ∀ v ∈ S, ∀ u ∈ S, ∀ y ∈ S, Blade c S v (u,y) → c v u ≠ o → c v y ≠ o → c u y ≠ o → c v u ∉ E v →
    c v y ∈ D v ∨ c u y ∈ D v
  common : ∀ v ∈ S, ∀ u ∈ S, ∀ y ∈ S, Blade c S v (u,y) →
    c v u ≠ o → c v y ≠ o → c u y ≠ o → ∀ d ∈ E v, d = c v u ∨ d = c v y ∨ d = c u y

private noncomputable def ink (c : V → V → C) (v : V) (p : V × V) : Finset C := by
  classical
  exact {c v p.1, c v p.2, c p.1 p.2}

private theorem ink_three {p : V × V} (h : Blade c S v p) :
    (ink c v p).card = 3 := by
  classical
  simp [ink,h.spokes,h.first,h.second]

variable {o : C}
def Live (o : C) (c : V → V → C) (S : Finset V) (v : V) (p : V × V) :=
  Blade c S v p ∧ c v p.1 ≠ o ∧ c v p.2 ≠ o ∧ c p.1 p.2 ≠ o

def Twin (o : C) (c : V → V → C) (S : Finset V) :=
  ∃ v ∈ S, ∃ p r, Live o c S v p ∧ Live o c S v r ∧ Disjoint (marks c v p) (marks c v r)

private theorem ink_hit {p r : V × V} (bad : ¬ Twin o c S) (hv : v ∈ S)
    (hp : Live o c S v p) (hr : Live o c S v r) :
    ∃ d ∈ ink c v p, d ∈ ink c v r := by
  classical
  have nd : ¬Disjoint (marks c v p) (marks c v r) := fun t => bad ⟨v,hv,p,r,hp,hr,t⟩
  obtain ⟨z,a,b⟩ := not_disjoint_iff.mp nd
  cases z with
  | inl x =>
    refine ⟨c v x,?_,?_⟩ <;> simp [marks] at a b
    · rcases a with rfl | rfl <;> simp [ink]
    · rcases b with rfl | rfl <;> simp [ink]
  | inr d => exact ⟨d,by simpa [marks,ink] using a,by simpa [marks,ink] using b⟩

private theorem guard_at (bad : ¬ Twin o c S) (v : V) :
    ∃ D E : Finset C, D.card ≤ 12 ∧ E ⊆ D ∧
      ∀ _ : v ∈ S, ∀ p, Live o c S v p →
        (∃ d ∈ ink c v p, d ∈ D) ∧
        (∀ i ∉ E, ∃ d ∈ ink c v p, d ∈ D ∧ d ≠ i) ∧
        E ⊆ ink c v p := by
  classical
  by_cases ex : v ∈ S ∧ ∃ a, Live o c S v a
  · obtain ⟨hv,a,ha⟩ := ex
    let A := ink c v a
    let E := A.filter fun d => ∀ p, Live o c S v p → d ∈ ink c v p
    have choices (i : C) : ∃ p, Live o c S v p ∧ (i ∉ E → i ∉ ink c v p) := by
      by_cases hi : i ∈ E
      · exact ⟨a,ha,fun hn => (hn hi).elim⟩
      by_cases h : i ∈ A
      · have e : ¬ ∀ p, Live o c S v p → i ∈ ink c v p :=
          fun hit => hi (mem_filter.mpr ⟨h,hit⟩)
        push_neg at e
        obtain ⟨p,hp,no⟩ := e
        exact ⟨p,hp,fun _ => no⟩
      exact ⟨a,ha,fun _ => h⟩
    choose f hf using choices
    let R := fun i => ink c v (f i)
    let D := A ∪ A.biUnion R
    have ad : A ⊆ D := subset_union_left
    refine ⟨D,E,?_,(filter_subset _ _).trans ad,?_⟩
    · have ax : A.card = 3 := ink_three ha.1
      have h := card_biUnion_le_card_mul A R 3
        (fun i _ => (ink_three (hf i).1.1).le)
      apply (card_union_le _ _).trans
      omega
    intro _ p hp
    obtain ⟨j,hj,ja⟩ := ink_hit bad hv hp ha
    refine ⟨⟨j,hj,ad ja⟩,?_,fun i hi => (mem_filter.mp hi).2 p hp⟩
    intro i ni
    by_cases hi : i ∈ A
    · obtain ⟨d,hd,df⟩ := ink_hit bad hv hp (hf i).1
      refine ⟨d,hd,mem_union_right _ (mem_biUnion.mpr ⟨i,hi,df⟩),?_⟩
      exact fun eq => (hf i).2 ni (eq ▸ df)
    exact ⟨j,hj,ad ja,fun eq => hi (eq ▸ ja)⟩
  exact ⟨∅,∅,by simp,Subset.rfl,fun hv p hp => (ex ⟨hv,p,hp⟩).elim⟩

theorem guards (sym : ∀ x y, c x y = c y x) (bad : ¬ Twin o c S) :
    ∃ D E, Guard o c S D E := by
  classical
  choose D E h using guard_at bad
  let D' := fun v => insert o (D v)
  refine ⟨D',E,fun v => (card_insert_le ..).trans (Nat.add_le_add_right (h v).1 _),
    fun v => (h v).2.1.trans (subset_insert ..),?_,?_,?_⟩
  · intro v hv u _ y _ b
    by_cases a : c v u = o
    · exact .inl (mem_insert.mpr (.inl a))
    by_cases e : c v y = o
    · exact .inr (.inl (mem_insert.mpr (.inl e)))
    by_cases g : c u y = o
    · exact .inr (.inr (mem_insert.mpr (.inl g)))
    obtain ⟨d,hd,hD⟩ := ((h v).2.2 hv (u,y) ⟨b,a,e,g⟩).1
    simp [ink] at hd
    rcases hd with rfl | rfl | rfl <;> simp [D',hD]
  · intro v hv u _ y _ b a e g ni
    have reverse : Blade c S v (y,u) :=
      ⟨b.right,b.left,b.vr,b.vl,b.lr.symm,b.spokes.symm,
        by simpa only [sym y u] using b.second,by simpa only [sym y u] using b.first⟩
    obtain ⟨d,hd,hD,ne⟩ := ((h v).2.2 hv (y,u) ⟨reverse,e,a,by rwa [sym]⟩).2.1 _ ni
    simp [ink,sym y u,ne] at hd
    rcases hd with rfl | rfl <;> simp [D',hD]
  · intro v hv u _ y _ b a e g i hi
    simpa [ink] using ((h v).2.2 hv (u,y) ⟨b,a,e,g⟩).2.2 hi

variable [DecidableEq V] [DecidableEq C]
  {S : Finset V} {B : Finset C} {c : V → V → C} {b A : ℕ}
  {D E : V → Finset C}

/-- A bounded list of colours meeting the triangles at every centre. -/
structure Lists (c : V → V → C) (S : Finset V) (q : ℕ) (D : V → Finset C) : Prop where
  size : ∀ v, (D v).card ≤ q
  cover : ∀ v ∈ S, ∀ u ∈ S, ∀ y ∈ S, Blade c S v (u,y) →
    c v u ∈ D v ∨ c v y ∈ D v ∨ c u y ∈ D v

lemma listed_spokes (H : Caps c S B b A) {q : ℕ} (G : Lists c S q D) (hq : 12 ≤ q)
    {v : V} (hv : v ∈ S) {T : Finset V} (ht : T ⊆ S) {I : Finset C} {s : ℕ}
    (lim : ∀ x ∈ T, ∀ i ∈ I, (nbr c T {i} x).card ≤ s) (hvt : v ∈ T) (hs : b ≤ s) :
    (nbr c T I v).card ≤ 2*q*s := by
  let W := nbr c T (I \ D v) v
  let J := I ∩ D v
  have nt : nbr c T I v ⊆ W ∪ J.biUnion (fun i => nbr c T {i} v) := by
    intro x hx
    obtain ⟨a,e,d⟩ := mem_nbr.mp hx
    by_cases hd : c v x ∈ D v
    · exact mem_union_right _ (mem_biUnion.mpr
        ⟨_,mem_inter.mpr ⟨d,hd⟩,mem_nbr.mpr ⟨a,e,mem_singleton_self _⟩⟩)
    exact mem_union_left _ (mem_nbr.mpr ⟨a,e,mem_sdiff.mpr ⟨d,hd⟩⟩)
  have n0 : (nbr c T I v).card ≤ W.card + q*s := by
    apply (card_le_card nt).trans
    apply (card_union_le _ _).trans
    apply Nat.add_le_add_left
    apply (card_biUnion_le_card_mul J (fun i => nbr c T {i} v) s
      (fun i hi => lim v hvt _ (mem_inter.mp hi).1)).trans
    exact Nat.mul_le_mul_right _ ((card_le_card inter_subset_right).trans (G.size v))
  have wt : W ⊆ T := filter_subset _ _
  let Q := fun x => nbr c T {c v x} x
  let Y := fun x => W.filter (fun y => x ∈ Q y)
  have room (x) (hx : x ∈ W) :
      W.card ≤ s + s + (Y x).card + (nbr c W (D v) x).card := by
    obtain ⟨xt,vx,h⟩ := mem_nbr.mp hx
    obtain ⟨xi,xd⟩ := mem_sdiff.mp h
    let P := nbr c T {c v x} v
    have cover : W ⊆ P ∪ Q x ∪ Y x ∪ nbr c W (D v) x := by
      intro y hy
      obtain ⟨yt,vy,d⟩ := mem_nbr.mp hy
      by_cases same : c v x = c v y
      · exact mem_union_left _ (mem_union_left _ (mem_union_left _
          (mem_nbr.mpr ⟨yt,vy,mem_singleton.mpr same.symm⟩)))
      have xy : x ≠ y := fun e => same (congrArg (c v) e)
      by_cases first : c v x = c x y
      · exact mem_union_left _ (mem_union_left _ (mem_union_right _
          (mem_nbr.mpr ⟨yt,xy,mem_singleton.mpr first.symm⟩)))
      by_cases second : c v y = c x y
      · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr
          ⟨hy,mem_nbr.mpr ⟨xt,xy.symm,mem_singleton.mpr ((H.sym _ _).trans second.symm)⟩⟩))
      have hit := G.cover v hv x (ht xt) y (ht yt)
        ⟨ht xt,ht yt,vx,vy,xy,same,first,second⟩
      exact mem_union_right _ (mem_nbr.mpr
        ⟨hy,xy,(hit.resolve_left xd).resolve_left (mem_sdiff.mp d).2⟩)
    apply (card_le_card cover).trans
    apply (card_union_le _ _).trans
    apply Nat.add_le_add_right
    apply (card_union_le _ _).trans
    apply Nat.add_le_add_right
    exact (card_union_le _ _).trans (Nat.add_le_add (lim v hvt _ xi) (lim x xt _ xi))
  have col : (∑ x ∈ W, (Y x).card) ≤ W.card*s := by
    have flip : (∑ x ∈ W, (Y x).card) =
        ∑ y ∈ W, (W.filter (fun x => x ∈ Q y)).card := by
      simp only [Y,card_eq_sum_ones,sum_filter]
      rw [sum_comm]
    rw [flip]
    apply le_trans _ (sum_const_nat (s := W) (f := fun _ => s) (fun _ _ => rfl)).le
    apply sum_le_sum
    intro y hy
    apply le_trans _ (lim y (wt hy) _ (mem_sdiff.mp (mem_nbr.mp hy).2.2).1)
    exact card_le_card (fun x hx => (mem_filter.mp hx).2)
  have guard : mass c W (D v) ≤ 2*q*s^2 := by
    have h := H.sub (wt.trans ht) (show B ⊆ B from Subset.rfl)
    apply (mass_bound c W (D v) A (fun i _ => h.all i)).trans
    have ha : A ≤ s^2 := H.sq.trans (by gcongr)
    nlinarith only [Nat.mul_le_mul (G.size v) ha]
  have bound := sum_le_sum room
  rw [sum_add_distrib, sum_add_distrib, ← mass_rows] at bound
  simp only [sum_const, smul_eq_mul] at bound
  have w : W.card ≤ q*s := by
    by_contra! large
    nlinarith only [bound,col,guard,
      Nat.mul_lt_mul_of_pos_right large (by omega : 0 < W.card),
      Nat.mul_le_mul_right s large.le, Nat.mul_le_mul_right (s*W.card) hq,
      Nat.zero_le (s*W.card)]
  linarith only [n0,w]

lemma listed_row (H : Caps c S B b A) {q : ℕ} (G : Lists c S q D) (hq : 12 ≤ q)
    {v : V} (hv : v ∈ S) : (nbr c S B v).card ≤ 2*q*b :=
  listed_spokes H G hq hv Subset.rfl (fun _ hx _ hi =>
    degree_bound H.sym hx (H.small _ hi)) hv le_rfl

lemma spoke_bound (H : Caps c S B b A) (G : Guard o c S D E)
    {v : V} (hv : v ∈ S) {T : Finset V} (ht : T ⊆ S) {I : Finset C} {s : ℕ}
    (lim : ∀ x ∈ T, ∀ i ∈ I, (nbr c T {i} x).card ≤ s) (hvt : v ∈ T) (hs : b ≤ s) :
    (nbr c T I v).card ≤ 100*s := by
  have L : Lists c S 13 D := ⟨G.size,G.cover⟩
  exact (listed_spokes H L (by decide) hv ht lim hvt hs).trans (by omega)

lemma small_row (H : Caps c S B b A) (G : Guard o c S D E) {v : V} (hv : v ∈ S) :
    (nbr c S B v).card ≤ 100*b :=
  spoke_bound H G hv Subset.rfl (fun _ hx _ hi =>
    degree_bound H.sym hx (H.small _ hi)) hv le_rfl


end Rainbow.Fault

import Rainbow.Live
/- R31 frequencies with the exceptional colour separated from the ordinary cap. -/
open Finset
namespace Rainbow.Fault
section
variable {V C : Type*} {o : C} [DecidableEq C]
  {S T R U : Finset V} {B I : Finset C} {b A : ℕ}
  {c : V → V → C} {D E : V → Finset C} {v u : V} {r : C}

noncomputable def mentions (D : V → Finset C) (T : Finset V) (i : C) :=
  T.filter fun y => i ∈ D y

lemma mentions_total (G : Guard o c S D E) (T : Finset V) (I : Finset C) :
    (∑ i ∈ I, (mentions D T i).card) ≤ T.card*13 := by
  calc
    _ = ∑ y ∈ T, (I.filter fun i => i ∈ D y).card := by
      simp only [mentions, card_eq_sum_ones, sum_filter]
      rw [sum_comm]
    _ ≤ ∑ _y ∈ T, 13 := by
      apply sum_le_sum
      intro y _
      exact (card_le_card (show I.filter (fun i => i ∈ D y) ⊆ D y from
        fun _ hi => (mem_filter.mp hi).2)).trans (G.size y)
    _ = _ := by simp

noncomputable def frequent (D : V → Finset C) (T : Finset V) :=
  (T.biUnion D).filter fun i => T.card < 10000 * (mentions D T i).card

lemma rare {i : C} (h : i ∉ frequent D T) :
    10000 * (mentions D T i).card ≤ T.card := by
  by_contra! he
  apply h
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (mentions D T i).card by omega)
  exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨y,(mem_filter.mp hy).1,(mem_filter.mp hy).2⟩,he⟩

lemma frequent_card (G : Guard o c S D E) (T : Finset V) (ht : 0 < T.card) :
    (frequent D T).card ≤ 130000 := by
  let I := frequent D T
  have a : I.card*T.card ≤ T.card*130000 := by
    calc
      _ = ∑ _i ∈ I, T.card := by simp
      _ ≤ ∑ i ∈ I, 10000*(mentions D T i).card :=
        sum_le_sum (fun _ hi => le_of_lt (mem_filter.mp hi).2)
      _ ≤ 10000*(T.card*13) := by rw [← mul_sum]; exact Nat.mul_le_mul_left _ (mentions_total G T I)
      _ = _ := by ring
  rw [mul_comm T.card] at a
  exact Nat.le_of_mul_le_mul_right a ht

noncomputable def heavy (D : V → Finset C) (T : Finset V) (A : ℕ) :=
  (T.biUnion D).filter fun i => 1000000*A < T.card * (mentions D T i).card

lemma light {i : C} (h : i ∉ heavy D T A) :
    T.card * (mentions D T i).card ≤ 1000000*A := by
  by_contra! he
  apply h
  have p : 0 < (mentions D T i).card := by
    by_contra! z
    rw [Nat.eq_zero_of_le_zero z, mul_zero] at he
    omega
  obtain ⟨y,hy⟩ := card_pos.mp p
  exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨y,(mem_filter.mp hy).1,(mem_filter.mp hy).2⟩,he⟩

variable [DecidableEq V]

lemma row_sum_le (ht : T ⊆ S) (hu : U ⊆ S) (c : V → V → C) (I : Finset C) :
    (∑ x ∈ U, (nbr c T I x).card) ≤ mass c S I := by
  rw [mass_rows]
  exact le_trans (sum_le_sum fun _ _ => card_le_card (filter_subset_filter _ ht))
    (sum_le_sum_of_subset hu)

/-- Delete possible centres incident to a small edge of a frequent colour
even if its other endpoint is outside T. -/
lemma centres (H : Caps c S B b A) (G : Guard o c S D E) (ht : T ⊆ S)
    (big : 1000000*b < T.card) :
    ∃ U ⊆ T, T.card ≤ 2*U.card ∧
      ∀ x ∈ U, ∀ u ∈ nbr c S B x, c x u ∉ frequent D T := by
  let I := B ∩ frequent D T
  let U := T.filter fun x => (nbr c S I x).card = 0
  have sub : U ⊆ T := filter_subset _ _
  have pos := H.pos
  have lim : I.card ≤ 130000 := (card_le_card inter_subset_right).trans
    (frequent_card G T (by omega))
  have drop : (T \ U).card ≤ 130000 * (2*b) := by
    calc
      _ = ∑ _x ∈ T \ U, 1 := by simp
      _ ≤ ∑ x ∈ T \ U, (nbr c S I x).card := by
        apply sum_le_sum
        intro x hx
        obtain ⟨a,d⟩ := mem_sdiff.mp hx
        exact Nat.one_le_iff_ne_zero.mpr (fun e => d (mem_filter.mpr ⟨a,e⟩))
      _ ≤ mass c S I := row_sum_le Subset.rfl (sdiff_subset.trans ht) c I
      _ ≤ I.card*(2*b) := mass_bound c S I b fun i hi => H.small i (mem_inter.mp hi).1
      _ ≤ _ := Nat.mul_le_mul_right _ lim
  have h := card_sdiff_add_card_eq_card sub
  refine ⟨U,sub,by omega,?_⟩
  intro x hx u hu he
  obtain ⟨us,ne,d⟩ := mem_nbr.mp hu
  have w : u ∈ nbr c S I x := mem_nbr.mpr ⟨us,ne,mem_inter.mpr ⟨d,he⟩⟩
  exact (ne_of_gt (card_pos.mpr ⟨u,w⟩)) (mem_filter.mp hx).2


end
variable {V C : Type*} {o : C} [DecidableEq V] [DecidableEq C]
  {S T R U : Finset V} {B I : Finset C} {b A : ℕ}
  {c : V → V → C} {D E : V → Finset C} {v u : V} {r : C}

structure Sharp (o : C) (c : V → V → C) (S : Finset V) (b A : ℕ) : Prop where
  real : ∀ i ≠ o, mass c S {i} ≤ 2*A
  row : ∀ x ∈ S, (nbr c S {o} x).card ≤ b

lemma Sharp.sub (J : Sharp o c S b A) (ht : T ⊆ S) : Sharp o c T b A :=
  ⟨fun i e => (mass_mono ht Subset.rfl).trans (J.real i e),
    fun x hx => (card_le_card (filter_subset_filter _ ht)).trans (J.row x (ht hx))⟩

lemma fee (J : Sharp o c S b A) (P : Finset C) :
    mass c S (P.erase o) ≤ P.card*(2*A) :=
  (mass_bound _ _ _ _ (fun _ h => J.real _ (mem_erase.mp h).1)).trans
    (Nat.mul_le_mul_right _ (card_le_card (erase_subset ..)))

lemma listed_star (H : Caps c S B b (b^2)) (J : Sharp o c S b A) (G : Guard o c S D E) (ht : T ⊆ S)
    (big : 1000000*b < T.card) :
    ∃ v ∈ T, ∃ r, T.card < 400*(nbr c T {r} v).card ∧
      T.card * (mentions D T r).card ≤ 1000000*A ∧
      ∀ u ∈ nbr c S B v, c v u ∉ frequent D T := by
  obtain ⟨U,ut,half,clean⟩ := centres H G ht big
  let P := insert o (heavy D T A)
  let I := (U.biUnion (palette c U)) \ P
  let s := T.card / 400
  have pos := H.pos
  have low : b ≤ s := by unfold s; omega
  by_cases found : ∃ x ∈ U, ∃ i ∈ I, s < (nbr c U {i} x).card
  · obtain ⟨v,hv,r,hr,h⟩ := found
    have k : (nbr c U {r} v).card ≤ (nbr c T {r} v).card :=
      card_le_card (filter_subset_filter _ ut)
    refine ⟨v,ut hv,r,?_,light (fun k => (mem_sdiff.mp hr).2 (mem_insert_of_mem k)),clean v hv⟩
    unfold s at h
    omega
  push_neg at found
  have row (x : V) (hx : x ∈ U) : T.card ≤ 5*(nbr c T P x).card := by
    have z := spoke_bound H G (ht (ut hx)) (ut.trans ht) found hx low
    have j : U.erase x ⊆ nbr c U I x ∪ nbr c T P x := by
      intro y hy
      obtain ⟨ne,mem⟩ := mem_erase.mp hy
      by_cases p : c x y ∈ P
      · exact mem_union_right _ (mem_nbr.mpr ⟨ut mem,ne.symm,p⟩)
      exact mem_union_left _ (mem_nbr.mpr ⟨mem,ne.symm,mem_sdiff.mpr
        ⟨mem_biUnion.mpr ⟨x,hx,mem_image_of_mem _ hy⟩,p⟩⟩)
    have a := (card_le_card j).trans (card_union_le _ _)
    have b1 := card_erase_add_one hx
    unfold s at z
    omega
  have sum : U.card*T.card ≤ 5*mass c T P := by
    calc
      _ = ∑ _x ∈ U, T.card := by simp
      _ ≤ ∑ x ∈ U, 5*(nbr c T P x).card := sum_le_sum row
      _ ≤ _ := by rw [← mul_sum]; exact Nat.mul_le_mul_left _ (row_sum_le Subset.rfl ut c P)
  let Q := heavy D T A
  have f : Q.card*(1000000*A) ≤ T.card*(T.card*13) := by
    calc
      _ = ∑ _i ∈ Q, 1000000*A := by simp
      _ ≤ ∑ i ∈ Q, T.card*(mentions D T i).card :=
        sum_le_sum (fun _ hi => le_of_lt (mem_filter.mp hi).2)
      _ ≤ _ := by rw [← mul_sum]; exact Nat.mul_le_mul_left _ (mentions_total G T Q)
  have sub : pairs c T P ⊆ pairs c T {o} ∪ pairs c T (Q.erase o) := by
    rintro ⟨x,y⟩ a
    obtain ⟨i,j,k,e⟩ := mem_pairs.mp a
    by_cases r : c x y = o
    · exact mem_union_left _ (mem_pairs.mpr ⟨i,j,k,mem_singleton.mpr r⟩)
    exact mem_union_right _ (mem_pairs.mpr ⟨i,j,k,mem_erase.mpr ⟨r,(mem_insert.mp e).resolve_left r⟩⟩)
  have h : mass c T P ≤ 2*b^2 + Q.card*(2*A) :=
    (card_le_card sub).trans ((card_union_le ..).trans
      (Nat.add_le_add ((H.sub ht Subset.rfl).all _) (fee (J.sub ht) _)))
  have a : 1000000*mass c T P ≤ 28*T.card^2 := by
    nlinarith only [h,f,Nat.mul_le_mul big.le big.le,Nat.zero_le (b^2)]
  exfalso
  nlinarith only [sum,a,Nat.mul_le_mul_right T.card half,
    Nat.mul_pos (show 0 < T.card by omega) (show 0 < T.card by omega)]

/-- All rare colours on a single list together rule out few leaves. -/
lemma rare_union (G : Guard o c S D E) (T : Finset V) (u : V) :
    10000 * ((D u \ frequent D T).biUnion (mentions D T)).card ≤ 13*T.card := by
  let I := D u \ frequent D T
  calc
    _ ≤ 10000 * (∑ i ∈ I, (mentions D T i).card) := Nat.mul_le_mul_left _ card_biUnion_le
    _ = ∑ i ∈ I, 10000 * (mentions D T i).card := mul_sum ..
    _ ≤ ∑ _i ∈ I, T.card := sum_le_sum fun i hi => rare (mem_sdiff.mp hi).2
    _ = I.card*T.card := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ ((card_le_card sdiff_subset).trans (G.size u))


end Rainbow.Fault

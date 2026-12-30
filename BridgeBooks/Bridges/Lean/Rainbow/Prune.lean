import Rainbow.Screen
import Rainbow.Rank

/-!
Low centres, globally frequent small colours, and doubly marked
edges are paid for once. All other outgoing edges either pass a
chosen maximum star's crown_screen or are included in its loss term.
-/

open Finset
namespace Rainbow

variable {V C : Type*} [DecidableEq V] [DecidableEq C]
variable {c : V → V → C} {S : Finset V} {B : Finset C}
variable {D : V → Finset C} {b A q : ℕ}

private lemma old_double_cost {n m e : ℕ} {a : ℕ} (hb : 1 ≤ b) (ns : n^2*a ≤ b^4)
    (h₁ : e ≤ m^2) (h₂ : e ≤ 2*a) : n*e ≤ 2*b^2*m := by
  rcases le_total (n*m) (b^2) with h | h
  · calc
      _ ≤ n*m^2 := Nat.mul_le_mul_left _ h₁
      _ = n*m*m := by ring
      _ ≤ b^2*m := Nat.mul_le_mul_right _ h
      _ ≤ _ := by rw [mul_assoc]; omega
  · have h' : n*a ≤ b^2*m := by
      refine Nat.le_of_mul_le_mul_left ?_ (show 0 < b^2 from pow_pos hb _)
      calc
        _ ≤ n*m*(n*a) := Nat.mul_le_mul_right _ h
        _ = n^2*a*m := by ring
        _ ≤ b^4*m := Nat.mul_le_mul_right _ ns
        _ = _ := by ring
    linarith only [h', Nat.mul_le_mul_left n h₂]

theorem double_bound_tiny (H : Caps c S B b A) (size : ∀ v, (D v).card ≤ q)
    {a : ℕ} (tiny : ∀ i ∈ B, mass c S {i} ≤ 2*a) (ns : S.card^2*a ≤ b^4) : doubleMass c S B D ≤ 4*q*b^2 := by
  by_cases hz : S.card = 0
  · simp [card_eq_zero.mp hz, doubleMass, pairs]
  let U := fun i : C => S.filter fun v => i ∈ D v
  have hU : (∑ i ∈ B, (U i).card) ≤ S.card*q := by
    calc
      _ = ∑ v ∈ S, (B.filter fun i => i ∈ D v).card := by
        simp only [U, card_eq_sum_ones, sum_filter]
        rw [sum_comm]
      _ ≤ ∑ _v ∈ S, q := by
        apply sum_le_sum
        intro v _
        exact (card_le_card fun _ hi => (mem_filter.mp hi).2).trans (size v)
      _ = _ := by simp
  let E := (pairs c S B).filter fun e => c e.1 e.2 ∈ D e.1 ∧ c e.1 e.2 ∈ D e.2
  have hE : (E : Set (V × V)).MapsTo (fun e => c e.1 e.2) B := by
    rintro ⟨x,y⟩ h
    exact (mem_pairs.mp (mem_filter.mp h).1).2.2.2
  have hmass : E.card ≤ ∑ i ∈ B, mass c (U i) {i} := by
    rw [card_eq_sum_card_fiberwise hE]
    apply sum_le_sum
    intro i _
    apply card_le_card
    rintro ⟨x,y⟩ h
    obtain ⟨hxy, hi⟩ := mem_filter.mp h
    obtain ⟨hp, hx, hy⟩ := mem_filter.mp hxy
    obtain ⟨xs, ys, ne, _⟩ := mem_pairs.mp hp
    subst i
    exact mem_pairs.mpr ⟨mem_filter.mpr ⟨xs,hx⟩, mem_filter.mpr ⟨ys,hy⟩, ne, mem_singleton_self _⟩
  refine Nat.le_of_mul_le_mul_left ?_ (Nat.pos_of_ne_zero hz)
  calc
    _ ≤ S.card * ∑ i ∈ B, mass c (U i) {i} := Nat.mul_le_mul_left _ hmass
    _ ≤ ∑ i ∈ B, 2*b^2*(U i).card := by
      rw [mul_sum]
      apply sum_le_sum
      intro i hi
      exact old_double_cost H.pos ns (mass_le c (U i) {i})
        ((mass_mono (filter_subset _ S) Subset.rfl).trans (tiny i hi))
    _ ≤ 2*b^2*(S.card*q) := by rw [← mul_sum]; exact Nat.mul_le_mul_left _ hU
    _ = S.card * (2*q*b^2) := by ring
    _ ≤ _ := by gcongr; omega

end Rainbow

open Finset
namespace Rainbow.Layer

variable {V C : Type*} [DecidableEq V] [DecidableEq C]
  {S : Finset V} {B : Finset C} {b A q : ℕ}
  {c : V → V → C} {D : V → Finset C} {v : V}

private noncomputable def old_banned (B : Finset C) (D : V → Finset C)
    (S : Finset V) (q b : ℕ) :=
  B.filter fun i => b < 100*q^2*(mentions D S i).card

private lemma old_banned_mass (H : Caps c S B b A) (G : Lists c S q D b)
    (n : S.card ≤ b^2) :
    mass c S (old_banned B D S q b) ≤ 200*q^3*b^2 := by
  let I := old_banned B D S q b
  have ib : I.card*b ≤ 100*q^2*(b^2*q) := by
    calc
      _ = ∑ _i ∈ I, b := by simp
      _ ≤ ∑ i ∈ I, 100*q^2*(mentions D S i).card :=
        sum_le_sum fun _ h => le_of_lt (mem_filter.mp h).2
      _ ≤ _ := by
        rw [← mul_sum]
        exact Nat.mul_le_mul_left _
          ((Petals.mentions_total G S I).trans (Nat.mul_le_mul_right _ n))
  have m := mass_bound c S I b (fun i h => H.small i (mem_filter.mp h).1)
  change mass c S I ≤ _
  linarith only [m, ib]

private lemma old_prune_row (H : Caps c S B b A) (G : Lists c S q D b)
    (hq : 12 ≤ q) (v : V) :
    ∃ (U : Finset V) (loss : ℕ), v ∈ S →
      U ⊆ targets c S B D v ∧
      (height c S D v < 100*q^2*b → U = ∅) ∧
      (0 < height c S D v → ∃ r, (leaves c S D v r).card = height c S D v ∧
        ∀ u ∈ U, r ∈ D u) ∧
      (height c S D v < 100*q^2*b → loss = 0) ∧
      height c S D v * loss ≤ crown_screenRate q*A ∧
      (targets c S B D v).card ≤ (if height c S D v < 100*q^2*b then 2*q*b else 0) +
        (nbr c S (old_banned B D S q b) v).card + U.card + loss := by
  by_cases hv : v ∈ S
  · by_cases low : height c S D v < 100*q^2*b
    · refine ⟨∅, 0, fun _ => ⟨empty_subset _,fun _ => rfl,?_,fun _ => rfl,by simp,?_⟩⟩
      · intro pos
        obtain ⟨i,hi⟩ := height_attained pos
        exact ⟨i,hi,by simp⟩
      have ct : (targets c S B D v).card ≤ 2*q*b :=
        (card_filter_le _ _).trans (listed_row H G hq hv)
      rw [if_pos low]
      omega
    have bp := H.pos
    have big := le_of_not_gt low
    have hp : 0 < height c S D v := lt_of_lt_of_le (by positivity) big
    obtain ⟨r,hr⟩ := height_attained hp
    let Y := (targets c S B D v).filter fun u => 100*q^2*(mentions D S (c v u)).card ≤ b
    let U := Y.filter fun u => r ∈ D u
    let Z := Y.filter fun u => r ∉ D u
    have yt : Y ⊆ targets c S B D v := filter_subset _ _
    have zu : Z ⊆ Y := filter_subset _ _
    refine ⟨U,Z.card,fun _ => ⟨(filter_subset _ _).trans yt,fun e => (low e).elim,
      fun _ => ⟨r,hr,fun _ h => (mem_filter.mp h).2⟩,fun e => (low e).elim,?_,?_⟩⟩
    · rw [← hr]
      exact crown_screen H G hq hv (filter_subset _ _) (fun _ h => (mem_filter.mp h).2)
        (by rw [hr]; exact big) (zu.trans yt) (fun _ h => (mem_filter.mp (zu h)).2)
        (fun _ h => (mem_filter.mp h).2)
    have sub : targets c S B D v ⊆ nbr c S (old_banned B D S q b) v ∪ U ∪ Z := by
      intro u hu
      by_cases gd : 100*q^2*(mentions D S (c v u)).card ≤ b
      · have yu : u ∈ Y := mem_filter.mpr ⟨hu,gd⟩
        by_cases e : r ∈ D u
        · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨yu,e⟩))
        exact mem_union_right _ (mem_filter.mpr ⟨yu,e⟩)
      obtain ⟨us,vu,cu⟩ := mem_nbr.mp (mem_filter.mp hu).1
      exact mem_union_left _ (mem_union_left _
        (mem_nbr.mpr ⟨us,vu,mem_filter.mpr ⟨cu,lt_of_not_ge gd⟩⟩))
    rw [if_neg low, zero_add]
    exact (card_le_card sub).trans ((card_union_le _ _).trans
      (Nat.add_le_add_right (card_union_le _ _) _))
  exact ⟨∅,0,fun h => (hv h).elim⟩

noncomputable def crown_pruneRate (q : ℕ) : ℕ :=
  4*q + 2*((100*q)^2*(100*q^2)*(2*q) + 200*q^3)

/-- Only targets listing the selected star colour remain in the crown_reduced
rows. The other targets have a total or a pointwise accounting bound. -/
theorem crown_prune (H : Caps c S B b A) (G : Lists c S q D b) (hq : 12 ≤ q)
    (_ha : b ≤ A) {a : ℕ} (tiny : ∀ i ∈ B, mass c S {i} ≤ 2*a)
    (hn : S.card ≤ b^2) (ns : S.card^2*a ≤ b^4) :
    ∃ (U : V → Finset V) (loss : V → ℕ),
      (∀ v ∈ S, U v ⊆ targets c S B D v) ∧
      (∀ v ∈ S, height c S D v < 100*q^2*b → U v = ∅) ∧
      (∀ v ∈ S, 0 < height c S D v → ∃ r, (leaves c S D v r).card = height c S D v ∧
        ∀ u ∈ U v, r ∈ D u) ∧
      (∀ v ∈ S, height c S D v < 100*q^2*b → loss v = 0) ∧
      (∀ v ∈ S, height c S D v * loss v ≤ crown_screenRate q*A) ∧
      mass c S B ≤ crown_pruneRate q*b^2 + 2*(∑ v ∈ S, (U v).card) + 2*(∑ v ∈ S, loss v) := by
  choose U loss h using old_prune_row H G hq
  refine ⟨U,loss,fun v hv => (h v hv).1,fun v hv => (h v hv).2.1,
    fun v hv => (h v hv).2.2.1,fun v hv => (h v hv).2.2.2.1,
    fun v hv => (h v hv).2.2.2.2.1,?_⟩
  let T := S.filter fun v => height c S D v < 100*q^2*b
  have low : T.card ≤ (100*q)^2*(100*q^2*b) :=
    low_card H G hq (filter_subset _ _)
      (Nat.le_mul_of_pos_left _ (by nlinarith)) (fun _ h => (mem_filter.mp h).2.le)
  have rows := sum_le_sum (s := S) (fun v hv => (h v hv).2.2.2.2.2)
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,← sum_filter,← mass_rows] at rows
  simp only [sum_const,smul_eq_mul] at rows
  have ct : (∑ v ∈ S, (targets c S B D v).card) ≤
      T.card*(2*q*b) + mass c S (old_banned B D S q b) +
        (∑ v ∈ S, (U v).card) + (∑ v ∈ S, loss v) := rows
  unfold crown_pruneRate
  linarith only [targets_cover H D, double_bound_tiny H G.size tiny ns, ct, old_banned_mass H G hn,
    Nat.mul_le_mul_right (2*q*b) low]

end Rainbow.Layer

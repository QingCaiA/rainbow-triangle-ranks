import Rainbow.Results92

open Finset Filter
namespace Rainbow.Ranks
open PruneRank
variable {W : Type*} {X : Finset W} {G : W → W → Prop} {r s q : ℕ} {m : ℕ → ℕ}

lemma Law.only (p : Law X G r) (t : Law X G s) : r=s := by
  have asym {i j : ℕ} (x : Law X G i) (y : Law X G j) (ij : i < j) : False := by
    have lim := x.ratio y ij
    obtain ⟨D,d,b⟩ := x.bounds
    obtain ⟨k,l,hk,h⟩ := (b.and ((eventually_ge_atTop 1).and
      (lim.eventually (Iio_mem_nhds (by norm_num : (0:ℝ)<1))))).exists
    have pos : 0 < (start X G k:ℝ) := lt_trans (by positivity) l.2.1
    change (start X G k:ℝ) / start X G k < 1 at h
    rw [div_self pos.ne'] at h
    exact lt_irrefl _ h
  exact le_antisymm (le_of_not_gt (asym t p)) (le_of_not_gt (asym p t))

theorem recognize (hit : Collision 2 q m) (hr : 2 ≤ r) :
    Law (chainSet q m) (chains m) r ↔
      ¬Unique (chainSet q m) (chains m) (r-2) ∧ Unique (chainSet q m) (chains m) (r-1) := by
  refine ⟨?_,fun h => structural hr h.1 h.2⟩
  intro law
  obtain ⟨s,⟨hs,h,l,d⟩,_⟩ := classification hit
  have eq := law.only d
  subst s
  refine ⟨(chains_cutoff hr).mpr h,?_⟩
  apply Classical.byContradiction
  intro no
  apply l
  apply (chains_cutoff (by omega : 2 ≤ r+1)).mp
  rwa [show r+1-2=r-1 by omega]

noncomputable def detect (r q : ℕ) (m : ℕ → ℕ) : Bool :=
  decide ((∃ i ∈ range q, 2*r ≤ m i) ∨
    ∃ i ∈ range q, ∃ j ∈ range q, i ≠ j ∧ 2*r-1 ≤ m i ∧ 2*r-1 ≤ m j)

theorem detect_iff : detect r q m = true ↔ Collision r q m := by
  simp only [detect,decide_eq_true_eq,Collision,mem_range]

noncomputable def index (q : ℕ) (m : ℕ → ℕ) : ℕ :=
  ((range ((∑ i ∈ range q, m i)+1)).filter fun r => detect r q m).sup id

theorem evaluate (h : detect 2 q m = true) :
    2 ≤ index q m ∧ Law (chainSet q m) (chains m) (index q m) := by
  obtain ⟨r,⟨hr,c,n,v⟩,_⟩ := classification (detect_iff.mp h)
  have le (i) (hi : i < q) : m i ≤ ∑ j ∈ range q, m j :=
    single_le_sum (f:=m) (fun _ _ => Nat.zero_le _) (mem_range.mpr hi)
  have bound : r ≤ ∑ i ∈ range q, m i := by
    rcases c with ⟨i,e,f⟩|⟨i,e,j,g,_,b,d⟩ <;> have := le i e <;> omega
  have eq : index q m = r := by
    apply le_antisymm
    · apply Finset.sup_le
      intro i hi
      have a := detect_iff.mp (mem_filter.mp hi).2
      change i ≤ r
      exact le_of_not_gt (fun k => n (a.lower k))
    exact le_sup (f:=id) (mem_filter.mpr ⟨mem_range.mpr (by omega),detect_iff.mpr c⟩)
  rw [eq];exact ⟨hr,v⟩

end Rainbow.Ranks

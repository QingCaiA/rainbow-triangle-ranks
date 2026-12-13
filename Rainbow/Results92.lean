import Rainbow.Law92
import Rainbow.Union92

open Finset Filter
namespace Rainbow.Ranks
open ChainRate PruneRank
variable {r s q m k : ℕ} {f : ℕ → ℕ}

/-- The criterion is applied to the whole graph before any component is embedded. -/
theorem union_order (hr : 2 ≤ r) (hit : Collision r q f) (stop : ¬ Collision (r+1) q f) :
    Law (chainSet q f) (chains f) r := by
  apply transfer hr (fun hk => chains_upper hr hit hk) q
  intro n k c sc rich
  obtain ⟨_,_,_,_,_,l,p⟩ := rich.2
  exact rich.1.mixed_copy sc p l stop

theorem structural (hr : 2 ≤ r)
    (hit : ¬ Unique (chainSet q f) (chains f) (r-2))
    (stop : Unique (chainSet q f) (chains f) (r-1)) :
    Law (chainSet q f) (chains f) r := by
  refine union_order hr ((chains_cutoff hr).mp hit) ?_
  intro next
  have bad := (chains_cutoff (show 2 ≤ r+1 by omega)).mpr next
  rw [show r+1-2=r-1 by omega] at bad
  exact bad stop

theorem classification (start : Collision 2 q f) :
    ∃! r, 2 ≤ r ∧ Collision r q f ∧ ¬ Collision (r+1) q f ∧
      Law (chainSet q f) (chains f) r := by
  obtain ⟨r,⟨hr,p,n⟩,uniq⟩ := collision_depth start
  exact ⟨r,⟨hr,p,n,union_order hr p n⟩,fun _ t => uniq _ ⟨t.1,t.2.1,t.2.2.1⟩⟩

theorem copies (hr : 2 ≤ r) (hq : 2 ≤ q) :
    Law (chainSet q (fun _ => 2*r-1)) (chains (fun _ => 2*r-1)) r := by
  apply union_order hr (repeated_hit r hq)
  rintro (⟨i,hi,p⟩|⟨i,hi,j,hj,d,p,t⟩) <;> dsimp only at p <;> omega

noncomputable def multiple (q r k : ℕ) :=
  start (chainSet q (fun _ => 2*r-1)) (chains (fun _ => 2*r-1)) k

theorem repeat_spectrum (hr : 2 ≤ r) (rs : r < s) (hq : 2 ≤ q) {t : ℕ} (ht : 2 ≤ t) :
    Tendsto (fun k => (multiple t s k:ℝ) / multiple q r k) atTop (nhds 0) :=
  (copies hr hq).ratio (copies (by omega) ht) rs

theorem copy_drop (hr : 3 ≤ r) (hq : 2 ≤ q) :
    Tendsto (fun k => (multiple q r k:ℝ) / g (2*r-1) k) atTop (nhds 0) :=
  (curve (by omega : 4 ≤ 2*r-1)).ratio (copies (by omega) hq) (by omega)

/-- A formulation with a fixed graph first and numerical constants
independent of k. The two lengths need not have the same minimum. -/
theorem fixed (hr : 2 ≤ r) (hm : m=2*r ∨ m=2*r+1) :
    (∀ k, 1 ≤ k → IsLeast {N | Graph.Universal (range (2*m+1)) (loose m) k N} (g m k)) ∧
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ K : ℕ, ∀ k ≥ K,
       c*(k:ℝ)^(1+1/(2*(r:ℝ)+1)) ≤ g m k ∧
       (g m k:ℝ) ≤ C*(k:ℝ)^(1+1/(2*(r:ℝ)+1)) := by
  obtain ⟨D,d,b⟩ := (chain hr (by omega : 2*r ≤ m) (by omega)).bounds
  obtain ⟨K,e⟩ := eventually_atTop.1 b
  refine ⟨fun k hk => exact_g (by omega) hk,(D:ℝ)⁻¹,16*(r:ℝ)+11,by positivity,by positivity,K,?_⟩
  intro k h
  have z := e k h
  rw [inv_mul_eq_div]
  exact ⟨z.2.1.le,z.2.2⟩

theorem infinite :
    (∀ r : ℕ, 2 ≤ r →
      (∀ i ∈ range 3, ∀ j ∈ range 3, i ≠ j → loose (2*r) i j) ∧
      Cascade.AtMost (2*r) 2 ∧ ¬ Cascade.AtMost (2*r) 1 ∧
      Law (range (2*(2*r)+1)) (loose (2*r)) r) ∧
    (∀ r s : ℕ, 2 ≤ r → r < s →
      Tendsto (fun k => (g (2*s) k:ℝ) / g (2*r) k) atTop (nhds 0)) ∧
    (∀ r : ℕ, 0 < 1 / (2*(r:ℝ)+1)) ∧
    Tendsto (fun r : ℕ => 1 / (2*(r:ℝ)+1)) atTop (nhds 0) := by
  refine ⟨?_,fun _ _ hr rs => spectrum hr rs le_rfl (by omega) le_rfl (by omega),
    fun _ => by positivity,Cascade.vanishing⟩
  intro r hr
  obtain ⟨_,tri,a,b⟩ := Cascade.targets (by omega : 0 < 2*r)
  exact ⟨tri,a,b,(paired_order hr).1⟩

end Rainbow.Ranks

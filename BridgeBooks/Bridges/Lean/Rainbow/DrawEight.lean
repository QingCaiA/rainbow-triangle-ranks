import Rainbow.BridgeCount
import Rainbow.Eight
import Rainbow.Assembly

/-! Attach the far triangle first. Keep the original excluded colours on both
extensions at vertex 0. Vertices and edges use exactly the R77 presentation. -/
open Finset
namespace Rainbow.Dual
open Crown.Eight
variable {V C : Type*} [DecidableEq V] [DecidableEq C]
    {c : V → V → C} {S : Finset V} {F : Finset C}
    {X : Finset P} {E : Finset (P × P)} {f : P → V} {h : ℕ}

structure Chart (c : V → V → C) (S : Finset V) (F : Finset C)
    (X : Finset P) (E : Finset (P × P)) (f : P → V) : Prop where
  loc : ∀ x ∈ X, f x ∈ S
  inj : Set.InjOn f ↑X
  cols : Set.InjOn (tint c f) ↑E
  clean : ∀ e ∈ E, tint c f e ∉ F

private lemma grow {a : ℕ → P} (old : Chart c S F X E f)
    (cl : a 3 = a 0) (inj : Set.InjOn a ↑(range 3))
    (fresh : ∀ i < 3, i ≠ 0 → a i ∉ X)
    (ends : ∀ e ∈ E, e.1 ∈ X ∧ e.2 ∈ X)
    (supply : RootCycle c (S \ (X.erase (a 0)).image f)
      (F ∪ E.image (tint c f)) (f (a 0)) 3) :
    ∃ g : P → V, (∀ x ∈ X, g x = f x) ∧
      Chart c S F (X ∪ (range 3).image a) (E ∪ ringEdges 3 a) g := by
  obtain ⟨v,v0,vc,vi,ei,mem⟩ := supply
  obtain ⟨g,agree,read⟩ := glue_maps le_rfl cl inj fresh vc v0
  refine ⟨g,agree,?_,?_,?_,?_⟩
  · intro x hx
    rcases mem_union.mp hx with ho|hn
    · rw [agree _ ho]
      exact old.loc _ ho
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hn
    rw [read i (mem_range.mp hi).le]
    exact (mem_sdiff.mp (mem i (mem_range.mp hi)).1).1
  · refine glue_injection old.inj agree vi (fun i hi => read i hi.le) ?_
    intro x hx i hi eq
    by_cases hx0 : x = a 0
    · rw [hx0,← v0] at eq
      exact hx0.trans (congrArg a (vi (mem_range.mpr (by decide)) (mem_range.mpr hi) eq))
    exact ((mem_sdiff.mp (mem i hi).1).2
      (mem_image.mpr ⟨x,mem_erase.mpr ⟨hx0,hx⟩,eq⟩)).elim
  · refine glue_injection old.cols (tint_eq ends agree) ei ?_ ?_
    · intro i hi
      change c (g (a i)) (g (a (i+1))) = c (v i) (v (i+1))
      rw [read i hi.le,read (i+1) hi]
    intro e he i hi eq
    exact ((mem i hi).2 (mem_union_right _ (mem_image.mpr ⟨e,he,eq⟩))).elim
  intro e he
  rcases mem_union.mp he with ho|hn
  · rw [tint_eq ends agree _ ho]
    exact old.clean e ho
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hn
  have j := mem_range.mp hi
  change c (g (a i)) (g (a (i+1))) ∉ F
  rw [read i j.le,read (i+1) j]
  exact fun bad => (mem i j).2 (mem_union_left _ bad)

private lemma trip {a : ℕ → P}
    (ne : a 0 ≠ a 1 ∧ a 0 ≠ a 2 ∧ a 1 ≠ a 2) :
    Set.InjOn a ↑(range 3) := by
  obtain ⟨p,q,r⟩ := ne
  intro i hi j hj e
  simp only [mem_coe,mem_range] at hi hj
  rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl <;>
    rcases (show j=0 ∨ j=1 ∨ j=2 by omega) with rfl|rfl|rfl <;>
    first | rfl | exact (p e).elim | exact (p e.symm).elim | exact (q e).elim |
      exact (q e.symm).elim | exact (r e).elim | exact (r e.symm).elim

private lemma spare {a : ℕ → P} (u : a 1 ∉ X ∧ a 2 ∉ X) :
    ∀ i < 3, i ≠ 0 → a i ∉ X := by
  intro i hi hi'
  rcases (show i=1 ∨ i=2 by omega) with rfl|rfl
  · exact u.1
  exact u.2

private lemma add_at_root {a : ℕ → P} (old : Chart c S F X E f)
    (cl : a 3 = a 0) (inj : a 0 ≠ a 1 ∧ a 0 ≠ a 2 ∧ a 1 ≠ a 2)
    (fresh : a 1 ∉ X ∧ a 2 ∉ X) (root : a 0 ∈ X)
    (ends : ∀ e ∈ E, e.1 ∈ X ∧ e.2 ∈ X)
    (nv : X.card ≤ 8) (ne : E.card ≤ 10) (hf : F.card + 10 ≤ h)
    (supply : RootSupply c S (f (a 0)) h) :
    ∃ g : P → V, (∀ x ∈ X, g x = f x) ∧
      Chart c S F (X ∪ (range 3).image a) (E ∪ ringEdges 3 a) g := by
  apply grow old cl (trip inj) (spare fresh) ends
  have unocc : f (a 0) ∉ (X.erase (a 0)).image f := by
    intro bad
    obtain ⟨x,hx,eq⟩ := mem_image.mp bad
    exact (mem_erase.mp hx).1 (old.inj (mem_erase.mp hx).2 root eq)
  exact supply _ _ (card_image_le.trans ((card_le_card (erase_subset ..)).trans
    (nv.trans (by omega)))) ((card_union_le _ _).trans
    ((Nat.add_le_add_left (card_image_le.trans ne) _).trans hf)) unocc 3 le_rfl (by omega)

private noncomputable def farV := x0 ∪ (range 3).image (tri 5 6 7)
private noncomputable def farE := e0 ∪ ringEdges 3 (tri 5 6 7)
private noncomputable def midV := farV ∪ (range 3).image (tri 0 1 2)
private noncomputable def midE := farE ∪ ringEdges 3 (tri 0 1 2)

omit [DecidableEq V] [DecidableEq C] in
private lemma read_chart (sym : ∀ x y, c x y = c y x) (p : Chart c S F univ e3 f) :
    Link.Protected c S F graph := by
  have eq {x y u v : P} (a : (x,y) ∈ e3) (b : (u,v) ∈ e3)
      (z : c (f x) (f y) = c (f u) (f v)) : x=u ∧ y=v :=
    Prod.mk.inj (p.cols a b z)
  refine ⟨f,fun _ _ e => p.inj (mem_univ _) (mem_univ _) e,fun x => p.loc x (mem_univ _),?_,?_⟩
  · rintro x y (a|a) u v (b|b) z
    · exact .inl (eq a b z)
    · exact .inr (eq a b (z.trans (sym _ _)))
    · exact .inr (eq a b ((sym _ _).trans z)).symm
    exact .inl (eq a b ((sym _ _).trans (z.trans (sym _ _)))).symm
  rintro x y (a|a)
  · exact p.clean _ a
  rw [sym]
  exact p.clean _ a

set_option maxHeartbeats 650000 in
theorem draw (sym : ∀ x y, c x y = c y x) (seed : Seed c S F h)
    (hf : F.card + 10 ≤ h) : Link.Protected c S F graph := by
  obtain ⟨w,ws,rw,y,ys,wy,out,cy⟩ := seed
  let g := fun i : P => if i=0 then w else y
  have g0 : g 0 = w := rfl
  have g5 : g 5 = y := rfl
  have base : Chart c S F x0 e0 g := by
    constructor
    · intro i hi
      simp [x0] at hi
      rcases hi with rfl|rfl
      · exact ys
      exact ws
    · intro i hi j hj z
      simp [x0] at hi hj
      rcases hi with rfl|rfl <;> rcases hj with rfl|rfl <;>
        first | rfl | exact (wy z).elim | exact (wy z.symm).elim
    · intro e he d hd _
      exact (mem_singleton.mp he).trans (mem_singleton.mp hd).symm
    intro e he
    rw [show e = (0,5) from mem_singleton.mp he]
    exact out
  have cycle : RootCycle c (S \ (x0.erase 5).image g)
      (F ∪ e0.image (tint c g)) (g 5) 3 := by
    rw [show x0.erase 5 = {0} by decide,image_singleton,g0,g5,e0,image_singleton,
      show tint c g (0,5) = c w y by rfl,
      show F ∪ {c w y} = insert (c w y) F by ext x;simp [or_comm]]
    exact cy
  obtain ⟨u,ug,hu⟩ := grow (a:=tri 5 6 7) base rfl (trip (by decide))
    (spare (by decide)) (by decide) cycle
  change Chart c S F farV farE u at hu
  have u0 : u 0 = w := (ug _ (by decide)).trans g0
  obtain ⟨v,vu,hv⟩ := add_at_root (a:=tri 0 1 2) hu rfl (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) hf (show RootSupply c S (u 0) h by rwa [u0])
  change Chart c S F midV midE v at hv
  have v0 : v 0 = w := (vu _ (by decide)).trans u0
  obtain ⟨z,_,hz⟩ := add_at_root (a:=tri 0 3 4) hv rfl (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) hf (show RootSupply c S (v 0) h by rwa [v0])
  rw [show midV ∪ (range 3).image (tri 0 3 4) = univ by decide,
      show midE ∪ ringEdges 3 (tri 0 3 4) = e3 by decide] at hz
  exact read_chart sym hz

end Rainbow.Dual

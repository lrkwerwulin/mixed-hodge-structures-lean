import CodexAIGCFilteredCochainHomotopy
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u v
namespace CodexAIGC.MixedHodge.BifilteredCochainComplex
open CategoryTheory HomologicalComplex
variable {K : Type v} [Field K] (C : BifilteredCochainComplex.{u} K)

theorem differentialStrict_of_filtered_homotopy
    (Z : CochainComplex (ModuleCat.{u} K) ℤ) (hZ : ∀ i j, Z.d i j=0)
    (r : C.complex ⟶ Z) (s : Z ⟶ C.complex) (h : Homotopy (𝟙 C.complex) (r ≫ s))
    (hh : ∀ n p : ℤ, ((C.filtration (n+1)).step p).map (h.hom (n+1) n).hom ≤
      (C.filtration n).step p) : C.DifferentialStrict := by
  intro n p
  apply (CodexAIGC.FilteredLinearMap.strict_iff_preserves_and_lift _ _ _).mpr
  refine ⟨fun x hx => C.filtration_preserves n (n+1) p ⟨x,hx,rfl⟩,?_⟩
  intro y hy hyF
  obtain ⟨z,hz⟩ := hy
  have hd : (C.complex.d (n+1) (n+2)).hom y=0 := by
    rw [← hz]
    exact congrArg (fun t : C.complex.X n ⟶ C.complex.X (n+2) => t.hom z)
      (C.complex.d_comp_d n (n+1) (n+2))
  have hr : (r.f (n+1)).hom y=0 := by
    have he := congrArg (fun t : C.complex.X n ⟶ Z.X (n+1) => t.hom z)
      (r.comm n (n+1))
    change (Z.d n (n+1)).hom ((r.f n).hom z)=
      (r.f (n+1)).hom ((C.complex.d n (n+1)).hom z) at he
    rw [hZ] at he
    rw [← hz]
    exact he.symm
  have hc := congrArg (fun t : C.complex.X (n+1) ⟶ C.complex.X (n+1) => t.hom y) (h.comm (n+1))
  rw [dNext_eq h.hom (show (ComplexShape.up ℤ).Rel (n+1) (n+2) from by change n+1+1=n+2; omega),
    prevD_eq h.hom (show (ComplexShape.up ℤ).Rel n (n+1) from rfl)] at hc
  change y=(h.hom (n+2) (n+1)).hom ((C.complex.d (n+1) (n+2)).hom y)+
    (C.complex.d n (n+1)).hom ((h.hom (n+1) n).hom y)+(s.f (n+1)).hom ((r.f (n+1)).hom y) at hc
  rw [hd,hr,map_zero,map_zero,zero_add,add_zero] at hc
  exact ⟨(h.hom (n+1) n).hom y,hh n p ⟨y,hyF,rfl⟩,hc.symm⟩
end CodexAIGC.MixedHodge.BifilteredCochainComplex

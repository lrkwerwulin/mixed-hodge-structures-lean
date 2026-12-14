import CodexAIGCGenericStableMaps
import CodexAIGCGenericSpectralDual
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u v
namespace CodexAIGC.MixedHodge.BifilteredCochainComplex
variable {K : Type v} [Field K] (C : BifilteredCochainComplex.{u} K)

/-- All weight-page differentials strict implies the original actual differential is F-strict. -/
theorem incomingDifferential_filtration_strict_of_all_pages
    (hstrict : ∀ r : ℕ, C.PageDifferentialStrict r) (n p : ℤ) :
    ((C.filtration (n-1)).step p).map (C.complex.d (n-1) n).hom=
      LinearMap.range (C.complex.d (n-1) n).hom ⊓ (C.filtration n).step p := by
  apply le_antisymm
  · rintro y ⟨x,hx,rfl⟩
    exact ⟨⟨x,rfl⟩,C.filtration_preserves (n-1) n p ⟨x,hx,rfl⟩⟩
  · rintro z ⟨⟨y,rfl⟩,hy⟩
    let S := C.filtrationWeightedSubcomplex p
    let D := C.toWeightedCochainComplex
    let f := C.filtrationWeightedInclusion p
    have hinj : Function.Injective (f.cohomologyLinear n) :=
      f.cohomologyLinear_injective_of_pages
        (fun r a n => (C.subcomplexPage_injective_and_range_inductive_of_differential_strict
          p r (fun s _ => hstrict s) a n).1) n
    have hd : (C.complex.d n (n+1)).hom ((C.complex.d (n-1) n).hom y)=0 := by
      exact congrArg (fun f => f.hom y) (C.complex.d_comp_d (n-1) n (n+1))
    let z : S.cochainCycles n := ⟨⟨(C.complex.d (n-1) n).hom y,hy⟩,by
      apply Subtype.ext
      exact hd⟩
    have he : f.cochainCyclesLinear n z=D.cochainIncoming n y := Subtype.ext rfl
    have hz : S.cohomologyProjection n z=0 := by
      apply hinj
      rw [map_zero]
      have hn := congrArg (fun f => f z) (f.cohomologyLinear_projection n)
      change f.cohomologyLinear n (S.cohomologyProjection n z)=
        D.cohomologyProjection n (f.cochainCyclesLinear n z) at hn
      rw [hn,he]
      change (D.cochainCohomologyIso n).toLinearEquiv
        ((LinearMap.range (D.cochainIncoming n)).mkQ (D.cochainIncoming n y))=0
      have hz0 : (LinearMap.range (D.cochainIncoming n)).mkQ (D.cochainIncoming n y)=0 :=
        (Submodule.Quotient.mk_eq_zero _).mpr ⟨y,rfl⟩
      rw [hz0,map_zero]
    have hm : z ∈ LinearMap.range (S.cochainIncoming n) := by
      have hh := (S.cohomologyProjection_eq_iff n z 0).mp (by simpa using hz)
      simpa using hh
    obtain ⟨x,hx⟩ := hm
    refine ⟨x.val,x.property,?_⟩
    have heq := congrArg (fun z : S.cochainCycles n => z.val.val) hx
    exact heq

end CodexAIGC.MixedHodge.BifilteredCochainComplex

import CodexAIGCRealHodgeSubquotientHelpers

noncomputable section
namespace CodexAIGC.MixedHodge
open RealComplexification
variable {V U : Type*} [AddCommGroup V] [Module ℝ V]
  [AddCommGroup U] [Module ℝ U]

theorem real_baseChange_map (f : V →ₗ[ℝ] U) (P : Submodule ℝ V) :
    (P.map f).baseChange ℂ = (P.baseChange ℂ).map (f.baseChange ℂ) := by
  rw [Submodule.baseChange_eq_span,Submodule.baseChange_eq_span,Submodule.map_span]
  apply congrArg (Submodule.span ℂ)
  ext x
  constructor
  · rintro ⟨y,⟨v,hv,rfl⟩,rfl⟩
    exact ⟨1 ⊗ₜ[ℝ] v,⟨v,hv,rfl⟩,rfl⟩
  · rintro ⟨y,⟨v,hv,rfl⟩,rfl⟩
    exact ⟨f v,⟨v,hv,rfl⟩,rfl⟩

theorem real_kernel_embedding_range (f : V →ₗ[ℝ] U) :
    LinearMap.range ((LinearMap.ker f).subtype.baseChange ℂ)=LinearMap.ker (f.baseChange ℂ) := by
  have he : Function.Exact ((LinearMap.ker f).subtype.baseChange ℂ) (f.baseChange ℂ) :=
    Module.Flat.lTensor_exact ℂ f.exact_subtype_ker_map
  exact (LinearMap.exact_iff.mp he).symm

theorem real_range_embedding_range (f : V →ₗ[ℝ] U) :
    LinearMap.range ((LinearMap.range f).subtype.baseChange ℂ)=LinearMap.range (f.baseChange ℂ) := by
  change (LinearMap.range f).baseChange ℂ = _
  simpa using real_baseChange_map f (⊤ : Submodule ℝ V)

theorem real_quotient_projection_kernel (P : Submodule ℝ V) :
    LinearMap.ker (P.mkQ.baseChange ℂ)=LinearMap.range (P.subtype.baseChange ℂ) := by
  have he : Function.Exact (P.subtype.baseChange ℂ) (P.mkQ.baseChange ℂ) :=
    Module.Flat.lTensor_exact ℂ (LinearMap.exact_subtype_mkQ P)
  exact LinearMap.exact_iff.mp he

theorem real_conjSubmodule_comap_baseChange (f : V →ₗ[ℝ] U)
    (P : Submodule ℂ (Carrier U)) :
    conjSubmodule (P.comap (f.baseChange ℂ))=(conjSubmodule P).comap (f.baseChange ℂ) := by
  ext x
  simp [Submodule.mem_comap]

theorem real_conjSubmodule_map_baseChange (f : V →ₗ[ℝ] U)
    (P : Submodule ℂ (Carrier V)) :
    conjSubmodule (P.map (f.baseChange ℂ))=(conjSubmodule P).map (f.baseChange ℂ) := by
  ext x
  rw [mem_conjSubmodule]
  constructor
  · rintro ⟨y,hy,he⟩
    refine ⟨conj y,by simpa using hy,?_⟩
    rw [baseChange_conj,he,conj_conj]
  · rintro ⟨y,hy,rfl⟩
    exact ⟨conj y,by simpa using hy,by simp⟩

namespace RealHodgeMorphism
variable [FiniteDimensional ℝ V] [FiniteDimensional ℝ U]
variable {H : RealHodgeStructure V} {G : RealHodgeStructure U}

def kernel (f : RealHodgeMorphism H G) : RealHodgeStructure (LinearMap.ker f.linear) where
  component i := (H.component i).comap ((LinearMap.ker f.linear).subtype.baseChange ℂ)
  internal := by
    apply InternalFamily.comap_isInternal H.component H.internal _
      (Module.Flat.lTensor_preserves_injective_linearMap _ Subtype.val_injective)
    rw [real_kernel_embedding_range]
    exact InternalFamily.kernel_span H.component G.component H.internal G.internal
      (f.linear.baseChange ℂ) f.preserves
  conjugate := by
    intro p q
    rw [real_conjSubmodule_comap_baseChange,H.conjugate]

def kernelInclusion (f : RealHodgeMorphism H G) : RealHodgeMorphism f.kernel H where
  linear := (LinearMap.ker f.linear).subtype
  preserves _ := Submodule.map_comap_le _ _

def image (f : RealHodgeMorphism H G) : RealHodgeStructure (LinearMap.range f.linear) where
  component i := (G.component i).comap ((LinearMap.range f.linear).subtype.baseChange ℂ)
  internal := by
    apply InternalFamily.comap_isInternal G.component G.internal _
      (Module.Flat.lTensor_preserves_injective_linearMap _ Subtype.val_injective)
    rw [real_range_embedding_range]
    apply InternalFamily.projection_span G.component G.internal
    intro i x hx
    obtain ⟨y,rfl⟩ := hx
    refine ⟨InternalFamily.projection H.component H.internal i y,?_⟩
    exact (congrArg (fun l : Carrier V →ₗ[ℂ] Carrier U => l y)
      (InternalFamily.projection_map H.component G.component H.internal G.internal
        (f.linear.baseChange ℂ) f.preserves i)).symm
  conjugate := by
    intro p q
    rw [real_conjSubmodule_comap_baseChange,G.conjugate]

def imageInclusion (f : RealHodgeMorphism H G) : RealHodgeMorphism f.image G where
  linear := (LinearMap.range f.linear).subtype
  preserves _ := Submodule.map_comap_le _ _

def toImage (f : RealHodgeMorphism H G) : RealHodgeMorphism H f.image where
  linear := f.linear.rangeRestrict
  preserves := by
    intro i
    rintro x ⟨y,hy,rfl⟩
    change ((LinearMap.range f.linear).subtype.baseChange ℂ)
      (f.linear.rangeRestrict.baseChange ℂ y) ∈ G.component i
    have he : (LinearMap.range f.linear).subtype.comp f.linear.rangeRestrict=f.linear := rfl
    have hc := congrArg (fun l : V →ₗ[ℝ] U => l.baseChange ℂ) he
    rw [LinearMap.baseChange_comp] at hc
    change (((LinearMap.range f.linear).subtype.baseChange ℂ).comp
      (f.linear.rangeRestrict.baseChange ℂ)) y ∈ G.component i
    rw [hc]
    exact f.preserves i ⟨y,hy,rfl⟩

def cokernel (f : RealHodgeMorphism H G) :
    RealHodgeStructure (U ⧸ LinearMap.range f.linear) where
  component i := (G.component i).map ((LinearMap.range f.linear).mkQ.baseChange ℂ)
  internal := by
    apply InternalFamily.quotient_isInternal G.component G.internal _
      (LinearMap.lTensor_surjective ℂ (LinearMap.range f.linear).mkQ_surjective)
    rw [real_quotient_projection_kernel,real_range_embedding_range]
    intro i x hx
    obtain ⟨y,rfl⟩ := hx
    refine ⟨InternalFamily.projection H.component H.internal i y,?_⟩
    exact (congrArg (fun l : Carrier V →ₗ[ℂ] Carrier U => l y)
      (InternalFamily.projection_map H.component G.component H.internal G.internal
        (f.linear.baseChange ℂ) f.preserves i)).symm
  conjugate := by
    intro p q
    rw [real_conjSubmodule_map_baseChange,G.conjugate]

def cokernelProjection (f : RealHodgeMorphism H G) : RealHodgeMorphism G f.cokernel where
  linear := (LinearMap.range f.linear).mkQ
  preserves _ := le_rfl

end RealHodgeMorphism
end CodexAIGC.MixedHodge
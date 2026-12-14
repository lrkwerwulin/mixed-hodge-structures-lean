import CodexAIGCCoefficientRealification
import CodexAIGCRealHodgeStrictness

/-! Definition 2.1 for finite modules over a coefficient ring mapping to R.
The original module is retained; no torsion-free hypothesis or descent of
individual weight spaces to the coefficient ring is inserted. -/
noncomputable section
open scoped TensorProduct
namespace CodexAIGC.MixedHodge
variable (R : Type*) [CommRing R] [Algebra R ℝ]

structure CoefficientHodgeStructure (V : Type*) [AddCommGroup V] [Module R V]
    [Module.Finite R V] where
  realHodge : RealHodgeStructure (CoefficientRealification.Carrier R V)

variable {R} {V U T : Type*} [AddCommGroup V] [Module R V] [Module.Finite R V]
  [AddCommGroup U] [Module R U] [Module.Finite R U]
  [AddCommGroup T] [Module R T] [Module.Finite R T]

namespace CoefficientHodgeStructure

def IsWeight (H : CoefficientHodgeStructure R V) (k : ℤ) : Prop :=
  H.realHodge.IsWeight k

def hodgeNumber (H : CoefficientHodgeStructure R V) (p q : ℤ) : ℕ :=
  H.realHodge.hodgeNumber p q

theorem hodgeNumber_symmetry (H : CoefficientHodgeStructure R V) (p q : ℤ) :
    H.hodgeNumber p q=H.hodgeNumber q p := H.realHodge.hodgeNumber_symmetry p q

def hodgePolynomial (H : CoefficientHodgeStructure R V) : AddMonoidAlgebra ℤ (ℤ × ℤ) :=
  H.realHodge.hodgePolynomial

variable [Algebra R ℂ] [IsScalarTower R ℝ ℂ]

def component (H : CoefficientHodgeStructure R V) (i : ℤ × ℤ) :
    Submodule ℂ (ℂ ⊗[R] V) :=
  (H.realHodge.component i).comap CoefficientRealification.complexEquiv.symm.toLinearMap

theorem components_isInternal (H : CoefficientHodgeStructure R V) :
    DirectSum.IsInternal H.component := by
  apply InternalFamily.comap_isInternal H.realHodge.component H.realHodge.internal
    CoefficientRealification.complexEquiv.symm.toLinearMap
    CoefficientRealification.complexEquiv.symm.injective
  rw [LinearMap.range_eq_top_of_surjective _
    CoefficientRealification.complexEquiv.symm.surjective]
  simpa only [inf_top_eq] using H.realHodge.internal.submodule_iSup_eq_top

theorem conjugate (H : CoefficientHodgeStructure R V) (p q : ℤ) :
    (H.component (p,q)).map CoefficientRealification.conj.toLinearMap=H.component (q,p) := by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    change CoefficientRealification.complexEquiv.symm
      (CoefficientRealification.conj y)∈H.realHodge.component (q,p)
    have he : CoefficientRealification.complexEquiv.symm
        (CoefficientRealification.conj y)=
        RealComplexification.conj (CoefficientRealification.complexEquiv.symm y) := by
      simp [CoefficientRealification.conj]
    rw [he,← H.realHodge.conjugate p q,RealComplexification.mem_conjSubmodule]
    change CoefficientRealification.complexEquiv.symm y∈H.realHodge.component (p,q) at hy
    simpa using hy
  · intro hx
    refine ⟨CoefficientRealification.conj x,?_,CoefficientRealification.conj_conj x⟩
    change CoefficientRealification.complexEquiv.symm
      (CoefficientRealification.conj x)∈H.realHodge.component (p,q)
    have he : CoefficientRealification.complexEquiv.symm
        (CoefficientRealification.conj x)=
        RealComplexification.conj (CoefficientRealification.complexEquiv.symm x) := by
      simp [CoefficientRealification.conj]
    rw [he,← H.realHodge.conjugate q p,RealComplexification.mem_conjSubmodule]
    change CoefficientRealification.complexEquiv.symm x∈H.realHodge.component (q,p) at hx
    simpa using hx

def hodge (H : CoefficientHodgeStructure R V) : DecreasingFiltration ℂ (ℂ ⊗[R] V) :=
  H.realHodge.hodge.comap CoefficientRealification.complexEquiv.symm.toLinearMap
    CoefficientRealification.complexEquiv.symm.injective

end CoefficientHodgeStructure

structure CoefficientHodgeMorphism (H : CoefficientHodgeStructure R V)
    (G : CoefficientHodgeStructure R U) where
  linear : V →ₗ[R] U
  preserves : ∀ i : ℤ × ℤ,(H.realHodge.component i).map
    ((linear.baseChange ℝ).baseChange ℂ) ≤ G.realHodge.component i

namespace CoefficientHodgeMorphism
variable {H : CoefficientHodgeStructure R V} {G : CoefficientHodgeStructure R U}

def realify (f : CoefficientHodgeMorphism H G) :
    RealHodgeMorphism H.realHodge G.realHodge where
  linear := f.linear.baseChange ℝ
  preserves := f.preserves

def id (H : CoefficientHodgeStructure R V) : CoefficientHodgeMorphism H H where
  linear := LinearMap.id
  preserves := by intro i; simp

def comp {J : CoefficientHodgeStructure R T} (g : CoefficientHodgeMorphism G J)
    (f : CoefficientHodgeMorphism H G) : CoefficientHodgeMorphism H J where
  linear := g.linear.comp f.linear
  preserves := by
    intro i
    rw [LinearMap.baseChange_comp,LinearMap.baseChange_comp,Submodule.map_comp]
    exact (Submodule.map_mono (f.preserves i)).trans (g.preserves i)

theorem strict_real_hodge (f : CoefficientHodgeMorphism H G) (p : ℤ) :
    (H.realHodge.hodge.step p).map ((f.linear.baseChange ℝ).baseChange ℂ)=
      G.realHodge.hodge.step p ⊓ LinearMap.range ((f.linear.baseChange ℝ).baseChange ℂ) := by
  simpa only [realify,inf_comm] using f.realify.hodge_step_map_eq p

end CoefficientHodgeMorphism
end CodexAIGC.MixedHodge

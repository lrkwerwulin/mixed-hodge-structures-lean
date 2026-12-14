import CodexAIGCCoefficientHodgeMorphisms

/-! Proposition 2.4 for actual finite coefficient modules. The real
fixed-weight filtration/component correspondence is proved first. -/
noncomputable section
open scoped TensorProduct
namespace CodexAIGC.MixedHodge

namespace RealHodgeStructure
variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

theorem toPure_component (H : RealHodgeStructure V) (k : ℤ) (hk : H.IsWeight k)
    (p q : ℤ) : (H.toPure k hk).component p q=H.component (p,q) := by
  by_cases hw : p+q=k
  · have hq : q=k-p := by omega
    subst q
    exact (H.weightDecomposition k hk).toPure_component p
  · rw [(H.toPure k hk).component_off_weight p q hw,hk (p,q) hw]

theorem toPure_hodge_step (H : RealHodgeStructure V) (k : ℤ) (hk : H.IsWeight k)
    (p : ℤ) : (H.toPure k hk).hodge.step p=H.hodge.step p := by
  rw [← ofPure_hodge_step (H.toPure k hk) p]
  change (⨆ i : ℤ × ℤ,⨆ (_ : p ≤ i.1),(H.toPure k hk).component i.1 i.2)=
    ⨆ i : ℤ × ℤ,⨆ (_ : p ≤ i.1),H.component i
  simp only [H.toPure_component k hk,Prod.mk.eta]

end RealHodgeStructure

namespace CoefficientHodgeMorphism
variable {R : Type*} [CommRing R] [Algebra R ℝ]
  {V U : Type*} [AddCommGroup V] [Module R V] [Module.Finite R V]
  [AddCommGroup U] [Module R U] [Module.Finite R U]
  {H : CoefficientHodgeStructure R V} {G : CoefficientHodgeStructure R U}

theorem preserves_real_hodge_iff_components (k : ℤ) (hH : H.IsWeight k) (hG : G.IsWeight k)
    (f : V →ₗ[R] U) :
    H.realHodge.hodge.Preserves G.realHodge.hodge ((f.baseChange ℝ).baseChange ℂ) ↔
      ∀ i : ℤ × ℤ,(H.realHodge.component i).map
        ((f.baseChange ℝ).baseChange ℂ) ≤ G.realHodge.component i := by
  have he := RealPureHodgeMorphism.preserves_iff_component_map_le
    (H := H.realHodge.toPure k hH) (H' := G.realHodge.toPure k hG) (f.baseChange ℝ)
  simp only [DecreasingFiltration.Preserves,RealHodgeStructure.toPure_hodge_step,
    RealHodgeStructure.toPure_component] at he
  constructor
  · intro hf i
    exact he.mp hf i.1 i.2
  · intro hf
    exact he.mpr (fun p q => hf (p,q))

def ofRealFiltered (k : ℤ) (hH : H.IsWeight k) (hG : G.IsWeight k)
    (f : V →ₗ[R] U)
    (hf : H.realHodge.hodge.Preserves G.realHodge.hodge ((f.baseChange ℝ).baseChange ℂ)) :
    CoefficientHodgeMorphism H G where
  linear := f
  preserves := (preserves_real_hodge_iff_components k hH hG f).mp hf

variable [Algebra R ℂ] [IsScalarTower R ℝ ℂ]

theorem preserves_hodge_iff_real (f : V →ₗ[R] U) :
    H.hodge.Preserves G.hodge (f.baseChange ℂ) ↔
      H.realHodge.hodge.Preserves G.realHodge.hodge ((f.baseChange ℝ).baseChange ℂ) := by
  constructor
  · intro hf p
    rintro y ⟨x,hx,rfl⟩
    have hc : CoefficientRealification.complexEquiv x∈H.hodge.step p := by
      change CoefficientRealification.complexEquiv.symm
        (CoefficientRealification.complexEquiv x)∈H.realHodge.hodge.step p
      simpa using hx
    have he := hf p ⟨CoefficientRealification.complexEquiv x,hc,rfl⟩
    change CoefficientRealification.complexEquiv.symm
      (f.baseChange ℂ (CoefficientRealification.complexEquiv x))∈G.realHodge.hodge.step p at he
    rw [CoefficientRealification.complexEquiv_symm_naturality] at he
    simpa using he
  · intro hf p
    rintro y ⟨x,hx,rfl⟩
    change CoefficientRealification.complexEquiv.symm (f.baseChange ℂ x)∈
      G.realHodge.hodge.step p
    rw [CoefficientRealification.complexEquiv_symm_naturality]
    exact hf p ⟨CoefficientRealification.complexEquiv.symm x,hx,rfl⟩

def ofFiltered (k : ℤ) (hH : H.IsWeight k) (hG : G.IsWeight k)
    (f : V →ₗ[R] U) (hf : H.hodge.Preserves G.hodge (f.baseChange ℂ)) :
    CoefficientHodgeMorphism H G :=
  ofRealFiltered k hH hG f ((preserves_hodge_iff_real f).mp hf)

end CoefficientHodgeMorphism
end CodexAIGC.MixedHodge

import CodexAIGCPetersSteenbrinkCh02Statements
import CodexAIGCPetersSteenbrinkCh05Sec01OpenCoverCechModules
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! Proof obligations in the construction of the refined Thom class.
The relative Cech complex is augmented; in codimension one its degree
zero contains ambient sections. The period is a product of residues. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped TensorProduct
namespace CodexAIGC.MixedHodge.PetersSteenbrink.ProofStatements.Ch02.Thom
open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open CodexAIGC.MixedHodge.PetersSteenbrink Ch02 Ch04
open CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec01

section RelativeCech
variable {T : TopCat} {I : Type} [LinearOrder I] (U : I → Opens T)
  (F : TopCat.Presheaf (ModuleCat ℂ) T)

def relativeCechTerm : ℕ → ModuleCat ℂ
  | 0 => F.obj (op ⊤)
  | n+1 => (orderedCechModuleComplex U ℂ F).X n

def relativeCechD : ∀ n, relativeCechTerm U F n ⟶ relativeCechTerm U F (n+1)
  | 0 => orderedCechModuleRestrictTop U ℂ F 0
  | n+1 => (orderedCechModuleComplex U ℂ F).d n (n+1)

theorem p2_38_augmented_d_squared (n : ℕ) :
    relativeCechD U F n ≫ relativeCechD U F (n+1) = 0 := by sorry

/-- Gamma(X,F) is in degree zero, Cech^0 in degree one. This is the
relative (mapping-fibre) convention, including the d=1 case. -/
def relativeCechComplex : CochainComplex (ModuleCat ℂ) ℕ :=
  CochainComplex.of (relativeCechTerm U F) (relativeCechD U F)
    (p2_38_augmented_d_squared U F)

theorem p2_38_top_cech_closed (d : ℕ) (hd : 0 < d)
    (e : I ≃ Fin d) (η : OrderedCechModuleCochain U ℂ F (d-1)) :
    orderedCechModuleD U ℂ F (d-1) η = 0 := by sorry

/-- Equality of cocycle classes is measured in the augmented complex.
For d=1 the primitive lies in ambient Gamma(X,F), not Cech^{-1}
of the unaugmented covering complex. -/
theorem p2_38_relative_coboundary (d : ℕ) (hd : 0 < d)
    (x y : (relativeCechComplex U F).cycles d) :
    (relativeCechComplex U F).homologyπ d x = (relativeCechComplex U F).homologyπ d y ↔
      ∃ b : (relativeCechComplex U F).X (d-1),
        (relativeCechComplex U F).d (d-1) d b =
          (relativeCechComplex U F).iCycles d x - (relativeCechComplex U F).iCycles d y := by sorry

end RelativeCech

section LogForms
variable (k A : Type) [Field k] [CommRing A] [Algebra k A]

def logarithmicWedge (d : ℕ) (f : Fin d → Aˣ) : AlgebraicForms k A d :=
  algebraicFormGenerator k A d (∏ j, ↑((f j)⁻¹)) (fun j => ↑(f j))

theorem p2_38_dlog_closed (d : ℕ) (f : Fin d → Aˣ) :
    algebraicExteriorDerivative k A d (logarithmicWedge k A d f) = 0 := by sorry

theorem p2_38_dlog_naturality {B : Type} [CommRing B] [Algebra k B]
    (a : A →ₐ[k] B) (d : ℕ) (f : Fin d → Aˣ) :
    algebraicFormsMap k a d (logarithmicWedge k A d f) =
      logarithmicWedge k B d (fun j => Units.map a.toMonoidHom (f j)) := by sorry
end LogForms

section Supports
variable {X : AnalyticManifold} (Z : ClosedAnalyticSupport X) (d : ℕ)

def isolatedForm (q : ℕ) : CochainComplex.Plus (NativeModuleSheaves.ModuleSheaf ℂ X.space) :=
  ⟨(HomologicalComplex.single _ (.up ℤ) (d : ℤ)).obj (holomorphicFormSheaf X q),
    ⟨d, by
      rw [CochainComplex.isStrictlyGE_iff]
      intro n hn
      exact HomologicalComplex.isZero_single_obj_X (.up ℤ) (d : ℤ)
        (holomorphicFormSheaf X q) n (by omega)⟩⟩

abbrev NextSupportedForm :=
  (supportedHypercohomology ℂ X.space Z.complement (2*(d : ℤ))).obj (isolatedForm d (d+1))

def dolbeaultOutgoing : SupportedDolbeaultClassSpace Z d ⟶ NextSupportedForm Z d :=
  (supportedHypercohomology ℂ X.space Z.complement (2*(d : ℤ))).map
    (ObjectProperty.homMk ((HomologicalComplex.single _ (.up ℤ) (d : ℤ)).map
      (((holomorphicDeRhamNat X).extendXIso ComplexShape.embeddingUpNat
        (rfl : ComplexShape.embeddingUpNat.f d = (d : ℤ))).hom ≫ holomorphicDifferential X d)))

theorem p2_38_projection_injective (hc : Z.HasPureCodimension d) :
    Function.Injective (refinedToDolbeault Z d) := by sorry

theorem p2_38_lift_iff_closed (hc : Z.HasPureCodimension d)
    (η : SupportedDolbeaultClassSpace Z d) :
    (∃! τ : RefinedSupportCohomology Z d, refinedToDolbeault Z d τ = η) ↔
      dolbeaultOutgoing Z d η = 0 := by sorry

/-- Comparison with the critical outgoing d1 kernel is essential;
the entire supported Dolbeault group is not asserted to lift. -/
theorem p2_38_projection_range (hc : Z.HasPureCodimension d) :
    LinearMap.range (refinedToDolbeault Z d).hom =
      LinearMap.ker (dolbeaultOutgoing Z d).hom := by sorry

end Supports

/-- Pullback of dz/z along the actual positively oriented unit circle
t |-> exp(it), with the derivative factor i exp(it) included. -/
def oneResidue : ℂ :=
  ∫ t in (0 : ℝ)..(2 * Real.pi),
    (Complex.exp (Complex.I * (t : ℂ)))⁻¹ *
      (Complex.I * Complex.exp (Complex.I * (t : ℂ)))

theorem p2_38_one_residue :
    oneResidue = (2 * Real.pi : ℂ) * Complex.I := by sorry

theorem p2_38_product_residue (d : ℕ) :
    (∏ _ : Fin d, oneResidue) =
      TateComplexLattice.period d := by sorry

end CodexAIGC.MixedHodge.PetersSteenbrink.ProofStatements.Ch02.Thom

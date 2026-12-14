import CodexAIGCPetersSteenbrinkCh02AffineDeRham
import CodexAIGCNativeComplexDerivedGlobalSectionsComputation
import Mathlib.AlgebraicGeometry.Scheme
import Mathlib.Algebra.Homology.Embedding.CochainComplex

/-! The algebraic de Rham complex and its hypercohomology used in §2.4,
obtained by sheafifying the exterior Kähler differential complexes. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch02

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace AlgebraicGeometry
open NativeModuleSheaves

variable (k : Type) [Field k] {S : Scheme.{0}}
variable (s : S ⟶ Scheme.Spec.obj (op (CommRingCat.of k)))

@[implicit_reducible] def sectionAlgebra (U : S.Opens) : Algebra k (S.presheaf.obj (op U)) :=
  ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ s.appTop ≫
    S.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op).hom.toAlgebra

/-- The restriction homomorphism over the ground field. -/
private def algebraicSectionRestriction {U V : S.Opens} (f : op U ⟶ op V) :
    letI := sectionAlgebra k s U
    letI := sectionAlgebra k s V
    (S.presheaf.obj (op U)) →ₐ[k] (S.presheaf.obj (op V)) := by
  letI := sectionAlgebra k s U
  letI := sectionAlgebra k s V
  exact { __ := (S.presheaf.map f).hom, commutes' := by sorry }

/-- On each open, take the exterior power of the actual module of Kähler
differentials of its functions. -/
def algebraicFormPresheaf (p : ℕ) :
    (S.Opens)ᵒᵖ ⥤ ModuleCat k where
  obj U :=
    letI := sectionAlgebra k s U.unop
    ModuleCat.of k (AlgebraicForms k (S.presheaf.obj U) p)
  map {U V} f := by
    letI := sectionAlgebra k s U.unop
    letI := sectionAlgebra k s V.unop
    exact ModuleCat.ofHom (algebraicFormsMap k (algebraicSectionRestriction k s f) p)
  map_id := by sorry
  map_comp := by sorry

def algebraicFormDifferential (p : ℕ) : algebraicFormPresheaf k s p ⟶ algebraicFormPresheaf k s (p+1) where
  app U :=
    letI := sectionAlgebra k s U.unop
    ModuleCat.ofHom (algebraicExteriorDerivative k (S.presheaf.obj U) p)
  naturality := by sorry

def algebraicDeRhamPresheaf : CochainComplex ((S.Opens)ᵒᵖ ⥤ ModuleCat k) ℕ :=
  CochainComplex.of (algebraicFormPresheaf k s) (algebraicFormDifferential k s) (by
    intro p
    apply NatTrans.ext
    funext U
    apply ModuleCat.hom_ext
    letI := sectionAlgebra k s U.unop
    exact algebraicExteriorDerivative_squared k (S.presheaf.obj U) p)

/-- The actual algebraic de Rham complex on the Zariski site. -/
def schemeDeRhamNat : CochainComplex (ModuleSheaf k (S : TopCat)) ℕ :=
  ((presheafToSheaf (Opens.grothendieckTopology (S : TopCat))
    (ModuleCat k)).mapHomologicalComplex (.up ℕ)).obj (algebraicDeRhamPresheaf k s)

def schemeDeRham : CochainComplex.Plus (ModuleSheaf k (S : TopCat)) :=
  ⟨(schemeDeRhamNat k s).extend ComplexShape.embeddingUpNat, ⟨0, inferInstance⟩⟩

/-- Relative algebraic de Rham cohomology with its actual k-module carrier. -/
def algebraicDeRhamCohomology (n : ℤ) : ModuleCat k :=
  let X : TopCat := S
  (nativeHypercohomologyFunctor k X n).obj
    ((CochainComplex.Plus.quasiIso (ModuleSheaf k X)).Q.obj (schemeDeRham k s))

end CodexAIGC.MixedHodge.PetersSteenbrink.Ch02

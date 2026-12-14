import CodexAIGCPetersSteenbrinkCh04Foundations
import CodexAIGCSubcomplexOfDegreeSubobjects
import CodexAIGCNativeSingleFilteredSheafRealization
import CodexAIGCRealComplexification

/-! Definition 2.21: the putative filtration in actual holomorphic
de Rham hypercohomology, using the degree truncations of the sheaf complex. -/

noncomputable section

namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch02

open CategoryTheory CategoryTheory.Limits
open Ch04 NativeModuleSheaves NativeSheafFilteredComplexData

/-- The holomorphic de Rham complex begins in degree zero. -/
def holomorphicDeRhamPlus (X : AnalyticManifold) :
    CochainComplex.Plus (ModuleSheaf ℂ X.space) :=
  ⟨holomorphicDeRham X, ⟨0, inferInstanceAs
    (CochainComplex.IsStrictlyGE
      ((holomorphicDeRhamNat X).extend ComplexShape.embeddingUpNat) 0)⟩⟩

/-- The actual stupid truncation \(\sigma^{\ge p}\Omega^\bullet_X\)
as a subobject of the holomorphic de Rham complex. -/
def deRhamTruncation (X : AnalyticManifold) (p : ℤ) :
    Subobject (holomorphicDeRham X) :=
  Classical.choose (CodexAIGC.SubcomplexOfDegreeSubobjects.exists_stupid_subcomplex
    (holomorphicDeRham X) p)

def filteredHolomorphicDeRham (X : AnalyticManifold) :
    SingleFilteredSheafComplex (X := X.space) where
  source := holomorphicDeRhamPlus X
  hodge := {
    step := deRhamTruncation X
    antitone := by
      intro p q hpq
      exact CodexAIGC.SubcomplexOfDegreeSubobjects.stupid_antitone p q hpq
        (deRhamTruncation X p) (deRhamTruncation X q)
        (Classical.choose_spec (CodexAIGC.SubcomplexOfDegreeSubobjects.exists_stupid_subcomplex
          (holomorphicDeRham X) p))
        (Classical.choose_spec (CodexAIGC.SubcomplexOfDegreeSubobjects.exists_stupid_subcomplex
          (holomorphicDeRham X) q))
    degree_lower := fun n => ⟨n, (Classical.choose_spec
      (CodexAIGC.SubcomplexOfDegreeSubobjects.exists_stupid_subcomplex
        (holomorphicDeRham X) n) n).1 le_rfl⟩
    degree_upper := fun n => ⟨n+1, (Classical.choose_spec
      (CodexAIGC.SubcomplexOfDegreeSubobjects.exists_stupid_subcomplex
        (holomorphicDeRham X) (n+1)) n).2 (by omega)⟩ }

/-- The image filtration on genuine holomorphic de Rham hypercohomology.
Each step is the range of the map induced by a truncation inclusion. -/
def putativeHodgeFiltration (X : AnalyticManifold) (k : ℤ) :
    DecreasingFiltration ℂ (hypercohomology ℂ X.space (holomorphicDeRhamPlus X) k) :=
  (filteredHolomorphicDeRham X).hypercohomologyHodge k

/-- A comparison identifies the complexification of the actual real Betti
group with actual holomorphic de Rham hypercohomology. -/
abbrev RealDeRhamComparison (X : AnalyticManifold) (k : ℤ) :=
  RealComplexification.Carrier (ordinaryCohomology ℝ X.space k) ≃ₗ[ℂ]
    hypercohomology ℂ X.space (holomorphicDeRhamPlus X) k

def bettiPutativeHodgeFiltration (X : AnalyticManifold) (k : ℤ)
    (e : RealDeRhamComparison X k) :
    DecreasingFiltration ℂ (RealComplexification.Carrier (ordinaryCohomology ℝ X.space k)) :=
  (putativeHodgeFiltration X k).comap e.toLinearMap e.injective

/-- Definition 2.21, given the Betti comparison identifying the real form.
The conjugation is the actual conjugation on the complexified real group. -/
def putativeHodgeSubspace (X : AnalyticManifold) (p q : ℤ)
    (e : RealDeRhamComparison X (p+q)) :
    Submodule ℂ (hypercohomology ℂ X.space (holomorphicDeRhamPlus X) (p+q)) :=
  let F := bettiPutativeHodgeFiltration X (p+q) e
  (F.step p ⊓ RealComplexification.conjSubmodule (F.step q)).map e.toLinearMap

/-- The transversality condition used in Proposition 2.27. -/
def IsPutativeHodgeTransverse (X : AnalyticManifold) (k : ℤ)
    (e : RealDeRhamComparison X k) : Prop :=
  let F := bettiPutativeHodgeFiltration X k e
  ∀ p q : ℤ, p+q = k → F.step p ⊓ RealComplexification.conjSubmodule (F.step (q+1)) = ⊥

end CodexAIGC.MixedHodge.PetersSteenbrink.Ch02


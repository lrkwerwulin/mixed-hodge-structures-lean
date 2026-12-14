import CodexAIGCFiltrationEOneCohomology
import CodexAIGCGradedFiltrationComplex

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.BifilteredCochainComplex
open CategoryTheory
variable {K : Type*} [Field K] (C : BifilteredCochainComplex K)

theorem filtrationSpectral_weight_step (p i : ℤ) :
    (C.filtrationSpectralComplex.weight i).step (-p) = (C.filtration i).step p := by
  change (C.filtration i).step (-(-p)) = _
  rw [neg_neg]

theorem filtrationSpectral_weight_predecessor_step (p i : ℤ) :
    (C.filtrationSpectralComplex.weight i).step (-p-1) = (C.filtration i).step (p+1) := by
  change (C.filtration i).step (-(-p-1)) = _
  congr 1
  omega

def filtrationSpectralGradedTermEquiv (p i : ℤ) :
    (C.filtrationSpectralComplex.weightGraded (-p)).X i ≃ₗ[K]
      (C.gradedFiltrationComplex p).complex.X i :=
  subspacePairCast _ _ _ _ (C.filtrationSpectral_weight_step p i)
    (C.filtrationSpectral_weight_predecessor_step p i)

theorem filtrationSpectralGradedTermEquiv_class (p i : ℤ)
    (x : (C.filtrationSpectralComplex.weight i).step (-p)) :
    C.filtrationSpectralGradedTermEquiv p i (gradedClass _ _ x) =
      gradedClass ((C.filtration i).step p) ((C.filtration i).step (p+1))
        (LinearEquiv.cast (R := K) (M := fun S : Submodule K (C.complex.X i) => S) (C.filtrationSpectral_weight_step p i) x) :=
  subspacePairCast_class _ _ _ _ _ _ x

def filtrationSpectralGradedComplexIso (p : ℤ) :
    C.filtrationSpectralComplex.weightGraded (-p) ≅ (C.gradedFiltrationComplex p).complex :=
  HomologicalComplex.Hom.isoOfComponents
    (fun i => (C.filtrationSpectralGradedTermEquiv p i).toModuleIso) (by
      intro i j hij
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro t
      obtain ⟨x,rfl⟩ := ((C.filtrationSpectralComplex.weight i).gradedDenominator (-p)).mkQ_surjective t
      let xi := LinearEquiv.cast (R := K) (M := fun S : Submodule K (C.complex.X i) => S) (C.filtrationSpectral_weight_step p i) x
      let y : (C.filtrationSpectralComplex.weight j).step (-p) :=
        ⟨(C.complex.d i j).hom x.val,
          C.filtrationSpectralComplex.weight_preserves i j (-p) ⟨x.val,x.property,rfl⟩⟩
      have hy : LinearEquiv.cast (R := K) (M := fun S : Submodule K (C.complex.X j) => S) (C.filtrationSpectral_weight_step p j) y =
          C.subcomplexDifferential p i j xi := by
        apply Subtype.ext
        rw [subspaceCast_val]
        change (C.complex.d i j).hom x.val = (C.complex.d i j).hom xi.val
        rw [subspaceCast_val]
      symm
      change (C.filtrationSpectralGradedTermEquiv p j)
          (C.filtrationSpectralComplex.gradedDifferential (-p) i j (gradedClass _ _ x)) =
        ((C.gradedFiltrationComplex p).complex.d i j).hom
          ((C.filtrationSpectralGradedTermEquiv p i) (gradedClass _ _ x))
      rw [WeightedCochainComplex.gradedDifferential_class,
        C.filtrationSpectralGradedTermEquiv_class,C.filtrationSpectralGradedTermEquiv_class]
      change gradedClass _ _ (LinearEquiv.cast (R := K) (M := fun S : Submodule K (C.complex.X j) => S) (C.filtrationSpectral_weight_step p j) y) =
        ((C.gradedFiltrationComplex p).complex.d i j).hom (gradedClass _ _ xi)
      rw [hy]
      exact (C.gradedFiltrationComplex_differential_mk p i j xi).symm)

end CodexAIGC.MixedHodge.BifilteredCochainComplex

import CodexAIGCComplexSmoothOpenRestriction
import CodexAIGCComplexSmoothGodementComparison
import CodexAIGCDirectImageLocalAcyclicity

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory CategoryTheory.Limits TopologicalSpace HomologicalComplex
open scoped Manifold ContDiff

namespace CodexAIGC.ComplexSmoothRestrictedAcyclicity

open MixedHodge.NativeModuleSheaves MixedHodge.PetersSteenbrink.Ch04

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M] [I.Boundaryless]
  [FiniteDimensional ℝ E] [T2Space M]

private abbrev restrictTo (W : Opens M) :=
  TopCat.Sheaf.pullback (ModuleCat ℂ) (Opens.inclusion' (X := TopCat.of M) W)

private def sheafifiedIso {N : Type} [TopologicalSpace N] [ChartedSpace H N]
    [IsManifold I ∞ N] (p : ℕ) :
    (ComplexSmoothAugmentation.sheafComplex (M := N) I).X p ≅
      ComplexSmoothGammaAcyclic.rawSheaf (M := N) I p :=
  asIso ((sheafificationAdjunction (Opens.grothendieckTopology (TopCat.of N))
    (ModuleCat ℂ)).counit.app (ComplexSmoothGammaAcyclic.rawSheaf I p))

/-- The terms of the smooth complex are acyclic on open submanifolds. -/
theorem terms (W : Opens M) [SigmaCompactSpace W] (n : ℤ) :
    NativeGlobalSectionsAcyclic ℂ (TopCat.of W)
      ((restrictTo W).obj ((ComplexSmoothGodementComparison.plus (M := M) I).obj.X n)) := by
  let F := restrictTo W
  by_cases hn : 0 ≤ n
  · have he : ComplexShape.embeddingUpNat.f n.toNat = n := by
      change (n.toNat : ℤ) = n
      omega
    let K := ComplexSmoothAugmentation.sheafComplex (M := M) I
    let e := K.extendXIso ComplexShape.embeddingUpNat he
    apply nativeGlobalSectionsAcyclic_of_iso ℂ (TopCat.of W) ?_
      (ComplexSmoothGammaAcyclic.globalSectionsAcyclic (M := W) I n.toNat)
    exact sheafifiedIso (N := W) I n.toNat ≪≫
      (ComplexSmoothOpenRestriction.rawIso I W n.toNat).symm ≪≫
      F.mapIso ((sheafifiedIso (N := M) I n.toNat).symm ≪≫ e.symm)
  · letI : F.IsLeftAdjoint :=
      (TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat ℂ)
        (Opens.inclusion' (X := TopCat.of M) W)).isLeftAdjoint
    apply nativeGlobalSectionsAcyclic_of_isZero
    apply F.map_isZero
    exact (ComplexSmoothAugmentation.sheafComplex I).isZero_extend_X
      ComplexShape.embeddingUpNat n (by
        intro p hp
        change (p : ℤ) = n at hp
        omega)

/-- For a finite-dimensional second-countable smooth manifold, the smooth
complex computes its derived direct image along a continuous map. -/
theorem directImage {T : TopCat} [SecondCountableTopology M] (f : TopCat.of M ⟶ T) :
    QuasiIso (directImageToDerived ℂ f (ComplexSmoothGodementComparison.plus I)) := by
  apply DirectImageLocalAcyclicity.quasiIso
  intro x V hx
  refine ⟨V,hx,le_rfl,?_⟩
  intro n
  let W : Opens M := Opens.comap f.hom V
  letI : LocallyCompactSpace H := I.locallyCompactSpace
  letI : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  letI : LocallyCompactSpace W := W.isOpen.locallyCompactSpace
  letI : SigmaCompactSpace W := inferInstance
  exact terms I W n

#print axioms terms
#print axioms directImage

end CodexAIGC.ComplexSmoothRestrictedAcyclicity

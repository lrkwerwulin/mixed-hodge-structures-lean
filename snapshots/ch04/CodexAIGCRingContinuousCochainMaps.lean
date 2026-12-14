import CodexAIGCRingGlobalSheafificationQuasiIso

/-! Actual continuous pullback preserves the locally-zero subcomplex.
The induced quotient map is selected by its cokernel projection formula.
This does not identify a transported map with the chapter ordinary pullback. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite TopologicalSpace

namespace CodexAIGC.MixedHodge.RingContinuousSingular
open ContinuousSingular NativeSingularCochains
variable (R : Type) [CommRing R] {X Y Z : TopCat.{0}}

theorem coefficientContinuousCochainComplex_eq_functor (X : TopCat.{0}) :
    coefficientContinuousCochainComplex R (M := X) =
      (continuousCochainFunctor R).obj (op X) := rfl

def continuousRawPullback (f : X ⟶ Y) :
    coefficientContinuousCochainComplex R (M := Y) ⟶
      coefficientContinuousCochainComplex R (M := X) :=
  (continuousCochainFunctor R).map f.op

theorem continuousRawPullback_eq_open (f : X ⟶ Y) :
    continuousRawPullback R f =
      openContinuousCochainPullback R f.hom f.hom.continuous := rfl

theorem continuousRawPullback_id (X : TopCat.{0}) :
    continuousRawPullback R (𝟙 X) = 𝟙 _ :=
  (continuousCochainFunctor R).map_id (op X)

theorem continuousRawPullback_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    continuousRawPullback R (f ≫ g) =
      continuousRawPullback R g ≫ continuousRawPullback R f :=
  (continuousCochainFunctor R).map_comp g.op f.op

theorem continuousRawPullback_homology_homotopy {f g : X ⟶ Y}
    (H : TopCat.Homotopy f g) (n : ℕ) :
    homologyMap (continuousRawPullback R f) n =
      homologyMap (continuousRawPullback R g) n :=
  (continuousCochainHomotopy R H).homologyMap_eq n

theorem continuousRawPullback_locallyZero (f : X ⟶ Y) (n : ℕ)
    (φ : (coefficientContinuousCochainComplex R (M := Y)).X n)
    (hφ : φ ∈ locallyZeroContinuousCochains R (M := Y) n) :
    ((continuousRawPullback R f).f n).hom φ ∈
      locallyZeroContinuousCochains R (M := X) n := by
  change IsLocallyZeroContinuousCochain R n φ at hφ
  change IsLocallyZeroContinuousCochain R n _
  rw [locallyZeroContinuousCochain_iff_simplex_neighborhoods R] at hφ ⊢
  intro x
  obtain ⟨U, hxU, hU⟩ := hφ (f x)
  refine ⟨(Opens.map f).obj U, hxU, ?_⟩
  intro τ hτ
  change ((openContinuousChainMap R f.hom f.hom.continuous).f n).hom.dualMap φ
    (simplexGenerator (continuousNativeSet X) n τ) = 0
  rw [openContinuousCochainPullback_generator R]
  apply hU ((TopCat.toSSet.map f).app _ τ)
  exact hτ

def locallyZeroContinuousPullback (f : X ⟶ Y) :
    locallyZeroContinuousCochainComplex R (M := Y) ⟶
      locallyZeroContinuousCochainComplex R (M := X) where
  f n := ModuleCat.ofHom
    ((((continuousRawPullback R f).f n).hom.comp
      (locallyZeroContinuousCochains R (M := Y) n).subtype).codRestrict
        (locallyZeroContinuousCochains R (M := X) n)
          (fun φ => continuousRawPullback_locallyZero R f n φ.val φ.property))
  comm' i j _ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro φ
    apply Subtype.ext
    exact ConcreteCategory.congr_hom ((continuousRawPullback R f).comm i j) φ.val

theorem locallyZeroContinuousPullback_inclusion (f : X ⟶ Y) :
    locallyZeroContinuousPullback R f ≫ locallyZeroContinuousCochainInclusion R (M := X) =
      locallyZeroContinuousCochainInclusion R (M := Y) ≫ continuousRawPullback R f := by
  apply HomologicalComplex.hom_ext
  intro n
  rfl

def locallyZeroCochainQuotientPullback (f : X ⟶ Y) :
    locallyZeroCochainQuotient R (M := Y) ⟶ locallyZeroCochainQuotient R (M := X) :=
  cokernel.map (locallyZeroContinuousCochainInclusion R (M := Y))
    (locallyZeroContinuousCochainInclusion R (M := X))
      (locallyZeroContinuousPullback R f) (continuousRawPullback R f)
        (locallyZeroContinuousPullback_inclusion R f).symm

theorem locallyZeroCochainQuotientPullback_projection (f : X ⟶ Y) :
    cokernel.π (locallyZeroContinuousCochainInclusion R (M := Y)) ≫
        locallyZeroCochainQuotientPullback R f =
      continuousRawPullback R f ≫
        cokernel.π (locallyZeroContinuousCochainInclusion R (M := X)) :=
  cokernel.π_desc _ _ _

end CodexAIGC.MixedHodge.RingContinuousSingular

#print axioms CodexAIGC.MixedHodge.RingContinuousSingular.coefficientContinuousCochainComplex_eq_functor
#print axioms CodexAIGC.MixedHodge.RingContinuousSingular.continuousRawPullback_eq_open
#print axioms CodexAIGC.MixedHodge.RingContinuousSingular.continuousRawPullback_comp
#print axioms CodexAIGC.MixedHodge.RingContinuousSingular.continuousRawPullback_homology_homotopy
#print axioms CodexAIGC.MixedHodge.RingContinuousSingular.continuousRawPullback_locallyZero
#print axioms CodexAIGC.MixedHodge.RingContinuousSingular.locallyZeroContinuousPullback_inclusion
#print axioms CodexAIGC.MixedHodge.RingContinuousSingular.locallyZeroCochainQuotientPullback_projection

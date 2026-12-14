import CodexAIGCFieldDualBaseChangeInjective
import CodexAIGCOrdinaryFieldCoefficientFinite

/-! The specified ordinary coefficient mate is injective in every degree over
a field extension. Finiteness is needed only for its surjectivity. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory HomologicalComplex Opposite TopologicalSpace
open scoped Simplicial TensorProduct ChangeOfRings

namespace CodexAIGC.OrdinaryFieldCoefficientMono

open MixedHodge MixedHodge.NativeModuleSheaves MixedHodge.NativeSingularCochains
open MixedHodge.ContinuousSingular MixedHodge.RingContinuousSingular
open MixedHodge.PetersSteenbrink.Ch04 MixedHodge.Comparison
open RingCochainCoefficient NativeDualScalarExtension

variable (R S : Type) [Field R] [Field S] [Algebra R S]

private theorem mate_mono (V : ModuleCat R) : Mono (mate R S V) := by
  rw [ModuleCat.mono_iff_injective]
  exact (Module.Dual.congr (NativeScalarExtension.tensorEquiv (S := S) V).symm).injective.comp
    ((FieldDualBaseChange.injective R S V).comp
      (NativeScalarExtension.tensorEquiv (S := S) (dual R V)).injective)

private theorem dualHomology_mono (C : ChainComplex (ModuleCat R) ℕ) (n : ℕ) :
    Mono (homologyMap (FieldChainDualScalarCohomology.map R S C) n) := by
  let F := moduleDualFunctor R ⋙ extension R S
  let G := (extension R S).op ⋙ moduleDualFunctor S
  let T := C.op.sc n
  let τ := FieldChainDualScalarCohomology.scalarTransformation R S
  letI : Mono (τ.app T.homology) := mate_mono R S (unop T.homology)
  let hf : (algebraMap R S).Flat := RingHom.flat_algebraMap_iff.mpr Module.Flat.of_free
  letI := extendScalars_preservesHomology (algebraMap R S) hf
  letI : ((extension R S).op).PreservesHomology := by
    apply Functor.preservesHomology_of_map_exact
    intro A hA
    exact (hA.unop.map (extension R S)).op
  letI : F.PreservesHomology := by
    apply Functor.preservesHomology_of_map_exact
    intro A hA
    exact (hA.map (moduleDualFunctor R)).map (extension R S)
  letI : G.PreservesHomology := by
    apply Functor.preservesHomology_of_map_exact
    intro A hA
    exact (hA.map (extension R S).op).map (moduleDualFunctor S)
  have h := ShortComplex.homologyMap_mapNatTrans (F := F) (G := G) T τ
  change homologyMap (FieldChainDualScalarCohomology.map R S C) n =
    (T.mapHomologyIso F).hom ≫ τ.app T.homology ≫ (T.mapHomologyIso G).inv at h
  rw [h]
  infer_instance

private theorem simplicial_mono (K : SSet.{0}) (n : ℕ) :
    Mono (homologyMap (SimplicialDualScalarMap.map R S K) n) := by
  let C := SimplicialChainScalarExtension.chains K R
  let e := SimplicialChainScalarExtension.iso R S K
  letI := dualHomology_mono R S C n
  letI : IsIso (dualChainMap e.inv) := ⟨⟨dualChainMap e.hom,
    by rw [← dualChainMap_comp, e.hom_inv_id, dualChainMap_id],
    by rw [← dualChainMap_comp, e.inv_hom_id, dualChainMap_id]⟩⟩
  unfold SimplicialDualScalarMap.map
  rw [homologyMap_comp]
  infer_instance

private abbrev σ := algebraMap R S
private abbrev L := ModuleCat.extendScalars (σ R S)

private theorem natural_adjoint (T : TopCat.{0}) :
    complexAdjoint (ModuleCat.extendRestrictScalarsAdj (σ R S)) (.up ℕ)
        ((singular (σ R S)).app (op T)) =
      SimplicialDualScalarMap.map R S (TopCat.toSSet.obj T) :=
  SimplicialCoefficientAdjointNormalization.adjoint R S (TopCat.toSSet.obj T)


theorem raw (T : TopCat.{0}) (hf : (σ R S).Flat) (k : ℤ) :
    Mono (integerRawCoefficientMate (σ R S) T k) := by
  let C := coefficientContinuousCochainComplex R (M := T)
  let D := coefficientContinuousCochainComplex S (M := T)
  let e := ComplexShape.embeddingUpNat
  cases k with
  | ofNat n =>
      let K := TopCat.toSSet.obj T
      let a := SimplicialDualScalarMap.map R S K
      have hn : e.f n = (n : ℤ) := rfl
      letI := simplicial_mono R S K n
      have hm := extendHomologyIso_hom_naturality a e hn
      letI : Mono (homologyMap (extendMap a e) (n : ℤ)) := by
        haveI : Mono (homologyMap (extendMap a e) (n : ℤ) ≫
            (D.extendHomologyIso e hn).hom) := by
          rw [hm]
          infer_instance
        constructor
        intro Z g h equation
        apply (cancel_mono (homologyMap (extendMap a e) (n : ℤ) ≫
          (D.extendHomologyIso e hn).hom)).mp
        simpa only [← Category.assoc] using
          congrArg (fun f => f ≫ (D.extendHomologyIso e hn).hom) equation
      letI := extendScalars_preservesHomology (σ R S) hf
      have h := NativeScalarHomologyMate.adjoint (σ R S) hf (.up ℤ)
        (integerRawCoefficient (σ R S) T) (n : ℤ)
      change integerRawCoefficientMate (σ R S) T (n : ℤ) = _ at h
      rw [integerRawCoefficient, ScalarAdjointExtension.adjoint,
        natural_adjoint, homologyMap_comp] at h
      exact h.symm ▸ (inferInstance : Mono _)
  | negSucc n =>
      have hz (q : ℕ) : e.f q ≠ Int.negSucc n := by
        change (q : ℤ) ≠ Int.negSucc n
        omega
      have hC := ((C.extend e).sc (Int.negSucc n)).isZero_homology_of_isZero_X₂
        (C.isZero_extend_X e (Int.negSucc n) hz)
      exact ((L R S).map_isZero hC).mono _

theorem ordinary (T : TopCat.{0}) [MetrizableSpace T] (hLC : LocallyContractibleSpace T)
    (hf : (σ R S).Flat) (k : ℤ) : Mono (ordinaryCoefficientComparison T (σ R S) hf k) := by
  let eR := rawCohomologyIsoOrdinary R hLC k
  let eS := rawCohomologyIsoOrdinary S hLC k
  letI := raw R S T hf k
  let a := (L R S).map eR.hom
  let b := ordinaryCoefficientComparison T (σ R S) hf k
  have h : a ≫ b = integerRawCoefficientMate (σ R S) T k ≫ eS.hom :=
    rawCohomologyIsoOrdinary_coefficient (σ R S) T hLC hf k
  letI : Mono (a ≫ b) := h.symm ▸ inferInstance
  have hmono : Mono ((asIso a).inv ≫ (a ≫ b)) := inferInstance
  have he : (asIso a).inv ≫ (a ≫ b) = b := by
    change (asIso a).inv ≫ (asIso a).hom ≫ b = b
    exact (asIso a).inv_hom_id_assoc b
  change Mono b
  exact he ▸ hmono

/-- Finiteness of the actual ordinary cohomology over the extension field
implies finiteness of the original ordinary cohomology. -/
theorem ordinary_finite_of_extended (T : TopCat.{0}) [MetrizableSpace T]
    (hLC : LocallyContractibleSpace T) (hf : (σ R S).Flat) (k : ℤ)
    [Module.Finite S (ordinaryCohomology S T k)] :
    Module.Finite R (ordinaryCohomology R T k) := by
  let V := ordinaryCohomology R T k
  let f := ordinaryCoefficientComparison T (σ R S) hf k
  letI : Mono f := ordinary R S T hLC hf k
  letI : Module.Finite S ((L R S).obj V) :=
    Module.Finite.of_injective f.hom ((ModuleCat.mono_iff_injective f).mp inferInstance)
  letI : Module.Finite S (S ⊗[R] V) :=
    Module.Finite.equiv (NativeScalarExtension.tensorEquiv (S := S) V)
  let basis := Module.Free.chooseBasis R V
  let extended := (TensorProduct.isBaseChange R V S).basis basis
  letI : Finite (Module.Free.ChooseBasisIndex R V) := Module.Finite.finite_basis extended
  exact Module.Finite.of_basis basis

end CodexAIGC.OrdinaryFieldCoefficientMono

#print axioms CodexAIGC.OrdinaryFieldCoefficientMono.raw
#print axioms CodexAIGC.OrdinaryFieldCoefficientMono.ordinary
#print axioms CodexAIGC.OrdinaryFieldCoefficientMono.ordinary_finite_of_extended

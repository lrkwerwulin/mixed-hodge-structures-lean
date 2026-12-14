import CodexAIGCStacksSpecQuasicoherentTilde
import CodexAIGCStacksTildeBasicOpenRestriction
import Mathlib.Algebra.Category.ModuleCat.EpiMono
import Mathlib.RingTheory.Localization.Finiteness

/-! The finite-type direction of Stacks 01PB, following the finite
standard-open cover proof of AxiomMath/Stacks
StacksFrontier/AlgebraicGeometry/Modules/TildeFiniteness.lean. -/

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory TopologicalSpace
open AlgebraicGeometry.Scheme.Modules
open scoped TensorProduct ChangeOfRings

universe u

namespace CodexAIGC.Stacks.AffineModules

/-- Finite generating sections of an associated sheaf give a finite
module, by reflecting the quotient of the free module. -/
theorem moduleFinite_of_generatingSections_of_tilde {R : CommRingCat.{u}} (N : ModuleCat.{u} R)
    (G : (tilde N).GeneratingSections) [Finite G.I] : Module.Finite R N := by
  let f := (tildeFinsupp (R := R) G.I).hom ≫ G.π
  let q := (tilde.functor R).preimage f
  letI : Epi G.π := G.epi
  letI : Epi ((tilde.functor R).map q) := by
    rw [Functor.map_preimage]
    dsimp only [f]
    infer_instance
  letI : Epi q := (tilde.functor R).epi_of_epi_map
    (show Epi ((tilde.functor R).map q) from inferInstance)
  exact Module.Finite.of_surjective q.hom ((ModuleCat.epi_iff_surjective q).mp inferInstance)

set_option maxHeartbeats 7900000 in
/-- Global sections of a finite-type quasi-coherent sheaf on a spectrum
are finite over the actual coordinate ring. -/
theorem finite_moduleSpecΓ_of_isFiniteType {R : CommRingCat.{u}} (M : (Spec R).Modules)
    [M.IsQuasicoherent] [M.IsFiniteType] :
    Module.Finite R ((moduleSpecΓFunctor (R := R)).obj M) := by
  let N := (moduleSpecΓFunctor (R := R)).obj M
  letI : IsIso M.fromTildeΓ := isIso_fromTildeΓ_of_isQuasicoherent M
  let e := asIso M.fromTildeΓ
  obtain ⟨q, hq⟩ := SheafOfModules.IsFiniteType.exists_localGeneratorsData M
  obtain ⟨ι, _, g, k, hcov, hle⟩ := exists_finite_standardOpen_subcover q.X q.coversTop
  have hs : Ideal.span (Set.range g) = ⊤ := PrimeSpectrum.iSup_basicOpen_eq_top_iff.mp hcov
  apply Module.Finite.of_localizationSpan (Set.range g) hs
  rintro ⟨_, j, rfl⟩
  let r := g j
  let A := Localization.Away r
  let φ : R ⟶ CommRingCat.of A := CommRingCat.ofHom (algebraMap R A)
  let ψ := Spec.map φ
  let G := q.generators (k j)
  letI : Finite G.I := (hq.isFiniteType (k j)).finite
  obtain ⟨G', hG'⟩ := exists_finite_generatingSections_restrict_standardOpen (q.X (k j)) r
    (hle j) M G
  let t : M.restrict ψ ≅ tilde (ModuleCat.of A (LocalizedModule.Away r N)) :=
    (restrictFunctor ψ).mapIso e.symm ≪≫
      (restrictFunctorIsoPullback ψ).app (tilde N) ≪≫
      (pullbackTildeIso R (CommRingCat.of A) φ).app N ≪≫
      (tilde.functor (CommRingCat.of A)).mapIso
        (extendScalarsAlgebraMapIsoTensor (A := A) N ≪≫
          (LocalizedModule.equivTensorProduct (Submonoid.powers r) N).symm.toModuleIso)
  let G'' := G'.ofEpi t.hom
  letI : Finite G''.I := hG'
  exact moduleFinite_of_generatingSections_of_tilde _ G''

end CodexAIGC.Stacks.AffineModules

#print axioms CodexAIGC.Stacks.AffineModules.moduleFinite_of_generatingSections_of_tilde
#print axioms CodexAIGC.Stacks.AffineModules.finite_moduleSpecΓ_of_isFiniteType


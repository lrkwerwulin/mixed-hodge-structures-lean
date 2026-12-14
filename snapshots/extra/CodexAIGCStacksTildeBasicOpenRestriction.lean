import CodexAIGCStacksAffineTildePullback
import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
import Mathlib.RingTheory.Localization.BaseChange

/-! The restriction of an associated sheaf to a principal open is the
associated sheaf of the localized module. Its localized basis gives
the free sheaf on the same open. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory CommRingCat TopologicalSpace
open AlgebraicGeometry.Scheme.Modules
open scoped TensorProduct ChangeOfRings

universe u

namespace CodexAIGC.Stacks

/-- Bundled scalar extension along an algebra map is the usual
tensor product with the algebra action on its left factor. -/
def extendScalarsAlgebraMapIsoTensor {R A : Type u} [CommRing R] [CommRing A]
    [Algebra R A] (M : ModuleCat R) :
    (ModuleCat.extendScalars (algebraMap R A)).obj M ≅ ModuleCat.of A (A ⊗[R] M) := by
  let eA : ((ModuleCat.restrictScalars (algebraMap R A)).obj (ModuleCat.of A A)) ≃ₗ[R] A :=
    { Equiv.refl A with
      map_add' := fun _ _ => rfl
      map_smul' := fun r x => by
        let y : A := x
        change algebraMap R A r * y = r • y
        exact (Algebra.smul_def r y).symm }
  let eR := TensorProduct.congr eA (LinearEquiv.refl R M)
  let e : ((ModuleCat.extendScalars (algebraMap R A)).obj M) ≃ₗ[A] (A ⊗[R] M) :=
    { eR.toAddEquiv with
      map_smul' := fun a x => by
        induction x using TensorProduct.induction_on with
        | zero => simp
        | tmul b m => rfl
        | add x y hx hy =>
          change eR (a • x) = a • eR x at hx
          change eR (a • y) = a • eR y at hy
          change eR (a • (x + y)) = a • eR (x + y)
          simp only [smul_add, map_add, hx, hy] }
  exact e.toModuleIso

/-- The canonical scheme isomorphism of the basic open with the
spectrum of the localization transports the restriction to the
associated sheaf of the actual localized module. -/
def tilde_restrict_basicOpen_away_iso {R : CommRingCat.{u}} (M : ModuleCat R) (a : R) :
    (Scheme.Modules.pullback (basicOpenIsoSpecAway a).inv).obj
      ((tilde M).restrict (Scheme.Opens.ι (X := Spec R) (PrimeSpectrum.basicOpen a))) ≅
      tilde (ModuleCat.of (Localization.Away a) (LocalizedModule.Away a M)) := by
  let W : (Spec R).Opens := PrimeSpectrum.basicOpen a
  let e := basicOpenIsoSpecAway a
  let A := Localization.Away a
  let n : R ⟶ CommRingCat.of A := CommRingCat.ofHom (algebraMap R A)
  have he : e.inv ≫ W.ι = Spec.map n := by
    exact IsOpenImmersion.isoOfRangeEq_inv_fac _ _ _
  let E := (pullback e.inv).mapIso ((restrictFunctorIsoPullback W.ι).app (tilde M)) ≪≫
    (pullbackComp e.inv W.ι).app (tilde M) ≪≫
    (pullbackCongr he).app (tilde M) ≪≫ (pullbackTildeIso R (CommRingCat.of A) n).app M
  exact E ≪≫ (tilde.functor (CommRingCat.of A)).mapIso
    (extendScalarsAlgebraMapIsoTensor (A := A) M ≪≫
      (LocalizedModule.equivTensorProduct (Submonoid.powers a) M).symm.toModuleIso)

/-- A basis on the localization gives a free restriction on the actual
basic open. -/
theorem tilde_restrict_basicOpen_free_of_basis {R : CommRingCat.{u}} (M : ModuleCat R) (a : R)
    (r : ℕ) (b : Module.Basis (Fin r) (Localization.Away a) (LocalizedModule.Away a M)) :
    Nonempty ((tilde M).restrict
      (Scheme.Opens.ι (X := Spec R) (PrimeSpectrum.basicOpen a)) ≅
      SheafOfModules.free.{u} (ULift.{u} (Fin r))) := by
  let W : (Spec R).Opens := PrimeSpectrum.basicOpen a
  let e := basicOpenIsoSpecAway a
  let A := Localization.Away a
  let G := (tilde M).restrict W.ι
  letI : (Opens.map e.hom.base).IsEquivalence :=
    inferInstanceAs (Opens.mapMapIso (asIso e.hom.base)).functor.IsEquivalence
  let basis := b.reindex Equiv.ulift.symm
  let eG := tilde_restrict_basicOpen_away_iso M a ≪≫
    (tilde.functor (CommRingCat.of A)).mapIso basis.repr.toModuleIso ≪≫
    tildeFinsupp (R := CommRingCat.of A) (ULift.{u} (Fin r))
  exact ⟨((pullbackId W).app G).symm ≪≫ (pullbackCongr e.hom_inv_id.symm).app G ≪≫
    ((pullbackComp e.hom e.inv).app G).symm ≪≫ (pullback e.hom).mapIso eG ≪≫
    SheafOfModules.pullbackObjFreeIso e.hom.toRingCatSheafHom (ULift.{u} (Fin r))⟩

end CodexAIGC.Stacks

#print axioms CodexAIGC.Stacks.extendScalarsAlgebraMapIsoTensor
#print axioms CodexAIGC.Stacks.tilde_restrict_basicOpen_away_iso
#print axioms CodexAIGC.Stacks.tilde_restrict_basicOpen_free_of_basis

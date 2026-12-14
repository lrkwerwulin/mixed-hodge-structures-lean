import CodexAIGCKoszulSheafDifferential
import CodexAIGCKoszulBottomPresheafIso
import CodexAIGCKoszulPresheafInteriorIso
import CodexAIGCKoszulGlobalExponential

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite MonoidalCategory
open scoped TensorProduct

namespace CodexAIGC.KoszulSheafCohomology

open MixedHodge.PetersSteenbrink.Ch04 MixedHodge.NativeModuleSheaves
open KoszulSheafDifferential KoszulCohomologyNaturality

variable {X : AnalyticManifold}

abbrev target (D : SimpleNormalCrossingDivisor X) (a q : ℕ) :=
  (sheafify X).obj (presheafTerm (kernel (exponentialRationalSheaf D)).obj
    (cokernel (exponentialRationalSheaf D)).obj a q)

def coefficients (D : SimpleNormalCrossingDivisor X) (a q : ℕ) :
    (sheafify X).obj (presheafTerm (kernel (KoszulRationalExponential.raw D))
      (cokernel (KoszulRationalExponential.raw D)) a q) ≅ target D a q := by
  let F := sheafify X
  let H := sheafToPresheaf (Opens.grothendieckTopology X.space) (ModuleCat ℚ)
  let f := KoszulRationalExponential.raw D
  let k := H.mapIso (KoszulRationalExponential.kernelSheafIso D)
  let c := H.mapIso (KoszulRationalExponential.cokernelSheafIso D)
  refine presheafTermUnitIso (kernel f) (cokernel f) a q ≪≫ F.mapIso ?_
  refine NatIso.ofComponents (fun U => tensorIso
    ((SymmetricPowerStalk.power a).mapIso (k.app U))
    ((ExteriorPowerStalk.power q).mapIso (c.app U))) ?_
  intro U V j
  exact (presheafTermMap k.hom c.hom a q).naturality j

private def homologyCokernel {C : Type*} [Category C] [Abelian C] (S : ShortComplex C)
    (h : S.g = 0) : S.homology ≅ cokernel S.f := by
  haveI : IsIso (kernel.ι S.g) := by rw [h]; infer_instance
  exact S.homologyIsoCokernelLift ≪≫
    cokernel.mapIso _ S.f (Iso.refl _) (asIso (kernel.ι S.g)) (by simp)

private def homologyKernel {C : Type*} [Category C] [Abelian C] (S : ShortComplex C)
    (h : S.f = 0) : S.homology ≅ kernel S.g := by
  haveI : IsIso (cokernel.π S.f) := by rw [h]; infer_instance
  exact S.homologyIsoKernelDesc ≪≫
    kernel.mapIso _ S.g (asIso (cokernel.π S.f)).symm (Iso.refl _) (by
      apply (cancel_epi (cokernel.π S.f)).1
      simp)

private theorem belowZero (D : SimpleNormalCrossingDivisor X) (p : ℕ) :
    IsZero ((koszulComplex D p).X (-1)) :=
  (koszulModel D p).complex.isZero_extend_X ComplexShape.embeddingUpNat (-1)
    (fun n h => by change (n : ℤ) = -1 at h; omega)

private theorem above (D : SimpleNormalCrossingDivisor X) (p q : ℕ) (h : p < q) :
    IsZero ((koszulComplex D p).X (q : ℤ)) :=
  ((koszulModel D p).above q h).of_iso
    ((koszulModel D p).complex.extendXIso ComplexShape.embeddingUpNat rfl)

set_option maxHeartbeats 900000 in
def interior (D : SimpleNormalCrossingDivisor X) (a q : ℕ) :
    (koszulComplex D (q+a+2)).homology ((q+1 : ℕ) : ℤ) ≅ target D (a+1) (q+1) := by
  let F := sheafify X
  letI : F.PreservesZeroMorphisms := ⟨fun U V => F.map_zero U V⟩
  let p := q+a+2
  let K := koszulComplex D p
  let L := presheafShort (KoszulRationalExponential.raw D) a q
  let R := L.map F
  let S := K.sc' (q : ℤ) ((q+1 : ℕ) : ℤ) ((q+2 : ℕ) : ℤ)
  let e₀ : S.X₁ ≅ R.X₁ := integerTerm D p q (a+1+1) (by dsimp [p]; omega) (by dsimp [p]; omega)
  let e₁ : S.X₂ ≅ R.X₂ := integerTerm D p (q+1) (a+1) (by dsimp [p]; omega) (by dsimp [p]; omega)
  let e₂ : S.X₃ ≅ R.X₃ := integerTerm D p (q+2) a (by dsimp [p]; omega) (by dsimp [p]; omega)
  let e : S ≅ R := ShortComplex.isoMk e₀ e₁ e₂
    (integerDifferential D p q (a+1) (by dsimp [p]; omega)).symm
    (integerDifferential D p (q+1) a (by dsimp [p]; omega)).symm
  have h₀ : (ComplexShape.up ℤ).prev ((q+1 : ℕ) : ℤ) = (q : ℤ) := by simp
  have h₁ : (ComplexShape.up ℤ).next ((q+1 : ℕ) : ℤ) = ((q+2 : ℕ) : ℤ) := by
    simp [Nat.cast_add, add_assoc]
  exact K.homologyIsoSc' _ _ _ h₀ h₁ ≪≫ ShortComplex.homologyMapIso e ≪≫ sheafHomologyIso L ≪≫
    F.mapIso (interiorPresheafClassIso (KoszulRationalExponential.raw D) a q).symm ≪≫
      coefficients D (a+1) (q+1)

set_option maxHeartbeats 950000 in
def top (D : SimpleNormalCrossingDivisor X) (q : ℕ) :
    (koszulComplex D (q+1)).homology ((q+1 : ℕ) : ℤ) ≅ target D 0 (q+1) := by
  let F := sheafify X
  letI : F.IsLeftAdjoint := (adj X).isLeftAdjoint
  let K := koszulComplex D (q+1)
  let S := K.sc' (q : ℤ) ((q+1 : ℕ) : ℤ) ((q+2 : ℕ) : ℤ)
  let δ := presheafDifferential (KoszulRationalExponential.raw D) 0 q
  let e₀ := integerTerm D (q+1) q 1 (by omega) (by omega)
  let e₁ := integerTerm D (q+1) (q+1) 0 (by omega) (by omega)
  have h₀ : (ComplexShape.up ℤ).prev ((q+1 : ℕ) : ℤ) = (q : ℤ) := by simp
  have h₁ : (ComplexShape.up ℤ).next ((q+1 : ℕ) : ℤ) = ((q+2 : ℕ) : ℤ) := by
    simp [Nat.cast_add, add_assoc]
  have hz : S.g = 0 := (above D (q+1) (q+2) (by omega)).eq_of_tgt _ _
  exact K.homologyIsoSc' _ _ _ h₀ h₁ ≪≫ homologyCokernel S hz ≪≫
    cokernel.mapIso S.f (F.map δ) e₀ e₁ (integerDifferential D (q+1) q 0 (by omega)) ≪≫
    (PreservesCokernel.iso F δ).symm ≪≫ F.mapIso (topPresheafClassIso (KoszulRationalExponential.raw D) q).symm ≪≫
      coefficients D 0 (q+1)

set_option maxHeartbeats 950000 in
def bottom (D : SimpleNormalCrossingDivisor X) (a : ℕ) :
    (koszulComplex D (a+1)).homology 0 ≅ target D (a+1) 0 := by
  let F := sheafify X
  let K := koszulComplex D (a+1)
  let S := K.sc' (-1) 0 1
  let δ := presheafDifferential (KoszulRationalExponential.raw D) a 0
  let e₀ := integerTerm D (a+1) 0 (a+1) (by omega) (by omega)
  let e₁ := integerTerm D (a+1) 1 a (by omega) (by omega)
  have hz : S.f = 0 := (belowZero D (a+1)).eq_of_src _ _
  exact K.homologyIsoSc' _ _ _ (by simp) (by simp) ≪≫ homologyKernel S hz ≪≫
    kernel.mapIso S.g (F.map δ) e₀ e₁ (integerDifferential D (a+1) 0 a (by omega)) ≪≫
    (PreservesKernel.iso F δ).symm ≪≫ F.mapIso (bottomPresheafClassIso (KoszulRationalExponential.raw D) a).symm ≪≫
      coefficients D (a+1) 0

set_option maxHeartbeats 900000 in
def zero (D : SimpleNormalCrossingDivisor X) :
    (koszulComplex D 0).homology 0 ≅ target D 0 0 := by
  let F := sheafify X
  let K := koszulComplex D 0
  let S := K.sc' (-1) 0 1
  let f := KoszulRationalExponential.raw D
  have h₀ : S.f = 0 := (belowZero D 0).eq_of_src _ _
  have h₁ : S.g = 0 := (above D 0 1 (by omega)).eq_of_tgt _ _
  haveI : IsIso (kernel.ι S.g) := by rw [h₁]; infer_instance
  exact K.homologyIsoSc' _ _ _ (by simp) (by simp) ≪≫ homologyKernel S h₀ ≪≫
    asIso (kernel.ι S.g) ≪≫ integerTerm D 0 0 0 (by omega) (by omega) ≪≫
    F.mapIso (zeroPresheafTermIso (koszulHolomorphicRational X) (koszulDivisorialRational D)
      (kernel f) (cokernel f)) ≪≫ coefficients D 0 0

set_option maxHeartbeats 500000 in
def formula (D : SimpleNormalCrossingDivisor X) (p q : ℕ) (hq : q ≤ p) :
    (koszulComplex D p).homology (q : ℤ) ≅ target D (p-q) q := by
  cases q with
  | zero =>
      cases p with
      | zero => exact zero D
      | succ a => exact bottom D a
  | succ q =>
      by_cases h : p = q+1
      · subst p
        simpa only [Nat.succ_eq_add_one, Nat.sub_self] using top D q
      · let a := p-(q+2)
        have hp : p = q+a+2 := by dsimp [a]; omega
        have ha : p-q.succ = a+1 := by omega
        rw [ha, hp]
        exact interior D a q

#print axioms formula

end CodexAIGC.KoszulSheafCohomology


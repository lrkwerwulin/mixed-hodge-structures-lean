import CodexAIGCFilteredMixedCone
import CodexAIGCMixedProducts
import Mathlib.Algebra.Homology.HomotopyCategory.Shift
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
namespace CodexAIGC.MixedHodge
open CategoryTheory Complexification

/-- Restriction of an actual ambient linear isomorphism to a pullback subspace. -/
def comapNumeratorEquiv {R A B : Type*} [Field R] [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B] (e : A ≃ₗ[R] B) (P : Submodule R B) :
    P.comap e.toLinearMap ≃ₗ[R] P where
  toFun x := ⟨e x.val,x.property⟩
  invFun y := ⟨e.symm y.val,by simp [y.property]⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.val)
  right_inv y := Subtype.ext (e.apply_symm_apply y.val)
  map_add' x y := Subtype.ext (e.map_add x.val y.val)
  map_smul' r x := Subtype.ext (e.map_smul r x.val)

def comapGradedEquiv {R A B : Type*} [Field R] [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B] (e : A ≃ₗ[R] B) (P Q : Submodule R B) :
    GradedQuotient (P.comap e.toLinearMap) (Q.comap e.toLinearMap) ≃ₗ[R]
      GradedQuotient P Q :=
  Submodule.Quotient.equiv _ _ (comapNumeratorEquiv e P) (by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact hx
    · intro hy
      refine ⟨(comapNumeratorEquiv e P).symm y,?_,
        (comapNumeratorEquiv e P).apply_symm_apply y⟩
      change e (e.symm y.val) ∈ Q
      simpa using hy)

@[simp] theorem comapGradedEquiv_class {R A B : Type*} [Field R]
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    (e : A ≃ₗ[R] B) (P Q : Submodule R B) (x : P.comap e.toLinearMap) :
    comapGradedEquiv e P Q (gradedClass _ _ x) =
      gradedClass P Q ⟨e x.val,x.property⟩ := rfl

theorem gradedClass_eq_of_sub_mem {R A : Type*} [Field R] [AddCommGroup A] [Module R A]
    (P Q : Submodule R A) (x y : P) (h : x.val-y.val ∈ Q) :
    gradedClass P Q x = gradedClass P Q y := by
  apply sub_eq_zero.mp
  rw [← map_sub]
  exact (Submodule.Quotient.mk_eq_zero _).mpr h
namespace FilteredRationalCochainComplex
variable {K L : FilteredRationalCochainComplex.{u}}

/-- Degreewise actual GrW cone splitting with its necessary shifted weight index. -/
def mixedConeGradedEquiv (f : Map K L) (m i : ℤ) :
    (((mixedCone f).weight i).Graded m) ≃ₗ[ℚ]
      (K.weight (i+1)).Graded (m-1) × (L.weight i).Graded m :=
  (comapGradedEquiv (coneCoordinates f.chainMap i)
    (((K.weight (i+1)).step (m-1)).prod ((L.weight i).step m))
    (((K.weight (i+1)).step (m-1-1)).prod ((L.weight i).step (m-1)))).trans
      (MixedHodgeStructure.productGradedEquiv _ _ _ _)

@[simp] theorem mixedConeGradedEquiv_class (f : Map K L) (m i : ℤ)
    (x : ((mixedCone f).weight i).step m) :
    mixedConeGradedEquiv f m i (gradedClass _ _ x) =
      (gradedClass ((K.weight (i+1)).step (m-1)) ((K.weight (i+1)).step (m-1-1))
        ⟨(coneCoordinates f.chainMap i x.val).1,x.property.1⟩,
       gradedClass ((L.weight i).step m) ((L.weight i).step (m-1))
        ⟨(coneCoordinates f.chainMap i x.val).2,x.property.2⟩) := rfl

/-- The off-diagonal f term is zero in GrW_m L, since it came from W_(m-1) K. -/
theorem mixedConeGradedEquiv_d (f : Map K L) (m i : ℤ)
    (x : ((mixedCone f).weight i).Graded m) :
    mixedConeGradedEquiv f m (i+1) ((mixedCone f).gradedDifferential m i (i+1) x) =
      (-K.gradedDifferential (m-1) (i+1) (i+1+1) (mixedConeGradedEquiv f m i x).1,
        L.gradedDifferential m i (i+1) (mixedConeGradedEquiv f m i x).2) := by
  obtain ⟨v,rfl⟩ := (((mixedCone f).weight i).gradedDenominator m).mkQ_surjective x
  change mixedConeGradedEquiv f m (i+1)
    ((mixedCone f).gradedDifferential m i (i+1) (gradedClass _ _ v)) =
      (-K.gradedDifferential (m-1) (i+1) (i+1+1)
          (mixedConeGradedEquiv f m i (gradedClass _ _ v)).1,
        L.gradedDifferential m i (i+1) (mixedConeGradedEquiv f m i (gradedClass _ _ v)).2)
  rw [gradedDifferential_class, mixedConeGradedEquiv_class, mixedConeGradedEquiv_class]
  simp only [gradedDifferential_class]
  apply Prod.ext
  all_goals dsimp only [mixedCone]
  · erw [← map_neg]
    apply congrArg (gradedClass _ _)
    apply Subtype.ext
    exact congrArg Prod.fst (coneCoordinates_d f.chainMap i v.val)
  · apply gradedClass_eq_of_sub_mem
    have h := congrArg Prod.snd (coneCoordinates_d f.chainMap i v.val)
    change (coneCoordinates f.chainMap (i+1)
      (((CochainComplex.mappingCone f.chainMap).d i (i+1)).hom v.val)).2 -
        (L.complex.d i (i+1)).hom (coneCoordinates f.chainMap i v.val).2 ∈
          (L.weight (i+1)).step (m-1)
    rw [h,add_sub_cancel_right]
    exact f.weight_preserves (i+1) (m-1) ⟨_,v.property.1,rfl⟩
open CategoryTheory.Limits HomologicalComplex

/-- Canonical coordinates on the actual categorical binary direct sum of complexes. -/
def biprodCoordinates (A B : CochainComplex (ModuleCat.{u} ℚ) ℤ) (i : ℤ) :
    (A ⊞ B).X i ≃ₗ[ℚ] A.X i × B.X i :=
  ((biprodXIso A B i) ≪≫ ModuleCat.biprodIsoProd _ _).toLinearEquiv

theorem biprodCoordinates_fst (A B : CochainComplex (ModuleCat.{u} ℚ) ℤ) (i : ℤ)
    (x : (A ⊞ B).X i) :
    (biprodCoordinates A B i x).1 = ((biprod.fst : A ⊞ B ⟶ A).f i).hom x := by
  have h := ModuleCat.biprodIsoProd_inv_comp_fst (A.X i) (B.X i)
  have h' := congrArg (fun t => (ModuleCat.biprodIsoProd _ _).hom ≫ t) h
  simp only [← Category.assoc, Iso.hom_inv_id, Category.id_comp] at h'
  change (((biprodXIso A B i).hom ≫ (ModuleCat.biprodIsoProd _ _).hom) ≫
    ModuleCat.ofHom (LinearMap.fst ℚ _ _)).hom x = _
  rw [Category.assoc, ← h', biprodXIso_hom_fst]

theorem biprodCoordinates_snd (A B : CochainComplex (ModuleCat.{u} ℚ) ℤ) (i : ℤ)
    (x : (A ⊞ B).X i) :
    (biprodCoordinates A B i x).2 = ((biprod.snd : A ⊞ B ⟶ B).f i).hom x := by
  have h := ModuleCat.biprodIsoProd_inv_comp_snd (A.X i) (B.X i)
  have h' := congrArg (fun t => (ModuleCat.biprodIsoProd _ _).hom ≫ t) h
  simp only [← Category.assoc, Iso.hom_inv_id, Category.id_comp] at h'
  change (((biprodXIso A B i).hom ≫ (ModuleCat.biprodIsoProd _ _).hom) ≫
    ModuleCat.ofHom (LinearMap.snd ℚ _ _)).hom x = _
  rw [Category.assoc, ← h', biprodXIso_hom_snd]

theorem biprodCoordinates_d (A B : CochainComplex (ModuleCat.{u} ℚ) ℤ) (i j : ℤ)
    (x : (A ⊞ B).X i) :
    biprodCoordinates A B j (((A ⊞ B).d i j).hom x) =
      ((A.d i j).hom (biprodCoordinates A B i x).1,
        (B.d i j).hom (biprodCoordinates A B i x).2) := by
  apply Prod.ext
  · simp only [biprodCoordinates_fst]
    simpa only [ModuleCat.hom_comp,LinearMap.comp_apply] using
      congrArg (fun t => t.hom x) ((biprod.fst : A ⊞ B ⟶ A).comm i j).symm
  · simp only [biprodCoordinates_snd]
    simpa only [ModuleCat.hom_comp,LinearMap.comp_apply] using
      congrArg (fun t => t.hom x) ((biprod.snd : A ⊞ B ⟶ B).comm i j).symm

/-- The split target is mathlib's actual shifted complex and actual biproduct. -/
def mixedConeGradedSplit (K L : FilteredRationalCochainComplex.{u}) (m : ℤ) :
    CochainComplex (ModuleCat.{u} ℚ) ℤ := (K.weightGraded (m-1))⟦(1:ℤ)⟧ ⊞ L.weightGraded m

def mixedConeGradedXIso (f : Map K L) (m i : ℤ) :
    ((mixedCone f).weightGraded m).X i ≅ (mixedConeGradedSplit K L m).X i :=
  (mixedConeGradedEquiv f m i |>.trans
    (biprodCoordinates ((K.weightGraded (m-1))⟦(1:ℤ)⟧) (L.weightGraded m) i).symm).toModuleIso
@[simp] theorem mixedConeGradedXIso_coordinates (f : Map K L) (m i : ℤ)
    (x : ((mixedCone f).weightGraded m).X i) :
    biprodCoordinates ((K.weightGraded (m-1))⟦(1:ℤ)⟧) (L.weightGraded m) i
      ((mixedConeGradedXIso f m i).hom.hom x) = mixedConeGradedEquiv f m i x :=
  (biprodCoordinates _ _ i).apply_symm_apply _

/-- Book 3.22: the actual weight-graded cone is a shifted graded source direct sum
with the graded target. The original morphism has disappeared from its differential. -/
def mixedConeGradedIso (f : Map K L) (m : ℤ) :
    (mixedCone f).weightGraded m ≅ mixedConeGradedSplit K L m :=
  Hom.isoOfComponents (mixedConeGradedXIso f m) (by
    rintro i _ rfl
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply (biprodCoordinates ((K.weightGraded (m-1))⟦(1:ℤ)⟧) (L.weightGraded m) (i+1)).injective
    symm
    change biprodCoordinates _ _ (i+1)
      (((mixedConeGradedXIso f m (i+1)).hom).hom
        (((mixedCone f).weightGraded m).d i (i+1) |>.hom x)) =
      biprodCoordinates _ _ (i+1)
        ((mixedConeGradedSplit K L m).d i (i+1) |>.hom
          ((mixedConeGradedXIso f m i).hom.hom x))
    rw [mixedConeGradedXIso_coordinates]
    change mixedConeGradedEquiv f m (i+1)
      ((mixedCone f).gradedDifferential m i (i+1) x) = _
    rw [mixedConeGradedEquiv_d]
    dsimp only [mixedConeGradedSplit]
    rw [biprodCoordinates_d]
    erw [mixedConeGradedXIso_coordinates]
    simp only [CochainComplex.shiftFunctor_obj_d', show (1:ℤ).negOnePow = -1 from rfl,
      Units.smul_def,Units.val_neg,Units.val_one,neg_one_zsmul,ModuleCat.hom_neg,LinearMap.neg_apply]
    rfl)
end FilteredRationalCochainComplex
end CodexAIGC.MixedHodge














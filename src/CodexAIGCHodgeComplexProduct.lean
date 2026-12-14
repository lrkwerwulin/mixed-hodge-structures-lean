import CodexAIGCHodgeComplexShift
import CodexAIGCPureAbelian
import CodexAIGCMixedConeHodge
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
namespace CodexAIGC.MixedHodge
open CategoryTheory CategoryTheory.Limits Complexification HomologicalComplex
namespace HodgeFilteredRationalCochainComplex
open FilteredRationalCochainComplex

abbrev productCoordinates (C D : HodgeFilteredRationalCochainComplex.{u}) (i : ℤ) :=
  biprodCoordinates C.complex D.complex i
abbrev productComplexCoordinates (C D : HodgeFilteredRationalCochainComplex.{u}) (i : ℤ) :=
  ((productCoordinates C D i).baseChange ℚ ℂ _ _).trans (TensorProduct.prodRight ℚ ℂ ℂ _ _)

@[simp] theorem productComplexCoordinates_tmul (C D : HodgeFilteredRationalCochainComplex.{u})
    (i : ℤ) (z : ℂ) (x : (C.complex ⊞ D.complex).X i) :
    productComplexCoordinates C D i (z ⊗ₜ[ℚ] x) =
      (z ⊗ₜ[ℚ] (productCoordinates C D i x).1,
        z ⊗ₜ[ℚ] (productCoordinates C D i x).2) := rfl

theorem productComplexCoordinates_d (C D : HodgeFilteredRationalCochainComplex.{u})
    (i j : ℤ) (x : Carrier ((C.complex ⊞ D.complex).X i)) :
    productComplexCoordinates C D j (((C.complex ⊞ D.complex).d i j).hom.baseChange ℂ x) =
      ((C.complex.d i j).hom.baseChange ℂ (productComplexCoordinates C D i x).1,
        (D.complex.d i j).hom.baseChange ℂ (productComplexCoordinates C D i x).2) := by
  induction x using TensorProduct.induction_on with
  | zero => simp; rfl
  | tmul z x => simp only [LinearMap.baseChange_tmul,productComplexCoordinates_tmul,
      biprodCoordinates_d]
  | add x y hx hy => simp only [map_add,hx,hy,Prod.fst_add,Prod.snd_add]; rfl

def productHodge (C D : HodgeFilteredRationalCochainComplex.{u}) (i : ℤ) :
    DecreasingFiltration ℂ (Carrier ((C.complex ⊞ D.complex).X i)) where
  step p := (((C.hodge i).step p).prod ((D.hodge i).step p)).comap
    (productComplexCoordinates C D i).toLinearMap
  antitone := by
    intro a b hab x hx
    exact ⟨(C.hodge i).antitone hab hx.1,(D.hodge i).antitone hab hx.2⟩
  bounded := by
    obtain ⟨a,b,ha,hb⟩ := (C.hodge i).bounded
    obtain ⟨c,d,hc,hd⟩ := (D.hodge i).bounded
    have h1 : (C.hodge i).step (min a c) = ⊤ := top_unique (by
      rw [← ha]; exact (C.hodge i).antitone (min_le_left _ _))
    have h2 : (D.hodge i).step (min a c) = ⊤ := top_unique (by
      rw [← hc]; exact (D.hodge i).antitone (min_le_right _ _))
    have h3 : (C.hodge i).step (max b d) = ⊥ := bot_unique (by
      rw [← hb]; exact (C.hodge i).antitone (le_max_left _ _))
    have h4 : (D.hodge i).step (max b d) = ⊥ := bot_unique (by
      rw [← hd]; exact (D.hodge i).antitone (le_max_right _ _))
    refine ⟨min a c,max b d,?_,?_⟩
    · simp [h1,h2]
    · rw [h3,h4,Submodule.prod_bot,Submodule.comap_bot]
      exact LinearMap.ker_eq_bot.mpr (productComplexCoordinates C D i).injective

def product (C D : HodgeFilteredRationalCochainComplex.{u}) :
    HodgeFilteredRationalCochainComplex.{u} where
  complex := C.complex ⊞ D.complex
  hodge := productHodge C D
  hodge_preserves := by
    intro i j p
    rintro z ⟨x,hx,rfl⟩
    change productComplexCoordinates C D j
      (((C.complex ⊞ D.complex).d i j).hom.baseChange ℂ x) ∈
        ((C.hodge j).step p).prod ((D.hodge j).step p)
    rw [productComplexCoordinates_d]
    exact ⟨C.hodge_preserves i j p ⟨_,hx.1,rfl⟩,D.hodge_preserves i j p ⟨_,hx.2,rfl⟩⟩

 theorem productComplexCoordinates_fst (C D : HodgeFilteredRationalCochainComplex.{u})
    (i : ℤ) (x : Carrier ((C.complex ⊞ D.complex).X i)) :
    (productComplexCoordinates C D i x).1 =
      (((biprod.fst : C.complex ⊞ D.complex ⟶ C.complex).f i).hom.baseChange ℂ) x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul z x => simp only [productComplexCoordinates_tmul,LinearMap.baseChange_tmul,
      biprodCoordinates_fst]
  | add x y hx hy => simp only [map_add,Prod.fst_add,hx,hy]

 theorem productComplexCoordinates_snd (C D : HodgeFilteredRationalCochainComplex.{u})
    (i : ℤ) (x : Carrier ((C.complex ⊞ D.complex).X i)) :
    (productComplexCoordinates C D i x).2 =
      (((biprod.snd : C.complex ⊞ D.complex ⟶ D.complex).f i).hom.baseChange ℂ) x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul z x => simp only [productComplexCoordinates_tmul,LinearMap.baseChange_tmul,
      biprodCoordinates_snd]
  | add x y hx hy => simp only [map_add,Prod.snd_add,hx,hy]

def productFst (C D : HodgeFilteredRationalCochainComplex.{u}) : Map (C.product D) C where
  chainMap := biprod.fst
  hodge_preserves := by
    intro i p
    rintro x ⟨y,hy,rfl⟩
    have h := hy.1
    erw [productComplexCoordinates_fst] at h
    exact h

def productSnd (C D : HodgeFilteredRationalCochainComplex.{u}) : Map (C.product D) D where
  chainMap := biprod.snd
  hodge_preserves := by
    intro i p
    rintro x ⟨y,hy,rfl⟩
    have h := hy.2
    erw [productComplexCoordinates_snd] at h
    exact h

theorem productCoordinates_inl (C D : HodgeFilteredRationalCochainComplex.{u}) (i : ℤ)
    (x : C.complex.X i) :
    productCoordinates C D i (((biprod.inl : C.complex ⟶ C.complex ⊞ D.complex).f i).hom x) = (x,0) := by
  apply Prod.ext
  · rw [biprodCoordinates_fst]
    simpa only [ModuleCat.hom_comp,LinearMap.comp_apply,ModuleCat.hom_id,LinearMap.id_apply]
      using congrArg (fun t => t.hom x) (biprod_inl_fst_f C.complex D.complex i)
  · rw [biprodCoordinates_snd]
    simpa only [ModuleCat.hom_comp,LinearMap.comp_apply,ModuleCat.hom_zero,LinearMap.zero_apply]
      using congrArg (fun t => t.hom x) (biprod_inl_snd_f C.complex D.complex i)

theorem productCoordinates_inr (C D : HodgeFilteredRationalCochainComplex.{u}) (i : ℤ)
    (x : D.complex.X i) :
    productCoordinates C D i (((biprod.inr : D.complex ⟶ C.complex ⊞ D.complex).f i).hom x) = (0,x) := by
  apply Prod.ext
  · rw [biprodCoordinates_fst]
    simpa only [ModuleCat.hom_comp,LinearMap.comp_apply,ModuleCat.hom_zero,LinearMap.zero_apply]
      using congrArg (fun t => t.hom x) (biprod_inr_fst_f C.complex D.complex i)
  · rw [biprodCoordinates_snd]
    simpa only [ModuleCat.hom_comp,LinearMap.comp_apply,ModuleCat.hom_id,LinearMap.id_apply]
      using congrArg (fun t => t.hom x) (biprod_inr_snd_f C.complex D.complex i)

theorem productComplexCoordinates_inl (C D : HodgeFilteredRationalCochainComplex.{u}) (i : ℤ)
    (x : Carrier (C.complex.X i)) :
    productComplexCoordinates C D i
      ((((biprod.inl : C.complex ⟶ C.complex ⊞ D.complex).f i).hom.baseChange ℂ) x) = (x,0) := by
  induction x using TensorProduct.induction_on with
  | zero => simp; rfl
  | tmul z x => simp only [LinearMap.baseChange_tmul,productComplexCoordinates_tmul,
      productCoordinates_inl,TensorProduct.tmul_zero]
  | add x y hx hy => simp only [map_add,hx,hy]; rfl

theorem productComplexCoordinates_inr (C D : HodgeFilteredRationalCochainComplex.{u}) (i : ℤ)
    (x : Carrier (D.complex.X i)) :
    productComplexCoordinates C D i
      ((((biprod.inr : D.complex ⟶ C.complex ⊞ D.complex).f i).hom.baseChange ℂ) x) = (0,x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp; rfl
  | tmul z x => simp only [LinearMap.baseChange_tmul,productComplexCoordinates_tmul,
      productCoordinates_inr,TensorProduct.tmul_zero]
  | add x y hx hy => simp only [map_add,hx,hy]; rfl

def productInl (C D : HodgeFilteredRationalCochainComplex.{u}) : Map C (C.product D) where
  chainMap := biprod.inl
  hodge_preserves := by
    intro i p
    rintro x ⟨y,hy,rfl⟩
    change productComplexCoordinates C D i
      ((((biprod.inl : C.complex ⟶ C.complex ⊞ D.complex).f i).hom.baseChange ℂ) y) ∈
        ((C.hodge i).step p).prod ((D.hodge i).step p)
    rw [productComplexCoordinates_inl]
    exact ⟨hy,Submodule.zero_mem _⟩

def productInr (C D : HodgeFilteredRationalCochainComplex.{u}) : Map D (C.product D) where
  chainMap := biprod.inr
  hodge_preserves := by
    intro i p
    rintro x ⟨y,hy,rfl⟩
    change productComplexCoordinates C D i
      ((((biprod.inr : D.complex ⟶ C.complex ⊞ D.complex).f i).hom.baseChange ℂ) y) ∈
        ((C.hodge i).step p).prod ((D.hodge i).step p)
    rw [productComplexCoordinates_inr]
    exact ⟨Submodule.zero_mem _,hy⟩
/-- Actual cohomology biproduct comparison furnished by mathlib's additive homology functor. -/
def productCohomologyEquiv (C D : HodgeFilteredRationalCochainComplex.{u}) (n : ℤ) :
    (C.product D).complex.homology n ≃ₗ[ℚ] C.complex.homology n × D.complex.homology n :=
  letI : (homologyFunctor (ModuleCat.{u} ℚ) (ComplexShape.up ℤ) n).Additive := inferInstance
  letI : PreservesFiniteBiproducts (homologyFunctor (ModuleCat.{u} ℚ) (ComplexShape.up ℤ) n) := inferInstance
  letI : PreservesBinaryBiproducts (homologyFunctor (ModuleCat.{u} ℚ) (ComplexShape.up ℤ) n) :=
    preservesBinaryBiproducts_of_preservesBiproducts _
  (((homologyFunctor (ModuleCat.{u} ℚ) (ComplexShape.up ℤ) n).mapBiprod C.complex D.complex) ≪≫
    ModuleCat.biprodIsoProd _ _).toLinearEquiv

 theorem productCohomologyEquiv_fst (C D : HodgeFilteredRationalCochainComplex.{u}) (n : ℤ)
    (x : (C.product D).complex.homology n) :
    (productCohomologyEquiv C D n x).1 = (productFst C D).cohomologyLinear n x := by
  let F := homologyFunctor (ModuleCat.{u} ℚ) (ComplexShape.up ℤ) n
  letI : PreservesBinaryBiproducts F := preservesBinaryBiproducts_of_preservesBiproducts _
  have hm := (productFst C D).toDoubleFilteredMap.cohomologyLinear_eq_homologyMap n
  change (productFst C D).cohomologyLinear n = (F.map biprod.fst).hom at hm
  rw [hm]
  have h := ModuleCat.biprodIsoProd_inv_comp_fst (C.complex.homology n) (D.complex.homology n)
  have h' := congrArg (fun t => (ModuleCat.biprodIsoProd _ _).hom ≫ t) h
  simp only [← Category.assoc,Iso.hom_inv_id,Category.id_comp] at h'
  change (((F.mapBiprod C.complex D.complex).hom ≫ (ModuleCat.biprodIsoProd _ _).hom) ≫
    ModuleCat.ofHom (LinearMap.fst ℚ _ _)).hom x = (F.map biprod.fst).hom x
  erw [Category.assoc,← h',Functor.mapBiprod_hom,biprod.lift_fst]

 theorem productCohomologyEquiv_snd (C D : HodgeFilteredRationalCochainComplex.{u}) (n : ℤ)
    (x : (C.product D).complex.homology n) :
    (productCohomologyEquiv C D n x).2 = (productSnd C D).cohomologyLinear n x := by
  let F := homologyFunctor (ModuleCat.{u} ℚ) (ComplexShape.up ℤ) n
  letI : PreservesBinaryBiproducts F := preservesBinaryBiproducts_of_preservesBiproducts _
  have hm := (productSnd C D).toDoubleFilteredMap.cohomologyLinear_eq_homologyMap n
  change (productSnd C D).cohomologyLinear n = (F.map biprod.snd).hom at hm
  rw [hm]
  have h := ModuleCat.biprodIsoProd_inv_comp_snd (C.complex.homology n) (D.complex.homology n)
  have h' := congrArg (fun t => (ModuleCat.biprodIsoProd _ _).hom ≫ t) h
  simp only [← Category.assoc,Iso.hom_inv_id,Category.id_comp] at h'
  change (((F.mapBiprod C.complex D.complex).hom ≫ (ModuleCat.biprodIsoProd _ _).hom) ≫
    ModuleCat.ofHom (LinearMap.snd ℚ _ _)).hom x = (F.map biprod.snd).hom x
  erw [Category.assoc,← h',Functor.mapBiprod_hom,biprod.lift_snd]

abbrev productCohomologyComplexEquiv (C D : HodgeFilteredRationalCochainComplex.{u}) (n : ℤ) :=
  ((productCohomologyEquiv C D n).baseChange ℚ ℂ _ _).trans (TensorProduct.prodRight ℚ ℂ ℂ _ _)

 theorem productCohomologyComplexEquiv_fst (C D : HodgeFilteredRationalCochainComplex.{u})
    (n : ℤ) (x : Carrier ((C.product D).complex.homology n)) :
    (productCohomologyComplexEquiv C D n x).1 =
      (((productFst C D).cohomologyLinear n).baseChange ℂ) x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul z x =>
    change z ⊗ₜ[ℚ] (productCohomologyEquiv C D n x).1 = _
    rw [productCohomologyEquiv_fst,LinearMap.baseChange_tmul]
  | add x y hx hy => simp only [map_add,Prod.fst_add,hx,hy]

 theorem productCohomologyComplexEquiv_snd (C D : HodgeFilteredRationalCochainComplex.{u})
    (n : ℤ) (x : Carrier ((C.product D).complex.homology n)) :
    (productCohomologyComplexEquiv C D n x).2 =
      (((productSnd C D).cohomologyLinear n).baseChange ℂ) x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul z x =>
    change z ⊗ₜ[ℚ] (productCohomologyEquiv C D n x).2 = _
    rw [productCohomologyEquiv_snd,LinearMap.baseChange_tmul]
  | add x y hx hy => simp only [map_add,Prod.snd_add,hx,hy]

 theorem productCohomologyEquiv_inl (C D : HodgeFilteredRationalCochainComplex.{u}) (n : ℤ)
    (x : C.complex.homology n) :
    productCohomologyEquiv C D n ((productInl C D).cohomologyLinear n x) = (x,0) := by
  apply Prod.ext
  · rw [productCohomologyEquiv_fst]
    have h1 := (productFst C D).toDoubleFilteredMap.cohomologyLinear_eq_homologyMap n
    have h2 := (productInl C D).toDoubleFilteredMap.cohomologyLinear_eq_homologyMap n
    change (productFst C D).cohomologyLinear n = (homologyMap (biprod.fst : C.complex ⊞ D.complex ⟶ C.complex) n).hom at h1
    change (productInl C D).cohomologyLinear n = (homologyMap (biprod.inl : C.complex ⟶ C.complex ⊞ D.complex) n).hom at h2
    rw [h1,h2]
    change (homologyMap (biprod.inl : C.complex ⟶ C.complex ⊞ D.complex) n ≫
      homologyMap (biprod.fst : C.complex ⊞ D.complex ⟶ C.complex) n).hom x = x
    rw [← homologyMap_comp,biprod.inl_fst,homologyMap_id]
    rfl
  · rw [productCohomologyEquiv_snd]
    have h1 := (productSnd C D).toDoubleFilteredMap.cohomologyLinear_eq_homologyMap n
    have h2 := (productInl C D).toDoubleFilteredMap.cohomologyLinear_eq_homologyMap n
    change (productSnd C D).cohomologyLinear n = (homologyMap (biprod.snd : C.complex ⊞ D.complex ⟶ D.complex) n).hom at h1
    change (productInl C D).cohomologyLinear n = (homologyMap (biprod.inl : C.complex ⟶ C.complex ⊞ D.complex) n).hom at h2
    rw [h1,h2]
    change (homologyMap (biprod.inl : C.complex ⟶ C.complex ⊞ D.complex) n ≫
      homologyMap (biprod.snd : C.complex ⊞ D.complex ⟶ D.complex) n).hom x = 0
    rw [← homologyMap_comp,biprod.inl_snd,homologyMap_zero]
    rfl

 theorem productCohomologyEquiv_inr (C D : HodgeFilteredRationalCochainComplex.{u}) (n : ℤ)
    (x : D.complex.homology n) :
    productCohomologyEquiv C D n ((productInr C D).cohomologyLinear n x) = (0,x) := by
  apply Prod.ext
  · rw [productCohomologyEquiv_fst]
    have h1 := (productFst C D).toDoubleFilteredMap.cohomologyLinear_eq_homologyMap n
    have h2 := (productInr C D).toDoubleFilteredMap.cohomologyLinear_eq_homologyMap n
    change (productFst C D).cohomologyLinear n = (homologyMap (biprod.fst : C.complex ⊞ D.complex ⟶ C.complex) n).hom at h1
    change (productInr C D).cohomologyLinear n = (homologyMap (biprod.inr : D.complex ⟶ C.complex ⊞ D.complex) n).hom at h2
    rw [h1,h2]
    change (homologyMap (biprod.inr : D.complex ⟶ C.complex ⊞ D.complex) n ≫
      homologyMap (biprod.fst : C.complex ⊞ D.complex ⟶ C.complex) n).hom x = 0
    rw [← homologyMap_comp,biprod.inr_fst,homologyMap_zero]
    rfl
  · rw [productCohomologyEquiv_snd]
    have h1 := (productSnd C D).toDoubleFilteredMap.cohomologyLinear_eq_homologyMap n
    have h2 := (productInr C D).toDoubleFilteredMap.cohomologyLinear_eq_homologyMap n
    change (productSnd C D).cohomologyLinear n = (homologyMap (biprod.snd : C.complex ⊞ D.complex ⟶ D.complex) n).hom at h1
    change (productInr C D).cohomologyLinear n = (homologyMap (biprod.inr : D.complex ⟶ C.complex ⊞ D.complex) n).hom at h2
    rw [h1,h2]
    change (homologyMap (biprod.inr : D.complex ⟶ C.complex ⊞ D.complex) n ≫
      homologyMap (biprod.snd : C.complex ⊞ D.complex ⟶ D.complex) n).hom x = x
    rw [← homologyMap_comp,biprod.inr_snd,homologyMap_id]
    rfl

 theorem productCohomologyComplexEquiv_inl (C D : HodgeFilteredRationalCochainComplex.{u})
    (n : ℤ) (x : Carrier (C.complex.homology n)) :
    productCohomologyComplexEquiv C D n (((productInl C D).cohomologyLinear n).baseChange ℂ x) = (x,0) := by
  induction x using TensorProduct.induction_on with
  | zero => simp; rfl
  | tmul z x =>
    rw [LinearMap.baseChange_tmul]
    change (z ⊗ₜ[ℚ] (productCohomologyEquiv C D n ((productInl C D).cohomologyLinear n x)).1,
      z ⊗ₜ[ℚ] (productCohomologyEquiv C D n ((productInl C D).cohomologyLinear n x)).2) = _
    rw [productCohomologyEquiv_inl]
    simp only [TensorProduct.tmul_zero]
  | add x y hx hy => simp only [map_add,hx,hy]; rfl

 theorem productCohomologyComplexEquiv_inr (C D : HodgeFilteredRationalCochainComplex.{u})
    (n : ℤ) (x : Carrier (D.complex.homology n)) :
    productCohomologyComplexEquiv C D n (((productInr C D).cohomologyLinear n).baseChange ℂ x) = (0,x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp; rfl
  | tmul z x =>
    rw [LinearMap.baseChange_tmul]
    change (z ⊗ₜ[ℚ] (productCohomologyEquiv C D n ((productInr C D).cohomologyLinear n x)).1,
      z ⊗ₜ[ℚ] (productCohomologyEquiv C D n ((productInr C D).cohomologyLinear n x)).2) = _
    rw [productCohomologyEquiv_inr]
    simp only [TensorProduct.tmul_zero]
  | add x y hx hy => simp only [map_add,hx,hy]; rfl

 theorem productCohomologyHodge_step (C D : HodgeFilteredRationalCochainComplex.{u}) (n p : ℤ) :
    ((C.product D).cohomologyHodge n).step p =
      (((C.cohomologyHodge n).step p).prod ((D.cohomologyHodge n).step p)).comap
        (productCohomologyComplexEquiv C D n).toLinearMap := by
  ext x
  constructor
  · intro hx
    change (productCohomologyComplexEquiv C D n x).1 ∈ (C.cohomologyHodge n).step p ∧
      (productCohomologyComplexEquiv C D n x).2 ∈ (D.cohomologyHodge n).step p
    rw [productCohomologyComplexEquiv_fst,productCohomologyComplexEquiv_snd]
    exact ⟨(productFst C D).cohomologyLinear_preserves_hodge n p ⟨x,hx,rfl⟩,
      (productSnd C D).cohomologyLinear_preserves_hodge n p ⟨x,hx,rfl⟩⟩
  · intro hx
    have heq : x = ((productInl C D).cohomologyLinear n).baseChange ℂ
        (productCohomologyComplexEquiv C D n x).1 +
      ((productInr C D).cohomologyLinear n).baseChange ℂ
        (productCohomologyComplexEquiv C D n x).2 := by
      apply (productCohomologyComplexEquiv C D n).injective
      rw [map_add,productCohomologyComplexEquiv_inl,productCohomologyComplexEquiv_inr]
      apply Prod.ext <;> simp
    rw [heq]
    exact Submodule.add_mem _
      ((productInl C D).cohomologyLinear_preserves_hodge n p ⟨_,hx.1,rfl⟩)
      ((productInr C D).cohomologyLinear_preserves_hodge n p ⟨_,hx.2,rfl⟩)

 theorem product_isRationalHodgeComplex (C D : HodgeFilteredRationalCochainComplex.{u})
    (m : ℤ) (hC : IsRationalHodgeComplex m C) (hD : IsRationalHodgeComplex m D) :
    IsRationalHodgeComplex m (C.product D) where
  bounded_below := by
    obtain ⟨N,hN⟩ := hC.bounded_below
    obtain ⟨M,hM⟩ := hD.bounded_below
    letI := hN
    letI := hM
    refine ⟨min N M,((C.product D).complex.isStrictlyGE_iff _).mpr ?_⟩
    intro i hi
    letI : Subsingleton (C.complex.X i) := ModuleCat.subsingleton_of_isZero
      (C.complex.isZero_of_isStrictlyGE N i (by omega))
    letI : Subsingleton (D.complex.X i) := ModuleCat.subsingleton_of_isZero
      (D.complex.isZero_of_isStrictlyGE M i (by omega))
    apply ModuleCat.isZero_iff_subsingleton.mpr
    exact ⟨fun x y => (productCoordinates C D i).injective (Subsingleton.elim _ _)⟩
  finite_cohomology := by
    intro n
    letI := hC.finite_cohomology n
    letI := hD.finite_cohomology n
    exact FiniteDimensional.of_injective (productCohomologyEquiv C D n).toLinearMap
      (productCohomologyEquiv C D n).injective
  strict_differential := by
    intro i p
    let f := (C.complex.d i (i+1)).hom.baseChange ℂ
    let g := (D.complex.d i (i+1)).hom.baseChange ℂ
    have hp : FilteredLinearMap.Strict (f.prodMap g)
        (((C.hodge i).step p).prod ((D.hodge i).step p))
        (((C.hodge (i+1)).step p).prod ((D.hodge (i+1)).step p)) := by
      change (((C.hodge i).step p).prod ((D.hodge i).step p)).map (f.prodMap g) = _
      rw [LinearMap.prodMap_map_prod,hC.strict_differential i p,hD.strict_differential i p,
        LinearMap.range_prodMap]
      ext x
      simp only [Submodule.mem_prod,Submodule.mem_inf]
      tauto
    apply strict_transport (productComplexCoordinates C D i) (productComplexCoordinates C D (i+1))
      _ (f.prodMap g) _ _ _ _ _ _ _ hp
    · apply LinearMap.ext
      intro x
      exact productComplexCoordinates_d C D i (i+1) x
    · exact Submodule.map_comap_eq_of_surjective (productComplexCoordinates C D i).surjective _
    · exact Submodule.map_comap_eq_of_surjective (productComplexCoordinates C D (i+1)).surjective _
  pure_cohomology := by
    intro n
    letI := hC.finite_cohomology n
    letI := hD.finite_cohomology n
    let X : PureHodgeCat.{u} (m+n) := {
      carrier := C.complex.homology n
      hodge := { hodge := C.cohomologyHodge n, opposed := hC.pure_cohomology n } }
    let Y : PureHodgeCat.{u} (m+n) := {
      carrier := D.complex.homology n
      hodge := { hodge := D.cohomologyHodge n, opposed := hD.pure_cohomology n } }
    let e := (productCohomologyEquiv C D n).baseChange ℚ ℂ _ _
    have hF (p : ℤ) : ((C.product D).cohomologyHodge n).step p =
        ((PureHodgeCat.productObject X Y).hodge.hodge.step p).comap e.toLinearMap := by
      rw [productCohomologyHodge_step]
      rfl
    intro p
    rw [hF p,hF (m+n-p+1)]
    rw [conjSubmodule_comap_baseChangeEquiv]
    exact (Submodule.orderIsoMapComap e).symm.isCompl_iff.mp
      ((PureHodgeCat.productObject X Y).hodge.opposed p)

end HodgeFilteredRationalCochainComplex
end CodexAIGC.MixedHodge













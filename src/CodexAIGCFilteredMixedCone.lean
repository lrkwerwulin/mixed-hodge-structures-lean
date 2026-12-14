import CodexAIGCRationalHodgeComplex
import Mathlib.Algebra.Homology.HomotopyCategory.MappingCone
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.LinearAlgebra.TensorProduct.Prod

noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
namespace CodexAIGC.MixedHodge
open CategoryTheory HomologicalComplex Complexification
namespace FilteredRationalCochainComplex
variable {K L : FilteredRationalCochainComplex.{u}}

/-- Coordinates on mathlib's actual mapping cone, not a substitute complex. -/
def coneCoordinates (f : K.complex ⟶ L.complex) (i : ℤ) :
    (CochainComplex.mappingCone f).X i ≃ₗ[ℚ] K.complex.X (i+1) × L.complex.X i :=
  ((homotopyCofiber.XIsoBiprod f i (i+1) rfl) ≪≫
    ModuleCat.biprodIsoProd _ _).toLinearEquiv

/-- Actual complexification of the cone coordinate isomorphism. -/
def coneComplexCoordinates (f : K.complex ⟶ L.complex) (i : ℤ) :
    Carrier ((CochainComplex.mappingCone f).X i) ≃ₗ[ℂ]
      Carrier (K.complex.X (i+1)) × Carrier (L.complex.X i) :=
  (LinearEquiv.baseChange ℚ ℂ _ _ (coneCoordinates f i)).trans
    (TensorProduct.prodRight ℚ ℂ ℂ _ _)

@[simp] theorem coneCoordinates_fst (f : K.complex ⟶ L.complex) (i : ℤ) :
    (LinearMap.fst ℚ _ _).comp (coneCoordinates f i).toLinearMap =
      (homotopyCofiber.fstX f i (i+1) rfl).hom := by
  have h := ModuleCat.biprodIsoProd_inv_comp_fst (K.complex.X (i+1)) (L.complex.X i)
  have h' := congrArg (fun t => (ModuleCat.biprodIsoProd _ _).hom ≫ t) h
  simp only [← Category.assoc, Iso.hom_inv_id, Category.id_comp] at h'
  change (((homotopyCofiber.XIsoBiprod f i (i+1) rfl).hom ≫
    (ModuleCat.biprodIsoProd _ _).hom) ≫ ModuleCat.ofHom (LinearMap.fst ℚ _ _)).hom = _
  rw [Category.assoc, ← h']
  rfl

@[simp] theorem coneCoordinates_snd (f : K.complex ⟶ L.complex) (i : ℤ) :
    (LinearMap.snd ℚ _ _).comp (coneCoordinates f i).toLinearMap =
      (homotopyCofiber.sndX f i).hom := by
  have h := ModuleCat.biprodIsoProd_inv_comp_snd (K.complex.X (i+1)) (L.complex.X i)
  have h' := congrArg (fun t => (ModuleCat.biprodIsoProd _ _).hom ≫ t) h
  simp only [← Category.assoc, Iso.hom_inv_id, Category.id_comp] at h'
  change (((homotopyCofiber.XIsoBiprod f i (i+1) rfl).hom ≫
    (ModuleCat.biprodIsoProd _ _).hom) ≫ ModuleCat.ofHom (LinearMap.snd ℚ _ _)).hom = _
  rw [Category.assoc, ← h']
  have aux (j : ℤ) (hij : (ComplexShape.up ℤ).Rel i j) :
      (homotopyCofiber.XIsoBiprod f i j hij).hom ≫ Limits.biprod.snd =
        homotopyCofiber.sndX f i := by
    obtain rfl := (ComplexShape.up ℤ).next_eq' hij
    simp [homotopyCofiber.sndX]
  exact congrArg ModuleCat.Hom.hom (aux (i+1) rfl)
@[simp] theorem coneCoordinates_fst_apply (f : K.complex ⟶ L.complex) (i : ℤ)
    (x : (CochainComplex.mappingCone f).X i) :
    (coneCoordinates f i x).1 = (homotopyCofiber.fstX f i (i+1) rfl).hom x :=
  congrArg (fun t => t x) (coneCoordinates_fst f i)

@[simp] theorem coneCoordinates_snd_apply (f : K.complex ⟶ L.complex) (i : ℤ)
    (x : (CochainComplex.mappingCone f).X i) :
    (coneCoordinates f i x).2 = (homotopyCofiber.sndX f i).hom x :=
  congrArg (fun t => t x) (coneCoordinates_snd f i)
/-- The actual cone differential has the usual signed diagonal and f off diagonal. -/
theorem coneCoordinates_d (f : K.complex ⟶ L.complex) (i : ℤ)
    (x : (CochainComplex.mappingCone f).X i) :
    coneCoordinates f (i+1) (((CochainComplex.mappingCone f).d i (i+1)).hom x) =
      (-(K.complex.d (i+1) (i+1+1)).hom (coneCoordinates f i x).1,
        (f.f (i+1)).hom (coneCoordinates f i x).1 +
          (L.complex.d i (i+1)).hom (coneCoordinates f i x).2) := by
  apply Prod.ext
  all_goals simp only [coneCoordinates_fst_apply, coneCoordinates_snd_apply]
  · have h := congrArg (fun t => t.hom x)
      (homotopyCofiber.d_fstX f i (i+1) (i+1+1) rfl rfl)
    simpa only [coneCoordinates_fst_apply,
      CochainComplex.mappingCone, homotopyCofiber_d, ModuleCat.hom_comp,
      ModuleCat.hom_neg, LinearMap.neg_apply, LinearMap.comp_apply] using! h
  · have h := congrArg (fun t => t.hom x)
      (homotopyCofiber.d_sndX f i (i+1) rfl)
    simpa only [coneCoordinates_fst_apply, coneCoordinates_snd_apply,
      CochainComplex.mappingCone, homotopyCofiber_d, ModuleCat.hom_comp,
      ModuleCat.hom_add, LinearMap.add_apply, LinearMap.comp_apply] using! h
@[simp] theorem coneComplexCoordinates_tmul (f : K.complex ⟶ L.complex) (i : ℤ)
    (z : ℂ) (x : (CochainComplex.mappingCone f).X i) :
    coneComplexCoordinates f i (z ⊗ₜ[ℚ] x) =
      (z ⊗ₜ[ℚ] (coneCoordinates f i x).1,z ⊗ₜ[ℚ] (coneCoordinates f i x).2) := rfl

theorem coneComplexCoordinates_d (f : K.complex ⟶ L.complex) (i : ℤ)
    (x : Carrier ((CochainComplex.mappingCone f).X i)) :
    coneComplexCoordinates f (i+1)
      ((((CochainComplex.mappingCone f).d i (i+1)).hom.baseChange ℂ) x) =
      (-((K.complex.d (i+1) (i+1+1)).hom.baseChange ℂ)
          (coneComplexCoordinates f i x).1,
        ((f.f (i+1)).hom.baseChange ℂ) (coneComplexCoordinates f i x).1 +
          ((L.complex.d i (i+1)).hom.baseChange ℂ) (coneComplexCoordinates f i x).2) := by
  induction x using TensorProduct.induction_on with
  | zero => simp; rfl
  | tmul z x =>
    simp only [LinearMap.baseChange_tmul, coneComplexCoordinates_tmul, coneCoordinates_d,
      TensorProduct.tmul_neg, TensorProduct.tmul_add]
  | add x y hx hy =>
    simp only [map_add, hx, hy, Prod.fst_add, Prod.snd_add]
    apply Prod.ext <;> simp <;> abel
/-- Book 3.22 weight filtration: the shifted source has weight index m-1. -/
def coneWeight (f : K.complex ⟶ L.complex) (i : ℤ) :
    IncreasingFiltration ℚ ((CochainComplex.mappingCone f).X i) where
  step m := (((K.weight (i+1)).step (m-1)).prod ((L.weight i).step m)).comap
    (coneCoordinates f i).toLinearMap
  monotone := by
    intro a b hab x hx
    exact ⟨(K.weight (i+1)).monotone (by omega) hx.1,
      (L.weight i).monotone hab hx.2⟩
  bounded := by
    obtain ⟨a,b,ha,hb⟩ := (K.weight (i+1)).bounded
    obtain ⟨c,d,hc,hd⟩ := (L.weight i).bounded
    have h1 : (K.weight (i+1)).step (min (a+1) c - 1) = ⊥ := bot_unique (by
      rw [← ha]; exact (K.weight (i+1)).monotone (by omega))
    have h2 : (L.weight i).step (min (a+1) c) = ⊥ := bot_unique (by
      rw [← hc]; exact (L.weight i).monotone (min_le_right _ _))
    have h3 : (K.weight (i+1)).step (max (b+1) d - 1) = ⊤ := top_unique (by
      rw [← hb]; exact (K.weight (i+1)).monotone (by omega))
    have h4 : (L.weight i).step (max (b+1) d) = ⊤ := top_unique (by
      rw [← hd]; exact (L.weight i).monotone (le_max_right _ _))
    refine ⟨min (a+1) c, max (b+1) d, ?_, ?_⟩
    · rw [h1,h2,Submodule.prod_bot,Submodule.comap_bot]
      exact LinearMap.ker_eq_bot.mpr (coneCoordinates f i).injective
    · simp [h3,h4]

/-- The same Hodge index on both summands, through actual complexification. -/
def coneHodge (f : K.complex ⟶ L.complex) (i : ℤ) :
    DecreasingFiltration ℂ (Carrier ((CochainComplex.mappingCone f).X i)) where
  step p := (((K.hodge (i+1)).step p).prod ((L.hodge i).step p)).comap
    (coneComplexCoordinates f i).toLinearMap
  antitone := by
    intro a b hab x hx
    exact ⟨(K.hodge (i+1)).antitone hab hx.1,(L.hodge i).antitone hab hx.2⟩
  bounded := by
    obtain ⟨a,b,ha,hb⟩ := (K.hodge (i+1)).bounded
    obtain ⟨c,d,hc,hd⟩ := (L.hodge i).bounded
    have h1 : (K.hodge (i+1)).step (min a c) = ⊤ := top_unique (by
      rw [← ha]; exact (K.hodge (i+1)).antitone (min_le_left _ _))
    have h2 : (L.hodge i).step (min a c) = ⊤ := top_unique (by
      rw [← hc]; exact (L.hodge i).antitone (min_le_right _ _))
    have h3 : (K.hodge (i+1)).step (max b d) = ⊥ := bot_unique (by
      rw [← hb]; exact (K.hodge (i+1)).antitone (le_max_left _ _))
    have h4 : (L.hodge i).step (max b d) = ⊥ := bot_unique (by
      rw [← hd]; exact (L.hodge i).antitone (le_max_right _ _))
    refine ⟨min a c,max b d,?_,?_⟩
    · simp [h1,h2]
    · rw [h3,h4,Submodule.prod_bot,Submodule.comap_bot]
      exact LinearMap.ker_eq_bot.mpr (coneComplexCoordinates f i).injective

 theorem coneWeight_preserves (f : Map K L) (i j m : ℤ) :
    ((coneWeight f.chainMap i).step m).map
      ((CochainComplex.mappingCone f.chainMap).d i j).hom ≤
        (coneWeight f.chainMap j).step m := by
  rintro z ⟨x,hx,rfl⟩
  by_cases hij : i+1=j
  · subst j
    change coneCoordinates f.chainMap (i+1)
      (((CochainComplex.mappingCone f.chainMap).d i (i+1)).hom x) ∈
      ((K.weight (i+1+1)).step (m-1)).prod ((L.weight (i+1)).step m)
    rw [coneCoordinates_d]
    exact ⟨Submodule.neg_mem _ (K.weight_preserves (i+1) (i+1+1) (m-1) ⟨_,hx.1,rfl⟩),
      Submodule.add_mem _
        ((L.weight (i+1)).monotone (by omega)
          (f.weight_preserves (i+1) (m-1) ⟨_,hx.1,rfl⟩))
        (L.weight_preserves i (i+1) m ⟨_,hx.2,rfl⟩)⟩
  · rw [(CochainComplex.mappingCone f.chainMap).shape i j hij]
    exact Submodule.zero_mem _

 theorem coneHodge_preserves (f : Map K L) (i j : ℤ) :
    (coneHodge f.chainMap i).Preserves (coneHodge f.chainMap j)
      (((CochainComplex.mappingCone f.chainMap).d i j).hom.baseChange ℂ) := by
  intro p
  rintro z ⟨x,hx,rfl⟩
  by_cases hij : i+1=j
  · subst j
    change coneComplexCoordinates f.chainMap (i+1)
      ((((CochainComplex.mappingCone f.chainMap).d i (i+1)).hom.baseChange ℂ) x) ∈
      ((K.hodge (i+1+1)).step p).prod ((L.hodge (i+1)).step p)
    rw [coneComplexCoordinates_d]
    exact ⟨Submodule.neg_mem _ (K.hodge_preserves (i+1) (i+1+1) p ⟨_,hx.1,rfl⟩),
      Submodule.add_mem _ (f.hodge_preserves (i+1) p ⟨_,hx.1,rfl⟩)
        (L.hodge_preserves i (i+1) p ⟨_,hx.2,rfl⟩)⟩
  · rw [(CochainComplex.mappingCone f.chainMap).shape i j hij]
    simp only [ModuleCat.hom_zero, LinearMap.baseChange_zero, LinearMap.zero_apply]
    exact Submodule.zero_mem _

/-- Actual filtered cone with the weight shift prescribed in Proposition 3.22. -/
def mixedCone (f : Map K L) : FilteredRationalCochainComplex.{u} where
  complex := CochainComplex.mappingCone f.chainMap
  weight := coneWeight f.chainMap
  hodge := coneHodge f.chainMap
  weight_preserves := coneWeight_preserves f
  hodge_preserves := coneHodge_preserves f
end FilteredRationalCochainComplex
end CodexAIGC.MixedHodge











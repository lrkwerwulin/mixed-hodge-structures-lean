import CodexAIGCGenericCohomologyWeightRange
import CodexAIGCBifilteredComplex

/-!
# Peters–Steenbrink §3.5.2: Deligne's décalage of W

For a cochain complex with increasing W the *actual*
Dec(W) filtration is
  (Dec W)_m C^i = W_(m-i) C^i ∩ d^{-1}(W_(m-i-1) C^(i+1)).
This is the source filtration used before the absolute Hodge cone
in the book, not the naive step W_0.

The resulting genuine subcomplexes are defined without any sorry.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.PetersSteenbrink.Sec03_05
open CodexAIGC.MixedHodge
open CategoryTheory

variable {K : Type} [Field K] (C : WeightedCochainComplex K)

/-- The genuine Deligne décalage degree-i weight step, with the
incoming cochain degree shift and the differential preimage condition. -/
def decWeightStep (m i : ℤ) : Submodule K (C.complex.X i) :=
  (C.weight i).step (m-i) ⊓
    ((C.weight (i+1)).step (m-i-1)).comap
      (C.complex.d i (i+1)).hom

/-- The genuine d: DecW_m^i → DecW_m^j is well-defined. -/
theorem decWeight_preserves (m i j : ℤ) :
    (decWeightStep C m i).map (C.complex.d i j).hom ≤ decWeightStep C m j := by
  rintro z ⟨x,hx,rfl⟩
  by_cases hij : j = i+1
  · subst j
    have h0 : (C.complex.d i (i+1)).hom x ∈ (C.weight (i+1)).step (m-i-1) :=
      hx.2
    have hW : (C.complex.d i (i+1)).hom x ∈
        (C.weight (i+1)).step (m-(i+1)) :=
      (C.weight (i+1)).monotone (by omega) h0
    have hd : (C.complex.d (i+1) (i+1+1)).hom
        ((C.complex.d i (i+1)).hom x) = 0 := by
      have h := congrArg
        (fun f : C.complex.X i ⟶ C.complex.X (i+1+1) => f.hom x)
        (C.complex.d_comp_d i (i+1) (i+1+1))
      simpa only [ModuleCat.hom_comp, LinearMap.comp_apply,
        ModuleCat.hom_zero, LinearMap.zero_apply] using h
    refine ⟨hW, ?_⟩
    change (C.complex.d (i+1) (i+1+1)).hom
      ((C.complex.d i (i+1)).hom x) ∈
      (C.weight (i+1+1)).step (m-(i+1)-1)
    rw [hd]
    exact Submodule.zero_mem _
  · have hzero : C.complex.d i j = 0 :=
      C.complex.shape i j (by change i+1 ≠ j; omega)
    rw [hzero]
    simp

/-- The actual Dec(W)_m subcomplex, not a formal placeholder. -/
def decWeightComplex (m : ℤ) : CochainComplex (ModuleCat K) ℤ where
  X i := ModuleCat.of K (decWeightStep C m i)
  d i j := ModuleCat.ofHom <|
    ((C.complex.d i j).hom.comp (decWeightStep C m i).subtype).codRestrict
      (decWeightStep C m j) (fun x => decWeight_preserves C m i j ⟨x.val,x.property,rfl⟩)
  shape i j hij := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change (C.complex.d i j).hom x.val = 0
    rw [C.complex.shape i j hij]
    rfl
  d_comp_d' i j k hij hjk := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    exact congrArg (fun f => f.hom x.val) (C.complex.d_comp_d i j k)

/-- The canonical inclusion of the décalage weight step into C. -/
def decWeightInclusion (m : ℤ) : decWeightComplex C m ⟶ C.complex where
  f i := ModuleCat.ofHom (decWeightStep C m i).subtype
  comm' i j hij := by apply ModuleCat.hom_ext; rfl

variable (D : BifilteredCochainComplex ℂ)

/-- The precise intersection (Dec W)_m ∩ F^p in degree i. -/
def decWeightHodgeStep (m p i : ℤ) : Submodule ℂ (D.complex.X i) :=
  decWeightStep D.toWeightedCochainComplex m i ⊓ (D.filtration i).step p

theorem decWeightHodge_preserves (m p i j : ℤ) :
    (decWeightHodgeStep D m p i).map (D.complex.d i j).hom ≤
      decWeightHodgeStep D m p j := by
  rintro z ⟨x,hx,rfl⟩
  exact ⟨decWeight_preserves D.toWeightedCochainComplex m i j
      ⟨x,hx.1,rfl⟩, D.filtration_preserves i j p ⟨x,hx.2,rfl⟩⟩

/-- The actual bifiltered intersection subcomplex required as an entry
of the absolute-Hodge comparison cone. -/
def decWeightHodgeComplex (m p : ℤ) :
    CochainComplex (ModuleCat ℂ) ℤ where
  X i := ModuleCat.of ℂ (decWeightHodgeStep D m p i)
  d i j := ModuleCat.ofHom <|
    ((D.complex.d i j).hom.comp (decWeightHodgeStep D m p i).subtype).codRestrict
      (decWeightHodgeStep D m p j)
      (fun x => decWeightHodge_preserves D m p i j ⟨x.val,x.property,rfl⟩)
  shape i j hij := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change (D.complex.d i j).hom x.val = 0
    rw [D.complex.shape i j hij]
    rfl
  d_comp_d' i j k hij hjk := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    exact congrArg (fun f => f.hom x.val) (D.complex.d_comp_d i j k)

/-- Canonical inclusion of (Dec W)_m∩F^p into the complexified complex. -/
def decWeightHodgeInclusion (m p : ℤ) :
    decWeightHodgeComplex D m p ⟶ D.complex where
  f i := ModuleCat.ofHom (decWeightHodgeStep D m p i).subtype
  comm' i j hij := by apply ModuleCat.hom_ext; rfl

end CodexAIGC.MixedHodge.PetersSteenbrink.Sec03_05

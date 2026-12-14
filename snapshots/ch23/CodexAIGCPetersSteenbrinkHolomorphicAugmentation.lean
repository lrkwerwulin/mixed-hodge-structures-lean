import CodexAIGCPetersSteenbrinkCh04Foundations
import CodexAIGCClosedSingleDegreeChainMap

/-! The inclusion of the complex constant sheaf into holomorphic de Rham forms. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1200000
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite HomologicalComplex
attribute [local instance] Classical.propDecidable
namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch04
open NativeModuleSheaves NativeSheafFilteredComplexData

theorem exists_holomorphicConstantForm (X : AnalyticManifold)
    (V : Opens X.space) (c : ℂ) :
    ∃! a : HolomorphicForm X V 0, ∀ e z, z ∈ chartDomain X V e →
      ∀ v : Fin 0 → Coordinates X, a.val e z v = c := by
  let A : Alt X 0 := ContinuousAlternatingMap.constOfIsEmpty ℂ (Coordinates X) (Fin 0) c
  let a : HolomorphicForm X V 0 :=
    ⟨fun e z => if z ∈ chartDomain X V e then A else 0, by
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · intro e z hz
        exact if_neg hz
      · intro e f x hx he hf v
        have heV : e.val x ∈ chartDomain X V e :=
          ⟨e.val.map_source he, by simpa only [Set.mem_preimage, e.val.left_inv he] using hx⟩
        have hfV : f.val x ∈ chartDomain X V f :=
          ⟨f.val.map_source hf, by simpa only [Set.mem_preimage, f.val.left_inv hf] using hx⟩
        simp only [if_pos heV, if_pos hfV]
        rfl
      · intro e
        exact AnalyticOnNhd.congr (e.val.isOpen_inter_preimage_symm isOpen_interior)
          (show AnalyticOnNhd ℂ (fun _ : Coordinates X => A) (chartDomain X V e) from
            analyticOnNhd_const) (fun z hz => (if_pos hz).symm)⟩
  have ha (e : Chart X) (z : Coordinates X) (hz : z ∈ chartDomain X V e)
      (v : Fin 0 → Coordinates X) : a.val e z v = c := by
    change (if z ∈ chartDomain X V e then A else 0) v = c
    rw [if_pos hz]
    rfl
  refine ⟨a, ha, ?_⟩
  intro b hb
  apply Subtype.ext
  funext e z
  ext v
  by_cases hz : z ∈ chartDomain X V e
  · exact (hb e z hz v).trans (ha e z hz v).symm
  · rw [b.property.1.1 e z hz, a.property.1.1 e z hz]

def holomorphicConstantForm (X : AnalyticManifold) (V : Opens X.space) (c : ℂ) :=
  Classical.choose (exists_holomorphicConstantForm X V c)

def holomorphicConstantZeroPresheaf (X : AnalyticManifold) :
    (Functor.const (Opens X.space)ᵒᵖ).obj (ModuleCat.of ℂ ℂ) ⟶ holomorphicFormPresheaf X 0 where
  app V := ModuleCat.ofHom
    { toFun c := holomorphicConstantForm X V.unop c
      map_add' := by
        intro c d
        apply Eq.symm
        apply (Classical.choose_spec (exists_holomorphicConstantForm X V.unop (c+d))).2
        intro e z hz v
        change (holomorphicConstantForm X V.unop c).val e z v +
          (holomorphicConstantForm X V.unop d).val e z v = c+d
        exact congrArg₂ (fun a b : ℂ => a+b)
          ((Classical.choose_spec (exists_holomorphicConstantForm X V.unop c)).1 e z hz v)
          ((Classical.choose_spec (exists_holomorphicConstantForm X V.unop d)).1 e z hz v)
      map_smul' := by
        intro r c
        apply Eq.symm
        apply (Classical.choose_spec (exists_holomorphicConstantForm X V.unop (r • c))).2
        intro e z hz v
        change r * (holomorphicConstantForm X V.unop c).val e z v = r*c
        exact congrArg (fun a : ℂ => r*a)
          ((Classical.choose_spec (exists_holomorphicConstantForm X V.unop c)).1 e z hz v) }
  naturality := by
    intro V W f
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro c
    change holomorphicConstantForm X W.unop c =
      formRestrict X (leOfHom f.unop) 0 (holomorphicConstantForm X V.unop c)
    apply Eq.symm
    apply (Classical.choose_spec (exists_holomorphicConstantForm X W.unop c)).2
    intro e z hz v
    change (if z ∈ chartDomain X W.unop e then
      (holomorphicConstantForm X V.unop c).val e z else 0) v = c
    rw [if_pos hz]
    exact (Classical.choose_spec (exists_holomorphicConstantForm X V.unop c)).1 e z
      ⟨hz.1, interior_mono (leOfHom f.unop) hz.2⟩ v

def holomorphicConstantZero (X : AnalyticManifold) :
    constantSheaf ℂ X.space ⟶ holomorphicFormSheaf X 0 :=
  (presheafToSheaf (Opens.grothendieckTopology X.space) (ModuleCat ℂ)).map
    (holomorphicConstantZeroPresheaf X)

theorem exists_holomorphicConstantAugmentation (X : AnalyticManifold) :
    ∃! a : constantComplex ℂ X.space ⟶ holomorphicDeRham X,
      a.f 0 =
        (HomologicalComplex.singleObjXSelf (.up ℤ) 0 (constantSheaf ℂ X.space)).hom ≫
        holomorphicConstantZero X ≫
        ((holomorphicDeRhamNat X).extendXIso ComplexShape.embeddingUpNat
          (show ComplexShape.embeddingUpNat.f 0 = (0 : ℤ) from rfl)).inv := by
  have hd (V : Opens X.space) (c : ℂ) :
      formDerivative X V 0 (holomorphicConstantForm X V c) = 0 := by
    apply Subtype.ext
    funext e z
    change (if z ∈ chartDomain X V e then
      extDeriv ((holomorphicConstantForm X V c).val e) z else 0) = 0
    by_cases hz : z ∈ chartDomain X V e
    · rw [if_pos hz]
      let A : Alt X 0 := ContinuousAlternatingMap.constOfIsEmpty ℂ (Coordinates X) (Fin 0) c
      have he : (holomorphicConstantForm X V c).val e =ᶠ[nhds z]
          (fun _ : Coordinates X => A) := by
        filter_upwards [(e.val.isOpen_inter_preimage_symm isOpen_interior).mem_nhds hz] with w hw
        ext v
        exact (Classical.choose_spec (exists_holomorphicConstantForm X V c)).1 e w hw v
      rw [he.extDeriv_eq]
      ext v
      simp [extDeriv, ContinuousAlternatingMap.alternatizeUncurryFin_apply]
    · exact if_neg hz
  let F : ((Opens X.space)ᵒᵖ ⥤ ModuleCat.{0} ℂ) ⥤ ModuleSheaf ℂ X.space :=
    presheafToSheaf (Opens.grothendieckTopology X.space) (ModuleCat ℂ)
  let δ : holomorphicFormPresheaf X 0 ⟶ holomorphicFormPresheaf X 1 :=
    { app := fun V => ModuleCat.ofHom (formDerivative X V.unop 0)
      naturality := by
        intro V W f
        apply ModuleCat.hom_ext
        exact formDerivative_restrict X (leOfHom f.unop) 0 }
  have hP : holomorphicConstantZeroPresheaf X ≫ δ = 0 := by
    apply NatTrans.ext
    funext V
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro c
    exact hd V.unop c
  have hz : holomorphicConstantZero X ≫ (holomorphicDeRhamNat X).d 0 1 = 0 := by
    change F.map (holomorphicConstantZeroPresheaf X) ≫ F.map δ = 0
    rw [← F.map_comp, hP]
    exact F.map_zero _ _
  let M := constantSheaf ℂ X.space
  let K := holomorphicDeRhamNat X
  let u := (HomologicalComplex.singleObjXSelf (.up ℤ) 0 M).hom ≫
    holomorphicConstantZero X ≫
      (K.extendXIso ComplexShape.embeddingUpNat (show ComplexShape.embeddingUpNat.f 0 = (0 : ℤ) from rfl)).inv
  apply CodexAIGC.ClosedSingleDegreeChainMap.exists_map M (holomorphicDeRham X) u
  change u ≫ (K.extend ComplexShape.embeddingUpNat).d 0 1 = 0
  rw [K.extend_d_eq ComplexShape.embeddingUpNat
    (show ComplexShape.embeddingUpNat.f 0 = (0 : ℤ) from rfl)
    (show ComplexShape.embeddingUpNat.f 1 = (1 : ℤ) from rfl)]
  dsimp [u]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [← Category.assoc (holomorphicConstantZero X), hz, zero_comp, comp_zero]

def holomorphicConstantAugmentation (X : AnalyticManifold) :=
  Classical.choose (exists_holomorphicConstantAugmentation X)

theorem holomorphicConstantAugmentation_quasiIso (X : AnalyticManifold) :
    QuasiIso (holomorphicConstantAugmentation X) := by sorry

end CodexAIGC.MixedHodge.PetersSteenbrink.Ch04

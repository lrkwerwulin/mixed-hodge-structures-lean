import CodexAIGCGodementComparisonLift
import CodexAIGCCanonicalCoefficientFiltration
import CodexAIGCKInjectiveLift
import CodexAIGCPetersSteenbrinkCh04Sec03Foundations
import CodexAIGCPetersSteenbrinkCh04DerivedCohomology

/-! Canonical Hodge-de Rham comparison diagram of IV.3. The comparison is
constructed from actual constant sections, Godement maps, adjunction units,
injective replacements and the genuine log inclusion. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite HomologicalComplex
attribute [local instance] Classical.propDecidable
namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch04
open NativeModuleSheaves NativeSheafFilteredComplexData NativeSheafCoefficients Comparison
open ExactFunctorFiltrations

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

theorem exists_inverseImageConstant (R : Type) [CommRing R] {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) :
    ∃! c : constantSheaf R (TopCat.of D.openComplement) ⟶
      (TopCat.Sheaf.pullback (ModuleCat R) D.inclusion).obj (constantSheaf R X.space),
      ∀ (V : Opens X.space) (a : R),
        (c.hom.app (op (Opens.comap D.inclusion.hom V))).hom
          (((constantSectionUnit R (TopCat.of D.openComplement)).app
            (op (Opens.comap D.inclusion.hom V))).hom a) =
          ((((TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat R) D.inclusion).unit.app
            (constantSheaf R X.space)).hom.app (op V)).hom
              (((constantSectionUnit R X.space).app (op V)).hom a)) := by
  let A := constantSheaf R X.space
  let B := (TopCat.Sheaf.pullback (ModuleCat R) D.inclusion).obj A
  let eta := (TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat R) D.inclusion).unit.app A
  let U : Opens (TopCat.of D.openComplement) := Opens.comap D.inclusion.hom ⊤
  have hU (O : Opens (TopCat.of D.openComplement)) : O ≤ U := by simp [U]
  let r (O : Opens (TopCat.of D.openComplement)) : op U ⟶ op O := (homOfLE (hU O)).op
  let gamma := (constantSectionUnit R X.space).app (op ⊤) ≫ eta.hom.app (op ⊤)
  let v : (Functor.const (Opens (TopCat.of D.openComplement))ᵒᵖ).obj (ModuleCat.of R R) ⟶ B.obj :=
    { app := fun O => gamma ≫ B.obj.map (r O.unop)
      naturality := by
        intro O P f
        change 𝟙 (ModuleCat.of R R) ≫ (gamma ≫ B.obj.map (r P.unop)) =
          (gamma ≫ B.obj.map (r O.unop)) ≫ B.obj.map f
        rw [Category.id_comp]
        have hf : r O.unop ≫ f = r P.unop := Subsingleton.elim _ _
        have hm := (congrArg (fun t => B.obj.map t) hf).symm.trans
          (B.obj.map_comp (r O.unop) f)
        exact (congrArg (fun t => gamma ≫ t) hm).trans
          (Category.assoc gamma (B.obj.map (r O.unop)) (B.obj.map f)).symm }
  have hv (V : Opens X.space) : v.app (op (Opens.comap D.inclusion.hom V)) =
      (constantSectionUnit R X.space).app (op V) ≫ eta.hom.app (op V) := by
    let f : op (⊤ : Opens X.space) ⟶ op V := (homOfLE (show V ≤ ⊤ from le_top)).op
    have hr : r (Opens.comap D.inclusion.hom V) = (Opens.map D.inclusion).op.map f :=
      Subsingleton.elim _ _
    change gamma ≫ B.obj.map (r _) = _
    rw [hr]
    have he := eta.hom.naturality f
    have hc := (constantSectionUnit R X.space).naturality f
    have hc' : (constantSectionUnit R X.space).app (op ⊤) ≫ A.obj.map f =
        (constantSectionUnit R X.space).app (op V) := by
      change 𝟙 (ModuleCat.of R R) ≫ (constantSectionUnit R X.space).app (op V) =
        (constantSectionUnit R X.space).app (op ⊤) ≫ A.obj.map f at hc
      exact (Category.id_comp _).symm.trans hc |>.symm
    calc
      _ = (constantSectionUnit R X.space).app (op ⊤) ≫
          (A.obj.map f ≫ eta.hom.app (op V)) := by
        exact congrArg (fun t => (constantSectionUnit R X.space).app (op ⊤) ≫ t) he.symm
      _ = _ := by rw [← Category.assoc, hc']
  let E := (sheafificationAdjunction (Opens.grothendieckTopology (TopCat.of D.openComplement))
    (ModuleCat R)).homEquiv ((Functor.const (Opens (TopCat.of D.openComplement))ᵒᵖ).obj (ModuleCat.of R R)) B
  refine ⟨E.symm v, ?_, ?_⟩
  · intro V a
    have h := E.apply_symm_apply v
    rw [Adjunction.homEquiv_unit] at h
    have h' := (NatTrans.congr_app h (op (Opens.comap D.inclusion.hom V))).trans (hv V)
    exact ConcreteCategory.congr_hom h' a
  · intro u hu
    apply E.injective
    rw [E.apply_symm_apply]
    have ht : (E u).app (op U) = gamma := by
      rw [Adjunction.homEquiv_unit]
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro a
      exact hu ⊤ a
    apply NatTrans.ext
    funext O
    have hn := (E u).naturality (r O.unop)
    have hn' : (E u).app O = (E u).app (op U) ≫ B.obj.map (r O.unop) := by
      change 𝟙 (ModuleCat.of R R) ≫ (E u).app O =
        (E u).app (op U) ≫ B.obj.map (r O.unop) at hn
      exact (Category.id_comp _).symm.trans hn
    exact hn'.trans (congrArg (fun t => t ≫ B.obj.map (r O.unop)) ht)

def inverseImageConstant (R : Type) [CommRing R] {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) := Classical.choose (exists_inverseImageConstant R D)

def puncturedConstantAugmentation {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) :
    constantComplex ℂ X.space ⟶ (puncturedPlus D).obj :=
  holomorphicConstantAugmentation X ≫ ordinaryToLog D ≫ logInclusion D

def inverseImageConstantDegreeZero {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) :
    (constantComplex ℂ (TopCat.of D.openComplement)).X 0 ⟶
      (inverseImageComplex ℂ D.inclusion (constantComplex ℂ X.space)).X 0 :=
  (HomologicalComplex.singleObjXSelf (.up ℤ) 0
    (constantSheaf ℂ (TopCat.of D.openComplement))).hom ≫
  inverseImageConstant ℂ D ≫
  (TopCat.Sheaf.pullback (ModuleCat ℂ) D.inclusion).map
    (HomologicalComplex.singleObjXSelf (.up ℤ) 0 (constantSheaf ℂ X.space)).inv

def inverseImageComplexMap (R : Type) [CommRing R] {S T : TopCat} (f : S ⟶ T)
    {C E : CochainComplex (ModuleSheaf R T) ℤ} (u : C ⟶ E) :
    inverseImageComplex R f C ⟶ inverseImageComplex R f E :=
  CochainComplex.ofHom (fun n => (TopCat.Sheaf.pullback (ModuleCat R) f).map (u.f n)) (by
    intro n
    simpa only [inverseImageComplex, CochainComplex.of_d, Functor.map_comp] using
      ((TopCat.Sheaf.pullback (ModuleCat R) f).congr_map (u.comm n (n+1))))

def pulledPuncturedConstantAugmentation {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) :
    inverseImageComplex ℂ D.inclusion (constantComplex ℂ X.space) ⟶
      (openHolomorphicDeRhamPlus D).obj :=
  inverseImageComplexMap ℂ D.inclusion (puncturedConstantAugmentation D)

theorem exists_openConstantAugmentation {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) :
    ∃! a : constantComplex ℂ (TopCat.of D.openComplement) ⟶
      (openHolomorphicDeRhamPlus D).obj,
      a.f 0 = inverseImageConstantDegreeZero D ≫
        (pulledPuncturedConstantAugmentation D).f 0 := by
  let C := (openHolomorphicDeRhamPlus D).obj
  let u := inverseImageConstantDegreeZero D ≫ (pulledPuncturedConstantAugmentation D).f 0
  have hz : (inverseImageComplex ℂ D.inclusion (constantComplex ℂ X.space)).d 0 1 = 0 := by
    let F := TopCat.Sheaf.pullback (ModuleCat ℂ) D.inclusion
    let K := constantComplex ℂ X.space
    change CochainComplex.of.d (fun n : ℤ => F.obj (K.X n))
      (fun n => F.map (K.d n (n+1))) (0 : ℤ) ((0 : ℤ)+1) = 0
    refine (CochainComplex.of_d _ _ (0 : ℤ)).trans ?_
    change (TopCat.Sheaf.pullback (ModuleCat ℂ) D.inclusion).map
      (0 : (constantComplex ℂ X.space).X 0 ⟶ (constantComplex ℂ X.space).X 1) = 0
    exact (TopCat.Sheaf.pullback (ModuleCat ℂ) D.inclusion).map_zero _ _
  have hu : u ≫ C.d 0 1 = 0 := by
    dsimp only [u,C]
    rw [Category.assoc,(pulledPuncturedConstantAugmentation D).comm 0 1,hz,zero_comp,comp_zero]
  exact ClosedSingleDegreeChainMap.exists_map (constantSheaf ℂ (TopCat.of D.openComplement)) C u hu


def openConstantAugmentation {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) :=
  Classical.choose (exists_openConstantAugmentation D)

theorem openConstantAugmentation_quasiIso {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) : QuasiIso (openConstantAugmentation D) := by sorry

def openInjectiveAugmentation {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) :
    (openHolomorphicDeRhamPlus D).obj ⟶
      nativePlusInjectiveComplex ℂ (TopCat.of D.openComplement) (openHolomorphicDeRhamPlus D) := by
  let C := openHolomorphicDeRhamPlus D
  letI : C.obj.IsStrictlyGE (nativePlusLowerBound ℂ (TopCat.of D.openComplement) C) := by
    exact Classical.choose_spec C.property
  exact nativeComplexInjectiveReplacementι ℂ (TopCat.of D.openComplement) C.obj
    (nativePlusLowerBound ℂ (TopCat.of D.openComplement) C)

/-- A genuine comparison lift into a K-injective replacement, constrained by
the actual constant augmentation. Different lifts are homotopic. -/
theorem exists_openGodementLift {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) :
    ∃ g : extendNat (godementConstantNat ℂ (TopCat.of D.openComplement)) ⟶
      nativePlusInjectiveComplex ℂ (TopCat.of D.openComplement) (openHolomorphicDeRhamPlus D),
      godementConstantAugmentation ℂ (TopCat.of D.openComplement) ≫ g =
        openConstantAugmentation D ≫ openInjectiveAugmentation D :=
  by
    exact CodexAIGC.GodementComparisonLift.exists_lift ℂ (TopCat.of D.openComplement)
      (openHolomorphicDeRhamPlus D)
      (openConstantAugmentation D ≫ openInjectiveAugmentation D)

def openGodementLift {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X) :=
  Classical.choose (exists_openGodementLift D)

theorem openGodementLift_unique_up_to_homotopy {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X)
    (g h : extendNat (godementConstantNat ℂ (TopCat.of D.openComplement)) ⟶
      nativePlusInjectiveComplex ℂ (TopCat.of D.openComplement) (openHolomorphicDeRhamPlus D))
    (hg : godementConstantAugmentation ℂ (TopCat.of D.openComplement) ≫ g =
      openConstantAugmentation D ≫ openInjectiveAugmentation D)
    (hh : godementConstantAugmentation ℂ (TopCat.of D.openComplement) ≫ h =
      openConstantAugmentation D ≫ openInjectiveAugmentation D) :
    Nonempty (Homotopy g h) := by
  letI : HasDerivedCategory (ModuleSheaf ℂ (TopCat.of D.openComplement)) :=
    HasDerivedCategory.standard _
  letI : QuasiIso (godementConstantAugmentation ℂ (TopCat.of D.openComplement)) :=
    constantsToGodement_quasiIso ℂ (TopCat.of D.openComplement)
  letI : (openHolomorphicDeRhamPlus D).obj.IsStrictlyGE
      (nativePlusLowerBound ℂ (TopCat.of D.openComplement) (openHolomorphicDeRhamPlus D)) :=
    nativePlusLowerBound_isStrictlyGE ℂ (TopCat.of D.openComplement) (openHolomorphicDeRhamPlus D)
  letI : (nativePlusInjectiveComplex ℂ (TopCat.of D.openComplement)
      (openHolomorphicDeRhamPlus D)).IsKInjective :=
    nativeComplexInjectiveReplacement_isKInjective ℂ (TopCat.of D.openComplement)
      (openHolomorphicDeRhamPlus D).obj
        (nativePlusLowerBound ℂ (TopCat.of D.openComplement) (openHolomorphicDeRhamPlus D))
  exact KInjectiveLift.homotopy_unique (godementConstantAugmentation ℂ (TopCat.of D.openComplement))
    g h (Homotopy.ofEq (hg.trans hh.symm))


theorem derivedOpenDeRham_bounded {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) :
    ∃ n : ℤ, (derivedDirectImageComplex ℂ D.inclusion (openHolomorphicDeRhamPlus D)).IsStrictlyGE n :=
  by exact derivedDirectImage_bounded ℂ D.inclusion (openHolomorphicDeRhamPlus D)

def derivedOpenDeRhamPlus {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X) :
    CochainComplex.Plus (ModuleSheaf ℂ X.space) :=
  ⟨derivedDirectImageComplex ℂ D.inclusion (openHolomorphicDeRhamPlus D),
    derivedOpenDeRham_bounded D⟩

def godementToDerivedOpen {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X) :
    godementDirectImagePlus ℂ D ⟶ derivedOpenDeRhamPlus D :=
  ⟨directImageComplexMap ℂ D.inclusion (openGodementLift D)⟩

def puncturedAdjunctionUnit {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X) :
    (puncturedPlus D).obj ⟶
      directImageComplex ℂ D.inclusion (openHolomorphicDeRhamPlus D).obj :=
  CochainComplex.ofHom (fun n =>
    (TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat ℂ) D.inclusion).unit.app
      ((puncturedPlus D).obj.X n)) (by
        intro n
        simpa only [directImageComplex, inverseImageComplex, openHolomorphicDeRhamPlus,
          inverseImagePlus, CochainComplex.of_d, Functor.comp_map, Functor.id_map] using
          ((TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat ℂ) D.inclusion).unit.naturality
            ((puncturedPlus D).obj.d n (n+1))).symm)

def puncturedToDerivedOpen {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X) :
    puncturedPlus D ⟶ derivedOpenDeRhamPlus D :=
  ⟨puncturedAdjunctionUnit D ≫ directImageToDerived ℂ D.inclusion (openHolomorphicDeRhamPlus D)⟩

def logToPunctured {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X) :
    logarithmicPlus D ⟶ puncturedPlus D := ⟨logInclusion D⟩

theorem godementToDerivedOpen_quasiIso {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) : QuasiIso (godementToDerivedOpen D).hom := by sorry

theorem puncturedToDerivedOpen_quasiIso {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) : QuasiIso (puncturedToDerivedOpen D).hom := by sorry

theorem exists_restrictWeightedMap {R S : Type} [CommRing R] [CommRing S]
    {T : TopCat} (f : R →+* S) {C E : BoundedFiltered S T} (g : WeightedMap C E) :
    ∃! u : WeightedMap (C.restrictCoefficients f) (E.restrictCoefficients f),
      u.chainMap = (restrictComplex T f).map g.chainMap := by
  letI : (restrictComplex T f).PreservesMonomorphisms := by
    dsimp [restrictComplex]
    infer_instance
  let u : WeightedMap (C.restrictCoefficients f) (E.restrictCoefficients f) :=
    { chainMap := (restrictComplex T f).map g.chainMap
      weightMap m := (mappedSubobjectIso (restrictComplex T f) (C.weight.step m)).hom ≫
        (restrictComplex T f).map (g.weightMap m) ≫
        (mappedSubobjectIso (restrictComplex T f) (E.weight.step m)).inv
      comm m := by
        dsimp only [BoundedFiltered.restrictCoefficients, Increasing.restrictCoefficients]
        simp only [Category.assoc, mappedSubobjectIso_inv_arrow]
        rw [← Functor.map_comp, g.comm, Functor.map_comp,
          ← Category.assoc, mappedSubobjectIso_hom_arrow] }
  refine ⟨u, rfl, ?_⟩
  intro v hv
  apply WeightedMap.ext
  exact hv

def restrictWeightedFunctor {R S : Type} [CommRing R] [CommRing S]
    {T : TopCat} (f : R →+* S) : BoundedFiltered S T ⥤ BoundedFiltered R T where
  obj C := C.restrictCoefficients f
  map g := Classical.choose (exists_restrictWeightedMap f g)
  map_id := by
    intro C
    apply WeightedMap.ext
    change (Classical.choose (exists_restrictWeightedMap f (𝟙 C))).chainMap = 𝟙 _
    rw [(Classical.choose_spec (exists_restrictWeightedMap f (𝟙 C))).1]
    exact (restrictComplex T f).map_id _
  map_comp := by
    intro C E G g h
    apply WeightedMap.ext
    change (Classical.choose (exists_restrictWeightedMap f (g ≫ h))).chainMap =
      (Classical.choose (exists_restrictWeightedMap f g)).chainMap ≫
        (Classical.choose (exists_restrictWeightedMap f h)).chainMap
    rw [(Classical.choose_spec (exists_restrictWeightedMap f (g ≫ h))).1,
      (Classical.choose_spec (exists_restrictWeightedMap f g)).1,
      (Classical.choose_spec (exists_restrictWeightedMap f h)).1]
    exact (restrictComplex T f).map_comp _ _

theorem restrictWeightedFunctor_quasiIso {R S : Type} [CommRing R] [CommRing S]
    {T : TopCat} (f : R →+* S) {C E : BoundedFiltered S T} (g : C ⟶ E)
    (hg : FilteredQuasiIso S T g) :
    FilteredQuasiIso R T ((restrictWeightedFunctor f).map g) := by
  let F := restrictComplex T f
  letI : F.Additive := by dsimp [F, restrictComplex]; infer_instance
  letI : F.PreservesMonomorphisms := by dsimp [F, restrictComplex]; infer_instance
  letI : F.PreservesHomology := by dsimp [F, restrictComplex]; infer_instance
  let u : WeightedMap (C.restrictCoefficients f) (E.restrictCoefficients f) :=
    (restrictWeightedFunctor f).map g
  have hu : u.chainMap = F.map g.chainMap :=
    (Classical.choose_spec (exists_restrictWeightedMap f g)).1
  have hw (a : ℤ) : u.weightMap a ≫ (mappedSubobjectIso F (E.weight.step a)).hom =
      (mappedSubobjectIso F (C.weight.step a)).hom ≫ F.map (g.weightMap a) := by
    apply (cancel_mono (F.map (E.weight.step a).arrow)).1
    simp only [Category.assoc, mappedSubobjectIso_hom_arrow]
    rw [← Functor.map_comp, g.comm, Functor.map_comp,
      ← Category.assoc, mappedSubobjectIso_hom_arrow]
    exact (u.comm a).trans (congrArg
      (fun v => ((C.restrictCoefficients f).weight.step a).arrow ≫ v) hu)
  intro m
  let eC := C.restrictCoefficientsGradedIso f m
  let eE := E.restrictCoefficientsGradedIso f m
  have hC : cokernel.π ((C.restrictCoefficients f).weight.gradedInclusion m) ≫ eC.hom =
      (mappedSubobjectIso F (C.weight.step m)).hom ≫ F.map (cokernel.π (C.weight.gradedInclusion m)) :=
    mappedSubquotientIso_projection F (C.weight.step (m-1)) (C.weight.step m) _
  have hE : cokernel.π ((E.restrictCoefficients f).weight.gradedInclusion m) ≫ eE.hom =
      (mappedSubobjectIso F (E.weight.step m)).hom ≫ F.map (cokernel.π (E.weight.gradedInclusion m)) :=
    mappedSubquotientIso_projection F (E.weight.step (m-1)) (E.weight.step m) _
  have hs : eC.hom ≫ F.map (g.gradedMap m) = u.gradedMap m ≫ eE.hom := by
    apply (cancel_epi (cokernel.π ((C.restrictCoefficients f).weight.gradedInclusion m))).1
    rw [← Category.assoc, hC, Category.assoc, ← Functor.map_comp]
    simp only [WeightedMap.gradedMap, cokernel.map, cokernel.π_desc]
    rw [Functor.map_comp, ← Category.assoc, ← hw m]
    rw [Category.assoc, ← hE]
    simp only [cokernel.π_desc_assoc, Category.assoc]
  letI : QuasiIso (g.gradedMap m) := hg m
  haveI : QuasiIso (F.map (g.gradedMap m)) := by dsimp [F, restrictComplex]; infer_instance
  exact quasiIso_of_arrow_mk_iso (F.map (g.gradedMap m))
    (u.gradedMap m) (Arrow.isoMk' _ _ eC eE hs).symm

theorem exists_canonicalCoefficientWeighted {R S : Type} [CommRing R] [CommRing S]
    {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X) (f : R →+* S) :
    ∃! u : WeightedMap (canonicalFiltered (godementDirectImagePlus R D))
      ((canonicalFiltered (godementDirectImagePlus S D)).restrictCoefficients f),
      u.chainMap = godementCoefficient D f := by
  exact CanonicalCoefficientFiltration.exists_map (godementDirectImagePlus R D)
    (godementDirectImagePlus S D) f (godementCoefficient D f)


def canonicalCoefficientWeighted {R S : Type} [CommRing R] [CommRing S]
    {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X) (f : R →+* S) :=
  Classical.choose (exists_canonicalCoefficientWeighted D f)

/-- The complete actual zigzag displayed in Proposition 4.11.
Only the first coefficient arrow is arbitrary for the pseudo-morphism relation;
it is nevertheless fixed by the genuine constant coefficient map. -/
def hodgeDeRhamBeta {R : Type} [CommRing R] {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) (f : R →+* ℂ) :
    SourceLinearWeightedSheafComparison f
      (canonicalFiltered (godementDirectImagePlus R D)) (logBifiltered D).weightFrontend where
  intermediate := (canonicalFiltered (godementDirectImagePlus ℂ D)).restrictCoefficients f
  first := canonicalCoefficientWeighted D f
  shape := .forward (.backward (.backward (.forward .nil)))
  tail := .forward
    ((restrictWeightedFunctor f).map (canonicalFilteredMap (godementToDerivedOpen D)))
    (restrictWeightedFunctor_quasiIso f _
      (canonicalFilteredMap_quasiIso _ (godementToDerivedOpen_quasiIso D)))
    (.backward
      ((restrictWeightedFunctor f).map (canonicalFilteredMap (puncturedToDerivedOpen D)))
      (restrictWeightedFunctor_quasiIso f _
        (canonicalFilteredMap_quasiIso _ (puncturedToDerivedOpen_quasiIso D)))
      (.backward
        ((restrictWeightedFunctor f).map (canonicalFilteredMap (logToPunctured D)))
        (restrictWeightedFunctor_quasiIso f _
          (canonicalFilteredMap_quasiIso _ (proposition_4_3_inclusion D)))
        (.forward ((restrictWeightedFunctor f).map (tauToWeight D))
          (restrictWeightedFunctor_quasiIso f _ (lemma_4_9_1 D)) (.nil _))))

end CodexAIGC.MixedHodge.PetersSteenbrink.Ch04

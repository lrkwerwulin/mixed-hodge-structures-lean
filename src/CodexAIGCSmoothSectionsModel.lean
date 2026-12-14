import CodexAIGCPetersSteenbrinkCh04GysinFoundations
import CodexAIGCNativeAcyclicReplacementComputationSquare
import CodexAIGCNativeAcyclicHypercohomologyNaturality
import CodexAIGCNativeStrictReplacementNormalization

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits HomologicalComplex TopologicalSpace Opposite
open scoped Manifold ContDiff
namespace CodexAIGC.SmoothSectionsModel
open MixedHodge MixedHodge.PetersSteenbrink.Ch04 MixedHodge.ManifoldDifferentialForms
open MixedHodge.NativeModuleSheaves MixedHodge.NativeSheafCoefficients
local instance (X : AnalyticManifold) : (nativeGlobalSections ℂ X.space).Additive :=
  Functor.additive_of_preserves_binary_products _

def natUnit (X : AnalyticManifold) : smoothGlobalNat X ⟶
    (((nativeGlobalSections ℂ X.space).mapHomologicalComplex (.up ℕ)).obj (smoothSheafDRNat X)) := by
  letI := atlasChartedSpace X
  letI := atlasRealManifold X
  let K := smoothSheafDRNat X
  let G := nativeGlobalSections ℂ X.space
  letI : G.IsRightAdjoint := by
    dsimp only [G,nativeGlobalSections]
    infer_instance
  letI : G.Additive := Functor.additive_of_preserves_binary_products _
  let W := NativeSheafCoefficients.wholeSections X.space ℂ
  let F : ((Opens X.space)ᵒᵖ ⥤ ModuleCat.{0} ℂ) ⥤ ModuleSheaf ℂ X.space :=
    presheafToSheaf (Opens.grothendieckTopology X.space) (ModuleCat ℂ)
  let s (p : ℕ) := ((sheafificationAdjunction
    (Opens.grothendieckTopology X.space) (ModuleCat ℂ)).unit.app
      (smoothFormPresheaf X p)).app (op ⊤)
  let delta (p : ℕ) : smoothFormPresheaf X p ⟶ smoothFormPresheaf X (p+1) :=
    { app := fun V => ModuleCat.ofHom (smoothD X V.unop p)
      naturality := by
        intro V U u
        letI := atlasChartedSpace X
        letI := atlasRealManifold X
        apply ModuleCat.hom_ext
        exact complexExteriorDerivativeLinear_comp_pullbackLinear
          (𝓘(ℝ, Coordinates X)) (𝓘(ℝ, Coordinates X)) p
          (fun x : U.unop => (⟨x.val, (leOfHom u.unop) x.property⟩ : V.unop))
          (contMDiff_inclusion (leOfHom u.unop)) }
  have hs (p : ℕ) : (smoothGlobalNat X).d p (p+1) ≫ s (p+1) =
      s p ≫ W.map (K.d p (p+1)) := by
    have h := (sheafificationAdjunction
      (Opens.grothendieckTopology X.space) (ModuleCat ℂ)).unit.naturality (delta p)
    have ht := NatTrans.congr_app h (op ⊤)
    simp only [Functor.id_map, Functor.comp_map, NatTrans.comp_app] at ht
    simp only [smoothGlobalNat, K, smoothSheafDRNat, CochainComplex.of_d]
    exact ht
  let a : smoothGlobalNat X ⟶ (G.mapHomologicalComplex (.up ℕ)).obj K :=
    { f := fun p => s p ≫ (NativeSheafCoefficients.globalSectionsWholeIso X.space ℂ).inv.app
        (smoothFormSheaf X p)
      comm' := by
        intro i j hij
        have hj : i+1=j := hij
        subst j
        let e := NativeSheafCoefficients.globalSectionsWholeIso X.space ℂ
        have he := e.inv.naturality (K.d i (i+1))
        change (s i ≫ e.inv.app (K.X i)) ≫ G.map (K.d i (i+1)) =
          (smoothGlobalNat X).d i (i+1) ≫ (s (i+1) ≫ e.inv.app (K.X (i+1)))
        calc
          _ = s i ≫ (e.inv.app (K.X i) ≫ G.map (K.d i (i+1))) := Category.assoc _ _ _
          _ = s i ≫ (W.map (K.d i (i+1)) ≫ e.inv.app (K.X (i+1))) :=
            congrArg (fun t => s i ≫ t) he.symm
          _ = (s i ≫ W.map (K.d i (i+1))) ≫ e.inv.app (K.X (i+1)) :=
            (Category.assoc _ _ _).symm
          _ = ((smoothGlobalNat X).d i (i+1) ≫ s (i+1)) ≫ e.inv.app (K.X (i+1)) :=
            congrArg (fun t => t ≫ e.inv.app (K.X (i+1))) (hs i).symm
          _ = _ := Category.assoc _ _ _ }
  exact a

def unit (X : AnalyticManifold) : smoothGlobal X ⟶
    (((nativeGlobalSections ℂ X.space).mapHomologicalComplex (.up ℤ)).obj (smoothSheafDR X)) :=
  ExtendToFunctorMap.map (nativeGlobalSections ℂ X.space) (smoothSheafDRNat X)
    ComplexShape.embeddingUpNat (natUnit X)

theorem unit_f (X : AnalyticManifold) (p : ℕ) : (unit X).f p =
    ((smoothGlobalNat X).extendXIso ComplexShape.embeddingUpNat rfl).hom ≫
      ((sheafificationAdjunction (Opens.grothendieckTopology X.space) (ModuleCat ℂ)).unit.app
        (smoothFormPresheaf X p)).app (op ⊤) ≫
      (globalSectionsWholeIso X.space ℂ).inv.app (smoothFormSheaf X p) ≫
      (nativeGlobalSections ℂ X.space).map
        ((smoothSheafDRNat X).extendXIso ComplexShape.embeddingUpNat rfl).inv := by
  exact ExtendToFunctorMap.map_f (nativeGlobalSections ℂ X.space) (smoothSheafDRNat X)
    ComplexShape.embeddingUpNat (natUnit X) p

instance unit_isIso (X : AnalyticManifold) : IsIso (unit X) := by
  letI := atlasChartedSpace X
  letI := atlasRealManifold X
  let J := 𝓘(ℝ, Coordinates X)
  have hP (p : ℕ) : TopCat.Presheaf.IsSheaf (smoothFormPresheaf X p) := by
    simpa only [smoothFormPresheaf,ComplexSmoothPresheafResolution.presheaf,smoothRestrict] using
      ComplexSmoothSheaf.isSheaf (M := X.space) J p
  haveI (p : ℕ) : IsIso ((natUnit X).f p) := by
    letI : IsIso ((sheafificationAdjunction (Opens.grothendieckTopology X.space)
      (ModuleCat ℂ)).unit.app (smoothFormPresheaf X p)) := isIso_toSheafify _ (hP p)
    change IsIso (((sheafificationAdjunction (Opens.grothendieckTopology X.space)
      (ModuleCat ℂ)).unit.app (smoothFormPresheaf X p)).app (op ⊤) ≫
      (globalSectionsWholeIso X.space ℂ).inv.app (smoothFormSheaf X p))
    infer_instance
  letI : IsIso (natUnit X) := HomologicalComplex.Hom.isIso_of_components _
  letI : IsIso (HomologicalComplex.extendMap (natUnit X) ComplexShape.embeddingUpNat) :=
    (ComplexShape.embeddingUpNat.extendFunctor (ModuleCat ℂ)).map_isIso (natUnit X)
  dsimp only [unit,ExtendToFunctorMap.map]
  infer_instance

theorem factor (X : AnalyticManifold) :
    smoothToGodement X = unit X ≫
      ((nativeGlobalSections ℂ X.space).mapHomologicalComplex (.up ℤ)).map
        ((nativeBoundedGodementTotalAugmentation ℂ X.space).app (smoothSheafPlus X)).hom := by
  apply ((Classical.choose_spec (exists_smoothToGodement X)).2 _ ?_).symm
  intro p
  change (unit X).f (p : ℤ) ≫ (nativeGlobalSections ℂ X.space).map
    (((nativeBoundedGodementTotalAugmentation ℂ X.space).app (smoothSheafPlus X)).hom.f p) = _
  rw [unit_f]
  simp only [Category.assoc,CategoryTheory.Functor.map_comp]

theorem acyclic (X : AnalyticManifold) (n : ℤ) :
    NativeGlobalSectionsAcyclic ℂ X.space ((smoothSheafPlus X).obj.X n) := by
  letI := atlasChartedSpace X
  letI := atlasRealManifold X
  letI : LocallyCompactSpace X.space := ChartedSpace.locallyCompactSpace (Coordinates X) X.space
  letI : SigmaCompactSpace X.space := by infer_instance
  let J := 𝓘(ℝ, Coordinates X)
  by_cases hn : 0 ≤ n
  · have he : ComplexShape.embeddingUpNat.f n.toNat = n := by
      change (n.toNat : ℤ) = n
      omega
    apply nativeGlobalSectionsAcyclic_of_iso ℂ X.space
      ((smoothSheafDRNat X).extendXIso ComplexShape.embeddingUpNat he).symm
    simpa only [smoothSheafDRNat,CochainComplex.of_X,smoothFormSheaf,smoothFormPresheaf,
      ComplexSmoothPresheafResolution.presheaf,smoothRestrict] using
      ComplexSmoothGammaAcyclic.globalSectionsAcyclic (M := X.space) J n.toNat
  · apply nativeGlobalSectionsAcyclic_of_isZero
    exact (smoothSheafDRNat X).isZero_extend_X ComplexShape.embeddingUpNat n (by
      intro p hp
      change (p : ℤ) = n at hp
      omega)

end CodexAIGC.SmoothSectionsModel

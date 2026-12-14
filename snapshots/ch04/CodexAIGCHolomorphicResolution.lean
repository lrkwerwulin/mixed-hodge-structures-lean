import CodexAIGCHolomorphicLocalPoincare
import CodexAIGCHolomorphicLocalConstants
import CodexAIGCSheafifiedLocalExactness
import CodexAIGCNativeKernelAugmentation
import Mathlib.Algebra.Homology.Embedding.ExtendHomology

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory CategoryTheory.Limits Filter HomologicalComplex Opposite TopologicalSpace
open scoped Topology
attribute [local instance] Classical.propDecidable

namespace CodexAIGC.HolomorphicResolution
open MixedHodge.PetersSteenbrink.Ch04 MixedHodge.NativeModuleSheaves

variable (X : AnalyticManifold)

private def differential (p : ℕ) :
    holomorphicFormPresheaf X p ⟶ holomorphicFormPresheaf X (p+1) where
  app V := ModuleCat.ofHom (formDerivative X V.unop p)
  naturality V W f := by
    apply ModuleCat.hom_ext
    exact formDerivative_restrict X (leOfHom f.unop) p

private theorem squared (p : ℕ) : differential X p ≫ differential X (p+1) = 0 := by
  apply NatTrans.ext
  funext V
  apply ModuleCat.hom_ext
  exact formDerivative_squared X V.unop p

private theorem constant_closed : holomorphicConstantZeroPresheaf X ≫ differential X 0 = 0 := by
  apply NatTrans.ext
  funext V
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro c
  change ℂ at c
  let a := holomorphicConstantForm X V.unop c
  change formDerivative X V.unop 0 a = 0
  apply Subtype.ext
  funext e z
  by_cases hz : z ∈ chartDomain X V.unop e
  · let A : Alt X 0 := ContinuousAlternatingMap.constOfIsEmpty ℂ (Coordinates X) (Fin 0) c
    have he : a.val e =ᶠ[nhds z] (fun _ => A) := by
      filter_upwards [(HolomorphicChartRealization.domain_open (V := V.unop) e).mem_nhds hz]
        with w hw
      ext v
      change a.val e w v = c
      exact (Classical.choose_spec (exists_holomorphicConstantForm X V.unop c)).1 e w hw v
    change (if z ∈ chartDomain X V.unop e then extDeriv (a.val e) z else 0) = 0
    rw [if_pos hz, he.extDeriv_eq]
    ext v
    simp [extDeriv, ContinuousAlternatingMap.alternatizeUncurryFin_apply]
  · exact if_neg hz

private theorem lift_locallySurjective {A : TopCat.Presheaf (ModuleCat ℂ) X.space}
    {p : ℕ} (u : A ⟶ holomorphicFormPresheaf X p) (hu : u ≫ differential X p = 0)
    (preimage : ∀ (U : Opens X.space) (x : X.space), x ∈ U →
      ∀ a : HolomorphicForm X U p, formDerivative X U p a = 0 →
        ∃ (V : Opens X.space) (_ : x ∈ V) (hVU : V ≤ U) (b : A.obj (op V)),
          u.app (op V) b = formRestrict X hVU p a) :
    Presheaf.IsLocallySurjective (Opens.grothendieckTopology X.space)
      (kernel.lift (differential X p) u hu) where
  imageSieve_mem {U} s := by
    intro x hx
    let d := differential X p
    let inc := kernel.ι d
    let a : HolomorphicForm X U p := inc.app (op U) s
    have hclosed : formDerivative X U p a = 0 :=
      ConcreteCategory.congr_hom (NatTrans.congr_app (kernel.condition d) (op U)) s
    obtain ⟨V, hV, hVU, b, hb⟩ := preimage U x hx a hclosed
    refine ⟨V, homOfLE hVU, ⟨b, ?_⟩, hV⟩
    apply (ModuleCat.mono_iff_injective (inc.app (op V))).mp inferInstance
    have hf := ConcreteCategory.congr_hom (NatTrans.congr_app (kernel.lift_ι d u hu) (op V)) b
    have hn := ConcreteCategory.congr_hom (inc.naturality (homOfLE hVU).op) s
    exact hf.trans (hb.trans hn.symm)

private theorem constant_locallyInjective :
    Presheaf.IsLocallyInjective (Opens.grothendieckTopology X.space)
      (kernel.lift (differential X 0) (holomorphicConstantZeroPresheaf X) (constant_closed X)) where
  equalizerSieve_mem {U} a b hs := by
    intro x hx
    let e : Chart X := ⟨Classical.choose (X.covers x), (Classical.choose_spec (X.covers x)).1⟩
    have he : x ∈ e.val.source := (Classical.choose_spec (X.covers x)).2
    have hz := HolomorphicChartRealization.value_mem e hx he
    let inc := kernel.ι (differential X 0)
    have h := congrArg (fun c => inc.app U c) hs
    have hf (c : ℂ) :
        inc.app U ((kernel.lift (differential X 0) (holomorphicConstantZeroPresheaf X)
          (constant_closed X)).app U c) = holomorphicConstantForm X U.unop c :=
      ConcreteCategory.congr_hom (NatTrans.congr_app
        (kernel.lift_ι (differential X 0) (holomorphicConstantZeroPresheaf X) (constant_closed X)) U) c
    rw [hf, hf] at h
    have hv := congrArg (fun c : HolomorphicForm X U.unop 0 => c.val e (e.val x) Fin.elim0) h
    have ha : (holomorphicConstantForm X U.unop a).val e (e.val x) Fin.elim0 = a :=
      (Classical.choose_spec (exists_holomorphicConstantForm X U.unop a)).1 e _ hz _
    have hb : (holomorphicConstantForm X U.unop b).val e (e.val x) Fin.elim0 = b :=
      (Classical.choose_spec (exists_holomorphicConstantForm X U.unop b)).1 e _ hz _
    exact ⟨U.unop, 𝟙 U.unop, ha.symm.trans (hv.trans hb), hx⟩

private abbrev F := SheafifiedLocalExactness.sheafify ℂ X.space

private theorem d_eq (p : ℕ) : (holomorphicDeRhamNat X).d p (p+1) =
    (F X).map (differential X p) := by
  simp only [holomorphicDeRhamNat, CochainComplex.of_d]
  rfl

private theorem sheaf_closed : holomorphicConstantZero X ≫ (holomorphicDeRhamNat X).d 0 1 = 0 := by
  rw [d_eq]
  change (F X).map (holomorphicConstantZeroPresheaf X) ≫ (F X).map (differential X 0) = 0
  rw [← CategoryTheory.Functor.map_comp, constant_closed, CategoryTheory.Functor.map_zero]

private def kernel_isLimit :
    IsLimit (KernelFork.ofι (holomorphicConstantZero X) (sheaf_closed X)) := by
  letI := constant_locallyInjective X
  letI := lift_locallySurjective X (holomorphicConstantZeroPresheaf X) (constant_closed X)
    (fun U x hx a ha => by
      obtain ⟨V, hV, hVU, c, hc⟩ := HolomorphicLocalConstants.locally_constant U x hx a ha
      exact ⟨V, hV, hVU, c, hc.symm⟩)
  have h := SheafifiedLocalExactness.kernel_of_local_bijectivity ℂ X.space
    (holomorphicConstantZeroPresheaf X) (differential X 0) (constant_closed X)
  letI : Mono (holomorphicConstantZero X) := by
    change Mono ((F X).map (holomorphicConstantZeroPresheaf X))
    exact mono_of_isLimit_fork h
  apply KernelFork.IsLimit.ofι'
  intro Z v hv
  have hclose : v ≫ (F X).map (differential X 0) = 0 :=
    (congrArg (fun q => v ≫ q) (d_eq X 0)).symm.trans hv
  refine ⟨h.lift (KernelFork.ofι v hclose), ?_⟩
  exact Fork.IsLimit.lift_ι h

private theorem positive_exact (n : ℕ) : (holomorphicDeRhamNat X).ExactAt (n+1) := by
  letI := lift_locallySurjective X (differential X n) (squared X n)
    (fun U x hx a ha => HolomorphicLocalPoincare.locally_exact U x hx n a ha)
  rw [HomologicalComplex.exactAt_iff' _ n (n+1) (n+2) (by simp) (by simp)]
  dsimp only [HomologicalComplex.sc', HomologicalComplex.shortComplexFunctor']
  simp only [d_eq]
  exact SheafifiedLocalExactness.exact_of_local_preimages ℂ X.space
    (differential X n) (differential X (n+1)) (squared X n)

private def augmentation :
    (CochainComplex.single₀ (ModuleSheaf ℂ X.space)).obj (constantSheaf ℂ X.space) ⟶
      holomorphicDeRhamNat X :=
  nativeKernelAugmentation (holomorphicDeRhamNat X) (holomorphicConstantZero X) (sheaf_closed X)

theorem quasiIso : QuasiIso (holomorphicConstantAugmentation X) := by
  let M := constantSheaf ℂ X.space
  let K := holomorphicDeRhamNat X
  let a : constantComplex ℂ X.space ⟶ holomorphicDeRham X :=
    (HomologicalComplex.extendSingleIso ComplexShape.embeddingUpNat M 0 (0 : ℤ) rfl).inv ≫
      HomologicalComplex.extendMap (augmentation X) ComplexShape.embeddingUpNat
  have hf : a.f 0 = (HomologicalComplex.singleObjXSelf (.up ℤ) 0 M).hom ≫
      holomorphicConstantZero X ≫
        (K.extendXIso ComplexShape.embeddingUpNat (show ComplexShape.embeddingUpNat.f 0 = (0 : ℤ) from rfl)).inv := by
    simp only [a, HomologicalComplex.comp_f, HomologicalComplex.extendSingleIso_inv_f,
      HomologicalComplex.extendMap_f _ _ (show ComplexShape.embeddingUpNat.f 0 = (0 : ℤ) from rfl),
      augmentation, nativeKernelAugmentation_zero, Category.assoc]
    simp [HomologicalComplex.singleObjXSelf, HomologicalComplex.singleObjXIsoOfEq,
      CochainComplex.single₀, Category.id_comp]
    exact Category.id_comp _
  have e : holomorphicConstantAugmentation X = a :=
    ((Classical.choose_spec (exists_holomorphicConstantAugmentation X)).2 a hf).symm
  rw [e]
  letI : QuasiIso (augmentation X) := nativeKernelAugmentation_quasiIso (holomorphicDeRhamNat X)
    (holomorphicConstantZero X) (sheaf_closed X) (kernel_isLimit X) (positive_exact X)
  dsimp only [a]
  infer_instance

end CodexAIGC.HolomorphicResolution

#print axioms CodexAIGC.HolomorphicResolution.quasiIso

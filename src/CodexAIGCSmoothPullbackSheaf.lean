import CodexAIGCPetersSteenbrinkCh04GysinFoundations
import CodexAIGCDirectImageCochainFunctor

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits HomologicalComplex TopologicalSpace Opposite
open scoped Manifold ContDiff
namespace CodexAIGC.SmoothPullbackSheaf
open MixedHodge MixedHodge.PetersSteenbrink.Ch04 MixedHodge.ManifoldDifferentialForms
open MixedHodge.NativeModuleSheaves
variable {X Y : AnalyticManifold} (f : X.space ⟶ Y.space) (hf : IsHolomorphicMap X Y f)

def linear (V : Opens Y.space) (p : ℕ) :
    SmoothForms Y V p →ₗ[ℂ] SmoothForms X (Opens.comap f.hom V) p := by
  letI := atlasChartedSpace X
  letI := atlasRealManifold X
  letI := atlasChartedSpace Y
  letI := atlasRealManifold Y
  exact complexPullbackLinear (𝓘(ℝ, Coordinates X)) (𝓘(ℝ, Coordinates Y)) p
    (fun x : Opens.comap f.hom V => (⟨f x.val,x.property⟩ : V)) (by
      apply (ContMDiff.subtypeVal_comp_iff V _).1
      exact (HolomorphicMapSmooth.smooth X Y f hf).comp contMDiff_subtype_val)

theorem restriction {V W : Opens Y.space} (h : W ≤ V) (p : ℕ) (a : SmoothForms Y V p) :
    linear f hf W p (smoothRestrict Y h p a) =
      smoothRestrict X (show Opens.comap f.hom W ≤ Opens.comap f.hom V from fun _ hx => h hx) p
        (linear f hf V p a) := by
  letI := atlasChartedSpace X
  letI := atlasRealManifold X
  letI := atlasChartedSpace Y
  letI := atlasRealManifold Y
  let I := 𝓘(ℝ, Coordinates X)
  let J := 𝓘(ℝ, Coordinates Y)
  let fw : Opens.comap f.hom W → W := fun x => ⟨f x.val,x.property⟩
  let fv : Opens.comap f.hom V → V := fun x => ⟨f x.val,x.property⟩
  have hfw : ContMDiff I J ∞ fw := by
    apply (ContMDiff.subtypeVal_comp_iff W _).1
    exact (HolomorphicMapSmooth.smooth X Y f hf).comp contMDiff_subtype_val
  have hfv : ContMDiff I J ∞ fv := by
    apply (ContMDiff.subtypeVal_comp_iff V _).1
    exact (HolomorphicMapSmooth.smooth X Y f hf).comp contMDiff_subtype_val
  let iy : W → V := fun x => ⟨x.val,h x.property⟩
  let ix : Opens.comap f.hom W → Opens.comap f.hom V := fun x => ⟨x.val,h x.property⟩
  have hiy : ContMDiff J J ∞ iy := contMDiff_inclusion h
  have hix : ContMDiff I I ∞ ix := contMDiff_inclusion (show Opens.comap f.hom W ≤ Opens.comap f.hom V from fun _ hx => h hx)
  exact (complexPullback_comp I J J fw hfw iy hiy a).symm.trans
    (complexPullback_comp I I J ix hix fv hfv a)

theorem derivative (V : Opens Y.space) (p : ℕ) (a : SmoothForms Y V p) :
    smoothD X (Opens.comap f.hom V) p (linear f hf V p a) =
      linear f hf V (p+1) (smoothD Y V p a) := by
  letI := atlasChartedSpace X
  letI := atlasRealManifold X
  letI := atlasChartedSpace Y
  letI := atlasRealManifold Y
  exact complexExteriorDerivative_pullback (𝓘(ℝ, Coordinates X)) (𝓘(ℝ, Coordinates Y))
    (fun x : Opens.comap f.hom V => (⟨f x.val,x.property⟩ : V))
    (show ContMDiff (𝓘(ℝ, Coordinates X)) (𝓘(ℝ, Coordinates Y)) ∞ _ from by
      apply (ContMDiff.subtypeVal_comp_iff V _).1
      exact (HolomorphicMapSmooth.smooth X Y f hf).comp contMDiff_subtype_val) a

def presheafMap (p : ℕ) : smoothFormPresheaf Y p ⟶
    (TopCat.Presheaf.pushforward (ModuleCat ℂ) f).obj (smoothFormPresheaf X p) where
  app V := ModuleCat.ofHom (linear f hf V.unop p)
  naturality V W h := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    exact restriction f hf (leOfHom h.unop) p a

def unit (Z : AnalyticManifold) (p : ℕ) :
    smoothFormPresheaf Z p ⟶ (smoothFormSheaf Z p).obj :=
  (sheafificationAdjunction (Opens.grothendieckTopology Z.space) (ModuleCat ℂ)).unit.app _

def sheafMap (p : ℕ) : smoothFormSheaf Y p ⟶
    (TopCat.Sheaf.pushforward (ModuleCat ℂ) f).obj (smoothFormSheaf X p) :=
  ((sheafificationAdjunction (Opens.grothendieckTopology Y.space) (ModuleCat ℂ)).homEquiv _ _).symm
    (presheafMap f hf p ≫ (TopCat.Presheaf.pushforward (ModuleCat ℂ) f).map (unit X p))

theorem unit_formula (p : ℕ) :
    unit Y p ≫ (sheafMap f hf p).hom =
      presheafMap f hf p ≫ (TopCat.Presheaf.pushforward (ModuleCat ℂ) f).map (unit X p) :=
  ((sheafificationAdjunction (Opens.grothendieckTopology Y.space) (ModuleCat ℂ)).homEquiv _ _).apply_symm_apply _

private def differential (Z : AnalyticManifold) (p : ℕ) :
    smoothFormPresheaf Z p ⟶ smoothFormPresheaf Z (p+1) where
  app V := ModuleCat.ofHom (smoothD Z V.unop p)
  naturality V W h := by
    letI := atlasChartedSpace Z
    letI := atlasRealManifold Z
    apply ModuleCat.hom_ext
    exact complexExteriorDerivativeLinear_comp_pullbackLinear
      (𝓘(ℝ, Coordinates Z)) (𝓘(ℝ, Coordinates Z)) p
      (fun x : W.unop => (⟨x.val,(leOfHom h.unop) x.property⟩ : V.unop))
      (contMDiff_inclusion (leOfHom h.unop))

private theorem sheaf_d (Z : AnalyticManifold) (p : ℕ) :
    (smoothSheafDRNat Z).d p (p+1) =
      (presheafToSheaf (Opens.grothendieckTopology Z.space) (ModuleCat ℂ)).map (differential Z p) := by
  simp only [smoothSheafDRNat,CochainComplex.of_d]
  rfl

theorem sheaf_derivative (p : ℕ) :
    (smoothSheafDRNat Y).d p (p+1) ≫ sheafMap f hf (p+1) =
      sheafMap f hf p ≫ (TopCat.Sheaf.pushforward (ModuleCat ℂ) f).map
        ((smoothSheafDRNat X).d p (p+1)) := by
  apply ((sheafificationAdjunction (Opens.grothendieckTopology Y.space)
    (ModuleCat ℂ)).homEquiv (smoothFormPresheaf Y p) _).injective
  change unit Y p ≫ _ = unit Y p ≫ _
  have hY : unit Y p ≫ ((smoothSheafDRNat Y).d p (p+1)).hom =
      differential Y p ≫ unit Y (p+1) := by
    rw [sheaf_d]
    exact ((sheafificationAdjunction (Opens.grothendieckTopology Y.space)
      (ModuleCat ℂ)).unit.naturality (differential Y p)).symm
  have hX : unit X p ≫ ((smoothSheafDRNat X).d p (p+1)).hom =
      differential X p ≫ unit X (p+1) := by
    rw [sheaf_d]
    exact ((sheafificationAdjunction (Opens.grothendieckTopology X.space)
      (ModuleCat ℂ)).unit.naturality (differential X p)).symm
  have hc : differential Y p ≫ presheafMap f hf (p+1) =
      presheafMap f hf p ≫ (TopCat.Presheaf.pushforward (ModuleCat ℂ) f).map (differential X p) := by
    apply NatTrans.ext
    funext V
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    exact (derivative f hf V.unop p a).symm
  change unit Y p ≫ (((smoothSheafDRNat Y).d p (p+1)).hom ≫ (sheafMap f hf (p+1)).hom) =
    unit Y p ≫ ((sheafMap f hf p).hom ≫
      (TopCat.Presheaf.pushforward (ModuleCat ℂ) f).map ((smoothSheafDRNat X).d p (p+1)).hom)
  rw [← Category.assoc,hY,Category.assoc,unit_formula,← Category.assoc,hc]
  rw [Category.assoc,← Functor.map_comp,← hX,Functor.map_comp,← Category.assoc]
  simpa only [Category.assoc] using congrArg
    (fun t => t ≫ (TopCat.Presheaf.pushforward (ModuleCat ℂ) f).map
      ((smoothSheafDRNat X).d p (p+1)).hom) (unit_formula f hf p).symm

def natMap : smoothSheafDRNat Y ⟶
    (((TopCat.Sheaf.pushforward (ModuleCat ℂ) f).mapHomologicalComplex (.up ℕ)).obj (smoothSheafDRNat X)) where
  f p := sheafMap f hf p
  comm' i j hij := by
    have hj : i+1=j := hij
    subst j
    exact (sheaf_derivative f hf i).symm

local instance : (TopCat.Sheaf.pushforward (ModuleCat ℂ) f).Additive where
  map_add := by intros; rfl

def map : smoothSheafDR Y ⟶ directImageComplex ℂ f (smoothSheafDR X) :=
  ExtendToFunctorMap.map (TopCat.Sheaf.pushforward (ModuleCat ℂ) f)
    (smoothSheafDRNat X) ComplexShape.embeddingUpNat (natMap f hf) ≫
      (DirectImageCochainFunctor.nativeIso ℂ f (smoothSheafDR X)).inv

theorem map_f (p : ℕ) : (map f hf).f p =
    ((smoothSheafDRNat Y).extendXIso ComplexShape.embeddingUpNat rfl).hom ≫ sheafMap f hf p ≫
      (TopCat.Sheaf.pushforward (ModuleCat ℂ) f).map
        ((smoothSheafDRNat X).extendXIso ComplexShape.embeddingUpNat rfl).inv := by
  have h := ExtendToFunctorMap.map_f (TopCat.Sheaf.pushforward (ModuleCat ℂ) f)
    (smoothSheafDRNat X) ComplexShape.embeddingUpNat (natMap f hf) p
  change (ExtendToFunctorMap.map (TopCat.Sheaf.pushforward (ModuleCat ℂ) f)
    (smoothSheafDRNat X) ComplexShape.embeddingUpNat (natMap f hf)).f (p : ℤ) ≫ 𝟙 _ = _
  erw [Category.comp_id]
  exact h

end CodexAIGC.SmoothPullbackSheaf

import CodexAIGCPetersSteenbrinkCh02AlmostKahler
import CodexAIGCPetersSteenbrinkHolomorphicAugmentation
import CodexAIGCHolomorphicPullbackForms

/-! Invariant holomorphic de Rham forms on a quotient chart, and the
comparison with extension from the actual smooth locus in Lemma 2.46. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 160000

namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch02

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Ch04 NativeModuleSheaves

/-- The regular locus is the union of the opens analytically isomorphic
to manifolds. Its inclusion and its sheaf of functions have compatible
analytic structures in both directions. -/
structure VRegularLocus (X : VManifold) where
  locus : Opens X.space
  manifold : AnalyticManifold
  homeomorph : manifold.space ≃ₜ locus
  toAmbient_holomorphic : (manifoldAsVManifold manifold).IsHolomorphicOn X ⊤
    (fun x : (⊤ : Opens manifold.space) => (homeomorph x.val).val)
  fromAmbient_holomorphic : X.IsHolomorphicOn (manifoldAsVManifold manifold) locus homeomorph.symm
  maximal : ∀ (U : Opens X.space) (M : AnalyticManifold) (e : M.space ≃ₜ U),
    (manifoldAsVManifold M).IsHolomorphicOn X ⊤
      (fun x : (⊤ : Opens M.space) => (e x.val).val) →
    X.IsHolomorphicOn (manifoldAsVManifold M) U e.symm → U ≤ locus

theorem exists_vRegularLocus (X : VManifold) : Nonempty (VRegularLocus X) := by
  sorry

def VRegularLocus.inclusion {X : VManifold} (S : VRegularLocus X) : S.manifold.space ⟶ X.space :=
  TopCat.ofHom ⟨fun x => (S.homeomorph x).val, continuous_subtype_val.comp S.homeomorph.continuous⟩

private def directImageForms {Y : TopCat} (M : AnalyticManifold) (f : M.space ⟶ Y) :
    CochainComplex (ModuleSheaf ℂ Y) ℕ :=
  let F : ModuleSheaf ℂ M.space ⥤ ModuleSheaf ℂ Y := TopCat.Sheaf.pushforward (ModuleCat ℂ) f
  letI : F.IsRightAdjoint := (TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat ℂ) f).isRightAdjoint
  (F.mapHomologicalComplex (.up ℕ)).obj (holomorphicDeRhamNat M)

/-- The complex of holomorphic forms from the smooth locus, on X. -/
def VRegularLocus.reflexiveDeRham {X : VManifold} (S : VRegularLocus X) :=
  directImageForms S.manifold S.inclusion

/-- The analytic realization of the actual open subset of the covering
coordinate space. The marked coordinate chart is the original inclusion. -/
structure QuotientDomainRealization {X : VManifold} (C : FiniteHolomorphicQuotientChart X.space X.dimension) where
  manifold : AnalyticManifold
  dimension : manifold.dimension = X.dimension
  homeomorph : manifold.space ≃ₜ C.domain
  coordinates : Chart manifold
  source_all : coordinates.val.source = Set.univ
  coordinates_eq : ∀ x i, coordinates.val x i = (homeomorph x).val (Fin.cast dimension i)

variable {X : VManifold} {C : FiniteHolomorphicQuotientChart X.space X.dimension}

namespace QuotientDomainRealization

variable (B : QuotientDomainRealization C)
local instance : Group C.group := C.groupStructure

def quotientMap : B.manifold.space ⟶ X.space :=
  TopCat.ofHom ⟨fun x => (C.projection (B.homeomorph x)).val,
    continuous_subtype_val.comp (C.projection.continuous.comp B.homeomorph.continuous)⟩

private theorem action_continuous (g : C.group) :
    Continuous (fun x : B.manifold.space => B.homeomorph.symm (C.action g (B.homeomorph x))) := by
  sorry

def ambientAction (g : C.group) : B.manifold.space ⟶ B.manifold.space :=
  TopCat.ofHom ⟨_, B.action_continuous g⟩

theorem ambientAction_holomorphic (g : C.group) :
    IsHolomorphicMap B.manifold B.manifold (B.ambientAction g) := by
  sorry

private def upstairs (U : Opens X.space) := (Opens.map B.quotientMap).obj U

private theorem upstairs_invariant (U : Opens X.space) (g : C.group) :
    Opens.comap (B.ambientAction g).hom (B.upstairs U) = B.upstairs U := by
  sorry

private def pullbackOnUpstairs (U : Opens X.space) (p : ℕ) (g : C.group) :
    HolomorphicForm B.manifold (B.upstairs U) p →ₗ[ℂ] HolomorphicForm B.manifold (B.upstairs U) p :=
  (LinearEquiv.ofEq _ _ (congrArg
    (fun V : Opens B.manifold.space => holomorphicFormSubmodule B.manifold (V : Set B.manifold.space) p)
    (B.upstairs_invariant U g))).toLinearMap.comp
    (CodexAIGC.HolomorphicPullbackForms.linear (B.ambientAction g) (B.ambientAction_holomorphic g)
      (B.upstairs U) p)

/-- Fixed forms are the intersection of the actual linear fixed
subspaces for the pullback by every deck transformation. -/
def invariantForms (U : Opens X.space) (p : ℕ) :
    Submodule ℂ (HolomorphicForm B.manifold (B.upstairs U) p) where
  carrier := {a | ∀ g : C.group, B.pullbackOnUpstairs U p g a = a}
  zero_mem' := by intro g; exact map_zero _
  add_mem' := by
    intro a b ha hb g
    exact (map_add (B.pullbackOnUpstairs U p g) a b).trans (congrArg₂ (· + ·) (ha g) (hb g))
  smul_mem' := by
    intro c a ha g
    exact (map_smul (B.pullbackOnUpstairs U p g) c a).trans (congrArg (c • ·) (ha g))

local instance invariantFormsAddCommGroup (U : Opens X.space) (p : ℕ) :
    AddCommGroup ↥(B.invariantForms U p) := by
  letI : AddCommGroup (HolomorphicForm B.manifold (B.upstairs U) p) :=
    (holomorphicFormSubmodule B.manifold (B.upstairs U) p).addCommGroup
  exact (B.invariantForms U p).addCommGroup

private def invariantFormObject (U : Opens X.space) (p : ℕ) : ModuleCat ℂ :=
  ModuleCat.of ℂ ↥(B.invariantForms U p)

set_option synthInstance.maxHeartbeats 80000 in
def invariantFormPresheaf (p : ℕ) : TopCat.Presheaf (ModuleCat ℂ) X.space where
  obj U := B.invariantFormObject U.unop p
  map {U V} f := by
    let r := formRestrict B.manifold (leOfHom ((Opens.map B.quotientMap).map f.unop)) p
    let u := r.comp (B.invariantForms U.unop p).subtype
    exact ModuleCat.ofHom (X := ↥(B.invariantForms U.unop p)) (Y := ↥(B.invariantForms V.unop p))
      (u.codRestrict (B.invariantForms V.unop p) (by sorry))
  map_id := by sorry
  map_comp := by sorry

private def invariantDerivative (p : ℕ) : B.invariantFormPresheaf p ⟶ B.invariantFormPresheaf (p+1) where
  app U := ModuleCat.ofHom (X := ↥(B.invariantForms U.unop p)) (Y := ↥(B.invariantForms U.unop (p+1)))
    ((formDerivative B.manifold (B.upstairs U.unop) p).comp
      (B.invariantForms U.unop p).subtype |>.codRestrict (B.invariantForms U.unop (p+1)) (by sorry))
  naturality := by sorry

/-- The local invariant de Rham complex on the quotient. -/
def invariantDeRham : CochainComplex (ModuleSheaf ℂ X.space) ℕ :=
  let F := presheafToSheaf (Opens.grothendieckTopology X.space) (ModuleCat ℂ)
  (F.mapHomologicalComplex (.up ℕ)).obj
    (CochainComplex.of B.invariantFormPresheaf B.invariantDerivative (by sorry))

private def invariantConstantsPresheaf :
    (Functor.const (Opens X.space)ᵒᵖ).obj (ModuleCat.of ℂ ℂ) ⟶ B.invariantFormPresheaf 0 where
  app U := ModuleCat.ofHom (X := ℂ) (Y := ↥(B.invariantForms U.unop 0))
    (((holomorphicConstantZeroPresheaf B.manifold).app (op (B.upstairs U.unop))).hom
      |>.codRestrict (B.invariantForms U.unop 0) (by sorry))
  naturality := by sorry

private def invariantConstants : constantSheaf ℂ X.space ⟶ (B.invariantDeRham).X 0 :=
  (presheafToSheaf (Opens.grothendieckTopology X.space) (ModuleCat ℂ)).map
    B.invariantConstantsPresheaf

/-- The inclusion of the constant sheaf sends each locally constant
scalar to the same holomorphic zero-form on the cover. -/
def invariantAugmentation :
    constantComplex ℂ X.space ⟶ B.invariantDeRham.extend ComplexShape.embeddingUpNat :=
  HomologicalComplex.mkHomFromSingle
    (B.invariantConstants ≫
      (B.invariantDeRham.extendXIso ComplexShape.embeddingUpNat
        (show ComplexShape.embeddingUpNat.f 0 = (0 : ℤ) from rfl)).inv) (by sorry)

end QuotientDomainRealization

/-- Lemma 2.46 on a quotient chart covering X. The invariant complex
identifies with the holomorphic complex pushed forward from X_reg. -/
theorem lemma_2_46_quotientForms (C_mem : C ∈ X.atlas) (h : C.image = ⊤)
    (B : QuotientDomainRealization C) (S : VRegularLocus X) :
    Nonempty (S.reflexiveDeRham ≅ B.invariantDeRham) := by
  sorry

/-- The resolution clause of Lemma 2.46 uses the actual constant
augmentation into the invariant complex. -/
theorem lemma_2_46_constantResolution (C_mem : C ∈ X.atlas) (h : C.image = ⊤)
    (B : QuotientDomainRealization C) :
    QuasiIso B.invariantAugmentation := by
  sorry

end CodexAIGC.MixedHodge.PetersSteenbrink.Ch02

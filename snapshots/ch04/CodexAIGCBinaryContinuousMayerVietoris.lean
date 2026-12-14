import CodexAIGCBinaryContinuousCochainExact
import CodexAIGCRingSmallContinuousQuasiIso
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.HomologySequence
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Category.ModuleCat.Biproducts

/-! The cochain short exact sequence for the actual two-open cover.
Its maps are the two restrictions and the difference of restrictions
to the intersection. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace HomologicalComplex

namespace CodexAIGC.MixedHodge.RingContinuousSingular

open ContinuousSingular NativeSingularCochains

variable (R : Type) [CommRing R]

def productCochains (C D : CochainComplex (ModuleCat.{0} R) ℕ) :
    CochainComplex (ModuleCat.{0} R) ℕ where
  X i := ModuleCat.of R (C.X i × D.X i)
  d i j := ModuleCat.ofHom ((C.d i j).hom.prodMap (D.d i j).hom)
  shape i j h := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Prod.ext
    · exact congrArg (fun f : C.X i ⟶ C.X j => f.hom x.1) (C.shape i j h)
    · exact congrArg (fun f : D.X i ⟶ D.X j => f.hom x.2) (D.shape i j h)
  d_comp_d' i j k _ _ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Prod.ext
    · exact congrArg (fun f => f.hom x.1) (C.d_comp_d i j k)
    · exact congrArg (fun f => f.hom x.2) (D.d_comp_d i j k)

variable {A C D : CochainComplex (ModuleCat.{0} R) ℕ}

private def productLift (l : A ⟶ C) (r : A ⟶ D) : A ⟶ productCochains R C D where
  f i := ModuleCat.ofHom ((l.f i).hom.prod (r.f i).hom)
  comm' i j _ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Prod.ext
    · exact congrArg (fun f => f.hom x) (l.comm i j)
    · exact congrArg (fun f => f.hom x) (r.comm i j)

def productCochainsFst (C D : CochainComplex (ModuleCat.{0} R) ℕ) :
    productCochains R C D ⟶ C where
  f i := ModuleCat.ofHom (LinearMap.fst R (C.X i) (D.X i))
  comm' _ _ _ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    rfl

def productCochainsSnd (C D : CochainComplex (ModuleCat.{0} R) ℕ) :
    productCochains R C D ⟶ D where
  f i := ModuleCat.ofHom (LinearMap.snd R (C.X i) (D.X i))
  comm' _ _ _ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    rfl

private def productCochainsIsLimit (C D : CochainComplex (ModuleCat.{0} R) ℕ) :
    IsLimit (BinaryFan.mk (productCochainsFst R C D) (productCochainsSnd R C D)) := by
  refine BinaryFan.isLimitMk (fun c => productLift R c.fst c.snd) ?_ ?_ ?_
  · intro s
    apply HomologicalComplex.hom_ext
    intro i
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    rfl
  · intro s
    apply HomologicalComplex.hom_ext
    intro i
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    rfl
  · intro s f h₁ h₂
    apply HomologicalComplex.hom_ext
    intro i
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Prod.ext
    · exact congrArg (fun g => (g.f i).hom x) h₁
    · exact congrArg (fun g => (g.f i).hom x) h₂

private def productCochainsIso (C D : CochainComplex (ModuleCat.{0} R) ℕ) :
    productCochains R C D ≅ C ⊞ D :=
  (productCochainsIsLimit R C D).conePointUniqueUpToIso (BinaryBiproduct.isLimit C D)

def productCochainsHomologyIso (C D : CochainComplex (ModuleCat.{0} R) ℕ) (n : ℕ) :
    (productCochains R C D).homology n ≅ ModuleCat.of R (C.homology n × D.homology n) :=
  let F := homologyFunctor (ModuleCat.{0} R) (ComplexShape.up ℕ) n
  letI : PreservesBinaryBiproducts F := preservesBinaryBiproducts_of_preservesBiproducts _
  F.mapIso (productCochainsIso R C D) ≪≫ F.mapBiprod C D ≪≫ ModuleCat.biprodIsoProd _ _

theorem productCochainsHomologyIso_fst (C D : CochainComplex (ModuleCat.{0} R) ℕ) (n : ℕ) :
    (productCochainsHomologyIso R C D n).hom ≫ ModuleCat.ofHom (LinearMap.fst R _ _) =
      homologyMap (productCochainsFst R C D) n := by
  let F := homologyFunctor (ModuleCat.{0} R) (ComplexShape.up ℕ) n
  letI : PreservesBinaryBiproducts F := preservesBinaryBiproducts_of_preservesBiproducts _
  let e := productCochainsIso R C D
  have he : e.hom ≫ biprod.fst = productCochainsFst R C D :=
    IsLimit.conePointUniqueUpToIso_hom_comp (productCochainsIsLimit R C D)
      (BinaryBiproduct.isLimit C D) ⟨WalkingPair.left⟩
  have hp := congrArg (fun f => (ModuleCat.biprodIsoProd (F.obj C) (F.obj D)).hom ≫ f)
    (ModuleCat.biprodIsoProd_inv_comp_fst (F.obj C) (F.obj D))
  simp only [← Category.assoc, Iso.hom_inv_id, Category.id_comp] at hp
  change (F.map e.hom ≫ (F.mapBiprod C D).hom ≫ (ModuleCat.biprodIsoProd _ _).hom) ≫
      ModuleCat.ofHom (LinearMap.fst R _ _) = F.map (productCochainsFst R C D)
  rw [Category.assoc, Category.assoc, ← hp, Functor.mapBiprod_hom, biprod.lift_fst,
    ← F.map_comp, he]

theorem productCochainsHomologyIso_snd (C D : CochainComplex (ModuleCat.{0} R) ℕ) (n : ℕ) :
    (productCochainsHomologyIso R C D n).hom ≫ ModuleCat.ofHom (LinearMap.snd R _ _) =
      homologyMap (productCochainsSnd R C D) n := by
  let F := homologyFunctor (ModuleCat.{0} R) (ComplexShape.up ℕ) n
  letI : PreservesBinaryBiproducts F := preservesBinaryBiproducts_of_preservesBiproducts _
  let e := productCochainsIso R C D
  have he : e.hom ≫ biprod.snd = productCochainsSnd R C D :=
    IsLimit.conePointUniqueUpToIso_hom_comp (productCochainsIsLimit R C D)
      (BinaryBiproduct.isLimit C D) ⟨WalkingPair.right⟩
  have hp := congrArg (fun f => (ModuleCat.biprodIsoProd (F.obj C) (F.obj D)).hom ≫ f)
    (ModuleCat.biprodIsoProd_inv_comp_snd (F.obj C) (F.obj D))
  simp only [← Category.assoc, Iso.hom_inv_id, Category.id_comp] at hp
  change (F.map e.hom ≫ (F.mapBiprod C D).hom ≫ (ModuleCat.biprodIsoProd _ _).hom) ≫
      ModuleCat.ofHom (LinearMap.snd R _ _) = F.map (productCochainsSnd R C D)
  rw [Category.assoc, Category.assoc, ← hp, Functor.mapBiprod_hom, biprod.lift_snd,
    ← F.map_comp, he]

abbrev simplicialCochain (S : SSet.{0}) :=
  dualChainCochainComplex (S.chainComplex (ModuleCat.of R R))

abbrev simplicialPullback {S T : SSet.{0}} (f : S ⟶ T) :
    simplicialCochain R T ⟶ simplicialCochain R S :=
  dualChainMap (SSet.chainComplexMap f (ModuleCat.of R R))

variable {M : Type} [TopologicalSpace M] (U V : Opens M)

abbrev binarySource := simplicialCochain R (BinarySmall U V)

abbrev binaryMiddle := productCochains R (continuousNativeCochains R U)
  (continuousNativeCochains R V)

abbrev binaryTarget := continuousNativeCochains R (U ⊓ V : Opens M)

def binaryRestrictionMap : binarySource R U V ⟶ binaryMiddle R U V :=
  productLift R
    (simplicialPullback R (openIntoSmall (binaryOpens U V) false))
    (simplicialPullback R (openIntoSmall (binaryOpens U V) true))

def interDifferenceMap : binaryMiddle R U V ⟶ binaryTarget R U V where
  f i := ModuleCat.ofHom (interDifference R U V i)
  comm' i j _ := by
    let l := simplicialPullback R (inclusionBetweenOpens (show U ⊓ V ≤ U from inf_le_left))
    let r := simplicialPullback R (inclusionBetweenOpens (show U ⊓ V ≤ V from inf_le_right))
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change ((binaryTarget R U V).d i j).hom ((l.f i).hom x.1 - (r.f i).hom x.2) =
      (l.f j).hom (((continuousNativeCochains R U).d i j).hom x.1) -
        (r.f j).hom (((continuousNativeCochains R V).d i j).hom x.2)
    rw [map_sub]
    exact congrArg₂ (· - ·)
      (congrArg (fun f => f.hom x.1) (l.comm i j))
      (congrArg (fun f => f.hom x.2) (r.comm i j))

/-- The actual short complex of binary restriction and difference maps. -/
def binaryCochainShortComplex : ShortComplex (CochainComplex (ModuleCat.{0} R) ℕ) :=
  ShortComplex.mk (binaryRestrictionMap R U V) (interDifferenceMap R U V) (by
    apply HomologicalComplex.hom_ext
    intro n
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact (binaryRestriction_exact R U V n (binaryRestriction R U V n x)).2 ⟨x, rfl⟩)

theorem binaryCochainShortComplex_shortExact :
    (binaryCochainShortComplex R U V).ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro n
  let S := (binaryCochainShortComplex R U V).map (HomologicalComplex.eval _ _ n)
  change S.ShortExact
  exact {
    exact := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact S).2
      (binaryRestriction_exact R U V n)
    mono_f := (ModuleCat.mono_iff_injective S.f).2 (binaryRestriction_injective R U V n)
    epi_g := (ModuleCat.epi_iff_surjective S.g).2 (interDifference_surjective R U V n)
  }

/-- The map from all cochains to the small cochains computes the same
cohomology for the actual binary open cover. -/
def binaryCoverHomologyIso (h : U ⊔ V = ⊤) (n : ℕ) :
    (continuousNativeCochains R M).homology n ≅ (binarySource R U V).homology n := by
  have hc (x : M) : ∃ j, x ∈ binaryOpens U V j := by
    have hx : x ∈ U ⊔ V := by rw [h]; trivial
    rcases hx with hx | hx
    · exact ⟨false, hx⟩
    · exact ⟨true, hx⟩
  let f := dualChainMap (coefficientSmallContinuousInclusion R (binaryOpens U V))
  letI : QuasiIso f := coefficientSmallContinuousCochainRestriction_quasiIso R (binaryOpens U V) hc
  exact asIso (homologyMap f n)

/-- The connecting morphism obtained from the short exact sequence of
continuous cochains and the actual small-cochain comparison. -/
def binaryCoverConnecting (h : U ⊔ V = ⊤) (n : ℕ) :
    (binaryTarget R U V).homology n ⟶ (continuousNativeCochains R M).homology (n + 1) :=
  (binaryCochainShortComplex_shortExact R U V).δ n (n + 1) (by simp) ≫
    (binaryCoverHomologyIso R U V h (n + 1)).inv

end CodexAIGC.MixedHodge.RingContinuousSingular

#print axioms CodexAIGC.MixedHodge.RingContinuousSingular.binaryCochainShortComplex_shortExact
#print axioms CodexAIGC.MixedHodge.RingContinuousSingular.productCochainsHomologyIso_fst
#print axioms CodexAIGC.MixedHodge.RingContinuousSingular.productCochainsHomologyIso_snd
#print axioms CodexAIGC.MixedHodge.RingContinuousSingular.binaryCoverHomologyIso
#print axioms CodexAIGC.MixedHodge.RingContinuousSingular.binaryCoverConnecting

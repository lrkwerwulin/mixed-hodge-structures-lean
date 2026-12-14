import CodexAIGCPetersSteenbrinkCh05Sec03RationalGeometricFaces
import CodexAIGCCanonicalCoefficientFiltration
import Mathlib.Data.Fintype.Card

/-!
# The original shifted weight steps and their specified geometric cofaces

At level q the object is exactly the existing ordinary pushforward of
W_(m+q) in the rationalized Chapter-IV logarithmic mixed Hodge complex.
That original filtration is the canonical truncation filtration. No new
filtration is assigned to the complex after its pushforward.

The one new existence obligation below is the restriction of a specified
chain map between ordinary pushforwards of these canonical steps when
the source cutoff is at most the target cutoff. Its proof uses preservation
of kernels by the sheaf direct-image right adjoint, not preservation of
homology. The inclusions are monic, so the restricted map is unique.

For a semisimplex morphism q to r, injectivity gives q.len <= r.len.
The weight coface is therefore the unique restriction of the already
specified rational Godement coface. The functor laws and all transition
squares follow from the original inclusions and the inherited coface laws.
No derived realization, native complex weight comparison, or full MHC
conclusion is asserted here.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 850000

open CategoryTheory CategoryTheory.Limits

namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec03
open CodexAIGC.MixedHodge
open CodexAIGC.MixedHodge.PetersSteenbrink.Ch04
open CodexAIGC.MixedHodge.NativeModuleSheaves

/-- A semisimplex coface can only increase the simplex degree. -/
theorem semiSimplex_len_le {q r : SemiSimplexCategory} (f : q ⟶ r) :
    q.len ≤ r.len := by
  have h := Fintype.card_le_of_injective (SemiSimplexCategory.homEquiv f)
    (SemiSimplexCategory.homEquiv f).injective
  simp only [Fintype.card_fin] at h
  omega

namespace LogPairLevel

variable {Y : TopCat} (L : LogPairLevel Y)

/-- The step before pushforward is the original canonical truncation,
with its actual cutoff m+q. -/
theorem shiftedWeight_canonicalCondition (q : ℕ) (m : ℤ) :
    CodexAIGC.SubcomplexOfDegreeSubobjects.CanonicalCondition
      L.hodgeComplex.rationalized.complex (m + (q : ℤ)) (L.shiftedWeight q m) := by
  exact CodexAIGC.CanonicalCoefficientFiltration.condition
    (godementDirectImagePlus RationalCoefficients L.compactification.divisor.analytic)
    (m + (q : ℤ))

/-- The actual pushforward of the original shifted inclusion is monic. -/
instance pushforwardShiftedWeightInclusion_mono (q : ℕ) (m : ℤ) :
    Mono (L.pushforwardShiftedWeightInclusion q m) := by
  let P := TopCat.Sheaf.pushforward (ModuleCat RationalCoefficients) L.augmentation
  letI : P.IsRightAdjoint :=
    (TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat RationalCoefficients)
      L.augmentation).isRightAdjoint
  apply HomologicalComplex.mono_of_mono_f
  intro n
  change Mono (P.map ((L.shiftedWeight q m).arrow.f n))
  infer_instance

/-- The original shifted canonical step has zero terms above m+q,
also after its ordinary pushforward. -/
theorem pushforwardShiftedWeight_zero (q : ℕ) (m n : ℤ)
    (hn : m + (q : ℤ) < n) :
    IsZero ((L.pushforwardShiftedWeight q m).X n) := by
  let P := TopCat.Sheaf.pushforward (ModuleCat RationalCoefficients) L.augmentation
  change IsZero (P.obj ((L.shiftedWeight q m : CochainComplex
    (ModuleSheaf RationalCoefficients L.compactification.ambient.analytic.space) ℤ).X n))
  exact P.map_isZero ((L.shiftedWeight_canonicalCondition q m n).2.2 hn)

/-- Below m+q the actual shifted weight inclusion is an isomorphism. -/
theorem pushforwardShiftedWeightInclusion_isIso (q : ℕ) (m n : ℤ)
    (hn : n < m + (q : ℤ)) :
    IsIso ((L.pushforwardShiftedWeightInclusion q m).f n) := by
  let P := TopCat.Sheaf.pushforward (ModuleCat RationalCoefficients) L.augmentation
  letI : IsIso ((L.shiftedWeight q m).arrow.f n) :=
    (L.shiftedWeight_canonicalCondition q m n).1 hn
  change IsIso (P.map ((L.shiftedWeight q m).arrow.f n))
  infer_instance

/-- Restriction to the original canonical weight steps after ordinary
pushforward. The remaining proof is the kernel step of left exact
transport, together with canonical truncation functoriality and the
inequality of cutoffs. Both the chain map and the inclusions are fixed. -/
theorem exists_weightLift (E : LogPairLevel Y) (q r : ℕ) (m n : ℤ)
    (hmn : m + (q : ℤ) ≤ n + (r : ℤ))
    (u : L.pushforwardRational ⟶ E.pushforwardRational) :
    ∃ v : L.pushforwardShiftedWeight q m ⟶ E.pushforwardShiftedWeight r n,
      v ≫ E.pushforwardShiftedWeightInclusion r n =
        L.pushforwardShiftedWeightInclusion q m ≫ u := by
  sorry

/-- Monicity of the existing target inclusion makes this lift unique. -/
theorem exists_unique_weightLift (E : LogPairLevel Y) (q r : ℕ) (m n : ℤ)
    (hmn : m + (q : ℤ) ≤ n + (r : ℤ))
    (u : L.pushforwardRational ⟶ E.pushforwardRational) :
    ∃! v : L.pushforwardShiftedWeight q m ⟶ E.pushforwardShiftedWeight r n,
      v ≫ E.pushforwardShiftedWeightInclusion r n =
        L.pushforwardShiftedWeightInclusion q m ≫ u := by
  obtain ⟨v, hv⟩ := L.exists_weightLift E q r m n hmn u
  refine ⟨v, hv, ?_⟩
  intro w hw
  exact (cancel_mono (E.pushforwardShiftedWeightInclusion r n)).1 (hw.trans hv.symm)

/-- Increasing transitions between the actual shifted weight steps. -/
theorem exists_unique_weightTransition (q : ℕ) {m n : ℤ} (h : m ≤ n) :
    ∃! v : L.pushforwardShiftedWeight q m ⟶ L.pushforwardShiftedWeight q n,
      v ≫ L.pushforwardShiftedWeightInclusion q n =
        L.pushforwardShiftedWeightInclusion q m := by
  obtain ⟨v, hv, hu⟩ := L.exists_unique_weightLift L q q m n (by omega)
    (𝟙 L.pushforwardRational)
  refine ⟨v, hv.trans (Category.comp_id _), ?_⟩
  intro w hw
  exact hu w (hw.trans (Category.comp_id _).symm)

def weightTransition (q : ℕ) {m n : ℤ} (h : m ≤ n) :
    L.pushforwardShiftedWeight q m ⟶ L.pushforwardShiftedWeight q n :=
  Classical.choose (L.exists_unique_weightTransition q h)

@[reassoc] theorem weightTransition_inclusion (q : ℕ) {m n : ℤ} (h : m ≤ n) :
    L.weightTransition q h ≫ L.pushforwardShiftedWeightInclusion q n =
      L.pushforwardShiftedWeightInclusion q m :=
  (Classical.choose_spec (L.exists_unique_weightTransition q h)).1

@[simp] theorem weightTransition_refl (q : ℕ) (m : ℤ) :
    L.weightTransition q (le_refl m) = 𝟙 _ := by
  apply (cancel_mono (L.pushforwardShiftedWeightInclusion q m)).1
  rw [L.weightTransition_inclusion, Category.id_comp]

theorem weightTransition_trans (q : ℕ) {m n k : ℤ} (h : m ≤ n) (j : n ≤ k) :
    L.weightTransition q (le_trans h j) =
      L.weightTransition q h ≫ L.weightTransition q j := by
  apply (cancel_mono (L.pushforwardShiftedWeightInclusion q k)).1
  rw [L.weightTransition_inclusion, Category.assoc, L.weightTransition_inclusion,
    L.weightTransition_inclusion]

end LogPairLevel

namespace GeometricLogFaces

variable {Y : TopCat} {L : SemiSimplicialLogPair Y} (G : GeometricLogFaces L)

/-- The specified rational geometric coface restricts uniquely from
the original W_(m+q) step to the original W_(m+r) step. -/
theorem exists_unique_weightFace (m : ℤ) {q r : SemiSimplexCategory} (f : q ⟶ r) :
    ∃! v : (L.level q).pushforwardShiftedWeight q.len m ⟶
        (L.level r).pushforwardShiftedWeight r.len m,
      v ≫ (L.level r).pushforwardShiftedWeightInclusion r.len m =
        (L.level q).pushforwardShiftedWeightInclusion q.len m ≫
          G.coefficientFace RationalCoefficients f := by
  have hqr := semiSimplex_len_le f
  exact (L.level q).exists_unique_weightLift (L.level r) q.len r.len m m (by omega)
    (G.coefficientFace RationalCoefficients f)

/-- The unique restriction of the actual rational Godement coface. -/
def weightFace (m : ℤ) {q r : SemiSimplexCategory} (f : q ⟶ r) :
    (L.level q).pushforwardShiftedWeight q.len m ⟶
      (L.level r).pushforwardShiftedWeight r.len m :=
  Classical.choose (G.exists_unique_weightFace m f)

@[reassoc] theorem weightFace_inclusion (m : ℤ)
    {q r : SemiSimplexCategory} (f : q ⟶ r) :
    G.weightFace m f ≫ (L.level r).pushforwardShiftedWeightInclusion r.len m =
      (L.level q).pushforwardShiftedWeightInclusion q.len m ≫
        G.coefficientFace RationalCoefficients f :=
  (Classical.choose_spec (G.exists_unique_weightFace m f)).1

theorem weightFace_unique (m : ℤ) {q r : SemiSimplexCategory} (f : q ⟶ r)
    (v : (L.level q).pushforwardShiftedWeight q.len m ⟶
      (L.level r).pushforwardShiftedWeight r.len m)
    (hv : v ≫ (L.level r).pushforwardShiftedWeightInclusion r.len m =
      (L.level q).pushforwardShiftedWeightInclusion q.len m ≫
        G.coefficientFace RationalCoefficients f) :
    v = G.weightFace m f :=
  (Classical.choose_spec (G.exists_unique_weightFace m f)).2 v hv

@[simp] theorem weightFace_id (m : ℤ) (q : SemiSimplexCategory) :
    G.weightFace m (𝟙 q) = 𝟙 _ := by
  apply (cancel_mono ((L.level q).pushforwardShiftedWeightInclusion q.len m)).1
  rw [G.weightFace_inclusion, G.coefficientFace_id]
  change (L.level q).pushforwardShiftedWeightInclusion q.len m ≫ 𝟙 _ =
    𝟙 _ ≫ (L.level q).pushforwardShiftedWeightInclusion q.len m
  exact (Category.comp_id _).trans (Category.id_comp _).symm

theorem weightFace_comp (m : ℤ) {q r s : SemiSimplexCategory}
    (f : q ⟶ r) (g : r ⟶ s) :
    G.weightFace m (f ≫ g) = G.weightFace m f ≫ G.weightFace m g := by
  apply (cancel_mono ((L.level s).pushforwardShiftedWeightInclusion s.len m)).1
  rw [G.weightFace_inclusion, G.coefficientFace_comp, Category.assoc,
    G.weightFace_inclusion, G.weightFace_inclusion_assoc]

/-- A weight subfunctor with exactly the original shifted level objects. -/
def weightCochains (m : ℤ) : SemiSimplexCategory ⥤
    CochainComplex (ModuleSheaf RationalCoefficients Y) ℤ where
  obj q := (L.level q).pushforwardShiftedWeight q.len m
  map f := G.weightFace m f
  map_id q := G.weightFace_id m q
  map_comp f g := G.weightFace_comp m f g

/-- The original shifted inclusion is natural for the specified cofaces. -/
def weightInclude (m : ℤ) :
    G.weightCochains m ⟶ G.coefficientCochains RationalCoefficients where
  app q := (L.level q).pushforwardShiftedWeightInclusion q.len m
  naturality _ _ f := G.weightFace_inclusion m f

@[simp] theorem weightCochains_obj (m : ℤ) (q : SemiSimplexCategory) :
    (G.weightCochains m).obj q = (L.level q).pushforwardShiftedWeight q.len m := rfl

@[simp] theorem weightCochains_map (m : ℤ) {q r : SemiSimplexCategory} (f : q ⟶ r) :
    (G.weightCochains m).map f = G.weightFace m f := rfl

def weightTermIso (m : ℤ) (q : SemiSimplexCategory) :
    (G.weightCochains m).obj q ≅ (L.level q).pushforwardShiftedWeight q.len m :=
  Iso.refl _

@[simp] theorem weightInclude_app (m : ℤ) (q : SemiSimplexCategory) :
    (G.weightInclude m).app q =
      (L.level q).pushforwardShiftedWeightInclusion q.len m := rfl

theorem weightInclude_agrees (m : ℤ) (q : SemiSimplexCategory) :
    (G.weightInclude m).app q ≫ (G.rationalTermIso q).hom =
      (G.weightTermIso m q).hom ≫
        (L.level q).pushforwardShiftedWeightInclusion q.len m := by
  change (L.level q).pushforwardShiftedWeightInclusion q.len m ≫ 𝟙 _ =
    𝟙 _ ≫ (L.level q).pushforwardShiftedWeightInclusion q.len m
  exact (Category.comp_id _).trans (Category.id_comp _).symm

/-- Increasing weight transitions commute with the actual cofaces. -/
def weightMonotone {m n : ℤ} (h : m ≤ n) : G.weightCochains m ⟶ G.weightCochains n where
  app q := (L.level q).weightTransition q.len h
  naturality q r f := by
    apply (cancel_mono ((L.level r).pushforwardShiftedWeightInclusion r.len n)).1
    change (G.weightFace m f ≫ (L.level r).weightTransition r.len h) ≫ _ =
      ((L.level q).weightTransition q.len h ≫ G.weightFace n f) ≫ _
    rw [Category.assoc, LogPairLevel.weightTransition_inclusion, G.weightFace_inclusion,
      Category.assoc, G.weightFace_inclusion, ← Category.assoc,
      LogPairLevel.weightTransition_inclusion]

theorem weightMonotone_agrees {m n : ℤ} (h : m ≤ n) :
    G.weightMonotone h ≫ G.weightInclude n = G.weightInclude m := by
  apply NatTrans.ext
  funext q
  exact (L.level q).weightTransition_inclusion q.len h

@[simp] theorem weightMonotone_refl (m : ℤ) :
    G.weightMonotone (le_refl m) = 𝟙 (G.weightCochains m) := by
  apply NatTrans.ext
  funext q
  exact (L.level q).weightTransition_refl q.len m

theorem weightMonotone_trans {m n k : ℤ} (h : m ≤ n) (j : n ≤ k) :
    G.weightMonotone (le_trans h j) = G.weightMonotone h ≫ G.weightMonotone j := by
  apply NatTrans.ext
  funext q
  exact (L.level q).weightTransition_trans q.len h j

end GeometricLogFaces
end CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec03

import CodexAIGCNativeGodementDirectImageDegreeExact20261130
import CodexAIGCNativeGodementFiniteTotalTerms20261130
import CodexAIGCPetersSteenbrinkCh04Sec03PullbackData20261130
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Biproducts

/-!
# Exactness of specified bounded diagrams under the actual Godement pushforward

The proof of epimorphism preservation uses the fixed finite presentation
of each total degree and the sectionwise epimorphism theorem for each
Godement resolution degree.  It does not assert that direct image commutes
with infinite coproducts.

Finite-limit preservation is a separate statement: total Godement is exact
as a functor on complexes, and spatial direct image is left exact.  These
two results give short exactness for the specified bounded diagram.
They do not install an unconditional exactness instance for f_*Gtot.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 900000

open CategoryTheory CategoryTheory.Limits HomologicalComplex TopologicalSpace Opposite
attribute [local instance] Abelian.hasFiniteBiproducts

namespace CodexAIGC.MixedHodge.NativeGodement.BoundedDirectImageExactness

open CodexAIGC.MixedHodge.PetersSteenbrink.Ch04
open NativeModuleSheaves NativeSheafFilteredComplexData

variable (R : Type) [CommRing R] {S T : TopCat.{0}} (f : S ⟶ T)

local instance push_isRightAdjoint :
    (TopCat.Sheaf.pushforward (ModuleCat.{0} R) f).IsRightAdjoint :=
  (TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{0} R) f).isRightAdjoint

local instance push_additive : (TopCat.Sheaf.pushforward (ModuleCat.{0} R) f).Additive :=
  Functor.additive_of_preserves_binary_products _

/-- Integer zero-extension retains sectionwise epimorphisms; negative
degrees are handled by the actual zero objects of the extension. -/
theorem integerDegree_map_app_epi {X : TopCat} (j : ℤ)
    {A B : SheafCategory R X} (u : A ⟶ B) [Epi u] (U : (Opens X)ᵒᵖ) :
    Epi ((((integerResolutionFunctor R X).map u).f j).hom.app U) := by
  let H := openSectionsFunctor R X U
  change Epi (H.map (((integerResolutionFunctor R X).map u).f j))
  by_cases hj : 0 ≤ j
  · let k := Int.toNat j
    have he : ComplexShape.embeddingUpNat.f k = j := by
      change (j.toNat : ℤ) = j
      exact Int.toNat_of_nonneg hj
    change Epi (H.map
      ((extendMap ((resolutionFunctor R X).map u) ComplexShape.embeddingUpNat).f j))
    rw [extendMap_f _ _ he, Functor.map_comp, Functor.map_comp]
    letI : Epi (H.map (((resolutionFunctor R X).map u).f k)) :=
      DirectImageDegreeExactness.degree_map_app_epi R X k u U
    infer_instance
  · have hz : IsZero (((integerResolutionFunctor R X).obj B).X j) := by
      exact ((resolutionFunctor R X).obj B).isZero_extend_X
        ComplexShape.embeddingUpNat j (by
          intro k hk
          change (k : ℤ) = j at hk
          omega)
    exact (H.map_isZero hz).epi _

/-- Spatial pushforward preserves these particular integer-degree
epimorphisms because they are epic on every inverse-image open. -/
theorem integerDegree_push_epi (j : ℤ) {A B : SheafCategory R S}
    (u : A ⟶ B) [Epi u] :
    Epi ((TopCat.Sheaf.pushforward (ModuleCat R) f).map
      (((integerResolutionFunctor R S).map u).f j)) := by
  apply (TopCat.Sheaf.forget (ModuleCat R) T).epi_of_epi_map
  apply (NatTrans.epi_iff_epi_app _).mpr
  intro U
  change Epi ((((integerResolutionFunctor R S).map u).f j).hom.app
    (op (Opens.comap f.hom U.unop)))
  exact integerDegree_map_app_epi R j u (op (Opens.comap f.hom U.unop))

/-- The actual pushed total term is identified with a finite biproduct
of pushed resolution terms. -/
def termIso (K : CochainComplex (SheafCategory R S) ℤ) (d n : ℤ)
    [K.IsStrictlyGE d] :
    (TopCat.Sheaf.pushforward (ModuleCat R) f).obj
        (((totalResolutionFunctor R S).obj K).X n) ≅
      ⨁ (fun i : FiniteTotalTerms.Support d n =>
        (TopCat.Sheaf.pushforward (ModuleCat R) f).obj
          (FiniteTotalTerms.finiteTerm R S K d n i)) :=
  (TopCat.Sheaf.pushforward (ModuleCat R) f).mapIso
      (FiniteTotalTerms.iso R S K d n) ≪≫
    (TopCat.Sheaf.pushforward (ModuleCat R) f).mapBiproduct
      (FiniteTotalTerms.finiteTerm R S K d n)

private theorem mapBiproduct_naturality {ι : Type} [Finite ι]
    {A B : ι → SheafCategory R S} (u : ∀ i, A i ⟶ B i) :
    (TopCat.Sheaf.pushforward (ModuleCat R) f).map (biproduct.map u) ≫
        ((TopCat.Sheaf.pushforward (ModuleCat R) f).mapBiproduct B).hom =
      ((TopCat.Sheaf.pushforward (ModuleCat R) f).mapBiproduct A).hom ≫
        biproduct.map (fun i => (TopCat.Sheaf.pushforward (ModuleCat R) f).map (u i)) := by
  apply biproduct.hom_ext
  intro i
  dsimp only [Function.comp_def]
  simp only [Category.assoc, Functor.mapBiproduct_hom, biproduct.lift_π, biproduct.lift_π_assoc,
    biproduct.map_π, ← Functor.map_comp]

@[reassoc] theorem termIso_naturality
    {K L : CochainComplex (SheafCategory R S) ℤ} (u : K ⟶ L)
    (d n : ℤ) [K.IsStrictlyGE d] [L.IsStrictlyGE d] :
    (TopCat.Sheaf.pushforward (ModuleCat R) f).map
        (((totalResolutionFunctor R S).map u).f n) ≫ (termIso R f L d n).hom =
      (termIso R f K d n).hom ≫ biproduct.map (fun i =>
        (TopCat.Sheaf.pushforward (ModuleCat R) f).map
          (FiniteTotalTerms.componentMap R S u d n i)) := by
  let P := TopCat.Sheaf.pushforward (ModuleCat R) f
  have hn := congrArg P.map (FiniteTotalTerms.naturality R S u d n)
  simp only [Functor.map_comp] at hn
  change P.map (((totalResolutionFunctor R S).map u).f n) ≫
      (P.map (FiniteTotalTerms.iso R S L d n).hom ≫
        (P.mapBiproduct (FiniteTotalTerms.finiteTerm R S L d n)).hom) =
    (P.map (FiniteTotalTerms.iso R S K d n).hom ≫
        (P.mapBiproduct (FiniteTotalTerms.finiteTerm R S K d n)).hom) ≫ _
  rw [← Category.assoc, hn, Category.assoc, mapBiproduct_naturality R f]
  simp only [Category.assoc]
  rfl

/-- Actual bounded epimorphisms are preserved by the specified spatial
Godement-derived functor. The same lower bound fixes both finite diagonals. -/
theorem map_epi {K L : Complex R S} (u : K ⟶ L) [Epi u]
    (d : ℤ) [K.IsStrictlyGE d] [L.IsStrictlyGE d] :
    Epi ((godementDerivedPushFunctor R f).map u) := by
  apply HomologicalComplex.epi_of_epi_f
  intro n
  let P := TopCat.Sheaf.pushforward (ModuleCat R) f
  let p := fun i : FiniteTotalTerms.Support d n =>
    P.map (FiniteTotalTerms.componentMap R S u d n i)
  letI : ∀ i, Epi (p i) := fun i => by
    change Epi (P.map (((integerResolutionFunctor R S).map (u.f i.1.1.1)).f i.1.1.2))
    exact integerDegree_push_epi R f i.1.1.2 (u.f i.1.1.1)
  letI : Epi (biproduct.map p) := by infer_instance
  change Epi (P.map (((totalResolutionFunctor R S).map u).f n))
  letI : Epi (P.map (((totalResolutionFunctor R S).map u).f n) ≫
      (termIso R f L d n).hom) := by
    rw [termIso_naturality R f u d n]
    change Epi ((termIso R f K d n).hom ≫ biproduct.map p)
    infer_instance
  exact (epi_comp_iff_of_isIso
    (P.map (((totalResolutionFunctor R S).map u).f n))
    (termIso R f L d n).hom).mp inferInstance

/-- The standard mapped complex and the original manual degreewise
presentation have the same objects and actual differentials. -/
def directImageIso (K : Complex R S) :
    ((TopCat.Sheaf.pushforward (ModuleCat R) f).mapHomologicalComplex (.up ℤ)).obj K ≅
      directImageComplex R f K :=
  Hom.isoOfComponents (fun _ => Iso.refl _) (by
    intro i j hij
    have hj : i + 1 = j := hij
    subst j
    simp [directImageComplex, CochainComplex.of.d] <;> rfl)

def directImageFunctorIso :
    (TopCat.Sheaf.pushforward (ModuleCat R) f).mapHomologicalComplex (.up ℤ) ≅
      directImageComplexFunctor R f :=
  NatIso.ofComponents (directImageIso R f) (by
    intro K L u
    apply HomologicalComplex.hom_ext
    intro n
    change (TopCat.Sheaf.pushforward (ModuleCat R) f).map (u.f n) ≫ 𝟙 _ =
      𝟙 _ ≫ (TopCat.Sheaf.pushforward (ModuleCat R) f).map (u.f n)
    simp only [Category.comp_id, Category.id_comp])

/-- The manual direct-image complex functor has the same finite limits
as the standard degreewise functor, via the specified identity components. -/
instance directImage_preservesFiniteLimits :
    PreservesFiniteLimits (directImageComplexFunctor R f) :=
  preservesFiniteLimits_of_natIso (directImageFunctorIso R f)

instance derivedPush_preservesFiniteLimits :
    PreservesFiniteLimits (godementDerivedPushFunctor R f) := by
  letI : PreservesFiniteLimits (totalResolutionFunctor R S) :=
    Functor.preservesFiniteLimits_of_preservesHomology _
  letI : PreservesFiniteLimits (directImageComplexFunctor R f) :=
    directImage_preservesFiniteLimits R f
  dsimp only [godementDerivedPushFunctor]
  infer_instance

instance derivedPush_additive : (godementDerivedPushFunctor R f).Additive :=
  Functor.additive_of_preserves_binary_products _

/-- The actual short exact diagram remains short exact under f_*Gtot
when its terms have the specified common strict lower bound. -/
theorem map_shortExact (Q : ShortComplex (Complex R S)) (hQ : Q.ShortExact)
    (d : ℤ) [Q.X₁.IsStrictlyGE d] [Q.X₂.IsStrictlyGE d] [Q.X₃.IsStrictlyGE d] :
    (Q.map (godementDerivedPushFunctor R f)).ShortExact := by
  let F := godementDerivedPushFunctor R f
  have hleft :=
    (Functor.preservesFiniteLimits_iff_forall_exact_map_and_mono F).mp
      (inferInstance : PreservesFiniteLimits F) Q hQ
  letI : Epi Q.g := hQ.epi_g
  exact {
    exact := hleft.1
    mono_f := hleft.2
    epi_g := map_epi R f Q.g d }

end CodexAIGC.MixedHodge.NativeGodement.BoundedDirectImageExactness

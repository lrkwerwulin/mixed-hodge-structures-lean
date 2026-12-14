import CodexAIGCPuncturedPullbackExistenceCore20261130

/-!
# Sheafification of the constructed punctured-form pullback

The sheaf map is the adjunct of the actual section pullback followed by
the target sheafification unit.  Its normalization, uniqueness and
commutation with the exterior derivative are proved on these generators.
No compatibility field is added to the geometric map.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 900000

open CategoryTheory TopologicalSpace Opposite

namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch04
open NativeModuleSheaves
namespace PuncturedPullback

/-- Generator extensionality for module-sheafification, in a form that
can also be applied to logarithmic-form sheaves. -/
theorem sheafification_hom_ext (T : TopCat)
    (A : (Opens T)ᵒᵖ ⥤ ModuleCat.{0} ℂ) (B : ModuleSheaf ℂ T)
    (u v : (presheafToSheaf (Opens.grothendieckTopology T) (ModuleCat ℂ)).obj A ⟶ B)
    (h : ∀ (O : Opens T) (a : A.obj (op O)),
      ((u.hom.app (op O)).hom
        ((((sheafificationAdjunction (Opens.grothendieckTopology T)
          (ModuleCat ℂ)).unit.app A).app (op O)).hom a)) =
      ((v.hom.app (op O)).hom
        ((((sheafificationAdjunction (Opens.grothendieckTopology T)
          (ModuleCat ℂ)).unit.app A).app (op O)).hom a))) : u = v := by
  let E := (sheafificationAdjunction (Opens.grothendieckTopology T)
    (ModuleCat ℂ)).homEquiv A B
  apply E.injective
  apply NatTrans.ext
  funext O
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  exact h O.unop a

/-- The existing punctured-form presheaf's sheafification unit. -/
def sectionUnit {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X) (p : ℕ) :
    puncturedFormPresheaf D p ⟶ (puncturedFormSheaf D p).obj :=
  (sheafificationAdjunction (Opens.grothendieckTopology X.space)
    (ModuleCat ℂ)).unit.app (puncturedFormPresheaf D p)

/-- Cross-space natural transformation on the original presheaves. -/
def presheafMap {U V : SmoothVariety}
    {C : GoodCompactification U} {E : GoodCompactification V}
    (P : CompactLogPairMap C E) (p : ℕ) :
    puncturedFormPresheaf C.divisor.analytic p ⟶
      (Opens.map P.map).op ⋙ puncturedFormPresheaf E.divisor.analytic p where
  app O := ModuleCat.ofHom (sectionMap P O.unop p)
  naturality := by
    intro O W f
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    exact (sectionMap_restriction P (leOfHom f.unop) p a).symm

/-- The pullback followed by the target sheafification unit, viewed as
a morphism into the underlying direct-image sheaf. -/
def presheafToImage {U V : SmoothVariety}
    {C : GoodCompactification U} {E : GoodCompactification V}
    (P : CompactLogPairMap C E) (p : ℕ) :
    puncturedFormPresheaf C.divisor.analytic p ⟶
      ((TopCat.Sheaf.pushforward (ModuleCat ℂ) P.map).obj
        (puncturedFormSheaf E.divisor.analytic p)).obj :=
  presheafMap P p ≫
    Functor.whiskerLeft (Opens.map P.map).op (sectionUnit E.divisor.analytic p)

/-- The canonical sheaf map induced by the constructed section map. -/
def sheafMap {U V : SmoothVariety}
    {C : GoodCompactification U} {E : GoodCompactification V}
    (P : CompactLogPairMap C E) (p : ℕ) :
    puncturedFormSheaf C.divisor.analytic p ⟶
      (TopCat.Sheaf.pushforward (ModuleCat ℂ) P.map).obj
        (puncturedFormSheaf E.divisor.analytic p) :=
  ((sheafificationAdjunction (Opens.grothendieckTopology C.ambient.analytic.space)
    (ModuleCat ℂ)).homEquiv (puncturedFormPresheaf C.divisor.analytic p)
      ((TopCat.Sheaf.pushforward (ModuleCat ℂ) P.map).obj
        (puncturedFormSheaf E.divisor.analytic p))).symm (presheafToImage P p)

theorem sheafMap_unit {U V : SmoothVariety}
    {C : GoodCompactification U} {E : GoodCompactification V}
    (P : CompactLogPairMap C E) (p : ℕ) :
    sectionUnit C.divisor.analytic p ≫ (sheafMap P p).hom = presheafToImage P p := by
  let A := (sheafificationAdjunction (Opens.grothendieckTopology C.ambient.analytic.space)
    (ModuleCat ℂ)).homEquiv (puncturedFormPresheaf C.divisor.analytic p)
      ((TopCat.Sheaf.pushforward (ModuleCat ℂ) P.map).obj
        (puncturedFormSheaf E.divisor.analytic p))
  have h := A.apply_symm_apply (presheafToImage P p)
  rw [Adjunction.homEquiv_unit] at h
  exact h

/-- Normalization on the actual original section generators. -/
theorem sheafMap_apply {U V : SmoothVariety}
    {C : GoodCompactification U} {E : GoodCompactification V}
    (P : CompactLogPairMap C E) (O : Opens C.ambient.analytic.space) (p : ℕ)
    (a : Sections C.divisor.analytic O p) :
    (((sheafMap P p).hom.app (op O)).hom)
      (((sectionUnit C.divisor.analytic p).app (op O)).hom a) =
    (((sectionUnit E.divisor.analytic p).app
      (op (Opens.comap P.map.hom O))).hom (sectionMap P O p a)) :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (sheafMap_unit P p) (op O)) a

/-- The presheaf differential whose sheafification is the existing
punctured differential. -/
def presheafDerivative {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X) (p : ℕ) :
    puncturedFormPresheaf D p ⟶ puncturedFormPresheaf D (p+1) where
  app O := ModuleCat.ofHom (formDerivative X ((O.unop : Set X.space) ∩ D.openComplement) p)
  naturality := by
    intro O W f
    apply ModuleCat.hom_ext
    exact formDerivative_restrict X (Set.inter_subset_inter_left _ (leOfHom f.unop)) p

theorem differential_unit {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X) (p : ℕ) :
    presheafDerivative D p ≫ sectionUnit D (p+1) =
      sectionUnit D p ≫ (puncturedDifferential D p).hom :=
  (sheafificationAdjunction (Opens.grothendieckTopology X.space)
    (ModuleCat ℂ)).unit.naturality (presheafDerivative D p)

theorem differential_unit_apply {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) (O : Opens X.space) (p : ℕ)
    (a : Sections D O p) :
    (((puncturedDifferential D p).hom.app (op O)).hom)
      (((sectionUnit D p).app (op O)).hom a) =
    (((sectionUnit D (p+1)).app (op O)).hom
      (formDerivative X ((O : Set X.space) ∩ D.openComplement) p a)) :=
  (ConcreteCategory.congr_hom (NatTrans.congr_app (differential_unit D p) (op O)) a).symm

/-- The differential square is proved after sheafification from the
actual section-level exterior-derivative chain rule. -/
theorem sheafMap_differential {U V : SmoothVariety}
    {C : GoodCompactification U} {E : GoodCompactification V}
    (P : CompactLogPairMap C E) (p : ℕ) :
    sheafMap P p ≫ (TopCat.Sheaf.pushforward (ModuleCat ℂ) P.map).map
      (puncturedDifferential E.divisor.analytic p) =
      puncturedDifferential C.divisor.analytic p ≫ sheafMap P (p+1) := by
  apply sheafification_hom_ext C.ambient.analytic.space
    (puncturedFormPresheaf C.divisor.analytic p)
  intro O a
  change (((puncturedDifferential E.divisor.analytic p).hom.app
      (op (Opens.comap P.map.hom O))).hom)
      ((((sheafMap P p).hom.app (op O)).hom)
        (((sectionUnit C.divisor.analytic p).app (op O)).hom a)) =
    (((sheafMap P (p+1)).hom.app (op O)).hom)
      ((((puncturedDifferential C.divisor.analytic p).hom.app (op O)).hom)
        (((sectionUnit C.divisor.analytic p).app (op O)).hom a))
  rw [sheafMap_apply P O p a,
    differential_unit_apply E.divisor.analytic (Opens.comap P.map.hom O) p
      (sectionMap P O p a),
    differential_unit_apply C.divisor.analytic O p a,
    sheafMap_apply P O (p+1)
      (formDerivative C.ambient.analytic
        ((O : Set C.ambient.analytic.space) ∩ C.divisor.analytic.openComplement) p a),
    sectionMap_derivative P O p a]

/-- Pullback of the actual nonnegative punctured de Rham complexes. -/
def natMap {U V : SmoothVariety}
    {C : GoodCompactification U} {E : GoodCompactification V}
    (P : CompactLogPairMap C E) :
    puncturedDeRhamNat C.divisor.analytic ⟶
      ((TopCat.Sheaf.pushforward (ModuleCat ℂ) P.map).mapHomologicalComplex (.up ℕ)).obj
        (puncturedDeRhamNat E.divisor.analytic) :=
  CochainComplex.ofHom (fun p => sheafMap P p) (by
    intro p
    simpa only [Functor.mapHomologicalComplex_obj_d, puncturedDeRhamNat,
      CochainComplex.of_d] using sheafMap_differential P p)

end PuncturedPullback
end CodexAIGC.MixedHodge.PetersSteenbrink.Ch04

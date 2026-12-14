import CodexAIGCLogInclusionPresheaf
import CodexAIGCMapExtendNat
import CodexAIGCQuasiIsoOfLocalQuotient

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace CodexAIGC.LogInclusionLocalComparison

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite TopologicalSpace
  MixedHodge.NativeModuleSheaves MixedHodge.PetersSteenbrink.Ch04
  LogInclusionPresheaf

variable {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)

private abbrev F : P (X := X) ⥤ ModuleSheaf ℂ X.space :=
  SheafifiedLocalExactness.sheafify ℂ X.space

local instance : (F (X := X)).PreservesZeroMorphisms :=
  inferInstanceAs ((SheafifiedLocalExactness.sheafify ℂ X.space).PreservesZeroMorphisms)

private abbrev N := (F (X := X)).mapHomologicalComplex (.up ℕ)
private abbrev Z := (F (X := X)).mapHomologicalComplex (.up ℤ)
private abbrev E := ComplexShape.embeddingUpNat

private def logarithmicIso : (N (X := X)).obj (logarithmic D) ≅ logarithmicDeRhamNat D :=
  HomologicalComplex.Hom.isoOfComponents (fun _ => Iso.refl _) (by
    intro p q hp
    change p+1 = q at hp
    subst q
    change 𝟙 _ ≫ (logarithmicDeRhamNat D).d p (p+1) =
      (F (X := X)).map ((logarithmic D).d p (p+1)) ≫ 𝟙 _
    simp only [Category.id_comp, Category.comp_id, logarithmicDeRhamNat,
      logarithmic, CochainComplex.of_d]
    <;> rfl)

private def puncturedIso : (N (X := X)).obj (punctured D) ≅ puncturedDeRhamNat D :=
  HomologicalComplex.Hom.isoOfComponents (fun _ => Iso.refl _) (by
    intro p q hp
    change p+1 = q at hp
    subst q
    change 𝟙 _ ≫ (puncturedDeRhamNat D).d p (p+1) =
      (F (X := X)).map ((punctured D).d p (p+1)) ≫ 𝟙 _
    simp only [Category.id_comp, Category.comp_id, puncturedDeRhamNat,
      punctured, CochainComplex.of_d]
    <;> rfl)

private def natArrowIso :
    Arrow.mk ((N (X := X)).map (mapNat D)) ≅ Arrow.mk (logInclusionNat D) :=
  Arrow.isoMk (logarithmicIso D) (puncturedIso D) (by
    apply HomologicalComplex.hom_ext
    intro p
    change 𝟙 _ ≫ (logInclusionNat D).f p = (F (X := X)).map (term D p) ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id] <;> rfl)

/-- The original logarithmic inclusion is the sheafification of the
sectionwise logarithmic inclusion, transported through extension by zero. -/
def arrowIso : Arrow.mk ((Z (X := X)).map (mapInt D)) ≅ Arrow.mk (logInclusion D) := by
  let e := MapExtendNat.iso (F (X := X))
  let h := Arrow.isoOfNatIso e (Arrow.mk (mapNat D))
  let k := ((E.extendFunctor (ModuleSheaf ℂ X.space)).mapArrow).mapIso (natArrowIso D)
  exact h ≪≫ k

private abbrev A := (logarithmic D).extend E
private abbrev B := (punctured D).extend E

/-- The local calculation for a cycle in the punctured complex modulo
logarithmic forms, in terms of the original sectionwise differential. -/
def LocalLift : Prop :=
  ∀ (n : ℤ) (U : Opens X.space) (x : X.space), x ∈ U →
    ∀ a : ((B D).X n).obj (op U),
      (∃ c : ((A D).X (n+1)).obj (op U),
        ((mapInt D).f (n+1)).app (op U) c = ((B D).d n (n+1)).app (op U) a) →
      ∃ (V : Opens X.space) (_ : x ∈ V) (h : V ≤ U) (b : ((B D).X (n-1)).obj (op V))
        (c : ((A D).X n).obj (op V)),
        ((B D).X n).map (homOfLE h).op a - ((B D).d (n-1) n).app (op V) b =
          ((mapInt D).f n).app (op V) c

theorem quasiIso (hloc : LocalLift D) : QuasiIso (logInclusion D) := by
  letI : Mono (mapInt D) := mapInt_mono D
  exact (quasiIso_iff_of_arrow_mk_iso _ _ (arrowIso D)).mp
    (QuasiIsoOfLocalQuotient.sheafified (R := ℂ) (T := X.space) (mapInt D) hloc)

#print axioms arrowIso
#print axioms quasiIso

end CodexAIGC.LogInclusionLocalComparison

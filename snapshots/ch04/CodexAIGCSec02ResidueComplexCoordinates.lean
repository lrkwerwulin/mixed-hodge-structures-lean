import CodexAIGCSec02PointwiseResidueLaw
import Mathlib.Algebra.Homology.HomotopyCategory.Shift

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace CodexAIGC.Sec02ResidueComplexCoordinates

open MixedHodge.NativeModuleSheaves MixedHodge.PetersSteenbrink.Ch04

theorem log_d_eq {Y : AnalyticManifold} (F : SimpleNormalCrossingDivisor Y) (p : ℕ) :
    (logarithmicDeRham F).d (p : ℤ) ((p + 1 : ℕ) : ℤ) =
      (logarithmicTermIso F p).hom ≫ logDifferential F p ≫ (logarithmicTermIso F (p + 1)).inv := by
  let K := logarithmicDeRhamNat F
  have hd : K.d p (p + 1) = logDifferential F p :=
    CochainComplex.of_d _ _ p
  change (K.extend ComplexShape.embeddingUpNat).d (p : ℤ) ((p + 1 : ℕ) : ℤ) = _
  simpa only [logarithmicTermIso, hd] using K.extend_d_eq ComplexShape.embeddingUpNat
    (show ComplexShape.embeddingUpNat.f p = (p : ℤ) from rfl)
    (show ComplexShape.embeddingUpNat.f (p + 1) = ((p + 1 : ℕ) : ℤ) from rfl)

private theorem log_transport {Y : AnalyticManifold} (F : SimpleNormalCrossingDivisor Y)
    {p q : ℕ} (h : p = q) :
    ((logarithmicDeRhamNat F).extendXIso ComplexShape.embeddingUpNat
        (show ComplexShape.embeddingUpNat.f p = (q : ℤ)
          from congrArg (fun n : ℕ => (n : ℤ)) h)).inv ≫
      (logarithmicTermIso F q).hom = eqToHom (congrArg (logarithmicFormSheaf F) h) := by
  cases h
  simp [logarithmicTermIso, logarithmicDeRhamNat, CochainComplex.of_X]

theorem source_boundary {Y : AnalyticManifold} (F : SimpleNormalCrossingDivisor Y)
    {p q : ℕ} (h : p + 1 = q)
    (hi : ComplexShape.embeddingUpNat.f p = (q : ℤ) - 1) :
    (logarithmicDeRham F).d ((q : ℤ) - 1) (q : ℤ) ≫ (logarithmicTermIso F q).hom =
      ((logarithmicDeRhamNat F).extendXIso ComplexShape.embeddingUpNat hi).hom ≫
        logDifferential F p ≫ eqToHom (congrArg (logarithmicFormSheaf F) h) := by
  have hj : ComplexShape.embeddingUpNat.f (p + 1) = (q : ℤ) := by
    change ((p + 1 : ℕ) : ℤ) = _
    rw [h]
  let K := logarithmicDeRhamNat F
  have hd : (logarithmicDeRham F).d ((q : ℤ) - 1) (q : ℤ) =
      (K.extendXIso ComplexShape.embeddingUpNat hi).hom ≫ logDifferential F p ≫
        (K.extendXIso ComplexShape.embeddingUpNat hj).inv := by
    have hdiff : K.d p (p + 1) = logDifferential F p :=
      CochainComplex.of_d _ _ p
    change (K.extend ComplexShape.embeddingUpNat).d ((q : ℤ) - 1) (q : ℤ) = _
    simpa only [hdiff] using K.extend_d_eq ComplexShape.embeddingUpNat hi hj
  rw [hd]
  simpa only [Category.assoc] using congrArg
    (fun t => (K.extendXIso ComplexShape.embeddingUpNat hi).hom ≫ logDifferential F p ≫ t)
    (log_transport F h)

variable {X : AnalyticManifold}
  (D : SimpleNormalCrossingDivisor X) (I : Finset (Fin D.count))

abbrev push := TopCat.Sheaf.pushforward (ModuleCat ℂ) (intersectionModel D I).map

private abbrev E := (intersectionBoundary D I).divisor

private abbrev pushed :=
  directImageComplex ℂ (intersectionModel D I).map (logarithmicDeRham (E D I))

def target : CochainComplex (ModuleSheaf ℂ X.space) ℤ :=
  (CochainComplex.shiftFunctor (ModuleSheaf ℂ X.space) (-(I.card : ℤ))).obj (pushed D I)

private def pushTermIso (q : ℕ) :
    (pushed D I).X (q : ℤ) ≅ (push D I).obj (logarithmicFormSheaf (E D I) q) :=
  (push D I).mapIso (logarithmicTermIso (E D I) q)

def targetTermIso (q : ℕ) :
    (target D I).X ((I.card + q : ℕ) : ℤ) ≅
      (push D I).obj (logarithmicFormSheaf (E D I) q) :=
  CochainComplex.shiftFunctorObjXIso (pushed D I) (-(I.card : ℤ))
      ((I.card + q : ℕ) : ℤ) (q : ℤ) (by omega) ≪≫ pushTermIso D I q

private theorem pushed_d_next {i j : ℤ} (h : i + 1 = j) :
    (pushed D I).d i j =
      (push D I).map ((logarithmicDeRham (E D I)).d i j) := by
  subst j
  let K := logarithmicDeRham (E D I)
  exact CochainComplex.of_d (V := ModuleSheaf ℂ X.space) (α := ℤ)
    (fun n => (push D I).obj (K.X n))
    (fun n => (push D I).map (K.d n (n + 1))) i

@[reassoc]
private theorem pushed_d_eq (q : ℕ) :
    (pushed D I).d (q : ℤ) ((q + 1 : ℕ) : ℤ) =
      (pushTermIso D I q).hom ≫ (push D I).map (logDifferential (E D I) q) ≫
        (pushTermIso D I (q + 1)).inv := by
  have h := pushed_d_next D I (i := (q : ℤ)) (j := ((q + 1 : ℕ) : ℤ)) (by omega)
  rw [h, log_d_eq]
  simp only [pushTermIso, Functor.map_comp, Functor.mapIso_hom, Functor.mapIso_inv]

theorem target_d_eq (q : ℕ) :
    (target D I).d ((I.card + q : ℕ) : ℤ) ((I.card + q + 1 : ℕ) : ℤ) =
      (-(I.card : ℤ)).negOnePow •
        ((targetTermIso D I q).hom ≫ (push D I).map (logDifferential (E D I) q) ≫
          (targetTermIso D I (q + 1)).inv) := by
  let A := pushed D I
  let i : ℤ := ((I.card + q : ℕ) : ℤ) + -(I.card : ℤ)
  let j : ℤ := ((I.card + q + 1 : ℕ) : ℤ) + -(I.card : ℤ)
  have hi : i = (q : ℤ) := by dsimp [i]; omega
  have hj : ((q + 1 : ℕ) : ℤ) = j := by dsimp [j]; omega
  change (-(I.card : ℤ)).negOnePow • A.d i j =
    (-(I.card : ℤ)).negOnePow • _
  congr 1
  change A.d i j =
    ((A.XIsoOfEq hi).hom ≫ (pushTermIso D I q).hom) ≫
      (push D I).map (logDifferential (E D I) q) ≫
        (pushTermIso D I (q + 1)).inv ≫ (A.XIsoOfEq hj).hom
  simp only [Category.assoc, ← pushed_d_eq_assoc]
  change A.d i j =
    (A.XIsoOfEq hi).hom ≫ A.d (q : ℤ) ((q + 1 : ℕ) : ℤ) ≫ (A.XIsoOfEq hj).hom
  rw [d_comp_XIsoOfEq_hom A hj (q : ℤ), XIsoOfEq_hom_comp_d A hi j]

#print axioms log_d_eq
#print axioms source_boundary
#print axioms target_d_eq

end CodexAIGC.Sec02ResidueComplexCoordinates

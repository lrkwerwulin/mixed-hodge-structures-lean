import CodexAIGCNativeGodementDirectImageComparison
import CodexAIGCPetersSteenbrinkCh05Sec03NativeLogFaces
import CodexAIGCPetersSteenbrinkCh04TopologicalCohomology
import CodexAIGCExtendToFunctorMapCoherence20261130

/-!
# Geometric source and rational faces on the existing Godement levels

For every commutative coefficient ring, the open-complement pullback starts
with the existing normalized constant-sheaf map. The actual Godement
direct-image comparison supplies its map of resolutions. Zero extension,
the inclusion square of the two open complements, and the augmentation
square then give maps between the pre-existing level complexes over Y.

IntegerCoefficients and RationalCoefficients are used literally. The latter
is the project's real-subring coefficient model, not a replacement by a
new complex over the type ℚ. The strict coface laws are proved from the
original normalized constant maps and actual Godement comparison. No shifted-weight filtration or mixed-Hodge comparison
is constructed in this module.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 900000

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec03
open CodexAIGC.MixedHodge.NativeModuleSheaves
open CodexAIGC.MixedHodge.NativeSheafCoefficients
open CodexAIGC.MixedHodge.PetersSteenbrink.Ch04

/-- The specified constant-sheaf pullback on the actual Godement
resolutions in natural degrees. -/
def constantGodementPullbackNat (R : Type) [CommRing R]
    {S T : TopCat} (f : S ⟶ T) :
    godementConstantNat R T ⟶
      ((TopCat.Sheaf.pushforward (ModuleCat R) f).mapHomologicalComplex (.up ℕ)).obj
        (godementConstantNat R S) :=
  (NativeGodement.resolutionFunctor R T).map (constantDirectImageUnit R f) ≫
    NativeGodement.DirectImageComparison.resolutionMap R f (constantSheaf R S)

/-- Extension of the specified Godement pullback to all integer degrees,
using the existing extension/mapped-complex comparison. -/
def constantGodementPullback (R : Type) [CommRing R]
    {S T : TopCat} (f : S ⟶ T) :
    extendNat (godementConstantNat R T) ⟶
      directImageComplex R f (extendNat (godementConstantNat R S)) :=
  CodexAIGC.ExtendToFunctorMap.map (TopCat.Sheaf.pushforward (ModuleCat R) f)
    (godementConstantNat R S) ComplexShape.embeddingUpNat
      (constantGodementPullbackNat R f) ≫
    (mappedDirectImageIso R f (extendNat (godementConstantNat R S))).hom

/-- The square of actual open-complement inclusions commutes literally
for the existing Chapter-IV log-pair map. -/
theorem logOpenSquare {U V : SmoothVariety}
    {C : GoodCompactification U} {E : GoodCompactification V}
    (P : CompactLogPairMap C E) :
    P.openMap ≫ C.divisor.analytic.inclusion =
      E.divisor.analytic.inclusion ≫ P.map := by
  apply ConcreteCategory.hom_ext
  intro x
  rfl

/-- The actual open-complement Godement pullback, viewed on the ambient
spaces by the existing inclusion maps and direct-image composition isos. -/
def ambientGodementPullback (R : Type) [CommRing R]
    {U V : SmoothVariety} {C : GoodCompactification U} {E : GoodCompactification V}
    (P : CompactLogPairMap C E) :
    godementDirectImageConstant R C.divisor.analytic ⟶
      directImageComplex R P.map (godementDirectImageConstant R E.divisor.analytic) :=
  directImageComplexMap R C.divisor.analytic.inclusion
      (constantGodementPullback R P.openMap) ≫
    (CodexAIGC.DirectImageComposition.complexIso R P.openMap
      C.divisor.analytic.inclusion
        (extendNat (godementConstantNat R (TopCat.of E.divisor.analytic.openComplement)))).hom ≫
    eqToHom (congrArg
      (fun a => directImageComplex R a
        (extendNat (godementConstantNat R (TopCat.of E.divisor.analytic.openComplement))))
      (logOpenSquare P)) ≫
    (CodexAIGC.DirectImageComposition.complexIso R E.divisor.analytic.inclusion P.map
      (extendNat (godementConstantNat R (TopCat.of E.divisor.analytic.openComplement)))).inv

/-- Ordinary degreewise pushforward of the existing Godement level,
uniformly in the coefficient ring. -/
def LogPairLevel.pushforwardGodement {Y : TopCat} (L : LogPairLevel Y)
    (R : Type) [CommRing R] : CochainComplex (ModuleSheaf R Y) ℤ :=
  ((TopCat.Sheaf.pushforward (ModuleCat R) L.augmentation).mapHomologicalComplex (.up ℤ)).obj
    (godementDirectImageConstant R L.compactification.divisor.analytic)

/-- The generic level and the Chapter-IV direct-image presentation are
identified by the already constructed componentwise identity comparison. -/
def LogPairLevel.godementDirectImageIso {Y : TopCat} (L : LogPairLevel Y)
    (R : Type) [CommRing R] :
    L.pushforwardGodement R ≅ directImageComplex R L.augmentation
      (godementDirectImageConstant R L.compactification.divisor.analytic) :=
  mappedDirectImageIso R L.augmentation
    (godementDirectImageConstant R L.compactification.divisor.analytic)

/-- With the original RationalCoefficients, this is literally the
existing rationalized level carrier of the Chapter-V log model. -/
def LogPairLevel.rationalGodementIso {Y : TopCat} (L : LogPairLevel Y) :
    L.pushforwardGodement RationalCoefficients ≅ L.pushforwardRational :=
  Iso.refl _

/-- With the original IntegerCoefficients, this is literally the
degreewise pushforward of the source of the existing Chapter-IV MHC. -/
def LogPairLevel.sourceGodementIso {Y : TopCat} (L : LogPairLevel Y) :
    L.pushforwardGodement IntegerCoefficients ≅
      ((TopCat.Sheaf.pushforward (ModuleCat IntegerCoefficients) L.augmentation).mapHomologicalComplex
        (.up ℤ)).obj L.hodgeComplex.source.obj :=
  Iso.refl _

namespace ConstantGodementCoherence

variable (R : Type) [CommRing R]

/-- The original normalized unit has its prescribed identity value. -/
theorem unit_identity (T : TopCat) :
    constantDirectImageUnit R (𝟙 T) = 𝟙 (constantSheaf R T) := by
  exact ((Classical.choose_spec (exists_constantDirectImageUnit R (𝟙 T))).2
    (𝟙 (constantSheaf R T)) (by intro V r; rfl)).symm

/-- Composition follows from the section-generator normalization. -/
theorem unit_compose {S T B : TopCat} (f : S ⟶ T) (g : T ⟶ B) :
    constantDirectImageUnit R (f ≫ g) =
      constantDirectImageUnit R g ≫
        (TopCat.Sheaf.pushforward (ModuleCat R) g).map (constantDirectImageUnit R f) :=
  CodexAIGC.NormalizedConstantComposition.sheaf_comp R f g
    (constantDirectImageUnit R f) (constantDirectImageUnit R g)
    (constantDirectImageUnit R (f ≫ g))
    (Classical.choose_spec (exists_constantDirectImageUnit R f)).1
    (Classical.choose_spec (exists_constantDirectImageUnit R g)).1
    (Classical.choose_spec (exists_constantDirectImageUnit R (f ≫ g))).1

/-- Strict identity in natural Godement degrees. -/
theorem nat_identity (T : TopCat) :
    constantGodementPullbackNat R (𝟙 T) = 𝟙 (godementConstantNat R T) := by
  simp only [constantGodementPullbackNat, unit_identity,
    NativeGodement.DirectImageComparison.resolutionMap_id]
  exact (Category.comp_id _).trans
    ((NativeGodement.resolutionFunctor R T).map_id (constantSheaf R T))

/-- Strict composition in natural Godement degrees, from the already
proved naturality and composition of the actual spatial comparison. -/
theorem nat_compose {S T B : TopCat} (f : S ⟶ T) (g : T ⟶ B) :
    constantGodementPullbackNat R (f ≫ g) =
      constantGodementPullbackNat R g ≫
        ((TopCat.Sheaf.pushforward (ModuleCat R) g).mapHomologicalComplex (.up ℕ)).map
          (constantGodementPullbackNat R f) := by
  simp only [constantGodementPullbackNat, unit_compose, Functor.map_comp,
    NativeGodement.DirectImageComparison.resolutionMap_comp, Category.assoc]
  rw [NativeGodement.DirectImageComparison.resolutionMap_naturality_assoc]

/-- Identity after the original integer extension and identity direct image. -/
theorem integer_identity (T : TopCat) :
    constantGodementPullback R (𝟙 T) =
      (CodexAIGC.DirectImageIdentity.complexIso R T
        (extendNat (godementConstantNat R T))).inv := by
  have he :
      CodexAIGC.ExtendToFunctorMap.map
        (TopCat.Sheaf.pushforward (ModuleCat R) (𝟙 T))
        (godementConstantNat R T) ComplexShape.embeddingUpNat
          (constantGodementPullbackNat R (𝟙 T)) =
      𝟙 (extendNat (godementConstantNat R T)) := by
    rw [nat_identity]
    exact CodexAIGC.ExtendToFunctorMap.map_identity ComplexShape.embeddingUpNat
      (godementConstantNat R T)
  apply HomologicalComplex.hom_ext
  intro n
  change (CodexAIGC.ExtendToFunctorMap.map
      (TopCat.Sheaf.pushforward (ModuleCat R) (𝟙 T))
      (godementConstantNat R T) ComplexShape.embeddingUpNat
        (constantGodementPullbackNat R (𝟙 T))).f n ≫ 𝟙 _ = 𝟙 _
  rw [Category.comp_id]
  change _ = 𝟙 ((extendNat (godementConstantNat R T)).X n)
  exact HomologicalComplex.congr_hom he n

/-- Composition after extension uses the existing cross-functor formula. -/
theorem integer_compose {S T B : TopCat} (f : S ⟶ T) (g : T ⟶ B) :
    constantGodementPullback R (f ≫ g) =
      constantGodementPullback R g ≫
        directImageComplexMap R g (constantGodementPullback R f) ≫
          (CodexAIGC.DirectImageComposition.complexIso R f g
            (extendNat (godementConstantNat R S))).hom := by
  have he :
      CodexAIGC.ExtendToFunctorMap.map
        (TopCat.Sheaf.pushforward (ModuleCat R) (f ≫ g))
        (godementConstantNat R S) ComplexShape.embeddingUpNat
          (constantGodementPullbackNat R (f ≫ g)) =
      CodexAIGC.ExtendToFunctorMap.map (TopCat.Sheaf.pushforward (ModuleCat R) g)
        (godementConstantNat R T) ComplexShape.embeddingUpNat
          (constantGodementPullbackNat R g) ≫
        ((TopCat.Sheaf.pushforward (ModuleCat R) g).mapHomologicalComplex (.up ℤ)).map
          (CodexAIGC.ExtendToFunctorMap.map (TopCat.Sheaf.pushforward (ModuleCat R) f)
            (godementConstantNat R S) ComplexShape.embeddingUpNat
              (constantGodementPullbackNat R f)) := by
    rw [nat_compose]
    exact CodexAIGC.ExtendToFunctorMap.map_cross_comp ComplexShape.embeddingUpNat
      (TopCat.Sheaf.pushforward (ModuleCat R) f)
      (TopCat.Sheaf.pushforward (ModuleCat R) g)
      (godementConstantNat R S) (godementConstantNat R T) (godementConstantNat R B)
      (constantGodementPullbackNat R g) (constantGodementPullbackNat R f)
  apply HomologicalComplex.hom_ext
  intro n
  have hen := HomologicalComplex.congr_hom he n
  simp only [HomologicalComplex.comp_f, Functor.mapHomologicalComplex_map_f] at hen
  change
    (CodexAIGC.ExtendToFunctorMap.map
      (TopCat.Sheaf.pushforward (ModuleCat R) (f ≫ g))
      (godementConstantNat R S) ComplexShape.embeddingUpNat
        (constantGodementPullbackNat R (f ≫ g))).f n ≫ 𝟙 _ =
    ((CodexAIGC.ExtendToFunctorMap.map (TopCat.Sheaf.pushforward (ModuleCat R) g)
      (godementConstantNat R T) ComplexShape.embeddingUpNat
        (constantGodementPullbackNat R g)).f n ≫ 𝟙 _) ≫
      (TopCat.Sheaf.pushforward (ModuleCat R) g).map
        ((CodexAIGC.ExtendToFunctorMap.map (TopCat.Sheaf.pushforward (ModuleCat R) f)
          (godementConstantNat R S) ComplexShape.embeddingUpNat
            (constantGodementPullbackNat R f)).f n ≫ 𝟙 _) ≫ 𝟙 _
  simp only [Category.comp_id]
  exact hen

/-- Component formula for the actual ambient pullback. The original open
square has literally identical underlying continuous maps on both sides. -/
theorem ambient_component {U V : SmoothVariety}
    {C : GoodCompactification U} {E : GoodCompactification V}
    (P : CompactLogPairMap C E) (n : ℤ) :
    (ambientGodementPullback R P).f n =
      (TopCat.Sheaf.pushforward (ModuleCat R) C.divisor.analytic.inclusion).map
        ((constantGodementPullback R P.openMap).f n) := by
  change _ ≫ 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ = _
  simp only [Category.comp_id]
  rfl

/-- Identity on the actual ambient Godement complex. -/
theorem ambient_identity {U : SmoothVariety} (C : GoodCompactification U) :
    ambientGodementPullback R (CompactLogPairMap.identity C) =
      (CodexAIGC.DirectImageIdentity.complexIso R C.ambient.analytic.space
        (godementDirectImageConstant R C.divisor.analytic)).inv := by
  apply HomologicalComplex.hom_ext
  intro n
  rw [ambient_component]
  change (TopCat.Sheaf.pushforward (ModuleCat R) C.divisor.analytic.inclusion).map
    ((constantGodementPullback R (𝟙 (TopCat.of C.divisor.analytic.openComplement))).f n) = 𝟙 _
  rw [integer_identity]
  exact (TopCat.Sheaf.pushforward (ModuleCat R) C.divisor.analytic.inclusion).map_id _

/-- Composition on the actual ambient Godement complexes. -/
theorem ambient_compose {U V W : SmoothVariety}
    {C : GoodCompactification U} {E : GoodCompactification V}
    {K : GoodCompactification W}
    (P : CompactLogPairMap C E) (Q : CompactLogPairMap E K) :
    ambientGodementPullback R (CompactLogPairMap.compose P Q) =
      ambientGodementPullback R P ≫
        directImageComplexMap R P.map (ambientGodementPullback R Q) ≫
          (CodexAIGC.DirectImageComposition.complexIso R Q.map P.map
            (godementDirectImageConstant R K.divisor.analytic)).hom := by
  apply HomologicalComplex.hom_ext
  intro n
  have h := HomologicalComplex.congr_hom (integer_compose R Q.openMap P.openMap) n
  simp only [HomologicalComplex.comp_f,
    CodexAIGC.DirectImageComposition.complexIso_hom_f, Category.comp_id] at h
  have hm := congrArg
    (TopCat.Sheaf.pushforward (ModuleCat R) C.divisor.analytic.inclusion).map h
  simp only [Functor.map_comp] at hm
  simp only [HomologicalComplex.comp_f, ambient_component,
    CodexAIGC.DirectImageComposition.complexIso_hom_f, Category.comp_id]
  change (TopCat.Sheaf.pushforward (ModuleCat R) C.divisor.analytic.inclusion).map
      ((constantGodementPullback R (Q.openMap ≫ P.openMap)).f n) =
    (TopCat.Sheaf.pushforward (ModuleCat R) C.divisor.analytic.inclusion).map
      ((constantGodementPullback R P.openMap).f n) ≫
      (TopCat.Sheaf.pushforward (ModuleCat R) P.map).map
        ((ambientGodementPullback R Q).f n)
  rw [ambient_component]
  exact hm

end ConstantGodementCoherence

namespace GeometricLogFaces

variable {Y : TopCat} {L : SemiSimplicialLogPair Y} (G : GeometricLogFaces L)

/-- The specified coefficient coface over Y. Both the open-complement
map and the ambient map come from the same geometric face. -/
def coefficientFace (R : Type) [CommRing R]
    {q r : SemiSimplexCategory} (f : q ⟶ r) :
    (L.level q).pushforwardGodement R ⟶ (L.level r).pushforwardGodement R :=
  ((L.level q).godementDirectImageIso R).hom ≫
    directImageComplexMap R (L.level q).augmentation
      (ambientGodementPullback R (G.logFace f)) ≫
    (CodexAIGC.DirectImageComposition.complexIso R (G.logFace f).map
      (L.level q).augmentation
        (godementDirectImageConstant R (L.level r).compactification.divisor.analytic)).hom ≫
    eqToHom (congrArg
      (fun a => directImageComplex R a
        (godementDirectImageConstant R (L.level r).compactification.divisor.analytic))
      (G.logFace_augmentation f)) ≫
    ((L.level r).godementDirectImageIso R).inv

/-- Push the specified ambient identity to the actual augmentation base. -/
theorem pushedGodementPullback_identity (R : Type) [CommRing R]
    (q : SemiSimplexCategory) :
    AugmentedLogPullback.push R (G.logFace (𝟙 q)).map
      (L.level q).augmentation (L.level q).augmentation
      (G.logFace_augmentation (𝟙 q))
      (ambientGodementPullback R (G.logFace (𝟙 q))) = 𝟙 _ := by
  have aux (P : CompactLogPairMap (L.level q).compactification
      (L.level q).compactification)
      (hP : P = CompactLogPairMap.identity (L.level q).compactification)
      (ha : P.map ≫ (L.level q).augmentation = (L.level q).augmentation) :
      AugmentedLogPullback.push R P.map
        (L.level q).augmentation (L.level q).augmentation ha
        (ambientGodementPullback R P) = 𝟙 _ := by
    subst P
    rw [ConstantGodementCoherence.ambient_identity]
    exact AugmentedLogPullback.push_identity R (L.level q).augmentation
      (godementDirectImageConstant R (L.level q).compactification.divisor.analytic) ha
  exact aux (G.logFace (𝟙 q)) (G.logFace_identity q) (G.logFace_augmentation (𝟙 q))

/-- Push the specified ambient composite using the original augmentation
equations; no faithfulness of direct image is assumed. -/
theorem pushedGodementPullback_compose (R : Type) [CommRing R]
    {q r s : SemiSimplexCategory} (f : q ⟶ r) (g : r ⟶ s) :
    AugmentedLogPullback.push R (G.logFace (f ≫ g)).map
      (L.level q).augmentation (L.level s).augmentation
      (G.logFace_augmentation (f ≫ g))
      (ambientGodementPullback R (G.logFace (f ≫ g))) =
    AugmentedLogPullback.push R (G.logFace f).map
      (L.level q).augmentation (L.level r).augmentation
      (G.logFace_augmentation f) (ambientGodementPullback R (G.logFace f)) ≫
    AugmentedLogPullback.push R (G.logFace g).map
      (L.level r).augmentation (L.level s).augmentation
      (G.logFace_augmentation g) (ambientGodementPullback R (G.logFace g)) := by
  have aux (P : CompactLogPairMap (L.level q).compactification
      (L.level s).compactification)
      (hP : P = CompactLogPairMap.compose (G.logFace f) (G.logFace g))
      (ha : P.map ≫ (L.level q).augmentation = (L.level s).augmentation) :
      AugmentedLogPullback.push R P.map
        (L.level q).augmentation (L.level s).augmentation ha
        (ambientGodementPullback R P) =
      AugmentedLogPullback.push R (G.logFace f).map
        (L.level q).augmentation (L.level r).augmentation
        (G.logFace_augmentation f) (ambientGodementPullback R (G.logFace f)) ≫
      AugmentedLogPullback.push R (G.logFace g).map
        (L.level r).augmentation (L.level s).augmentation
        (G.logFace_augmentation g) (ambientGodementPullback R (G.logFace g)) := by
    subst P
    rw [ConstantGodementCoherence.ambient_compose]
    exact AugmentedLogPullback.push_compose R (G.logFace f).map (G.logFace g).map
      (L.level q).augmentation (L.level r).augmentation (L.level s).augmentation
      (G.logFace_augmentation f) (G.logFace_augmentation g) ha
      (ambientGodementPullback R (G.logFace f)) (ambientGodementPullback R (G.logFace g))
  exact aux (G.logFace (f ≫ g)) (G.logFace_compose f g)
    (G.logFace_augmentation (f ≫ g))

/-- Factoring the unchanged original definition only reassociates its
actual composition and transport maps. -/
private theorem coefficientFace_push_formula (R : Type) [CommRing R]
    {q r : SemiSimplexCategory} (f : q ⟶ r) :
    G.coefficientFace R f =
      ((L.level q).godementDirectImageIso R).hom ≫
        AugmentedLogPullback.push R (G.logFace f).map
          (L.level q).augmentation (L.level r).augmentation
          (G.logFace_augmentation f) (ambientGodementPullback R (G.logFace f)) ≫
        ((L.level r).godementDirectImageIso R).inv := by
  simp only [coefficientFace, AugmentedLogPullback.push, Category.assoc]

/-- The original coefficient face of an identity is the identity. -/
theorem coefficientFace_id_proved (R : Type) [CommRing R]
    (q : SemiSimplexCategory) : G.coefficientFace R (𝟙 q) = 𝟙 _ := by
  rw [coefficientFace_push_formula G, G.pushedGodementPullback_identity]
  simp only [Category.id_comp, Iso.hom_inv_id]

/-- The original coefficient faces compose strictly. -/
theorem coefficientFace_comp_proved (R : Type) [CommRing R]
    {q r s : SemiSimplexCategory} (f : q ⟶ r) (g : r ⟶ s) :
    G.coefficientFace R (f ≫ g) = G.coefficientFace R f ≫ G.coefficientFace R g := by
  simp only [coefficientFace_push_formula G, G.pushedGodementPullback_compose,
    Category.assoc, Iso.inv_hom_id_assoc]

/-- Strict identity law for the actual Godement comparison,
normalized constant map, and canonical direct-image identifications. -/
@[simp] theorem coefficientFace_id (R : Type) [CommRing R]
    (q : SemiSimplexCategory) : G.coefficientFace R (𝟙 q) = 𝟙 _ := by
  exact G.coefficientFace_id_proved R q

/-- Strict composition law for the specified cofaces. This is
a conclusion about the fixed maps, not functoriality supplied by a caller. -/
theorem coefficientFace_comp (R : Type) [CommRing R]
    {q r s : SemiSimplexCategory} (f : q ⟶ r) (g : r ⟶ s) :
    G.coefficientFace R (f ≫ g) = G.coefficientFace R f ≫ G.coefficientFace R g := by
  exact G.coefficientFace_comp_proved R f g

/-- The actual generic-coefficient cochain diagram on the existing
level complexes; IntegerCoefficients and RationalCoefficients specialize it. -/
def coefficientCochains (R : Type) [CommRing R] :
    SemiSimplexCategory ⥤ CochainComplex (ModuleSheaf R Y) ℤ where
  obj q := (L.level q).pushforwardGodement R
  map f := G.coefficientFace R f
  map_id q := G.coefficientFace_id R q
  map_comp f g := G.coefficientFace_comp R f g

@[simp] theorem coefficientCochains_obj (R : Type) [CommRing R]
    (q : SemiSimplexCategory) :
    (G.coefficientCochains R).obj q = (L.level q).pushforwardGodement R := rfl

@[simp] theorem coefficientCochains_map (R : Type) [CommRing R]
    {q r : SemiSimplexCategory} (f : q ⟶ r) :
    (G.coefficientCochains R).map f = G.coefficientFace R f := rfl

def rationalTermIso (q : SemiSimplexCategory) :
    (G.coefficientCochains RationalCoefficients).obj q ≅ (L.level q).pushforwardRational :=
  (L.level q).rationalGodementIso

def sourceTermIso (q : SemiSimplexCategory) :
    (G.coefficientCochains IntegerCoefficients).obj q ≅
      ((TopCat.Sheaf.pushforward (ModuleCat IntegerCoefficients) (L.level q).augmentation).mapHomologicalComplex
        (.up ℤ)).obj (L.level q).hodgeComplex.source.obj :=
  (L.level q).sourceGodementIso

end GeometricLogFaces
end CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec03

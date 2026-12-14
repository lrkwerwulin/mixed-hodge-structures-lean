import CodexAIGCPuncturedChainPullback20261130
import CodexAIGCLogPullbackCoherence20261130

/-!
# Identity and composition for the constructed punctured pullback

The formulas are established from actual derivatives at the section
level and then propagated through sheafification and zero extension.
They make the constructed maps usable for geometric cofaces without
adding a coface-law field to the data.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 900000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch04
open NativeModuleSheaves NativeSheafCoefficients
namespace PuncturedPullback

theorem sectionMap_identity {U : SmoothVariety} (C : GoodCompactification U)
    (O : Opens C.ambient.analytic.space) (p : ℕ) :
    sectionMap (CompactLogPairMap.identity C) O p = LinearMap.id := by
  apply unique (CompactLogPairMap.identity C) O p _ _
    (sectionMap_law (CompactLogPairMap.identity C) O p)
  intro a e g y hyO hyD he hg v
  apply a.property.1.2 e g y ?_ he hg v
  rw [(O.isOpen.inter C.divisor.analytic.openComplement.isOpen).interior_eq]
  exact ⟨hyO, hyD⟩

theorem sectionMap_compose {U V W : SmoothVariety}
    {C : GoodCompactification U} {E : GoodCompactification V}
    {K : GoodCompactification W}
    (P : CompactLogPairMap C E) (Q : CompactLogPairMap E K)
    (O : Opens C.ambient.analytic.space) (p : ℕ) :
    sectionMap (CompactLogPairMap.compose P Q) O p =
      (sectionMap Q (Opens.comap P.map.hom O) p).comp (sectionMap P O p) := by
  apply unique (CompactLogPairMap.compose P Q) O p _ _
    (sectionMap_law (CompactLogPairMap.compose P Q) O p)
  intro a e g y hyO hyD he hg v
  obtain ⟨h, hhAtlas, hh⟩ := E.ambient.analytic.covers (Q.map y)
  let h' : Chart E.ambient.analytic := ⟨h, hhAtlas⟩
  have hyE : Q.map y ∈ E.divisor.analytic.openComplement := map_mem_openComplement Q hyD
  have hQ := sectionMap_law Q (Opens.comap P.map.hom O) p
    (sectionMap P O p a) e h' y hyO hyD he hh v
  have hP := sectionMap_law P O p a h' g (Q.map y) hyO hyE hh hg
    (fun j => fderiv ℂ (fun z => h'.val (Q.map (e.val.symm z))) (e.val y) (v j))
  change (sectionMap Q (Opens.comap P.map.hom O) p (sectionMap P O p a)).val
    e (e.val y) v = _
  rw [hQ, hP]
  change a.val g (g.val (P.map (Q.map y)))
      (fun j => fderiv ℂ (fun z => g.val (P.map (h'.val.symm z))) (h'.val (Q.map y))
        (fderiv ℂ (fun z => h'.val (Q.map (e.val.symm z))) (e.val y) (v j))) =
    a.val g (g.val (P.map (Q.map y)))
      (fun j => fderiv ℂ (fun z => g.val (P.map (Q.map (e.val.symm z)))) (e.val y) (v j))
  apply congrArg (fun w : Fin p → Coordinates C.ambient.analytic =>
    a.val g (g.val (P.map (Q.map y))) w)
  funext j
  exact congrArg (fun d : Coordinates K.ambient.analytic →L[ℂ]
      Coordinates C.ambient.analytic => d (v j))
    (LogPullbackCoherence.coordinate_derivative_comp P Q e h' g y he hh hg).symm

theorem sheafMap_identity {U : SmoothVariety} (C : GoodCompactification U) (p : ℕ) :
    sheafMap (CompactLogPairMap.identity C) p = 𝟙 _ := by
  apply sheafification_hom_ext C.ambient.analytic.space
    (puncturedFormPresheaf C.divisor.analytic p)
  intro O a
  change (((sheafMap (CompactLogPairMap.identity C) p).hom.app (op O)).hom)
    (((sectionUnit C.divisor.analytic p).app (op O)).hom a) =
      (((sectionUnit C.divisor.analytic p).app (op O)).hom a)
  rw [sheafMap_apply, sectionMap_identity] <;> rfl

theorem sheafMap_compose {U V W : SmoothVariety}
    {C : GoodCompactification U} {E : GoodCompactification V}
    {K : GoodCompactification W}
    (P : CompactLogPairMap C E) (Q : CompactLogPairMap E K) (p : ℕ) :
    sheafMap (CompactLogPairMap.compose P Q) p =
      sheafMap P p ≫ (TopCat.Sheaf.pushforward (ModuleCat ℂ) P.map).map (sheafMap Q p) := by
  apply sheafification_hom_ext C.ambient.analytic.space
    (puncturedFormPresheaf C.divisor.analytic p)
  intro O a
  change (((sheafMap (CompactLogPairMap.compose P Q) p).hom.app (op O)).hom)
      (((sectionUnit C.divisor.analytic p).app (op O)).hom a) =
    (((sheafMap Q p).hom.app (op (Opens.comap P.map.hom O))).hom)
      ((((sheafMap P p).hom.app (op O)).hom)
        (((sectionUnit C.divisor.analytic p).app (op O)).hom a))
  rw [sheafMap_apply (CompactLogPairMap.compose P Q) O p a,
    sheafMap_apply P O p a,
    sheafMap_apply Q (Opens.comap P.map.hom O) p (sectionMap P O p a),
    sectionMap_compose P Q O p] <;> rfl

theorem integerMap_identity_component {U : SmoothVariety}
    (C : GoodCompactification U) (p : ℕ) :
    (integerMap (CompactLogPairMap.identity C)).f (p : ℤ) = 𝟙 _ := by
  apply (cancel_mono (termIso C.divisor.analytic p).hom).1
  change (integerMap (CompactLogPairMap.identity C)).f (p : ℤ) ≫
      (TopCat.Sheaf.pushforward (ModuleCat ℂ) (CompactLogPairMap.identity C).map).map
        (termIso C.divisor.analytic p).hom = 𝟙 _ ≫ (termIso C.divisor.analytic p).hom
  rw [integerMap_component, sheafMap_identity]
  simp only [Category.id_comp, Category.comp_id]

theorem integerMap_identity {U : SmoothVariety} (C : GoodCompactification U) :
    integerMap (CompactLogPairMap.identity C) =
      (CodexAIGC.DirectImageIdentity.complexIso ℂ C.ambient.analytic.space
        (extendNat (puncturedDeRhamNat C.divisor.analytic))).inv := by
  apply HomologicalComplex.hom_ext
  intro n
  cases n with
  | ofNat p =>
    change (integerMap (CompactLogPairMap.identity C)).f (p : ℤ) = 𝟙 _
    exact integerMap_identity_component C p
  | negSucc n =>
    have hzero : IsZero ((extendNat (puncturedDeRhamNat C.divisor.analytic)).X
        (Int.negSucc n)) :=
      (puncturedDeRhamNat C.divisor.analytic).isZero_extend_X
        ComplexShape.embeddingUpNat (Int.negSucc n) (fun p hp => by
          change (p : ℤ) = Int.negSucc n at hp
          omega)
    exact hzero.eq_of_src _ _

theorem integerMap_compose_component {U V W : SmoothVariety}
    {C : GoodCompactification U} {E : GoodCompactification V}
    {K : GoodCompactification W}
    (P : CompactLogPairMap C E) (Q : CompactLogPairMap E K) (p : ℕ) :
    (integerMap (CompactLogPairMap.compose P Q)).f (p : ℤ) =
      (integerMap P).f (p : ℤ) ≫
        (TopCat.Sheaf.pushforward (ModuleCat ℂ) P.map).map ((integerMap Q).f (p : ℤ)) := by
  let F := TopCat.Sheaf.pushforward (ModuleCat ℂ) P.map
  let G := TopCat.Sheaf.pushforward (ModuleCat ℂ) Q.map
  apply (cancel_mono (F.map (G.map (termIso K.divisor.analytic p).hom))).1
  change (integerMap (CompactLogPairMap.compose P Q)).f (p : ℤ) ≫
      (TopCat.Sheaf.pushforward (ModuleCat ℂ) (CompactLogPairMap.compose P Q).map).map
        (termIso K.divisor.analytic p).hom =
    ((integerMap P).f (p : ℤ) ≫ F.map ((integerMap Q).f (p : ℤ))) ≫
      F.map (G.map (termIso K.divisor.analytic p).hom)
  rw [integerMap_component]
  simp only [Category.assoc]
  rw [← F.map_comp, integerMap_component Q p, F.map_comp]
  rw [← Category.assoc, integerMap_component P p, sheafMap_compose P Q p]
  simp only [F, Category.assoc]

theorem integerMap_compose {U V W : SmoothVariety}
    {C : GoodCompactification U} {E : GoodCompactification V}
    {K : GoodCompactification W}
    (P : CompactLogPairMap C E) (Q : CompactLogPairMap E K) :
    integerMap (CompactLogPairMap.compose P Q) =
      integerMap P ≫ directImageComplexMap ℂ P.map (integerMap Q) ≫
        (CodexAIGC.DirectImageComposition.complexIso ℂ Q.map P.map
          (extendNat (puncturedDeRhamNat K.divisor.analytic))).hom := by
  apply HomologicalComplex.hom_ext
  intro n
  cases n with
  | ofNat p =>
    change (integerMap (CompactLogPairMap.compose P Q)).f (p : ℤ) =
      (integerMap P).f (p : ℤ) ≫
        (TopCat.Sheaf.pushforward (ModuleCat ℂ) P.map).map ((integerMap Q).f (p : ℤ)) ≫ 𝟙 _
    exact (integerMap_compose_component P Q p).trans
      (congrArg (fun t => (integerMap P).f (p : ℤ) ≫ t)
        (Category.comp_id ((TopCat.Sheaf.pushforward (ModuleCat ℂ) P.map).map
          ((integerMap Q).f (p : ℤ)))).symm)
  | negSucc n =>
    have hzero : IsZero ((extendNat (puncturedDeRhamNat C.divisor.analytic)).X
        (Int.negSucc n)) :=
      (puncturedDeRhamNat C.divisor.analytic).isZero_extend_X
        ComplexShape.embeddingUpNat (Int.negSucc n) (fun p hp => by
          change (p : ℤ) = Int.negSucc n at hp
          omega)
    exact hzero.eq_of_src _ _

end PuncturedPullback
end CodexAIGC.MixedHodge.PetersSteenbrink.Ch04

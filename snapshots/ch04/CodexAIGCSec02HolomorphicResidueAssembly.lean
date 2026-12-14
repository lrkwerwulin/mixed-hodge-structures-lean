import CodexAIGCSec02ResidueCore
import CodexAIGCHolomorphicStratumGluing
import CodexAIGCModuleSheafProductDecomposition
import CodexAIGCResidueDegreewiseProduct

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
attribute [local instance] Classical.propDecidable
namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch04
open NativeModuleSheaves NativeSheafFilteredComplexData

private def residueSummandTermIso {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) (m q : ℕ) (I : IntersectionIndex D m) :
    (ordinaryResidueTarget D I.val).X ((m+q : ℕ) : ℤ) ≅
      (TopCat.Sheaf.pushforward (ModuleCat ℂ) (intersectionModel D I.val).map).obj
        (holomorphicFormSheaf (intersectionModel D I.val).analytic q) := by
  rcases I with ⟨I, hI⟩
  subst m
  exact ordinaryResidueTargetTermIso D I q

private theorem residueSummand_sections {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) (m q : ℕ) (I : IntersectionIndex D m)
    (V : Opens X.space) (a : HolomorphicForm (multipleIntersectionModel D m).analytic
      (Opens.comap (multipleIntersectionModel D m).map.hom V) q) :
    (((residueSumTermIso D m q).inv ≫ (ordinarySummandRestriction D m I).f ((m+q : ℕ) : ℤ) ≫
      (residueSummandTermIso D m q I).hom).hom.app (op V)).hom
      (((holomorphicSectionUnit (multipleIntersectionModel D m).analytic q).app
        (op (Opens.comap (multipleIntersectionModel D m).map.hom V))).hom a) =
    (((holomorphicSectionUnit (intersectionModel D I.val).analytic q).app
      (op (stratumOpen D I.val V))).hom
      (cast (congrArg (fun W : Opens (intersectionModel D I.val).analytic.space =>
          HolomorphicForm (intersectionModel D I.val).analytic W q)
          (stratumCoproductOpen_eq D m I V))
        (CodexAIGC.HolomorphicPullbackForms.linear (stratumCoproductInclusion D m I)
          (stratumCoproductInclusion_holomorphic D m I)
          (Opens.comap (multipleIntersectionModel D m).map.hom V) q a))) := by
  rcases I with ⟨I, hI⟩
  subst m
  let J : IntersectionIndex D I.card := ⟨I, rfl⟩
  have law := (Classical.choose_spec (exists_ordinarySummandRestriction D I.card J)).1
  have ha := law q V a
  have hm : holomorphicPullbackSections (intersectionModel D I).analytic
      (multipleIntersectionModel D I.card).analytic (stratumCoproductInclusion D I.card J)
      (stratumCoproductInclusion_holomorphic D I.card J)
      (Opens.comap (multipleIntersectionModel D I.card).map.hom V) q =
      CodexAIGC.HolomorphicPullbackForms.linear (stratumCoproductInclusion D I.card J)
        (stratumCoproductInclusion_holomorphic D I.card J)
        (Opens.comap (multipleIntersectionModel D I.card).map.hom V) q := by
    exact ((Classical.choose_spec (exists_holomorphicPullbackSections _ _
      (stratumCoproductInclusion D I.card J) (stratumCoproductInclusion_holomorphic D I.card J) _ q)).2 _
      (CodexAIGC.HolomorphicPullbackForms.linear_law _ _ _ _)).symm
  simp only [hm, J, residueSummandTermIso, eq_mp_eq_cast, cast_eq, id_eq] at ha ⊢
  convert ha using 2 <;> rfl

theorem residueSummand_product {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) (m : ℕ) (n : ℤ) :
    IsIso (Pi.lift (fun I : IntersectionIndex D m => (ordinarySummandRestriction D m I).f n)) := by
  apply CodexAIGC.ModuleSheafProductDecomposition.isIso_pi_lift ℂ
  intro V
  by_cases hn : (m : ℤ) ≤ n
  · obtain ⟨q, hq⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hn)
    have he : n = ((m+q : ℕ) : ℤ) := by omega
    subst n
    let B := (multipleIntersectionModel D m).analytic
    let A (I : IntersectionIndex D m) := (intersectionModel D I.val).analytic
    let U := Opens.comap (multipleIntersectionModel D m).map.hom V
    let e := residueSumTermIso D m q
    let eI := residueSummandTermIso D m q
    let φ (I : IntersectionIndex D m) :=
      CodexAIGC.HolomorphicPullbackForms.linear (stratumCoproductInclusion D m I)
        (stratumCoproductInclusion_holomorphic D m I) U q
    letI : IsIso (holomorphicSectionUnit B q) := CodexAIGC.HolomorphicPushPull.unit_isIso B q
    let s : HolomorphicForm B U q → ((residueSumTarget D m).X ((m+q : ℕ) : ℤ)).obj.obj (op V) :=
      fun a => e.inv.hom.app (op V) ((holomorphicSectionUnit B q).app (op U) a)
    have hs : Function.Bijective s := (ConcreteCategory.bijective_of_isIso
      (e.inv.hom.app (op V))).comp (ConcreteCategory.bijective_of_isIso
        ((holomorphicSectionUnit B q).app (op U)))
    let t (I : IntersectionIndex D m)
        (a : HolomorphicForm (A I) (Opens.comap (stratumCoproductInclusion D m I).hom U) q) :
        ((ordinaryResidueTarget D I.val).X ((m+q : ℕ) : ℤ)).obj.obj (op V) :=
      (eI I).inv.hom.app (op V) ((holomorphicSectionUnit (A I) q).app (op (stratumOpen D I.val V))
        (cast (congrArg (fun W : Opens (A I).space => HolomorphicForm (A I) W q)
          (stratumCoproductOpen_eq D m I V)) a))
    have ht (I : IntersectionIndex D m) : Function.Bijective (t I) := by
      letI : IsIso (holomorphicSectionUnit (A I) q) := CodexAIGC.HolomorphicPushPull.unit_isIso (A I) q
      exact (ConcreteCategory.bijective_of_isIso ((eI I).inv.hom.app (op V))).comp
        ((ConcreteCategory.bijective_of_isIso
          ((holomorphicSectionUnit (A I) q).app (op (stratumOpen D I.val V)))).comp
            (Equiv.cast _).bijective)
    apply (hs.of_comp_iff _).mp
    convert (Function.Bijective.piMap ht).comp
      (CodexAIGC.HolomorphicStratumGluing.branchwise_bijective D m q U) using 1
    funext a I
    apply (ConcreteCategory.bijective_of_isIso ((eI I).hom.hom.app (op V))).1
    change ((eI I).hom.hom.app (op V))
      (((ordinarySummandRestriction D m I).f ((m+q : ℕ) : ℤ)).hom.app (op V) (s a)) =
      ((eI I).hom.hom.app (op V)) (t I (φ I a))
    have hcancel (b : ((TopCat.Sheaf.pushforward (ModuleCat ℂ) (intersectionModel D I.val).map).obj
      (holomorphicFormSheaf (A I) q)).obj.obj (op V)) :
        ((eI I).hom.hom.app (op V)) ((eI I).inv.hom.app (op V) b) = b :=
      ConcreteCategory.congr_hom (congrArg (fun f => f.hom.app (op V)) (eI I).inv_hom_id) b
    dsimp only [s, t]
    rw [hcancel]
    exact residueSummand_sections D m q I V a
  · have hz (Y : AnalyticManifold) (g : Y.space ⟶ X.space) (j : ℕ) (hj : (j : ℤ) = m) :
        IsZero (((CochainComplex.shiftFunctor (ModuleSheaf ℂ X.space) (-(j : ℤ))).obj
          (directImageComplex ℂ g (holomorphicDeRham Y))).X n) := by
      apply (CodexAIGC.HolomorphicPullbackComplex.push g).map_isZero
      exact (holomorphicDeRhamNat Y).isZero_extend_X ComplexShape.embeddingUpNat _ (by
        intro p hp
        change (p : ℤ) = n + -(j : ℤ) at hp
        have hp' := Int.natCast_nonneg p
        omega)
    have hs := hz (multipleIntersectionModel D m).analytic (multipleIntersectionModel D m).map m rfl
    have ht (I : IntersectionIndex D m) :=
      hz (intersectionModel D I.val).analytic (intersectionModel D I.val).map I.val.card
        (congrArg Int.ofNat I.property)
    let E := TopCat.Sheaf.forget (ModuleCat ℂ) X.space ⋙
      (evaluation (Opens X.space)ᵒᵖ (ModuleCat ℂ)).obj (op V)
    letI : E.PreservesZeroMorphisms := ⟨by intro Y Z; rfl⟩
    have hs' : Subsingleton (((residueSumTarget D m).X n).obj.obj (op V)) :=
      ModuleCat.isZero_iff_subsingleton.1 (E.map_isZero hs)
    have ht' (I : IntersectionIndex D m) :
        Subsingleton (((ordinaryResidueTarget D I.val).X n).obj.obj (op V)) :=
      ModuleCat.isZero_iff_subsingleton.1 (E.map_isZero (ht I))
    exact ⟨fun x y _ => hs'.elim x y, fun a => ⟨0, funext fun I => (ht' I).elim _ (a I)⟩⟩

theorem residueCoproduct_lift {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) (m : ℕ)
    (branch : ∀ I : IntersectionIndex D m,
      (logWeightSubcomplex D m : Complex ℂ X.space) ⟶ ordinaryResidueTarget D I.val) :
    ∃! r : (logWeightSubcomplex D m : Complex ℂ X.space) ⟶ residueSumTarget D m,
      ∀ I : IntersectionIndex D m, r ≫ ordinarySummandRestriction D m I = branch I :=
  CodexAIGC.ResidueDegreewiseProduct.existsUnique_lift
    (fun I : IntersectionIndex D m => ordinarySummandRestriction D m I)
    (residueSummand_product D m) branch

/-- The projections to the actual ordered strata jointly detect maps into
the shifted residue sum. -/
theorem residueSummand_hom_ext {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) (m : ℕ) {K : Complex ℂ X.space}
    {f g : K ⟶ residueSumTarget D m}
    (h : ∀ I : IntersectionIndex D m,
      f ≫ ordinarySummandRestriction D m I = g ≫ ordinarySummandRestriction D m I) : f = g :=
  (CodexAIGC.ResidueDegreewiseProduct.isLimit
    (fun I : IntersectionIndex D m => ordinarySummandRestriction D m I)
    (residueSummand_product D m)).hom_ext (fun I => h I.as)

end CodexAIGC.MixedHodge.PetersSteenbrink.Ch04

#print axioms CodexAIGC.MixedHodge.PetersSteenbrink.Ch04.residueCoproduct_lift

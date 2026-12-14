import CodexAIGCSec02ResidueFoundation
import CodexAIGCSec02RestrictedResidueProof
import CodexAIGCSec02RestrictedResidueEpi
import CodexAIGCSec02ResidueLocalLift

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
attribute [local instance] Classical.propDecidable
namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch04
open NativeModuleSheaves NativeSheafFilteredComplexData

theorem exists_restrictedResidue {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) (I : Finset (Fin D.count)) :
    ∃! r : (logWeightSubcomplex D I.card : Complex ℂ X.space) ⟶ ordinaryResidueTarget D I,
      r ≫ ordinaryResidueInclusion D I =
        (logWeightSubcomplex D I.card).arrow ≫ residueMap D I :=
  Sec02RestrictedResidueProof.existsUnique D I (residueMap D I) (residueMap_local_formula D I)

def restrictedResidue {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)
    (I : Finset (Fin D.count)) :=
  Classical.choose (exists_restrictedResidue D I)

/-- The map in Lemma 4.6 is the factorization of the corrected
Definition 4.5 map through holomorphic forms on the stratum. -/
theorem restrictedResidue_factors {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) (I : Finset (Fin D.count)) :
    restrictedResidue D I ≫ ordinaryResidueInclusion D I =
      (logWeightSubcomplex D I.card).arrow ≫ residueMap D I :=
  (Classical.choose_spec (exists_restrictedResidue D I)).1

theorem lemma_4_6_surjective {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) (I : Finset (Fin D.count)) :
    Epi (restrictedResidue D I) :=
  Sec02RestrictedResidueEpi.epi_of_local_lifts D I (residueMap D I)
    (residueMap_local_formula D I) (restrictedResidue D I) (restrictedResidue_factors D I)
    (fun _ _ b x hx => Sec02ResidueLocalLift.exists_near_ambient b x hx)

def residueSumTarget {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X) (m : ℕ) :
    Complex ℂ X.space :=
  (CochainComplex.shiftFunctor (ModuleSheaf ℂ X.space) (-(m : ℤ))).obj
    (directImageComplex ℂ (multipleIntersectionModel D m).map
      (holomorphicDeRham (multipleIntersectionModel D m).analytic))

/-- Component assembly uses the coproduct topology on D(m); its identification
is fixed by the actual inclusions of the disjoint summands. -/
def stratumCoproductInclusion {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) (m : ℕ) (I : IntersectionIndex D m) :
    (intersectionModel D I.val).analytic.space ⟶ (multipleIntersectionModel D m).analytic.space :=
  TopCat.ofHom ⟨fun x => (multipleIntersectionModel D m).underlying.symm
    ⟨I, (intersectionModel D I.val).underlying x⟩, by
      exact (multipleIntersectionModel D m).underlying.symm.continuous.comp
        (continuous_sigmaMk.comp (intersectionModel D I.val).underlying.continuous)⟩

def HolomorphicPullbackLaw (X Y : AnalyticManifold) (f : X.space ⟶ Y.space)
    (V : Opens Y.space) (p : ℕ)
    (L : HolomorphicForm Y V p →ₗ[ℂ]
      HolomorphicForm X (Opens.comap f.hom V) p) : Prop :=
  ∀ a (e : Chart X) (g : Chart Y) (x : X.space),
    f x ∈ V → x ∈ e.val.source → f x ∈ g.val.source →
    ∀ v : Fin p → Coordinates X,
      (L a).val e (e.val x) v =
        a.val g (g.val (f x))
          (fun j => fderiv ℂ (fun z => g.val (f (e.val.symm z))) (e.val x) (v j))

theorem exists_holomorphicPullbackSections (X Y : AnalyticManifold)
    (f : X.space ⟶ Y.space) (hf : IsHolomorphicMap X Y f)
    (V : Opens Y.space) (p : ℕ) :
    ∃! L : HolomorphicForm Y V p →ₗ[ℂ]
      HolomorphicForm X (Opens.comap f.hom V) p,
      HolomorphicPullbackLaw X Y f V p L := by
  exact CodexAIGC.HolomorphicPullbackForms.exists_map f hf V p

def holomorphicPullbackSections (X Y : AnalyticManifold)
    (f : X.space ⟶ Y.space) (hf : IsHolomorphicMap X Y f)
    (V : Opens Y.space) (p : ℕ) :=
  Classical.choose (exists_holomorphicPullbackSections X Y f hf V p)

def residueSumTermIso {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) (m q : ℕ) :
    (residueSumTarget D m).X ((m+q : ℕ) : ℤ) ≅
      (TopCat.Sheaf.pushforward (ModuleCat ℂ) (multipleIntersectionModel D m).map).obj
        (holomorphicFormSheaf (multipleIntersectionModel D m).analytic q) :=
  (CochainComplex.shiftFunctorObjXIso
    (directImageComplex ℂ (multipleIntersectionModel D m).map
      (holomorphicDeRham (multipleIntersectionModel D m).analytic))
    (-(m : ℤ)) ((m+q : ℕ) : ℤ) (q : ℤ) (by omega)) ≪≫
  (TopCat.Sheaf.pushforward (ModuleCat ℂ) (multipleIntersectionModel D m).map).mapIso
    ((holomorphicDeRhamNat (multipleIntersectionModel D m).analytic).extendXIso
      ComplexShape.embeddingUpNat rfl)

theorem stratumCoproductInclusion_holomorphic {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) (m : ℕ) (I : IntersectionIndex D m) :
    IsHolomorphicMap (intersectionModel D I.val).analytic
      (multipleIntersectionModel D m).analytic (stratumCoproductInclusion D m I) := by
  let A := intersectionModel D I.val
  let B := multipleIntersectionModel D m
  let ambient := SNCIntersectionCoproduct.map D m
  let h := B.underlying
  let u : A.analytic.space ⟶ SNCIntersectionCoproduct.Space D m :=
    TopCat.ofHom ⟨fun y => ⟨I,A.underlying y⟩,
      continuous_sigmaMk.comp A.underlying.continuous⟩
  have hfu : ∀ y, A.map y = ambient (u y) := fun _ => rfl
  have hu : AnalyticImmersionCoordinates.Holomorphic (B := A.analytic)
      (X := SNCIntersectionCoproduct.manifold D m) u :=
    AnalyticImmersionFactor.all_charts ambient A.map u hfu A.holomorphicImmersion.1
      (SNCIntersectionCoproduct.patch D m) (SNCIntersectionCoproduct.covers D m)
  let v : (SNCIntersectionCoproduct.manifold D m).space ⟶ B.analytic.space :=
    TopCat.ofHom ⟨h.symm,h.symm.continuous⟩
  have hfv : ∀ y, B.map y = ambient (h y) := fun _ => rfl
  have hv : AnalyticImmersionCoordinates.Holomorphic (B := SNCIntersectionCoproduct.manifold D m)
      (X := B.analytic) v :=
    ImmersionAtlasEquivalence.inverse ambient B.map h hfv B.holomorphicImmersion.1
      (SNCIntersectionCoproduct.patch D m) (SNCIntersectionCoproduct.covers D m)
      B.dimension_eq B.holomorphicImmersion.2
  exact ChartHolomorphicComposition.comp A.analytic (SNCIntersectionCoproduct.manifold D m)
    B.analytic u v hu hv


/-- The ordinary summand restriction is characterized by actual pullback on forms.
Both native sheafifications and the shift term isomorphisms occur in the law. -/
theorem stratumCoproductOpen_eq {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) (m : ℕ) (I : IntersectionIndex D m)
    (V : Opens X.space) :
    Opens.comap (stratumCoproductInclusion D m I).hom
      (Opens.comap (multipleIntersectionModel D m).map.hom V) =
        stratumOpen D I.val V := by
  ext x
  change ((multipleIntersectionModel D m).underlying
    ((multipleIntersectionModel D m).underlying.symm
      ⟨I,(intersectionModel D I.val).underlying x⟩)).2.val ∈ V ↔
        ((intersectionModel D I.val).underlying x).val ∈ V
  rw [Homeomorph.apply_symm_apply]

def SummandRestrictionLaw {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) (m : ℕ) (I : IntersectionIndex D m)
    (r : residueSumTarget D m ⟶ ordinaryResidueTarget D I.val) : Prop :=
  ∀ (q : ℕ) (V : Opens X.space)
    (a : HolomorphicForm (multipleIntersectionModel D m).analytic
      (Opens.comap (multipleIntersectionModel D m).map.hom V) q),
    let b := holomorphicPullbackSections (intersectionModel D I.val).analytic
      (multipleIntersectionModel D m).analytic (stratumCoproductInclusion D m I)
      (stratumCoproductInclusion_holomorphic D m I)
      (Opens.comap (multipleIntersectionModel D m).map.hom V) q a
    ((((residueSumTermIso D m q).inv ≫ r.f (m+q) ≫
      (by simpa [I.property] using (ordinaryResidueTargetTermIso D I.val q).hom)).hom.app
        (op V)).hom)
      (((holomorphicSectionUnit (multipleIntersectionModel D m).analytic q).app
        (op (Opens.comap (multipleIntersectionModel D m).map.hom V))).hom a) =
    (((holomorphicSectionUnit (intersectionModel D I.val).analytic q).app
      (op (stratumOpen D I.val V))).hom (by
        change HolomorphicForm (intersectionModel D I.val).analytic (stratumOpen D I.val V) q
        simpa only [stratumCoproductOpen_eq D m I V] using b))

theorem exists_ordinarySummandRestriction {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) (m : ℕ) (I : IntersectionIndex D m) :
    ∃! r : residueSumTarget D m ⟶ ordinaryResidueTarget D I.val,
      SummandRestrictionLaw D m I r := by
  rcases I with ⟨J,hJ⟩
  subst m
  let m := J.card
  let I : IntersectionIndex D m := ⟨J,rfl⟩
  change ∃! r : residueSumTarget D m ⟶ ordinaryResidueTarget D I.val,
    SummandRestrictionLaw D m I r
  let A := (intersectionModel D I.val).analytic
  let B := (multipleIntersectionModel D m).analytic
  let f := stratumCoproductInclusion D m I
  let g := (multipleIntersectionModel D m).map
  let h := (intersectionModel D I.val).map
  let hf := stratumCoproductInclusion_holomorphic D m I
  have hfg : f ≫ g = h := by
    ext x
    change ((multipleIntersectionModel D m).underlying
      ((multipleIntersectionModel D m).underlying.symm
        ⟨I,(intersectionModel D I.val).underlying x⟩)).2.val =
      ((intersectionModel D I.val).underlying x).val
    rw [Homeomorph.apply_symm_apply]
  have hL (V : Opens B.space) (p : ℕ) :
      holomorphicPullbackSections A B f hf V p =
        CodexAIGC.HolomorphicPullbackForms.linear f hf V p := by
    exact ((Classical.choose_spec (exists_holomorphicPullbackSections A B f hf V p)).2
      (CodexAIGC.HolomorphicPullbackForms.linear f hf V p)
        (CodexAIGC.HolomorphicPullbackForms.linear_law f hf V p)).symm
  dsimp only [A,B,f,hf] at hL
  have he : ∀ r : residueSumTarget D m ⟶ ordinaryResidueTarget D I.val,
      SummandRestrictionLaw D m I r ↔
        CodexAIGC.HolomorphicShiftedPullback.overLaw f hf g h hfg
          (stratumCoproductOpen_eq D m I) m I.val.card I.property r := by
    intro r
    simp only [SummandRestrictionLaw,CodexAIGC.HolomorphicShiftedPullback.overLaw]
    apply forall_congr'
    intro q
    apply forall_congr'
    intro V
    apply forall_congr'
    intro a
    simp only [
      hL,holomorphicSectionUnit,CodexAIGC.HolomorphicPullbackSheaf.unit,
      residueSumTermIso,ordinaryResidueTargetTermIso,
      CodexAIGC.HolomorphicPushPull.shiftedTermIso,CodexAIGC.HolomorphicPushPull.termIso,
      stratumOpen,f,g,h,hf,A,B,Nat.cast_add,I.property,id_eq,
      eq_mp_eq_cast,eq_mpr_eq_cast,cast_eq,CodexAIGC.HolomorphicPullbackComplex.push]
    congr! 6
    congr 1
    exact (eq_of_heq ((cast_heq _ _).trans (cast_heq _ _))).symm
  obtain ⟨r,hr,hu⟩ := CodexAIGC.HolomorphicShiftedPullback.exists_map_over
    f hf g h hfg (stratumCoproductOpen_eq D m I) m I.val.card I.property
  exact ⟨r,(he r).2 hr,fun s hs => hu s ((he s).1 hs)⟩

def ordinarySummandRestriction {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) (m : ℕ) (I : IntersectionIndex D m) :=
  Classical.choose (exists_ordinarySummandRestriction D m I)
end CodexAIGC.MixedHodge.PetersSteenbrink.Ch04

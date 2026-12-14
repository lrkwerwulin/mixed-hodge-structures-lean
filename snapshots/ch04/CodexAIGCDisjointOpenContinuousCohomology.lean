import CodexAIGCBinaryContinuousHomologySequence
import CodexAIGCPuncturedPolydiskNormalCohomology

/-! Continuous cohomology on a disjoint two-open cover, with both
projections given by pullback along the actual inclusions. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory CategoryTheory.Limits HomologicalComplex TopologicalSpace Opposite
  Topology ContinuousMap

namespace CodexAIGC.MixedHodge.RingContinuousSingular

open ContinuousSingular NativeSingularCochains

variable (R : Type) [CommRing R]

private theorem emptyCochains_isZero (M : Type) [TopologicalSpace M] [IsEmpty M] :
    IsZero (continuousNativeCochains R M) := by
  apply (IsZero.iff_id_eq_zero _).2
  apply HomologicalComplex.hom_ext
  intro n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change (x : DegreeCochain R (continuousNativeSet M) n) = 0
  apply simplicialCochain_ext _ n
  intro σ
  exact (isEmptyElim (continuousSimplexVertex σ ⟨0, Nat.succ_pos n⟩) : False).elim

variable {M : Type} [TopologicalSpace M] (U V : Opens M)

private theorem disjointRestriction_isIso (hd : U ⊓ V = ⊥) :
    IsIso (binaryRestrictionMap R U V) := by
  have empty (x : M) : x ∈ U ⊓ V → False := by
    rw [hd]
    exact fun h => h
  letI : IsEmpty ↥(U ⊓ V : Opens M) := ⟨fun x => empty x.val x.property⟩
  exact ((binaryCochainShortComplex_shortExact R U V).isIso_f_iff).2
    (emptyCochains_isZero R (U ⊓ V : Opens M))

def disjointOpenCohomologyIso (h : U ⊔ V = ⊤) (hd : U ⊓ V = ⊥) (n : ℕ) :
    continuousCohomology R M n ≅
      ModuleCat.of R (continuousCohomology R U n × continuousCohomology R V n) := by
  letI : IsIso (binaryRestrictionMap R U V) := disjointRestriction_isIso R U V hd
  exact binaryCoverHomologyIso R U V h n ≪≫
    (homologyFunctor (ModuleCat.{0} R) (ComplexShape.up ℕ) n).mapIso
      (asIso (binaryRestrictionMap R U V)) ≪≫
    productCochainsHomologyIso R (continuousNativeCochains R U) (continuousNativeCochains R V) n

theorem disjointOpenCohomologyIso_fst (h : U ⊔ V = ⊤) (hd : U ⊓ V = ⊥) (n : ℕ) :
    (disjointOpenCohomologyIso R U V h hd n).hom ≫ ModuleCat.ofHom (LinearMap.fst R _ _) =
      continuousCohomologyPullback R (Subtype.val : U → M) continuous_subtype_val n := by
  change ((binaryCoverHomologyIso R U V h n).hom ≫ homologyMap (binaryRestrictionMap R U V) n ≫
      (productCochainsHomologyIso R (continuousNativeCochains R U)
        (continuousNativeCochains R V) n).hom) ≫ _ = _
  rw [Category.assoc, Category.assoc, productCochainsHomologyIso_fst, ← Category.assoc]
  exact binaryCoverRestriction_fst R U V h n

theorem disjointOpenCohomologyIso_snd (h : U ⊔ V = ⊤) (hd : U ⊓ V = ⊥) (n : ℕ) :
    (disjointOpenCohomologyIso R U V h hd n).hom ≫ ModuleCat.ofHom (LinearMap.snd R _ _) =
      continuousCohomologyPullback R (Subtype.val : V → M) continuous_subtype_val n := by
  change ((binaryCoverHomologyIso R U V h n).hom ≫ homologyMap (binaryRestrictionMap R U V) n ≫
      (productCochainsHomologyIso R (continuousNativeCochains R U)
        (continuousNativeCochains R V) n).hom) ≫ _ = _
  rw [Category.assoc, Category.assoc, productCochainsHomologyIso_snd, ← Category.assoc]
  exact binaryCoverRestriction_snd R U V h n

def continuousHomotopyCohomologyIso {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    (e : A ≃ₕ B) (n : ℕ) : continuousCohomology R B n ≅ continuousCohomology R A n :=
  (continuousCochainHomotopyEquiv R e).toHomologyIso n

theorem continuousHomotopyCohomologyIso_hom {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    (e : A ≃ₕ B) (n : ℕ) :
    (continuousHomotopyCohomologyIso R e n).hom =
      continuousCohomologyPullback R e e.continuous n :=
  rfl

variable (A B : Type) [TopologicalSpace A] [TopologicalSpace B]

private def leftOpen : Opens (A ⊕ B) := ⟨Set.range Sum.inl, isOpen_range_inl⟩

private def rightOpen : Opens (A ⊕ B) := ⟨Set.range Sum.inr, isOpen_range_inr⟩

private theorem sumCover : leftOpen A B ⊔ rightOpen A B = ⊤ :=
  SetLike.coe_injective Set.range_inl_union_range_inr

private theorem sumDisjoint : leftOpen A B ⊓ rightOpen A B = ⊥ :=
  SetLike.coe_injective Set.range_inl_inter_range_inr

private def leftHomeomorph : A ≃ₜ leftOpen A B :=
  (Topology.IsEmbedding.inl : IsEmbedding (Sum.inl : A → A ⊕ B)).toHomeomorph

private def rightHomeomorph : B ≃ₜ rightOpen A B :=
  (Topology.IsEmbedding.inr : IsEmbedding (Sum.inr : B → A ⊕ B)).toHomeomorph

def sumCohomologyIso (n : ℕ) :
    continuousCohomology R (A ⊕ B) n ≅
      ModuleCat.of R (continuousCohomology R A n × continuousCohomology R B n) :=
  let ea := continuousHomotopyCohomologyIso R (leftHomeomorph A B).toHomotopyEquiv n
  let eb := continuousHomotopyCohomologyIso R (rightHomeomorph A B).toHomotopyEquiv n
  disjointOpenCohomologyIso R (leftOpen A B) (rightOpen A B) (sumCover A B) (sumDisjoint A B) n ≪≫
    (ea.toLinearEquiv.prodCongr eb.toLinearEquiv).toModuleIso

theorem sumCohomologyIso_fst (n : ℕ) (x : continuousCohomology R (A ⊕ B) n) :
    ((sumCohomologyIso R A B n).hom.hom x).1 =
      (continuousCohomologyPullback R (Sum.inl : A → A ⊕ B) continuous_inl n).hom x := by
  let e := leftHomeomorph A B
  let a := disjointOpenCohomologyIso R (leftOpen A B) (rightOpen A B)
    (sumCover A B) (sumDisjoint A B) n
  have hx := congrArg (fun g => g.hom x)
    (disjointOpenCohomologyIso_fst R (leftOpen A B) (rightOpen A B)
      (sumCover A B) (sumDisjoint A B) n)
  change (a.hom.hom x).1 =
    (continuousCohomologyPullback R (Subtype.val : leftOpen A B → A ⊕ B) continuous_subtype_val n).hom x at hx
  have hf := continuousCohomologyPullback_comp R e e.continuous
    (Subtype.val : leftOpen A B → A ⊕ B) continuous_subtype_val n
  change continuousCohomologyPullback R (Sum.inl : A → A ⊕ B) continuous_inl n = _ at hf
  change (continuousCohomologyPullback R e e.continuous n).hom (a.hom.hom x).1 = _
  rw [hx, hf]
  rfl

theorem sumCohomologyIso_snd (n : ℕ) (x : continuousCohomology R (A ⊕ B) n) :
    ((sumCohomologyIso R A B n).hom.hom x).2 =
      (continuousCohomologyPullback R (Sum.inr : B → A ⊕ B) continuous_inr n).hom x := by
  let e := rightHomeomorph A B
  let a := disjointOpenCohomologyIso R (leftOpen A B) (rightOpen A B)
    (sumCover A B) (sumDisjoint A B) n
  have hx := congrArg (fun g => g.hom x)
    (disjointOpenCohomologyIso_snd R (leftOpen A B) (rightOpen A B)
      (sumCover A B) (sumDisjoint A B) n)
  change (a.hom.hom x).2 =
    (continuousCohomologyPullback R (Subtype.val : rightOpen A B → A ⊕ B) continuous_subtype_val n).hom x at hx
  have hf := continuousCohomologyPullback_comp R e e.continuous
    (Subtype.val : rightOpen A B → A ⊕ B) continuous_subtype_val n
  change continuousCohomologyPullback R (Sum.inr : B → A ⊕ B) continuous_inr n = _ at hf
  change (continuousCohomologyPullback R e e.continuous n).hom (a.hom.hom x).2 = _
  rw [hx, hf]
  rfl

end CodexAIGC.MixedHodge.RingContinuousSingular

#print axioms CodexAIGC.MixedHodge.RingContinuousSingular.disjointOpenCohomologyIso_fst
#print axioms CodexAIGC.MixedHodge.RingContinuousSingular.disjointOpenCohomologyIso_snd
#print axioms CodexAIGC.MixedHodge.RingContinuousSingular.continuousHomotopyCohomologyIso_hom
#print axioms CodexAIGC.MixedHodge.RingContinuousSingular.sumCohomologyIso_fst
#print axioms CodexAIGC.MixedHodge.RingContinuousSingular.sumCohomologyIso_snd

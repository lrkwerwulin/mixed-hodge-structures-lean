import CodexAIGCSpectralFiltrations

/-! Eventual stable pages and the weight filtration on genuine cochain homology.
No spectral degeneration or complex Hodge-subcomplex identification is assumed. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
namespace CodexAIGC.MixedHodge.FilteredRationalCochainComplex
open CategoryTheory Complexification
variable (C : FilteredRationalCochainComplex.{u})

abbrev cochainCycles (n : ℤ) := LinearMap.ker (C.complex.d n (n+1)).hom

def cochainIncoming (n : ℤ) : C.complex.X (n-1) →ₗ[ℚ] C.cochainCycles n :=
  (C.complex.d (n-1) n).hom.codRestrict _ (fun x => by
    change (C.complex.d n (n+1)).hom ((C.complex.d (n-1) n).hom x)=0
    exact congrArg (fun t : C.complex.X (n-1) ⟶ C.complex.X (n+1) => t.hom x)
      (C.complex.d_comp_d (n-1) n (n+1)))

abbrev CochainCohomology (n : ℤ) := C.cochainCycles n ⧸ LinearMap.range (C.cochainIncoming n)

def cochainCohomologyIso (n : ℤ) : ModuleCat.of ℚ (C.CochainCohomology n) ≅ C.complex.homology n :=
  ((C.complex.sc' (n-1) n (n+1)).moduleCatHomologyIso).symm ≪≫
    (C.complex.homologyIsoSc' (n-1) n (n+1) (by simp) (by simp)).symm

def cohomologyProjection (n : ℤ) : C.cochainCycles n →ₗ[ℚ] C.complex.homology n :=
  (C.cochainCohomologyIso n).toLinearEquiv.toLinearMap.comp (LinearMap.range (C.cochainIncoming n)).mkQ

theorem cohomologyProjection_surjective (n : ℤ) : Function.Surjective (C.cohomologyProjection n) :=
  (C.cochainCohomologyIso n).toLinearEquiv.surjective.comp (LinearMap.range (C.cochainIncoming n)).mkQ_surjective

/-- Induced W on mathlib's actual homology object. -/
def cohomologyWeight (n : ℤ) : IncreasingFiltration ℚ (C.complex.homology n) :=
  ((C.weight n).restrict (C.cochainCycles n)).map (C.cohomologyProjection n)
    (C.cohomologyProjection_surjective n)

/-- Induced F on the actual complexification of mathlib homology. -/
def cohomologyHodge (n : ℤ) : DecreasingFiltration ℂ (Carrier (C.complex.homology n)) :=
  ((C.hodge n).comap ((C.cochainCycles n).subtype.baseChange ℂ) (tensorSubspaceEmbedding_injective _)).map
    ((C.cohomologyProjection n).baseChange ℂ)
    (LinearMap.baseChange_surjective ℂ (C.cohomologyProjection_surjective n))

def cohomologyGradedHodge (a n : ℤ) :
    DecreasingFiltration ℂ (Carrier ((C.cohomologyWeight n).Graded a)) :=
  inducedGradedHodge (C.cohomologyWeight n) (C.cohomologyHodge n) a

def stableCycles (a n : ℤ) : Submodule ℚ (C.complex.X n) :=
  (C.weight n).step a ⊓ C.cochainCycles n

def stableBoundaries (a n : ℤ) : Submodule ℚ (C.complex.X n) :=
  (C.weight n).step (a-1) ⊔ LinearMap.range (C.complex.d (n-1) n).hom

abbrev StablePage (a n : ℤ) := GradedQuotient (C.stableCycles a n) (C.stableBoundaries a n)

theorem spectralCycles_eq_stable_of_bot (r : ℕ) (a n : ℤ)
    (hbot : (C.weight (n+1)).step (a-(r:ℤ))=⊥) :
    C.spectralCycles r a n=C.stableCycles a n := by
  unfold spectralCycles stableCycles cochainCycles
  rw [hbot,Submodule.comap_bot]

theorem spectralBoundaries_eq_stable_of_top (r : ℕ) (a n : ℤ)
    (htop : (C.weight (n-1)).step (a+(r:ℤ)-1)=⊤) :
    C.spectralBoundaries r a n=C.stableBoundaries a n := by
  unfold spectralBoundaries stableBoundaries
  rw [htop,Submodule.map_top]

/-- Degreewise bounded W suffices for simultaneous eventual cycle/boundary stabilization. -/
theorem eventually_stable (a n : ℤ) : ∃ R : ℕ, ∀ r : ℕ, R ≤ r →
    C.spectralCycles r a n=C.stableCycles a n ∧
      C.spectralBoundaries r a n=C.stableBoundaries a n := by
  obtain ⟨b,t,hb,ht⟩ := (C.weight (n+1)).bounded
  obtain ⟨b',t',hb',ht'⟩ := (C.weight (n-1)).bounded
  let R := (max (a-b) (t'-a+1)).toNat
  refine ⟨R,?_⟩
  intro r hr
  dsimp [R] at hr
  have hlo : a-(r:ℤ) ≤ b := by
    omega
  have hhi : t' ≤ a+(r:ℤ)-1 := by
    omega
  constructor
  · apply C.spectralCycles_eq_stable_of_bot
    exact bot_unique (by rw [← hb]; exact (C.weight (n+1)).monotone hlo)
  · apply C.spectralBoundaries_eq_stable_of_top
    exact top_unique (by rw [← ht']; exact (C.weight (n-1)).monotone hhi)


theorem cohomologyProjection_eq_iff (n : ℤ) (x y : C.cochainCycles n) :
    C.cohomologyProjection n x=C.cohomologyProjection n y ↔
      x-y ∈ LinearMap.range (C.cochainIncoming n) := by
  change (C.cochainCohomologyIso n).toLinearEquiv
    ((LinearMap.range (C.cochainIncoming n)).mkQ x)=
      (C.cochainCohomologyIso n).toLinearEquiv
        ((LinearMap.range (C.cochainIncoming n)).mkQ y) ↔ _
  rw [(C.cochainCohomologyIso n).toLinearEquiv.injective.eq_iff]
  exact Submodule.Quotient.eq _

def stableHomologyNumeratorMap (a n : ℤ) :
    C.stableCycles a n →ₗ[ℚ] (C.cohomologyWeight n).step a :=
  ((C.cohomologyProjection n).comp
    (numeratorMap (C.stableCycles a n) (C.cochainCycles n) LinearMap.id (fun _ hx => hx.2))).codRestrict _
    (fun x => ⟨⟨x.val,x.property.2⟩,x.property.1,rfl⟩)

def stableToGradedMap (a n : ℤ) : C.stableCycles a n →ₗ[ℚ] (C.cohomologyWeight n).Graded a :=
  (gradedClass ((C.cohomologyWeight n).step a) ((C.cohomologyWeight n).step (a-1))).comp
    (C.stableHomologyNumeratorMap a n)

theorem stableToGradedMap_eq_zero_iff (a n : ℤ) (x : C.stableCycles a n) :
    C.stableToGradedMap a n x=0 ↔ x.val ∈ C.stableBoundaries a n := by
  constructor
  · intro hx
    have hh := (Submodule.Quotient.mk_eq_zero
      (relativeSubspace ((C.cohomologyWeight n).step a) ((C.cohomologyWeight n).step (a-1)))).mp hx
    change C.cohomologyProjection n ⟨x.val,x.property.2⟩ ∈ (C.cohomologyWeight n).step (a-1) at hh
    obtain ⟨v,hv,hvx⟩ := hh
    have he := (C.cohomologyProjection_eq_iff n ⟨x.val,x.property.2⟩ v).mp hvx.symm
    obtain ⟨y,hy⟩ := he
    apply Submodule.mem_sup.mpr
    refine ⟨v.val,hv,(C.complex.d (n-1) n).hom y,⟨y,rfl⟩,?_⟩
    have he := congrArg Subtype.val hy
    change (C.complex.d (n-1) n).hom y=x.val-v.val at he
    rw [he]
    abel
  · intro hx
    obtain ⟨z,hz,b,hb,hzb⟩ := Submodule.mem_sup.mp hx
    obtain ⟨y,rfl⟩ := hb
    have hzCycle : z ∈ C.cochainCycles n := by
      change (C.complex.d n (n+1)).hom z=0
      have hx0 : (C.complex.d n (n+1)).hom x.val=0 := x.property.2
      rw [← hzb,map_add] at hx0
      have hy0 := (C.cochainIncoming n y).property
      change (C.complex.d n (n+1)).hom ((C.complex.d (n-1) n).hom y)=0 at hy0
      rwa [hy0,add_zero] at hx0
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    change C.cohomologyProjection n ⟨x.val,x.property.2⟩ ∈ (C.cohomologyWeight n).step (a-1)
    refine ⟨⟨z,hzCycle⟩,hz,?_⟩
    apply (C.cohomologyProjection_eq_iff n ⟨z,hzCycle⟩ ⟨x.val,x.property.2⟩).mpr
    refine ⟨-y,?_⟩
    apply Subtype.ext
    change (C.complex.d (n-1) n).hom (-y)=z-x.val
    rw [map_neg,← hzb]
    abel

theorem stableToGradedMap_surjective (a n : ℤ) : Function.Surjective (C.stableToGradedMap a n) := by
  intro x
  obtain ⟨u,rfl⟩ := ((C.cohomologyWeight n).gradedDenominator a).mkQ_surjective x
  obtain ⟨v,hv,hvu⟩ := u.property
  refine ⟨⟨v.val,hv,v.property⟩,?_⟩
  apply congrArg (gradedClass ((C.cohomologyWeight n).step a) ((C.cohomologyWeight n).step (a-1)))
  exact Subtype.ext hvu

def stablePageToGradedHomology (a n : ℤ) : C.StablePage a n →ₗ[ℚ] (C.cohomologyWeight n).Graded a :=
  (relativeSubspace (C.stableCycles a n) (C.stableBoundaries a n)).liftQ (C.stableToGradedMap a n)
    (fun x hx => (C.stableToGradedMap_eq_zero_iff a n x).mpr hx)

/-- The stable page is the actual weight graded piece of mathlib cochain homology. -/
def stablePageGradedHomologyEquiv (a n : ℤ) :
    C.StablePage a n ≃ₗ[ℚ] (C.cohomologyWeight n).Graded a :=
  LinearEquiv.ofBijective (C.stablePageToGradedHomology a n) (by
    constructor
    · apply LinearMap.ker_eq_bot.mp
      apply bot_unique
      intro x hx
      obtain ⟨v,rfl⟩ := (relativeSubspace (C.stableCycles a n) (C.stableBoundaries a n)).mkQ_surjective x
      change C.stableToGradedMap a n v=0 at hx
      apply (Submodule.Quotient.mk_eq_zero _).mpr
      exact (C.stableToGradedMap_eq_zero_iff a n v).mp hx
    · intro x
      obtain ⟨v,hv⟩ := C.stableToGradedMap_surjective a n x
      exact ⟨gradedClass (C.stableCycles a n) (C.stableBoundaries a n) v,hv⟩)


theorem spectralDifferential_eq_zero_of_stable (r : ℕ) (a n : ℤ)
    (hZ : C.spectralCycles r a n=C.stableCycles a n) : C.spectralDifferential r a n=0 := by
  apply LinearMap.ext
  intro x
  obtain ⟨v,rfl⟩ := (relativeSubspace (C.spectralCycles r a n)
    (C.spectralBoundaries r a n)).mkQ_surjective x
  have hv : v.val ∈ C.stableCycles a n := hZ ▸ v.property
  change gradedClass (C.spectralCycles r (a-(r:ℤ)) (n+1))
    (C.spectralBoundaries r (a-(r:ℤ)) (n+1)) ⟨(C.complex.d n (n+1)).hom v.val,_⟩=0
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  change (C.complex.d n (n+1)).hom v.val ∈ C.spectralBoundaries r (a-(r:ℤ)) (n+1)
  have hz : (C.complex.d n (n+1)).hom v.val=0 := hv.2
  rw [hz]
  exact Submodule.zero_mem _

def pageStabilityEquiv (r : ℕ) (a n : ℤ)
    (hZ : C.spectralCycles r a n=C.stableCycles a n)
    (hB : C.spectralBoundaries r a n=C.stableBoundaries a n) :
    C.SpectralPage r a n ≃ₗ[ℚ] C.StablePage a n :=
  LinearEquiv.cast (M := fun t : Submodule ℚ (C.complex.X n) × Submodule ℚ (C.complex.X n) =>
    GradedQuotient t.1 t.2)
    (show (C.spectralCycles r a n,C.spectralBoundaries r a n)=
      (C.stableCycles a n,C.stableBoundaries a n) from Prod.ext hZ hB)

def pageGradedHomologyEquiv (r : ℕ) (a n : ℤ)
    (hZ : C.spectralCycles r a n=C.stableCycles a n)
    (hB : C.spectralBoundaries r a n=C.stableBoundaries a n) :
    C.SpectralPage r a n ≃ₗ[ℚ] (C.cohomologyWeight n).Graded a :=
  (C.pageStabilityEquiv r a n hZ hB).trans (C.stablePageGradedHomologyEquiv a n)

/-- Eventual stable graded-homology identification and vanishing outgoing differential. -/
theorem eventually_graded_homology (a n : ℤ) : ∃ R : ℕ, ∀ r : ℕ, R ≤ r →
    Nonempty (C.SpectralPage r a n ≃ₗ[ℚ] (C.cohomologyWeight n).Graded a) ∧
      C.spectralDifferential r a n=0 := by
  obtain ⟨R,hR⟩ := C.eventually_stable a n
  refine ⟨R,?_⟩
  intro r hr
  obtain ⟨hZ,hB⟩ := hR r hr
  exact ⟨⟨C.pageGradedHomologyEquiv r a n hZ hB⟩,C.spectralDifferential_eq_zero_of_stable r a n hZ⟩

def stableDirectHodge (a n : ℤ) : DecreasingFiltration ℂ (Carrier (C.StablePage a n)) :=
  ((C.hodge n).comap ((C.stableCycles a n).subtype.baseChange ℂ) (tensorSubspaceEmbedding_injective _)).map
    (complexGradedProjection (C.stableCycles a n) (C.stableBoundaries a n))
    (complexGradedProjection_surjective _ _)

def stableAmbientProjection (a n : ℤ) : C.StablePage a n →ₗ[ℚ] C.complex.X n ⧸ C.stableBoundaries a n :=
  (relativeSubspace (C.stableCycles a n) (C.stableBoundaries a n)).liftQ
    ((C.stableBoundaries a n).mkQ.comp (C.stableCycles a n).subtype)
    (fun _ hx => (Submodule.Quotient.mk_eq_zero _).mpr hx)

def stableDualHodgeStep (a n p : ℤ) : Submodule ℂ (Carrier (C.StablePage a n)) :=
  (((C.hodge n).step p).map ((C.stableBoundaries a n).mkQ.baseChange ℂ)).comap
    ((C.stableAmbientProjection a n).baseChange ℂ)

/-- The induced graded F on homology, transported through the actual convergence equivalence. -/
def stableInducedHodge (a n : ℤ) : DecreasingFiltration ℂ (Carrier (C.StablePage a n)) :=
  (C.cohomologyGradedHodge a n).comap
    ((C.stablePageGradedHomologyEquiv a n).baseChange ℚ ℂ _ _).toLinearMap
    ((C.stablePageGradedHomologyEquiv a n).baseChange ℚ ℂ _ _).injective

def cyclesCohomologyToStableAmbient (a n : ℤ) :
    C.CochainCohomology n →ₗ[ℚ] C.complex.X n ⧸ C.stableBoundaries a n :=
  (LinearMap.range (C.cochainIncoming n)).liftQ
    ((C.stableBoundaries a n).mkQ.comp (C.cochainCycles n).subtype)
    (by
      rintro x ⟨y,rfl⟩
      exact (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.mem_sup_right ⟨y,rfl⟩))

def cohomologyToStableAmbient (a n : ℤ) :
    C.complex.homology n →ₗ[ℚ] C.complex.X n ⧸ C.stableBoundaries a n :=
  (C.cyclesCohomologyToStableAmbient a n).comp
    (C.cochainCohomologyIso n).toLinearEquiv.symm.toLinearMap

theorem cohomologyToStableAmbient_projection (a n : ℤ) :
    (C.cohomologyToStableAmbient a n).comp (C.cohomologyProjection n)=
      (C.stableBoundaries a n).mkQ.comp (C.cochainCycles n).subtype := by
  ext x
  change C.cyclesCohomologyToStableAmbient a n ((C.cochainCohomologyIso n).toLinearEquiv.symm
    ((C.cochainCohomologyIso n).toLinearEquiv ((LinearMap.range (C.cochainIncoming n)).mkQ x)))=_
  rw [LinearEquiv.symm_apply_apply]
  rfl

def gradedHomologyAmbientMap (a n : ℤ) :
    (C.cohomologyWeight n).Graded a →ₗ[ℚ] C.complex.X n ⧸ C.stableBoundaries a n :=
  (relativeSubspace ((C.cohomologyWeight n).step a) ((C.cohomologyWeight n).step (a-1))).liftQ
    ((C.cohomologyToStableAmbient a n).comp ((C.cohomologyWeight n).step a).subtype)
    (by
      intro x hx
      obtain ⟨v,hv,hvx⟩ := hx
      change C.cohomologyToStableAmbient a n x.val=0
      change C.cohomologyProjection n v=x.val at hvx
      rw [← hvx]
      change ((C.cohomologyToStableAmbient a n).comp (C.cohomologyProjection n)) v=0
      rw [C.cohomologyToStableAmbient_projection]
      exact (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.mem_sup_left hv))

theorem gradedHomologyAmbientMap_projection (a n : ℤ) :
    (C.gradedHomologyAmbientMap a n).comp
      (gradedClass ((C.cohomologyWeight n).step a) ((C.cohomologyWeight n).step (a-1))) =
      (C.cohomologyToStableAmbient a n).comp ((C.cohomologyWeight n).step a).subtype :=
  Submodule.liftQ_mkQ _ _ _

theorem gradedHomologyAmbientMap_stableEquiv (a n : ℤ) :
    (C.gradedHomologyAmbientMap a n).comp (C.stablePageGradedHomologyEquiv a n).toLinearMap =
      C.stableAmbientProjection a n := by
  apply LinearMap.ext
  intro x
  obtain ⟨v,rfl⟩ := (relativeSubspace (C.stableCycles a n) (C.stableBoundaries a n)).mkQ_surjective x
  change C.cohomologyToStableAmbient a n (C.cohomologyProjection n ⟨v.val,v.property.2⟩)=
    (C.stableBoundaries a n).mkQ v.val
  exact congrArg (fun l => l ⟨v.val,v.property.2⟩) (C.cohomologyToStableAmbient_projection a n)


def stableCyclesToCycles (a n : ℤ) : C.stableCycles a n →ₗ[ℚ] C.cochainCycles n :=
  numeratorMap (C.stableCycles a n) (C.cochainCycles n) LinearMap.id (fun _ hx => hx.2)

theorem stableGradedHomology_projection (a n : ℤ) :
    (C.stablePageGradedHomologyEquiv a n).toLinearMap.comp
      (gradedClass (C.stableCycles a n) (C.stableBoundaries a n)) =
      (gradedClass ((C.cohomologyWeight n).step a) ((C.cohomologyWeight n).step (a-1))).comp
        (C.stableHomologyNumeratorMap a n) := by ext x; rfl

theorem stableHomologyNumerator_subtype (a n : ℤ) :
    ((C.cohomologyWeight n).step a).subtype.comp (C.stableHomologyNumeratorMap a n) =
      (C.cohomologyProjection n).comp (C.stableCyclesToCycles a n) := by ext x; rfl

theorem stableCyclesToCycles_subtype (a n : ℤ) :
    (C.cochainCycles n).subtype.comp (C.stableCyclesToCycles a n)=
      (C.stableCycles a n).subtype := rfl

/-- Lemma 3.11(3), lower stable-page inclusion, through actual graded homology. -/
theorem stableDirectHodge_le_induced (a n p : ℤ) :
    (C.stableDirectHodge a n).step p ≤ (C.stableInducedHodge a n).step p := by
  rintro x ⟨v,hv,rfl⟩
  change ((C.stablePageGradedHomologyEquiv a n).toLinearMap.baseChange ℂ)
    (complexGradedProjection (C.stableCycles a n) (C.stableBoundaries a n) v) ∈
    (((C.cohomologyHodge n).step p).comap (((C.cohomologyWeight n).step a).subtype.baseChange ℂ)).map
      (complexGradedProjection ((C.cohomologyWeight n).step a) ((C.cohomologyWeight n).step (a-1)))
  refine ⟨(C.stableHomologyNumeratorMap a n).baseChange ℂ v,?_,?_⟩
  · change (((C.cohomologyWeight n).step a).subtype.baseChange ℂ)
      ((C.stableHomologyNumeratorMap a n).baseChange ℂ v) ∈
        (((C.hodge n).step p).comap ((C.cochainCycles n).subtype.baseChange ℂ)).map
          ((C.cohomologyProjection n).baseChange ℂ)
    refine ⟨(C.stableCyclesToCycles a n).baseChange ℂ v,?_,?_⟩
    · change ((C.cochainCycles n).subtype.baseChange ℂ)
        ((C.stableCyclesToCycles a n).baseChange ℂ v) ∈ (C.hodge n).step p
      have he := congrArg (fun l => l.baseChange ℂ) (C.stableCyclesToCycles_subtype a n)
      rw [LinearMap.baseChange_comp] at he
      rw [← LinearMap.comp_apply,he]
      exact hv
    · have he := congrArg (fun l => l.baseChange ℂ) (C.stableHomologyNumerator_subtype a n)
      rw [LinearMap.baseChange_comp,LinearMap.baseChange_comp] at he
      exact (congrArg (fun l => l v) he).symm
  · have he := congrArg (fun l => l.baseChange ℂ) (C.stableGradedHomology_projection a n)
    rw [LinearMap.baseChange_comp,LinearMap.baseChange_comp] at he
    rw [complexGradedProjection_eq_baseChange,complexGradedProjection_eq_baseChange]
    exact (congrArg (fun l => l v) he).symm

/-- Lemma 3.11(3), upper stable-page inclusion, through actual graded homology. -/
theorem stableInducedHodge_le_dual (a n p : ℤ) :
    (C.stableInducedHodge a n).step p ≤ C.stableDualHodgeStep a n p := by
  intro x hx
  change ((C.stablePageGradedHomologyEquiv a n).toLinearMap.baseChange ℂ) x ∈
    (((C.cohomologyHodge n).step p).comap (((C.cohomologyWeight n).step a).subtype.baseChange ℂ)).map
      (complexGradedProjection ((C.cohomologyWeight n).step a) ((C.cohomologyWeight n).step (a-1))) at hx
  obtain ⟨v,hv,hvx⟩ := hx
  change (((C.cohomologyWeight n).step a).subtype.baseChange ℂ) v ∈
    (((C.hodge n).step p).comap ((C.cochainCycles n).subtype.baseChange ℂ)).map
      ((C.cohomologyProjection n).baseChange ℂ) at hv
  obtain ⟨z,hz,hzv⟩ := hv
  refine ⟨(C.cochainCycles n).subtype.baseChange ℂ z,hz,?_⟩
  have hc := congrArg (fun l => l.baseChange ℂ) (C.cohomologyToStableAmbient_projection a n)
  rw [LinearMap.baseChange_comp,LinearMap.baseChange_comp] at hc
  have hg := congrArg (fun l => l.baseChange ℂ) (C.gradedHomologyAmbientMap_projection a n)
  rw [LinearMap.baseChange_comp,LinearMap.baseChange_comp] at hg
  have hs := congrArg (fun l => l.baseChange ℂ) (C.gradedHomologyAmbientMap_stableEquiv a n)
  rw [LinearMap.baseChange_comp] at hs
  change (C.stableBoundaries a n).mkQ.baseChange ℂ ((C.cochainCycles n).subtype.baseChange ℂ z)=
    (C.stableAmbientProjection a n).baseChange ℂ x
  calc
    _ = (C.cohomologyToStableAmbient a n).baseChange ℂ ((C.cohomologyProjection n).baseChange ℂ z) :=
      (congrArg (fun l => l z) hc).symm
    _ = (C.cohomologyToStableAmbient a n).baseChange ℂ
        (((C.cohomologyWeight n).step a).subtype.baseChange ℂ v) := congrArg _ hzv
    _ = (C.gradedHomologyAmbientMap a n).baseChange ℂ
        (complexGradedProjection ((C.cohomologyWeight n).step a) ((C.cohomologyWeight n).step (a-1)) v) := by
      rw [complexGradedProjection_eq_baseChange]
      exact (congrArg (fun l => l v) hg).symm
    _ = (C.gradedHomologyAmbientMap a n).baseChange ℂ
        ((C.stablePageGradedHomologyEquiv a n).toLinearMap.baseChange ℂ x) := congrArg _ hvx
    _ = (C.stableAmbientProjection a n).baseChange ℂ x := congrArg (fun l => l x) hs

/-- The stable-page comparison of the first and second direct F with induced graded F. -/
theorem stableThreeFiltrations_comparison (a n p : ℤ) :
    (C.stableDirectHodge a n).step p ≤ (C.stableInducedHodge a n).step p ∧
      (C.stableInducedHodge a n).step p ≤ C.stableDualHodgeStep a n p :=
  ⟨C.stableDirectHodge_le_induced a n p,C.stableInducedHodge_le_dual a n p⟩


def quotientDirectHodgeStep {V : Type*} [AddCommGroup V] [Module ℚ V]
    (F : DecreasingFiltration ℂ (Carrier V)) (P Q : Submodule ℚ V) (p : ℤ) :
    Submodule ℂ (Carrier (GradedQuotient P Q)) :=
  ((F.step p).comap (P.subtype.baseChange ℂ)).map (complexGradedProjection P Q)

def quotientPairCast {V : Type*} [AddCommGroup V] [Module ℚ V]
    (P Q P' Q' : Submodule ℚ V) (hP : P=P') (hQ : Q=Q') :
    GradedQuotient P Q ≃ₗ[ℚ] GradedQuotient P' Q' :=
  LinearEquiv.cast (M := fun t : Submodule ℚ V × Submodule ℚ V => GradedQuotient t.1 t.2)
    (show (P,Q)=(P',Q') from Prod.ext hP hQ)

theorem quotientDirectHodgeStep_cast {V : Type*} [AddCommGroup V] [Module ℚ V]
    (F : DecreasingFiltration ℂ (Carrier V)) (P Q P' Q' : Submodule ℚ V)
    (hP : P=P') (hQ : Q=Q') (p : ℤ) :
    quotientDirectHodgeStep F P Q p = (quotientDirectHodgeStep F P' Q' p).comap
      ((quotientPairCast P Q P' Q' hP hQ).baseChange ℚ ℂ _ _).toLinearMap := by
  subst P'
  subst Q'
  change quotientDirectHodgeStep F P Q p=(quotientDirectHodgeStep F P Q p).comap (LinearMap.id.baseChange ℂ)
  rw [LinearMap.baseChange_id,Submodule.comap_id]

def quotientAmbientProjection {V : Type*} [AddCommGroup V] [Module ℚ V]
    (P Q : Submodule ℚ V) : GradedQuotient P Q →ₗ[ℚ] V ⧸ Q :=
  (relativeSubspace P Q).liftQ (Q.mkQ.comp P.subtype)
    (fun _ hx => (Submodule.Quotient.mk_eq_zero _).mpr hx)

def quotientDualHodgeStep {V : Type*} [AddCommGroup V] [Module ℚ V]
    (F : DecreasingFiltration ℂ (Carrier V)) (P Q : Submodule ℚ V) (p : ℤ) :
    Submodule ℂ (Carrier (GradedQuotient P Q)) :=
  ((F.step p).map (Q.mkQ.baseChange ℂ)).comap ((quotientAmbientProjection P Q).baseChange ℂ)

theorem quotientDualHodgeStep_cast {V : Type*} [AddCommGroup V] [Module ℚ V]
    (F : DecreasingFiltration ℂ (Carrier V)) (P Q P' Q' : Submodule ℚ V)
    (hP : P=P') (hQ : Q=Q') (p : ℤ) :
    quotientDualHodgeStep F P Q p = (quotientDualHodgeStep F P' Q' p).comap
      ((quotientPairCast P Q P' Q' hP hQ).baseChange ℚ ℂ _ _).toLinearMap := by
  subst P'
  subst Q'
  change quotientDualHodgeStep F P Q p=(quotientDualHodgeStep F P Q p).comap (LinearMap.id.baseChange ℂ)
  rw [LinearMap.baseChange_id,Submodule.comap_id]

theorem pageDirectHodge_stability (r : ℕ) (a n p : ℤ)
    (hZ : C.spectralCycles r a n=C.stableCycles a n)
    (hB : C.spectralBoundaries r a n=C.stableBoundaries a n) :
    (C.pageDirectHodge r a n).step p = ((C.stableDirectHodge a n).step p).comap
      ((C.pageStabilityEquiv r a n hZ hB).baseChange ℚ ℂ _ _).toLinearMap :=
  quotientDirectHodgeStep_cast (C.hodge n) _ _ _ _ hZ hB p

theorem pageDualHodge_stability (r : ℕ) (a n p : ℤ)
    (hZ : C.spectralCycles r a n=C.stableCycles a n)
    (hB : C.spectralBoundaries r a n=C.stableBoundaries a n) :
    C.pageDualHodgeStep r a n p = (C.stableDualHodgeStep a n p).comap
      ((C.pageStabilityEquiv r a n hZ hB).baseChange ℚ ℂ _ _).toLinearMap :=
  quotientDualHodgeStep_cast (C.hodge n) _ _ _ _ hZ hB p

/-- The stable comparison expressed on any sufficiently large finite page. -/
theorem pageThreeFiltrations_stable_comparison (r : ℕ) (a n p : ℤ)
    (hZ : C.spectralCycles r a n=C.stableCycles a n)
    (hB : C.spectralBoundaries r a n=C.stableBoundaries a n) :
    (C.pageDirectHodge r a n).step p ≤ ((C.stableInducedHodge a n).step p).comap
      ((C.pageStabilityEquiv r a n hZ hB).baseChange ℚ ℂ _ _).toLinearMap ∧
    ((C.stableInducedHodge a n).step p).comap
      ((C.pageStabilityEquiv r a n hZ hB).baseChange ℚ ℂ _ _).toLinearMap ≤ C.pageDualHodgeStep r a n p := by
  rw [C.pageDirectHodge_stability r a n p hZ hB,C.pageDualHodge_stability r a n p hZ hB]
  exact ⟨Submodule.comap_mono (C.stableDirectHodge_le_induced a n p),
    Submodule.comap_mono (C.stableInducedHodge_le_dual a n p)⟩

end CodexAIGC.MixedHodge.FilteredRationalCochainComplex

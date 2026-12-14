import CodexAIGCGenericSpectralSequence
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u v
namespace CodexAIGC.MixedHodge.WeightedCochainComplex
open CategoryTheory
variable {K : Type v} [Field K] (C : WeightedCochainComplex.{u} K)

abbrev cochainCycles (n : ℤ) := LinearMap.ker (C.complex.d n (n+1)).hom

def cochainIncoming (n : ℤ) : C.complex.X (n-1) →ₗ[K] C.cochainCycles n :=
  (C.complex.d (n-1) n).hom.codRestrict _ (fun x => by
    change (C.complex.d n (n+1)).hom ((C.complex.d (n-1) n).hom x)=0
    exact congrArg (fun t : C.complex.X (n-1) ⟶ C.complex.X (n+1) => t.hom x)
      (C.complex.d_comp_d (n-1) n (n+1)))

abbrev CochainCohomology (n : ℤ) := C.cochainCycles n ⧸ LinearMap.range (C.cochainIncoming n)

def cochainCohomologyIso (n : ℤ) : ModuleCat.of K (C.CochainCohomology n) ≅ C.complex.homology n :=
  ((C.complex.sc' (n-1) n (n+1)).moduleCatHomologyIso).symm ≪≫
    (C.complex.homologyIsoSc' (n-1) n (n+1) (by simp) (by simp)).symm

def cohomologyProjection (n : ℤ) : C.cochainCycles n →ₗ[K] C.complex.homology n :=
  (C.cochainCohomologyIso n).toLinearEquiv.toLinearMap.comp (LinearMap.range (C.cochainIncoming n)).mkQ

theorem cohomologyProjection_surjective (n : ℤ) : Function.Surjective (C.cohomologyProjection n) :=
  (C.cochainCohomologyIso n).toLinearEquiv.surjective.comp (LinearMap.range (C.cochainIncoming n)).mkQ_surjective

/-- Induced W on mathlib's actual homology object. -/
def cohomologyWeight (n : ℤ) : IncreasingFiltration K (C.complex.homology n) :=
  ((C.weight n).restrict (C.cochainCycles n)).map (C.cohomologyProjection n)
    (C.cohomologyProjection_surjective n)

def stableCycles (a n : ℤ) : Submodule K (C.complex.X n) :=
  (C.weight n).step a ⊓ C.cochainCycles n

def stableBoundaries (a n : ℤ) : Submodule K (C.complex.X n) :=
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
    C.stableCycles a n →ₗ[K] (C.cohomologyWeight n).step a :=
  ((C.cohomologyProjection n).comp
    (numeratorMap (C.stableCycles a n) (C.cochainCycles n) LinearMap.id (fun _ hx => hx.2))).codRestrict _
    (fun x => ⟨⟨x.val,x.property.2⟩,x.property.1,rfl⟩)

def stableToGradedMap (a n : ℤ) : C.stableCycles a n →ₗ[K] (C.cohomologyWeight n).Graded a :=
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

def stablePageToGradedHomology (a n : ℤ) : C.StablePage a n →ₗ[K] (C.cohomologyWeight n).Graded a :=
  (relativeSubspace (C.stableCycles a n) (C.stableBoundaries a n)).liftQ (C.stableToGradedMap a n)
    (fun x hx => (C.stableToGradedMap_eq_zero_iff a n x).mpr hx)

/-- The stable page is the actual weight graded piece of mathlib cochain homology. -/
def stablePageGradedHomologyEquiv (a n : ℤ) :
    C.StablePage a n ≃ₗ[K] (C.cohomologyWeight n).Graded a :=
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
    C.SpectralPage r a n ≃ₗ[K] C.StablePage a n :=
  LinearEquiv.cast (M := fun t : Submodule K (C.complex.X n) × Submodule K (C.complex.X n) =>
    GradedQuotient t.1 t.2)
    (show (C.spectralCycles r a n,C.spectralBoundaries r a n)=
      (C.stableCycles a n,C.stableBoundaries a n) from Prod.ext hZ hB)

def pageGradedHomologyEquiv (r : ℕ) (a n : ℤ)
    (hZ : C.spectralCycles r a n=C.stableCycles a n)
    (hB : C.spectralBoundaries r a n=C.stableBoundaries a n) :
    C.SpectralPage r a n ≃ₗ[K] (C.cohomologyWeight n).Graded a :=
  (C.pageStabilityEquiv r a n hZ hB).trans (C.stablePageGradedHomologyEquiv a n)

/-- Eventual stable graded-homology identification and vanishing outgoing differential. -/
theorem eventually_graded_homology (a n : ℤ) : ∃ R : ℕ, ∀ r : ℕ, R ≤ r →
    Nonempty (C.SpectralPage r a n ≃ₗ[K] (C.cohomologyWeight n).Graded a) ∧
      C.spectralDifferential r a n=0 := by
  obtain ⟨R,hR⟩ := C.eventually_stable a n
  refine ⟨R,?_⟩
  intro r hr
  obtain ⟨hZ,hB⟩ := hR r hr
  exact ⟨⟨C.pageGradedHomologyEquiv r a n hZ hB⟩,C.spectralDifferential_eq_zero_of_stable r a n hZ⟩


end CodexAIGC.MixedHodge.WeightedCochainComplex

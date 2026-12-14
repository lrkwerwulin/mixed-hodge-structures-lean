import CodexAIGCWeightedComplex
import CodexAIGCFilteredSpectralSequence
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex

/-! Genuine spectral representatives and page recursion over any field. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u v
namespace CodexAIGC.MixedHodge.WeightedCochainComplex
open CategoryTheory
variable {K : Type v} [Field K] (C : WeightedCochainComplex.{u} K)

def spectralCycles (r : ℕ) (a n : ℤ) : Submodule K (C.complex.X n) :=
  (C.weight n).step a ⊓ ((C.weight (n+1)).step (a-(r:ℤ))).comap
    (C.complex.d n (n+1)).hom

def spectralBoundaries (r : ℕ) (a n : ℤ) : Submodule K (C.complex.X n) :=
  (C.weight n).step (a-1) ⊔ ((C.weight (n-1)).step (a+(r:ℤ)-1)).map
    (C.complex.d (n-1) n).hom

/-- Actual page quotient: Z_r / (B_r intersect Z_r). -/
abbrev SpectralPage (r : ℕ) (a n : ℤ) :=
  GradedQuotient (C.spectralCycles r a n) (C.spectralBoundaries r a n)

/-- Source p,q convention: E_r^{p,q}, where F^p=W_{-p}. -/
abbrev Page (r : ℕ) (p q : ℤ) := C.SpectralPage r (-p) (p+q)

theorem differential_square_zero_value (n : ℤ) (x : C.complex.X n) :
    (C.complex.d (n+1) (n+1+1)).hom ((C.complex.d n (n+1)).hom x) = 0 :=
  congrArg (fun t : C.complex.X n ⟶ C.complex.X (n+1+1) => t.hom x)
    (C.complex.d_comp_d n (n+1) (n+1+1))

theorem differential_preserves_spectralCycles (r : ℕ) (a n : ℤ)
    (x : C.complex.X n) (hx : x ∈ C.spectralCycles r a n) :
    (C.complex.d n (n+1)).hom x ∈ C.spectralCycles r (a-(r:ℤ)) (n+1) := by
  refine ⟨hx.2,?_⟩
  change (C.complex.d (n+1) (n+1+1)).hom ((C.complex.d n (n+1)).hom x) ∈
    (C.weight (n+1+1)).step (a-(r:ℤ)-(r:ℤ))
  rw [C.differential_square_zero_value]
  exact Submodule.zero_mem _

theorem differential_preserves_spectralBoundaries (r : ℕ) (a n : ℤ)
    (x : C.complex.X n) (hx : x ∈ C.spectralBoundaries r a n) :
    (C.complex.d n (n+1)).hom x ∈ C.spectralBoundaries r (a-(r:ℤ)) (n+1) := by
  obtain ⟨z,hz,b,hb,hzb⟩ := Submodule.mem_sup.mp hx
  obtain ⟨v,hv,rfl⟩ := hb
  rw [← hzb,map_add]
  have he : n-1+1=n := by omega
  have hzv : (C.complex.d n (n+1)).hom ((C.complex.d (n-1) n).hom v) = 0 :=
    congrArg (fun t : C.complex.X (n-1) ⟶ C.complex.X (n+1) => t.hom v)
      (C.complex.d_comp_d (n-1) n (n+1))
  rw [hzv,add_zero]
  apply Submodule.mem_sup_right
  change (C.complex.d n (n+1)).hom z ∈
    ((C.weight (n+1-1)).step (a-(r:ℤ)+(r:ℤ)-1)).map
      (C.complex.d (n+1-1) (n+1)).hom
  rw [show n+1-1=n by omega, show a-(r:ℤ)+(r:ℤ)-1=a-1 by omega]
  exact ⟨z,hz,rfl⟩

/-- The actual ambient differential descends through the page denominator. -/
def spectralDifferential (r : ℕ) (a n : ℤ) :
    C.SpectralPage r a n →ₗ[K] C.SpectralPage r (a-(r:ℤ)) (n+1) :=
  gradedMap (C.spectralCycles r a n) (C.spectralBoundaries r a n)
    (C.spectralCycles r (a-(r:ℤ)) (n+1))
    (C.spectralBoundaries r (a-(r:ℤ)) (n+1)) (C.complex.d n (n+1)).hom
    (C.differential_preserves_spectralCycles r a n)
    (C.differential_preserves_spectralBoundaries r a n)

@[simp] theorem spectralDifferential_class (r : ℕ) (a n : ℤ)
    (x : C.spectralCycles r a n) :
    C.spectralDifferential r a n
      (gradedClass (C.spectralCycles r a n) (C.spectralBoundaries r a n) x) =
    gradedClass (C.spectralCycles r (a-(r:ℤ)) (n+1))
      (C.spectralBoundaries r (a-(r:ℤ)) (n+1))
      ⟨(C.complex.d n (n+1)).hom x,
        C.differential_preserves_spectralCycles r a n x x.property⟩ := rfl

theorem spectralDifferential_square_zero (r : ℕ) (a n : ℤ) :
    (C.spectralDifferential r (a-(r:ℤ)) (n+1)).comp
      (C.spectralDifferential r a n) = 0 := by
  apply LinearMap.ext
  intro x
  obtain ⟨v,rfl⟩ := (relativeSubspace (C.spectralCycles r a n)
    (C.spectralBoundaries r a n)).mkQ_surjective x
  change gradedClass (C.spectralCycles r (a-(r:ℤ)-(r:ℤ)) (n+1+1))
    (C.spectralBoundaries r (a-(r:ℤ)-(r:ℤ)) (n+1+1))
    ⟨(C.complex.d (n+1) (n+1+1)).hom ((C.complex.d n (n+1)).hom v.val),_⟩ = 0
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  change (C.complex.d (n+1) (n+1+1)).hom ((C.complex.d n (n+1)).hom v.val) ∈
    C.spectralBoundaries r (a-(r:ℤ)-(r:ℤ)) (n+1+1)
  rw [C.differential_square_zero_value]
  exact Submodule.zero_mem _

/-- Transport of the actual page differential along equal filtration/degree indices. -/
def spectralDifferentialTo (r : ℕ) (a n b m : ℤ) (hab : a-(r:ℤ)=b) (hnm : n+1=m) :
    C.SpectralPage r a n →ₗ[K] C.SpectralPage r b m :=
  (LinearEquiv.cast (M := fun t : ℤ × ℤ => C.SpectralPage r t.1 t.2)
    (show (a-(r:ℤ),n+1) = (b,m) from Prod.ext hab hnm)).toLinearMap.comp (C.spectralDifferential r a n)

theorem spectralDifferentialTo_square_zero (r : ℕ) (a n b m c l : ℤ)
    (hab : a-(r:ℤ)=b) (hnm : n+1=m) (hbc : b-(r:ℤ)=c) (hml : m+1=l) :
    (C.spectralDifferentialTo r b m c l hbc hml).comp
      (C.spectralDifferentialTo r a n b m hab hnm) = 0 := by
  subst b
  subst m
  subst c
  subst l
  exact C.spectralDifferential_square_zero r a n

/-- Bidegree (r,1-r), with transport only for arithmetic equalities. -/
def pageDifferential (r : ℕ) (p q : ℤ) :
    C.Page r p q →ₗ[K] C.Page r (p+(r:ℤ)) (q-(r:ℤ)+1) :=
  C.spectralDifferentialTo r (-p) (p+q) (-(p+(r:ℤ))) (p+(r:ℤ)+(q-(r:ℤ)+1))
    (by omega) (by omega)

theorem pageDifferential_square_zero (r : ℕ) (p q : ℤ) :
    (C.pageDifferential r (p+(r:ℤ)) (q-(r:ℤ)+1)).comp
      (C.pageDifferential r p q) = 0 :=
  C.spectralDifferentialTo_square_zero r _ _ _ _ _ _ _ _ _ _

@[simp] theorem spectralCycles_zero (a n : ℤ) :
    C.spectralCycles 0 a n = (C.weight n).step a := by
  apply le_antisymm inf_le_left
  intro x hx
  refine ⟨hx,?_⟩
  change (C.complex.d n (n+1)).hom x ∈ (C.weight (n+1)).step (a-(0:ℕ))
  simpa only [Nat.cast_zero,sub_zero] using C.weight_preserves n (n+1) a ⟨x,hx,rfl⟩

@[simp] theorem spectralBoundaries_zero (a n : ℤ) :
    C.spectralBoundaries 0 a n = (C.weight n).step (a-1) := by
  apply sup_eq_left.mpr
  simpa only [Nat.cast_zero,add_zero] using C.weight_preserves (n-1) n (a-1)

def eZeroMap (a n : ℤ) : C.SpectralPage 0 a n →ₗ[K] (C.weight n).Graded a :=
  gradedMap (C.spectralCycles 0 a n) (C.spectralBoundaries 0 a n)
    ((C.weight n).step a) ((C.weight n).step (a-1)) LinearMap.id
    (fun _ hx => hx.1) (fun x hx => by simpa only [C.spectralBoundaries_zero,LinearMap.id_apply] using hx)

/-- E_0 identifies with the genuine rational weight quotient, not a chosen complement. -/
def eZeroEquiv (a n : ℤ) : C.SpectralPage 0 a n ≃ₗ[K] (C.weight n).Graded a :=
  LinearEquiv.ofBijective (C.eZeroMap a n) (by
    constructor
    · apply LinearMap.ker_eq_bot.mp
      apply bot_unique
      intro x hx
      obtain ⟨v,rfl⟩ := (relativeSubspace (C.spectralCycles 0 a n)
        (C.spectralBoundaries 0 a n)).mkQ_surjective x
      change gradedClass ((C.weight n).step a) ((C.weight n).step (a-1))
        ⟨v.val,v.property.1⟩ = 0 at hx
      apply (Submodule.Quotient.mk_eq_zero _).mpr
      change v.val ∈ C.spectralBoundaries 0 a n
      rw [C.spectralBoundaries_zero]
      exact (Submodule.Quotient.mk_eq_zero (relativeSubspace ((C.weight n).step a) ((C.weight n).step (a-1)))).mp hx
    · intro x
      obtain ⟨v,rfl⟩ := ((C.weight n).gradedDenominator a).mkQ_surjective x
      refine ⟨gradedClass (C.spectralCycles 0 a n) (C.spectralBoundaries 0 a n)
        ⟨v.val,?_⟩,rfl⟩
      rw [C.spectralCycles_zero]
      exact v.property)

@[simp] theorem eZeroMap_class (a n : ℤ) (x : C.spectralCycles 0 a n) :
    C.eZeroMap a n (gradedClass (C.spectralCycles 0 a n) (C.spectralBoundaries 0 a n) x) =
      gradedClass ((C.weight n).step a) ((C.weight n).step (a-1)) ⟨x.val,x.property.1⟩ := rfl


abbrev gradedCycles (a n : ℤ) := LinearMap.ker (C.gradedDifferential a n (n+1))

/-- The previous differential corestricted into actual cycles of GrW. -/
def gradedIncoming (a n : ℤ) : (C.weight (n-1)).Graded a →ₗ[K] C.gradedCycles a n :=
  (C.gradedDifferential a (n-1) n).codRestrict (C.gradedCycles a n) (fun x => by
    change (C.gradedDifferential a n (n+1)) (C.gradedDifferential a (n-1) n x) = 0
    exact congrArg (fun l => l x) (C.gradedDifferential_square_zero a (n-1) n (n+1)))

/-- Actual cycles modulo incoming boundaries of the weight graded cochain complex. -/
abbrev GradedCohomology (a n : ℤ) :=
  C.gradedCycles a n ⧸ LinearMap.range (C.gradedIncoming a n)

def cyclesOneToGradedCycles (a n : ℤ) : C.spectralCycles 1 a n →ₗ[K] C.gradedCycles a n :=
  ((gradedClass ((C.weight n).step a) ((C.weight n).step (a-1))).comp
    (numeratorMap (C.spectralCycles 1 a n) ((C.weight n).step a) LinearMap.id
      (fun _ hx => hx.1))).codRestrict _ (fun x => by
        change gradedClass ((C.weight (n+1)).step a) ((C.weight (n+1)).step (a-1))
          ⟨(C.complex.d n (n+1)).hom x.val,_⟩ = 0
        apply (Submodule.Quotient.mk_eq_zero _).mpr
        exact x.property.2)

def cyclesOneCohomologyClass (a n : ℤ) :
    C.spectralCycles 1 a n →ₗ[K] C.GradedCohomology a n :=
  (LinearMap.range (C.gradedIncoming a n)).mkQ.comp (C.cyclesOneToGradedCycles a n)

theorem cyclesOneToGradedCycles_boundary (a n : ℤ)
    (x : C.spectralCycles 1 a n) (hx : x.val ∈ C.spectralBoundaries 1 a n) :
    C.cyclesOneToGradedCycles a n x ∈ LinearMap.range (C.gradedIncoming a n) := by
  obtain ⟨z,hz,b,hb,hzb⟩ := Submodule.mem_sup.mp hx
  obtain ⟨v,hv,rfl⟩ := hb
  have hva : v ∈ (C.weight (n-1)).step a := by
    change v ∈ (C.weight (n-1)).step (a+(1:ℤ)-1) at hv
    simpa only [add_sub_cancel_right] using hv
  refine ⟨gradedClass ((C.weight (n-1)).step a) ((C.weight (n-1)).step (a-1)) ⟨v,hva⟩,?_⟩
  apply Subtype.ext
  change gradedClass ((C.weight n).step a) ((C.weight n).step (a-1))
    ⟨(C.complex.d (n-1) n).hom v,_⟩ =
    gradedClass ((C.weight n).step a) ((C.weight n).step (a-1)) ⟨x.val,x.property.1⟩
  apply (Submodule.Quotient.eq _).mpr
  change (C.complex.d (n-1) n).hom v - x.val ∈ (C.weight n).step (a-1)
  rw [← hzb]
  have he : (C.complex.d (n-1) n).hom v - (z+(C.complex.d (n-1) n).hom v) = -z := by abel
  rw [he]
  exact Submodule.neg_mem _ hz

/-- E_1 to genuine graded cohomology, induced by the representative quotient map. -/
def eOneMap (a n : ℤ) : C.SpectralPage 1 a n →ₗ[K] C.GradedCohomology a n :=
  (relativeSubspace (C.spectralCycles 1 a n) (C.spectralBoundaries 1 a n)).liftQ
    (C.cyclesOneCohomologyClass a n) (by
      intro x hx
      change (LinearMap.range (C.gradedIncoming a n)).mkQ (C.cyclesOneToGradedCycles a n x) = 0
      exact (Submodule.Quotient.mk_eq_zero _).mpr (C.cyclesOneToGradedCycles_boundary a n x hx))


theorem cyclesOneCohomologyClass_eq_zero_iff (a n : ℤ) (x : C.spectralCycles 1 a n) :
    C.cyclesOneCohomologyClass a n x = 0 ↔ x.val ∈ C.spectralBoundaries 1 a n := by
  constructor
  · intro hx
    have hk : C.cyclesOneToGradedCycles a n x ∈ LinearMap.range (C.gradedIncoming a n) :=
      (Submodule.Quotient.mk_eq_zero _).mp hx
    obtain ⟨w,hw⟩ := hk
    obtain ⟨v,rfl⟩ := ((C.weight (n-1)).gradedDenominator a).mkQ_surjective w
    have he := (congrArg Subtype.val hw).symm
    change gradedClass ((C.weight n).step a) ((C.weight n).step (a-1)) ⟨x.val,x.property.1⟩ =
      gradedClass ((C.weight n).step a) ((C.weight n).step (a-1))
        ⟨(C.complex.d (n-1) n).hom v.val,_⟩ at he
    have hd := (Submodule.Quotient.eq (relativeSubspace ((C.weight n).step a)
      ((C.weight n).step (a-1)))).mp he
    apply Submodule.mem_sup.mpr
    refine ⟨x.val-(C.complex.d (n-1) n).hom v.val,hd,
      (C.complex.d (n-1) n).hom v.val,?_,sub_add_cancel _ _⟩
    refine ⟨v.val,?_,rfl⟩
    change v.val ∈ (C.weight (n-1)).step (a+1-1)
    simpa only [add_sub_cancel_right] using v.property
  · intro hx
    exact (Submodule.Quotient.mk_eq_zero _).mpr
      (C.cyclesOneToGradedCycles_boundary a n x hx)

theorem cyclesOneToGradedCycles_surjective (a n : ℤ) :
    Function.Surjective (C.cyclesOneToGradedCycles a n) := by
  intro x
  obtain ⟨v,hv⟩ := ((C.weight n).gradedDenominator a).mkQ_surjective x.val
  have hd := x.property
  change C.gradedDifferential a n (n+1) x.val = 0 at hd
  rw [← hv] at hd
  change gradedClass ((C.weight (n+1)).step a) ((C.weight (n+1)).step (a-1))
    ⟨(C.complex.d n (n+1)).hom v.val,_⟩ = 0 at hd
  have hdx := (Submodule.Quotient.mk_eq_zero
    (relativeSubspace ((C.weight (n+1)).step a) ((C.weight (n+1)).step (a-1)))).mp hd
  refine ⟨⟨v.val,v.property,hdx⟩,?_⟩
  exact Subtype.ext hv

/-- E_1 is proved equivalent to genuine graded-complex cycles modulo boundaries. -/
def eOneEquiv (a n : ℤ) : C.SpectralPage 1 a n ≃ₗ[K] C.GradedCohomology a n :=
  LinearEquiv.ofBijective (C.eOneMap a n) (by
    constructor
    · apply LinearMap.ker_eq_bot.mp
      apply bot_unique
      intro x hx
      obtain ⟨v,rfl⟩ := (relativeSubspace (C.spectralCycles 1 a n)
        (C.spectralBoundaries 1 a n)).mkQ_surjective x
      change C.cyclesOneCohomologyClass a n v = 0 at hx
      apply (Submodule.Quotient.mk_eq_zero _).mpr
      exact (C.cyclesOneCohomologyClass_eq_zero_iff a n v).mp hx
    · intro x
      obtain ⟨v,rfl⟩ := (LinearMap.range (C.gradedIncoming a n)).mkQ_surjective x
      obtain ⟨w,hw⟩ := C.cyclesOneToGradedCycles_surjective a n v
      refine ⟨gradedClass (C.spectralCycles 1 a n) (C.spectralBoundaries 1 a n) w,?_⟩
      change (LinearMap.range (C.gradedIncoming a n)).mkQ (C.cyclesOneToGradedCycles a n w) =
        (LinearMap.range (C.gradedIncoming a n)).mkQ v
      rw [hw])


/-- The E_1 comparison with mathlib's actual short-complex homology object. -/
def eOneShortComplexHomologyIso (a n : ℤ) :
    ModuleCat.of K (C.SpectralPage 1 a n) ≅
      ((C.weightGraded a).sc' (n-1) n (n+1)).homology :=
  (C.eOneEquiv a n).toModuleIso ≪≫
    (((C.weightGraded a).sc' (n-1) n (n+1)).moduleCatHomologyIso).symm

/-- The E_1 comparison with mathlib's genuine graded cochain-complex homology. -/
def eOneComplexHomologyIso (a n : ℤ) :
    ModuleCat.of K (C.SpectralPage 1 a n) ≅ (C.weightGraded a).homology n :=
  C.eOneShortComplexHomologyIso a n ≪≫
    ((C.weightGraded a).homologyIsoSc' (n-1) n (n+1) (by simp) (by simp)).symm


/-- All-degree differential for the genuine E_0 column complex. -/
def eZeroDifferential (a i j : ℤ) : C.SpectralPage 0 a i →ₗ[K] C.SpectralPage 0 a j :=
  gradedMap (C.spectralCycles 0 a i) (C.spectralBoundaries 0 a i)
    (C.spectralCycles 0 a j) (C.spectralBoundaries 0 a j) (C.complex.d i j).hom
    (fun x hx => by
      rw [C.spectralCycles_zero] at hx ⊢
      exact C.weight_preserves i j a ⟨x,hx,rfl⟩)
    (fun x hx => by
      rw [C.spectralBoundaries_zero] at hx ⊢
      exact C.weight_preserves i j (a-1) ⟨x,hx,rfl⟩)

theorem eZeroDifferential_square_zero (a i j k : ℤ) :
    (C.eZeroDifferential a j k).comp (C.eZeroDifferential a i j) = 0 := by
  apply LinearMap.ext
  intro x
  obtain ⟨v,rfl⟩ := (relativeSubspace (C.spectralCycles 0 a i)
    (C.spectralBoundaries 0 a i)).mkQ_surjective x
  change gradedClass (C.spectralCycles 0 a k) (C.spectralBoundaries 0 a k)
    ⟨(C.complex.d j k).hom ((C.complex.d i j).hom v.val),_⟩ = 0
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  have hz := congrArg (fun t : C.complex.X i ⟶ C.complex.X k => t.hom v.val)
    (C.complex.d_comp_d i j k)
  change (C.complex.d j k).hom ((C.complex.d i j).hom v.val) = 0 at hz
  change (C.complex.d j k).hom ((C.complex.d i j).hom v.val) ∈ C.spectralBoundaries 0 a k
  rw [hz]
  exact Submodule.zero_mem _

def eZeroComplex (a : ℤ) : CochainComplex (ModuleCat.{u} K) ℤ where
  X i := ModuleCat.of K (C.SpectralPage 0 a i)
  d i j := ModuleCat.ofHom (C.eZeroDifferential a i j)
  shape i j hij := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    obtain ⟨v,rfl⟩ := (relativeSubspace (C.spectralCycles 0 a i)
      (C.spectralBoundaries 0 a i)).mkQ_surjective x
    change gradedClass (C.spectralCycles 0 a j) (C.spectralBoundaries 0 a j)
      ⟨(C.complex.d i j).hom v.val,_⟩ = 0
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    change (C.complex.d i j).hom v.val ∈ C.spectralBoundaries 0 a j
    rw [C.complex.shape i j hij]
    exact Submodule.zero_mem _
  d_comp_d' i j k _ _ := by
    apply ModuleCat.hom_ext
    exact C.eZeroDifferential_square_zero a i j k

theorem eZeroMap_differential (a i j : ℤ) :
    (C.eZeroMap a j).comp (C.eZeroDifferential a i j) =
      (C.gradedDifferential a i j).comp (C.eZeroMap a i) := by
  apply LinearMap.ext
  intro x
  obtain ⟨v,rfl⟩ := (relativeSubspace (C.spectralCycles 0 a i)
    (C.spectralBoundaries 0 a i)).mkQ_surjective x
  rfl

/-- E_0 is isomorphic as an actual mathlib cochain complex to the weight graded complex. -/
def eZeroComplexIso (a : ℤ) : C.eZeroComplex a ≅ C.weightGraded a :=
  HomologicalComplex.Hom.isoOfComponents (fun i => (C.eZeroEquiv a i).toModuleIso)
    (by
      intro i j _
      apply ModuleCat.hom_ext
      exact (C.eZeroMap_differential a i j).symm)


theorem incoming_preserves_cycles (r : ℕ) (a n : ℤ)
    (x : C.complex.X (n-1)) (hx : x ∈ C.spectralCycles r (a+(r:ℤ)) (n-1)) :
    (C.complex.d (n-1) n).hom x ∈ C.spectralCycles r a n := by
  have hdx : (C.complex.d (n-1) n).hom x ∈ (C.weight n).step a := by
    have h := hx.2
    change (C.complex.d (n-1) (n-1+1)).hom x ∈ (C.weight (n-1+1)).step (a+(r:ℤ)-(r:ℤ)) at h
    rw [show n-1+1=n by omega,show a+(r:ℤ)-(r:ℤ)=a by omega] at h
    exact h
  refine ⟨hdx,?_⟩
  change (C.complex.d n (n+1)).hom ((C.complex.d (n-1) n).hom x) ∈ (C.weight (n+1)).step (a-(r:ℤ))
  have hz := congrArg (fun t : C.complex.X (n-1) ⟶ C.complex.X (n+1) => t.hom x)
    (C.complex.d_comp_d (n-1) n (n+1))
  change (C.complex.d n (n+1)).hom ((C.complex.d (n-1) n).hom x) = 0 at hz
  rw [hz]
  exact Submodule.zero_mem _

theorem incoming_preserves_boundaries (r : ℕ) (a n : ℤ)
    (x : C.complex.X (n-1)) (hx : x ∈ C.spectralBoundaries r (a+(r:ℤ)) (n-1)) :
    (C.complex.d (n-1) n).hom x ∈ C.spectralBoundaries r a n := by
  obtain ⟨z,hz,b,hb,hzb⟩ := Submodule.mem_sup.mp hx
  obtain ⟨v,hv,rfl⟩ := hb
  rw [← hzb,map_add]
  have hzz := congrArg (fun t : C.complex.X (n-1-1) ⟶ C.complex.X n => t.hom v)
    (C.complex.d_comp_d (n-1-1) (n-1) n)
  change (C.complex.d (n-1) n).hom ((C.complex.d (n-1-1) (n-1)).hom v) = 0 at hzz
  rw [hzz,add_zero]
  exact Submodule.mem_sup_right ⟨z,hz,rfl⟩

/-- The preceding page differential, written without a total-degree arithmetic cast. -/
def spectralIncoming (r : ℕ) (a n : ℤ) :
    C.SpectralPage r (a+(r:ℤ)) (n-1) →ₗ[K] C.SpectralPage r a n :=
  gradedMap (C.spectralCycles r (a+(r:ℤ)) (n-1))
    (C.spectralBoundaries r (a+(r:ℤ)) (n-1))
    (C.spectralCycles r a n) (C.spectralBoundaries r a n) (C.complex.d (n-1) n).hom
    (C.incoming_preserves_cycles r a n) (C.incoming_preserves_boundaries r a n)

theorem spectralDifferential_comp_incoming (r : ℕ) (a n : ℤ) :
    (C.spectralDifferential r a n).comp (C.spectralIncoming r a n) = 0 := by
  apply LinearMap.ext
  intro x
  obtain ⟨v,rfl⟩ := (relativeSubspace (C.spectralCycles r (a+(r:ℤ)) (n-1))
    (C.spectralBoundaries r (a+(r:ℤ)) (n-1))).mkQ_surjective x
  change gradedClass (C.spectralCycles r (a-(r:ℤ)) (n+1))
    (C.spectralBoundaries r (a-(r:ℤ)) (n+1))
    ⟨(C.complex.d n (n+1)).hom ((C.complex.d (n-1) n).hom v.val),_⟩ = 0
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  have hz := congrArg (fun t : C.complex.X (n-1) ⟶ C.complex.X (n+1) => t.hom v.val)
    (C.complex.d_comp_d (n-1) n (n+1))
  change (C.complex.d n (n+1)).hom ((C.complex.d (n-1) n).hom v.val) = 0 at hz
  change (C.complex.d n (n+1)).hom ((C.complex.d (n-1) n).hom v.val) ∈
    C.spectralBoundaries r (a-(r:ℤ)) (n+1)
  rw [hz]
  exact Submodule.zero_mem _

abbrev pageCycles (r : ℕ) (a n : ℤ) := LinearMap.ker (C.spectralDifferential r a n)

def pageIncomingToCycles (r : ℕ) (a n : ℤ) :
    C.SpectralPage r (a+(r:ℤ)) (n-1) →ₗ[K] C.pageCycles r a n :=
  (C.spectralIncoming r a n).codRestrict _ (fun x => by
    change (C.spectralDifferential r a n) (C.spectralIncoming r a n x) = 0
    exact congrArg (fun l => l x) (C.spectralDifferential_comp_incoming r a n))

abbrev PageCohomology (r : ℕ) (a n : ℤ) :=
  C.pageCycles r a n ⧸ LinearMap.range (C.pageIncomingToCycles r a n)

theorem spectralCycles_succ_le (r : ℕ) (a n : ℤ) :
    C.spectralCycles (r+1) a n ≤ C.spectralCycles r a n := by
  intro x hx
  refine ⟨hx.1,?_⟩
  exact (C.weight (n+1)).monotone (by omega) hx.2

def nextCyclesToPageCycles (r : ℕ) (a n : ℤ) :
    C.spectralCycles (r+1) a n →ₗ[K] C.pageCycles r a n :=
  ((gradedClass (C.spectralCycles r a n) (C.spectralBoundaries r a n)).comp
    (numeratorMap (C.spectralCycles (r+1) a n) (C.spectralCycles r a n) LinearMap.id
      (fun _ hx => C.spectralCycles_succ_le r a n hx))).codRestrict _ (fun x => by
        change gradedClass (C.spectralCycles r (a-(r:ℤ)) (n+1))
          (C.spectralBoundaries r (a-(r:ℤ)) (n+1))
          ⟨(C.complex.d n (n+1)).hom x.val,_⟩ = 0
        apply (Submodule.Quotient.mk_eq_zero _).mpr
        apply Submodule.mem_sup_left
        change (C.complex.d n (n+1)).hom x.val ∈ (C.weight (n+1)).step (a-(r:ℤ)-1)
        have hx := x.property.2
        change (C.complex.d n (n+1)).hom x.val ∈ (C.weight (n+1)).step (a-((r+1:ℕ):ℤ)) at hx
        simpa only [Nat.cast_add,Nat.cast_one,sub_add_eq_sub_sub] using hx)

def nextCyclesCohomologyClass (r : ℕ) (a n : ℤ) :
    C.spectralCycles (r+1) a n →ₗ[K] C.PageCohomology r a n :=
  (LinearMap.range (C.pageIncomingToCycles r a n)).mkQ.comp (C.nextCyclesToPageCycles r a n)


theorem nextCyclesToPageCycles_surjective (r : ℕ) (a n : ℤ) :
    Function.Surjective (C.nextCyclesToPageCycles r a n) := by
  intro x
  obtain ⟨v,hv⟩ := (relativeSubspace (C.spectralCycles r a n)
    (C.spectralBoundaries r a n)).mkQ_surjective x.val
  have hd := x.property
  change C.spectralDifferential r a n x.val = 0 at hd
  rw [← hv] at hd
  change gradedClass (C.spectralCycles r (a-(r:ℤ)) (n+1))
    (C.spectralBoundaries r (a-(r:ℤ)) (n+1))
    ⟨(C.complex.d n (n+1)).hom v.val,_⟩ = 0 at hd
  have hdb := (Submodule.Quotient.mk_eq_zero
    (relativeSubspace (C.spectralCycles r (a-(r:ℤ)) (n+1))
      (C.spectralBoundaries r (a-(r:ℤ)) (n+1)))).mp hd
  change (C.complex.d n (n+1)).hom v.val ∈ C.spectralBoundaries r (a-(r:ℤ)) (n+1) at hdb
  unfold spectralBoundaries at hdb
  rw [show n+1-1=n by omega,show a-(r:ℤ)+(r:ℤ)-1=a-1 by omega] at hdb
  obtain ⟨u,hu,b,hb,hub⟩ := Submodule.mem_sup.mp hdb
  obtain ⟨z,hz,rfl⟩ := hb
  have hzW : z ∈ (C.weight n).step a := (C.weight n).monotone (by omega) hz
  have hy : v.val-z ∈ C.spectralCycles (r+1) a n := by
    refine ⟨Submodule.sub_mem _ v.property.1 hzW,?_⟩
    change (C.complex.d n (n+1)).hom (v.val-z) ∈ (C.weight (n+1)).step (a-((r+1:ℕ):ℤ))
    rw [map_sub,← hub]
    have he : u+(C.complex.d n (n+1)).hom z-(C.complex.d n (n+1)).hom z=u := by abel
    rw [he]
    have hi : a-((r+1:ℕ):ℤ)=a-(r:ℤ)-1 := by omega
    rw [hi]
    exact hu
  refine ⟨⟨v.val-z,hy⟩,?_⟩
  apply Subtype.ext
  change gradedClass (C.spectralCycles r a n) (C.spectralBoundaries r a n)
    ⟨v.val-z,_⟩ = x.val
  rw [← hv]
  apply (Submodule.Quotient.eq _).mpr
  change v.val-z-v.val ∈ C.spectralBoundaries r a n
  have he : v.val-z-v.val=-z := by abel
  rw [he]
  exact Submodule.mem_sup_left (Submodule.neg_mem _ hz)


theorem nextCyclesCohomologyClass_eq_zero_iff (r : ℕ) (a n : ℤ)
    (x : C.spectralCycles (r+1) a n) :
    C.nextCyclesCohomologyClass r a n x = 0 ↔
      x.val ∈ C.spectralBoundaries (r+1) a n := by
  constructor
  · intro hx
    have hk : C.nextCyclesToPageCycles r a n x ∈ LinearMap.range (C.pageIncomingToCycles r a n) :=
      (Submodule.Quotient.mk_eq_zero _).mp hx
    obtain ⟨w,hw⟩ := hk
    obtain ⟨v,rfl⟩ := (relativeSubspace (C.spectralCycles r (a+(r:ℤ)) (n-1))
      (C.spectralBoundaries r (a+(r:ℤ)) (n-1))).mkQ_surjective w
    have he := (congrArg Subtype.val hw).symm
    change gradedClass (C.spectralCycles r a n) (C.spectralBoundaries r a n)
      ⟨x.val,_⟩ = gradedClass (C.spectralCycles r a n) (C.spectralBoundaries r a n)
        ⟨(C.complex.d (n-1) n).hom v.val,_⟩ at he
    have hd := (Submodule.Quotient.eq (relativeSubspace (C.spectralCycles r a n)
      (C.spectralBoundaries r a n))).mp he
    change x.val-(C.complex.d (n-1) n).hom v.val ∈ C.spectralBoundaries r a n at hd
    obtain ⟨z,hz,b,hb,hzb⟩ := Submodule.mem_sup.mp hd
    obtain ⟨u,hu,rfl⟩ := hb
    have huW : u ∈ (C.weight (n-1)).step (a+(r:ℤ)) :=
      (C.weight (n-1)).monotone (by omega) hu
    have hvu := Submodule.add_mem ((C.weight (n-1)).step (a+(r:ℤ))) v.property.1 huW
    apply Submodule.mem_sup.mpr
    refine ⟨z,hz,(C.complex.d (n-1) n).hom (v.val+u),?_,?_⟩
    · refine ⟨v.val+u,?_,rfl⟩
      change v.val+u ∈ (C.weight (n-1)).step (a+((r+1:ℕ):ℤ)-1)
      rw [show a+((r+1:ℕ):ℤ)-1=a+(r:ℤ) by omega]
      exact hvu
    · rw [map_add]
      have h := hzb
      change z+(C.complex.d (n-1) n).hom u=x.val-(C.complex.d (n-1) n).hom v.val at h
      calc
        z+((C.complex.d (n-1) n).hom v.val+(C.complex.d (n-1) n).hom u) =
            (z+(C.complex.d (n-1) n).hom u)+(C.complex.d (n-1) n).hom v.val := by abel
        _ = (x.val-(C.complex.d (n-1) n).hom v.val)+(C.complex.d (n-1) n).hom v.val := by rw [h]
        _ = x.val := sub_add_cancel _ _
  · intro hx
    obtain ⟨z,hz,b,hb,hzb⟩ := Submodule.mem_sup.mp hx
    obtain ⟨v,hv,rfl⟩ := hb
    have hvW : v ∈ (C.weight (n-1)).step (a+(r:ℤ)) := by
      change v ∈ (C.weight (n-1)).step (a+((r+1:ℕ):ℤ)-1) at hv
      rw [show a+((r+1:ℕ):ℤ)-1=a+(r:ℤ) by omega] at hv
      exact hv
    have hzW : z ∈ (C.weight n).step a := (C.weight n).monotone (by omega) hz
    have hdv : (C.complex.d (n-1) n).hom v ∈ (C.weight n).step a := by
      have h := Submodule.sub_mem ((C.weight n).step a) x.property.1 hzW
      rw [← hzb] at h
      have he : z+(C.complex.d (n-1) n).hom v-z=(C.complex.d (n-1) n).hom v := by abel
      rwa [he] at h
    have hvc : v ∈ C.spectralCycles r (a+(r:ℤ)) (n-1) := by
      refine ⟨hvW,?_⟩
      change (C.complex.d (n-1) (n-1+1)).hom v ∈ (C.weight (n-1+1)).step (a+(r:ℤ)-(r:ℤ))
      rw [show n-1+1=n by omega,show a+(r:ℤ)-(r:ℤ)=a by omega]
      exact hdv
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    refine ⟨gradedClass (C.spectralCycles r (a+(r:ℤ)) (n-1))
      (C.spectralBoundaries r (a+(r:ℤ)) (n-1)) ⟨v,hvc⟩,?_⟩
    apply Subtype.ext
    change gradedClass (C.spectralCycles r a n) (C.spectralBoundaries r a n)
      ⟨(C.complex.d (n-1) n).hom v,_⟩ =
      gradedClass (C.spectralCycles r a n) (C.spectralBoundaries r a n) ⟨x.val,_⟩
    apply (Submodule.Quotient.eq _).mpr
    change (C.complex.d (n-1) n).hom v-x.val ∈ C.spectralBoundaries r a n
    rw [← hzb]
    have he : (C.complex.d (n-1) n).hom v-(z+(C.complex.d (n-1) n).hom v)=-z := by abel
    rw [he]
    exact Submodule.mem_sup_left (Submodule.neg_mem _ hz)

/-- The next-page map is induced by genuine cycles and annihilates precisely next boundaries. -/
def nextPageToCohomology (r : ℕ) (a n : ℤ) :
    C.SpectralPage (r+1) a n →ₗ[K] C.PageCohomology r a n :=
  (relativeSubspace (C.spectralCycles (r+1) a n) (C.spectralBoundaries (r+1) a n)).liftQ
    (C.nextCyclesCohomologyClass r a n) (by
      intro x hx
      exact (C.nextCyclesCohomologyClass_eq_zero_iff r a n x).mpr hx)

/-- Full page recursion, proved by actual representative lifting and denominator comparison. -/
def nextPageEquiv (r : ℕ) (a n : ℤ) :
    C.SpectralPage (r+1) a n ≃ₗ[K] C.PageCohomology r a n :=
  LinearEquiv.ofBijective (C.nextPageToCohomology r a n) (by
    constructor
    · apply LinearMap.ker_eq_bot.mp
      apply bot_unique
      intro x hx
      obtain ⟨v,rfl⟩ := (relativeSubspace (C.spectralCycles (r+1) a n)
        (C.spectralBoundaries (r+1) a n)).mkQ_surjective x
      change C.nextCyclesCohomologyClass r a n v=0 at hx
      apply (Submodule.Quotient.mk_eq_zero _).mpr
      exact (C.nextCyclesCohomologyClass_eq_zero_iff r a n v).mp hx
    · intro x
      obtain ⟨v,rfl⟩ := (LinearMap.range (C.pageIncomingToCycles r a n)).mkQ_surjective x
      obtain ⟨w,hw⟩ := C.nextCyclesToPageCycles_surjective r a n v
      refine ⟨gradedClass (C.spectralCycles (r+1) a n) (C.spectralBoundaries (r+1) a n) w,?_⟩
      change (LinearMap.range (C.pageIncomingToCycles r a n)).mkQ (C.nextCyclesToPageCycles r a n w)=
        (LinearMap.range (C.pageIncomingToCycles r a n)).mkQ v
      rw [hw])


/-- The actual adjacent page differentials as a mathlib short complex. -/
def pageShortComplex (r : ℕ) (a n : ℤ) : ShortComplex (ModuleCat.{u} K) :=
  ShortComplex.mk (ModuleCat.ofHom (C.spectralIncoming r a n))
    (ModuleCat.ofHom (C.spectralDifferential r a n))
    (by apply ModuleCat.hom_ext; exact C.spectralDifferential_comp_incoming r a n)

/-- Full page recursion expressed using mathlib's genuine homology object. -/
def nextPageHomologyIso (r : ℕ) (a n : ℤ) :
    ModuleCat.of K (C.SpectralPage (r+1) a n) ≅ (C.pageShortComplex r a n).homology :=
  (C.nextPageEquiv r a n).toModuleIso ≪≫ (C.pageShortComplex r a n).moduleCatHomologyIso.symm


end CodexAIGC.MixedHodge.WeightedCochainComplex

namespace CodexAIGC.MixedHodge.FilteredRationalCochainComplex

@[simp] theorem toWeighted_spectralCycles (C : FilteredRationalCochainComplex.{u}) (r : ℕ) (a n : ℤ) :
    C.toWeighted.spectralCycles r a n=C.spectralCycles r a n := rfl

@[simp] theorem toWeighted_spectralBoundaries (C : FilteredRationalCochainComplex.{u}) (r : ℕ) (a n : ℤ) :
    C.toWeighted.spectralBoundaries r a n=C.spectralBoundaries r a n := rfl

@[simp] theorem toWeighted_spectralDifferential (C : FilteredRationalCochainComplex.{u}) (r : ℕ) (a n : ℤ) :
    C.toWeighted.spectralDifferential r a n=C.spectralDifferential r a n := rfl

end CodexAIGC.MixedHodge.FilteredRationalCochainComplex

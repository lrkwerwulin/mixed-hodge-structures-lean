import CodexAIGCMixedTensor
import CodexAIGCPureDualHodgeNumbers
import CodexAIGCPureToMixed

/-! Actual rational mixed duals, annihilator filtrations, and transposition. -/
noncomputable section
open scoped TensorProduct DirectSum
set_option backward.isDefEq.respectTransparency false

namespace CodexAIGC.MixedHodge
open Complexification

section GradedDual
variable {K M : Type*} [Field K] [AddCommGroup M] [Module K M]

/-- Restriction of an annihilating functional to the genuine subspace quotient. -/
def annihilatorGradedPairing (P Q : Submodule K M) :
    Q.dualAnnihilator →ₗ[K] Module.Dual K (GradedQuotient P Q) where
  toFun a := (relativeSubspace P Q).liftQ (a.val.comp P.subtype) (by
    intro x hx
    exact (Submodule.mem_dualAnnihilator a.val).mp a.property x.val hx)
  map_add' a b := by ext x; rfl
  map_smul' c a := by ext x; rfl

@[simp] theorem annihilatorGradedPairing_class (P Q : Submodule K M)
    (a : Q.dualAnnihilator) (x : P) : annihilatorGradedPairing P Q a (gradedClass P Q x) = a.val x.val := rfl

theorem annihilatorGradedPairing_eq_zero (P Q : Submodule K M)
    (a : Q.dualAnnihilator) (ha : a.val ∈ P.dualAnnihilator) :
    annihilatorGradedPairing P Q a = 0 := by
  apply LinearMap.ext
  intro x
  induction x using Submodule.Quotient.induction_on with
  | _ x =>
    change a.val x.val = 0
    exact (Submodule.mem_dualAnnihilator a.val).mp ha x.val x.property

def quotientDualLift {A B : Type*} [AddCommGroup A] [Module K A]
    [AddCommGroup B] [Module K B] (N : Submodule K A)
    (f : A →ₗ[K] Module.Dual K B) (h : N ≤ LinearMap.ker f) :
    (A ⧸ N) →ₗ[K] Module.Dual K B := N.liftQ f h

theorem annihilatorGradedPairing_kernel (P Q : Submodule K M) :
    relativeSubspace Q.dualAnnihilator P.dualAnnihilator ≤
      LinearMap.ker (annihilatorGradedPairing P Q) := by
  intro a ha
  rw [LinearMap.mem_ker]
  exact annihilatorGradedPairing_eq_zero P Q a ha

/-- The actual quotient of the two annihilators maps canonically to the dual graded quotient. -/
def annihilatorGradedMap (P Q : Submodule K M) :=
  quotientDualLift (K := K) (A := Q.dualAnnihilator) (B := GradedQuotient P Q)
    (relativeSubspace Q.dualAnnihilator P.dualAnnihilator)
    (annihilatorGradedPairing P Q) (annihilatorGradedPairing_kernel P Q)

@[simp] theorem annihilatorGradedMap_class (P Q : Submodule K M)
    (a : Q.dualAnnihilator) (x : P) :
    annihilatorGradedMap P Q (gradedClass Q.dualAnnihilator P.dualAnnihilator a)
      (gradedClass P Q x) = a.val x.val := rfl

theorem annihilatorGradedMap_injective (P Q : Submodule K M) :
    Function.Injective (annihilatorGradedMap P Q) := by
  apply LinearMap.ker_eq_bot.mp
  apply eq_bot_iff.mpr
  intro z hz
  change z=0
  induction z using Submodule.Quotient.induction_on with
  | _ a =>
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    change a.val ∈ P.dualAnnihilator
    rw [Submodule.mem_dualAnnihilator]
    intro x hx
    exact congrArg (fun t => t (gradedClass P Q ⟨x,hx⟩)) hz

theorem annihilatorGradedMap_surjective (P Q : Submodule K M) (hQP : Q ≤ P) :
    Function.Surjective (annihilatorGradedMap P Q) := by
  intro b
  let a := Subspace.dualLift P (b.comp (gradedClass P Q))
  have haP : P.dualRestrict a = b.comp (gradedClass P Q) := Subspace.dualRestrict_leftInverse P _
  have haQ : a ∈ Q.dualAnnihilator := by
    rw [Submodule.mem_dualAnnihilator]
    intro x hx
    have hzero : gradedClass P Q ⟨x,hQP hx⟩=0 := (Submodule.Quotient.mk_eq_zero _).mpr hx
    have h := congrArg (fun t => t ⟨x,hQP hx⟩) haP
    change a x = b (gradedClass P Q ⟨x,hQP hx⟩) at h
    simpa only [hzero, map_zero] using h
  refine ⟨gradedClass Q.dualAnnihilator P.dualAnnihilator ⟨a,haQ⟩, ?_⟩
  apply LinearMap.ext
  intro x
  induction x using Submodule.Quotient.induction_on with
  | _ x => exact congrArg (fun t => t x) haP

/-- Canonical duality for the genuine subspace quotient, over any field. -/
def annihilatorGradedEquiv (P Q : Submodule K M) (hQP : Q ≤ P) :
    GradedQuotient Q.dualAnnihilator P.dualAnnihilator ≃ₗ[K] Module.Dual K (GradedQuotient P Q) :=
  LinearEquiv.ofBijective (annihilatorGradedMap P Q)
    ⟨annihilatorGradedMap_injective P Q, annihilatorGradedMap_surjective P Q hQP⟩

@[simp] theorem annihilatorGradedEquiv_class (P Q : Submodule K M) (hQP : Q ≤ P)
    (a : Q.dualAnnihilator) (x : P) :
    annihilatorGradedEquiv P Q hQP (gradedClass Q.dualAnnihilator P.dualAnnihilator a)
      (gradedClass P Q x) = a.val x.val := rfl

theorem annihilatorGradedEquiv_filtration (P Q F : Submodule K M) (hQP : Q ≤ P) :
    (((F.dualAnnihilator.comap Q.dualAnnihilator.subtype).map
      (gradedClass Q.dualAnnihilator P.dualAnnihilator)).map
        (annihilatorGradedEquiv P Q hQP).toLinearMap) =
      ((F.comap P.subtype).map (gradedClass P Q)).dualAnnihilator := by
  ext b
  constructor
  · intro hb
    rcases Submodule.mem_map.mp hb with ⟨z, hz, rfl⟩
    rcases Submodule.mem_map.mp hz with ⟨a, ha, rfl⟩
    rw [Submodule.mem_dualAnnihilator]
    intro x hx
    rcases Submodule.mem_map.mp hx with ⟨y, hy, rfl⟩
    exact (Submodule.mem_dualAnnihilator a.val).mp ha y.val hy
  · intro hb
    obtain ⟨z, rfl⟩ := (annihilatorGradedEquiv P Q hQP).surjective b
    induction z using Submodule.Quotient.induction_on with
    | _ a =>
      have ha : a.val ∈ (F ⊓ P).dualAnnihilator := by
        rw [Submodule.mem_dualAnnihilator]
        intro x hx
        exact (Submodule.mem_dualAnnihilator _).mp hb (gradedClass P Q ⟨x, hx.2⟩)
          (Submodule.mem_map.mpr ⟨⟨x, hx.2⟩, hx.1, rfl⟩)
      rw [Subspace.dualAnnihilator_inf_eq, Submodule.mem_sup] at ha
      rcases ha with ⟨c, hc, d, hd, hcd⟩
      have hcQ : c ∈ Q.dualAnnihilator := by
        have hdQ := Submodule.dualAnnihilator_anti hQP hd
        have h : c = a.val - d := by rw [← hcd]; abel
        rw [h]
        exact Q.dualAnnihilator.sub_mem a.property hdQ
      refine Submodule.mem_map.mpr ⟨gradedClass Q.dualAnnihilator P.dualAnnihilator ⟨c, hcQ⟩,
        Submodule.mem_map.mpr ⟨⟨c, hcQ⟩, hc, rfl⟩, ?_⟩
      apply congrArg (annihilatorGradedEquiv P Q hQP)
      apply (Submodule.Quotient.eq _).mpr
      change c - a.val ∈ P.dualAnnihilator
      have h : c - a.val = -d := by rw [← hcd]; abel
      rw [h]
      exact P.dualAnnihilator.neg_mem hd

end GradedDual

variable {V U : Type*} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
  [AddCommGroup U] [Module ℚ U] [FiniteDimensional ℚ U]

/-- Flat scalar extension identifies the actual rational annihilator with the
complex annihilator under the canonical dual comparison. -/
theorem dualAnnihilator_baseChange (P : Submodule ℚ V) :
    P.dualAnnihilator.baseChange ℂ = rationalDualAnnihilator (P.baseChange ℂ) := by
  rw [← P.dualRestrict_ker_eq_dualAnnihilator]
  change LinearMap.range ((LinearMap.ker P.dualRestrict).subtype.baseChange ℂ) = _
  rw [rational_kernel_embedding_range]
  ext a
  rw [LinearMap.mem_ker, mem_rationalDualAnnihilator]
  constructor
  · intro ha x hx
    obtain ⟨t, rfl⟩ := hx
    have h := dualComplexificationEquiv_naturality P.subtype a t
    change dualComplexificationEquiv (P.dualRestrict.baseChange ℂ a) t = _ at h
    rw [ha, map_zero, LinearMap.zero_apply] at h
    exact h.symm
  · intro ha
    apply dualComplexificationEquiv.injective
    rw [map_zero]
    apply LinearMap.ext
    intro t
    change dualComplexificationEquiv (P.subtype.dualMap.baseChange ℂ a) t = 0
    rw [dualComplexificationEquiv_naturality]
    exact ha _ ⟨t, rfl⟩

/-- Reverse-index annihilator weight filtration on the actual rational dual. -/
def IncreasingFiltration.dualWeight (W : IncreasingFiltration ℚ V) :
    IncreasingFiltration ℚ (Module.Dual ℚ V) where
  step n := (W.step (-n-1)).dualAnnihilator
  monotone := by
    intro n m hnm
    exact Submodule.dualAnnihilator_anti (W.monotone (by omega))
  bounded := by
    obtain ⟨a,b,ha,hb⟩ := W.bounded
    refine ⟨-b-1,-a-1,?_,?_⟩
    · simp only [show -(-b-1)-1=b by omega, hb, Submodule.dualAnnihilator_top]
    · simp only [show -(-a-1)-1=a by omega, ha, Submodule.dualAnnihilator_bot]

/-- Hodge annihilator filtration on the actual complexified rational dual. -/
def DecreasingFiltration.dualHodge (F : DecreasingFiltration ℂ (Carrier V)) :
    DecreasingFiltration ℂ (Carrier (Module.Dual ℚ V)) where
  step p := rationalDualAnnihilator (F.step (1-p))
  antitone := by
    intro p q hpq
    exact Submodule.comap_mono (Submodule.dualAnnihilator_anti (F.antitone (by omega)))
  bounded := by
    obtain ⟨a,b,ha,hb⟩ := F.bounded
    refine ⟨1-b,1-a,?_,?_⟩
    · simp [rationalDualAnnihilator, hb]
    · simp [rationalDualAnnihilator, ha, LinearEquiv.ker]

omit [FiniteDimensional ℚ V] in
@[simp] theorem IncreasingFiltration.dualWeight_step (W : IncreasingFiltration ℚ V) (n : ℤ) :
    W.dualWeight.step n = (W.step (-n-1)).dualAnnihilator := rfl

theorem IncreasingFiltration.dualWeight_complex_step (W : IncreasingFiltration ℚ V) (n : ℤ) :
    W.dualWeight.complexify.step n = rationalDualAnnihilator (W.complexify.step (-n-1)) :=
  dualAnnihilator_baseChange _

@[simp] theorem DecreasingFiltration.dualHodge_step (F : DecreasingFiltration ℂ (Carrier V)) (p : ℤ) :
    F.dualHodge.step p = rationalDualAnnihilator (F.step (1-p)) := rfl

def IncreasingFiltration.dualGradedEquiv (W : IncreasingFiltration ℚ V) (n : ℤ) :
    W.dualWeight.Graded n ≃ₗ[ℚ] Module.Dual ℚ (W.Graded (-n)) := by
  change GradedQuotient (W.step (-n-1)).dualAnnihilator
    (W.step (-(n-1)-1)).dualAnnihilator ≃ₗ[ℚ]
      Module.Dual ℚ (GradedQuotient (W.step (-n)) (W.step (-n-1)))
  rw [show -(n-1)-1 = -n by omega]
  exact annihilatorGradedEquiv _ _ (W.monotone (by omega))

def complexDualGradedComparison (P Q : Submodule ℚ V) (hQP : Q ≤ P) :=
  ((annihilatorGradedEquiv P Q hQP).baseChange ℚ ℂ _ _).trans dualComplexificationEquiv

theorem complexDualGradedComparison_pairing (P Q : Submodule ℚ V) (hQP : Q ≤ P)
    (a : Carrier Q.dualAnnihilator) (y : Carrier P) :
    complexDualGradedComparison P Q hQP
      (complexGradedProjection Q.dualAnnihilator P.dualAnnihilator a)
      (complexGradedProjection P Q y) =
      dualComplexificationEquiv (Q.dualAnnihilator.subtype.baseChange ℂ a)
        (P.subtype.baseChange ℂ y) := by
  induction a using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp [map_add, ha, hb]
  | tmul z a =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul w y =>
      simp [complexDualGradedComparison, complexGradedProjection_tmul,
        LinearEquiv.baseChange_tmul, dualComplexificationEquiv_tmul_apply]

theorem complexDualGradedComparison_filtration (P Q : Submodule ℚ V) (hQP : Q ≤ P)
    (F : Submodule ℂ (Carrier V)) :
    (((rationalDualAnnihilator F).comap (Q.dualAnnihilator.subtype.baseChange ℂ)).map
      (complexGradedProjection Q.dualAnnihilator P.dualAnnihilator)).map
        (complexDualGradedComparison P Q hQP).toLinearMap =
      ((F.comap (P.subtype.baseChange ℂ)).map (complexGradedProjection P Q)).dualAnnihilator := by
  ext b
  constructor
  · intro hb
    rcases Submodule.mem_map.mp hb with ⟨z, hz, rfl⟩
    rcases Submodule.mem_map.mp hz with ⟨a, ha, rfl⟩
    rw [Submodule.mem_dualAnnihilator]
    intro x hx
    rcases Submodule.mem_map.mp hx with ⟨y, hy, rfl⟩
    change complexDualGradedComparison P Q hQP
      (complexGradedProjection Q.dualAnnihilator P.dualAnnihilator a)
      (complexGradedProjection P Q y) = 0
    rw [complexDualGradedComparison_pairing]
    exact (mem_rationalDualAnnihilator _ _).mp ha _ hy
  · intro hb
    obtain ⟨z, rfl⟩ := (complexDualGradedComparison P Q hQP).surjective b
    obtain ⟨a, rfl⟩ := complexGradedProjection_surjective Q.dualAnnihilator P.dualAnnihilator z
    let v := dualComplexificationEquiv (Q.dualAnnihilator.subtype.baseChange ℂ a)
    have hvQ : v ∈ (Q.baseChange ℂ).dualAnnihilator := by
      have ha : Q.dualAnnihilator.subtype.baseChange ℂ a ∈ Q.dualAnnihilator.baseChange ℂ := ⟨a, rfl⟩
      rw [dualAnnihilator_baseChange] at ha
      exact ha
    have hv : v ∈ (F ⊓ P.baseChange ℂ).dualAnnihilator := by
      rw [Submodule.mem_dualAnnihilator]
      intro x hx
      obtain ⟨y, rfl⟩ := hx.2
      have h := (Submodule.mem_dualAnnihilator _).mp hb (complexGradedProjection P Q y)
        (Submodule.mem_map.mpr ⟨y, hx.1, rfl⟩)
      simpa only [complexDualGradedComparison_pairing] using h
    rw [Subspace.dualAnnihilator_inf_eq, Submodule.mem_sup] at hv
    rcases hv with ⟨c, hc, d, hd, hcd⟩
    have hcQ : c ∈ (Q.baseChange ℂ).dualAnnihilator := by
      have hdQ := Submodule.dualAnnihilator_anti (Submodule.baseChange_mono ℂ hQP) hd
      have h : c = v - d := by rw [← hcd]; abel
      rw [h]
      exact (Q.baseChange ℂ).dualAnnihilator.sub_mem hvQ hdQ
    have hcR : dualComplexificationEquiv.symm c ∈ Q.dualAnnihilator.baseChange ℂ := by
      rw [dualAnnihilator_baseChange]
      change dualComplexificationEquiv (dualComplexificationEquiv.symm c) ∈ (Q.baseChange ℂ).dualAnnihilator
      simpa only [LinearEquiv.apply_symm_apply] using hcQ
    obtain ⟨a', ha'⟩ := hcR
    have he : dualComplexificationEquiv (Q.dualAnnihilator.subtype.baseChange ℂ a') = c := by
      rw [ha', LinearEquiv.apply_symm_apply]
    refine Submodule.mem_map.mpr ⟨complexGradedProjection Q.dualAnnihilator P.dualAnnihilator a',
      Submodule.mem_map.mpr ⟨a', ?_, rfl⟩, ?_⟩
    · change dualComplexificationEquiv (Q.dualAnnihilator.subtype.baseChange ℂ a') ∈ F.dualAnnihilator
      rw [he]
      exact hc
    · apply LinearMap.ext
      intro x
      obtain ⟨y, rfl⟩ := complexGradedProjection_surjective P Q x
      change complexDualGradedComparison P Q hQP
        (complexGradedProjection Q.dualAnnihilator P.dualAnnihilator a')
        (complexGradedProjection P Q y) =
          complexDualGradedComparison P Q hQP
        (complexGradedProjection Q.dualAnnihilator P.dualAnnihilator a)
        (complexGradedProjection P Q y)
      rw [complexDualGradedComparison_pairing, complexDualGradedComparison_pairing, he]
      change c (P.subtype.baseChange ℂ y) = v (P.subtype.baseChange ℂ y)
      rw [← hcd, LinearMap.add_apply]
      have hz := (Submodule.mem_dualAnnihilator d).mp hd (P.subtype.baseChange ℂ y) ⟨y, rfl⟩
      rw [hz, add_zero]

theorem complexDualGradedComparison_filtration_comap (P Q : Submodule ℚ V) (hQP : Q ≤ P)
    (F : Submodule ℂ (Carrier V)) :
    ((rationalDualAnnihilator F).comap (Q.dualAnnihilator.subtype.baseChange ℂ)).map
      (complexGradedProjection Q.dualAnnihilator P.dualAnnihilator) =
    (rationalDualAnnihilator ((F.comap (P.subtype.baseChange ℂ)).map
      (complexGradedProjection P Q))).comap
        ((annihilatorGradedEquiv P Q hQP).baseChange ℚ ℂ _ _).toLinearMap := by
  apply Submodule.map_injective_of_injective (complexDualGradedComparison P Q hQP).injective
  rw [complexDualGradedComparison_filtration]
  change _ = (((((F.comap (P.subtype.baseChange ℂ)).map
    (complexGradedProjection P Q)).dualAnnihilator).comap
      (complexDualGradedComparison P Q hQP).toLinearMap).map
        (complexDualGradedComparison P Q hQP).toLinearMap)
  rw [Submodule.map_comap_eq_of_surjective (complexDualGradedComparison P Q hQP).surjective]

theorem mixedDual_graded_pure (H : MixedHodgeStructure V) (n : ℤ) :
    IsPure n (inducedGradedHodge H.weight.dualWeight H.hodge.dualHodge n) := by
  let P := H.weight.step (-n)
  let Q := H.weight.step (-n-1)
  have hQP : Q ≤ P := H.weight.monotone (by omega)
  let G := ((H.graded (-n)).dual.transport (annihilatorGradedEquiv P Q hQP)).reweight (show -(-n)=n by omega)
  have hpred : -(n-1)-1 = -n := by omega
  intro p
  have hg := G.opposed p
  change IsCompl
    (((rationalDualAnnihilator (H.hodge.step (1-p))).comap
      ((H.weight.step (-n-1)).dualAnnihilator.subtype.baseChange ℂ)).map
        (complexGradedProjection (H.weight.step (-n-1)).dualAnnihilator
          (H.weight.step (-(n-1)-1)).dualAnnihilator))
    (conjSubmodule (((rationalDualAnnihilator (H.hodge.step (1-(n-p+1)))).comap
      ((H.weight.step (-n-1)).dualAnnihilator.subtype.baseChange ℂ)).map
        (complexGradedProjection (H.weight.step (-n-1)).dualAnnihilator
          (H.weight.step (-(n-1)-1)).dualAnnihilator)))
  rw [hpred]
  rw [complexDualGradedComparison_filtration_comap _ _ hQP,
    complexDualGradedComparison_filtration_comap _ _ hQP]
  dsimp [P, Q] at *
  simpa only [G, P, Q, IncreasingFiltration.Graded, IncreasingFiltration.gradedDenominator,
    Carrier, LinearEquiv.coe_baseChange, PureHodgeStructure.reweight_hodge_step,
    PureHodgeStructure.transport_hodge_step, PureHodgeStructure.dual_hodge_step,
    MixedHodgeStructure.graded, inducedGradedHodge_step] using hg

def MixedHodgeStructure.dual (H : MixedHodgeStructure V) :
    MixedHodgeStructure (Module.Dual ℚ V) where
  weight := H.weight.dualWeight
  hodge := H.hodge.dualHodge
  graded_pure := mixedDual_graded_pure H

namespace MixedHodgeMorphism
variable {H : MixedHodgeStructure V} {G : MixedHodgeStructure U}

/-- The actual rational transpose, preserving the annihilator filtrations. -/
def dual (f : MixedHodgeMorphism H G) : MixedHodgeMorphism G.dual H.dual where
  linear := f.linear.dualMap
  weight_preserves := by
    intro n
    rintro x ⟨a, ha, rfl⟩
    change a ∈ (G.weight.step (-n-1)).dualAnnihilator at ha
    change f.linear.dualMap a ∈ (H.weight.step (-n-1)).dualAnnihilator
    rw [Submodule.mem_dualAnnihilator] at ha ⊢
    intro y hy
    exact ha (f.linear y) (f.weight_preserves (-n-1) ⟨y, hy, rfl⟩)
  hodge_preserves := by
    intro p
    rintro a ⟨b, hb, rfl⟩
    change f.linear.dualMap.baseChange ℂ b ∈ rationalDualAnnihilator (H.hodge.step (1-p))
    rw [mem_rationalDualAnnihilator]
    intro x hx
    rw [dualComplexificationEquiv_naturality]
    exact (mem_rationalDualAnnihilator _ _).mp hb (f.linear.baseChange ℂ x)
      (f.hodge_preserves (1-p) ⟨x, hx, rfl⟩)

@[simp] theorem dual_linear (f : MixedHodgeMorphism H G) : f.dual.linear = f.linear.dualMap := rfl

@[simp] theorem dual_id (H : MixedHodgeStructure V) : (id H).dual = id H.dual := by
  apply linear_ext
  rfl

variable {T : Type*} [AddCommGroup T] [Module ℚ T] [FiniteDimensional ℚ T]
  {J : MixedHodgeStructure T}
@[simp] theorem dual_comp (g : MixedHodgeMorphism G J) (f : MixedHodgeMorphism H G) :
    (g.comp f).dual = f.dual.comp g.dual := by
  apply linear_ext
  rfl

end MixedHodgeMorphism

namespace MixedHodgeStructure

/-- The genuine rational evaluation pairing is compatible with both convolutions. -/
def evaluation (H : MixedHodgeStructure V) :
    MixedHodgeMorphism (H.dual.tensor H) (rationalTateMixed 0) where
  linear := contractLeft ℚ V
  weight_preserves := by
    intro n
    rw [rationalTateMixed_weight_step]
    simp only [mul_zero]
    split_ifs with hn
    · rw [tensor_weight_step, Submodule.map_iSup]
      refine iSup_le fun i => ?_
      rintro y ⟨t, ⟨u, rfl⟩, rfl⟩
      change contractLeft ℚ V (TensorProduct.mapIncl _ _ u) = 0
      induction u using TensorProduct.induction_on with
      | zero => simp
      | add u v hu hv => simp only [map_add, hu, hv, add_zero]
      | tmul a b =>
        change a.val b.val = 0
        have ha : a.val ∈ (H.weight.step (-i-1)).dualAnnihilator := a.property
        exact (Submodule.mem_dualAnnihilator a.val).mp ha b.val
          (H.weight.monotone (by omega) b.property)
    · exact le_top
  hodge_preserves := by
    intro p
    rw [rationalTateMixed_hodge_step]
    simp only [neg_zero]
    split_ifs with hp
    · exact le_top
    · rw [tensor_hodge_step, ← Submodule.map_comp, Submodule.map_iSup]
      refine iSup_le fun i => ?_
      rintro y ⟨t, ⟨u, rfl⟩, rfl⟩
      change (contractLeft ℚ V).baseChange ℂ
        (tensorComplexificationEquiv.symm (TensorProduct.mapIncl _ _ u)) = 0
      apply (TensorProduct.AlgebraTensorModule.rid ℚ ℂ ℂ).injective
      induction u using TensorProduct.induction_on with
      | zero => simp
      | add u v hu hv => simpa only [map_add, map_zero, add_zero] using congrArg₂ (·+·) hu hv
      | tmul a b =>
        change TensorProduct.AlgebraTensorModule.rid ℚ ℂ ℂ
          ((contractLeft ℚ V).baseChange ℂ
            (tensorComplexificationEquiv.symm (a.val ⊗ₜ[ℂ] b.val))) = _
        rw [complexified_dual_pairing, map_zero]
        have ha : a.val ∈ rationalDualAnnihilator (H.hodge.step (1-i)) := a.property
        exact (mem_rationalDualAnnihilator _ _).mp ha b.val
          (H.hodge.antitone (by omega) b.property)

@[simp] theorem evaluation_linear (H : MixedHodgeStructure V) :
    H.evaluation.linear = contractLeft ℚ V := rfl

@[simp] theorem evaluation_tmul (H : MixedHodgeStructure V) (a : Module.Dual ℚ V) (x : V) :
    H.evaluation.linear (a ⊗ₜ[ℚ] x) = a x := rfl

end MixedHodgeStructure

end CodexAIGC.MixedHodge



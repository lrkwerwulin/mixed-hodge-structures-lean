import CodexAIGCStacksEtaleNormalDomain431
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.RingTheory.Polynomial.IsIntegral
import Mathlib.RingTheory.Unramified.LocalStructure
import Mathlib.RingTheory.Localization.LocalizationLocalization
import Mathlib.RingTheory.Smooth.Basic

/-!
Closed general-normal-base smooth ascent using actual prime localizations of the original base.
Source-only draft: the EtaleNormalDomain2 independent review is still an acceptance dependency.
The final statement retains arbitrary normal R, with no Domain/Noetherian assumption on R or S.
No geometric-normal TFAE, regular/Serre ascent or desired-normality hypothesis is used.
-/

open scoped TensorProduct

theorem IsNormalRing.of_forall_exists_away {S : Type*} [CommRing S]
    (H : ∀ (q : Ideal S) [q.IsPrime], ∃ f ∉ q, IsNormalRing (Localization.Away f)) :
    IsNormalRing S := by
  intro q hq
  obtain ⟨f, hf, hT⟩ := H q
  have hle : Submonoid.powers f ≤ q.primeCompl := Submonoid.powers_le.mpr hf
  let _ : Algebra (Localization.Away f) (Localization.AtPrime q) :=
    IsLocalization.localizationAlgebraOfSubmonoidLe _ _ _ q.primeCompl hle
  have : IsScalarTower S (Localization.Away f) (Localization.AtPrime q) :=
    IsLocalization.localization_isScalarTower_of_submonoid_le _ _ _ q.primeCompl hle
  have : IsLocalization (q.primeCompl.map (algebraMap S (Localization.Away f)))
      (Localization.AtPrime q) :=
    IsLocalization.isLocalization_of_submonoid_le _ _ _ q.primeCompl hle
  exact (hT.isLocalization (q.primeCompl.map (algebraMap S (Localization.Away f)))
    (Localization.AtPrime q)).of_isLocalRing

attribute [local instance] Algebra.TensorProduct.rightAlgebra in
theorem IsNormalRing.of_localization_atPrime_tensorProduct {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] (H : ∀ (p : Ideal R) [p.IsPrime], IsNormalRing (Localization.AtPrime p ⊗[R] S)) :
    IsNormalRing S := by
  intro q hq
  have : (q.comap (algebraMap R S)).IsPrime := hq.comap _
  set p : Ideal R := q.comap (algebraMap R S)
  have hle : Algebra.algebraMapSubmonoid S p.primeCompl ≤ q.primeCompl := by
    rintro _ ⟨r, hr, rfl⟩
    exact hr
  let A := Localization.AtPrime p ⊗[R] S
  let _ : Algebra A (Localization.AtPrime q) :=
    IsLocalization.localizationAlgebraOfSubmonoidLe _ _ _ q.primeCompl hle
  have : IsScalarTower S A (Localization.AtPrime q) :=
    IsLocalization.localization_isScalarTower_of_submonoid_le _ _ _ q.primeCompl hle
  have : IsLocalization (q.primeCompl.map (algebraMap S A)) (Localization.AtPrime q) :=
    IsLocalization.isLocalization_of_submonoid_le _ _ _ q.primeCompl hle
  exact ((H p).isLocalization (q.primeCompl.map (algebraMap S A))
    (Localization.AtPrime q)).of_isLocalRing

/-- Native polynomial integral closure iterated through the actual finite-variable equivalences. -/
private theorem isIntegrallyClosed_mvPolynomial_fin_of_isDomain (D : Type*) [CommRing D]
    [IsDomain D] [IsIntegrallyClosed D] (n : ℕ) :
    IsIntegrallyClosed (MvPolynomial (Fin n) D) := by
  induction n with
  | zero =>
      exact IsIntegrallyClosed.of_equiv (MvPolynomial.isEmptyAlgEquiv D (Fin 0)).symm.toRingEquiv
  | succ n ih =>
      have : IsIntegrallyClosed (MvPolynomial (Fin n) D) := ih
      exact IsIntegrallyClosed.of_equiv (MvPolynomial.finSuccEquiv D n).symm.toRingEquiv

/-- Actual standard-etale polynomial neighbourhoods give smooth ascent from a normal domain. -/
theorem Algebra.isNormalRing_of_smooth_of_isDomain (D S : Type*) [CommRing D] [IsDomain D]
    [IsIntegrallyClosed D] [CommRing S] [Algebra D S] [Algebra.Smooth D S] :
    IsNormalRing S := by
  refine IsNormalRing.of_forall_exists_away fun q _ ↦ ?_
  obtain ⟨f, hf, n, _, _, _⟩ :=
    Algebra.IsSmoothAt.exists_isStandardEtale_mvPolynomial (R := D) (p := q)
  have : IsIntegrallyClosed (MvPolynomial (Fin n) D) :=
    isIntegrallyClosed_mvPolynomial_fin_of_isDomain D n
  exact ⟨f, hf, IsNormalRing.of_etale_of_isDomain
    (MvPolynomial (Fin n) D) (Localization.Away f)⟩

/-- Stacks 033C, retaining the complete original general-normal-base statement. -/
theorem Algebra.isNormalRing_of_smooth (R S : Type*) [CommRing R] [CommRing S] [Algebra R S]
    [Algebra.Smooth R S] (hR : IsNormalRing R) : IsNormalRing S := by
  refine IsNormalRing.of_localization_atPrime_tensorProduct fun p _ ↦ ?_
  have : IsDomain (Localization.AtPrime p) := (hR p).1
  have : IsIntegrallyClosed (Localization.AtPrime p) := (hR p).2
  have : Algebra.Smooth (Localization.AtPrime p) (Localization.AtPrime p ⊗[R] S) :=
    Algebra.Smooth.baseChange R S (Localization.AtPrime p)
  exact Algebra.isNormalRing_of_smooth_of_isDomain
    (Localization.AtPrime p) (Localization.AtPrime p ⊗[R] S)

#print axioms IsNormalRing.of_forall_exists_away
#print axioms IsNormalRing.of_localization_atPrime_tensorProduct
#print axioms Algebra.isNormalRing_of_smooth_of_isDomain
#print axioms Algebra.isNormalRing_of_smooth

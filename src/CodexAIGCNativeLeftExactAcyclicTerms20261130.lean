import CodexAIGCNativeLeftExactDerivedSequence20261130
import CodexAIGCNativeCycleGlobalSectionsAcyclic
import CodexAIGCInjectiveResolutionAdditivity
import CodexAIGCLeftExactMappedCycles
import CodexAIGCLeftExactAcyclicConeMap
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Biproducts

/-!
# Bounded acyclic-term preservation for the specified left exact functor

Object acyclicity here means vanishing of the actual positive right
derived functors.  It is propagated through the canonical short exact
cycle sequences using the proved segment of the actual right-derived
long exact sequence.  The strict lower bound starts a finite induction
at zero cycles.  The final quasi-isomorphism statement uses the actual
mapped cone and the finite biproduct description of its terms.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1200000

open CategoryTheory CategoryTheory.Limits

namespace CodexAIGC.MixedHodge.NativeModuleSheaves.LeftExactDerivedModel

universe u v w
variable (R : Type u) [Ring R] (X : TopCat.{u})
variable {D : Type v} [Category.{w} D] [Abelian D]
variable (F : ModuleSheaf R X ⥤ D) [F.Additive]

instance objectDerived_additive (n : ℕ) : (F.rightDerived n).Additive := by
  letI : (injectiveResolutions (ModuleSheaf R X)).Additive :=
    { map_add := by
        intro A B f g
        exact AcyclicResolution.injectiveResolutions_map_add _ f g }
  unfold Functor.rightDerived Functor.rightDerivedToHomotopyCategory
  infer_instance

/-- A property of an actual sheaf, defined by its actual object
right-derived images rather than a chosen replacement witness. -/
def AcyclicObject (A : ModuleSheaf R X) : Prop :=
  ∀ n : ℕ, IsZero ((F.rightDerived (n+1)).obj A)

theorem acyclicObject_of_isZero (A : ModuleSheaf R X) (hA : IsZero A) :
    AcyclicObject R X F A := by
  intro n
  exact (F.rightDerived (n+1)).map_isZero hA

theorem acyclicObject_of_iso {A B : ModuleSheaf R X} (e : A ≅ B)
    (hA : AcyclicObject R X F A) : AcyclicObject R X F B := by
  intro n
  exact (hA n).of_iso ((F.rightDerived (n+1)).mapIso e).symm

theorem acyclicObject_quotient (S : ShortComplex (ModuleSheaf R X))
    (hS : S.ShortExact) (h₁ : AcyclicObject R X F S.X₁)
    (h₂ : AcyclicObject R X F S.X₂) : AcyclicObject R X F S.X₃ := by
  intro n
  have he := object_exact_after_g R X F S hS (n+1)
  apply he.isZero_X₂_iff.mpr
  exact ⟨(h₂ n).eq_of_src _ _, (h₁ (n+1)).eq_of_tgt _ _⟩

theorem acyclicObject_biprod (A B : ModuleSheaf R X)
    (hA : AcyclicObject R X F A) (hB : AcyclicObject R X F B) :
    AcyclicObject R X F (A ⊞ B) := by
  intro n
  letI := preservesBinaryBiproducts_of_preservesBinaryProducts (F.rightDerived (n+1))
  have hz : IsZero (((F.rightDerived (n+1)).obj A) ⊞
      ((F.rightDerived (n+1)).obj B)) :=
    (biprod_isZero_iff _ _).mpr ⟨hA n, hB n⟩
  exact hz.of_iso (Functor.mapBiprod (F.rightDerived (n+1)) A B)

variable [PreservesFiniteLimits F]

/-- Left exactness supplies the canonical degree-zero comparison. -/
theorem map_epi_of_acyclic_kernel (S : ShortComplex (ModuleSheaf R X))
    (hS : S.ShortExact) (h₁ : AcyclicObject R X F S.X₁) : Epi (F.map S.g) := by
  letI : Epi ((F.rightDerived 0).map S.g) := by
    apply (object_exact_after_g R X F S hS 0).epi_f_iff.mpr
    exact (h₁ 0).eq_of_tgt _ _
  let e := F.rightDerivedZeroIsoSelf
  have hh := e.hom.naturality S.g
  haveI : Epi ((F.rightDerived 0).map S.g ≫ (e.app S.X₃).hom) := inferInstance
  exact epi_of_epi_fac hh.symm

theorem acyclicCycles_step (E : CochainComplex (ModuleSheaf R X) ℤ)
    (hE : E.Acyclic) (i : ℤ) (hc : AcyclicObject R X F (E.cycles i))
    (ht : AcyclicObject R X F (E.X i)) : AcyclicObject R X F (E.cycles (i+1)) := by
  apply acyclicObject_quotient R X F (AcyclicResolution.cycleSections E i)
    (AcyclicResolution.cycleSections_shortExact E hE i)
  · exact acyclicObject_of_iso R X F (nativeCycleSectionFirstIso R X E i) hc
  · simpa [AcyclicResolution.cycleSections] using ht

/-- The lower bound makes every individual cycle acyclicity proof a
finite induction from a genuinely zero cycle object. -/
theorem acyclicCycles (E : CochainComplex (ModuleSheaf R X) ℤ) (hE : E.Acyclic)
    (N : ℤ) [E.IsStrictlyGE N]
    (ht : ∀ i, AcyclicObject R X F (E.X i)) (i : ℤ) :
    AcyclicObject R X F (E.cycles i) := by
  have hnat : ∀ k : ℕ, AcyclicObject R X F (E.cycles (N-1+(k : ℤ))) := by
    intro k
    induction k with
    | zero =>
        apply acyclicObject_of_isZero
        simpa using AcyclicResolution.cycles_isZero_below E N (N-1) (by omega)
    | succ k hk =>
        have h := acyclicCycles_step R X F E hE (N-1+(k : ℤ)) hk (ht _)
        simpa only [Nat.cast_add, Nat.cast_one, add_assoc] using h
  by_cases hi : i < N
  · exact acyclicObject_of_isZero R X F _
      (AcyclicResolution.cycles_isZero_below E N i hi)
  · let k := Int.toNat (i-(N-1))
    have he : N-1+(k : ℤ) = i := by
      dsimp [k]
      rw [Int.toNat_of_nonneg (by omega)]
      omega
    simpa only [he] using hnat k

theorem map_toCycles_epi (E : CochainComplex (ModuleSheaf R X) ℤ) (hE : E.Acyclic)
    (N : ℤ) [E.IsStrictlyGE N]
    (ht : ∀ i, AcyclicObject R X F (E.X i)) (i : ℤ) :
    Epi (F.map (E.sc (i+1)).toCycles) := by
  apply map_epi_of_acyclic_kernel R X F (AcyclicResolution.cycleSections E i)
    (AcyclicResolution.cycleSections_shortExact E hE i)
  exact acyclicObject_of_iso R X F (nativeCycleSectionFirstIso R X E i)
    (acyclicCycles R X F E hE N ht i)

theorem map_acyclic (E : CochainComplex (ModuleSheaf R X) ℤ) (hE : E.Acyclic)
    (N : ℤ) [E.IsStrictlyGE N] (ht : ∀ i, AcyclicObject R X F (E.X i)) :
    ((F.mapHomologicalComplex (.up ℤ)).obj E).Acyclic := by
  intro i
  letI : Epi (F.map (E.sc i).toCycles) := by
    have h := map_toCycles_epi R X F E hE N ht (i-1)
    have he : i-1+1 = i := by omega
    rw [he] at h
    exact h
  exact AcyclicResolution.mapped_shortComplex_exact_of_epi_toCycles F (E.sc i)

/-- The ordinary specified functor preserves the actual quasi-isomorphism
when both bounded complexes have actual F-acyclic terms. -/
theorem map_quasiIso_of_acyclic_terms
    {K L : CochainComplex.Plus (ModuleSheaf R X)} (f : K ⟶ L) [QuasiIso f.hom]
    (hK : ∀ i, AcyclicObject R X F (K.obj.X i))
    (hL : ∀ i, AcyclicObject R X F (L.obj.X i)) :
    QuasiIso ((F.mapHomologicalComplex (.up ℤ)).map f.hom) := by
  let C := nativeBoundedMappingCone R X f
  let N := nativePlusLowerBound R X C
  letI : C.obj.IsStrictlyGE N := inferInstance
  have hc : C.obj.Acyclic :=
    (AcyclicResolution.mappingCone_acyclic_iff_quasiIso f.hom).mpr inferInstance
  have ht : ∀ i, AcyclicObject R X F (C.obj.X i) := by
    intro i
    apply acyclicObject_of_iso R X F
      (HomologicalComplex.homotopyCofiber.XIsoBiprod f.hom i (i+1) rfl).symm
    exact acyclicObject_biprod R X F _ _ (hK (i+1)) (hL i)
  exact AcyclicResolution.mapped_quasiIso_of_mapped_cone_acyclic F f.hom
    (map_acyclic R X F C.obj hc N ht)

end CodexAIGC.MixedHodge.NativeModuleSheaves.LeftExactDerivedModel

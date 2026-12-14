import CodexAIGCNativeObjectDerivedAdditivity
import CodexAIGCNativeCycleSectionsExactness
import CodexAIGCNativeObjectAcyclicDimensionShift

/-! Prepared, unverified: finite induction from a genuine support lower
bound proves actual positive R^nΓ vanishing of cycles. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace CodexAIGC.MixedHodge.NativeModuleSheaves
open CategoryTheory CategoryTheory.Limits
universe u
variable (R : Type u) [Ring R] (X : TopCat.{u})

lemma nativeGlobalSectionsAcyclic_of_isZero (S : ModuleSheaf R X) (hS : IsZero S) :
    NativeGlobalSectionsAcyclic R X S := by
  intro n
  exact Functor.map_isZero (nativeDerivedGlobalSections R X (n+1)) hS

lemma nativeGlobalSectionsAcyclic_of_iso {S T : ModuleSheaf R X} (e : S ≅ T)
    (hS : NativeGlobalSectionsAcyclic R X S) : NativeGlobalSectionsAcyclic R X T := by
  intro n
  exact (hS n).of_iso ((nativeDerivedGlobalSections R X (n+1)).mapIso e).symm

def nativeCycleSectionFirstIso (E : CochainComplex (ModuleSheaf R X) ℤ) (i : ℤ) :
    E.cycles i ≅ (AcyclicResolution.cycleSections E i).X₁ := by
  let e : E.cycles i ≅ kernel (E.d i (i+1)) := by
    have hn : (ComplexShape.up ℤ).next i = i+1 := (ComplexShape.up ℤ).next_eq' (show (ComplexShape.up ℤ).Rel i (i+1) from rfl)
    change (E.sc i).cycles ≅ kernel (E.d i (i+1))
    rw [← hn]
    exact (E.sc i).cyclesIsoKernel
  let h : i = (ComplexShape.up ℤ).prev (i+1) := by simp
  let e' : kernel (E.d i (i+1)) ≅ kernel ((E.sc (i+1)).f) :=
    kernel.mapIso (E.d i (i+1)) ((E.sc (i+1)).f)
      (E.XIsoOfEq h) (Iso.refl _) (by simp)
  exact e ≪≫ e' ≪≫ AcyclicResolution.cycleSectionsKernelIso E i

lemma nativeCycleGlobalSectionsAcyclic_step
    (E : CochainComplex (ModuleSheaf R X) ℤ) (hE : E.Acyclic) (i : ℤ)
    (hc : NativeGlobalSectionsAcyclic R X (E.cycles i))
    (ht : NativeGlobalSectionsAcyclic R X (E.X i)) :
    NativeGlobalSectionsAcyclic R X (E.cycles (i+1)) := by
  apply nativeGlobalSectionsAcyclic_quotient R X (AcyclicResolution.cycleSections E i)
    (AcyclicResolution.cycleSections_shortExact E hE i)
  · exact nativeGlobalSectionsAcyclic_of_iso R X (nativeCycleSectionFirstIso R X E i) hc
  · simpa [AcyclicResolution.cycleSections] using ht

lemma nativeCycleGlobalSectionsAcyclic
    (E : CochainComplex (ModuleSheaf R X) ℤ) (hE : E.Acyclic)
    (N : ℤ) [E.IsStrictlyGE N]
    (ht : ∀ i, NativeGlobalSectionsAcyclic R X (E.X i)) (i : ℤ) :
    NativeGlobalSectionsAcyclic R X (E.cycles i) := by
  have hnat : ∀ k : ℕ, NativeGlobalSectionsAcyclic R X (E.cycles (N-1+(k : ℤ))) := by
    intro k
    induction k with
    | zero =>
        apply nativeGlobalSectionsAcyclic_of_isZero
        simpa using AcyclicResolution.cycles_isZero_below E N (N-1) (by omega)
    | succ k hk =>
        have h := nativeCycleGlobalSectionsAcyclic_step R X E hE
          (N-1+(k : ℤ)) hk (ht _)
        simpa only [Nat.cast_add, Nat.cast_one, add_assoc] using h
  by_cases hi : i < N
  · exact nativeGlobalSectionsAcyclic_of_isZero R X _
      (AcyclicResolution.cycles_isZero_below E N i hi)
  · let k := Int.toNat (i-(N-1))
    have he : N-1+(k : ℤ) = i := by
      dsimp [k]
      rw [Int.toNat_of_nonneg (by omega)]
      omega
    simpa only [he] using hnat k

lemma nativeCycleGlobalSections_toCycles_epi
    (E : CochainComplex (ModuleSheaf R X) ℤ) (hE : E.Acyclic)
    (N : ℤ) [E.IsStrictlyGE N]
    (ht : ∀ i, NativeGlobalSectionsAcyclic R X (E.X i)) (i : ℤ) :
    Epi ((nativeGlobalSections R X).map (E.sc (i+1)).toCycles) := by
  apply nativeGlobalSections_map_epi_of_acyclic_kernel R X
    (AcyclicResolution.cycleSections E i)
    (AcyclicResolution.cycleSections_shortExact E hE i)
  exact nativeGlobalSectionsAcyclic_of_iso R X (nativeCycleSectionFirstIso R X E i)
    (nativeCycleGlobalSectionsAcyclic R X E hE N ht i)

end CodexAIGC.MixedHodge.NativeModuleSheaves

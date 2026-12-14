import CodexAIGCKoszulIntersectionCohomology
import CodexAIGCKoszulIntersectionFibre
import CodexAIGCPetersSteenbrinkCh04Sec04Koszul
import CodexAIGCSheafFilteredQuasiIsoDetection

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory CategoryTheory.Limits TopologicalSpace HomologicalComplex

namespace CodexAIGC.KoszulOpenStalkHomology

open MixedHodge.PetersSteenbrink.Ch04 MixedHodge.NativeModuleSheaves
open KoszulIntersectionPresheaf SheafFilteredQuasiIsoDetection

variable {X : AnalyticManifold}

def fibreHomologyIso (D : SimpleNormalCrossingDivisor X) (p q : ℕ) (hq : q ≤ p)
    (x : X.space) :
    (stalk ℚ X.space x).obj ((koszulComplex D p).homology (q : ℤ)) ≅
      ModuleCat.of ℚ (Fibre D q x → ℚ) :=
  (stalk ℚ X.space x).mapIso
      (Classical.choice (KoszulIntersectionCohomology.formula D p q hq) ≪≫ modelSheafIso D q) ≪≫
    stalkIso D q x

private def zeroLabel (D : SimpleNormalCrossingDivisor X) (x : X.space) : Fibre D 0 x :=
  ⟨⟨∅, Finset.card_empty⟩, by simp [intersectionSet]⟩

private theorem zeroLabel_unique (D : SimpleNormalCrossingDivisor X) (x : X.space)
    (I : Fibre D 0 x) : I = zeroLabel D x :=
  Subtype.ext (Subtype.ext (Finset.card_eq_zero.mp I.val.property))

/-- Degree zero of each finite-stage stalk has rank one at every point. -/
def bottomIso (D : SimpleNormalCrossingDivisor X) (p : ℕ) (x : X.space) :
    (stalk ℚ X.space x).obj ((koszulComplex D p).homology 0) ≅ ModuleCat.of ℚ ℚ :=
  fibreHomologyIso D p 0 (Nat.zero_le _) x ≪≫
    LinearEquiv.toModuleIso
      { toFun := fun g => g (zeroLabel D x)
        invFun := fun c _ => c
        left_inv := fun g => funext fun j => congrArg g (zeroLabel_unique D x j).symm
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }

theorem isEmpty_fibre_outside (D : SimpleNormalCrossingDivisor X) (q : ℕ) (hq : 0 < q)
    (x : X.space) (hx : x ∈ D.openComplement) : IsEmpty (Fibre D q x) := by
  refine ⟨fun I => ?_⟩
  have hcard : 0 < I.val.val.card := I.val.property.symm ▸ hq
  obtain ⟨j, hj⟩ := Finset.card_pos.mp hcard
  exact hx (Set.mem_iUnion.mpr ⟨j, I.property j hj⟩)

theorem negative_term_isZero (D : SimpleNormalCrossingDivisor X) (p : ℕ)
    (i : ℤ) (hi : i < 0) : IsZero ((koszulComplex D p).X i) :=
  (koszulModel D p).complex.isZero_extend_X ComplexShape.embeddingUpNat i
    (fun j h => by change (j : ℤ) = i at h; omega)

/-- All nonzero cohomology degrees of each finite Koszul stage vanish on the complement. -/
theorem nonzero_isZero (D : SimpleNormalCrossingDivisor X) (p : ℕ)
    (x : X.space) (hx : x ∈ D.openComplement) (i : ℤ) (hi : i ≠ 0) :
    IsZero ((stalk ℚ X.space x).obj ((koszulComplex D p).homology i)) := by
  let G := stalk ℚ X.space x
  by_cases hn : i < 0
  · exact G.map_isZero (((koszulComplex D p).sc i).isZero_homology_of_isZero_X₂
      (negative_term_isZero D p i hn))
  let q := i.toNat
  have hqint : (q : ℤ) = i := Int.toNat_of_nonneg (by omega)
  rw [← hqint] at hi ⊢
  by_cases hqp : q ≤ p
  · letI := isEmpty_fibre_outside D q (by omega) x hx
    have hf : IsZero (ModuleCat.of ℚ (Fibre D q x → ℚ)) :=
      ModuleCat.isZero_iff_subsingleton.2 inferInstance
    exact hf.of_iso
      (fibreHomologyIso D p q hqp x)
  · exact G.map_isZero (koszulComplex_cohomology_above D p q (by omega))

#print axioms bottomIso
#print axioms nonzero_isZero

end CodexAIGC.KoszulOpenStalkHomology

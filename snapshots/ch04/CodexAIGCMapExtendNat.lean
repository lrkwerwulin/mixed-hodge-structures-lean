import Mathlib.Algebra.Homology.Embedding.Extend
import Mathlib.Algebra.Homology.Additive

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace CodexAIGC.MapExtendNat

open CategoryTheory CategoryTheory.Limits HomologicalComplex

variable {C D : Type*} [Category* C] [Category* D]
  [HasZeroMorphisms C] [HasZeroMorphisms D] [HasZeroObject C] [HasZeroObject D]
  (F : C ⥤ D) [F.PreservesZeroMorphisms]

private abbrev E := ComplexShape.embeddingUpNat
private abbrev G := F.mapHomologicalComplex (ComplexShape.up ℕ)

private theorem negative (K : CochainComplex C ℕ) (n : ℤ) (hn : n < 0) :
    IsZero (F.obj ((K.extend E).X n)) :=
  F.map_isZero (K.isZero_extend_X E n (fun p hp => by
    change (p : ℤ) = n at hp
    omega))

private def term (K : CochainComplex C ℕ) (n : ℤ) :
    F.obj ((K.extend E).X n) ≅ (((G F).obj K).extend E).X n :=
  if hn : 0 ≤ n then
    let h : E.f n.toNat = n := Int.toNat_of_nonneg hn
    F.mapIso (K.extendXIso E h) ≪≫ (((G F).obj K).extendXIso E h).symm
  else
    (negative F K n (by omega)).iso (((G F).obj K).isZero_extend_X E n (fun p hp => by
      change (p : ℤ) = n at hp
      omega))

private theorem term_nat (K : CochainComplex C ℕ) (p : ℕ) :
    term F K (p : ℤ) =
      F.mapIso (K.extendXIso E (rfl : E.f p = (p : ℤ))) ≪≫
        (((G F).obj K).extendXIso E (rfl : E.f p = (p : ℤ))).symm := by
  simp only [term, Int.natCast_nonneg, dif_pos, Int.toNat_natCast]

private def isoApp (K : CochainComplex C ℕ) :
    (F.mapHomologicalComplex (.up ℤ)).obj (K.extend E) ≅ (((G F).obj K).extend E) :=
  HomologicalComplex.Hom.isoOfComponents (term F K) (by
    intro i j hij
    by_cases hi : 0 ≤ i
    · obtain ⟨p,rfl⟩ := Int.eq_ofNat_of_zero_le hi
      change (p : ℤ)+1 = j at hij
      have hj : ((p+1 : ℕ) : ℤ) = j := by exact_mod_cast hij
      subst j
      change (term F K (p : ℤ)).hom ≫ (((G F).obj K).extend E).d (p : ℤ) ((p+1 : ℕ) : ℤ) =
        F.map ((K.extend E).d (p : ℤ) ((p+1 : ℕ) : ℤ)) ≫ (term F K ((p+1 : ℕ) : ℤ)).hom
      erw [term_nat F K p,term_nat F K (p+1)]
      erw [extend_d_eq ((G F).obj K) E (rfl : E.f p = (p : ℤ))
        (rfl : E.f (p+1) = ((p+1 : ℕ) : ℤ)),
        extend_d_eq K E (rfl : E.f p = (p : ℤ)) (rfl : E.f (p+1) = ((p+1 : ℕ) : ℤ))]
      have hd : ((G F).obj K).d p (p+1) = F.map (K.d p (p+1)) := rfl
      simp [hd,Functor.map_comp,Category.assoc]
    · exact (negative F K i (by omega)).eq_of_src _ _)

/-- Applying a zero-preserving functor to a cochain complex commutes with
its extension by zero from natural degrees to integer degrees. -/
def iso :
    E.extendFunctor C ⋙ F.mapHomologicalComplex (.up ℤ) ≅
      (G F) ⋙ E.extendFunctor D :=
  NatIso.ofComponents (isoApp F) (by
    intro K L f
    ext n
    change F.map ((extendMap f E).f n) ≫ (term F L n).hom =
      (term F K n).hom ≫ (extendMap ((G F).map f) E).f n
    by_cases hn : 0 ≤ n
    · obtain ⟨p,rfl⟩ := Int.eq_ofNat_of_zero_le hn
      have h₁ := extendMap_f f E (rfl : E.f p = (p : ℤ))
      have h₂ := extendMap_f ((G F).map f) E (rfl : E.f p = (p : ℤ))
      erw [h₁,h₂,term_nat F K p,term_nat F L p]
      have hmap : ((G F).map f).f p = F.map (f.f p) := rfl
      simp [hmap,Functor.map_comp,Category.assoc]
    · exact (negative F K n (by omega)).eq_of_src _ _)

#print axioms iso

end CodexAIGC.MapExtendNat

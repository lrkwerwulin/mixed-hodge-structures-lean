import CodexAIGCStacksFinitePresentationIdealSheaf
import CodexAIGCStacksReesSheafBlowup
import CodexAIGCStacksBlowupFiniteCentre

/-
SPDX-License-Identifier: Apache-2.0
https://github.com/AxiomMath/Stacks/blob/c496df0d9beea9deaeabcea8492605f9a0a2313b/StacksFrontier/AlgebraicGeometry/Blowup/Admissible.lean
SHA-256 233fe70f60ee45975b119030b52140e21fab7985444d087bbdc684cb5f6f61d8
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace CodexAIGC.Stacks.Blowup

variable {X X' : Scheme.{u}}

/-- A morphism `f : X' ⟶ X` is a **`U`-admissible blowup** if there is a quasi-coherent sheaf of
ideals `I` on `X` whose closed subscheme is of finite presentation over `X` and supported away
from `U`, together with an isomorphism of `X'` with the blowup of `X` in `I` carrying the blowup
morphism to `f`. -/
abbrev IsAdmissibleBlowup (U : X.Opens) (f : X' ⟶ X) : Prop :=
  ∃ I : X.IdealSheafData,
    FinitePresentation I.subschemeι ∧
      Disjoint (U : Set X) (I.support : Set X) ∧
        ∃ e : X' ≅ blowUp I, e.hom ≫ blowUpToBase I = f

variable {U : X.Opens} {f : X' ⟶ X}

/-- The blowup of `X` in a finitely presented centre disjoint from `U` is a `U`-admissible
blowup. -/
theorem isAdmissibleBlowup_blowUpToBase {I : X.IdealSheafData}
    (hfp : FinitePresentation I.subschemeι)
    (hdisj : Disjoint (U : Set X) (I.support : Set X)) :
    IsAdmissibleBlowup U (blowUpToBase I) :=
  ⟨I, hfp, hdisj, Iso.refl _, Category.id_comp _⟩

/-- The blowup in the product of a finite family of admissible centres is
admissible over the same open. -/
theorem isAdmissibleBlowup_prod_centres {ι : Type*} (s : Finset ι) (I : ι → X.IdealSheafData)
    (hfp : ∀ i ∈ s, FinitePresentation (I i).subschemeι)
    (hdisj : ∀ i ∈ s, Disjoint (U : Set X) ((I i).support : Set X)) :
    IsAdmissibleBlowup U (blowUpToBase (s.prod I)) := by
  obtain ⟨hf, hd⟩ := finitePresentation_disjoint_prod U s I hfp hdisj
  exact isAdmissibleBlowup_blowUpToBase hf hd

namespace IsAdmissibleBlowup

/-- A `U`-admissible blowup is separated, with no hypothesis on the centre. -/
theorem isSeparated (h : IsAdmissibleBlowup U f) : IsSeparated f := by
  obtain ⟨I, -, -, e, he⟩ := h
  rw [← he]
  infer_instance

/-- A `U`-admissible blowup is proper as soon as the centre exhibiting it is of finite type. -/
theorem isProper_of_fg {I : X.IdealSheafData} (e : X' ≅ blowUp I)
    (he : e.hom ≫ blowUpToBase I = f) (hfg : ∀ V : X.affineOpens, (I.ideal V).FG) :
    IsProper f := by
  have : IsProper (blowUpToBase I) := isProper_blowUpToBase I hfg
  rw [← he]
  infer_instance

/-- An admissible blowup is proper, since its finitely presented closed
centre has a finite type ideal sheaf by Tag 01TV. -/
theorem isProper (h : IsAdmissibleBlowup U f) : IsProper f := by
  obtain ⟨I, hfp, _, e, he⟩ := h
  exact isProper_of_fg e he ((finitePresentation_subschemeι_iff_isFiniteType I).mp hfp)

end IsAdmissibleBlowup

end CodexAIGC.Stacks.Blowup

#print axioms CodexAIGC.Stacks.Blowup.IsAdmissibleBlowup
#print axioms CodexAIGC.Stacks.Blowup.isAdmissibleBlowup_blowUpToBase
#print axioms CodexAIGC.Stacks.Blowup.IsAdmissibleBlowup.isSeparated
#print axioms CodexAIGC.Stacks.Blowup.IsAdmissibleBlowup.isProper
#print axioms CodexAIGC.Stacks.Blowup.isAdmissibleBlowup_prod_centres

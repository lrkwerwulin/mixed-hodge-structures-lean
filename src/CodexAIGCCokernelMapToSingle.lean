import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.Single

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory CategoryTheory.Limits
namespace CodexAIGC.CokernelMapToSingle

theorem exists_map {A : Type*} [Category A] [Abelian A]
    {K L : CochainComplex A ℤ} (s : K ⟶ L) (M : A) (q : ℤ)
    (f : L ⟶ (HomologicalComplex.single A (.up ℤ) q).obj M)
    (hK : IsZero (K.X q)) :
    ∃! g : cokernel s ⟶ (HomologicalComplex.single A (.up ℤ) q).obj M,
      cokernel.π s ≫ g = f := by
  have hz : s ≫ f = 0 := by
    apply HomologicalComplex.to_single_hom_ext (j := q) (A := M) (K := K)
    exact hK.eq_of_src _ _
  refine ⟨cokernel.desc s f hz, cokernel.π_desc s f hz, ?_⟩
  intro g hg
  exact (cancel_epi (cokernel.π s)).1 (hg.trans (cokernel.π_desc s f hz).symm)

end CodexAIGC.CokernelMapToSingle

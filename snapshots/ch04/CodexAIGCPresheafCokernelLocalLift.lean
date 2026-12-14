import CodexAIGCSheafifiedCochainQuotientLocalExact
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.CategoryTheory.Abelian.FunctorCategory

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace CodexAIGC.PresheafCokernelLocalLift

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite TopologicalSpace

variable (R : Type) [CommRing R] (T : TopCat.{0})

private abbrev P := TopCat.Presheaf (ModuleCat.{0} R) T

/-- A section in the kernel of the evaluated cochain cokernel projection
comes from the original lower complex in that degree and on that open. -/
theorem mem_range {A B : CochainComplex (P R T) ℤ} (i : A ⟶ B)
    (n : ℤ) (U : Opens T) (a : (B.X n).obj (op U))
    (h : ((cokernel.π i).f n).app (op U) a = 0) :
    ∃ c : (A.X n).obj (op U), (i.f n).app (op U) c = a := by
  let F := HomologicalComplex.eval (P R T) (.up ℤ) n
  let E := (evaluation (Opens T)ᵒᵖ (ModuleCat.{0} R)).obj (op U)
  letI : E.Additive :=
    inferInstanceAs (((evaluation (Opens T)ᵒᵖ (ModuleCat.{0} R)).obj (op U)).Additive)
  letI : PreservesFiniteLimits E :=
    inferInstanceAs (PreservesFiniteLimits ((evaluation (Opens T)ᵒᵖ (ModuleCat.{0} R)).obj (op U)))
  letI : PreservesFiniteColimits E :=
    inferInstanceAs (PreservesFiniteColimits ((evaluation (Opens T)ᵒᵖ (ModuleCat.{0} R)).obj (op U)))
  let S := ShortComplex.cokernelSequence i
  have hF : (S.map F).Exact := (ShortComplex.cokernelSequence_exact i).map F
  have hS : ((S.map F).map E).Exact := by
    apply ShortComplex.Exact.map
    exact hF
  exact (ShortComplex.moduleCat_exact_iff ((S.map F).map E)).1 hS a h

/-- Local lifts for the derivative modulo the lower presheaf complex imply
exactness in the sheafified cokernel. Only the representative and its
actual sectionwise difference are used in the local hypothesis. -/
theorem exactAt {A B : CochainComplex (P R T) ℤ} (i : A ⟶ B) (n : ℤ)
    (hlocal : ∀ (U : Opens T) (x : T), x ∈ U →
      ∀ a : (B.X n).obj (op U),
        (∃ c : (A.X (n+1)).obj (op U),
          (i.f (n+1)).app (op U) c = (B.d n (n+1)).app (op U) a) →
      ∃ (V : Opens T) (_ : x ∈ V) (h : V ≤ U) (b : (B.X (n-1)).obj (op V))
        (c : (A.X n).obj (op V)),
        (B.X n).map (homOfLE h).op a - (B.d (n-1) n).app (op V) b = (i.f n).app (op V) c) :
    (((SheafifiedLocalExactness.sheafify R T).mapHomologicalComplex (.up ℤ)).obj
      (cokernel i)).ExactAt n := by
  let r := cokernel.π i
  let F := HomologicalComplex.eval (P R T) (.up ℤ) n
  apply SheafifiedCochainQuotientLocalExact.exactAt R T r n
    (inferInstanceAs (Epi (F.map r)))
  intro U x hx a ha
  have hcomm := ConcreteCategory.congr_hom (NatTrans.congr_app (r.comm n (n+1)) (op U)) a
  change ((cokernel i).d n (n+1)).app (op U) ((r.f n).app (op U) a) =
    (r.f (n+1)).app (op U) ((B.d n (n+1)).app (op U) a) at hcomm
  have hc := mem_range R T i (n+1) U ((B.d n (n+1)).app (op U) a) (hcomm.symm.trans ha)
  obtain ⟨V,hxV,hVU,b,c,hd⟩ := hlocal U x hx a hc
  refine ⟨V,hxV,hVU,b,?_⟩
  have he := ConcreteCategory.congr_hom (NatTrans.congr_app
    (congrArg (fun f => f.f n) (cokernel.condition i)) (op V)) c
  change (r.f n).app (op V) ((i.f n).app (op V) c) = 0 at he
  rw [← hd, map_sub] at he
  have hn := ConcreteCategory.congr_hom ((r.f n).naturality (homOfLE hVU).op) a
  change (r.f n).app (op V) ((B.X n).map (homOfLE hVU).op a) =
    ((cokernel i).X n).map (homOfLE hVU).op ((r.f n).app (op U) a) at hn
  exact (sub_eq_zero.mp he).symm.trans hn

#print axioms mem_range
#print axioms exactAt

end CodexAIGC.PresheafCokernelLocalLift

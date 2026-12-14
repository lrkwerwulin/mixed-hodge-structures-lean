import CodexAIGCPresheafCokernelLocalLift
import Mathlib.Algebra.Homology.HomologySequenceLemmas
import Mathlib.CategoryTheory.Adjunction.Limits

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace CodexAIGC.QuasiIsoOfLocalQuotient

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite TopologicalSpace

/-- A monomorphism of integer cochain complexes with acyclic cokernel
induces an isomorphism on homology in each degree. -/
theorem quasiIso_of_cokernel {C : Type*} [Category* C] [Abelian C]
    {A B : CochainComplex C ℤ} (i : A ⟶ B) [Mono i]
    (h : (cokernel i).Acyclic) : QuasiIso i := by
  let S := ShortComplex.cokernelSequence i
  have hs : S.ShortExact := ShortComplex.ShortExact.mk' (ShortComplex.cokernelSequence_exact i)
    (show Mono i from inferInstance) (show Epi (cokernel.π i) from inferInstance)
  constructor
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  have hprev : (ComplexShape.up ℤ).Rel (n-1) n := by
    change n-1+1 = n
    omega
  have hzprev : IsZero (S.X₃.homology (n-1)) := (h (n-1)).isZero_homology
  have hz : IsZero (S.X₃.homology n) := (h n).isZero_homology
  letI : Mono (homologyMap i n) := (hs.homology_exact₁ (n-1) n hprev).mono_g (hzprev.eq_of_src _ _)
  letI : Epi (homologyMap i n) := (hs.homology_exact₂ n).epi_f (hz.eq_of_tgt _ _)
  exact isIso_of_mono_of_epi _

variable {R : Type} [CommRing R] {T : TopCat.{0}}

private abbrev P := TopCat.Presheaf (ModuleCat.{0} R) T
private abbrev F := SheafifiedLocalExactness.sheafify R T

/-- Local lifts of cycles modulo an actual presheaf subcomplex give a
quasi-isomorphism of the sheafified complexes. -/
theorem sheafified {A B : CochainComplex (P (R := R) (T := T)) ℤ}
    (i : A ⟶ B) [Mono i]
    (hlocal : ∀ (n : ℤ) (U : Opens T) (x : T), x ∈ U →
      ∀ a : (B.X n).obj (op U),
        (∃ c : (A.X (n+1)).obj (op U), (i.f (n+1)).app (op U) c = (B.d n (n+1)).app (op U) a) →
      ∃ (V : Opens T) (_ : x ∈ V) (h : V ≤ U) (b : (B.X (n-1)).obj (op V))
        (c : (A.X n).obj (op V)),
        (B.X n).map (homOfLE h).op a - (B.d (n-1) n).app (op V) b = (i.f n).app (op V) c) :
    QuasiIso (((F (R := R) (T := T)).mapHomologicalComplex (.up ℤ)).map i) := by
  let G := (F (R := R) (T := T)).mapHomologicalComplex (.up ℤ)
  letI : (F (R := R) (T := T)).PreservesMonomorphisms :=
    inferInstanceAs ((SheafifiedLocalExactness.sheafify R T).PreservesMonomorphisms)
  letI : PreservesColimitsOfShape WalkingParallelPair (F (R := R) (T := T)) := by
    exact (sheafificationAdjunction (Opens.grothendieckTopology T)
      (ModuleCat R)).leftAdjoint_preservesColimits.preservesColimitsOfShape
  haveI : Mono (G.map i) := by
    apply HomologicalComplex.mono_of_mono_f
    intro n
    let E := HomologicalComplex.eval (P (R := R) (T := T)) (.up ℤ) n
    letI : Mono (i.f n) := E.map_mono i
    change Mono ((F (R := R) (T := T)).map (i.f n))
    infer_instance
  apply quasiIso_of_cokernel (G.map i)
  intro n
  rw [exactAt_iff_isZero_homology]
  let e := PreservesCokernel.iso G i
  let H := homologyFunctor (TopCat.Sheaf (ModuleCat R) T) (.up ℤ) n
  exact ((PresheafCokernelLocalLift.exactAt R T i n (hlocal n)).isZero_homology).of_iso
    (H.mapIso e).symm

#print axioms quasiIso_of_cokernel
#print axioms sheafified

end CodexAIGC.QuasiIsoOfLocalQuotient

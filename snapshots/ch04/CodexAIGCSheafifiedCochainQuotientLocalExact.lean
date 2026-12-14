import CodexAIGCSheafifiedLocalExactness
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.Embedding.ExtendHomology
import Mathlib.Topology.Sheaves.LocallySurjective

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace CodexAIGC.SheafifiedCochainQuotientLocalExact

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite TopologicalSpace

variable (R : Type) [CommRing R] (T : TopCat)

private abbrev P := TopCat.Presheaf (ModuleCat R) T

/-- Local primitives for representatives of cycles in an epic cochain
quotient give exactness of its sheafification in the specified degree. -/
theorem exactAt {A Q : CochainComplex (P R T) ℤ} (r : A ⟶ Q) (n : ℤ)
    (hr : Epi (r.f n))
    (hlocal : ∀ (U : Opens T) (x : T), x ∈ U →
      ∀ a : (A.X n).obj (op U), (Q.d n (n+1)).app (op U) ((r.f n).app (op U) a) = 0 →
      ∃ (V : Opens T) (_ : x ∈ V) (h : V ≤ U) (b : (A.X (n-1)).obj (op V)),
        (r.f n).app (op V) ((A.d (n-1) n).app (op V) b) =
          (Q.X n).map (homOfLE h).op ((r.f n).app (op U) a)) :
    (((SheafifiedLocalExactness.sheafify R T).mapHomologicalComplex (.up ℤ)).obj Q).ExactAt n := by
  let u := Q.d (n-1) n
  let d := Q.d n (n+1)
  let hd : u ≫ d = 0 := Q.d_comp_d _ _ _
  let v := kernel.lift d u hd
  let i := kernel.ι d
  have hlocal' : Presheaf.IsLocallySurjective (Opens.grothendieckTopology T) v := by
    apply (TopCat.Presheaf.isLocallySurjective_iff v).2
    intro U s x hx
    have hrU : Epi ((r.f n).app (op U)) := by
      letI : Epi (r.f n) := hr
      let E := (evaluation (Opens T)ᵒᵖ (ModuleCat R)).obj (op U)
      exact inferInstanceAs (Epi (E.map (r.f n)))
    obtain ⟨a,ha⟩ := (ModuleCat.epi_iff_surjective ((r.f n).app (op U))).1 hrU (i.app (op U) s)
    have hclosed : d.app (op U) ((r.f n).app (op U) a) = 0 := by
      rw [ha]
      exact ConcreteCategory.congr_hom (NatTrans.congr_app (kernel.condition d) (op U)) s
    obtain ⟨V,hxV,hVU,b,hb⟩ := hlocal U x hx a hclosed
    let j := homOfLE hVU
    let b' := (r.f (n-1)).app (op V) b
    refine ⟨V,hVU,⟨b',?_⟩,hxV⟩
    have hi : Mono (i.app (op V)) := by
      let E := (evaluation (Opens T)ᵒᵖ (ModuleCat R)).obj (op V)
      exact inferInstanceAs (Mono (E.map i))
    apply (ModuleCat.mono_iff_injective (i.app (op V))).1 hi
    have hvi := ConcreteCategory.congr_hom (NatTrans.congr_app (kernel.lift_ι d u hd) (op V)) b'
    have hcomm := ConcreteCategory.congr_hom
      (NatTrans.congr_app (r.comm (n-1) n) (op V)) b
    have hn := ConcreteCategory.congr_hom (i.naturality j.op) s
    change i.app (op V) (v.app (op V) b') = u.app (op V) b' at hvi
    change u.app (op V) b' = (r.f n).app (op V) ((A.d (n-1) n).app (op V) b) at hcomm
    change i.app (op V) ((kernel d).map j.op s) = (Q.X n).map j.op (i.app (op U) s) at hn
    rw [ha] at hb
    exact hvi.trans (hcomm.trans (hb.trans hn.symm))
  letI : Presheaf.IsLocallySurjective (Opens.grothendieckTopology T) (kernel.lift d u hd) := hlocal'
  rw [HomologicalComplex.exactAt_iff' _ (n-1) n (n+1) (by simp) (by simp)]
  exact SheafifiedLocalExactness.exact_of_local_preimages R T u d hd

#print axioms exactAt

end CodexAIGC.SheafifiedCochainQuotientLocalExact

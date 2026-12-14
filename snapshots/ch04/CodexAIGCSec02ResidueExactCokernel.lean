import Mathlib.Algebra.Homology.ShortComplex.Exact
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Limits.Constructions.EpiMono
import Mathlib.Topology.Sheaves.Abelian
import CodexAIGCSec02ResidueJointLocalLifts

noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

namespace CodexAIGC.Sec02ResidueExactCokernel

universe u v

/-- Local lifts of sections of the kernel give exactness of the
original pair of sheaf morphisms. -/
theorem exact_of_local_kernel_lifts {R : Type u} [Ring R] {X : TopCat.{u}}
    {A B C : TopCat.Sheaf (ModuleCat.{u} R) X}
    (f : A ⟶ B) (g : B ⟶ C) (hzero : f ≫ g = 0)
    (hloc : ∀ (U : Opens X) (b : B.obj.obj (op U)) (x : X), x ∈ U →
      (g.hom.app (op U)).hom b = 0 →
      ∃ (V : Opens X) (hVU : V ≤ U), x ∈ V ∧
        ∃ a : A.obj.obj (op V), (f.hom.app (op V)).hom a = (B.obj.map (homOfLE hVU).op).hom b) :
    (ShortComplex.mk f g hzero).Exact := by
  let S := ShortComplex.mk f g hzero
  apply S.exact_iff_epi_kernel_lift.mpr
  let k := kernel.lift g f hzero
  change Epi k
  apply (TopCat.Sheaf.isLocallySurjective_iff_epi k).mp
  apply (TopCat.Presheaf.isLocallySurjective_iff k.hom).mpr
  intro U t x hx
  let i := kernel.ι g
  let b := (i.hom.app (op U)).hom t
  have h : (g.hom.app (op U)).hom b = 0 :=
    congrArg (fun z : kernel g ⟶ C => (z.hom.app (op U)).hom t) (kernel.condition g)
  obtain ⟨V, hVU, hxV, a, ha⟩ := hloc U b x hx h
  refine ⟨V, hVU, ⟨a, ?_⟩, hxV⟩
  let F := TopCat.Sheaf.forget (ModuleCat.{u} R) X
  letI : F.IsRightAdjoint :=
    (sheafificationAdjunction (Opens.grothendieckTopology X) (ModuleCat.{u} R)).isRightAdjoint
  have hι : Mono (kernel.ι g) := inferInstance
  have hm : Mono (F.map (kernel.ι g)) :=
    @preserves_mono_of_preservesLimit _ _ _ _ F _ _ (kernel.ι g) inferInstance hι
  have hi := (NatTrans.mono_iff_mono_app (F.map (kernel.ι g))).mp hm (op V)
  apply (ModuleCat.mono_iff_injective _).mp hi
  have hki : (i.hom.app (op V)).hom ((k.hom.app (op V)).hom a) =
      (f.hom.app (op V)).hom a :=
    congrArg (fun z : A ⟶ B => (z.hom.app (op V)).hom a) (kernel.lift_ι g f hzero)
  have hn : (i.hom.app (op V)).hom (((kernel g).obj.map (homOfLE hVU).op).hom t) =
      (B.obj.map (homOfLE hVU).op).hom b :=
    congrArg (fun z => z.hom t) (i.hom.naturality (homOfLE hVU).op)
  exact hki.trans (ha.trans hn.symm)

/-- The comparison induced from an exact pair with epimorphic second
map is an isomorphism on the original cokernel. -/
theorem desc_isIso {C : Type u} [Category.{v} C] [Abelian C] {A B T : C}
    (g : A ⟶ B) (r : B ⟶ T) (hzero : g ≫ r = 0)
    (hExact : (ShortComplex.mk g r hzero).Exact) [Epi r] :
    IsIso (cokernel.desc g r hzero) := by
  let S := ShortComplex.mk g r hzero
  have hS : S.Exact := hExact
  letI : Epi S.g := inferInstanceAs (Epi r)
  let f := cokernel.desc g r hzero
  let inv := hS.desc (cokernel.π g) (cokernel.condition g)
  have hf : cokernel.π g ≫ f = r := cokernel.π_desc g r hzero
  have hi : r ≫ inv = cokernel.π g := hS.g_desc (cokernel.π g) (cokernel.condition g)
  let e : cokernel g ≅ T :=
    { hom := f
      inv := inv
      hom_inv_id := by
        apply (cancel_epi (cokernel.π g)).1
        rw [← Category.assoc, hf, hi, Category.comp_id]
      inv_hom_id := by
        apply (cancel_epi r).1
        rw [← Category.assoc, hi, hf, Category.comp_id] }
  exact e.isIso_hom

#print axioms desc_isIso
#print axioms exact_of_local_kernel_lifts

end CodexAIGC.Sec02ResidueExactCokernel

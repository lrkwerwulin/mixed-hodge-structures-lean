import CodexAIGCModuleSheafProductDecomposition
import Mathlib.Topology.Sheaves.LocallySurjective

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open scoped BigOperators

universe u

namespace CodexAIGC.Sec02ResidueJointLocalLifts

variable {R : Type u} [Ring R] {X : TopCat.{u}} {ι : Type} [Fintype ι]

private abbrev Sheaf := TopCat.Sheaf (ModuleCat.{u} R) X

private theorem restrict_apply {S T : Sheaf (R := R) (X := X)} (f : S ⟶ T)
    {U V : Opens X} (h : V ≤ U) (a : S.obj.obj (op U)) :
    (f.hom.app (op V)).hom ((S.obj.map (homOfLE h).op).hom a) =
      (T.obj.map (homOfLE h).op).hom ((f.hom.app (op U)).hom a) :=
  congrArg (fun g => g.hom a) (f.hom.naturality (homOfLE h).op)

private theorem restrict_twice (S : Sheaf (R := R) (X := X)) {U V W : Opens X}
    (hWV : W ≤ V) (hVU : V ≤ U) (hWU : W ≤ U) (a : S.obj.obj (op U)) :
    (S.obj.map (homOfLE hWV).op).hom ((S.obj.map (homOfLE hVU).op).hom a) =
      (S.obj.map (homOfLE hWU).op).hom a := by
  have h : (homOfLE hVU).op ≫ (homOfLE hWV).op = (homOfLE hWU).op := Subsingleton.elim _ _
  rw [← h, Functor.map_comp] <;> rfl

set_option maxHeartbeats 620000 in
/-- For a finite product of targets, local lifts of one component that
vanish in every other component imply a local lift for every section. -/
theorem epi_of_separated_lifts {S T : Sheaf (R := R) (X := X)}
    (G : ι → Sheaf (R := R) (X := X)) (π : ∀ i, T ⟶ G i)
    (hπ : IsIso (Pi.lift π)) (f : S ⟶ T)
    (hloc : ∀ (U : Opens X) (i : ι) (b : (G i).obj.obj (op U)) (x : X), x ∈ U →
      ∃ (V : Opens X) (hVU : V ≤ U), x ∈ V ∧
        ∃ a : S.obj.obj (op V),
          ((f ≫ π i).hom.app (op V)).hom a = ((G i).obj.map (homOfLE hVU).op).hom b ∧
          ∀ j, j ≠ i → ((f ≫ π j).hom.app (op V)).hom a = 0) :
    Epi f := by
  classical
  letI : IsIso (Pi.lift π) := hπ
  have hinj (W : Opens X) :
      Function.Injective (fun t : T.obj.obj (op W) => fun i => (π i).hom.app (op W) t) := by
    let H := TopCat.Sheaf.forget (ModuleCat.{u} R) X ⋙
      (evaluation (Opens X)ᵒᵖ (ModuleCat.{u} R)).obj (op W)
    letI : PreservesLimitsOfShape (Discrete ι)
        ((evaluation (Opens X)ᵒᵖ (ModuleCat.{u} R)).obj (op W)) :=
      evaluation_preservesLimitsOfShape (op W)
    letI : PreservesLimit (Discrete.functor G) H :=
      comp_preservesLimit (TopCat.Sheaf.forget (ModuleCat.{u} R) X)
        ((evaluation (Opens X)ᵒᵖ (ModuleCat.{u} R)).obj (op W))
    exact ((ModuleSheafProductDecomposition.bijective_map_pi_lift_iff R H G π).mp
      (ConcreteCategory.bijective_of_isIso (H.map (Pi.lift π)))).1
  apply (TopCat.Sheaf.isLocallySurjective_iff_epi f).mp
  apply (TopCat.Presheaf.isLocallySurjective_iff f.hom).mpr
  intro U t x hx
  have ht (i : ι) := hloc U i ((π i).hom.app (op U) t) x hx
  choose V hVU hxV a ha hother using ht
  let W := U ⊓ Finset.univ.inf V
  have hWU : W ≤ U := inf_le_left
  have hWV (i : ι) : W ≤ V i := inf_le_right.trans (Finset.inf_le (Finset.mem_univ i))
  have hxV' (s : Finset ι) : x ∈ s.inf V := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.inf_insert]
      exact ⟨hxV i, ih⟩
  let aW (i : ι) := (S.obj.map (homOfLE (hWV i)).op).hom (a i)
  refine ⟨W, hWU, ⟨∑ i, aW i, ?_⟩, ⟨hx, hxV' Finset.univ⟩⟩
  apply hinj W
  funext j
  change ((f ≫ π j).hom.app (op W)).hom (∑ i, aW i) =
    (π j).hom.app (op W) ((T.obj.map (homOfLE hWU).op).hom t)
  rw [map_sum, Finset.sum_eq_single j]
  · change ((f ≫ π j).hom.app (op W)).hom
      ((S.obj.map (homOfLE (hWV j)).op).hom (a j)) =
      (π j).hom.app (op W) ((T.obj.map (homOfLE hWU).op).hom t)
    rw [restrict_apply (f ≫ π j), ha j, restrict_apply (π j)]
    exact restrict_twice (G j) (hWV j) (hVU j) hWU ((π j).hom.app (op U) t)
  · intro i _ hij
    change ((f ≫ π j).hom.app (op W)).hom
      ((S.obj.map (homOfLE (hWV i)).op).hom (a i)) = 0
    rw [restrict_apply (f ≫ π j), hother i j hij.symm, map_zero]
  · intro h
    exact (h (Finset.mem_univ j)).elim

#print axioms epi_of_separated_lifts

end CodexAIGC.Sec02ResidueJointLocalLifts

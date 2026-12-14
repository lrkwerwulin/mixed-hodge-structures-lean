import Mathlib.Algebra.Homology.DerivedCategory.KInjective

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory
namespace CodexAIGC.KInjectiveLift
variable {A : Type*} [Category* A] [Abelian A] [HasDerivedCategory A]

theorem isIso_quotient_map {K I : CochainComplex A ℤ} (a : K ⟶ I) [QuasiIso a] :
    IsIso (DerivedCategory.Qh.map ((HomotopyCategory.quotient A (.up ℤ)).map a)) := by
  let Q := HomotopyCategory.quotient A (.up ℤ)
  let eK := (DerivedCategory.quotientCompQhIso A).app K
  let eI := (DerivedCategory.quotientCompQhIso A).app I
  letI : IsIso (DerivedCategory.Q.map a) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso A a).mpr inferInstance
  have h : DerivedCategory.Qh.map (Q.map a) ≫ eI.hom = eK.hom ≫ DerivedCategory.Q.map a :=
    (DerivedCategory.quotientCompQhIso A).hom.naturality a
  have hh : DerivedCategory.Qh.map (Q.map a) = eK.hom ≫ DerivedCategory.Q.map a ≫ eI.inv := by
    have h' := congrArg (fun m => m ≫ eI.inv) h
    simp only [Category.assoc,Iso.hom_inv_id,Category.comp_id] at h'
    exact h'
  rw [hh]
  infer_instance

theorem exists_lift {K I L : CochainComplex A ℤ} (a : K ⟶ I) [QuasiIso a]
    [L.IsKInjective] (u : K ⟶ L) :
    ∃ l : I ⟶ L, Nonempty (Homotopy (a ≫ l) u) := by
  let Q := HomotopyCategory.quotient A (.up ℤ)
  letI := isIso_quotient_map a
  obtain ⟨lbar,hlbar⟩ := (CochainComplex.IsKInjective.Qh_map_bijective (Q.obj I) L).surjective
    (inv (DerivedCategory.Qh.map (Q.map a)) ≫ DerivedCategory.Qh.map (Q.map u))
  obtain ⟨l,hl⟩ := Q.map_surjective lbar
  refine ⟨l,⟨HomotopyCategory.homotopyOfEq _ _ ?_⟩⟩
  apply (CochainComplex.IsKInjective.Qh_map_bijective (Q.obj K) L).injective
  rw [Q.map_comp,DerivedCategory.Qh.map_comp,hl,hlbar]
  simp only [← Category.assoc,IsIso.hom_inv_id,Category.id_comp]
  rfl

theorem homotopy_unique {K I L : CochainComplex A ℤ} (a : K ⟶ I) [QuasiIso a]
    [L.IsKInjective] (l m : I ⟶ L) (h : Homotopy (a ≫ l) (a ≫ m)) :
    Nonempty (Homotopy l m) := by
  let Q := HomotopyCategory.quotient A (.up ℤ)
  letI := isIso_quotient_map a
  refine ⟨HomotopyCategory.homotopyOfEq _ _ ?_⟩
  apply (CochainComplex.IsKInjective.Qh_map_bijective (Q.obj I) L).injective
  apply (cancel_epi (DerivedCategory.Qh.map (Q.map a))).1
  rw [← DerivedCategory.Qh.map_comp,← DerivedCategory.Qh.map_comp,
    ← Q.map_comp,← Q.map_comp]
  exact congrArg DerivedCategory.Qh.map (HomotopyCategory.eq_of_homotopy _ _ h)

end CodexAIGC.KInjectiveLift

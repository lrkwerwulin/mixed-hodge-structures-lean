import CodexAIGCProjectiveSchemePoints

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory HomogeneousLocalization
open scoped CodexAIGC.ProjectiveLineCoordinates

namespace CodexAIGC.ProjectiveSchemePoints

open CodexAIGC.StacksProjPolyChart CodexAIGC.ProjectiveSchemeGeometry
open CodexAIGC.ProjectiveLineCoordinates

attribute [local instance] MvPolynomial.gradedAlgebra

variable {n : ℕ}

theorem exists_point_coordinates (p : ComplexPoint n) : ∃ (i : Fin (n+1)) (z : Fin n → ℂ),
    p.val = Spec.map (CommRingCat.ofHom (evaluate z)) ≫ affineι i := by
  let U := (affineCover ℂ n).openCover
  let x := p.val (IsLocalRing.closedPoint ℂ)
  obtain ⟨i, y, hy⟩ := U.exists_eq x
  let j : Fin (n+1) := i
  have hRange : Set.range p.val ⊆ Set.range (U.f i) := by
    rintro _ ⟨z, rfl⟩
    have hz : z = IsLocalRing.closedPoint ℂ := Subsingleton.elim _ _
    rw [hz]
    exact ⟨y, hy⟩
  let f := IsOpenImmersion.lift (U.f i) p.val hRange
  let g := f ≫ (chartSpecIso j).hom
  have hg : g ≫ affineι j = p.val := by
    change (f ≫ (chartSpecIso j).hom) ≫ (chartSpecIso j).inv ≫ U.f i = p.val
    have hc : (chartSpecIso j).hom ≫ (chartSpecIso j).inv ≫ U.f i = U.f i :=
      (chartSpecIso j).hom_inv_id_assoc _
    rw [Category.assoc, hc]
    exact IsOpenImmersion.lift_fac _ _ _
  obtain ⟨φ, hφ⟩ := Spec.map_surjective g
  have hpoint : Spec.map φ ≫ affineι j = p.val := by
    rw [hφ]
    exact hg
  let C : ℂ →+* MvPolynomial (Fin n) ℂ := MvPolynomial.C
  have hbase : Spec.map φ ≫ Spec.map (CommRingCat.ofHom C) = 𝟙 _ := by
    rw [← affineι_over, ← Category.assoc, hpoint]
    exact p.property
  have hmap : Spec.map (CommRingCat.ofHom (φ.hom.comp C)) =
      Spec.map (CommRingCat.ofHom (RingHom.id ℂ)) := by
    rw [CommRingCat.ofHom_comp, Spec.map_comp, CommRingCat.ofHom_id, Spec.map_id]
    exact hbase
  have hC : φ.hom.comp C = RingHom.id ℂ := congrArg CommRingCat.Hom.hom (Spec.map_injective hmap)
  let z : Fin n → ℂ := fun j => φ.hom (MvPolynomial.X j)
  have hEval : φ.hom = evaluate z := by
    apply MvPolynomial.ringHom_ext
    · intro r
      have hr := DFunLike.congr_fun hC r
      change φ.hom (MvPolynomial.C r) = r at hr
      simpa only [evaluate_C] using hr
    · intro j
      simp [z]
  refine ⟨j, z, ?_⟩
  rw [← hEval]
  exact hpoint.symm

theorem pointOfLine_surjective : Function.Surjective (pointOfLine (n := n)) := by
  intro p
  obtain ⟨i, z, hp⟩ := exists_point_coordinates p
  refine ⟨(line i z).val, Subtype.ext ?_⟩
  have hmem : representative i z ∈ (line i z).val.val := Submodule.subset_span (Set.mem_singleton _)
  have hi : representative i z i ≠ 0 := by simp
  rw [pointOfLine_onChart _ hmem i hi, pointOnChart_coordinates]
  simpa only [representative_succAbove, representative_at, div_one] using hp.symm

/-- The complex points of the actual polynomial `Proj`, over `Spec ℂ`, are
the one-dimensional subspaces with their original homogeneous coordinates. -/
def pointEquiv (n : ℕ) : Line ℂ n ≃ ComplexPoint n :=
  Equiv.ofBijective pointOfLine ⟨pointOfLine_injective, pointOfLine_surjective⟩

theorem pointEquiv_on_affine (i : Fin (n+1)) (L : Domain (K := ℂ) i) :
    (pointEquiv n L.val).val = Spec.map (CommRingCat.ofHom (evaluate (coordinates i L))) ≫ affineι i := by
  change (pointOfLine L.val).val = _
  have hi : normalized i L i ≠ 0 := by simp
  rw [pointOfLine_onChart _ (normalized_mem i L) i hi, pointOnChart_coordinates]
  simp only [normalized_at, div_one]
  rfl

end CodexAIGC.ProjectiveSchemePoints

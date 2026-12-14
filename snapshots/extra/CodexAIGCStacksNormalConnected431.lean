import CodexAIGCStacksNormalCoproduct431
import Mathlib.AlgebraicGeometry.Morphisms.IsIso

/-!
SPDX-License-Identifier: Apache-2.0

Actual fixed-c496 normal-scheme decomposition and connectedness proofs.
Original schemes, affine section rings, prime localizations, categorical
coproducts and scalar structures are retained. No decomposition, quotient
map, finite-component conclusion or desired irreducibility is an input.
Any finite-component, locally Noetherian or Noetherian premise below is the
one appearing in the corresponding original full mathematical statement.
No global domain, regularity or Serre condition is added.

This is an unfrozen source draft. Independent parent/source/API review and
actual native Lean/axiom checks remain pending. A source graph is not a
compiler dependency closure. This does not claim all057J/057K or Ch04.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace AlgebraicGeometry

/-- A connected coproduct of a family of nonempty irreducible schemes is irreducible: only one
summand can occur. -/
theorem irreducibleSpace_coproduct_of_connectedSpace {ι : Type u} (Y : ι → Scheme.{u})
    [∀ i, IsIntegral (Y i)] [ConnectedSpace (∐ Y : Scheme.{u})] :
    IrreducibleSpace (∐ Y : Scheme.{u}) := by
  let : ConnectedSpace (Σ i, Y i) := (sigmaMk Y).connectedSpace_iff.mpr inferInstance
  obtain ⟨i, t, -, heq⟩ := Sigma.isConnected_iff.mp
    (isConnected_univ : IsConnected (Set.univ : Set (Σ i, Y i)))
  have hi : ∀ j : ι, j = i := fun j ↦ by
    obtain ⟨y, -, hxy⟩ : (⟨j, Nonempty.some inferInstance⟩ : Σ i, Y i) ∈ Sigma.mk i '' t :=
      heq ▸ Set.mem_univ _
    exact congrArg Sigma.fst hxy.symm
  have hrange : Set.range (fun x : Y i ↦ (⟨i, x⟩ : Σ j, Y j)) = Set.univ := by
    ext ⟨j, x⟩
    simp only [Set.mem_range, Set.mem_univ, iff_true]
    cases hi j
    exact ⟨x, rfl⟩
  have hsig : IrreducibleSpace (Σ i, Y i) :=
    (irreducibleSpace_def _).mpr (by
      simpa [hrange] using (IrreducibleSpace.isIrreducible_univ (Y i)).image
        (fun x : Y i ↦ (⟨i, x⟩ : Σ j, Y j)) (continuous_sigmaMk (i := i)).continuousOn)
  exact (sigmaMk Y).irreducibleSpace_iff.mp hsig

/-- A connected Noetherian normal scheme is irreducible: by Tag 033M it is a finite disjoint
union of integral schemes, and connectedness leaves only one of them. -/
theorem irreducibleSpace_of_isNormal_of_connectedSpace (X : Scheme.{u}) [IsNoetherian X]
    [ConnectedSpace X] (hX : IsNormal X) : IrreducibleSpace X := by
  obtain ⟨ι, -, Y, -, hintegralY, ⟨e⟩⟩ :=
    (isNormal_iff_exists_iso_finite_coproduct_integral_normal X).mp hX
  let : ∀ i, IsIntegral (Y i) := hintegralY
  let : ConnectedSpace (∐ Y : Scheme.{u}) := e.hom.homeomorph.connectedSpace_iff.mp inferInstance
  let : IrreducibleSpace (∐ Y : Scheme.{u}) := irreducibleSpace_coproduct_of_connectedSpace Y
  exact e.hom.homeomorph.irreducibleSpace_iff.mpr inferInstance

/-- **A connected locally Noetherian normal scheme is integral.** By Tag 033N it is a disjoint
union of normal integral schemes, and a connected disjoint union has a single summand: the
underlying space of a coproduct of schemes is the disjoint union of the underlying spaces, and a
connected subset of a disjoint union lies in one summand. -/
theorem isIntegral_of_isNormal_of_connectedSpace (X : Scheme.{u}) [IsLocallyNoetherian X]
    [IsNormal X] [ConnectedSpace X] : IsIntegral X := by
  obtain ⟨ι, Y, -, hI, ⟨e⟩⟩ :=
    (isNormal_iff_exists_iso_coproduct_integral_normal X).1 inferInstance
  have : ConnectedSpace (∐ Y : Scheme.{u}) :=
    e.hom.homeomorph.surjective.connectedSpace e.hom.homeomorph.continuous
  have : ConnectedSpace (Σ i, Y i) :=
    (sigmaMk Y).symm.surjective.connectedSpace (sigmaMk Y).symm.continuous
  obtain ⟨i, t, -, ht⟩ := Sigma.isConnected_iff.1 (isConnected_univ (α := Σ i, Y i))
  have hsurj : Function.Surjective (Sigma.ι Y i) := by
    intro z
    obtain ⟨⟨j, y⟩, rfl⟩ := (sigmaMk Y).surjective z
    have hmem : (⟨j, y⟩ : Σ i, Y i) ∈ Sigma.mk i '' t := ht ▸ Set.mem_univ _
    obtain ⟨y', -, hy'⟩ := hmem
    cases hy'
    exact ⟨y', (sigmaMk_mk Y i y').symm⟩
  have : Surjective (Sigma.ι Y i) := ⟨hsurj⟩
  have : IsIso (Sigma.ι Y i) :=
    (isIso_iff_isOpenImmersion_and_surjective _).2 ⟨inferInstance, inferInstance⟩
  have := hI i
  have : IsIntegral (∐ Y : Scheme.{u}) := IsIntegral.of_isIso (Sigma.ι Y i)
  exact IsIntegral.of_isIso e.inv

end AlgebraicGeometry

#print axioms AlgebraicGeometry.irreducibleSpace_coproduct_of_connectedSpace
#print axioms AlgebraicGeometry.irreducibleSpace_of_isNormal_of_connectedSpace
#print axioms AlgebraicGeometry.isIntegral_of_isNormal_of_connectedSpace

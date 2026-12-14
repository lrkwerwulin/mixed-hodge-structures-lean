import CodexAIGCStacksEtaleFiniteNeighborhood431
import CodexAIGCStacksElementaryEtaleBaseChange431

/-!
SPDX-License-Identifier: Apache-2.0

The actual finite block of native 00UJ is also an elementary etale neighborhood
of the original source point.  This consumer retains the same tensor product,
localization, source/base maps and distinguished points from the frozen 31-item
producer.  The residue-field isomorphism of the tensor projection is proved by
the actual cartesian-square base-change theorem, then composed with the residue
isomorphism of the actual localization open immersion.

Source-only.  Both parent source reviews and their actual-zero receipts are
pinned by the SourcePlan.  Lean/kernel acceptance remains pending.
The singleton fiber conclusion remains about underlying scheme points, not a
geometric fiber.  This is not a proof of all finite-over-smooth or 057K/057L.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace CodexAIGC.Stacks.EtaleFiniteNeighborhood431

variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
variable {p : PrimeSpectrum R} {q : PrimeSpectrum S}

namespace Data

variable (d : Data R S p q)

/-- The original tensor projection has a residue-field isomorphism at the
original tensor point, by the actual flipped tensor pullback square. -/
theorem tensorToSource_residueFieldMap_isIso :
    IsIso (d.tensorToSource.residueFieldMap d.tensorPoint) := by
  letI : Etale d.baseMap := d.baseMap_etale
  have hb : IsIso (d.baseMap.residueFieldMap d.basePoint) :=
    (EtaleNeighborhood.isElementary_iff d.baseNeighborhood).mp d.baseNeighborhood_isElementary
  exact CodexAIGC.Stacks.ElementaryEtaleBaseChange431.isIso_residueFieldMap_fst_of_isPullback
    d.tensor_square.flip d.basePoint hb d.tensorPoint d.tensorPoint_base

/-- The finite block has the same residue field as the original source at its
actual lifted point: compose the tensor result with the open-immersion map. -/
theorem pieceToSource_residueFieldMap_isIso :
    IsIso (d.pieceToSource.residueFieldMap d.piecePoint) := by
  letI : IsOpenImmersion d.pieceToTensor := d.pieceToTensor_isOpenImmersion
  have ht : IsIso (d.tensorToSource.residueFieldMap (d.pieceToTensor d.piecePoint)) := by
    rw [d.piecePoint_tensor]
    exact d.tensorToSource_residueFieldMap_isIso
  letI := ht
  change IsIso ((d.pieceToTensor ≫ d.tensorToSource).residueFieldMap d.piecePoint)
  rw [Scheme.residueFieldMap_comp]
  infer_instance

/-- The actual finite localization, with its actual map to Spec S and original
lifted point, is an etale neighborhood of the original point q. -/
def sourceNeighborhood : EtaleNeighborhood (Spec (.of S)) q where
  scheme := d.pieceScheme
  point := d.piecePoint
  toBase := d.pieceToSource
  etale_toBase := d.pieceToSource_etale
  map_point := d.piecePoint_source

/-- Elementarity on the source side is a proved conclusion, not an input. -/
theorem sourceNeighborhood_isElementary : d.sourceNeighborhood.IsElementary := by
  rw [EtaleNeighborhood.isElementary_iff]
  exact d.pieceToSource_residueFieldMap_isIso

end Data

/-- Over an arbitrary base, the native 00UJ finite clopen block gives two actual
elementary etale neighborhoods, a true cartesian tensor square, the original
source point and the actual finite singleton fiber.  No Henselian, Noetherian
or desired-neighborhood existence hypothesis occurs. -/
theorem exists_elementary_finite_etale_neighborhood [Algebra.FiniteType R S]
    (p : PrimeSpectrum R) (q : PrimeSpectrum S) [q.asIdeal.LiesOver p.asIdeal]
    [Algebra.QuasiFiniteAt R q.asIdeal] :
    ∃ d : Data R S p q,
      d.baseNeighborhood.IsElementary ∧ d.sourceNeighborhood.IsElementary ∧
      IsFinite d.pieceToBase ∧ Etale d.pieceToSource ∧
      IsOpenImmersion d.pieceToTensor ∧ IsClopen (Set.range d.pieceToTensor) ∧
      IsPullback d.tensorToBase d.tensorToSource d.baseMap
        (Spec.map (CommRingCat.ofHom (algebraMap R S))) ∧
      d.pieceToBase d.piecePoint = d.basePoint ∧ d.pieceToSource d.piecePoint = q ∧
      d.pieceToBase ≫ d.baseMap =
        d.pieceToSource ≫ Spec.map (CommRingCat.ofHom (algebraMap R S)) ∧
      ∀ w : d.pieceScheme, d.pieceToBase w = d.basePoint → w = d.piecePoint := by
  obtain ⟨d⟩ := nonempty_data R S p q
  exact ⟨d, d.baseNeighborhood_isElementary, d.sourceNeighborhood_isElementary,
    d.pieceToBase_isFinite, d.pieceToSource_etale, d.pieceToTensor_isOpenImmersion,
    d.pieceToTensor_isClopen_range, d.tensor_square, d.piecePoint_base,
    d.piecePoint_source, d.over_original_base, d.piece_fiber_unique⟩

end CodexAIGC.Stacks.EtaleFiniteNeighborhood431

#print axioms CodexAIGC.Stacks.EtaleFiniteNeighborhood431.Data.tensorToSource_residueFieldMap_isIso
#print axioms CodexAIGC.Stacks.EtaleFiniteNeighborhood431.Data.pieceToSource_residueFieldMap_isIso
#print axioms CodexAIGC.Stacks.EtaleFiniteNeighborhood431.Data.sourceNeighborhood
#print axioms CodexAIGC.Stacks.EtaleFiniteNeighborhood431.Data.sourceNeighborhood_isElementary
#print axioms CodexAIGC.Stacks.EtaleFiniteNeighborhood431.exists_elementary_finite_etale_neighborhood

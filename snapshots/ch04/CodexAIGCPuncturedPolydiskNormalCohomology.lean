import CodexAIGCContinuousSingularCochainPresheaf
import CodexAIGCPuncturedPolydiskNormalHomotopy

/-! Continuous cohomology of the actual punctured coordinate neighbourhood,
with the isomorphism induced by pullback along its angular projection. -/
noncomputable section
set_option autoImplicit false

open CategoryTheory Opposite ContinuousMap

namespace CodexAIGC.MixedHodge.ContinuousSingular

variable (R : Type) [CommRing R]

/-- The continuous cochain functor carries a topological homotopy equivalence
to a cochain homotopy equivalence, with the arrows reversed. -/
def continuousCochainHomotopyEquiv {M N : Type}
    [TopologicalSpace M] [TopologicalSpace N] (e : M ≃ₕ N) :
    HomotopyEquiv ((continuousCochainFunctor R).obj (op (TopCat.of N)))
      ((continuousCochainFunctor R).obj (op (TopCat.of M))) where
  hom := (continuousCochainFunctor R).map (TopCat.ofHom e.toFun).op
  inv := (continuousCochainFunctor R).map (TopCat.ofHom e.invFun).op
  homotopyHomInvId := by
    let F := continuousCochainFunctor R
    let f : TopCat.of M ⟶ TopCat.of N := TopCat.ofHom e.toFun
    let g : TopCat.of N ⟶ TopCat.of M := TopCat.ofHom e.invFun
    change Homotopy (F.map f.op ≫ F.map g.op) (𝟙 (F.obj _))
    rw [← F.map_comp, ← F.map_id]
    have H : TopCat.Homotopy (g ≫ f) (𝟙 (TopCat.of N)) := e.right_inv.some
    exact continuousCochainHomotopy R H
  homotopyInvHomId := by
    let F := continuousCochainFunctor R
    let f : TopCat.of M ⟶ TopCat.of N := TopCat.ofHom e.toFun
    let g : TopCat.of N ⟶ TopCat.of M := TopCat.ofHom e.invFun
    change Homotopy (F.map g.op ≫ F.map f.op) (𝟙 (F.obj _))
    rw [← F.map_comp, ← F.map_id]
    have H : TopCat.Homotopy (f ≫ g) (𝟙 (TopCat.of M)) := e.left_inv.some
    exact continuousCochainHomotopy R H

end CodexAIGC.MixedHodge.ContinuousSingular

namespace CodexAIGC.PuncturedPolydiskNormalHomotopy

open MixedHodge.ContinuousSingular
open PuncturedPolydiskProduct

variable (R : Type) [CommRing R] {d : ℕ}
variable (K : Finset (Fin d)) (c : Fin d → ℂ) (r : ℝ)
variable (hr : 0 < r) (hc : ∀ i ∈ K, c i = 0)

def continuousCohomologyIso (n : ℕ) :
    ((continuousCochainFunctor R).obj (op (TopCat.of (NormalTorus K)))).homology n ≅
      ((continuousCochainFunctor R).obj (op (TopCat.of ↥(domain K c r)))).homology n :=
  (continuousCochainHomotopyEquiv R (equiv K c r hr hc)).toHomologyIso n

/-- The comparison morphism is the cohomology pullback of the selected angle map. -/
theorem continuousCohomologyIso_hom (n : ℕ) :
    (continuousCohomologyIso R K c r hr hc n).hom =
      HomologicalComplex.homologyMap
        ((continuousCochainFunctor R).map (TopCat.ofHom (equiv K c r hr hc).toFun).op)
        n :=
  rfl

end CodexAIGC.PuncturedPolydiskNormalHomotopy

#print axioms CodexAIGC.MixedHodge.ContinuousSingular.continuousCochainHomotopyEquiv
#print axioms CodexAIGC.PuncturedPolydiskNormalHomotopy.continuousCohomologyIso
#print axioms CodexAIGC.PuncturedPolydiskNormalHomotopy.continuousCohomologyIso_hom

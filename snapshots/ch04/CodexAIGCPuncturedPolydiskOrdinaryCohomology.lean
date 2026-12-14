import CodexAIGCPuncturedPolydiskNormalCohomology
import CodexAIGCRingOrdinaryContinuousComparison
import CodexAIGCAnalyticManifoldLocalTopology
import Mathlib.Topology.Instances.ZMultiples

/-! Ordinary cohomology of the punctured coordinate neighbourhood, computed
using the actual angular map and the chapter's constant sheaf model. -/
noncomputable section
set_option autoImplicit false

open CategoryTheory Topology TopologicalSpace Opposite

namespace CodexAIGC.PuncturedPolydiskNormalHomotopy

open PuncturedPolydiskProduct
open MixedHodge.PetersSteenbrink.Ch04
open MixedHodge.RingContinuousSingular
open AnalyticManifoldLocalTopology

variable {d : ℕ}

theorem domain_locallyContractible (K : Finset (Fin d)) (c : Fin d → ℂ) (r : ℝ) :
    LocallyContractibleSpace ↥(domain K c r) := by
  letI := normed_stronglyLocallyContractible (Fin d → ℂ)
  letI := (isOpen_domain K c r).stronglyLocallyContractibleSpace
  exact StronglyLocallyContractibleSpace.locallyContractible

theorem normal_locallyContractible (K : Finset (Fin d)) :
    LocallyContractibleSpace (NormalTorus K) := by
  letI : ChartedSpace ℝ (AddCircle (1 : ℝ)) :=
    (AddCircle.isLocalHomeomorph_coe (1 : ℝ)).chartedSpace
      (H := ℝ) QuotientAddGroup.mk_surjective
  letI : StronglyLocallyContractibleSpace (ModelPi (fun _ : ↥K => ℝ)) := by
    change StronglyLocallyContractibleSpace (↥K → ℝ)
    exact normed_stronglyLocallyContractible _
  letI : StronglyLocallyContractibleSpace (NormalTorus K) :=
    charted_stronglyLocallyContractible (H := ModelPi (fun _ : ↥K => ℝ))
  exact StronglyLocallyContractibleSpace.locallyContractible

theorem normal_metrizable (K : Finset (Fin d)) : MetrizableSpace (NormalTorus K) := by
  letI : MetrizableSpace (AddCircle (1 : ℝ)) :=
    (AddCircle.homeomorphCircle (T := 1) one_ne_zero).isEmbedding.metrizableSpace
  change MetrizableSpace (↥K → AddCircle (1 : ℝ))
  infer_instance

attribute [local instance] normal_metrizable

variable (R : Type) [CommRing R]
variable (K : Finset (Fin d)) (c : Fin d → ℂ) (r : ℝ)
variable (hr : 0 < r) (hc : ∀ i ∈ K, c i = 0)

/-- The ordinary cohomology comparison is induced by the actual angle map. -/
def ordinaryCohomologyAngularIso (n : ℕ) :
    ordinaryCohomology R (TopCat.of (NormalTorus K)) (n : ℤ) ≅
      ordinaryCohomology R (TopCat.of ↥(domain K c r)) (n : ℤ) :=
  (continuousCohomologyIsoOrdinary R (normal_locallyContractible K) n).symm ≪≫
    continuousCohomologyIso R K c r hr hc n ≪≫
    continuousCohomologyIsoOrdinary R (domain_locallyContractible K c r) n

/-- The cochain comparison square fixes the morphism used on ordinary cohomology. -/
theorem ordinaryCohomologyAngularIso_hom (n : ℕ) :
    (continuousCohomologyIsoOrdinary R (normal_locallyContractible K) n).hom ≫
        (ordinaryCohomologyAngularIso R K c r hr hc n).hom =
      (continuousCohomologyIso R K c r hr hc n).hom ≫
        (continuousCohomologyIsoOrdinary R (domain_locallyContractible K c r) n).hom := by
  simp only [ordinaryCohomologyAngularIso, Iso.trans_hom, Iso.symm_hom,
    Iso.hom_inv_id_assoc] <;> rfl

end CodexAIGC.PuncturedPolydiskNormalHomotopy

#print axioms CodexAIGC.PuncturedPolydiskNormalHomotopy.domain_locallyContractible
#print axioms CodexAIGC.PuncturedPolydiskNormalHomotopy.normal_locallyContractible
#print axioms CodexAIGC.PuncturedPolydiskNormalHomotopy.normal_metrizable
#print axioms CodexAIGC.PuncturedPolydiskNormalHomotopy.ordinaryCohomologyAngularIso
#print axioms CodexAIGC.PuncturedPolydiskNormalHomotopy.ordinaryCohomologyAngularIso_hom

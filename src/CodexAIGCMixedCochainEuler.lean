import CodexAIGCMixedCohomologyGrothendieck
import CodexAIGCNormalizedHodgeEulerTelescope
import CodexAIGCMixedCochainCohomology

/-! Actual finite cochain Euler cancellation for rational mixed Hodge structures. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
namespace CodexAIGC.MixedHodge
open CategoryTheory
namespace MixedHodgeCochainComplex
open MixedGrothendieckGroup

/-- Explicit incoming and outgoing boundary terms; no convergence or support is hidden. -/
theorem euler_telescope (C : CochainComplex MixedHodgeCat.{u} ℤ) (a : ℤ) (N : ℕ) :
    (∑ j ∈ Finset.range N, ((-1 : ℤ)^j) • objectClass (C.X (a+j))) =
      (∑ j ∈ Finset.range N, ((-1 : ℤ)^j) • objectClass (cohomology C (a+j))) +
        objectClass (imageObject (C.d (a-1) a)) -
        ((-1 : ℤ)^N) • objectClass (imageObject (C.d (a+N-1) (a+N))) := by
  let B : ℕ → MixedGrothendieckGroup.{u} := fun j =>
    objectClass (imageObject (C.d (a+j-1) (a+j)))
  have h : ∀ j : ℕ, objectClass (C.X (a+j)) =
      objectClass (cohomology C (a+j)) + B j + B (j+1) := by
    intro j
    have he := (pair C (a+j)).cohomology_objectClass_original
    change objectClass (cohomology C (a+j)) =
      objectClass (C.X (a+j)) - objectClass (imageObject (C.d (a+j-1) (a+j))) -
      objectClass (imageObject (C.d (a+j) (a+j+1))) at he
    have hb : B (j+1) = objectClass (imageObject (C.d (a+j) (a+j+1))) := by
      change objectClass (imageObject (C.d (a+(↑(j+1):ℤ)-1) (a+(↑(j+1):ℤ)))) = _
      have h1 : a+(↑(j+1):ℤ)-1 = a+j := by omega
      have h2 : a+(↑(j+1):ℤ) = a+j+1 := by omega
      rw [h1,h2]
    rw [hb]
    dsimp [B]
    rw [he]
    abel
  have hb0 : B 0 = objectClass (imageObject (C.d (a-1) a)) := by
    change objectClass (imageObject (C.d (a+(0:ℤ)-1) (a+(0:ℤ)))) = _
    rw [add_zero]
  have he := NormalizedRationalMixedHodgeComplex.alternatingSum_telescope
    (fun j => objectClass (C.X (a+j)))
    (fun j => objectClass (cohomology C (a+j))) B h N
  rw [hb0] at he
  exact he

/-- For an actual finite cochain segment, vanishing end images removes the boundary terms. -/
theorem euler_eq_cohomology (C : CochainComplex MixedHodgeCat.{u} ℤ) (a : ℤ) (N : ℕ)
    (hleft : objectClass (imageObject (C.d (a-1) a))=0)
    (hright : objectClass (imageObject (C.d (a+N-1) (a+N)))=0) :
    (∑ j ∈ Finset.range N, ((-1 : ℤ)^j) • objectClass (C.X (a+j))) =
      ∑ j ∈ Finset.range N, ((-1 : ℤ)^j) • objectClass (cohomology C (a+j)) := by
  rw [euler_telescope C a N, hleft, hright]
  simp

end MixedHodgeCochainComplex
end CodexAIGC.MixedHodge






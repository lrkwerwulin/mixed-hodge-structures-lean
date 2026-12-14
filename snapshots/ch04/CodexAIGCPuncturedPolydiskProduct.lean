import CodexAIGCPuncturedDiskPolar
import CodexAIGCContinuousTorusQuotient
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Homeomorph.Lemmas

noncomputable section
set_option autoImplicit false

namespace CodexAIGC.PuncturedPolydiskProduct

open Set Metric

variable {d : ℕ}

abbrev Radius (r : ℝ) := ↥(Ioo (0 : ℝ) r)

abbrev Parameter (K : Finset (Fin d)) (c : Fin d → ℂ) (r : ℝ) :=
  (↥K → Radius r) × (∀ i : {i // i ∉ K}, ↥(ball (c i.val) r))

local notation "𝕋" => AddCircle (1 : ℝ)

private def axis (K : Finset (Fin d)) (c : Fin d → ℂ) (r : ℝ) (i : Fin d) : Set ℂ :=
  if i ∈ K then ball (c i) r \ {0} else ball (c i) r

def domain (K : Finset (Fin d)) (c : Fin d → ℂ) (r : ℝ) : Set (Fin d → ℂ) :=
  univ.pi (axis K c r)

theorem isOpen_domain (K : Finset (Fin d)) (c : Fin d → ℂ) (r : ℝ) :
    IsOpen (domain K c r) := by
  apply isOpen_set_pi finite_univ
  intro i _
  by_cases h : i ∈ K
  · rw [axis, if_pos h]
    exact isOpen_ball.sdiff isClosed_singleton
  · rw [axis, if_neg h]
    exact isOpen_ball

private def coordinateProduct {ι E : Type} [TopologicalSpace E] (S : ι → Set E) : ↥(univ.pi S) ≃ₜ (∀ i, S i) where
  toFun z i := ⟨z.val i, z.property i (mem_univ i)⟩
  invFun z := ⟨fun i => (z i).val, fun i _ => (z i).property⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := funext (fun _ => Subtype.ext rfl)
  continuous_toFun := continuous_pi (fun i =>
    ((continuous_apply i).comp continuous_subtype_val).subtype_mk _)
  continuous_invFun := (continuous_pi (fun i =>
    continuous_subtype_val.comp (continuous_apply i))).subtype_mk _

/-- The original punctured coordinate polydisk is a product of its radial
and unpunctured coordinates with one normal circle for each active branch. -/
def model (K : Finset (Fin d)) (c : Fin d → ℂ) (r : ℝ) (hc : ∀ i ∈ K, c i = 0) :
    ↥(domain K c r) ≃ₜ Parameter K c r × (↥K → 𝕋) := by
  let a := axis K c r
  let e₁ := coordinateProduct a
  let e₂ := Homeomorph.piEquivPiSubtypeProd (fun i => i ∈ K) (fun i => ↥(a i))
  let eθ := AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero
  let eK : (∀ i : ↥K, ↥(a i.val)) ≃ₜ (↥K → Radius r × 𝕋) :=
    Homeomorph.piCongrRight (fun i =>
      (Homeomorph.setCongr (show a i.val = ball (0 : ℂ) r \ {0} by
        simp only [a, axis, if_pos i.property, hc i.val i.property])).trans
        ((PuncturedDisk.polarHomeomorph r).trans ((Homeomorph.refl _).prodCongr eθ.symm)))
  let eU : (∀ i : {i // i ∉ K}, ↥(a i.val)) ≃ₜ (∀ i : {i // i ∉ K}, ↥(ball (c i.val) r)) :=
    Homeomorph.piCongrRight (fun i => Homeomorph.setCongr (if_neg i.property))
  let U := ∀ i : {i // i ∉ K}, ↥(ball (c i.val) r)
  let e₃ : ((↥K → Radius r × 𝕋) × U) ≃ₜ (Parameter K c r × (↥K → 𝕋)) :=
    { toFun z := ((fun i => (z.1 i).1, z.2), fun i => (z.1 i).2)
      invFun z := (fun i => (z.1.1 i, z.2 i), z.1.2)
      left_inv z := by cases z; rfl
      right_inv z := by cases z; rfl
      continuous_toFun :=
        ((continuous_pi (fun i => continuous_fst.comp ((continuous_apply i).comp continuous_fst))).prodMk
          continuous_snd).prodMk
          (continuous_pi (fun i => continuous_snd.comp ((continuous_apply i).comp continuous_fst)))
      continuous_invFun := (continuous_pi (fun i =>
        ((continuous_apply i).comp continuous_fst.fst).prodMk
          ((continuous_apply i).comp continuous_snd))).prodMk continuous_fst.snd }
  exact e₁.trans (e₂.trans ((eK.prodCongr eU).trans e₃))

/-- The radial and unpunctured parameter is contractible. -/
theorem contractible (K : Finset (Fin d)) (c : Fin d → ℂ) (r : ℝ) (hr : 0 < r) :
    ContractibleSpace (Parameter K c r) := by
  let A : ↥K → Set ℝ := fun _ => Ioo 0 r
  let B : {i // i ∉ K} → Set ℂ := fun i => ball (c i.val) r
  have hA : Convex ℝ (univ.pi A) := convex_pi (fun _ _ => convex_Ioo 0 r)
  have hB : Convex ℝ (univ.pi B) := convex_pi (fun i _ => convex_ball (c i.val) r)
  letI : ContractibleSpace (↥K → Radius r) := (coordinateProduct A).contractibleSpace_iff.1
    (hA.contractibleSpace ⟨fun _ => r/2, fun _ _ => by
      change 0 < r/2 ∧ r/2 < r
      constructor <;> linarith⟩)
  letI : ContractibleSpace (∀ i : {i // i ∉ K}, ↥(ball (c i.val) r)) :=
    (coordinateProduct B).contractibleSpace_iff.1
      (hB.contractibleSpace ⟨fun i => c i.val, fun _ _ => mem_ball_self hr⟩)
  infer_instance

/-- The real cover of the normal angular coordinates is locally path connected. -/
theorem cover_locPathConnected (K : Finset (Fin d)) (c : Fin d → ℂ) (r : ℝ) :
    LocPathConnectedSpace (Parameter K c r × (↥K → ℝ)) := by
  let A : ↥K → Set ℝ := fun _ => Ioo 0 r
  let B : {i // i ∉ K} → Set ℂ := fun i => ball (c i.val) r
  let I := ↥K → ℝ
  let S := (univ.pi A ×ˢ univ.pi B) ×ˢ (univ : Set I)
  have hA : IsOpen (univ.pi A) := isOpen_set_pi finite_univ (fun _ _ => isOpen_Ioo)
  have hB : IsOpen (univ.pi B) := isOpen_set_pi finite_univ (fun _ _ => isOpen_ball)
  have hS : IsOpen S := (hA.prod hB).prod isOpen_univ
  letI : LocPathConnectedSpace (((↥K → ℝ) × ({i // i ∉ K} → ℂ)) × I) :=
    LocPathConnectedSpace.of_bases (fun _ => Metric.nhds_basis_ball) (fun _ _ hr => isPathConnected_ball hr)
  letI : LocPathConnectedSpace S := hS.locPathConnectedSpace
  let e : ↥S ≃ₜ Parameter K c r × I :=
    (Homeomorph.Set.prod _ _).trans
      (((Homeomorph.Set.prod _ _).prodCongr (Homeomorph.Set.univ I)).trans
        (((coordinateProduct A).prodCongr (coordinateProduct B)).prodCongr (Homeomorph.refl I)))
  exact e.isQuotientMap.locPathConnectedSpace

#print axioms model
#print axioms contractible
#print axioms cover_locPathConnected

end CodexAIGC.PuncturedPolydiskProduct

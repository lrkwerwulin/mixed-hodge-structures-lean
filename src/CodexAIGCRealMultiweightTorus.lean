import CodexAIGCRealHodgeSubquotientHelpers
import CodexAIGCRealHodgeTorus

/-! Real points of the Deligne torus on a full multiweight real Hodge
structure. This uses the actual descended real weight direct sum. -/
noncomputable section
open scoped DirectSum
namespace CodexAIGC.MixedHodge.RealHodgeStructure
open RealComplexification
variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

def multiweightTorusEquiv (H : RealHodgeStructure V) (z : ℂˣ) : V ≃ₗ[ℝ] V :=
  H.weightDecompositionEquiv.symm.trans
    ((DirectSum.congrLinearEquiv (fun k => (H.weightPure k).realHodgeTorusAction z)).trans
      H.weightDecompositionEquiv)

theorem multiweightTorusEquiv_weightPart (H : RealHodgeStructure V) (z : ℂˣ)
    (k : ℤ) (v : H.weightPart k) : H.multiweightTorusEquiv z v =
      ((H.weightPure k).realHodgeTorusAction z v : V) := by
  have hv : H.weightDecompositionEquiv.symm (v:V) = DirectSum.of (fun j => H.weightPart j) k v := by
    apply H.weightDecompositionEquiv.injective
    simp [weightDecompositionEquiv,DirectSum.coeLinearMap_of]
  change H.weightDecompositionEquiv
    (DirectSum.lmap (fun k => ((H.weightPure k).realHodgeTorusAction z).toLinearMap)
      (H.weightDecompositionEquiv.symm (v:V))) = _
  rw [hv,DirectSum.lmap_of]
  exact DirectSum.coeLinearMap_of H.weightPart k _

def realHodgeTorusAction (H : RealHodgeStructure V) : ℂˣ →* (V ≃ₗ[ℝ] V) where
  toFun := H.multiweightTorusEquiv
  map_one' := by
    apply LinearEquiv.toLinearMap_injective
    apply InternalFamily.linear_ext H.weightPart H.weightParts_isInternal
    intro k v
    change H.multiweightTorusEquiv 1 v=(v:V)
    rw [H.multiweightTorusEquiv_weightPart,map_one]
    rfl
  map_mul' := by
    intro z w
    apply LinearEquiv.toLinearMap_injective
    apply InternalFamily.linear_ext H.weightPart H.weightParts_isInternal
    intro k v
    change H.multiweightTorusEquiv (z*w) v=
      H.multiweightTorusEquiv z (H.multiweightTorusEquiv w v)
    rw [H.multiweightTorusEquiv_weightPart,H.multiweightTorusEquiv_weightPart,
      H.multiweightTorusEquiv_weightPart,map_mul]
    rfl

theorem realHodgeTorusAction_weightPart (H : RealHodgeStructure V) (z : ℂˣ)
    (k : ℤ) (v : H.weightPart k) : H.realHodgeTorusAction z v =
      ((H.weightPure k).realHodgeTorusAction z v : V) :=
  H.multiweightTorusEquiv_weightPart z k v

theorem realHodgeTorusAction_inclusion (H : RealHodgeStructure V) (z : ℂˣ) (k : ℤ) :
    (H.realHodgeTorusAction z).toLinearMap.comp (H.weightPart k).subtype =
      (H.weightPart k).subtype.comp ((H.weightPure k).realHodgeTorusAction z).toLinearMap := by
  apply LinearMap.ext
  intro v
  exact H.realHodgeTorusAction_weightPart z k v

theorem realHodgeTorusAction_complex_inclusion (H : RealHodgeStructure V) (z : ℂˣ) (k : ℤ) :
    ((H.realHodgeTorusAction z).toLinearMap.baseChange ℂ).comp
      ((H.weightPart k).subtype.baseChange ℂ) =
      ((H.weightPart k).subtype.baseChange ℂ).comp ((H.weightPure k).hodgeTorusAction z).toLinearMap := by
  have h := congrArg (fun f : H.weightPart k →ₗ[ℝ] V => f.baseChange ℂ)
    (H.realHodgeTorusAction_inclusion z k)
  rw [LinearMap.baseChange_comp,LinearMap.baseChange_comp,
    (H.weightPure k).realHodgeTorusAction_baseChange] at h
  exact h

theorem realHodgeTorusAction_component (H : RealHodgeStructure V) (z : ℂˣ)
    (p q : ℤ) (v : H.component (p,q)) :
    ((H.realHodgeTorusAction z).toLinearMap.baseChange ℂ) v =
      ((z:ℂ)^(-p)*(star (z:ℂ))^(-q)) • (v:Carrier V) := by
  have hv : (v:Carrier V) ∈ (H.weightComponent (p+q) p).map
      ((H.weightPart (p+q)).subtype.baseChange ℂ) := by
    rw [H.weightComponent_map]
    simp
  obtain ⟨x,hx,hv⟩ := hv
  have hxp : x ∈ (H.weightPure (p+q)).component p (p+q-p) := by
    rw [H.weightPure_component]
    exact hx
  have h := LinearMap.congr_fun (H.realHodgeTorusAction_complex_inclusion z (p+q)) x
  change ((H.realHodgeTorusAction z).toLinearMap.baseChange ℂ)
    (((H.weightPart (p+q)).subtype.baseChange ℂ) x) = _ at h
  rw [hv] at h
  have hp := (H.weightPure (p+q)).hodgeTorusAction_component z p ⟨x,hxp⟩
  change ((H.weightPure (p+q)).hodgeTorusAction z).toLinearMap x =
    ((z:ℂ)^(-p)*(star (z:ℂ))^(-(p+q-p))) • x at hp
  rw [LinearMap.comp_apply,hp,map_smul,hv] at h
  simpa using h

theorem realHodgeTorusAction_real_scalar_weight (H : RealHodgeStructure V) (r : ℝˣ)
    (k : ℤ) (v : H.weightPart k) :
    H.realHodgeTorusAction (HodgeTorus.realScalarEmbedding r) v=(r:ℝ)^(-k) • (v:V) := by
  rw [H.realHodgeTorusAction_weightPart]
  have h := LinearMap.congr_fun ((H.weightPure k).realHodgeTorusAction_real_scalar r) v
  exact congrArg (fun x : H.weightPart k => (x:V)) h

end CodexAIGC.MixedHodge.RealHodgeStructure

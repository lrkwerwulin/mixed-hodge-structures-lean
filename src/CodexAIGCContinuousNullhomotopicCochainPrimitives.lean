import CodexAIGCContinuousPointPositiveExactness
import Mathlib.Topology.Homotopy.LocallyContractible

/-! Null-homotopic inclusions give actual positive cochain primitives.
Classical local contractibility is used as stated, not strengthened to a
basis of open contractible neighborhoods. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory Opposite TopologicalSpace Topology
namespace CodexAIGC.MixedHodge.ContinuousSingular
variable (R : Type) [CommRing R]

lemma cochain_homotopy_transfers_primitive {C D : CochainComplex (ModuleCat.{0} R) ℕ}
    {f g : C ⟶ D} (H : Homotopy f g) (n : ℕ) (φ : C.X (n+1))
    (hφ : (C.d (n+1) (n+2)) φ = 0) (β : D.X n)
    (hβ : (D.d n (n+1)) β = (g.f (n+1)) φ) :
    ∃ γ : D.X n, (D.d n (n+1)) γ = (f.f (n+1)) φ := by
  refine ⟨(H.hom (n+1) n) φ + β,?_⟩
  have h := ConcreteCategory.congr_hom (H.comm (n+1)) φ
  rw [Homotopy.prevD_succ_cochainComplex,Homotopy.dNext_cochainComplex] at h
  change (f.f (n+1)) φ =
    (H.hom (n+2) (n+1)) ((C.d (n+1) (n+2)) φ) +
    (D.d n (n+1)) ((H.hom (n+1) n) φ) + (g.f (n+1)) φ at h
  rw [hφ,map_zero,zero_add,←hβ] at h
  simpa only [map_add] using h.symm

lemma nullhomotopic_positive_cocycle_primitive {X Y : TopCat.{0}}
    (f : X ⟶ Y) (hf : f.hom.Nullhomotopic) (n : ℕ)
    (φ : ((continuousCochainFunctor R).obj (op Y)).X (n+1))
    (hφ : (((continuousCochainFunctor R).obj (op Y)).d (n+1) (n+2)) φ = 0) :
    ∃ β : ((continuousCochainFunctor R).obj (op X)).X n,
      (((continuousCochainFunctor R).obj (op X)).d n (n+1)) β =
        (((continuousCochainFunctor R).map f.op).f (n+1)) φ := by
  obtain ⟨y,⟨H⟩⟩ := hf
  let c : X ⟶ Y := TopCat.ofHom (ContinuousMap.const X y)
  let p : X ⟶ TopCat.of PUnit := TopCat.ofHom (ContinuousMap.const X PUnit.unit)
  let q : TopCat.of PUnit ⟶ Y := TopCat.ofHom (ContinuousMap.const PUnit y)
  let a := (continuousCochainFunctor R).map q.op
  let b := (continuousCochainFunctor R).map p.op
  have ha : (((continuousCochainFunctor R).obj (op (TopCat.of PUnit))).d (n+1) (n+2))
      ((a.f (n+1)) φ) = 0 := by
    have h := ConcreteCategory.congr_hom (a.comm (n+1) (n+2)) φ
    change _ = (a.f (n+2)) ((((continuousCochainFunctor R).obj (op Y)).d (n+1) (n+2)) φ) at h
    rw [hφ,map_zero] at h
    exact h
  obtain ⟨β,hβ⟩ := continuousPoint_positive_cocycle_primitive R n ((a.f (n+1)) φ) ha
  have hc : (continuousCochainFunctor R).map c.op = a ≫ b := by
    change (continuousCochainFunctor R).map (p ≫ q).op = _
    exact (continuousCochainFunctor R).map_comp q.op p.op
  apply cochain_homotopy_transfers_primitive R (continuousCochainHomotopy R H) n φ hφ
    ((b.f n) β)
  have h := ConcreteCategory.congr_hom (b.comm n (n+1)) β
  change (((continuousCochainFunctor R).obj (op X)).d n (n+1)) ((b.f n) β) =
    (b.f (n+1)) ((((continuousCochainFunctor R).obj (op (TopCat.of PUnit))).d n (n+1)) β) at h
  rw [hβ] at h
  change (((continuousCochainFunctor R).obj (op X)).d n (n+1)) ((b.f n) β) =
    (((continuousCochainFunctor R).map c.op).f (n+1)) φ
  rw [hc,HomologicalComplex.comp_f]
  exact h
end CodexAIGC.MixedHodge.ContinuousSingular


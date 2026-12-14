import CodexAIGCCochainDirectSum
noncomputable section
universe u
namespace CodexAIGC.MixedHodge.CochainDirectSum
open CategoryTheory
open scoped DirectSum
variable {K : Type u} [Field K] {I : Type u} [DecidableEq I]
variable (C : I → CochainComplex (ModuleCat.{u} K) ℤ)

def inclusion (i : I) : C i ⟶ complex C where
  f n := ModuleCat.ofHom (DirectSum.lof K I (fun i => (C i).X n) i)
  comm' n m _ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact DirectSum.lmap_lof (fun i => ((C i).d n m).hom) i x

def desc {D : CochainComplex (ModuleCat.{u} K) ℤ} (f : ∀ i, C i ⟶ D) : complex C ⟶ D where
  f n := ModuleCat.ofHom (DirectSum.toModule K I _ (fun i => (f i |>.f n).hom))
  comm' n m _ := by
    apply ModuleCat.hom_ext
    apply DirectSum.linearMap_ext
    intro i
    apply LinearMap.ext
    intro x
    change ((D.d n m).hom
      (DirectSum.toModule K I _ (fun i => (f i |>.f n).hom)
        (DirectSum.lof K I (fun i => (C i).X n) i x))) =
      DirectSum.toModule K I _ (fun i => (f i |>.f m).hom)
        (DirectSum.lmap (fun i => ((C i).d n m).hom)
          (DirectSum.lof K I (fun i => (C i).X n) i x))
    rw [DirectSum.toModule_lof,DirectSum.lmap_lof,DirectSum.toModule_lof]
    exact congrArg (fun h => h.hom x) ((f i).comm n m)

theorem desc_lof {D : CochainComplex (ModuleCat.{u} K) ℤ} (f : ∀ i, C i ⟶ D)
    (n : ℤ) (i : I) (x : (C i).X n) :
    ((desc C f).f n).hom (DirectSum.lof K I (fun i => (C i).X n) i x) = ((f i).f n).hom x := by
  change DirectSum.toModule K I _ (fun i => ((f i).f n).hom) _ = _
  exact DirectSum.toModule_lof K (M := fun i => (C i).X n)
    (φ := fun i => ((f i).f n).hom) i x
end CodexAIGC.MixedHodge.CochainDirectSum

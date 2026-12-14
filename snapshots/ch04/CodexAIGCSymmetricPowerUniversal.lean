import CodexAIGCSymmetricPowerMap

noncomputable section
set_option autoImplicit false
open scoped TensorProduct
namespace CodexAIGC.SymmetricPowerUniversal
universe u v w
variable {R ι : Type u} [CommRing R]
  {M : Type v} [AddCommGroup M] [Module R M]
  {N : Type w} [AddCommGroup N] [Module R N]

theorem respects (L : MultilinearMap R (fun _ : ι => M) N)
    (hL : ∀ (e : Equiv.Perm ι) (f : ι → M),L (fun i => f (e i))=L f)
    (x y : ⨂[R] (_ : ι),M) (h : addConGen (SymmetricPower.Rel R ι M) x y) :
    PiTensorProduct.lift L x = PiTensorProduct.lift L y := by
  induction h with
  | of x y h =>
    cases h with
    | perm e f =>
      simpa only [PiTensorProduct.lift.tprod] using (hL e f).symm
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | add _ _ ih₁ ih₂ => rw [map_add,map_add,ih₁,ih₂]

def lift (L : MultilinearMap R (fun _ : ι => M) N)
    (hL : ∀ (e : Equiv.Perm ι) (f : ι → M),L (fun i => f (e i))=L f) :
    SymmetricPower R ι M →ₗ[R] N where
  __ := AddCon.lift _ (PiTensorProduct.lift L).toAddMonoidHom (respects L hL)
  map_smul' r x := by
    refine AddCon.induction_on x ?_
    intro y
    exact (PiTensorProduct.lift L).map_smul r y

theorem lift_tprod (L : MultilinearMap R (fun _ : ι => M) N)
    (hL : ∀ (e : Equiv.Perm ι) (f : ι → M),L (fun i => f (e i))=L f) (f : ι → M) :
    lift L hL (SymmetricPower.tprod R f) = L f := by
  change PiTensorProduct.lift L (PiTensorProduct.tprod R f) = _
  simp only [PiTensorProduct.lift.tprod]

theorem unique (L : MultilinearMap R (fun _ : ι => M) N)
    (hL : ∀ (e : Equiv.Perm ι) (f : ι → M),L (fun i => f (e i))=L f)
    (g : SymmetricPower R ι M →ₗ[R] N)
    (hg : ∀ f,g (SymmetricPower.tprod R f)=L f) : g=lift L hL := by
  apply SymmetricPowerMap.linearMap_ext
  intro f
  exact (hg f).trans (lift_tprod L hL f).symm

end CodexAIGC.SymmetricPowerUniversal

import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.Quotient.Defs
import Mathlib.LinearAlgebra.Quotient.Basic

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open scoped TensorProduct
namespace CodexAIGC.AlgebraTensorPair
variable {K A G N : Type} [CommRing K] [CommRing A] [Algebra K A]
  [AddCommGroup G]
  [AddCommGroup N] [Module K N] [Module A N] [IsScalarTower K A N]

def bilinear (b : G →ₗ[ℤ] N) : A →ₗ[K] G →ₗ[ℤ] N where
  toFun a := {
    toFun g := a • b g
    map_add' x y := by rw [map_add,smul_add]
    map_smul' r g := by rw [map_smul]; exact smul_comm a r (b g) }
  map_add' a c := by ext g; exact add_smul a c (b g)
  map_smul' r a := by ext g; exact smul_assoc r a (b g)

def tensor (b : G →ₗ[ℤ] N) : A ⊗[ℤ] G →ₗ[K] N :=
  TensorProduct.AlgebraTensorModule.lift (bilinear b)

theorem tensor_tmul (b : G →ₗ[ℤ] N) (a : A) (g : G) : tensor (K := K) b (a ⊗ₜ[ℤ] g) = a • b g := rfl

variable {M : Type} [AddCommGroup M] [Module K M]

variable [Module A M] [IsScalarTower K A M]

theorem kill_relation (a : M →ₗ[A] N) (b : G →ₗ[ℤ] N)
    (f : A) (m : M) (c : A) (g : G) (h : a m = c • b g) :
    ((a.restrictScalars K).coprod (tensor (K := K) b)) (f • m,-((f*c) ⊗ₜ[ℤ] g)) = 0 := by
  change a (f • m) + tensor (K := K) b (-((f*c) ⊗ₜ[ℤ] g)) = 0
  rw [map_neg,tensor_tmul,map_smul,h,smul_smul,add_neg_cancel]

theorem presentation_ker {I : Type} (a : M →ₗ[A] N) (b : G →ₗ[ℤ] N)
    (d : I → M) (c : I → A) (t : I → G) (h : ∀ i, a (d i) = c i • b (t i)) :
    Submodule.span K (Set.range (fun z : A × I =>
      (z.1 • d z.2,-((z.1*c z.2) ⊗ₜ[ℤ] t z.2)))) ≤
        LinearMap.ker ((a.restrictScalars K).coprod (tensor (K := K) b)) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨f,i⟩,rfl⟩
  exact kill_relation a b f (d i) (c i) (t i) (h i)

theorem pair_ext {u v : M × (A ⊗[ℤ] G) →ₗ[K] N}
    (h : ∀ m a g, u (m,a ⊗ₜ[ℤ] g) = v (m,a ⊗ₜ[ℤ] g)) : u = v := by
  apply LinearMap.prod_ext
  · apply LinearMap.ext
    intro m
    simpa only [LinearMap.comp_apply,LinearMap.inl_apply,TensorProduct.zero_tmul] using h m 0 0
  · apply TensorProduct.AlgebraTensorModule.ext
    intro a g
    exact h 0 a g

theorem exists_quotient (P : Submodule K (M × (A ⊗[ℤ] G)))
    (a : M →ₗ[K] N) (b : G →ₗ[ℤ] N)
    (hP : P ≤ LinearMap.ker (a.coprod (tensor b))) :
    ∃! L : (M × (A ⊗[ℤ] G)) ⧸ P →ₗ[K] N,
      ∀ m f g, L (P.mkQ (m,f ⊗ₜ[ℤ] g)) = a m + f • b g := by
  let L := P.liftQ (a.coprod (tensor b)) hP
  have hL (m : M) (f : A) (g : G) : L (P.mkQ (m,f ⊗ₜ[ℤ] g)) = a m + f • b g := rfl
  refine ⟨L,hL,?_⟩
  intro u hu
  have h : u.comp P.mkQ = L.comp P.mkQ :=
    pair_ext (fun m f g => (hu m f g).trans (hL m f g).symm)
  apply LinearMap.ext
  intro q
  obtain ⟨z,rfl⟩ := P.mkQ_surjective q
  exact LinearMap.congr_fun h z

end CodexAIGC.AlgebraTensorPair

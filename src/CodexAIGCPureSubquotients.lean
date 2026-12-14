import CodexAIGCPureMorphisms
import CodexAIGCWeightFiltration

/-! Induced pure structures on the actual rational kernel, range, and cokernel.
Purity is derived from opposedness and preservation; it is never an input. -/

noncomputable section

namespace CodexAIGC.MixedHodge

open Complexification

variable {U V V' : Type*}
  [AddCommGroup U] [Module ℚ U]
  [AddCommGroup V] [Module ℚ V]
  [AddCommGroup V'] [Module ℚ V']

theorem conjSubmodule_comap_baseChange (i : U →ₗ[ℚ] V)
    (P : Submodule ℂ (Carrier V)) :
    conjSubmodule (P.comap (i.baseChange ℂ)) =
      (conjSubmodule P).comap (i.baseChange ℂ) := by
  ext x
  simp [Submodule.mem_comap]

/-- Flat scalar extension identifies the image of the actual rational kernel. -/
theorem rational_kernel_embedding_range (f : V →ₗ[ℚ] V') :
    LinearMap.range ((LinearMap.ker f).subtype.baseChange ℂ) =
      LinearMap.ker (f.baseChange ℂ) := by
  have he : Function.Exact ((LinearMap.ker f).subtype.baseChange ℂ) (f.baseChange ℂ) :=
    Module.Flat.lTensor_exact ℂ f.exact_subtype_ker_map
  exact (LinearMap.exact_iff.mp he).symm

theorem rational_range_embedding_range (f : V →ₗ[ℚ] V') :
    LinearMap.range ((LinearMap.range f).subtype.baseChange ℂ) =
      LinearMap.range (f.baseChange ℂ) := by
  change (LinearMap.range f).baseChange ℂ = _
  simpa using baseChange_map f (⊤ : Submodule ℚ V)

theorem rational_quotient_projection_kernel (P : Submodule ℚ V) :
    LinearMap.ker (P.mkQ.baseChange ℂ) = LinearMap.range (P.subtype.baseChange ℂ) := by
  have he : Function.Exact (P.subtype.baseChange ℂ) (P.mkQ.baseChange ℂ) :=
    Module.Flat.lTensor_exact ℂ (LinearMap.exact_subtype_mkQ P)
  exact LinearMap.exact_iff.mp he

section ComplementRestriction

variable {R A B C : Type*} [Ring R]
  [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
  [AddCommGroup C] [Module R C]

/-- An embedded kernel inherits a complementary pair from a pair-preserving map. -/
theorem kernel_comap_isCompl (i : A →ₗ[R] B) (f : B →ₗ[R] C)
    (hi : Function.Injective i) (hr : LinearMap.range i = LinearMap.ker f)
    (P P' : Submodule R B) (Q Q' : Submodule R C)
    (hP : IsCompl P P') (hQ : IsCompl Q Q')
    (hp : ∀ x ∈ P, f x ∈ Q) (hp' : ∀ x ∈ P', f x ∈ Q') :
    IsCompl (P.comap i) (P'.comap i) := by
  constructor
  · apply Submodule.disjoint_def.mpr
    intro x hx hx'
    apply hi
    simpa using Submodule.disjoint_def.mp hP.disjoint (i x) hx hx'
  · apply codisjoint_iff.mpr
    apply top_unique
    intro x _
    have hxs : i x ∈ P ⊔ P' := by rw [hP.sup_eq_top]; trivial
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp hxs
    have hxk : f (i x) = 0 := by
      have hxrange : i x ∈ LinearMap.range i := ⟨x, rfl⟩
      rw [hr] at hxrange
      exact hxrange
    have hsum : f a + f b = 0 := by rw [← map_add, hab, hxk]
    obtain ⟨hfa, hfb⟩ := Submodule.disjoint_iff_add_eq_zero.mp hQ.disjoint
      (hp a ha) (hp' b hb) hsum
    have har : a ∈ LinearMap.range i := by rw [hr]; exact hfa
    have hbr : b ∈ LinearMap.range i := by rw [hr]; exact hfb
    obtain ⟨a', ha'⟩ := har
    obtain ⟨b', hb'⟩ := hbr
    apply Submodule.mem_sup.mpr
    refine ⟨a', ?_, b', ?_, ?_⟩
    · change i a' ∈ P
      rw [ha']; exact ha
    · change i b' ∈ P'
      rw [hb']; exact hb
    · apply hi
      rw [map_add, ha', hb', hab]

/-- An embedded range inherits a complementary pair from a pair-preserving map. -/
theorem range_comap_isCompl (i : A →ₗ[R] C) (f : B →ₗ[R] C)
    (hi : Function.Injective i) (hr : LinearMap.range i = LinearMap.range f)
    (P P' : Submodule R B) (Q Q' : Submodule R C)
    (hP : IsCompl P P') (hQ : IsCompl Q Q')
    (hp : ∀ x ∈ P, f x ∈ Q) (hp' : ∀ x ∈ P', f x ∈ Q') :
    IsCompl (Q.comap i) (Q'.comap i) := by
  constructor
  · apply Submodule.disjoint_def.mpr
    intro x hx hx'
    apply hi
    simpa using Submodule.disjoint_def.mp hQ.disjoint (i x) hx hx'
  · apply codisjoint_iff.mpr
    apply top_unique
    intro x _
    have hxr : i x ∈ LinearMap.range f := by rw [← hr]; exact ⟨x, rfl⟩
    obtain ⟨v, hv⟩ := hxr
    have hvs : v ∈ P ⊔ P' := by rw [hP.sup_eq_top]; trivial
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp hvs
    have har : f a ∈ LinearMap.range i := by rw [hr]; exact ⟨a, rfl⟩
    have hbr : f b ∈ LinearMap.range i := by rw [hr]; exact ⟨b, rfl⟩
    obtain ⟨a', ha'⟩ := har
    obtain ⟨b', hb'⟩ := hbr
    apply Submodule.mem_sup.mpr
    refine ⟨a', ?_, b', ?_, ?_⟩
    · change i a' ∈ Q
      rw [ha']; exact hp a ha
    · change i b' ∈ Q'
      rw [hb']; exact hp' b hb
    · apply hi
      rw [map_add, ha', hb', ← map_add, hab, hv]

theorem kernel_split_of_comap_isCompl (i : A →ₗ[R] B) (q : B →ₗ[R] C)
    (hr : LinearMap.range i = LinearMap.ker q) (P P' : Submodule R B)
    (h : IsCompl (P.comap i) (P'.comap i)) :
    LinearMap.ker q = (LinearMap.ker q ⊓ P) ⊔ (LinearMap.ker q ⊓ P') := by
  calc
    LinearMap.ker q = LinearMap.range i := hr.symm
    _ = (⊤ : Submodule R A).map i := (Submodule.map_top i).symm
    _ = ((P.comap i) ⊔ (P'.comap i)).map i := by rw [h.sup_eq_top]
    _ = (LinearMap.ker q ⊓ P) ⊔ (LinearMap.ker q ⊓ P') := by
      rw [Submodule.map_sup, Submodule.map_comap_eq, Submodule.map_comap_eq, hr]

/-- A quotient by a kernel split by a complementary pair inherits that pair. -/
theorem quotient_map_isCompl (q : B →ₗ[R] C) (hq : Function.Surjective q)
    (P P' : Submodule R B) (hP : IsCompl P P')
    (hsplit : LinearMap.ker q = (LinearMap.ker q ⊓ P) ⊔ (LinearMap.ker q ⊓ P')) :
    IsCompl (P.map q) (P'.map q) := by
  constructor
  · apply Submodule.disjoint_def.mpr
    intro y hy hy'
    obtain ⟨a, ha, hqa⟩ := hy
    obtain ⟨b, hb, hqb⟩ := hy'
    have habk : a - b ∈ LinearMap.ker q := by
      change q (a - b) = 0
      rw [map_sub, hqa, hqb, sub_self]
    rw [hsplit] at habk
    obtain ⟨c, hc, d, hd, hcd⟩ := Submodule.mem_sup.mp habk
    have hzero : (a - c) + (-b - d) = 0 := by
      calc
        _ = a - b - (c + d) := by abel
        _ = 0 := by rw [hcd, sub_self]
    have hac : a - c = 0 :=
      (Submodule.disjoint_iff_add_eq_zero.mp hP.disjoint
        (P.sub_mem ha hc.2) (P'.sub_mem (P'.neg_mem hb) hd.2) hzero).1
    rw [← hqa, sub_eq_zero.mp hac]
    exact hc.1
  · apply codisjoint_iff.mpr
    rw [← Submodule.map_sup, hP.sup_eq_top, Submodule.map_top,
      LinearMap.range_eq_top.mpr hq]

end ComplementRestriction

namespace PureHodgeMorphism

variable [FiniteDimensional ℚ V] [FiniteDimensional ℚ V']
  {k : ℤ} {H : PureHodgeStructure V k} {H' : PureHodgeStructure V' k}

/-- The rational kernel with the actual pullback Hodge filtration on its complexification. -/
def kernel (f : PureHodgeMorphism H H') : PureHodgeStructure (LinearMap.ker f.linear) k where
  hodge := H.hodge.comap ((LinearMap.ker f.linear).subtype.baseChange ℂ)
    (tensorSubspaceEmbedding_injective _)
  opposed := by
    intro p
    change IsCompl
      ((H.hodge.step p).comap ((LinearMap.ker f.linear).subtype.baseChange ℂ))
      (conjSubmodule ((H.hodge.step (k - p + 1)).comap
        ((LinearMap.ker f.linear).subtype.baseChange ℂ)))
    rw [conjSubmodule_comap_baseChange]
    exact kernel_comap_isCompl _ _ (tensorSubspaceEmbedding_injective _)
      (rational_kernel_embedding_range f.linear)
      _ _ _ _ (H.opposed p) (H'.opposed p)
      (fun _ hx => f.preserves_step p hx)
      (fun _ hx => f.preserves_conj_step (k - p + 1) hx)

@[simp] theorem kernel_hodge_step (f : PureHodgeMorphism H H') (p : ℤ) :
    f.kernel.hodge.step p =
      (H.hodge.step p).comap ((LinearMap.ker f.linear).subtype.baseChange ℂ) := rfl

/-- The inclusion of the actual rational kernel is a pure Hodge morphism. -/
def kernelInclusion (f : PureHodgeMorphism H H') : PureHodgeMorphism f.kernel H where
  linear := (LinearMap.ker f.linear).subtype
  preserves := by
    intro p
    rintro y ⟨x, hx, rfl⟩
    exact hx

theorem kernelInclusion_comp_linear (f : PureHodgeMorphism H H') :
    f.linear.comp f.kernelInclusion.linear = 0 := by
  ext x
  exact x.property

/-- The actual rational range with its induced subspace filtration. -/
def image (f : PureHodgeMorphism H H') : PureHodgeStructure (LinearMap.range f.linear) k where
  hodge := H'.hodge.comap ((LinearMap.range f.linear).subtype.baseChange ℂ)
    (tensorSubspaceEmbedding_injective _)
  opposed := by
    intro p
    change IsCompl
      ((H'.hodge.step p).comap ((LinearMap.range f.linear).subtype.baseChange ℂ))
      (conjSubmodule ((H'.hodge.step (k - p + 1)).comap
        ((LinearMap.range f.linear).subtype.baseChange ℂ)))
    rw [conjSubmodule_comap_baseChange]
    exact range_comap_isCompl _ _ (tensorSubspaceEmbedding_injective _)
      (rational_range_embedding_range f.linear)
      _ _ _ _ (H.opposed p) (H'.opposed p)
      (fun _ hx => f.preserves_step p hx)
      (fun _ hx => f.preserves_conj_step (k - p + 1) hx)

@[simp] theorem image_hodge_step (f : PureHodgeMorphism H H') (p : ℤ) :
    f.image.hodge.step p =
      (H'.hodge.step p).comap ((LinearMap.range f.linear).subtype.baseChange ℂ) := rfl

def imageInclusion (f : PureHodgeMorphism H H') : PureHodgeMorphism f.image H' where
  linear := (LinearMap.range f.linear).subtype
  preserves := by
    intro p
    rintro y ⟨x, hx, rfl⟩
    exact hx

def imageProjection (f : PureHodgeMorphism H H') : PureHodgeMorphism H f.image where
  linear := f.linear.rangeRestrict
  preserves := by
    intro p
    rintro y ⟨x, hx, rfl⟩
    change (LinearMap.range f.linear).subtype.baseChange ℂ
      (f.linear.rangeRestrict.baseChange ℂ x) ∈ H'.hodge.step p
    have hfac : (LinearMap.range f.linear).subtype.comp f.linear.rangeRestrict = f.linear := rfl
    have heq := congrArg (fun g => g.baseChange ℂ) hfac
    rw [LinearMap.baseChange_comp] at heq
    change (((LinearMap.range f.linear).subtype.baseChange ℂ).comp
      (f.linear.rangeRestrict.baseChange ℂ)) x ∈ H'.hodge.step p
    rw [heq]
    exact f.preserves_step p hx

theorem image_factorization_linear (f : PureHodgeMorphism H H') :
    f.imageInclusion.linear.comp f.imageProjection.linear = f.linear := rfl

/-- The actual rational cokernel with the quotient-image Hodge filtration. -/
def cokernel (f : PureHodgeMorphism H H') :
    PureHodgeStructure (V' ⧸ LinearMap.range f.linear) k where
  hodge := H'.hodge.map ((LinearMap.range f.linear).mkQ.baseChange ℂ)
    (LinearMap.lTensor_surjective ℂ (LinearMap.range f.linear).mkQ_surjective)
  opposed := by
    intro p
    change IsCompl
      ((H'.hodge.step p).map ((LinearMap.range f.linear).mkQ.baseChange ℂ))
      (conjSubmodule ((H'.hodge.step (k - p + 1)).map
        ((LinearMap.range f.linear).mkQ.baseChange ℂ)))
    rw [conjSubmodule_map]
    have hcomp := f.image.opposed p
    change IsCompl
      ((H'.hodge.step p).comap ((LinearMap.range f.linear).subtype.baseChange ℂ))
      (conjSubmodule ((H'.hodge.step (k - p + 1)).comap
        ((LinearMap.range f.linear).subtype.baseChange ℂ))) at hcomp
    rw [conjSubmodule_comap_baseChange] at hcomp
    apply quotient_map_isCompl ((LinearMap.range f.linear).mkQ.baseChange ℂ)
      (LinearMap.lTensor_surjective ℂ (LinearMap.range f.linear).mkQ_surjective)
      _ _ (H'.opposed p)
    exact kernel_split_of_comap_isCompl _ _
      (rational_quotient_projection_kernel (LinearMap.range f.linear)).symm _ _ hcomp

@[simp] theorem cokernel_hodge_step (f : PureHodgeMorphism H H') (p : ℤ) :
    f.cokernel.hodge.step p =
      (H'.hodge.step p).map ((LinearMap.range f.linear).mkQ.baseChange ℂ) := rfl

def cokernelProjection (f : PureHodgeMorphism H H') : PureHodgeMorphism H' f.cokernel where
  linear := (LinearMap.range f.linear).mkQ
  preserves := fun _ => le_rfl

theorem cokernelProjection_comp_linear (f : PureHodgeMorphism H H') :
    f.cokernelProjection.linear.comp f.linear = 0 :=
  LinearMap.range_mkQ_comp f.linear

end PureHodgeMorphism

end CodexAIGC.MixedHodge

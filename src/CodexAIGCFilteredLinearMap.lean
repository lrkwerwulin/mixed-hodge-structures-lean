import Mathlib.LinearAlgebra.Quotient.Basic

/-! Single-step filtered linear algebra. No Hodge strictness theorem is asserted.
Strict maps do not compose in general; the composition results below keep the
additional injectivity/surjectivity hypotheses explicit. -/

namespace CodexAIGC.FilteredLinearMap

variable {R M N L : Type*} [Ring R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [AddCommGroup L] [Module R L]

/-- Strictness for a single pair of filtration steps. -/
def Strict (f : M →ₗ[R] N) (P : Submodule R M) (Q : Submodule R N) : Prop :=
  P.map f = LinearMap.range f ⊓ Q

theorem strict_iff_mem (f : M →ₗ[R] N) (P : Submodule R M) (Q : Submodule R N) :
    Strict f P Q ↔ ∀ y, (∃ x, x ∈ P ∧ f x = y) ↔
      y ∈ LinearMap.range f ∧ y ∈ Q := by
  constructor
  · intro h y
    change y ∈ P.map f ↔ y ∈ LinearMap.range f ⊓ Q
    rw [h]
  · intro h
    exact Submodule.ext h

theorem Strict.preserves {f : M →ₗ[R] N} {P : Submodule R M} {Q : Submodule R N}
    (h : Strict f P Q) {x : M} (hx : x ∈ P) : f x ∈ Q :=
  ((strict_iff_mem f P Q).mp h (f x) |>.mp ⟨x, hx, rfl⟩).2

theorem Strict.lift {f : M →ₗ[R] N} {P : Submodule R M} {Q : Submodule R N}
    (h : Strict f P Q) {y : N} (hy : y ∈ LinearMap.range f) (hq : y ∈ Q) :
    ∃ x, x ∈ P ∧ f x = y :=
  ((strict_iff_mem f P Q).mp h y).mpr ⟨hy, hq⟩

theorem strict_iff_preserves_and_lift (f : M →ₗ[R] N)
    (P : Submodule R M) (Q : Submodule R N) :
    Strict f P Q ↔
      (∀ x ∈ P, f x ∈ Q) ∧
      (∀ y ∈ LinearMap.range f, y ∈ Q → ∃ x, x ∈ P ∧ f x = y) := by
  constructor
  · intro h
    exact ⟨fun _ hx => h.preserves hx, fun _ hy hq => h.lift hy hq⟩
  · rintro ⟨hp, hl⟩
    apply (strict_iff_mem f P Q).mpr
    intro y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, rfl⟩, hp x hx⟩
    · rintro ⟨hy, hq⟩
      exact hl y hy hq

theorem strict_id (P : Submodule R M) : Strict LinearMap.id P P := by
  unfold Strict
  simp

/-- A useful range/kernel compatibility condition that ensures composition strictness. -/
theorem strict_comp_of_ker_le_range {f : M →ₗ[R] N} {g : N →ₗ[R] L}
    {P : Submodule R M} {Q : Submodule R N} {S : Submodule R L}
    (hf : Strict f P Q) (hg : Strict g Q S)
    (hker : LinearMap.ker g ≤ LinearMap.range f) :
    Strict (g.comp f) P S := by
  apply (strict_iff_preserves_and_lift _ _ _).mpr
  constructor
  · intro x hx
    exact hg.preserves (hf.preserves hx)
  · intro z hz hs
    obtain ⟨x, hx⟩ := hz
    obtain ⟨y, hy, hgy⟩ := hg.lift ⟨f x, hx⟩ hs
    have hdiff : f x - y ∈ LinearMap.ker g := by
      change g (f x - y) = 0
      change g (f x) = z at hx
      rw [map_sub, hx, hgy, sub_self]
    have hyr : y ∈ LinearMap.range f := by
      simpa using (LinearMap.range f).sub_mem (show f x ∈ LinearMap.range f from ⟨x, rfl⟩)
        (hker hdiff)
    obtain ⟨a, ha, hfa⟩ := hf.lift hyr hy
    exact ⟨a, ha, (congrArg g hfa).trans hgy⟩

/-- Composition is strict when the second map is injective. -/
theorem strict_comp_of_injective {f : M →ₗ[R] N} {g : N →ₗ[R] L}
    {P : Submodule R M} {Q : Submodule R N} {S : Submodule R L}
    (hf : Strict f P Q) (hg : Strict g Q S) (hinj : Function.Injective g) :
    Strict (g.comp f) P S := by
  apply (strict_iff_preserves_and_lift _ _ _).mpr
  constructor
  · intro x hx
    exact hg.preserves (hf.preserves hx)
  · intro z hz hs
    obtain ⟨x, hx⟩ := hz
    obtain ⟨y, hy, hgy⟩ := hg.lift ⟨f x, hx⟩ hs
    have hxy : f x = y := hinj (hx.trans hgy.symm)
    obtain ⟨a, ha, hfa⟩ := hf.lift ⟨x, hxy⟩ hy
    exact ⟨a, ha, (congrArg g hfa).trans hgy⟩

/-- Composition is strict when the first map is surjective. -/
theorem strict_comp_of_surjective {f : M →ₗ[R] N} {g : N →ₗ[R] L}
    {P : Submodule R M} {Q : Submodule R N} {S : Submodule R L}
    (hf : Strict f P Q) (hg : Strict g Q S) (hsurj : Function.Surjective f) :
    Strict (g.comp f) P S := by
  apply (strict_iff_preserves_and_lift _ _ _).mpr
  constructor
  · intro x hx
    exact hg.preserves (hf.preserves hx)
  · intro z hz hs
    obtain ⟨x, hx⟩ := hz
    obtain ⟨y, hy, hgy⟩ := hg.lift ⟨f x, hx⟩ hs
    obtain ⟨b, hb⟩ := hsurj y
    obtain ⟨a, ha, hfa⟩ := hf.lift ⟨b, hb⟩ hy
    exact ⟨a, ha, (congrArg g hfa).trans hgy⟩

/-- Every inclusion is strict for the filtration step induced by intersection. -/
theorem strict_subtype (K P : Submodule R M) :
    Strict K.subtype (P.comap K.subtype) P := by
  unfold Strict
  exact Submodule.map_comap_eq _ _

/-- The ambient image of the induced kernel step is the expected intersection. -/
theorem kernel_step_map (f : M →ₗ[R] N) (P : Submodule R M) :
    (P.comap (LinearMap.ker f).subtype).map (LinearMap.ker f).subtype =
      LinearMap.ker f ⊓ P := by
  simpa only [Strict, Submodule.range_subtype] using strict_subtype (LinearMap.ker f) P

theorem mem_kernel_step (f : M →ₗ[R] N) (P : Submodule R M)
    (x : LinearMap.ker f) : x ∈ P.comap (LinearMap.ker f).subtype ↔ (x : M) ∈ P :=
  Iff.rfl

/-- Every quotient projection is strict for its quotient-image filtration step. -/
theorem strict_mkQ (K P : Submodule R M) : Strict K.mkQ P (P.map K.mkQ) := by
  unfold Strict
  rw [Submodule.range_mkQ, top_inf_eq]

theorem quotient_step_comap (K P : Submodule R M) :
    (P.map K.mkQ).comap K.mkQ = K ⊔ P :=
  K.comap_map_mkQ P

theorem mem_quotient_step (K P : Submodule R M) (y : M ⧸ K) :
    y ∈ P.map K.mkQ ↔ ∃ x, x ∈ P ∧ K.mkQ x = y :=
  Submodule.mem_map

/-- In particular the cokernel inherits the quotient-image step. -/
theorem strict_cokernel_projection (f : M →ₗ[R] N) (Q : Submodule R N) :
    Strict (LinearMap.range f).mkQ Q (Q.map (LinearMap.range f).mkQ) :=
  strict_mkQ _ _

end CodexAIGC.FilteredLinearMap

import CodexAIGCGradedFiltrationPages
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge
section Quotient
variable {K S T G : Type*} [Field K]
  [AddCommGroup S] [Module K S] [AddCommGroup T] [Module K T] [AddCommGroup G] [Module K G]
theorem quotientCast_mk (P Q : Submodule K S) (h : P=Q) (x : S) :
    LinearEquiv.cast (R := K) (M := fun P : Submodule K S => S ⧸ P) h (P.mkQ x)=Q.mkQ x := by
  subst Q
  rfl

theorem quotientComparison_projection (P : Submodule K S) (Q : Submodule K T)
    (e : S ≃ₗ[K] T) (he : P.map e.toLinearMap=Q)
    (g : S →ₗ[K] G) (hg : Function.Surjective g) (hker : P=LinearMap.ker g) (x : S) :
    ((Submodule.Quotient.equiv P Q e he).symm.trans
      ((LinearEquiv.cast (R := K) (M := fun P : Submodule K S => S ⧸ P) hker).trans
        (g.quotKerEquivOfSurjective hg))) (Q.mkQ (e x))=g x := by
  let eq := Submodule.Quotient.equiv P Q e he
  change (g.quotKerEquivOfSurjective hg)
    (LinearEquiv.cast (R := K) (M := fun P : Submodule K S => S ⧸ P) hker
      (eq.symm (eq (P.mkQ x))))=g x
  rw [LinearEquiv.symm_apply_apply,quotientCast_mk]
  rfl
end Quotient
end CodexAIGC.MixedHodge
namespace CodexAIGC.MixedHodge.BifilteredCochainComplex
variable {K : Type*} [Field K] (C : BifilteredCochainComplex K)

theorem gradedFiltrationPageEquiv_projection (p : ℤ) (r : ℕ)
    (hprior : ∀ s < r, C.PageDifferentialStrict s) (a n : ℤ)
    (x : (C.filtrationWeightedSubcomplex p).SpectralPage r a n) :
    C.gradedFiltrationPageEquiv p r hprior a n
      (gradedClass _ _ (C.subcomplexPageEquiv p r hprior a n x))=
        C.gradedFiltrationPageProjection p r a n x := by
  exact quotientComparison_projection _ _ _ _ _ _ _ x

end CodexAIGC.MixedHodge.BifilteredCochainComplex

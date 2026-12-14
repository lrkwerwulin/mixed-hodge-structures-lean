import Mathlib.LinearAlgebra.Quotient.Basic

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.QuotientScalarTransfer
variable {K R M : Type} [CommRing K] [Semiring R]
  [AddCommMonoid M] [Module K M] [Module R M]

@[implicit_reducible] def module (P : Submodule K M) :
    letI : AddCommGroup M := Module.addCommMonoidToAddCommGroup K
    ∀ (s : R → M ⧸ P → M ⧸ P)
      (_hs : ∀ r x, s r (P.mkQ x) = P.mkQ (r • x)),
      letI : SMul R (M ⧸ P) := ⟨s⟩
      Module R (M ⧸ P) := by
  letI : AddCommGroup M := Module.addCommMonoidToAddCommGroup K
  intro s hs
  letI : SMul R (M ⧸ P) := ⟨s⟩
  exact Function.Surjective.module (R := R) P.mkQ.toAddMonoidHom P.mkQ_surjective
    (fun r x => (hs r x).symm)

theorem scalarTower [SMul K R] [IsScalarTower K R M] (P : Submodule K M) :
    letI : AddCommGroup M := Module.addCommMonoidToAddCommGroup K
    ∀ (s : R → M ⧸ P → M ⧸ P)
      (_hs : ∀ r x, s r (P.mkQ x) = P.mkQ (r • x)),
      letI : SMul R (M ⧸ P) := ⟨s⟩
      IsScalarTower K R (M ⧸ P) := by
  letI : AddCommGroup M := Module.addCommMonoidToAddCommGroup K
  intro s hs
  letI : SMul R (M ⧸ P) := ⟨s⟩
  constructor
  intro c r q
  obtain ⟨x,rfl⟩ := P.mkQ_surjective q
  exact (hs (c • r) x).trans ((congrArg P.mkQ (smul_assoc c r x)).trans
    ((P.mkQ.map_smul c (r • x)).trans (congrArg (fun q => c • q) (hs r x).symm)))

end CodexAIGC.QuotientScalarTransfer

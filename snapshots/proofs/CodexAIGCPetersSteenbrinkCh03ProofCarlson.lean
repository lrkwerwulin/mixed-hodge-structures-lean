import CodexAIGCPetersSteenbrinkCh03Complete

/-! Individual assertions in the corrected proof of 3.31--3.32:
section differences, transition matrices, graph extensions, zero
classes, Baer addition and the precise scope of the surjectivity route. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped TensorProduct
namespace CodexAIGC.MixedHodge.PetersSteenbrink.ProofStatements.Ch03.Carlson
open CategoryTheory CategoryTheory.Limits
open CodexAIGC.MixedHodge.PetersSteenbrink.Sec03_05
universe u
variable (R : Subring ℝ) [IsNoetherianRing R] [CanonicalRationalization.HasField R]
variable {A B : MHSCat.{u} R}

theorem p3_31_difference (E : Extension R A B) (S : CarlsonSections E) :
    ∃! φ : weightHom R A B,
      (E.i.linear.baseChange ℂ).comp φ.val = S.complex - S.integral.baseChange ℂ := by sorry

def difference (E : Extension R A B) (S : CarlsonSections E) : weightHom R A B :=
  Classical.choose (p3_31_difference R E S)

theorem difference_equation (E : Extension R A B) (S : CarlsonSections E) :
    (E.i.linear.baseChange ℂ).comp (difference R E S).val = S.complex - S.integral.baseChange ℂ :=
  (Classical.choose_spec (p3_31_difference R E S)).1

def invariant (E : Extension R A B) (S : CarlsonSections E) : CarlsonQuotient R A B :=
  QuotientAddGroup.mk' (carlsonDenominator R A B) (difference R E S)

/-- The two independent choices change phi by precisely an F/W
map plus an original-coefficient W-map, with the signs fixed. -/
theorem p3_31_change_sections (E : Extension R A B) (S T : CarlsonSections E) :
    ∃ f : weightHom R A B, f ∈ hodgeWeightHomSet R A B ∧
      ∃ g : A.carrier →ₗ[R] B.carrier, PreservesWeight R A B (g.baseChange ℂ) ∧
        (difference R E T).val - (difference R E S).val = f.val + g.baseChange ℂ := by sorry

theorem p3_31_invariant_independent (E : Extension R A B) (S T : CarlsonSections E) :
    invariant R E S = invariant R E T := by sorry

theorem p3_31_extension_isomorphism (E E' : Extension R A B)
    (S : CarlsonSections E) (T : CarlsonSections E') (e : E.middle ≅ E'.middle)
    (hi : E.i ≫ e.hom = E'.i) (hp : e.hom ≫ E'.p = E.p) :
    invariant R E S = invariant R E' T := by sorry

def shear (φ : ComplexHom R A B) :
    ((ℂ ⊗[R] B.carrier) × (ℂ ⊗[R] A.carrier)) ≃ₗ[ℂ]
      ((ℂ ⊗[R] B.carrier) × (ℂ ⊗[R] A.carrier)) where
  toFun x := (x.1 + φ x.2,x.2)
  invFun x := (x.1 - φ x.2,x.2)
  left_inv x := by ext <;> simp
  right_inv x := by ext <;> simp
  map_add' x y := by ext <;> simp <;> abel
  map_smul' c x := by ext <;> simp [smul_add]

theorem p3_31_shear_add (φ ψ : ComplexHom R A B) :
    (shear R φ).trans (shear R ψ) = shear R (φ+ψ) := by
  ext x <;> simp [shear] <;> abel

theorem p3_31_complex_splitting (E : Extension R A B)
    (s : ComplexHom R A E.middle)
    (hs : (E.p.linear.baseChange ℂ).comp s = LinearMap.id) :
    ∃! e : ((ℂ ⊗[R] B.carrier) × (ℂ ⊗[R] A.carrier)) ≃ₗ[ℂ]
        (ℂ ⊗[R] E.middle.carrier),
      ∀ b a, e (b,a) = (E.i.linear.baseChange ℂ) b + s a := by sorry

def complexSplitting (E : Extension R A B) (S : CarlsonSections E) :=
  Classical.choose (p3_31_complex_splitting R E S.complex S.complex_section)

def integralComplexSplitting (E : Extension R A B) (S : CarlsonSections E) :=
  Classical.choose (p3_31_complex_splitting R E (S.integral.baseChange ℂ) (by sorry))

/-- For phi = sigma_C - sigma_Z the positive shear is f_Z^-1 f_C.
The reverse printed comparison has the negative off-diagonal entry. -/
theorem p3_31_transition (E : Extension R A B) (S : CarlsonSections E) :
    (complexSplitting R E S).trans (integralComplexSplitting R E S).symm =
      shear R (difference R E S).val := by sorry

structure GraphExtension (A B : MHSCat.{u} R) (φ : weightHom R A B) where
  extension : Extension R A B
  sections : CarlsonSections extension
  coefficients : (B.carrier × A.carrier) ≃ₗ[R] extension.middle.carrier
  coefficients_eq : ∀ b a, coefficients (b,a) = extension.i.linear b + sections.integral a
  difference_eq : difference R extension sections = φ
  weight_formula : ∀ m : ℤ, extension.middle.hodge.weight.step m =
    (B.hodge.weight.step m).map (extension.i.linear.baseChange (CanonicalRationalization.Carrier R)) ⊔
      (A.hodge.weight.step m).map (sections.integral.baseChange (CanonicalRationalization.Carrier R))
  hodge_formula : ∀ p : ℤ, extension.middle.hodge.hodge.step p =
    (B.hodge.hodge.step p).map (extension.i.linear.baseChange ℂ) ⊔
      (A.hodge.hodge.step p).map
        (sections.integral.baseChange ℂ + (extension.i.linear.baseChange ℂ).comp φ.val)

/-- The graph construction outputs the actual middle MHS and exact
extension; it does not take an already constructed middle MHS as input. -/
theorem p3_31_graph (hR : IntegralCoeff R) (A B : MHSCat.{u} R)
    [Module.Free R A.carrier] [Module.Free R B.carrier] (φ : weightHom R A B) :
    Nonempty (GraphExtension R A B φ) := by sorry

theorem p3_31_zero_iff_split (E : Extension R A B) (S : CarlsonSections E) :
    invariant R E S = 0 ↔ ∃ s : A ⟶ E.middle, s ≫ E.p = 𝟙 A := by sorry

theorem p3_31_baer_add (E E' : Extension R A B) (S : CarlsonSections E) (T : CarlsonSections E') :
    ∃ F : Extension R A B, ∃ U : CarlsonSections F,
      extensionToExtOne R F = extensionToExtOne R E + extensionToExtOne R E' ∧
        invariant R F U = invariant R E S + invariant R E' T := by sorry

theorem p3_32_weighted_Hom_lift (A B B' : MHSCat.{u} R) (f : B ⟶ B') [Epi f] :
    ∀ φ : weightHom R A B', ∃ ψ : weightHom R A B,
      (f.linear.baseChange ℂ).comp ψ.val = φ.val := by sorry

theorem p3_32_quotient_surjective (A B B' : MHSCat.{u} R) (f : B ⟶ B') [Epi f] :
    Function.Surjective (CarlsonNaturality.quotientPush R (A := A) f) := by sorry

/-- An independent route to the full integral Ext assertion. The
Ext2-vanishing input must be proved independently; the weight-split
Carlson classifier alone cannot justify all extension classes. -/
theorem p3_32_full_Ext_route (A B B' : MHSCat.{u} R) (f : B ⟶ B') [Epi f]
    (h2 : Subsingleton (YonedaExt R A (kernel f) 2)) :
    Function.Surjective (fun x : YonedaExt R A B 1 =>
      x.comp (Abelian.Ext.mk₀ f) (by omega : 1+0=1)) := by sorry

end CodexAIGC.MixedHodge.PetersSteenbrink.ProofStatements.Ch03.Carlson

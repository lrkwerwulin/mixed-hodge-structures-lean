import CodexAIGCMixedUniversal
import Mathlib.LinearAlgebra.TensorProduct.Prod

noncomputable section
namespace CodexAIGC.MixedHodge.MixedHodgeStructure
open Complexification
variable {V W : Type*}
  [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
  [AddCommGroup W] [Module ℚ W] [FiniteDimensional ℚ W]

theorem submoduleProd_isCompl {R A B : Type*} [Ring R]
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    (P P' : Submodule R A) (Q Q' : Submodule R B)
    (hP : IsCompl P P') (hQ : IsCompl Q Q') :
    IsCompl (P.prod Q) (P'.prod Q') := by
  constructor
  · apply Submodule.disjoint_def.mpr
    intro x hx hx'
    exact Prod.ext (Submodule.disjoint_def.mp hP.disjoint x.1 hx.1 hx'.1)
      (Submodule.disjoint_def.mp hQ.disjoint x.2 hx.2 hx'.2)
  · apply codisjoint_iff.mpr
    apply top_unique
    intro x _
    have hx1 : x.1 ∈ P ⊔ P' := by rw [hP.sup_eq_top]; trivial
    have hx2 : x.2 ∈ Q ⊔ Q' := by rw [hQ.sup_eq_top]; trivial
    obtain ⟨a, ha, c, hc, hac⟩ := Submodule.mem_sup.mp hx1
    obtain ⟨b, hb, d, hd, hbd⟩ := Submodule.mem_sup.mp hx2
    exact Submodule.mem_sup.mpr ⟨(a,b), ⟨ha,hb⟩, (c,d), ⟨hc,hd⟩, Prod.ext hac hbd⟩

theorem isCompl_comap_equiv {R A B : Type*} [Ring R]
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    (e : A ≃ₗ[R] B) (P Q : Submodule R B) (h : IsCompl P Q) :
    IsCompl (P.comap e.toLinearMap) (Q.comap e.toLinearMap) := by
  constructor
  · apply Submodule.disjoint_def.mpr
    intro x hx hx'
    apply e.injective
    simpa using Submodule.disjoint_def.mp h.disjoint (e x) hx hx'
  · apply codisjoint_iff.mpr
    apply top_unique
    intro x _
    have hx : e x ∈ P ⊔ Q := by rw [h.sup_eq_top]; trivial
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp hx
    apply Submodule.mem_sup.mpr
    refine ⟨e.symm a, ?_, e.symm b, ?_, ?_⟩
    · simpa using ha
    · simpa using hb
    · apply e.injective
      simpa using hab

abbrev productComplexEquiv (_X : MixedHodgeStructure V) (_Y : MixedHodgeStructure W) :
    Complexification.Carrier (V × W) ≃ₗ[ℂ]
      Complexification.Carrier V × Complexification.Carrier W :=
  TensorProduct.prodRight ℚ ℂ ℂ V W

theorem productComplexEquiv_conj (X : MixedHodgeStructure V) (Y : MixedHodgeStructure W)
    (x : Complexification.Carrier (V × W)) :
    productComplexEquiv X Y (Complexification.conj x) =
      (Complexification.conj (productComplexEquiv X Y x).1,
        Complexification.conj (productComplexEquiv X Y x).2) := by
  induction x using TensorProduct.induction_on with
  | zero => rfl
  | tmul z v => rfl
  | add x y hx hy => simp [hx, hy]

def productFiltration (X : MixedHodgeStructure V) (Y : MixedHodgeStructure W) :
    DecreasingFiltration ℂ (Complexification.Carrier (V × W)) where
  step p := ((X.hodge.step p).prod (Y.hodge.step p)).comap
    (productComplexEquiv X Y).toLinearMap
  antitone := by
    intro i j hij x hx
    exact ⟨X.hodge.antitone hij hx.1, Y.hodge.antitone hij hx.2⟩
  bounded := by
    obtain ⟨a, b, ha, hb⟩ := X.hodge.bounded
    obtain ⟨c, d, hc, hd⟩ := Y.hodge.bounded
    have hXa : X.hodge.step (min a c) = ⊤ := top_unique (by
      rw [← ha]; exact X.hodge.antitone (min_le_left _ _))
    have hYc : Y.hodge.step (min a c) = ⊤ := top_unique (by
      rw [← hc]; exact Y.hodge.antitone (min_le_right _ _))
    have hXb : X.hodge.step (max b d) = ⊥ := bot_unique (by
      rw [← hb]; exact X.hodge.antitone (le_max_left _ _))
    have hYd : Y.hodge.step (max b d) = ⊥ := bot_unique (by
      rw [← hd]; exact Y.hodge.antitone (le_max_right _ _))
    refine ⟨min a c, max b d, ?_, ?_⟩
    · simp [hXa, hYc]
    · rw [hXb, hYd, Submodule.prod_bot, Submodule.comap_bot]
      exact LinearMap.ker_eq_bot.mpr (productComplexEquiv X Y).injective

theorem productFiltration_conj_step (X : MixedHodgeStructure V) (Y : MixedHodgeStructure W) (p : ℤ) :
    Complexification.conjSubmodule ((productFiltration X Y).step p) =
      ((Complexification.conjSubmodule (X.hodge.step p)).prod
        (Complexification.conjSubmodule (Y.hodge.step p))).comap
        (productComplexEquiv X Y).toLinearMap := by
  ext x
  simp only [Complexification.mem_conjSubmodule, productFiltration,
    Submodule.mem_comap, Submodule.mem_prod, productComplexEquiv_conj,
    LinearEquiv.coe_coe]


def productWeight (X : MixedHodgeStructure V) (Y : MixedHodgeStructure W) :
    IncreasingFiltration ℚ (V × W) where
  step n := (X.weight.step n).prod (Y.weight.step n)
  monotone := by
    intro i j hij x hx
    exact ⟨X.weight.monotone hij hx.1, Y.weight.monotone hij hx.2⟩
  bounded := by
    obtain ⟨a, b, ha, hb⟩ := X.weight.bounded
    obtain ⟨c, d, hc, hd⟩ := Y.weight.bounded
    have hXa : X.weight.step (min a c) = ⊥ := bot_unique (by
      rw [← ha]; exact X.weight.monotone (min_le_left _ _))
    have hYc : Y.weight.step (min a c) = ⊥ := bot_unique (by
      rw [← hc]; exact Y.weight.monotone (min_le_right _ _))
    have hXb : X.weight.step (max b d) = ⊤ := top_unique (by
      rw [← hb]; exact X.weight.monotone (le_max_left _ _))
    have hYd : Y.weight.step (max b d) = ⊤ := top_unique (by
      rw [← hd]; exact Y.weight.monotone (le_max_right _ _))
    exact ⟨min a c, max b d, by simp [hXa, hYc], by simp [hXb, hYd]⟩


def productNumeratorEquiv (P : Submodule ℚ V) (R : Submodule ℚ W) :
    (P.prod R) ≃ₗ[ℚ] P × R where
  toFun x := (⟨x.val.1, x.property.1⟩, ⟨x.val.2, x.property.2⟩)
  invFun x := ⟨(x.1.val, x.2.val), ⟨x.1.property, x.2.property⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def productGradedMap (P Q : Submodule ℚ V) (R S : Submodule ℚ W) :
    GradedQuotient (P.prod R) (Q.prod S) →ₗ[ℚ]
      GradedQuotient P Q × GradedQuotient R S :=
  (relativeSubspace (P.prod R) (Q.prod S)).liftQ
    (((gradedClass P Q).prodMap (gradedClass R S)).comp
      (productNumeratorEquiv P R).toLinearMap) (by
        intro x hx
        apply Prod.ext
        · exact (Submodule.Quotient.mk_eq_zero _).mpr hx.1
        · exact (Submodule.Quotient.mk_eq_zero _).mpr hx.2)

omit [FiniteDimensional ℚ V] [FiniteDimensional ℚ W] in
@[simp] theorem productGradedMap_class (P Q : Submodule ℚ V) (R S : Submodule ℚ W)
    (x : P.prod R) :
    productGradedMap P Q R S (gradedClass (P.prod R) (Q.prod S) x) =
      (gradedClass P Q ⟨x.val.1,x.property.1⟩,
       gradedClass R S ⟨x.val.2,x.property.2⟩) := rfl

def productGradedEquiv (P Q : Submodule ℚ V) (R S : Submodule ℚ W) :
    GradedQuotient (P.prod R) (Q.prod S) ≃ₗ[ℚ]
      GradedQuotient P Q × GradedQuotient R S :=
  LinearEquiv.ofBijective (productGradedMap P Q R S) (by
    constructor
    · apply LinearMap.ker_eq_bot.mp
      apply bot_unique
      intro x hx
      obtain ⟨v, rfl⟩ := (relativeSubspace (P.prod R) (Q.prod S)).mkQ_surjective x
      change productGradedMap P Q R S (gradedClass (P.prod R) (Q.prod S) v) = 0 at hx
      have ha := congrArg Prod.fst hx
      have hb := congrArg Prod.snd hx
      apply (Submodule.Quotient.mk_eq_zero _).mpr
      exact ⟨(Submodule.Quotient.mk_eq_zero (relativeSubspace P Q)).mp ha,
        (Submodule.Quotient.mk_eq_zero (relativeSubspace R S)).mp hb⟩
    · intro x
      obtain ⟨a, ha⟩ := (relativeSubspace P Q).mkQ_surjective x.1
      obtain ⟨b, hb⟩ := (relativeSubspace R S).mkQ_surjective x.2
      refine ⟨gradedClass (P.prod R) (Q.prod S) ⟨(a.val,b.val),a.property,b.property⟩, ?_⟩
      exact Prod.ext ha hb)


abbrev productComplexNumeratorEquiv (P : Submodule ℚ V) (R : Submodule ℚ W) :
    Carrier (P.prod R) ≃ₗ[ℂ] Carrier P × Carrier R :=
  ((productNumeratorEquiv P R).baseChange ℚ ℂ _ _).trans (TensorProduct.prodRight ℚ ℂ ℂ P R)

abbrev productComplexGradedEquiv (P Q : Submodule ℚ V) (R S : Submodule ℚ W) :
    Carrier (GradedQuotient (P.prod R) (Q.prod S)) ≃ₗ[ℂ]
      Carrier (GradedQuotient P Q) × Carrier (GradedQuotient R S) :=
  ((productGradedEquiv P Q R S).baseChange ℚ ℂ _ _).trans
    (TensorProduct.prodRight ℚ ℂ ℂ (GradedQuotient P Q) (GradedQuotient R S))

theorem productComplexNumerator_naturality (X : MixedHodgeStructure V)
    (Y : MixedHodgeStructure W) (P : Submodule ℚ V) (R : Submodule ℚ W) :
    (productComplexEquiv X Y).toLinearMap.comp ((P.prod R).subtype.baseChange ℂ) =
      ((P.subtype.baseChange ℂ).prodMap (R.subtype.baseChange ℂ)).comp
        (productComplexNumeratorEquiv P R).toLinearMap := by
  ext <;> rfl

omit [FiniteDimensional ℚ V] [FiniteDimensional ℚ W] in
theorem productComplexGraded_naturality (P Q : Submodule ℚ V) (R S : Submodule ℚ W) :
    (productComplexGradedEquiv P Q R S).toLinearMap.comp
      (complexGradedProjection (P.prod R) (Q.prod S)) =
    ((complexGradedProjection P Q).prodMap (complexGradedProjection R S)).comp
      (productComplexNumeratorEquiv P R).toLinearMap := by
  ext <;> rfl

omit [FiniteDimensional ℚ V] [FiniteDimensional ℚ W] in
theorem productComplexGraded_conj (P Q : Submodule ℚ V) (R S : Submodule ℚ W)
    (x : Carrier (GradedQuotient (P.prod R) (Q.prod S))) :
    productComplexGradedEquiv P Q R S (conj x) =
      (conj (productComplexGradedEquiv P Q R S x).1,
        conj (productComplexGradedEquiv P Q R S x).2) := by
  induction x using TensorProduct.induction_on with
  | zero => rfl
  | tmul z v => rfl
  | add x y hx hy => simp only [map_add, hx, hy, Prod.fst_add, Prod.snd_add, Prod.mk_add_mk]

theorem map_comap_equiv_square {A B C D : Type*} [AddCommGroup A] [Module ℂ A]
    [AddCommGroup B] [Module ℂ B] [AddCommGroup C] [Module ℂ C]
    [AddCommGroup D] [Module ℂ D] (e : A ≃ₗ[ℂ] B) (d : C ≃ₗ[ℂ] D)
    (f : A →ₗ[ℂ] C) (g : B →ₗ[ℂ] D)
    (h : d.toLinearMap.comp f = g.comp e.toLinearMap) (P : Submodule ℂ B) :
    (P.comap e.toLinearMap).map f = (P.map g).comap d.toLinearMap := by
  ext x
  constructor
  · rintro ⟨a,ha,rfl⟩
    exact ⟨e a,ha,congrArg (fun l : A →ₗ[ℂ] D => l a) h.symm⟩
  · rintro ⟨b,hb,hbx⟩
    refine ⟨e.symm b,by simpa using hb,?_⟩
    have hh := congrArg (fun l : A →ₗ[ℂ] D => l (e.symm b)) h
    exact d.injective (hh.trans (by simpa only [LinearMap.comp_apply,
      LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] using hbx))


theorem product_inducedGradedHodge_step (X : MixedHodgeStructure V)
    (Y : MixedHodgeStructure W) (n p : ℤ) :
    (inducedGradedHodge (productWeight X Y) (productFiltration X Y) n).step p =
      (((inducedGradedHodge X.weight X.hodge n).step p).prod
        ((inducedGradedHodge Y.weight Y.hodge n).step p)).comap
        (productComplexGradedEquiv (X.weight.step n) (X.weight.step (n-1))
          (Y.weight.step n) (Y.weight.step (n-1))).toLinearMap := by
  change (((X.hodge.step p).prod (Y.hodge.step p)).comap
    (productComplexEquiv X Y).toLinearMap |>.comap
      (((X.weight.step n).prod (Y.weight.step n)).subtype.baseChange ℂ) |>.map
      (complexGradedProjection ((X.weight.step n).prod (Y.weight.step n))
        ((X.weight.step (n-1)).prod (Y.weight.step (n-1))))) = _
  rw [← Submodule.comap_comp, productComplexNumerator_naturality,
    Submodule.comap_comp, LinearMap.prodMap_comap_prod]
  rw [map_comap_equiv_square _ _ _ _ (productComplexGraded_naturality _ _ _ _),
    LinearMap.prodMap_map_prod]
  rfl


theorem product_inducedGradedHodge_conj_step (X : MixedHodgeStructure V)
    (Y : MixedHodgeStructure W) (n p : ℤ) :
    conjSubmodule ((inducedGradedHodge (productWeight X Y) (productFiltration X Y) n).step p) =
      ((conjSubmodule ((inducedGradedHodge X.weight X.hodge n).step p)).prod
        (conjSubmodule ((inducedGradedHodge Y.weight Y.hodge n).step p))).comap
        (productComplexGradedEquiv (X.weight.step n) (X.weight.step (n-1))
          (Y.weight.step n) (Y.weight.step (n-1))).toLinearMap := by
  rw [product_inducedGradedHodge_step]
  ext x
  rw [mem_conjSubmodule]
  change (productComplexGradedEquiv (X.weight.step n) (X.weight.step (n-1))
      (Y.weight.step n) (Y.weight.step (n-1))) (conj x) ∈
      (((inducedGradedHodge X.weight X.hodge n).step p).prod
        ((inducedGradedHodge Y.weight Y.hodge n).step p)) ↔
    (productComplexGradedEquiv (X.weight.step n) (X.weight.step (n-1))
      (Y.weight.step n) (Y.weight.step (n-1))) x ∈
      ((conjSubmodule ((inducedGradedHodge X.weight X.hodge n).step p)).prod
        (conjSubmodule ((inducedGradedHodge Y.weight Y.hodge n).step p)))
  rw [productComplexGraded_conj]
  constructor
  · intro hx
    exact ⟨(mem_conjSubmodule _ _).mpr hx.1, (mem_conjSubmodule _ _).mpr hx.2⟩
  · intro hx
    exact ⟨(mem_conjSubmodule _ _).mp hx.1, (mem_conjSubmodule _ _).mp hx.2⟩

/-- Actual rational product; purity is derived through the genuine graded comparison. -/
def prod (X : MixedHodgeStructure V) (Y : MixedHodgeStructure W) :
    MixedHodgeStructure (V × W) where
  weight := productWeight X Y
  hodge := productFiltration X Y
  graded_pure := by
    intro n p
    rw [product_inducedGradedHodge_step, product_inducedGradedHodge_conj_step]
    exact isCompl_comap_equiv
      (productComplexGradedEquiv (X.weight.step n) (X.weight.step (n-1))
        (Y.weight.step n) (Y.weight.step (n-1))) _ _
      (submoduleProd_isCompl _ _ _ _ (X.graded_pure n p) (Y.graded_pure n p))

@[simp] theorem prod_weight_step (X : MixedHodgeStructure V)
    (Y : MixedHodgeStructure W) (n : ℤ) :
    (X.prod Y).weight.step n = (X.weight.step n).prod (Y.weight.step n) := rfl

@[simp] theorem prod_hodge_step (X : MixedHodgeStructure V)
    (Y : MixedHodgeStructure W) (p : ℤ) :
    (X.prod Y).hodge.step p = ((X.hodge.step p).prod (Y.hodge.step p)).comap
      (TensorProduct.prodRight ℚ ℂ ℂ V W).toLinearMap := rfl

end CodexAIGC.MixedHodge.MixedHodgeStructure

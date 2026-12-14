import CodexAIGCCh04Sec01StatementsCore

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace CodexAIGC.LogWeightPresheafComplex

open CategoryTheory CategoryTheory.Limits HomologicalComplex TopologicalSpace Opposite
  MixedHodge.PetersSteenbrink.Ch04

variable {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)

abbrev P := (Opens X.space)ᵒᵖ ⥤ ModuleCat ℂ

local instance : HasZeroMorphisms (TopCat.Presheaf (ModuleCat ℂ) X.space) :=
  inferInstanceAs (HasZeroMorphisms (P (X := X)))

abbrev ClosedUnderDerivative (D : SimpleNormalCrossingDivisor X) (m : ℤ) : Prop :=
  ∀ (V : Set X.space) (p : ℕ) (a : LogarithmicForm D V p), LogWeightMembership D V p m a →
    LogWeightMembership D V (p+1) m (logFormDerivative D V p a)

private def differential (m : ℤ) (h : ClosedUnderDerivative D m) (p : ℕ) :
    logWeightPresheaf D p m ⟶ logWeightPresheaf D (p+1) m where
  app V := ModuleCat.ofHom
    { toFun := fun a => ⟨logFormDerivative D V.unop p a.val, h V.unop p a.val a.property⟩
      map_add' := fun a b => Subtype.ext (map_add (logFormDerivative D V.unop p) a.val b.val)
      map_smul' := fun r a => Subtype.ext (map_smul (logFormDerivative D V.unop p) r a.val) }
  naturality := by
    intro V W f
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    apply Subtype.ext
    apply Subtype.ext
    exact LinearMap.congr_fun
      (formDerivative_restrict X (Set.inter_subset_inter_left _ (leOfHom f.unop)) p) a.val.val

private theorem squared (m : ℤ) (h : ClosedUnderDerivative D m) (p : ℕ) :
    differential D m h p ≫ differential D m h (p+1) = 0 := by
  apply NatTrans.ext
  funext V
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  apply Subtype.ext
  apply Subtype.ext
  exact LinearMap.congr_fun (formDerivative_squared X
    ((V.unop : Set X.space) ∩ D.openComplement) p) a.val.val

/-- The sectionwise native weight complex before sheafification. -/
def natComplex (m : ℤ) (h : ClosedUnderDerivative D m) : CochainComplex (P (X := X)) ℕ :=
  CochainComplex.of (fun p => logWeightPresheaf D p m) (differential D m h) (squared D m h)

def intComplex (m : ℤ) (h : ClosedUnderDerivative D m) : CochainComplex (P (X := X)) ℤ :=
  (natComplex D m h).extend ComplexShape.embeddingUpNat

private def levelMap (m n : ℤ)
    (h : ∀ (V : Set X.space) (p : ℕ) (a : LogarithmicForm D V p),
      LogWeightMembership D V p m a → LogWeightMembership D V p n a) (p : ℕ) :
    logWeightPresheaf D p m ⟶ logWeightPresheaf D p n where
  app U := ModuleCat.ofHom
    { toFun := fun a => ⟨a.val,h U.unop p a.val a.property⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  naturality := by
    intro U V f
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    rfl

def natMap {m n : ℤ} (hm : ClosedUnderDerivative D m) (hn : ClosedUnderDerivative D n)
    (h : ∀ (V : Set X.space) (p : ℕ) (a : LogarithmicForm D V p),
      LogWeightMembership D V p m a → LogWeightMembership D V p n a) :
    natComplex D m hm ⟶ natComplex D n hn :=
  CochainComplex.ofHom (levelMap D m n h) (by
    intro p
    simp only [natComplex,CochainComplex.of_d]
    apply NatTrans.ext
    funext V
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    rfl)

def intMap {m n : ℤ} (hm : ClosedUnderDerivative D m) (hn : ClosedUnderDerivative D n)
    (h : ∀ (V : Set X.space) (p : ℕ) (a : LogarithmicForm D V p),
      LogWeightMembership D V p m a → LogWeightMembership D V p n a) :
    intComplex D m hm ⟶ intComplex D n hn :=
  HomologicalComplex.extendMap (natMap D hm hn h) ComplexShape.embeddingUpNat

theorem differential_value (m : ℤ) (h : ClosedUnderDerivative D m) (p : ℕ) (V : Opens X.space)
    (a : logWeightSubmodule D V p m) :
    (((natComplex D m h).d p (p+1)).app (op V) a :
      logWeightSubmodule D V (p+1) m).val = logFormDerivative D V p a.val := by
  have hd : (natComplex D m h).d p (p+1) = differential D m h p :=
    CochainComplex.of_d (fun j => logWeightPresheaf D j m) (differential D m h) p
  exact congrArg (fun f : logWeightPresheaf D p m ⟶ logWeightPresheaf D (p+1) m =>
    (f.app (op V) a : logWeightSubmodule D V (p+1) m).val) hd

theorem inclusion_value {m n : ℤ} (hm : ClosedUnderDerivative D m) (hn : ClosedUnderDerivative D n)
    (h : ∀ (V : Set X.space) (p : ℕ) (a : LogarithmicForm D V p),
      LogWeightMembership D V p m a → LogWeightMembership D V p n a)
    (p : ℕ) (V : Opens X.space) (a : logWeightSubmodule D V p m) :
    (((natMap D hm hn h).f p).app (op V) a : logWeightSubmodule D V p n).val = a.val := rfl

#print axioms differential_value
#print axioms inclusion_value

end CodexAIGC.LogWeightPresheafComplex

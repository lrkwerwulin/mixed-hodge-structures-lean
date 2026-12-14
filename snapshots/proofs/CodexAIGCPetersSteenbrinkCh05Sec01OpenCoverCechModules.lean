import CodexAIGCPetersSteenbrinkCh05Sec01OpenCoverCech
import CodexAIGCComplexCohomologyFunctor
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-! The ordered Čech complex in the coefficient category used by the
Chapter V Godement total. The underlying differential is the Stacks one. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open CodexAIGC.MixedHodge
open CodexAIGC.MixedHodge.NativeGodement

namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec01

universe u
variable {X : TopCat.{u}} {I : Type u} [LinearOrder I] (U : I → Opens X)
  (R : Type u) [Ring R]

private abbrev forgetScalar := forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u}

variable (F : TopCat.Presheaf (ModuleCat.{u} R) X)

abbrev OrderedCechModuleCochain (p : ℕ) :=
  ∀ i : CechCochains.OrdIndex (I := I) p, ↑(F.obj (op (CechCochains.inter U i.val)))

/-- Restriction maps are linear, so the Stacks differential is linear. -/
def orderedCechModuleD (p : ℕ) :
    OrderedCechModuleCochain U R F p →ₗ[R] OrderedCechModuleCochain U R F (p + 1) where
  __ := CechCochains.ordD U (F ⋙ forgetScalar R) p
  map_smul' a s := by
    funext i
    let term (t : OrderedCechModuleCochain U R F p) (j : Fin (p + 2)) :=
      ((-1 : ℤ) ^ (j : ℕ)) •
        F.map (homOfLE (CechCochains.inter_le_omit U i.val j)).op
          (t ⟨i.val ∘ j.succAbove, CechCochains.strictMono_omit i.property j⟩)
    change (∑ j, term (a • s) j) = a • ∑ j, term s j
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    dsimp only [term, Pi.smul_apply]
    rw [map_smul, smul_comm]

/-- The ordered Čech complex with its original module coefficients. -/
def orderedCechModuleComplex : CochainComplex (ModuleCat.{u} R) ℕ :=
  CochainComplex.of (fun n => ModuleCat.of R (OrderedCechModuleCochain U R F n))
    (fun n => ModuleCat.ofHom (orderedCechModuleD U R F n))
    (fun n => ModuleCat.hom_ext <| LinearMap.ext fun s =>
      CechCochains.ordD_ordD U (F ⋙ forgetScalar R) n s)

theorem orderedCechModuleComplex_d (n : ℕ) :
    (orderedCechModuleComplex U R F).d n (n + 1) =
      ModuleCat.ofHom (orderedCechModuleD U R F n) :=
  CochainComplex.of_d (fun k => ModuleCat.of R (OrderedCechModuleCochain U R F k))
    (fun k => ModuleCat.ofHom (orderedCechModuleD U R F k)) n

/-- Restrict a global section to every ordered intersection in degree `n`. -/
def orderedCechModuleRestrictTop (n : ℕ) :
    F.obj (op (⊤ : Opens X)) ⟶ (orderedCechModuleComplex U R F).X n :=
  ModuleCat.ofHom (LinearMap.pi fun v =>
    (F.map (homOfLE (le_top (a := CechCochains.inter U v.val))).op).hom)

/-- Applying a morphism of coefficient presheaves on each intersection. -/
def orderedCechModuleMapAt {P Q : TopCat.Presheaf (ModuleCat.{u} R) X} (a : P ⟶ Q) (n : ℕ) :
    (orderedCechModuleComplex U R P).X n ⟶ (orderedCechModuleComplex U R Q).X n :=
  ModuleCat.ofHom (LinearMap.pi fun v =>
    (a.app (op (CechCochains.inter U v.val))).hom.comp (LinearMap.proj v))

/-- The actual ordered Čech cochains are functorial in the module presheaf. -/
def orderedCechModuleFunctor : TopCat.Presheaf (ModuleCat.{u} R) X ⥤
    CochainComplex (ModuleCat.{u} R) ℕ where
  obj := orderedCechModuleComplex U R
  map {P Q} a := {
    f := orderedCechModuleMapAt U R a
    comm' i j h := by
      obtain rfl : i + 1 = j := h
      rw [orderedCechModuleComplex_d, orderedCechModuleComplex_d]
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro s
      funext v
      let face (k : Fin (i + 2)) : CechCochains.OrdIndex (I := I) i :=
        ⟨v.val ∘ k.succAbove, CechCochains.strictMono_omit v.property k⟩
      let r (k : Fin (i + 2)) :
          op (CechCochains.inter U (face k).val) ⟶ op (CechCochains.inter U v.val) :=
        (homOfLE (CechCochains.inter_le_omit U v.val k)).op
      change (∑ k : Fin (i + 2), ((-1 : ℤ) ^ (k : ℕ)) •
        Q.map (r k) (a.app _ (s (face k)))) =
        a.app _ (∑ k : Fin (i + 2), ((-1 : ℤ) ^ (k : ℕ)) • P.map (r k) (s (face k)))
      rw [map_sum]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [map_zsmul]
      exact congrArg (((-1 : ℤ) ^ (k : ℕ)) • ·)
        (ConcreteCategory.congr_hom (a.naturality (r k)) (s (face k))).symm }
  map_id P := by
    apply HomologicalComplex.hom_ext
    intro n
    apply ModuleCat.hom_ext
    exact LinearMap.ext (fun s => funext fun v => rfl)
  map_comp a b := by
    apply HomologicalComplex.hom_ext
    intro n
    apply ModuleCat.hom_ext
    exact LinearMap.ext (fun s => funext fun v => rfl)

instance orderedCechModuleFunctor_additive : (orderedCechModuleFunctor U R).Additive where
  map_add := by
    intros
    apply HomologicalComplex.hom_ext
    intro n
    apply ModuleCat.hom_ext
    exact LinearMap.ext (fun s => funext fun v => rfl)

/-- Forgetting scalars gives the Stacks ordered Čech complex. -/
def orderedCechModuleForgetIso :
    ((forgetScalar R).mapHomologicalComplex (.up ℕ)).obj (orderedCechModuleComplex U R F) ≅
      Stacks.Cech.orderedCechComplex U (F ⋙ forgetScalar R) :=
  HomologicalComplex.Hom.isoOfComponents (fun _ => Iso.refl _) (fun {i j} hij => by
    obtain rfl : i + 1 = j := hij
    simp only [Iso.refl_hom, Category.id_comp, Category.comp_id,
      Functor.mapHomologicalComplex_obj_d, Stacks.Cech.orderedCechComplex_d]
    exact congrArg (fun f => (forgetScalar R).map f)
      (orderedCechModuleComplex_d U R F i).symm)

/-- Positive ordered Čech cohomology of a Godement term vanishes in
the original module category. -/
theorem godementOrderedCechModule_exactAt (G : SheafCategory R X)
    (p n : ℕ) (hn : 0 < n) :
    (orderedCechModuleComplex U R (((resolutionFunctor R X).obj G).X p).obj).ExactAt n := by
  let P := (((resolutionFunctor R X).obj G).X p).obj
  let C := orderedCechModuleComplex U R P
  let e := (mappedCohomologyIso (forgetScalar R) C n).symm ≪≫
    HomologicalComplex.homologyMapIso (orderedCechModuleForgetIso U R P) n
  have hz : IsZero ((forgetScalar R).obj (C.homology n)) :=
    (godementOrderedCech_homology_isZero U R G p n hn).of_iso e
  apply (C.exactAt_iff_isZero_homology n).2
  apply (IsZero.iff_id_eq_zero _).2
  apply (forgetScalar R).map_injective
  rw [(forgetScalar R).map_id, (forgetScalar R).map_zero]
  exact hz.eq_of_src _ _

end CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec01

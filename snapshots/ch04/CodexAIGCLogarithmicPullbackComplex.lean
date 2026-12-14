import CodexAIGCLogarithmicPullbackSheaf
import CodexAIGCHolomorphicPullbackComplex

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits HomologicalComplex TopologicalSpace Opposite

namespace CodexAIGC.LogarithmicPullbackComplex

open MixedHodge.PetersSteenbrink.Ch04 MixedHodge.NativeModuleSheaves
open HolomorphicPullbackComplex

variable {X Y : AnalyticManifold} (DX : SimpleNormalCrossingDivisor X)
  (DY : SimpleNormalCrossingDivisor Y) (f : X.space ⟶ Y.space)
  (hf : IsHolomorphicMap X Y f) (hb : f ⁻¹' DY.support ⊆ DX.support)

def natMap : logarithmicDeRhamNat DY ⟶
    ((push f).mapHomologicalComplex (.up ℕ)).obj (logarithmicDeRhamNat DX) :=
  CochainComplex.ofHom (fun p => LogarithmicPullbackSheaf.sheafMap DX DY f hf hb p) (by
    intro p
    simpa only [logarithmicDeRhamNat, CochainComplex.of_d,
      Functor.mapHomologicalComplex_obj_d] using
      (LogarithmicPullbackSheaf.derivative DX DY f hf hb p).symm)

def map : logarithmicDeRham DY ⟶ directImageComplex ℂ f (logarithmicDeRham DX) :=
  ExtendToFunctorMap.map (push f)
    (logarithmicDeRhamNat DX) ComplexShape.embeddingUpNat (natMap DX DY f hf hb) ≫
      (mappedIso f (logarithmicDeRham DX)).inv

theorem map_f (p : ℕ) :
    (map DX DY f hf hb).f (p : ℤ) =
      (logarithmicTermIso DY p).hom ≫ LogarithmicPullbackSheaf.sheafMap DX DY f hf hb p ≫
        (push f).map (logarithmicTermIso DX p).inv := by
  calc
    (map DX DY f hf hb).f (p : ℤ) = (ExtendToFunctorMap.map (push f) (logarithmicDeRhamNat DX)
        ComplexShape.embeddingUpNat (natMap DX DY f hf hb)).f (ComplexShape.embeddingUpNat.f p) := by
      exact Category.comp_id ((ExtendToFunctorMap.map (push f) (logarithmicDeRhamNat DX)
        ComplexShape.embeddingUpNat (natMap DX DY f hf hb)).f (p : ℤ))
    _ = _ := ExtendToFunctorMap.map_f (push f) (logarithmicDeRhamNat DX)
      ComplexShape.embeddingUpNat (natMap DX DY f hf hb) p

def onTerm (r : logarithmicDeRham DY ⟶ directImageComplex ℂ f (logarithmicDeRham DX)) (p : ℕ) :
    logarithmicFormSheaf DY p ⟶ (push f).obj (logarithmicFormSheaf DX p) :=
  (logarithmicTermIso DY p).inv ≫ r.f (p : ℤ) ≫ (push f).map (logarithmicTermIso DX p).hom

theorem normalized (p : ℕ) :
    onTerm DX DY f (map DX DY f hf hb) p = LogarithmicPullbackSheaf.sheafMap DX DY f hf hb p := by
  unfold onTerm
  rw [map_f]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [← CategoryTheory.Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id (push f)]
  exact Category.comp_id _

theorem term_ext {r s : logarithmicDeRham DY ⟶ directImageComplex ℂ f (logarithmicDeRham DX)}
    (h : ∀ p : ℕ, onTerm DX DY f r p = onTerm DX DY f s p) : r = s := by
  apply HomologicalComplex.hom_ext
  intro n
  by_cases hn : 0 ≤ n
  · obtain ⟨p, rfl⟩ := Int.eq_ofNat_of_zero_le hn
    exact (cancel_epi (logarithmicTermIso DY p).inv).1
      ((cancel_mono ((push f).map (logarithmicTermIso DX p).hom)).1
        (by simpa only [onTerm, Category.assoc] using h p))
  · have hz : IsZero ((logarithmicDeRham DY).X n) :=
      (logarithmicDeRhamNat DY).isZero_extend_X ComplexShape.embeddingUpNat _ (by
        intro p hp
        have hp' : (p : ℤ) = n := hp
        exact hn (hp' ▸ Int.natCast_nonneg p))
    exact hz.eq_of_src _ _

def law
    (L : ∀ (O : Opens Y.space) (p : ℕ),
      LogarithmicForm DY O p →ₗ[ℂ] LogarithmicForm DX (Opens.comap f.hom O) p)
    (r : logarithmicDeRham DY ⟶ directImageComplex ℂ f (logarithmicDeRham DX)) : Prop :=
  ∀ (p : ℕ) (O : Opens Y.space) (a : LogarithmicForm DY O p),
    ((onTerm DX DY f r p).hom.app (op O)).hom
      (((logSectionUnit DY p).app (op O)).hom a) =
    ((logSectionUnit DX p).app (op (Opens.comap f.hom O))).hom (L O p a)

theorem law_ext
    {L : ∀ (O : Opens Y.space) (p : ℕ),
      LogarithmicForm DY O p →ₗ[ℂ] LogarithmicForm DX (Opens.comap f.hom O) p}
    {r s : logarithmicDeRham DY ⟶ directImageComplex ℂ f (logarithmicDeRham DX)}
    (hr : law DX DY f L r) (hs : law DX DY f L s) : r = s := by
  apply term_ext DX DY f
  intro p
  apply LogarithmicPullbackSheaf.ext DY
  apply NatTrans.ext
  funext V
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  exact (hr p V.unop a).trans (hs p V.unop a).symm

theorem map_law : law DX DY f (fun O p => LogarithmicPullbackSections.linear DX DY f hf hb O p)
    (map DX DY f hf hb) := by
  intro p O a
  rw [normalized]
  exact congrArg (fun t => (t.app (op O)).hom a)
    (LogarithmicPullbackSheaf.unit_formula DX DY f hf hb p)

include hf hb in
theorem exists_map
    (L : ∀ (O : Opens Y.space) (p : ℕ),
      LogarithmicForm DY O p →ₗ[ℂ] LogarithmicForm DX (Opens.comap f.hom O) p)
    (hL : ∀ O p, LogarithmicPullbackSections.law DX DY f O p (L O p)) :
    ∃! r : logarithmicDeRham DY ⟶ directImageComplex ℂ f (logarithmicDeRham DX),
      law DX DY f L r := by
  have hEq (O : Opens Y.space) (p : ℕ) :
      L O p = LogarithmicPullbackSections.linear DX DY f hf hb O p :=
    (LogarithmicPullbackSections.exists_map DX DY f hf hb O p).unique (hL O p)
      (fun a e g x hx hxc he hg v =>
        LogarithmicPullbackSections.pullback_at DX DY f hf hb O a.val e g x hx hxc he hg v)
  have hm : law DX DY f L (map DX DY f hf hb) := by
    intro p O a
    have h := map_law DX DY f hf hb p O a
    rw [hEq O p]
    exact h
  exact ⟨map DX DY f hf hb, hm, fun _ hr => law_ext DX DY f hr hm⟩

#print axioms exists_map

end CodexAIGC.LogarithmicPullbackComplex

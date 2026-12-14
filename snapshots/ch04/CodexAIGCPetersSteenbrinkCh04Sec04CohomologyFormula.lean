import CodexAIGCKoszulCohomologyDefinitions
import CodexAIGCKoszulStalkCohomology
import CodexAIGCKoszulSheafCohomology

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped TensorProduct
namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch04
open NativeModuleSheaves NativeSheafCoefficients

/-- Stalk consequence of the global sheaf formula, stated separately below.
A family of abstract stalk isomorphisms alone would not prove a sheaf isomorphism. -/
theorem koszul_stalk_cohomology_formula {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) (p q : ℕ) (hq : q ≤ p) (x : X.space) :
    Nonempty (
      (moduleSheafStalk ℚ
        ((HomologicalComplex.homologyFunctor (ModuleSheaf ℚ X.space) (.up ℤ) q).obj
          (koszulComplex D p)) x) ≅
      rationalSymmetricExteriorModule
        (moduleSheafStalk ℚ (kernel (exponentialRationalSheaf D)) x)
        (moduleSheafStalk ℚ (cokernel (exponentialRationalSheaf D)) x) (p-q) q) :=
  CodexAIGC.KoszulStalkCohomology.formula D p q hq x

def symmetricExteriorGenerator (A B : ModuleCat ℚ) (a q : ℕ)
    (v : Fin a → A) (w : Fin q → B) :
    rationalSymmetricExteriorModule A B a q :=
  SymmetricPower.tprod ℚ v ⊗ₜ[ℚ] exteriorPower.ιMulti ℚ q w

theorem exists_symmetricExteriorMap {A B C E : ModuleCat ℚ}
    (a q : ℕ) (f : A ⟶ C) (g : B ⟶ E) :
    ∃! u : rationalSymmetricExteriorModule A B a q ⟶
      rationalSymmetricExteriorModule C E a q,
      ∀ v w, u (symmetricExteriorGenerator A B a q v w) =
        symmetricExteriorGenerator C E a q (fun i => f (v i)) (fun i => g (w i)) :=
  by
    let L := TensorProduct.map (CodexAIGC.SymmetricPowerMap.map (ι := Fin a) f.hom)
      (exteriorPower.map q g.hom)
    have hL : ∀ v w, L (symmetricExteriorGenerator A B a q v w) =
        symmetricExteriorGenerator C E a q (fun i => f (v i)) (fun i => g (w i)) := by
      intro v w
      simp only [L, symmetricExteriorGenerator, TensorProduct.map_tmul,
        CodexAIGC.SymmetricPowerMap.map_tprod, exteriorPower.map_apply_ιMulti]
      rfl
    refine ⟨ModuleCat.ofHom L, hL, ?_⟩
    intro u hu
    apply ModuleCat.hom_ext
    apply CodexAIGC.SymmetricPowerMap.tensor_ext
    intro v w
    exact (hu v w).trans (hL v w).symm

def symmetricExteriorPresheaf {T : TopCat} (A B : ModuleSheaf ℚ T) (a q : ℕ) :
    TopCat.Presheaf (ModuleCat ℚ) T where
  obj V := rationalSymmetricExteriorModule (A.obj.obj V) (B.obj.obj V) a q
  map u := Classical.choose (exists_symmetricExteriorMap a q (A.obj.map u) (B.obj.map u))
  map_id := by
    intro V
    apply ModuleCat.hom_ext
    apply CodexAIGC.SymmetricPowerMap.tensor_ext
    intro v w
    change (Classical.choose (exists_symmetricExteriorMap a q (A.obj.map (𝟙 V))
      (B.obj.map (𝟙 V)))) (symmetricExteriorGenerator _ _ a q v w) =
        symmetricExteriorGenerator _ _ a q v w
    rw [(Classical.choose_spec (exists_symmetricExteriorMap a q
      (A.obj.map (𝟙 V)) (B.obj.map (𝟙 V)))).1]
    simp only [CategoryTheory.Functor.map_id, ModuleCat.id_apply]
  map_comp := by
    intro U V W f g
    apply ModuleCat.hom_ext
    apply CodexAIGC.SymmetricPowerMap.tensor_ext
    intro v w
    change (Classical.choose (exists_symmetricExteriorMap a q
      (A.obj.map (f ≫ g)) (B.obj.map (f ≫ g))))
        (symmetricExteriorGenerator _ _ a q v w) =
      (Classical.choose (exists_symmetricExteriorMap a q (A.obj.map g) (B.obj.map g)))
        ((Classical.choose (exists_symmetricExteriorMap a q (A.obj.map f) (B.obj.map f)))
          (symmetricExteriorGenerator _ _ a q v w))
    rw [(Classical.choose_spec (exists_symmetricExteriorMap a q
      (A.obj.map (f ≫ g)) (B.obj.map (f ≫ g)))).1,
      (Classical.choose_spec (exists_symmetricExteriorMap a q (A.obj.map f) (B.obj.map f))).1,
      (Classical.choose_spec (exists_symmetricExteriorMap a q (A.obj.map g) (B.obj.map g))).1]
    simp only [CategoryTheory.Functor.map_comp, ModuleCat.comp_apply]

def symmetricExteriorSheaf {T : TopCat} (A B : ModuleSheaf ℚ T) (a q : ℕ) :
    ModuleSheaf ℚ T :=
  (presheafToSheaf (Opens.grothendieckTopology T) (ModuleCat ℚ)).obj
    (symmetricExteriorPresheaf A B a q)

set_option maxHeartbeats 950000 in
/-- The full sheaf statement in the proof of 4.15, not just equality of
dimensions or abstract isomorphisms of individual stalks. -/
theorem koszul_sheaf_cohomology_formula {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) (p q : ℕ) (hq : q ≤ p) :
    Nonempty (
      ((HomologicalComplex.homologyFunctor (ModuleSheaf ℚ X.space) (.up ℤ) q).obj
        (koszulComplex D p)) ≅
      symmetricExteriorSheaf (kernel (exponentialRationalSheaf D))
        (cokernel (exponentialRationalSheaf D)) (p-q) q) := by
  let A := kernel (exponentialRationalSheaf D)
  let B := cokernel (exponentialRationalSheaf D)
  let a := p-q
  let F := presheafToSheaf (Opens.grothendieckTopology X.space) (ModuleCat ℚ)
  let e : symmetricExteriorPresheaf A B a q ≅
      CodexAIGC.KoszulCohomologyNaturality.presheafTerm A.obj B.obj a q := by
    refine NatIso.ofComponents (fun _ => Iso.refl _) ?_
    intro U V j
    simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]
    apply ModuleCat.hom_ext
    apply CodexAIGC.SymmetricPowerMap.tensor_ext
    intro v w
    have h := (Classical.choose_spec (exists_symmetricExteriorMap a q
      (A.obj.map j) (B.obj.map j))).1 v w
    change _ = (CodexAIGC.SymmetricPowerStalk.power a).map (A.obj.map j) (SymmetricPower.tprod ℚ v)
      ⊗ₜ[ℚ] (CodexAIGC.ExteriorPowerStalk.power q).map (B.obj.map j) (exteriorPower.ιMulti ℚ q w)
    rw [show (CodexAIGC.SymmetricPowerStalk.power a).map (A.obj.map j) (SymmetricPower.tprod ℚ v) =
      SymmetricPower.tprod ℚ (fun i => A.obj.map j (v i)) from
      CodexAIGC.SymmetricPowerMap.map_tprod (A.obj.map j).hom v]
    rw [show (CodexAIGC.ExteriorPowerStalk.power q).map (B.obj.map j) (exteriorPower.ιMulti ℚ q w) =
      exteriorPower.ιMulti ℚ q (fun i => B.obj.map j (w i)) from
      exteriorPower.map_apply_ιMulti (B.obj.map j).hom w]
    exact h
  exact ⟨CodexAIGC.KoszulSheafCohomology.formula D p q hq ≪≫ F.mapIso e.symm⟩

end CodexAIGC.MixedHodge.PetersSteenbrink.Ch04

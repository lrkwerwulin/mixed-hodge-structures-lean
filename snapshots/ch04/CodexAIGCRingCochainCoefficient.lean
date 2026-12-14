import CodexAIGCSimplicialCochainCocycles
import CodexAIGCContinuousSingularCochainPresheaf
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings

/-! Change of coefficients on the actual simplicial and continuous singular
cochain complexes, normalized by evaluation on every simplex generator. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace CodexAIGC.RingCochainCoefficient

open CategoryTheory HomologicalComplex Opposite
open scoped Simplicial
open MixedHodge.NativeSingularCochains MixedHodge.ContinuousSingular

variable {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)

abbrev cochains (A : Type) [CommRing A] (K : SSet.{0}) :=
  dualChainCochainComplex (K.chainComplex (ModuleCat.of A A))

abbrev restriction := ModuleCat.restrictScalars.{0,0,0} f

abbrev restrictCochains (C : CochainComplex (ModuleCat S) ℕ) :=
  ((restriction f).mapHomologicalComplex (.up ℕ)).obj C

private def onCochain (K : SSet.{0}) (n : ℕ)
    (φ : Module.Dual R ((K.chainComplex (ModuleCat.of R R)).X n)) :
    Module.Dual S ((K.chainComplex (ModuleCat.of S S)).X n) :=
  assignmentCochain K n (fun x => f (φ (simplexGenerator K n x)))

def atDegree (K : SSet.{0}) (n : ℕ) :
    (cochains R K).X n ⟶ (restriction f).obj ((cochains S K).X n) :=
  ModuleCat.ofHom (X := (cochains R K).X n)
    (Y := (restriction f).obj ((cochains S K).X n)) {
    toFun := onCochain f K n
    map_add' := by
      intro a b
      change Module.Dual R ((K.chainComplex (ModuleCat.of R R)).X n) at a b
      change onCochain f K n (a+b) = onCochain f K n a + onCochain f K n b
      apply simplicialCochain_ext K n
      intro x
      simp only [onCochain, assignmentCochain_generator, LinearMap.add_apply, map_add]
    map_smul' := by
      intro r a
      change Module.Dual R ((K.chainComplex (ModuleCat.of R R)).X n) at a
      change onCochain f K n (r • a) = (f r) • onCochain f K n a
      apply simplicialCochain_ext K n
      intro x
      simp only [onCochain, assignmentCochain_generator, LinearMap.smul_apply]
      change f (r * a (simplexGenerator K n x)) = f r * f (a (simplexGenerator K n x))
      exact map_mul f _ _ }

abbrev asTargetDual (K : SSet.{0}) (n : ℕ)
    (φ : (restriction f).obj ((cochains S K).X n)) :
    Module.Dual S ((K.chainComplex (ModuleCat.of S S)).X n) :=
  φ

@[simp]
theorem atDegree_on_simplex (K : SSet.{0}) (n : ℕ)
    (φ : Module.Dual R ((K.chainComplex (ModuleCat.of R R)).X n))
    (x : K.obj (op (SimplexCategory.mk n))) :
    asTargetDual f K n ((atDegree f K n).hom φ)
        (simplexGenerator K n x) =
      f (φ (simplexGenerator K n x)) :=
  assignmentCochain_generator K n (fun y => f (φ (simplexGenerator K n y))) x

def map (K : SSet.{0}) : cochains R K ⟶ restrictCochains f (cochains S K) :=
  CochainComplex.ofHom (atDegree f K) (by
    intro n
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro φ
    apply simplicialCochain_ext K (n+1)
    intro x
    change (((K.chainComplex (ModuleCat.of S S)).d (n+1) n).hom.dualMap
        ((atDegree f K n).hom φ)) (simplexGenerator K (n+1) x) =
      asTargetDual f K (n+1) ((atDegree f K (n+1)).hom
        (((K.chainComplex (ModuleCat.of R R)).d (n+1) n).hom.dualMap φ))
          (simplexGenerator K (n+1) x)
    rw [simplicialCochain_coboundary_generator, atDegree_on_simplex,
      simplicialCochain_coboundary_generator, map_sum]
    simp only [atDegree_on_simplex, map_zsmul])

private theorem pullback_eval {K L : SSet.{0}} (g : K ⟶ L) (A : Type) [CommRing A]
    (n : ℕ) (φ : Module.Dual A ((L.chainComplex (ModuleCat.of A A)).X n))
    (x : K.obj (op (SimplexCategory.mk n))) :
    (show Module.Dual A ((K.chainComplex (ModuleCat.of A A)).X n) from
      ((dualChainMap (SSet.chainComplexMap g (ModuleCat.of A A))).f n).hom φ)
        (simplexGenerator K n x) = φ (simplexGenerator L n (g.app _ x)) := by
  have h := SSet.ι_chainComplexMap_f K L g (ModuleCat.of A A) x
  exact congrArg (fun q : ModuleCat.of A A ⟶ (L.chainComplex (ModuleCat.of A A)).X n =>
    φ (q.hom 1)) h

theorem simplicial_natural {K L : SSet.{0}} (g : K ⟶ L) :
    dualChainMap (SSet.chainComplexMap g (ModuleCat.of R R)) ≫ map f K =
    map f L ≫ ((restriction f).mapHomologicalComplex (.up ℕ)).map
      (dualChainMap (SSet.chainComplexMap g (ModuleCat.of S S))) := by
  apply HomologicalComplex.hom_ext
  intro n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro φ
  apply simplicialCochain_ext K n
  intro x
  change asTargetDual f K n ((atDegree f K n).hom
        (((dualChainMap (SSet.chainComplexMap g (ModuleCat.of R R))).f n).hom φ))
          (simplexGenerator K n x) =
    (show Module.Dual S ((K.chainComplex (ModuleCat.of S S)).X n) from
      ((dualChainMap (SSet.chainComplexMap g (ModuleCat.of S S))).f n).hom
        ((atDegree f L n).hom φ)) (simplexGenerator K n x)
  rw [atDegree_on_simplex, pullback_eval, pullback_eval, atDegree_on_simplex]

def singular :
    continuousCochainFunctor R ⟶
      continuousCochainFunctor S ⋙ (restriction f).mapHomologicalComplex (.up ℕ) where
  app X := map f (TopCat.toSSet.obj X.unop)
  naturality := by
    intro X Y g
    exact simplicial_natural f (TopCat.toSSet.map g.unop)

end CodexAIGC.RingCochainCoefficient

#print axioms CodexAIGC.RingCochainCoefficient.singular


#print axioms CodexAIGC.RingCochainCoefficient.atDegree_on_simplex

#print axioms CodexAIGC.RingCochainCoefficient.simplicial_natural

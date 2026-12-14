import Mathlib.Analysis.Calculus.DifferentialForm.Basic
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import CodexAIGCContinuousAlternatingWedge
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Geometry.Manifold.Sheaf.Smooth
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.OpenImmersion
import Mathlib.LinearAlgebra.ExteriorPower.Basic
import Mathlib.LinearAlgebra.TensorPower.Symmetric
import Mathlib.Algebra.Homology.Embedding.CochainComplex
import CodexAIGCNativeSheafFilteredComplexData
import CodexAIGCNativeComplexDerivedGlobalSectionsComputation
import CodexAIGCFieldMixedHodgeStructure

/-!
Chapter IV prerequisite definitions, kept separate from the concurrently edited Chapter III.
An analytic atlas is actual holomorphic coordinate data. Forms below are compatible analytic
families of continuous alternating maps, not free unspecified vector spaces.
The few admitted proofs in constructors concern closure, coordinate invariance, and functor laws.
They are audited as such; they do not assert any Hodge/purity/quasi-isomorphism theorem.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped TensorProduct Manifold ContDiff Topology
attribute [local instance] Classical.propDecidable
namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch04
open NativeModuleSheaves
open NativeSheafFilteredComplexData

/-- A finite-dimensional complex analytic manifold, presented by an actual analytic atlas.
The atlas need not be maximal. Analytic transition maps are required in both directions
because the condition is quantified over ordered pairs of charts. -/
structure AnalyticManifold where
  space : TopCat.{0}
  dimension : ℕ
  hausdorff : T2Space space
  secondCountable : SecondCountableTopology space
  atlas : Set (OpenPartialHomeomorph space (Fin dimension → ℂ))
  covers : ∀ x : space, ∃ e ∈ atlas, x ∈ e.source
  analytic_transition : ∀ e ∈ atlas, ∀ f ∈ atlas,
    AnalyticOnNhd ℂ (fun z => f (e.symm z)) (e.target ∩ e.symm ⁻¹' f.source)
  maximal : ∀ e, (∀ f ∈ atlas,
    AnalyticOnNhd ℂ (fun z => f (e.symm z)) (e.target ∩ e.symm ⁻¹' f.source) ∧
    AnalyticOnNhd ℂ (fun z => e (f.symm z)) (f.target ∩ f.symm ⁻¹' e.source)) →
      e ∈ atlas

attribute [instance] AnalyticManifold.hausdorff AnalyticManifold.secondCountable
abbrev Coordinates (X : AnalyticManifold) := Fin X.dimension → ℂ
abbrev Chart (X : AnalyticManifold) := {e // e ∈ X.atlas}
abbrev Alt (X : AnalyticManifold) (p : ℕ) :=
  Coordinates X [⋀^Fin p]→L[ℂ] ℂ

def chartDomain (X : AnalyticManifold) (V : Set X.space) (e : Chart X) :
    Set (Coordinates X) := e.val.target ∩ e.val.symm ⁻¹' interior V

abbrev RawForm (X : AnalyticManifold) (p : ℕ) :=
  Chart X → Coordinates X → Alt X p

/-- The coordinate change formula for covariant alternating tensors. -/
def FormCompatible (X : AnalyticManifold) (V : Set X.space) (p : ℕ)
    (a : RawForm X p) : Prop :=
  (∀ e z, z ∉ chartDomain X V e → a e z = 0) ∧
  ∀ e f (x : X.space), x ∈ interior V → x ∈ e.val.source → x ∈ f.val.source →
    ∀ v : Fin p → Coordinates X,
      a e (e.val x) v =
        a f (f.val x) (fun i => fderiv ℂ (fun z => f.val (e.val.symm z)) (e.val x) (v i))

/-- Holomorphic differential forms on the open interior of V (all book section domains\nare open). Using the interior also makes restrictions between arbitrary set presentations\nwell-defined. These are families with analyticity in every chart and the tensor
coordinate transformation law. Zero extension outside a chart domain removes
irrelevant values and makes equality of sections literal. -/
def holomorphicFormSubmodule (X : AnalyticManifold) (V : Set X.space) (p : ℕ) :
    Submodule ℂ (RawForm X p) where
  carrier := {a | FormCompatible X V p a ∧
    ∀ e, AnalyticOnNhd ℂ (a e) (chartDomain X V e)}
  zero_mem' := by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro e z hz; rfl
    · intro e f x hx he hf v; rfl
    · intro e; exact analyticOnNhd_const
  add_mem' := by
    intro a b ha hb
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro e z hz
      change a e z + b e z = 0
      rw [ha.1.1 e z hz, hb.1.1 e z hz, add_zero]
    · intro e f x hx he hf v
      change (a e (e.val x) + b e (e.val x)) v = _
      simp only [ContinuousAlternatingMap.add_apply]
      rw [ha.1.2 e f x hx he hf v, hb.1.2 e f x hx he hf v]
      rfl
    · intro e; exact (ha.2 e).add (hb.2 e)
  smul_mem' := by
    intro r a ha
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro e z hz
      change r • a e z = 0
      rw [ha.1.1 e z hz]
      ext v
      exact (smul_zero r : r • (0 : ℂ) = 0)
    · intro e f x hx he hf v
      change (r • a e (e.val x)) v = _
      simp only [ContinuousAlternatingMap.smul_apply]
      rw [ha.1.2 e f x hx he hf v]
      rfl
    · intro e
      change AnalyticOnNhd ℂ (r • a e) (chartDomain X V e)
      exact (ha.2 e).const_smul (c := r)

abbrev HolomorphicForm (X : AnalyticManifold) (V : Set X.space) (p : ℕ) : Type :=
  ↥(holomorphicFormSubmodule X V p)

def formRestrict (X : AnalyticManifold) {V W : Set X.space} (h : W ⊆ V) (p : ℕ) :
    HolomorphicForm X V p →ₗ[ℂ] HolomorphicForm X W p where
  toFun a := ⟨fun e z => if z ∈ chartDomain X W e then a.val e z else 0, by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro e z hz
      exact if_neg hz
    · intro e f x hx he hf v
      have heW : e.val x ∈ chartDomain X W e :=
        ⟨e.val.map_source he, by simpa only [Set.mem_preimage, e.val.left_inv he] using hx⟩
      have hfW : f.val x ∈ chartDomain X W f :=
        ⟨f.val.map_source hf, by simpa only [Set.mem_preimage, f.val.left_inv hf] using hx⟩
      simp only [if_pos heW, if_pos hfW]
      exact a.property.1.2 e f x (interior_mono h hx) he hf v
    · intro e
      apply AnalyticOnNhd.congr (e.val.isOpen_inter_preimage_symm isOpen_interior)
        ((a.property.2 e).mono (fun z hz => ⟨hz.1, interior_mono h hz.2⟩))
      intro z hz
      exact (if_pos hz).symm⟩
  map_add' := by
    intro a b
    apply Subtype.ext
    funext e z
    change (if z ∈ chartDomain X W e then a.val e z + b.val e z else 0) =
      (if z ∈ chartDomain X W e then a.val e z else 0) +
        (if z ∈ chartDomain X W e then b.val e z else 0)
    by_cases hz : z ∈ chartDomain X W e
    · simp only [if_pos hz]
    · simp only [if_neg hz, add_zero]
  map_smul' := by
    intro r a
    apply Subtype.ext
    funext e z
    change (if z ∈ chartDomain X W e then r • a.val e z else 0) =
      r • (if z ∈ chartDomain X W e then a.val e z else 0)
    by_cases hz : z ∈ chartDomain X W e
    · simp only [if_pos hz]
    · simp only [if_neg hz]
      ext v
      exact (smul_zero r : r • (0 : ℂ) = 0).symm

/-- The derivative is mathlib's actual alternating Frechet derivative in coordinates. -/
def formDerivative (X : AnalyticManifold) (V : Set X.space) (p : ℕ) :
    HolomorphicForm X V p →ₗ[ℂ] HolomorphicForm X V (p+1) where
  toFun a := ⟨fun e z => if z ∈ chartDomain X V e then extDeriv (a.val e) z else 0,
    by
      have hopen (e : Chart X) : IsOpen (chartDomain X V e) :=
        e.val.isOpen_inter_preimage_symm isOpen_interior
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · intro e z hz
        exact if_neg hz
      · intro e f x hx he hf v
        have heV : e.val x ∈ chartDomain X V e :=
          ⟨e.val.map_source he, by simpa only [Set.mem_preimage, e.val.left_inv he] using hx⟩
        have hfV : f.val x ∈ chartDomain X V f :=
          ⟨f.val.map_source hf, by simpa only [Set.mem_preimage, f.val.left_inv hf] using hx⟩
        simp only [if_pos heV, if_pos hfV]
        let t : Coordinates X → Coordinates X := fun z => f.val (e.val.symm z)
        have ht : AnalyticAt ℂ t (e.val x) :=
          X.analytic_transition e.val e.property f.val f.property (e.val x)
            ⟨e.val.map_source he, by simpa only [Set.mem_preimage, e.val.left_inv he] using hf⟩
        have htval : t (e.val x) = f.val x := by dsimp [t]; rw [e.val.left_inv he]
        have heq : a.val e =ᶠ[nhds (e.val x)]
            (fun z => (a.val f (t z)).compContinuousLinearMap (fderiv ℂ t z)) := by
          have hs : IsOpen (e.val.target ∩ e.val.symm ⁻¹' (interior V ∩ f.val.source)) :=
            e.val.isOpen_inter_preimage_symm (isOpen_interior.inter f.val.open_source)
          have hxS : e.val x ∈ e.val.target ∩ e.val.symm ⁻¹' (interior V ∩ f.val.source) :=
            ⟨e.val.map_source he, by
              simpa only [Set.mem_preimage, Set.mem_inter_iff, e.val.left_inv he] using And.intro hx hf⟩
          filter_upwards [hs.mem_nhds hxS] with z hz
          ext w
          have h := a.property.1.2 e f (e.val.symm z) hz.2.1
            (e.val.map_target hz.1) hz.2.2 w
          change a.val e z w = a.val f (t z) (fun i => fderiv ℂ t z (w i))
          simpa only [e.val.right_inv hz.1] using h
        have hd := heq.extDeriv_eq (𝕜 := ℂ)
        have haw : DifferentiableAt ℂ (a.val f) (t (e.val x)) := by
          rw [htval]
          exact (a.property.2 f (f.val x) hfV).differentiableAt
        rw [extDeriv_pullback haw (ht.contDiffAt (n := ⊤)) le_top] at hd
        have hval := congrArg (fun b : Alt X (p+1) => b v) hd
        change extDeriv (a.val e) (e.val x) v =
          extDeriv (a.val f) (t (e.val x)) (fun i => fderiv ℂ t (e.val x) (v i)) at hval
        simpa only [htval] using hval
      · intro e
        have han : AnalyticOnNhd ℂ (extDeriv (a.val e)) (chartDomain X V e) := by
          intro z hz
          exact (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℂ (Coordinates X) ℂ).analyticAt
            (fderiv ℂ (a.val e) z) |>.comp (a.property.2 e z hz).fderiv
        exact AnalyticOnNhd.congr (hopen e) han (fun z hz => (if_pos hz).symm)⟩
  map_add' := by
    intro a b
    apply Subtype.ext
    funext e z
    change (if z ∈ chartDomain X V e then extDeriv (a.val e + b.val e) z else 0) =
      (if z ∈ chartDomain X V e then extDeriv (a.val e) z else 0) +
        (if z ∈ chartDomain X V e then extDeriv (b.val e) z else 0)
    by_cases hz : z ∈ chartDomain X V e
    · simp only [if_pos hz]
      exact extDeriv_add (a.property.2 e z hz).differentiableAt
        (b.property.2 e z hz).differentiableAt
    · simp only [if_neg hz, add_zero]
  map_smul' := by
    intro r a
    apply Subtype.ext
    funext e z
    change (if z ∈ chartDomain X V e then extDeriv (r • a.val e) z else 0) =
      r • (if z ∈ chartDomain X V e then extDeriv (a.val e) z else 0)
    by_cases hz : z ∈ chartDomain X V e
    · simp only [if_pos hz]
      exact extDeriv_smul r (a.val e)
    · simp only [if_neg hz]
      ext v
      exact (smul_zero r : r • (0 : ℂ) = 0).symm

theorem formDerivative_squared (X : AnalyticManifold) (V : Set X.space) (p : ℕ) :
    (formDerivative X V (p+1)).comp (formDerivative X V p) = 0 := by
  apply LinearMap.ext
  intro a
  apply Subtype.ext
  funext e z
  change (if z ∈ chartDomain X V e then
    extDeriv (fun w => if w ∈ chartDomain X V e then extDeriv (a.val e) w else 0) z else 0) = 0
  by_cases hz : z ∈ chartDomain X V e
  · rw [if_pos hz]
    have heq : (fun w => if w ∈ chartDomain X V e then extDeriv (a.val e) w else 0)
        =ᶠ[nhds z] extDeriv (a.val e) := by
      filter_upwards [(e.val.isOpen_inter_preimage_symm isOpen_interior).mem_nhds hz] with w hw
      exact if_pos hw
    rw [heq.extDeriv_eq]
    exact extDeriv_extDeriv_apply ((a.property.2 e z hz).contDiffAt (n := ⊤)) le_top
  · exact if_neg hz

theorem formDerivative_restrict (X : AnalyticManifold) {V W : Set X.space}
    (h : W ⊆ V) (p : ℕ) :
    (formDerivative X W p).comp (formRestrict X h p) =
      (formRestrict X h (p+1)).comp (formDerivative X V p) := by
  apply LinearMap.ext
  intro a
  apply Subtype.ext
  funext e z
  change (if z ∈ chartDomain X W e then
    extDeriv (fun w => if w ∈ chartDomain X W e then a.val e w else 0) z else 0) =
      (if z ∈ chartDomain X W e then
        (if z ∈ chartDomain X V e then extDeriv (a.val e) z else 0) else 0)
  by_cases hz : z ∈ chartDomain X W e
  · have hv : z ∈ chartDomain X V e := ⟨hz.1, interior_mono h hz.2⟩
    simp only [if_pos hz, if_pos hv]
    have heq : (fun w => if w ∈ chartDomain X W e then a.val e w else 0)
        =ᶠ[nhds z] a.val e := by
      filter_upwards [(e.val.isOpen_inter_preimage_symm isOpen_interior).mem_nhds hz] with w hw
      exact if_pos hw
    exact heq.extDeriv_eq
  · simp only [if_neg hz]

/-- The usual exterior product, normalized by p!q!; this explicit formula
fixes every shuffle sign and factorial, independently of any residue theorem. -/
def wedgeValue (X : AnalyticManifold) (p q : ℕ) (a : Alt X p) (b : Alt X q)
    (v : Fin (p+q) → Coordinates X) : ℂ :=
  ((p.factorial * q.factorial : ℕ) : ℂ)⁻¹ *
    ∑ s : Equiv.Perm (Fin (p+q)),
      (Equiv.Perm.sign s : ℤ) *
        a (fun i => v (s (Fin.castAdd q i))) *
        b (fun j => v (s (Fin.natAdd p j)))

theorem exists_wedge (X : AnalyticManifold) (p q : ℕ) (a : Alt X p) (b : Alt X q) :
    ∃ c : Alt X (p+q), ∀ v, c v = wedgeValue X p q a b v := by
  exact CodexAIGC.ContinuousAlternatingWedge.exists_wedge p q a b

def localWedge (X : AnalyticManifold) {p q : ℕ} (a : Alt X p) (b : Alt X q) :
    Alt X (p+q) := Classical.choose (exists_wedge X p q a b)

theorem localWedge_apply (X : AnalyticManifold) {p q : ℕ}
    (a : Alt X p) (b : Alt X q) (v) :
    localWedge X a b v = wedgeValue X p q a b v :=
  Classical.choose_spec (exists_wedge X p q a b) v

def holomorphicFormPresheaf (X : AnalyticManifold) (p : ℕ) :
    TopCat.Presheaf (ModuleCat ℂ) X.space where
  obj V := ModuleCat.of ℂ (HolomorphicForm X V.unop p)
  map f := ModuleCat.ofHom (formRestrict X (leOfHom f.unop) p)
  map_id := by
    intro V
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    apply Subtype.ext
    funext e z
    change (if z ∈ chartDomain X V.unop e then a.val e z else 0) = a.val e z
    by_cases hz : z ∈ chartDomain X V.unop e
    · exact if_pos hz
    · exact (if_neg hz).trans (a.property.1.1 e z hz).symm
  map_comp := by
    intro U V W f g
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    apply Subtype.ext
    funext e z
    change (if z ∈ chartDomain X W.unop e then a.val e z else 0) =
      (if z ∈ chartDomain X W.unop e then
        (if z ∈ chartDomain X V.unop e then a.val e z else 0) else 0)
    by_cases hz : z ∈ chartDomain X W.unop e
    · have hv : z ∈ chartDomain X V.unop e :=
        ⟨hz.1, interior_mono (leOfHom g.unop) hz.2⟩
      simp only [if_pos hz, if_pos hv]
    · simp only [if_neg hz]

/-- Actual sheafification; no unstructured substitute for the sheaf of forms. -/
def holomorphicFormSheaf (X : AnalyticManifold) (p : ℕ) : ModuleSheaf ℂ X.space :=
  (presheafToSheaf (Opens.grothendieckTopology X.space) (ModuleCat ℂ)).obj
    (holomorphicFormPresheaf X p)

def holomorphicDifferential (X : AnalyticManifold) (p : ℕ) :
    holomorphicFormSheaf X p ⟶ holomorphicFormSheaf X (p+1) :=
  (presheafToSheaf (Opens.grothendieckTopology X.space) (ModuleCat ℂ)).map
    { app := fun V => ModuleCat.ofHom (formDerivative X V.unop p)
      naturality := by
        intro V W f
        apply ModuleCat.hom_ext
        exact formDerivative_restrict X (leOfHom f.unop) p }

theorem holomorphicDifferential_squared (X : AnalyticManifold) (p : ℕ) :
    holomorphicDifferential X p ≫ holomorphicDifferential X (p+1) = 0 := by
  let F : ((Opens X.space)ᵒᵖ ⥤ ModuleCat.{0} ℂ) ⥤ ModuleSheaf ℂ X.space :=
    presheafToSheaf (Opens.grothendieckTopology X.space) (ModuleCat ℂ)
  let H (q : ℕ) : (Opens X.space)ᵒᵖ ⥤ ModuleCat.{0} ℂ := holomorphicFormPresheaf X q
  let δ (q : ℕ) : H q ⟶ H (q+1) :=
    { app := fun V => ModuleCat.ofHom (formDerivative X V.unop q)
      naturality := by
        intro V W f
        apply ModuleCat.hom_ext
        exact formDerivative_restrict X (leOfHom f.unop) q }
  change F.map (δ p) ≫ F.map (δ (p+1)) = 0
  rw [← F.map_comp]
  have h : δ p ≫ δ (p+1) = (0 : H p ⟶ H (p+1+1)) := by
    apply NatTrans.ext
    funext V
    apply ModuleCat.hom_ext
    exact formDerivative_squared X V.unop p
  rw [h]
  exact F.map_zero _ _

def holomorphicDeRhamNat (X : AnalyticManifold) :
    CochainComplex (ModuleSheaf ℂ X.space) ℕ :=
  CochainComplex.of (holomorphicFormSheaf X) (holomorphicDifferential X)
    (holomorphicDifferential_squared X)

/-- Canonical extension by zero to negative degrees. -/
def extendNat {R : Type} [CommRing R] {T : TopCat}
    (C : CochainComplex (ModuleSheaf R T) ℕ) :
    CochainComplex (ModuleSheaf R T) ℤ :=
  (ComplexShape.embeddingUpNat.extendFunctor (ModuleSheaf R T)).obj C

def holomorphicDeRham (X : AnalyticManifold) :
    CochainComplex (ModuleSheaf ℂ X.space) ℤ := extendNat (holomorphicDeRhamNat X)

def constantSheaf (R : Type) [CommRing R] (T : TopCat) : ModuleSheaf R T :=
  (CategoryTheory.constantSheaf (Opens.grothendieckTopology T) (ModuleCat R)).obj
    (ModuleCat.of R R)

def constantComplex (R : Type) [CommRing R] (T : TopCat) :
    CochainComplex (ModuleSheaf R T) ℤ :=
  (HomologicalComplex.single (ModuleSheaf R T) (.up ℤ) 0).obj (constantSheaf R T)

theorem constantComplex_bounded (R : Type) [CommRing R] (T : TopCat) :
    ∃ n : ℤ, (constantComplex R T).IsStrictlyGE n := by
  exact ⟨0, inferInstanceAs (CochainComplex.IsStrictlyGE
    ((HomologicalComplex.single (ModuleSheaf R T)
      (.up ℤ) 0).obj (constantSheaf R T)) 0)⟩

def constantPlus (R : Type) [CommRing R] (T : TopCat) :
    CochainComplex.Plus (ModuleSheaf R T) :=
  ⟨constantComplex R T, constantComplex_bounded R T⟩

/-- Ordinary sheaf cohomology of the constant sheaf, using the existing native
derived-global-sections functor. On the manifolds in this chapter it is canonically
singular cohomology, so no new cohomology theory is introduced. -/
def ordinaryCohomology (R : Type) [CommRing R] (T : TopCat) (k : ℤ) : ModuleCat R :=
  (nativeHypercohomologyFunctor R T k).obj
    ((CochainComplex.Plus.quasiIso (ModuleSheaf R T)).Q.obj (constantPlus R T))

def hypercohomology (R : Type) [CommRing R] (T : TopCat)
    (C : CochainComplex.Plus (ModuleSheaf R T)) (k : ℤ) : ModuleCat R :=
  (nativeHypercohomologyFunctor R T k).obj
    ((CochainComplex.Plus.quasiIso (ModuleSheaf R T)).Q.obj C)

/-- Scheme-theoretic complex points, including the condition of being over C. -/
abbrev complexBase : AlgebraicGeometry.Scheme := AlgebraicGeometry.Spec (CommRingCat.of ℂ)

abbrev ComplexPoint {S : AlgebraicGeometry.Scheme} (s : S ⟶ complexBase) :=
  {p : complexBase ⟶ S // p ≫ s = 𝟙 complexBase}

/-- The affine C-points of a genuine polynomial-quotient scheme, with their
Euclidean evaluation topology and holomorphic regular functions. This local comparison
rules out an unrelated topology or complex structure on the set of algebraic points. -/
structure AffineAnalyticChart {S : AlgebraicGeometry.Scheme} (s : S ⟶ complexBase)
    (X : AnalyticManifold) (points : X.space ≃ ComplexPoint s) where
  ambient : ℕ
  relations : Ideal (MvPolynomial (Fin ambient) ℂ)
  embedding : AlgebraicGeometry.Spec
    (CommRingCat.of ((MvPolynomial (Fin ambient) ℂ) ⧸ relations)) ⟶ S
  openImmersion : AlgebraicGeometry.IsOpenImmersion embedding
  over : embedding ≫ s =
    AlgebraicGeometry.Scheme.Spec.map
      (CommRingCat.ofHom (algebraMap ℂ ((MvPolynomial (Fin ambient) ℂ) ⧸ relations))).op
  domain : Opens X.space
  evaluation : domain → (((MvPolynomial (Fin ambient) ℂ) ⧸ relations) →ₐ[ℂ] ℂ)
  evaluation_bijective : Function.Bijective evaluation
  euclideanTopology : Topology.IsEmbedding (fun x : domain =>
    fun r : (MvPolynomial (Fin ambient) ℂ) ⧸ relations => evaluation x r)
  point_compatibility : ∀ x : domain, (points x.val).val =
    AlgebraicGeometry.Scheme.Spec.map (CommRingCat.ofHom (evaluation x).toRingHom).op ≫ embedding
  holomorphic_regular : ∀ r : (MvPolynomial (Fin ambient) ℂ) ⧸ relations,
    ∀ e : Chart X, AnalyticOnNhd ℂ
      (fun z => if h : e.val.symm z ∈ domain
        then evaluation ⟨e.val.symm z, h⟩ r else 0)
      (chartDomain X domain e)

/-- A smooth separated finite-type C-scheme with its genuine analytification.
Affine presentations use the existing Scheme/Spec/ideal-quotient definitions.
The local comparison is structure data, not a Hodge-theoretic conclusion. -/
structure SmoothVariety where
  scheme : AlgebraicGeometry.Scheme
  toBase : scheme ⟶ complexBase
  smooth : AlgebraicGeometry.Smooth toBase
  finiteType : AlgebraicGeometry.LocallyOfFiniteType toBase
  separated : AlgebraicGeometry.IsSeparated toBase
  analytic : AnalyticManifold
  points : analytic.space ≃ ComplexPoint toBase
  affineCover : Finset (AffineAnalyticChart toBase analytic points)
  affine_covers : ∀ x : analytic.space, ∃ c ∈ affineCover, x ∈ c.domain

/-- A morphism carries an actual algebraic scheme morphism and its holomorphic
analytic realization; point compatibility prevents replacing it by an unrelated map. -/
structure VarietyMorphism (X Y : SmoothVariety) where
  algebraic : X.scheme ⟶ Y.scheme
  over : algebraic ≫ Y.toBase = X.toBase
  analyticMap : X.analytic.space ⟶ Y.analytic.space
  point_compatibility : ∀ x,
    (Y.points (analyticMap x)).val = (X.points x).val ≫ algebraic
  holomorphic : ∀ e ∈ X.analytic.atlas, ∀ f ∈ Y.analytic.atlas,
    AnalyticOnNhd ℂ (fun z => f (analyticMap (e.symm z)))
      (e.target ∩ e.symm ⁻¹' analyticMap ⁻¹' f.source)

end CodexAIGC.MixedHodge.PetersSteenbrink.Ch04

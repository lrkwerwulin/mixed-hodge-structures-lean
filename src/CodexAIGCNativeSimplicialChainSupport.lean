import CodexAIGCNativeSimplicialChainGenerators

/-! Support subspaces of actual native free simplicial chain terms.
The linear-map lemma is a pure span argument with a generator-image premise;
geometric subdivision bounds are to be proved separately before applying it. -/
noncomputable section
open scoped Simplicial
open CategoryTheory
namespace CodexAIGC.MixedHodge.NativeSimplicialChainSupport
variable (R : Type) [CommRing R] (X : SSet.{0}) (n : ℕ)

def generator (σ : X _⦋n⦌) : (X.chainComplex (ModuleCat.of R R)).X n :=
  (X.ιChainComplex (R := ModuleCat.of R R) σ) (1 : R)

def chainSupport (P : Set (X _⦋n⦌)) :
    Submodule R ((X.chainComplex (ModuleCat.of R R)).X n) :=
  Submodule.span R (generator R X n '' P)

lemma generator_mem {P : Set (X _⦋n⦌)} {σ : X _⦋n⦌} (hσ : σ ∈ P) :
    generator R X n σ ∈ chainSupport R X n P :=
  Submodule.subset_span ⟨σ,hσ,rfl⟩

lemma chainSupport_mono {P Q : Set (X _⦋n⦌)} (h : P ⊆ Q) :
    chainSupport R X n P ≤ chainSupport R X n Q :=
  Submodule.span_mono (Set.image_mono h)

lemma chainSupport_univ : chainSupport R X n Set.univ = ⊤ := by
  simpa only [chainSupport, Set.image_univ, generator,
    NativeSimplicialChainGenerators.generators] using
      NativeSimplicialChainGenerators.generators_span_top X R n

lemma linearMap_preserves_support {Y : SSet.{0}} {m : ℕ}
    (f : ((X.chainComplex (ModuleCat.of R R)).X n) →ₗ[R]
      ((Y.chainComplex (ModuleCat.of R R)).X m))
    (P : Set (X _⦋n⦌)) (Q : Set (Y _⦋m⦌))
    (hg : ∀ σ ∈ P, f (generator R X n σ) ∈ chainSupport R Y m Q) :
    ∀ x ∈ chainSupport R X n P, f x ∈ chainSupport R Y m Q := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨σ,hσ,rfl⟩ := hx
    exact hg σ hσ
  | zero => simpa only [map_zero] using (chainSupport R Y m Q).zero_mem
  | add x y hx hy ihx ihy =>
    rw [map_add]
    exact (chainSupport R Y m Q).add_mem ihx ihy
  | smul a x hx ih =>
    rw [map_smul]
    exact (chainSupport R Y m Q).smul_mem a ih

lemma chainMap_preserves_support {Y : SSet.{0}} (f : X ⟶ Y)
    (P : Set (X _⦋n⦌)) (Q : Set (Y _⦋n⦌))
    (hf : ∀ σ ∈ P, f.app _ σ ∈ Q) :
    ∀ x ∈ chainSupport R X n P,
      ((SSet.chainComplexMap f (ModuleCat.of R R)).f n) x ∈ chainSupport R Y n Q := by
  apply linearMap_preserves_support R X n
    ((SSet.chainComplexMap f (ModuleCat.of R R)).f n).hom P Q
  intro σ hσ
  have he := ConcreteCategory.congr_hom
    (SSet.ι_chainComplexMap_f X Y f (ModuleCat.of R R) σ) (1 : R)
  change ((SSet.chainComplexMap f (ModuleCat.of R R)).f n)
      (generator R X n σ) = generator R Y n (f.app _ σ) at he
  rw [he]
  exact generator_mem R Y n (hf σ hσ)

end CodexAIGC.MixedHodge.NativeSimplicialChainSupport

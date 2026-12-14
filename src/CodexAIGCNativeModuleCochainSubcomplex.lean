import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Homology.HomologySequenceLemmas

/-! Native module cochain complexes from genuinely differential-stable
term submodules. The kernel construction derives that stability from an
actual cochain map, and its exactness from the actual module kernels. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory Limits HomologicalComplex
namespace CodexAIGC.MixedHodge.NativeModuleCochainSubcomplex
variable {R : Type} [CommRing R]
  (C : CochainComplex (ModuleCat.{0} R) ℕ)
  (Z : ∀ n : ℕ, Submodule R (C.X n))
  (hZ : ∀ i j (x : C.X i), x ∈ Z i → (C.d i j) x ∈ Z j)

def complex : CochainComplex (ModuleCat.{0} R) ℕ where
  X n := ModuleCat.of R (Z n)
  d i j := ModuleCat.ofHom (((C.d i j).hom.comp (Z i).subtype).codRestrict
    (Z j) (fun x => hZ i j x x.2))
  shape i j hij := by
    ext x
    change (C.d i j) x.val = 0
    rw [C.shape i j hij]
    rfl
  d_comp_d' i j k _ _ := by
    ext x
    change (C.d j k) ((C.d i j) x.val) = 0
    exact ConcreteCategory.congr_hom (C.d_comp_d i j k) x.val

def inclusion : complex C Z hZ ⟶ C where
  f n := ModuleCat.ofHom (Z n).subtype
  comm' _ _ _ := rfl

instance inclusion_term_mono (n : ℕ) : Mono ((inclusion C Z hZ).f n) := by
  rw [ModuleCat.mono_iff_injective]
  exact Subtype.val_injective

instance inclusion_mono : Mono (inclusion C Z hZ) := by
  apply HomologicalComplex.mono_of_mono_f
  intro n
  infer_instance

variable {C} {D : CochainComplex (ModuleCat.{0} R) ℕ}

def kernelTerms (f : C ⟶ D) (n : ℕ) : Submodule R (C.X n) :=
  LinearMap.ker (f.f n).hom

lemma kernelTerms_differential (f : C ⟶ D) (i j : ℕ) (x : C.X i)
    (hx : x ∈ kernelTerms f i) : (C.d i j) x ∈ kernelTerms f j := by
  change (f.f i) x = 0 at hx
  change (f.f j) ((C.d i j) x) = 0
  have he := ConcreteCategory.congr_hom (f.comm i j) x
  change (D.d i j) ((f.f i) x) = (f.f j) ((C.d i j) x) at he
  rw [←he,hx,map_zero]

def kernelComplex (f : C ⟶ D) : CochainComplex (ModuleCat.{0} R) ℕ :=
  complex C (kernelTerms f) (kernelTerms_differential f)

def kernelInclusion (f : C ⟶ D) : kernelComplex f ⟶ C :=
  inclusion C (kernelTerms f) (kernelTerms_differential f)

lemma kernelInclusion_comp (f : C ⟶ D) : kernelInclusion f ≫ f = 0 := by
  apply HomologicalComplex.Hom.ext
  funext n
  ext x
  exact x.2

def kernelShortComplex (f : C ⟶ D) :
    ShortComplex (CochainComplex (ModuleCat.{0} R) ℕ) :=
  ShortComplex.mk (kernelInclusion f) f (kernelInclusion_comp f)

lemma kernelShortComplex_exact (f : C ⟶ D) : (kernelShortComplex f).Exact := by
  apply HomologicalComplex.exact_of_degreewise_exact
  intro n
  rw [ShortComplex.moduleCat_exact_iff]
  intro x hx
  exact ⟨⟨x,hx⟩,rfl⟩

lemma kernelShortComplex_shortExact (f : C ⟶ D) [Epi f] :
    (kernelShortComplex f).ShortExact := by
  apply ShortComplex.ShortExact.mk' (kernelShortComplex_exact f)
  · change Mono (inclusion C (kernelTerms f) (kernelTerms_differential f))
    infer_instance
  · change Epi f
    infer_instance

lemma kernelComplex_acyclic (f : C ⟶ D) [Epi f] [QuasiIso f] :
    (kernelComplex f).Acyclic :=
  (kernelShortComplex_shortExact f).acyclic_X₁ (inferInstanceAs (QuasiIso f))

end CodexAIGC.MixedHodge.NativeModuleCochainSubcomplex

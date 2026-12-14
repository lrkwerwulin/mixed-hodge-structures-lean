import CodexAIGCPetersSteenbrinkCh02MixedTensorStabilizer
import CodexAIGCHodgeTorusAction
import CodexAIGCPolarization
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import Mathlib.LinearAlgebra.Dual.Basis

/-! Definition 2.13 on complex points of reduced algebraic subgroups defined
over ℚ. Matrix-entry coordinates for an automorphism and its inverse give
the usual affine presentation of GL, using both matrices rather than det⁻¹. -/

noncomputable section

namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch02

open Complexification

variable {I G : Type*} [Group G]

/-- A subgroup of an affine group of complex points is defined over ℚ if it
is cut out by a family of rational polynomial equations in the coordinates. -/
def IsRationalAlgebraicSubgroup (coordinates : G → I → ℂ) (H : Subgroup G) : Prop :=
  ∃ equations : Set (MvPolynomial I ℚ), ∀ g : G,
    g ∈ H ↔ ∀ p ∈ equations, MvPolynomial.eval₂ (algebraMap ℚ ℂ) (coordinates g) p = 0

/-- Intersect all rational algebraic subgroups containing the given subset.
The accompanying lemmas identify its points and give its universal property. -/
def rationalAlgebraicSubgroupClosure (coordinates : G → I → ℂ) (S : Set G) : Subgroup G where
  carrier := {g | ∀ H : Subgroup G, IsRationalAlgebraicSubgroup coordinates H →
    S ⊆ (H : Set G) → g ∈ H}
  one_mem' H _ _ := H.one_mem
  mul_mem' hx hy H hH hS := H.mul_mem (hx H hH hS) (hy H hH hS)
  inv_mem' hx H hH hS := H.inv_mem (hx H hH hS)

theorem subset_rationalAlgebraicSubgroupClosure (coordinates : G → I → ℂ) (S : Set G) :
    S ⊆ (rationalAlgebraicSubgroupClosure coordinates S : Set G) :=
  fun _ hx _ _ hS => hS hx

theorem rationalAlgebraicSubgroupClosure_le {coordinates : G → I → ℂ} {S : Set G}
    {H : Subgroup G} (hH : IsRationalAlgebraicSubgroup coordinates H) (hS : S ⊆ (H : Set G)) :
    rationalAlgebraicSubgroupClosure coordinates S ≤ H :=
  fun _ hx => hx H hH hS

theorem rationalAlgebraicSubgroupClosure_algebraic (coordinates : G → I → ℂ) (S : Set G) :
    IsRationalAlgebraicSubgroup coordinates (rationalAlgebraicSubgroupClosure coordinates S) := by
  let subgroups : Set (Subgroup G) :=
    {H | IsRationalAlgebraicSubgroup coordinates H ∧ S ⊆ (H : Set G)}
  let definingEquations : Set (MvPolynomial I ℚ) :=
    {p | ∃ H ∈ subgroups, ∃ Q : Set (MvPolynomial I ℚ),
      (∀ g : G, g ∈ H ↔ ∀ q ∈ Q,
        MvPolynomial.eval₂ (algebraMap ℚ ℂ) (coordinates g) q = 0) ∧ p ∈ Q}
  refine ⟨definingEquations, fun g => ⟨?_, ?_⟩⟩
  · rintro hg p ⟨H, ⟨hH, hS⟩, Q, hQ, hp⟩
    exact (hQ g).mp (hg H hH hS) p hp
  · intro hg H hH hS
    obtain ⟨Q, hQ⟩ := hH
    exact (hQ g).mpr (fun p hp => hg p ⟨H, ⟨⟨Q, hQ⟩, hS⟩, Q, hQ, hp⟩)

variable {V : Type*} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]

/-- Entries of the operator and the inverse operator, in the base change
of a rational basis. The Boolean index selects the inverse matrix. -/
def automorphismCoordinates (b : Module.Basis I ℚ V) (g : Carrier V ≃ₗ[ℂ] Carrier V)
    (i : Bool × I × I) : ℂ :=
  let bC := b.baseChange ℂ
  bC.repr ((if i.1 then g.symm else g) (bC i.2.2)) i.2.1

/-- Coordinates for GL(V) × G_m, including both the additional scalar
and its reciprocal. -/
def extendedAutomorphismCoordinates (b : Module.Basis I ℚ V)
    (g : (Carrier V ≃ₗ[ℂ] Carrier V) × ℂˣ) : (Bool × I × I) ⊕ Bool → ℂ
  | .inl i => automorphismCoordinates b g.1 i
  | .inr false => g.2
  | .inr true => g.2⁻¹

variable {k : ℤ}

/-- Definition 2.13(1). The smallest rational algebraic subgroup
containing the actual Hodge torus action. -/
def mumfordTateGroup (H : PureHodgeStructure V k) :
    Subgroup (Carrier V ≃ₗ[ℂ] Carrier V) :=
  rationalAlgebraicSubgroupClosure (automorphismCoordinates (Module.finBasis ℚ V))
    (Set.range H.complexHodgeTorusAction)

/-- Definition 2.13(2), with the printed character z, namely first
projection on the split torus of complex points. -/
def extendedMumfordTateGroup (H : PureHodgeStructure V k) :
    Subgroup ((Carrier V ≃ₗ[ℂ] Carrier V) × ℂˣ) :=
  rationalAlgebraicSubgroupClosure
    (extendedAutomorphismCoordinates (Module.finBasis ℚ V))
    (Set.range fun z : ℂˣ × ℂˣ => (H.complexHodgeTorusAction z, z.1))

/-- Definition 2.13(3). The complex points of the norm-one torus
inside the split torus are the pairs (z,z⁻¹). -/
def hodgeGroup (H : PureHodgeStructure V k) : Subgroup (Carrier V ≃ₗ[ℂ] Carrier V) :=
  rationalAlgebraicSubgroupClosure (automorphismCoordinates (Module.finBasis ℚ V))
    (Set.range fun z : ℂˣ => H.complexHodgeTorusAction (z, z⁻¹))

theorem mumfordTateGroup_algebraic (H : PureHodgeStructure V k) :
    IsRationalAlgebraicSubgroup (automorphismCoordinates (Module.finBasis ℚ V))
      (mumfordTateGroup H) :=
  rationalAlgebraicSubgroupClosure_algebraic _ _

theorem hodgeGroup_le_mumfordTateGroup (H : PureHodgeStructure V k) :
    hodgeGroup H ≤ mumfordTateGroup H := by
  apply rationalAlgebraicSubgroupClosure_le (mumfordTateGroup_algebraic H)
  rintro _ ⟨z, rfl⟩
  exact subset_rationalAlgebraicSubgroupClosure _ _ ⟨(z,z⁻¹), rfl⟩



/-- Closed subsets for the geometric Zariski topology in the specified
affine coordinates, allowing complex coefficients. -/
def IsZariskiClosedInCoordinates (coordinates : G → I → ℂ) (S : Set G) : Prop :=
  ∃ equations : Set (MvPolynomial I ℂ), ∀ g : G,
    g ∈ S ↔ ∀ p ∈ equations, MvPolynomial.eval (coordinates g) p = 0

/-- Connectedness tested by covers by ambient Zariski closed subsets. -/
def IsZariskiConnectedInCoordinates (coordinates : G → I → ℂ) (S : Set G) : Prop :=
  S.Nonempty ∧ ∀ A B : Set G, IsZariskiClosedInCoordinates coordinates A →
    IsZariskiClosedInCoordinates coordinates B → S ⊆ A ∪ B →
    S ∩ (A ∩ B) = ∅ → (S ∩ A = ∅ ∨ S ∩ B = ∅)

/-- A character defined over ℚ. Regular functions on the closed subgroup
are represented by polynomials modulo its defining ideal. -/
structure RationalAlgebraicCharacter (coordinates : G → I → ℂ) (H : Subgroup G) where
  hom : H →* ℂˣ
  regular : ∃ p : MvPolynomial I ℚ, ∀ h : H,
    (hom h : ℂ) = MvPolynomial.eval₂ (algebraMap ℚ ℂ) (coordinates h.val) p

/-- The connected reductive condition for a characteristic-zero matrix group.
The unipotent radical is trivial, expressed by quantifying over its possible
connected closed normal unipotent subgroups. -/
def IsConnectedReductive (b : Module.Basis I ℚ V)
    (G : Subgroup (Carrier V ≃ₗ[ℂ] Carrier V)) : Prop :=
  IsZariskiConnectedInCoordinates (automorphismCoordinates b) (G : Set _) ∧
    ∀ U : Subgroup (Carrier V ≃ₗ[ℂ] Carrier V),
      U ≤ G →
      (∀ g ∈ G, ∀ u ∈ U, g * u * g⁻¹ ∈ U) →
      IsZariskiClosedInCoordinates (automorphismCoordinates b) (U : Set _) →
      IsZariskiConnectedInCoordinates (automorphismCoordinates b) (U : Set _) →
      (∀ u ∈ U, IsNilpotent (u.toLinearMap - 1)) →
      U = ⊥

/-- Lemma 2.17 over ℚ, on complex points. The condition on characters uses
regular algebraic characters, and the conclusion uses the corrected
stabilizer on every mixed tensor space. -/
theorem lemma_2_17 (b : Module.Basis I ℚ V)
    (G H : Subgroup (Carrier V ≃ₗ[ℂ] Carrier V)) (hHG : H ≤ G)
    (hG : IsRationalAlgebraicSubgroup (automorphismCoordinates b) G)
    (hH : IsRationalAlgebraicSubgroup (automorphismCoordinates b) H)
    (hGred : IsConnectedReductive b G)
    (criterion : IsConnectedReductive b H ∨
      ∀ χ : RationalAlgebraicCharacter (automorphismCoordinates b) H,
        ∃ ψ : RationalAlgebraicCharacter (automorphismCoordinates b) G,
          ψ.hom.comp (Subgroup.inclusion hHG) = χ.hom) :
    H = mixedTensorFixedSubgroup G H := by
  sorry

/-- Theorem 2.19 on the algebraic subgroup defined by the actual Hodge
torus of the given polarizable pure rational Hodge structure. -/
theorem theorem_2_19 (H : PureHodgeStructure V k)
    (polarizable : Nonempty (RationalPolarization H)) :
    IsConnectedReductive (Module.finBasis ℚ V) (mumfordTateGroup H) := by
  sorry

/-- For the rank-one split Tate character the printed extra projection
is independent of the norm character. This is the two-coordinate
calculation behind the discrepancy with Remark 2.14. -/
theorem splitTateAndFirstProjection_surjective :
    Function.Surjective (fun z : ℂˣ × ℂˣ => (z.1 * z.2, z.1)) := by
  rintro ⟨a,b⟩
  exact ⟨(b, b⁻¹ * a), by simp⟩


/-- Algebraic representations in standard coordinates over \(\mathbf C\).
Polynomial regularity is a condition on the actual matrix entries. -/
structure RegularRepresentation (coordinates : G → I → ℂ) (H : Subgroup G) (d : ℕ) where
  action : H →* ((Fin d → ℂ) ≃ₗ[ℂ] (Fin d → ℂ))
  entry_regular : ∀ i j : Fin d, ∃ p : MvPolynomial I ℂ,
    ∀ h : H, action h (Pi.single j (1 : ℂ)) i = MvPolynomial.eval (coordinates h.val) p

def RegularRepresentation.IsInvariant {coordinates : G → I → ℂ} {H : Subgroup G} {d : ℕ}
    (ρ : RegularRepresentation coordinates H d) (S : Submodule ℂ (Fin d → ℂ)) : Prop :=
  ∀ h : H, S.map (ρ.action h).toLinearMap ≤ S

/-- Theorem 2.16 for connected rational algebraic matrix groups, with
finite-dimensional algebraic representations over \(\mathbf C\). -/
theorem theorem_2_16_connected_matrix (b : Module.Basis I ℚ V)
    (G : Subgroup (Carrier V ≃ₗ[ℂ] Carrier V))
    (hG : IsRationalAlgebraicSubgroup (automorphismCoordinates b) G)
    (hconn : IsZariskiConnectedInCoordinates (automorphismCoordinates b) (G : Set _)) :
    IsConnectedReductive b G ↔
      ∀ (d : ℕ) (ρ : RegularRepresentation (automorphismCoordinates b) G d)
        (S : Submodule ℂ (Fin d → ℂ)), ρ.IsInvariant S →
        ∃ T : Submodule ℂ (Fin d → ℂ), ρ.IsInvariant T ∧ IsCompl S T := by
  sorry

/-- Semisimplicity of a connected matrix group, in the terminology of §2.2.
Every connected closed commutative normal subgroup is trivial. -/
def IsConnectedSemisimple (b : Module.Basis I ℚ V)
    (G : Subgroup (Carrier V ≃ₗ[ℂ] Carrier V)) : Prop :=
  IsZariskiConnectedInCoordinates (automorphismCoordinates b) (G : Set _) ∧
    ∀ A : Subgroup (Carrier V ≃ₗ[ℂ] Carrier V),
      A ≤ G →
      (∀ g ∈ G, ∀ a ∈ A, g * a * g⁻¹ ∈ A) →
      IsZariskiClosedInCoordinates (automorphismCoordinates b) (A : Set _) →
      IsZariskiConnectedInCoordinates (automorphismCoordinates b) (A : Set _) →
      (∀ a ∈ A, ∀ a' ∈ A, Commute a a') →
      A = ⊥

/-- Corollary 2.20 with the connected centre, as required by the argument
using connected commutative normal subgroups. Finite central elements
can act by different scalars on distinct irreducible summands. -/
theorem corollary_2_20 (H : PureHodgeStructure V k)
    (polarizable : Nonempty (RationalPolarization H)) :
    IsConnectedSemisimple (Module.finBasis ℚ V) (hodgeGroup H) ↔
      ∀ Z : Subgroup (Carrier V ≃ₗ[ℂ] Carrier V), Z ≤ mumfordTateGroup H →
        IsZariskiClosedInCoordinates (automorphismCoordinates (Module.finBasis ℚ V)) (Z : Set _) →
        IsZariskiConnectedInCoordinates (automorphismCoordinates (Module.finBasis ℚ V)) (Z : Set _) →
        (∀ z ∈ Z, ∀ g ∈ mumfordTateGroup H, Commute z g) →
        ∀ z ∈ Z, ∃ c : ℂˣ, z.toLinearMap = (c : ℂ) • LinearMap.id := by
  sorry



/-- The norm on the split Deligne torus. In these inverse-character
conventions the Tate line \(\mathbf Q(p)\) is acted on by the norm to
the power \(p\). -/
def normExtendedMumfordTateGroup (H : PureHodgeStructure V k) :
    Subgroup ((Carrier V ≃ₗ[ℂ] Carrier V) × ℂˣ) :=
  rationalAlgebraicSubgroupClosure
    (extendedAutomorphismCoordinates (Module.finBasis ℚ V))
    (Set.range fun z : ℂˣ × ℂˣ => (H.complexHodgeTorusAction z, z.1 * z.2))

/-- Remark 2.14 with the norm character. Projection is an isogeny for a
nonzero Hodge structure of nonzero weight. Weight zero gives the full product. -/
theorem remark_2_14_norm_projection (H : PureHodgeStructure V k) :
    (normExtendedMumfordTateGroup H).map
        (MonoidHom.fst (Carrier V ≃ₗ[ℂ] Carrier V) ℂˣ) = mumfordTateGroup H ∧
    (k = 0 → normExtendedMumfordTateGroup H = (mumfordTateGroup H).prod ⊤) ∧
    (k ≠ 0 → Nontrivial V → {g | g ∈ normExtendedMumfordTateGroup H ∧ g.1 = 1}.Finite) := by
  sorry

private abbrev hodgeBasis (V : Type*) [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V] :=
  (Module.finBasis ℚ V).baseChange ℂ

open scoped TensorProduct in
/-- The actual ordinary and dual tensor bases coming from the rational
basis of V. Finite index sets allow the use of the dual basis. -/
def rationalMixedTensorBasis (m n : ℕ) :
    Module.Basis ((Fin m → Fin (Module.finrank ℚ V)) × (Fin n → Fin (Module.finrank ℚ V))) ℂ
      (MixedTensor ℂ (Carrier V) m n) :=
  (Basis.piTensorProduct (fun _ : Fin m => hodgeBasis V)).tensorProduct
    (Basis.piTensorProduct (fun _ : Fin n => (hodgeBasis V).dualBasis))

/-- The original rational tensor vectors, recognized by their coordinates
in the scalar extension of the rational tensor basis. -/
def IsRationalMixedTensor {m n : ℕ} (x : MixedTensor ℂ (Carrier V) m n) : Prop :=
  ∀ i, ∃ q : ℚ, (rationalMixedTensorBasis (V := V) m n).repr x i = (q : ℂ)

def tateTwistedTensor (m n : ℕ) (p : ℤ)
    (g : (Carrier V ≃ₗ[ℂ] Carrier V) × ℂˣ) (x : MixedTensor ℂ (Carrier V) m n) :
    MixedTensor ℂ (Carrier V) m n :=
  (g.2 : ℂ) ^ p • mixedTensorAction m n g.1 x

/-- The extended clause of 2.15 with the norm character acting on the
Tate line. The first-projection version is retained as a separate definition. -/
theorem theorem_2_15_norm_extended (H : PureHodgeStructure V k)
    (g : (Carrier V ≃ₗ[ℂ] Carrier V) × ℂˣ) :
    g ∈ normExtendedMumfordTateGroup H ↔
      ∀ (m n : ℕ) (p : ℤ), ((m : ℤ) - n) * k - 2*p = 0 →
        ∀ x : MixedTensor ℂ (Carrier V) m n, IsRationalMixedTensor x →
          (∀ z : ℂˣ × ℂˣ,
            tateTwistedTensor m n p (H.complexHodgeTorusAction z, z.1 * z.2) x = x) →
          tateTwistedTensor m n p g x = x := by
  sorry

/-- The Hodge-group clause of 2.15. The untwisted Hodge vectors
are the rational vectors fixed by the norm-one torus. -/
theorem theorem_2_15_hodge_group (H : PureHodgeStructure V k)
    (g : Carrier V ≃ₗ[ℂ] Carrier V) :
    g ∈ hodgeGroup H ↔
      ∀ (m n : ℕ) (x : MixedTensor ℂ (Carrier V) m n), IsRationalMixedTensor x →
        (∀ z : ℂˣ, mixedTensorAction m n (H.complexHodgeTorusAction (z,z⁻¹)) x = x) →
        mixedTensorAction m n g x = x := by
  sorry



/-- The Hodge bidegree on the actual mixed tensor representation,
specified as the corresponding character space of the Deligne torus. -/
def mixedTensorHodgeComponent (H : PureHodgeStructure V k) (m n : ℕ) (i : ℤ × ℤ) :
    Submodule ℂ (MixedTensor ℂ (Carrier V) m n) where
  carrier := {x | ∀ z : ℂˣ × ℂˣ,
    mixedTensorAction m n (H.complexHodgeTorusAction z) x =
      (HodgeTorus.character i.1 i.2 z : ℂ) • x}
  zero_mem' z := by simp
  add_mem' hx hy z := by simp [hx z, hy z, smul_add]
  smul_mem' a x hx z := by simp [hx z, smul_smul, mul_comm]

/-- A rational subspace inside the complexification has a spanning set of
rational vectors. This keeps the rational descent condition on both sides
of Observation 2.18. -/
def IsRationalTensorSubspace {m n : ℕ}
    (S : Submodule ℂ (MixedTensor ℂ (Carrier V) m n)) : Prop :=
  S = Submodule.span ℂ {x | x ∈ S ∧ IsRationalMixedTensor x}

/-- Observation 2.18. Compatibility of the rational subspace with the
ambient Hodge decomposition is equivalent to stability under the
Mumford–Tate group acting on the same tensor representation. -/
theorem observation_2_18 (H : PureHodgeStructure V k) (m n : ℕ)
    (S : Submodule ℂ (MixedTensor ℂ (Carrier V) m n))
    (rational : IsRationalTensorSubspace S) :
    S = (⨆ i : ℤ × ℤ, S ⊓ mixedTensorHodgeComponent H m n i) ↔
      ∀ g ∈ mumfordTateGroup H, S.map (mixedTensorAction m n g) ≤ S := by
  sorry

end CodexAIGC.MixedHodge.PetersSteenbrink.Ch02


import CodexAIGCPetersSteenbrinkCh02Statements

/-! The actual intermediate representations, lines, projectors and
twisted real points in the proofs of 2.15 and 2.17--2.19.
The fixed-point condition includes complex conjugation. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped TensorProduct
namespace CodexAIGC.MixedHodge.PetersSteenbrink.ProofStatements.Ch02.Groups
open CodexAIGC.MixedHodge.PetersSteenbrink.Ch02 Complexification

variable {V : Type*} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
local notation "Aut" => (Carrier V ≃ₗ[ℂ] Carrier V)
local notation "b" => Module.finBasis ℚ V

/-- Regularity over Q is imposed on the actual matrix entries. -/
structure RationalRepresentation (G : Subgroup Aut) (d : ℕ) where
  action : G →* ((Fin d → ℂ) ≃ₗ[ℂ] (Fin d → ℂ))
  regular : ∀ i j : Fin d, ∃ p : MvPolynomial (Bool × Fin (Module.finrank ℚ V) ×
      Fin (Module.finrank ℚ V)) ℚ,
    ∀ g : G, action g (Pi.single j 1) i =
      MvPolynomial.eval₂ (algebraMap ℚ ℂ) (automorphismCoordinates b g.val) p

def rationalSubspaceComplex (d : ℕ) (L : Submodule ℚ (Fin d → ℚ)) :
    Submodule ℂ (Fin d → ℂ) :=
  Submodule.span ℂ (Set.range fun x : L => fun i => (x.val i : ℂ))

structure ChevalleyLine (G H : Subgroup Aut) where
  dimension : ℕ
  representation : RationalRepresentation G dimension
  line : Submodule ℚ (Fin dimension → ℚ)
  rank_one : Module.finrank ℚ line = 1
  stabilizer : ∀ g : G, g.val ∈ H ↔
    (rationalSubspaceComplex dimension line).map (representation.action g).toLinearMap =
      rationalSubspaceComplex dimension line

/-- External Chevalley input, with its actual rational line and
stabilizer equality recorded instead of an anonymous representation. -/
theorem p2_17_chevalley (G H : Subgroup Aut) (hHG : H ≤ G)
    (hG : IsRationalAlgebraicSubgroup (automorphismCoordinates b) G)
    (hH : IsRationalAlgebraicSubgroup (automorphismCoordinates b) H) :
    Nonempty (ChevalleyLine G H) := by sorry

structure TensorEmbedding {G : Subgroup Aut} {d : ℕ} (ρ : RationalRepresentation G d) where
  count : ℕ
  ordinary : Fin count → ℕ
  dualDegree : Fin count → ℕ
  map : (Fin d → ℂ) →ₗ[ℂ]
    ((i : Fin count) → MixedTensor ℂ (Carrier V) (ordinary i) (dualDegree i))
  injective : Function.Injective map
  equivariant : ∀ (g : G) (x : Fin d → ℂ) (i : Fin count),
    map (ρ.action g x) i = mixedTensorAction (ordinary i) (dualDegree i) g.val (map x i)

/-- The faithful-tensor generation input used before applying the
pointwise tensor stabilizer criterion. The reductivity hypothesis is explicit. -/
theorem p2_17_tensor_embedding (G : Subgroup Aut)
    (hG : IsRationalAlgebraicSubgroup (automorphismCoordinates b) G)
    (hred : IsConnectedReductive b G) (d : ℕ) (ρ : RationalRepresentation G d) :
    Nonempty (TensorEmbedding ρ) := by sorry

/-- A stable complementary subspace produces an actual equivariant
rank-one projector, viewed as the tensor in W tensor W-dual. -/
theorem p2_17_projector {G H : Subgroup Aut} (hHG : H ≤ G) (D : ChevalleyLine G H)
    (T : Submodule ℂ (Fin D.dimension → ℂ))
    (hcompl : IsCompl (rationalSubspaceComplex D.dimension D.line) T)
    (hT : ∀ h : H, T.map (D.representation.action (Subgroup.inclusion hHG h)).toLinearMap ≤ T) :
    ∃ P : Module.End ℂ (Fin D.dimension → ℂ),
      P.comp P = P ∧ LinearMap.range P = rationalSubspaceComplex D.dimension D.line ∧
      LinearMap.ker P = T ∧ ∀ g : G,
        g.val ∈ H ↔ P.comp (D.representation.action g).toLinearMap =
          (D.representation.action g).toLinearMap.comp P := by sorry

/-- If the line character extends to G, twist by its inverse. No
unjustified embedding of the H-dual line into the G-dual is assumed. -/
theorem p2_17_character_twist {G H : Subgroup Aut} (hHG : H ≤ G)
    (D : ChevalleyLine G H) (v : Fin D.dimension → ℂ) (hv : v ≠ 0)
    (hspan : Submodule.span ℂ {v} = rationalSubspaceComplex D.dimension D.line)
    (χ : H →* ℂˣ) (ψ : G →* ℂˣ) (hext : ψ.comp (Subgroup.inclusion hHG) = χ)
    (hχ : ∀ h : H, D.representation.action (Subgroup.inclusion hHG h) v = (χ h : ℂ) • v) :
    ∀ g : G, g.val ∈ H ↔ ((ψ g : ℂ)⁻¹) • D.representation.action g v = v := by sorry

variable {k : ℤ}
def torusPoint (H : PureHodgeStructure V k) (z : ℂˣ × ℂˣ) : mumfordTateGroup H :=
  ⟨H.complexHodgeTorusAction z, subset_rationalAlgebraicSubgroupClosure _ _ ⟨z,rfl⟩⟩

theorem p2_15_character_norm (H : PureHodgeStructure V k)
    (χ : RationalAlgebraicCharacter (automorphismCoordinates b) (mumfordTateGroup H)) :
    ∃ r : ℤ, ∀ z : ℂˣ × ℂˣ, χ.hom (torusPoint H z) = (z.1*z.2)^r := by sorry

def normProjection (H : PureHodgeStructure V k) :
    normExtendedMumfordTateGroup H →* mumfordTateGroup H where
  toFun g := ⟨g.val.1, by sorry⟩
  map_one' := by rfl
  map_mul' _ _ := by rfl

theorem p2_15_character_extension (H : PureHodgeStructure V k)
    (χ : RationalAlgebraicCharacter (automorphismCoordinates b) (mumfordTateGroup H)) :
    ∃ r : ℤ, ∀ g : normExtendedMumfordTateGroup H,
      χ.hom (normProjection H g) = g.val.2^r := by sorry

theorem p2_18_subspace_stabilizer (H : PureHodgeStructure V k) (P : Submodule ℚ V) :
    (∀ z : ℂˣ × ℂˣ, (P.baseChange ℂ).map (H.complexHodgeTorusAction z).toLinearMap ≤ P.baseChange ℂ) ↔
      ∀ g ∈ mumfordTateGroup H, (P.baseChange ℂ).map g.toLinearMap ≤ P.baseChange ℂ := by sorry

theorem p2_18_restricted_structure (H : PureHodgeStructure V k) (P : Submodule ℚ V)
    (h : ∀ g ∈ mumfordTateGroup H, (P.baseChange ℂ).map g.toLinearMap ≤ P.baseChange ℂ) :
    ∃ J : PureHodgeStructure P k, ∀ p : ℤ,
      J.hodge.step p = (H.hodge.step p).comap (P.subtype.baseChange ℂ) := by sorry

def conjugateAut (g : Aut) : Aut where
  toFun x := conj (g (conj x))
  invFun x := conj (g.symm (conj x))
  left_inv := by intro x; simp
  right_inv := by intro x; simp
  map_add' := by intro x y; simp
  map_smul' := by intro c x; simp only [conj_smul,map_smul,star_star]; rfl

/-- Under the inverse-character convention, C is h(−i), not h(i). -/
theorem p2_19_weil_convention (H : PureHodgeStructure V k) :
    H.hodgeTorusAction HodgeTorus.imaginaryUnit⁻¹ = H.weilEquiv := H.hodgeTorusAction_minus_i

def twistedConjugation (H : PureHodgeStructure V k) (g : Aut) : Aut :=
  H.weilEquiv * conjugateAut g * H.weilEquiv⁻¹

theorem p2_19_involution (H : PureHodgeStructure V k) (g : Aut) :
    twistedConjugation H (twistedConjugation H g) = g := by sorry

/-- Real points of the twisted real form: C * bar(g) * C^-1 = g. -/
def twistedRealPoints (H : PureHodgeStructure V k) : Subgroup Aut where
  carrier := {g | g ∈ hodgeGroup H ∧ twistedConjugation H g = g}
  one_mem' := by sorry
  mul_mem' := by sorry
  inv_mem' := by sorry

theorem p2_19_form_invariant (H : PureHodgeStructure V k) (P : RationalPolarization H)
    (g : Aut) (hg : g ∈ hodgeGroup H) (u v : Carrier V) :
    P.form.baseChange ℂ (g u) (g v) = P.form.baseChange ℂ u v := by sorry

theorem p2_19_hermitian_invariant (H : PureHodgeStructure V k) (P : RationalPolarization H)
    (g : twistedRealPoints H) (u v : Carrier V) :
    weilHermitian H P.form (g.val u) (g.val v) = weilHermitian H P.form u v := by sorry

theorem p2_19_compact (H : PureHodgeStructure V k) (P : RationalPolarization H) :
    IsCompact (automorphismCoordinates b '' (twistedRealPoints H : Set Aut)) := by sorry

/-- The real-form descent/density input needed to pass from compact
real points to the algebraic group's representations. -/
theorem p2_19_density (H : PureHodgeStructure V k) (K : Subgroup Aut)
    (hK : IsZariskiClosedInCoordinates (automorphismCoordinates b) (K : Set Aut))
    (hreal : twistedRealPoints H ≤ K) : hodgeGroup H ≤ K := by sorry

theorem p2_19_invariant_complements (H : PureHodgeStructure V k) (P : RationalPolarization H)
    (d : ℕ) (ρ : RegularRepresentation (automorphismCoordinates b) (hodgeGroup H) d)
    (S : Submodule ℂ (Fin d → ℂ)) (hS : ρ.IsInvariant S) :
    ∃ T : Submodule ℂ (Fin d → ℂ), ρ.IsInvariant T ∧ IsCompl S T := by sorry

theorem p2_19_hodge_reductive (H : PureHodgeStructure V k) (P : RationalPolarization H) :
    IsConnectedReductive b (hodgeGroup H) := by sorry

theorem p2_19_central_extension (H : PureHodgeStructure V k)
    (h : IsConnectedReductive b (hodgeGroup H)) : IsConnectedReductive b (mumfordTateGroup H) := by sorry

end CodexAIGC.MixedHodge.PetersSteenbrink.ProofStatements.Ch02.Groups

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import TauCeti.RepresentationTheory.CharacterTable.Multiplicity
public import TauCeti.RepresentationTheory.Tensor.Power
import TauCeti.LinearAlgebra.Matrix.Communication
import TauCeti.LinearAlgebra.Matrix.Connected
import TauCeti.LinearAlgebra.Matrix.PosSemidef
import TauCeti.RepresentationTheory.RankTwo
import TauCeti.RepresentationTheory.CharacterTable.TensorGeneration
import TauCeti.RepresentationTheory.Irreducible.Dual
import TauCeti.SetTheory.Cardinal.Finite

/-!
# The McKay matrix of a representation

Let `G` be a finite group, `k` an algebraically closed field in which `|G|` is invertible, and
`Zᵢ = TauCeti.irreducibleRepresentation k i` the irreducible representations indexed by the rows
`i` of the character table, of degrees `δᵢ = TauCeti.characterDegree k i`. The **McKay matrix** of a
representation `V` has as `(i, j)` entry the multiplicity of `Zⱼ` in `V ⊗ Zᵢ`,

`Mᵢⱼ = dim Hom_G(Zⱼ, V ⊗ Zᵢ)` (`Representation.mcKayMatrix`),

so the source vertex `i` comes first and the target vertex `j` second. It is the adjacency matrix
of the McKay graph of `V`, whose vertices are the irreducible representations.

Comparing dimensions in `V ⊗ Zᵢ` gives `M δ = d δ` for the positive vector `δ` of degrees and
`d = dim V`. In characteristic zero the character of `V` determines `M`, the transpose of `M` is
the McKay matrix of the dual of `V`, and so `M` is symmetric when the character of `V` is invariant
under inversion; then `d • 1 - M` is positive semidefinite. This applies to a two-dimensional
representation of determinant one, as the defining representation of a finite subgroup of `SL₂`,
for which `d = 2`. The McKay matrix describes tensoring with `V` on multiplicity vectors: the
multiplicities of `V ⊗ W` are the row vector of multiplicities of `W` times `M`, and hence the
`(i, j)` entry of `M ^ n` is the multiplicity of `Zⱼ` in `V^⊗n ⊗ Zᵢ`.

Over `ℂ`, if `V` is faithful, the Burnside–Brauer theorem makes every irreducible representation
occur in a tensor power of `V`, so the McKay graph is strongly connected and the kernel of
`d • 1 - M` is the line spanned by `δ`.

## Main definitions

* `Representation.mcKayMatrix`: the McKay matrix of a representation.

## Main results

* `FDRep.mcKayMatrix_ρ_eq_finrank_hom`: in `FDRep`, `Mᵢⱼ = dim Hom(Zⱼ, V ⊗ Zᵢ)`.
* `Representation.mcKayMatrix_mulVec_characterDegree`: `M δ = (dim V) δ`, and
  `Representation.mcKayMatrix_map_natCast_mulVec_characterDegree` for the entries cast to a
  semiring.
* `Representation.characterDegree_vecMul_mcKayMatrix`: in characteristic zero `δ` is also a left
  eigenvector, `δ M = (dim V) δ`.
* `Representation.natCast_mcKayMatrix_apply`: `Mᵢⱼ = |G|⁻¹ ∑_g χ_V(g) χᵢ(g) χⱼ(g⁻¹)` in `k`.
* `Representation.mcKayMatrix_eq_of_character_eq`, `Representation.transpose_mcKayMatrix`,
  `Representation.isSymm_mcKayMatrix`: in characteristic zero `M` depends only on the character,
  `Mᵀ` is the McKay matrix of the dual, and `M` is symmetric for a character invariant under
  inversion; `Representation.isSymm_mcKayMatrix_of_finrank_eq_two` covers two-dimensional
  representations of determinant one.
* `Representation.posSemidef_finrank_smul_one_sub_mcKayMatrix`: for such a character,
  `(dim V) • 1 - M` is positive semidefinite.
* `Representation.intrinsicMultiplicity_tprod` and
  `Representation.intrinsicMultiplicity_tprod_tensorPower`: tensoring with `V` and with `V^⊗n`
  multiplies multiplicity vectors by `M` and by `M ^ n`; `Representation.mcKayMatrix_pow_apply`
  reads off the entries of `M ^ n`.
* `FDRep.reflTransGen_mcKayMatrix_ρ_ne_zero`: the McKay graph of a faithful complex
  representation is strongly connected; `FDRep.reflTransGen_ne_and_mcKayMatrix_map_pos` drops
  its loops, with the entries cast to a linearly ordered ring.
* `FDRep.finrank_smul_one_sub_mcKayMatrix_mulVec_eq_zero_iff`: for a faithful complex
  representation, the kernel of `(dim V) • 1 - M` is the line spanned by `δ`, and
  `FDRep.finrank_smul_one_sub_mcKayMatrix_mulVec_eq_zero_iff_mem_zmultiples` its integral form: the
  integer vectors in the kernel are the integer multiples of `δ`.

## References

* J. McKay, *Graphs, singularities, and finite groups*, Proc. Sympos. Pure Math. 37 (1980),
  183–186, Propositions 1–2.
* R. Steinberg, *Finite subgroups of `SU₂`, Dynkin diagrams and affine Coxeter elements*,
  Pacific J. Math. 118 (1985), 587–598, §1 (1)–(5).
* I. M. Isaacs, *Character Theory of Finite Groups*, Theorem 4.3 (Burnside–Brauer).
-/

public section

open CategoryTheory MonoidalCategory Module Matrix TauCeti

universe u v w w'

namespace Representation

variable {k : Type u} {G : Type v} [Field k] [IsAlgClosed k] [Group G]
  [Invertible (Nat.card G : k)]
variable {V : Type w} [AddCommGroup V] [Module k V] (ρ : Representation k G V)

/-- **The McKay matrix** of a representation `ρ`: its `(i, j)` entry is the multiplicity
`dim Hom_G(Zⱼ, ρ ⊗ Zᵢ)` of the `j`-th irreducible representation `Zⱼ` in the tensor product of `ρ`
with the `i`-th one `Zᵢ`, both taken from the rows of the character table. The source vertex `i`
is the row index and the target vertex `j` the column index. -/
noncomputable def mcKayMatrix :
    Matrix (Fin (Nat.card (ConjClasses G))) (Fin (Nat.card (ConjClasses G))) ℕ :=
  Matrix.of fun i j ↦ (ρ.tprod (irreducibleRepresentation k i)).intrinsicMultiplicity j

/-- The `(i, j)` entry of the McKay matrix is the multiplicity of `Zⱼ` in `ρ ⊗ Zᵢ`. -/
@[simp]
theorem mcKayMatrix_apply (i j : Fin (Nat.card (ConjClasses G))) :
    ρ.mcKayMatrix i j = (ρ.tprod (irreducibleRepresentation k i)).intrinsicMultiplicity j :=
  (rfl)

/-- **The degree vector is an eigenvector of the McKay matrix**: `M δ = (dim ρ) δ` for the vector
`δ` of degrees of the irreducible representations, as `ρ ⊗ Zᵢ` has dimension `dim ρ · δᵢ`. -/
theorem mcKayMatrix_mulVec_characterDegree [FiniteDimensional k V] :
    ρ.mcKayMatrix *ᵥ characterDegree k = finrank k V • characterDegree (G := G) k := by
  funext i
  have h := finrank_eq_sum_intrinsicMultiplicity_mul_characterDegree
    (ρ.tprod (irreducibleRepresentation k i))
  rw [finrank_tensorProduct, finrank_fin_fun] at h
  simpa [mulVec, dotProduct] using h.symm

/-- **The degree vector is an eigenvector of the cast McKay matrix**: over any semiring `K`, the
McKay matrix with entries cast to `K` sends the degree vector `δ` to `(dim ρ) • δ`. -/
theorem mcKayMatrix_map_natCast_mulVec_characterDegree [FiniteDimensional k V]
    {K : Type*} [NonAssocSemiring K] :
    ρ.mcKayMatrix.map (Nat.cast : ℕ → K) *ᵥ (fun i ↦ (characterDegree k i : K)) =
      (finrank k V : K) • fun i ↦ (characterDegree k i : K) := by
  funext i
  have h := (Nat.castRingHom K).map_mulVec ρ.mcKayMatrix (characterDegree k) i
  rw [ρ.mcKayMatrix_mulVec_characterDegree] at h
  simpa [Function.comp_def] using h.symm

/-- **The McKay matrix in terms of characters**: in `k`,
`Mᵢⱼ = |G|⁻¹ ∑_g χ_ρ(g) χᵢ(g) χⱼ(g⁻¹)`, the character pairing of `χ_ρ χᵢ` with `χⱼ`. -/
theorem natCast_mcKayMatrix_apply [Fintype G] [FiniteDimensional k V]
    (i j : Fin (Nat.card (ConjClasses G))) :
    (ρ.mcKayMatrix i j : k) = (Nat.card G : k)⁻¹ *
      ∑ g, ρ.character g * irreducibleCharacter k i g * irreducibleCharacter k j g⁻¹ := by
  rw [mcKayMatrix_apply,
    ← characterPairing_ofCharacter_irreducibleRepresentation_eq_intrinsicMultiplicity,
    ClassFunction.characterPairing_ofCharacter]
  simp [char_tensor]

section CharZero

variable [CharZero k] [FiniteDimensional k V]

variable {ρ} in
/-- **The McKay matrix depends only on the character**: in characteristic zero, representations
with the same character, for instance equivalent ones, have the same McKay matrix. -/
theorem mcKayMatrix_eq_of_character_eq {W : Type w'} [AddCommGroup W] [Module k W]
    [FiniteDimensional k W] {σ : Representation k G W} (h : ρ.character = σ.character) :
    ρ.mcKayMatrix = σ.mcKayMatrix := by
  have := finite_of_natCast_card_ne_zero (Invertible.ne_zero (Nat.card G : k))
  let := Fintype.ofFinite G
  ext i j
  exact Nat.cast_injective (R := k)
    (by rw [natCast_mcKayMatrix_apply, natCast_mcKayMatrix_apply, h])

/-- **The transpose of the McKay matrix is the McKay matrix of the dual**: in characteristic
zero, `Mᵢⱼ(ρ) = Mⱼᵢ(ρ*)`, by the substitution `g ↦ g⁻¹` in the character formula. -/
theorem transpose_mcKayMatrix : ρ.mcKayMatrixᵀ = ρ.dual.mcKayMatrix := by
  have := finite_of_natCast_card_ne_zero (Invertible.ne_zero (Nat.card G : k))
  let := Fintype.ofFinite G
  ext i j
  refine Nat.cast_injective (R := k) ?_
  rw [transpose_apply, natCast_mcKayMatrix_apply, natCast_mcKayMatrix_apply]
  congr 1
  refine Fintype.sum_equiv (Equiv.inv G) _ _ fun g ↦ ?_
  simp only [Equiv.inv_apply, inv_inv, char_dual]
  ring

/-- **The degree vector is a left eigenvector of the McKay matrix**: in characteristic zero,
`δ M = (dim ρ) δ`, that is `∑ᵢ δᵢ Mᵢⱼ = (dim ρ) δⱼ`, as `Mᵀ` is the McKay matrix of the dual of
`ρ`, which has the same dimension. -/
theorem characterDegree_vecMul_mcKayMatrix :
    characterDegree k ᵥ* ρ.mcKayMatrix = finrank k V • characterDegree (G := G) k := by
  rw [← mulVec_transpose, transpose_mcKayMatrix, mcKayMatrix_mulVec_characterDegree,
    Subspace.dual_finrank_eq]

/-- **The McKay matrix of a self-dual character is symmetric**: in characteristic zero, if the
character of `ρ` is invariant under inversion, as it is for a real or a self-dual representation,
then `Mᵢⱼ = Mⱼᵢ`. -/
theorem isSymm_mcKayMatrix (h : ∀ g, ρ.character g⁻¹ = ρ.character g) :
    ρ.mcKayMatrix.IsSymm := by
  rw [IsSymm, transpose_mcKayMatrix]
  exact mcKayMatrix_eq_of_character_eq (funext fun g ↦ by rw [char_dual, h])

/-- **Tensoring with `ρ` multiplies multiplicity vectors by the McKay matrix**: in characteristic
zero, the multiplicity of `Zⱼ` in `ρ ⊗ σ` is `∑ₗ m_σ(l) Mₗⱼ`. -/
theorem intrinsicMultiplicity_tprod {W : Type w'} [AddCommGroup W] [Module k W]
    [FiniteDimensional k W] (σ : Representation k G W) :
    (ρ.tprod σ).intrinsicMultiplicity = σ.intrinsicMultiplicity ᵥ* ρ.mcKayMatrix := by
  have := finite_of_natCast_card_ne_zero (Invertible.ne_zero (Nat.card G : k))
  let := Fintype.ofFinite G
  funext j
  refine Nat.cast_injective (R := k) ?_
  rw [← characterPairing_ofCharacter_irreducibleRepresentation_eq_intrinsicMultiplicity,
    ClassFunction.characterPairing_ofCharacter, char_tensor,
    σ.character_eq_sum_intrinsicMultiplicity_nsmul]
  simp only [vecMul, dotProduct, Nat.cast_sum, Nat.cast_mul, natCast_mcKayMatrix_apply,
    Pi.mul_apply, Finset.sum_apply, nsmul_eq_mul, Pi.natCast_apply,
    character_irreducibleRepresentation, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun g _ ↦ ?_
  ring

/-- **Tensoring with `ρ^⊗n` multiplies multiplicity vectors by `M ^ n`**: in characteristic zero,
the multiplicity of `Zⱼ` in `ρ^⊗n ⊗ σ` is `∑ₗ m_σ(l) (M ^ n)ₗⱼ`, including for `n = 0`. -/
theorem intrinsicMultiplicity_tprod_tensorPower {W : Type w'} [AddCommGroup W] [Module k W]
    [FiniteDimensional k W] (σ : Representation k G W) (n : ℕ) :
    ((ρ.tensorPower n).tprod σ).intrinsicMultiplicity =
      σ.intrinsicMultiplicity ᵥ* ρ.mcKayMatrix ^ n := by
  induction n with
  | zero =>
    rw [pow_zero, vecMul_one, intrinsicMultiplicity_eq_iff_character_eq]
    ext g
    simp [char_tensor]
  | succ n ih =>
    rw [pow_succ, ← vecMul_vecMul, ← ih, ← intrinsicMultiplicity_tprod,
      intrinsicMultiplicity_eq_iff_character_eq]
    ext g
    simp only [char_tensor, Pi.mul_apply, char_tensorPower, pow_succ]
    ring

/-- **The powers of the McKay matrix**: in characteristic zero, the `(i, j)` entry of `M ^ n` is
the multiplicity of `Zⱼ` in `ρ^⊗n ⊗ Zᵢ`. -/
theorem mcKayMatrix_pow_apply (n : ℕ) (i j : Fin (Nat.card (ConjClasses G))) :
    (ρ.mcKayMatrix ^ n) i j =
      ((ρ.tensorPower n).tprod (irreducibleRepresentation k i)).intrinsicMultiplicity j := by
  classical
  rw [intrinsicMultiplicity_tprod_tensorPower]
  have hZ : (irreducibleRepresentation k i).intrinsicMultiplicity = Pi.single i 1 := by
    funext l
    rw [intrinsicMultiplicity_irreducibleRepresentation, Pi.single_apply]
  rw [hZ, single_one_vecMul, row_apply]

/-- **The trivial rows of the powers of the McKay matrix**: in characteristic zero, at an index
`i` of the trivial character, the `(i, j)` entry of `M ^ n` is the multiplicity of `Zⱼ` in
`ρ^⊗n`. -/
theorem mcKayMatrix_pow_apply_of_irreducibleCharacter_eq_one (n : ℕ)
    {i : Fin (Nat.card (ConjClasses G))} (hi : irreducibleCharacter k i = fun _ ↦ 1)
    (j : Fin (Nat.card (ConjClasses G))) :
    (ρ.mcKayMatrix ^ n) i j = (ρ.tensorPower n).intrinsicMultiplicity j := by
  rw [mcKayMatrix_pow_apply]
  refine congrFun (intrinsicMultiplicity_eq_iff_character_eq.mpr ?_) j
  ext g
  simp [char_tensor, hi]

/-- **The McKay form is positive semidefinite**: in characteristic zero, if the character of `ρ`
is invariant under inversion, then `(dim ρ) • 1 - M` is positive semidefinite over every linearly
ordered commutative ring with trivial star, such as `ℤ` or `ℝ`. Here `M` is symmetric with
nonnegative entries and has the positive eigenvector `δ` with eigenvalue `dim ρ`. -/
theorem posSemidef_finrank_smul_one_sub_mcKayMatrix {K : Type*} [CommRing K] [LinearOrder K]
    [IsStrictOrderedRing K] [StarRing K] [TrivialStar K]
    (h : ∀ g, ρ.character g⁻¹ = ρ.character g) :
    ((finrank k V : K) • (1 : Matrix _ _ K) -
      ρ.mcKayMatrix.map (Nat.cast : ℕ → K)).PosSemidef := by
  refine IsSymm.posSemidef_smul_one_sub_of_pos_eigenvector
    (δ := fun i ↦ (characterDegree k i : K)) ((ρ.isSymm_mcKayMatrix h).map _)
    (fun i j _ ↦ Nat.cast_nonneg _) (fun i ↦ Nat.cast_pos.mpr (characterDegree_pos k i))
    ρ.mcKayMatrix_map_natCast_mulVec_characterDegree

end CharZero

section FinrankTwo

variable [CharZero k]

/-- **The McKay matrix of a two-dimensional representation of determinant one is symmetric.** -/
theorem isSymm_mcKayMatrix_of_finrank_eq_two (hV : finrank k V = 2)
    (hdet : ∀ g, LinearMap.det (ρ g) = 1) : ρ.mcKayMatrix.IsSymm :=
  have : FiniteDimensional k V := Module.finite_of_finrank_eq_succ hV
  ρ.isSymm_mcKayMatrix fun g ↦ ρ.character_inv_of_finrank_eq_two hV (hdet g)

end FinrankTwo

end Representation

namespace FDRep

open Representation

variable {k : Type u} {G : Type v} [Field k] [IsAlgClosed k] [Group G]
  [Invertible (Nat.card G : k)]

/-- **The McKay matrix in `FDRep`**: for `V : FDRep k G`, the `(i, j)` entry of the McKay matrix
is the dimension of the space of morphisms `Zⱼ ⟶ V ⊗ Zᵢ`. -/
theorem mcKayMatrix_ρ_eq_finrank_hom (V : FDRep k G) (i j : Fin (Nat.card (ConjClasses G))) :
    mcKayMatrix V.ρ i j = finrank k (FDRep.of (irreducibleRepresentation k j) ⟶
      V ⊗ FDRep.of (irreducibleRepresentation k i)) := by
  rw [← intrinsicMultiplicity_ρ_eq_finrank_hom,
    Representation.intrinsicMultiplicity_congr (tprodEquiv _ _), FDRep.of_ρ',
    Representation.mcKayMatrix_apply]

variable [Invertible (Nat.card G : ℂ)]

/-- The trivial row of the powers of the McKay matrix of a faithful complex representation is
positive somewhere in every column: by Burnside–Brauer every `Zⱼ` occurs in some `V^⊗n`. -/
private theorem exists_mcKayMatrix_pow_pos (V : FDRep ℂ G) (hV : Function.Injective V.ρ)
    {i₀ : Fin (Nat.card (ConjClasses G))} (hi₀ : irreducibleCharacter ℂ i₀ = fun _ ↦ 1)
    (j : Fin (Nat.card (ConjClasses G))) : ∃ n, 0 < (mcKayMatrix V.ρ ^ n) i₀ j := by
  have := finite_of_natCast_card_ne_zero (Invertible.ne_zero (Nat.card G : ℂ))
  obtain ⟨n, -, hn⟩ := exists_pos_finrank_hom_tensorPower V
    (FDRep.of (irreducibleRepresentation ℂ j)) hV (by simpa using characterDegree_pos ℂ j)
  have h := intrinsicMultiplicity_ρ_eq_finrank_hom (V.tensorPower n) j
  rw [tensorPower_def] at h hn
  rw [of_ρ'] at h
  exact ⟨n, by rwa [mcKayMatrix_pow_apply_of_irreducibleCharacter_eq_one _ _ hi₀, h]⟩

/-- **The McKay graph of a faithful complex representation is strongly connected**: every index
`j` is reachable from every index `i` along the nonzero entries of the McKay matrix. The input is
the Burnside–Brauer theorem, by which every irreducible representation occurs in a tensor power
of a faithful one. -/
theorem reflTransGen_mcKayMatrix_ρ_ne_zero (V : FDRep ℂ G) (hV : Function.Injective V.ρ)
    (i j : Fin (Nat.card (ConjClasses G))) :
    Relation.ReflTransGen (fun a b ↦ mcKayMatrix V.ρ a b ≠ 0) i j := by
  have := finite_of_natCast_card_ne_zero (Invertible.ne_zero (Nat.card G : ℂ))
  let := Fintype.ofFinite G
  classical
  obtain ⟨i₀, hi₀⟩ := exists_irreducibleCharacter_eq_one ℂ G
  -- The index `i'` of the dual of `Zᵢ`.
  have : (irreducibleRepresentation ℂ i).dual.IsIrreducible :=
    Representation.IsIrreducible.dual inferInstance
  obtain ⟨i', hi'⟩ := exists_irreducibleCharacter_eq ℂ
    (TauCeti.character_mem_irreducibleCharacters (irreducibleRepresentation ℂ i).dual)
  have hpow (n : ℕ) : (mcKayMatrix V.ρ ^ n) i i₀ = (mcKayMatrix V.ρ ^ n) i₀ i' := by
    refine Nat.cast_injective (R := ℂ) ?_
    rw [Representation.mcKayMatrix_pow_apply, Representation.mcKayMatrix_pow_apply,
      ← characterPairing_ofCharacter_irreducibleRepresentation_eq_intrinsicMultiplicity,
      ← characterPairing_ofCharacter_irreducibleRepresentation_eq_intrinsicMultiplicity,
      ClassFunction.characterPairing_ofCharacter, ClassFunction.characterPairing_ofCharacter]
    simp [Representation.char_tensor, hi₀, hi', Representation.char_dual]
  obtain ⟨m, hm⟩ := exists_mcKayMatrix_pow_pos V hV hi₀ i'
  obtain ⟨n, hn⟩ := exists_mcKayMatrix_pow_pos V hV hi₀ j
  exact (reflTransGen_of_pow_apply_ne_zero (n := m) (by rw [hpow]; exact hm.ne')).trans
    (reflTransGen_of_pow_apply_ne_zero hn.ne')

/-- **The McKay graph without its loops is connected**: for a faithful complex representation,
every index `j` is reachable from every index `i` along the positive off-diagonal entries of the
McKay matrix, cast into any linearly ordered ring. -/
theorem reflTransGen_ne_and_mcKayMatrix_map_pos {K : Type*} [CommRing K] [LinearOrder K]
    [IsStrictOrderedRing K] (V : FDRep ℂ G) (hV : Function.Injective V.ρ)
    (i j : Fin (Nat.card (ConjClasses G))) :
    Relation.ReflTransGen
      (fun a b ↦ a ≠ b ∧ 0 < (mcKayMatrix V.ρ).map (Nat.cast : ℕ → K) a b) i j :=
  leadsTo_iff.mp <| leadsTo_iff_reflTransGen_pos.mpr <| Relation.ReflTransGen.mono
    (fun a b (hab : mcKayMatrix V.ρ a b ≠ 0) ↦ by simpa [Nat.pos_iff_ne_zero] using hab) _ _
    (reflTransGen_mcKayMatrix_ρ_ne_zero V hV i j)

/-- **The kernel of the McKay form**: for a faithful complex representation `V` of dimension `d`,
a vector `x` over a linearly ordered field lies in the kernel of `d • 1 - M` exactly when it is a
multiple of the degree vector `δ`. -/
theorem finrank_smul_one_sub_mcKayMatrix_mulVec_eq_zero_iff {K : Type*} [Field K]
    [LinearOrder K] [IsStrictOrderedRing K] (V : FDRep ℂ G) (hV : Function.Injective V.ρ)
    (x : Fin (Nat.card (ConjClasses G)) → K) :
    ((finrank ℂ V : K) • (1 : Matrix _ _ K) - (mcKayMatrix V.ρ).map (Nat.cast : ℕ → K)) *ᵥ x = 0 ↔
      ∃ c : K, x = c • fun i ↦ (characterDegree ℂ i : K) := by
  set M := (mcKayMatrix V.ρ).map (Nat.cast : ℕ → K)
  set δ : Fin (Nat.card (ConjClasses G)) → K := fun i ↦ (characterDegree ℂ i : K)
  have hδ : ((finrank ℂ V : K) • (1 : Matrix _ _ K) - M) *ᵥ δ = 0 := by
    rw [sub_mulVec, smul_mulVec, one_mulVec, mcKayMatrix_map_natCast_mulVec_characterDegree,
      sub_self]
  constructor
  · intro hx
    refine eq_smul_of_mulVec_eq_zero (M - (finrank ℂ V : K) • 1) (fun i j hij ↦ ?_)
      (fun i j ↦ ?_) δ x (fun i ↦ Nat.cast_pos.mpr (characterDegree_pos ℂ i)) ?_ ?_
    · simp [M, one_apply_ne hij]
    · -- Off the diagonal, `M - d • 1` agrees with `M`, whose loopless graph is connected.
      exact Relation.ReflTransGen.mono (fun a b (hab : a ≠ b ∧ 0 < M a b) ↦
        ⟨hab.1, by simpa [one_apply_ne hab.1] using hab.2⟩) _ _
        (reflTransGen_ne_and_mcKayMatrix_map_pos V hV i j)
    · rw [← neg_sub, neg_mulVec, hδ, neg_zero]
    · rw [← neg_sub, neg_mulVec, hx, neg_zero]
  · rintro ⟨c, rfl⟩
    rw [mulVec_smul, hδ, smul_zero]

/-- **The integral kernel of the McKay form**: for a faithful complex representation `V` of
dimension `d`, an integer vector lies in the kernel of `d • 1 - M` exactly when it is an integer
multiple of the degree vector `δ`. The coefficient is an integer because `δ` has entry `1` at the
trivial representation. -/
theorem finrank_smul_one_sub_mcKayMatrix_mulVec_eq_zero_iff_mem_zmultiples (V : FDRep ℂ G)
    (hV : Function.Injective V.ρ) (x : Fin (Nat.card (ConjClasses G)) → ℤ) :
    ((finrank ℂ V : ℤ) • (1 : Matrix _ _ ℤ) - (mcKayMatrix V.ρ).map (Nat.cast : ℕ → ℤ)) *ᵥ x = 0 ↔
      x ∈ AddSubgroup.zmultiples fun i ↦ (characterDegree ℂ i : ℤ) := by
  constructor
  · intro hx
    -- Over `ℚ` the vector is a rational multiple `q • δ` of the degree vector.
    obtain ⟨q, hq⟩ := (finrank_smul_one_sub_mcKayMatrix_mulVec_eq_zero_iff (K := ℚ) V hV
      fun i ↦ (x i : ℚ)).mp <| by
      have hM : ((finrank ℂ V : ℤ) • (1 : Matrix _ _ ℤ) -
          (mcKayMatrix V.ρ).map (Nat.cast : ℕ → ℤ)).map (Int.castRingHom ℚ) =
          (finrank ℂ V : ℚ) • (1 : Matrix _ _ ℚ) - (mcKayMatrix V.ρ).map (Nat.cast : ℕ → ℚ) := by
        ext i j
        by_cases hij : i = j <;> simp [hij, Matrix.natCast_apply]
      ext i
      have h := (Int.castRingHom ℚ).map_mulVec ((finrank ℂ V : ℤ) • (1 : Matrix _ _ ℤ) -
        (mcKayMatrix V.ρ).map (Nat.cast : ℕ → ℤ)) x i
      rw [hx, hM] at h
      simpa [Function.comp_def] using h.symm
    -- At the trivial representation, of degree one, this reads `q = x i₀`.
    obtain ⟨i₀, hi₀⟩ := exists_irreducibleCharacter_eq_one ℂ G
    have hδ₀ : characterDegree ℂ i₀ = 1 := by
      have h := irreducibleCharacter_one ℂ i₀
      rw [hi₀] at h
      dsimp only at h
      exact_mod_cast h.symm
    refine ⟨x i₀, funext fun i ↦ ?_⟩
    have hi := congrFun hq i
    have h₀ := congrFun hq i₀
    simp only [Pi.smul_apply, smul_eq_mul, hδ₀, Nat.cast_one, mul_one] at hi h₀
    have h : (x i₀ * characterDegree ℂ i : ℚ) = x i := by rw [hi, h₀]
    simpa using (by exact_mod_cast h : x i₀ * (characterDegree ℂ i : ℤ) = x i)
  · rintro ⟨n, rfl⟩
    rw [mulVec_smul, sub_mulVec, smul_mulVec, one_mulVec,
      mcKayMatrix_map_natCast_mulVec_characterDegree, sub_self, smul_zero]

end FDRep

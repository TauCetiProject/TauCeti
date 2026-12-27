/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.FieldTheory.PrimitiveElement
public import Mathlib.LinearAlgebra.Matrix.Basis
public import Mathlib.RingTheory.Trace.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.LinearAlgebra.LinearIndependent.BaseChange
import Mathlib.LinearAlgebra.Matrix.Rank
import TauCeti.RingTheory.Localization.IntegerMultiple

/-!
# Linear independence of the rows of an embeddings matrix

Let `K` be a finite-dimensional algebra over a field `F` and `Ω` an integral domain over `F`
(typically a field). For a family
`α : ι → K`, Mathlib's `Algebra.embeddingsMatrix F Ω α` is the matrix whose `(i, σ)` entry is
`σ (α i)`, the column index `σ` running over the `F`-algebra maps `K →ₐ[F] Ω`. When there are at
least as many of these maps as the degree `[K : F]` (there are never more,
`card_algHom_le_finrank`; for instance when `K / F` is a separable field extension and `Ω` is
algebraically closed, `AlgHom.card`), the rows of this matrix are linearly independent over `Ω`
exactly when `α` is linearly independent over `F`. The forward implication only needs `Ω` to have
no zero divisors, which also admits the zero ring, over which every family is independent.

The proof passes to the fraction field `L` of `Ω`. Since there are at most `[K : F]` algebra maps
`K →ₐ[F] L` (`card_algHom_le_finrank`), composing with `Ω → L` identifies them with the maps
`K →ₐ[F] Ω`. These `[K : F]` maps are linearly independent over `L` (Dedekind's lemma,
`linearIndependent_algHom_toLinearMap`) and hence form an `L`-basis of `K →ₗ[F] L`, whose
dimension is `[K : F]`. A linear relation between the rows is then a linear relation
`∑ᵢ cᵢ φ(αᵢ) = 0` valid for every `F`-linear `φ : K → L`, and choosing `φ` dual to `α` forces
`c = 0`.

For a number field `K` and `Ω = ℂ` this says that `ℚ`-linearly independent numbers
`α₁, …, αₙ ∈ K` have `ℂ`-linearly independent vectors of conjugates `(σ(αᵢ))_σ`, the input to the
general position of conjugate linear forms in the theory of norm form equations.

Over any commutative ring, the embeddings matrix of a family factors through its coordinate
matrix in a basis and the embeddings matrix of that basis. It is additive in the family, and a
family indexed by a sum gives the stacked matrix. For a basis `b` of a finite separable extension
and embeddings `σ`, `τ` into any field, `∑ i, σ (b i) * τ (b.traceDual i) = δ_{στ}`; for an
algebraically closed target, where the matrices are square, this says that the embeddings matrices
of `b` and of its trace dual are inverse to each other up to transposition. Read in the other
direction, the coordinates of `y` in `b` are combinations of its conjugates,
`b.repr y i = ∑ σ, σ (b.traceDual i) * σ y`, so a subspace of `C ^ I` containing every conjugate
`σ ∘ x` of a point `x : I → E` also contains its coordinate vectors.

For a basis `b` of a free `A`-algebra `B` and a domain `C`, Dedekind's independence of the
embeddings `B →ₐ[A] C` gives the transposed embeddings matrix of `b` a right inverse over the
fraction field of `C`; clearing denominators, it has a right inverse up to a nonzero scalar of `C`.

## Main results

* `Algebra.linearIndependent_embeddingsMatrix_row`: if `α` is linearly independent over `F`, the
  rows of `Algebra.embeddingsMatrix F Ω α` are linearly independent over `Ω`.
* `Algebra.linearIndependent_embeddingsMatrix_row_iff`: the converse also holds.
* `Module.Basis.embeddingsMatrix_eq_transpose_mul`: the embeddings matrix of `y` is the transposed
  coordinate matrix of `y` in a basis `b` times the embeddings matrix of `b`.
* `Algebra.embeddingsMatrix_add`, `Algebra.embeddingsMatrix_sumElim`,
  `Algebra.embeddingsMatrix_comp`: the embeddings matrix of a sum of families, of a family indexed
  by a sum, and of a reindexed family.
* `Algebra.conjTranspose_mul_self_embeddingsMatrix_comp_equiv`: reindexing a family along an
  equivalence keeps the Gram matrix of its embeddings matrix.
* `Module.Basis.sum_apply_mul_apply_traceDual`: the duality of embeddings for a basis and its
  trace dual.
* `Module.Basis.algebraMap_repr_apply_eq_sum`: the coordinates of a point in a basis are
  combinations of its conjugates.
* `Module.Basis.algebraMap_repr_mem_of_forall_algHom_mem`: so the coordinate vectors of a point
  lie in every subspace that contains its conjugates.
* `Module.Basis.exists_ne_zero_sum_algHom_mul_eq_ite`: over a domain, the transposed embeddings
  matrix of a basis has a right inverse up to a nonzero scalar.

## References

* J.-H. Evertse, *Diophantine Approximation*, lecture notes (2019), Chapter 7, Lemma 7.10.
-/

public section

namespace Algebra

variable {F K Ω ι : Type*} [Field F] [CommRing K] [Algebra F K] [CommRing Ω] [Algebra F Ω]

/-- **Conjugate vectors of independent elements are independent.** If `Ω` has no zero divisors,
there are at least `[K : F]` algebra maps `K →ₐ[F] Ω` and `α` is linearly independent over `F`,
then the vectors `(σ (α i))_σ` are linearly independent over `Ω`. -/
theorem linearIndependent_embeddingsMatrix_row [NoZeroDivisors Ω] [FiniteDimensional F K]
    (hcard : Module.finrank F K ≤ Nat.card (K →ₐ[F] Ω)) {α : ι → K}
    (hα : LinearIndependent F α) : LinearIndependent Ω (embeddingsMatrix F Ω α).row := by
  classical
  nontriviality Ω
  have := NoZeroDivisors.to_isDomain Ω
  -- Pass to the fraction field `L` of `Ω`: composing with `j : Ω → L` is a bijection
  -- `(K →ₐ[F] Ω) ≃ (K →ₐ[F] L)`, since there are at most `[K : F]` maps `K →ₐ[F] L`.
  let L := FractionRing Ω
  let j : Ω →ₐ[F] L := IsScalarTower.toAlgHom F Ω L
  have hj : Function.Injective j := IsFractionRing.injective Ω L
  have hinj : Function.Injective (j.comp : (K →ₐ[F] Ω) → K →ₐ[F] L) := fun σ τ h ↦
    AlgHom.ext fun x ↦ hj (DFunLike.congr_fun h x)
  have hcardL : Nat.card (K →ₐ[F] L) = Module.finrank F K :=
    le_antisymm (card_algHom_le_finrank F K L) (hcard.trans (Nat.card_le_card_of_injective _ hinj))
  have hsurj := (hinj.bijective_of_nat_card_le (hcardL.le.trans hcard)).2
  have := Fintype.ofFinite (K →ₐ[F] L)
  -- The `[K : F]` algebra maps span the `[K : F]`-dimensional space `K →ₗ[F] L` over `L`.
  have hspan : Submodule.span L
      (Set.range (AlgHom.toLinearMap : (K →ₐ[F] L) → K →ₗ[F] L)) = ⊤ :=
    (linearIndependent_algHom_toLinearMap F K L).span_eq_top_of_card_eq_finrank' <| by
      rw [Module.finrank_linearMap_self, ← hcardL, Nat.card_eq_fintype_card]
  -- A family of `F`-linear maps `K → F` dual to `α`.
  obtain ⟨ψ, hψ⟩ := (Finsupp.linearCombination F α).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hα)
  have hψα (i : ι) : ψ (α i) = Finsupp.single i 1 := by
    simpa using LinearMap.congr_fun hψ (Finsupp.single i 1)
  rw [linearIndependent_iff']
  intro s c hc k hk
  -- The `L`-linear functional `φ ↦ ∑ᵢ cᵢ φ(αᵢ)` vanishes on the algebra maps, hence everywhere.
  let Λ : (K →ₗ[F] L) →ₗ[L] L :=
    { toFun φ := ∑ i ∈ s, j (c i) * φ (α i)
      map_add' φ φ' := by simp [mul_add, Finset.sum_add_distrib]
      map_smul' a φ := by simp [Finset.mul_sum, mul_left_comm] }
  have hΛ : Λ = 0 := LinearMap.ext_on_range hspan fun τ ↦ by
    obtain ⟨σ, rfl⟩ := hsurj τ
    simpa [Λ, Finset.sum_apply, Matrix.row] using congr_arg j (congr_fun hc σ)
  apply hj
  simpa [Λ, hψα, Finsupp.single_apply, hk] using
    LinearMap.congr_fun hΛ ((Algebra.linearMap F L).comp ((FunLike.evalLinearMap _ _ k).comp ψ))

/-- If `Ω` is an integral domain and there are at least `[K : F]` algebra maps `K →ₐ[F] Ω`, the
vectors `(σ (α i))_σ` are linearly independent over `Ω` exactly when `α` is linearly independent
over `F`. -/
theorem linearIndependent_embeddingsMatrix_row_iff [IsDomain Ω] [FiniteDimensional F K]
    (hcard : Module.finrank F K ≤ Nat.card (K →ₐ[F] Ω)) {α : ι → K} :
    LinearIndependent Ω (embeddingsMatrix F Ω α).row ↔ LinearIndependent F α := by
  refine ⟨fun h ↦ ?_, linearIndependent_embeddingsMatrix_row hcard⟩
  -- The rows are the images of `α` under the `F`-linear map `x ↦ (σ x)_σ`.
  exact (h.restrict_scalars' F).of_comp (LinearMap.pi fun σ : K →ₐ[F] Ω ↦ σ.toLinearMap)

section Families

variable {A B C ι κ : Type*} [CommRing A] [CommRing B] [Algebra A B] [CommRing C] [Algebra A C]

/-- The embeddings matrix of a sum of two families is the sum of their embeddings matrices. -/
@[simp]
theorem embeddingsMatrix_add (u w : ι → B) :
    embeddingsMatrix A C (u + w) = embeddingsMatrix A C u + embeddingsMatrix A C w := by
  ext i σ
  simp

/-- The embeddings matrix of a family indexed by a sum stacks the two embeddings matrices. -/
@[simp]
theorem embeddingsMatrix_sumElim (u : ι → B) (v : κ → B) :
    embeddingsMatrix A C (Sum.elim u v) =
      Matrix.fromRows (embeddingsMatrix A C u) (embeddingsMatrix A C v) := by
  ext (i | i) σ <;> simp

/-- The embeddings matrix of a reindexed family is the reindexed embeddings matrix. -/
@[simp]
theorem embeddingsMatrix_comp (u : κ → B) (e : ι → κ) :
    embeddingsMatrix A C (u ∘ e) = (embeddingsMatrix A C u).submatrix e _root_.id :=
  rfl

open Matrix in
/-- Reindexing a family along an equivalence does not change the Gram matrix `Aᴴ A` of its
embeddings matrix `A`. -/
theorem conjTranspose_mul_self_embeddingsMatrix_comp_equiv [StarRing C] [Fintype ι] [Fintype κ]
    (u : κ → B) (e : ι ≃ κ) :
    (embeddingsMatrix A C (u ∘ e))ᴴ * embeddingsMatrix A C (u ∘ e) =
      (embeddingsMatrix A C u)ᴴ * embeddingsMatrix A C u := by
  rw [embeddingsMatrix_comp, conjTranspose_submatrix, submatrix_mul_equiv, submatrix_id_id]

end Families

end Algebra

namespace Module.Basis

open Matrix

variable {ι κ : Type*}

/-- The matrix of the values `σ (y a)` of a family `y` under the `A`-algebra maps `σ : B →ₐ[A] C`
is the transpose of its coordinate matrix in a basis `b`, mapped to `C`, times the matrix of the
values `σ (b i)`. -/
theorem embeddingsMatrix_eq_transpose_mul [Fintype ι] {A B : Type*} (C : Type*) [CommRing A]
    [CommRing B] [Algebra A B] [CommRing C] [Algebra A C] (b : Basis ι A B) (y : κ → B) :
    Algebra.embeddingsMatrix A C y =
      ((b.toMatrix y).map (algebraMap A C))ᵀ * Algebra.embeddingsMatrix A C b := by
  ext a σ
  conv_lhs => rw [Algebra.embeddingsMatrix_apply, ← b.sum_repr (y a)]
  simp [Matrix.mul_apply, toMatrix_apply, Algebra.smul_def]

/-- The matrix `(η (b i))` of the values of the embeddings on a basis `b` of `B` has a right
inverse up to a nonzero scalar of the domain `C`. -/
theorem exists_ne_zero_sum_algHom_mul_eq_ite [Fintype ι] {A B C : Type*} [CommRing A]
    [CommRing B] [CommRing C] [Algebra A B] [Algebra A C] [IsDomain C]
    [DecidableEq (B →ₐ[A] C)] (b : Basis ι A B) :
    ∃ c : C, c ≠ 0 ∧ ∃ W : ι → (B →ₐ[A] C) → C,
      ∀ η' η, ∑ i, η' (b i) * W i η = if η' = η then c else 0 := by
  classical
  let E := B →ₐ[A] C
  have : Module.Free A B := .of_basis b
  have : Module.Finite A B := .of_basis b
  have : Fintype E := Fintype.ofFinite E
  let L := FractionRing C
  -- The rows of the matrix are linearly independent over `C` by Dedekind's independence of the
  -- embeddings, hence over the fraction field `L`.
  let Mx : Matrix E ι C := (Algebra.embeddingsMatrix A C b).transpose
  have hrowC : LinearIndependent C Mx.row := by
    convert (linearIndependent_algHom_toLinearMap A B C).map'
      (b.constr C).symm.toLinearMap (b.constr C).symm.ker using 1
    ext η i
    simp [Mx]
  have hrowL : LinearIndependent L (Mx.map (algebraMap C L)).row :=
    (linearIndependent_algebraMap_comp_iff (S := L) (v := Mx.row)).mpr hrowC
  -- So `Mx` has a right inverse over `L`; clearing its denominators gives the claim.
  obtain ⟨R, hR⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.mp hrowL.mulVec_surjective
  obtain ⟨⟨c, hc⟩, W, hW⟩ :=
    TauCeti.IsLocalization.exists_matrix_map_eq_smul (nonZeroDivisors C) R
  refine ⟨c, nonZeroDivisors.ne_zero hc, fun i η ↦ W i η, fun η' η ↦ ?_⟩
  apply IsFractionRing.injective C L
  have hRW : Mx.map (algebraMap C L) * W.map (algebraMap C L) = algebraMap C L c • 1 := by
    rw [hW, Matrix.mul_smul, hR, algebraMap_smul]
  have := congrFun (congrFun hRW η') η
  simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, Mx,
    Matrix.transpose_apply, Algebra.embeddingsMatrix_apply, smul_eq_mul] at this
  rw [map_sum]
  simpa [apply_ite] using this

section TraceDual

variable {K E ι : Type*} [Field K] [Field E] [Algebra K E] [FiniteDimensional K E]
  [Algebra.IsSeparable K E] [Fintype ι] [DecidableEq ι]

/-- The duality of embeddings `sum_apply_mul_apply_traceDual` into an algebraically closed field,
where the embeddings are as many as the basis vectors. -/
private theorem sum_apply_mul_apply_traceDual_of_isAlgClosed {C : Type*} [Field C]
    [IsAlgClosed C] [Algebra K C] [DecidableEq (E →ₐ[K] C)] (b : Basis ι K E) (σ τ : E →ₐ[K] C) :
    ∑ i, σ (b i) * τ (b.traceDual i) = if σ = τ then 1 else 0 := by
  have hcard : Fintype.card ι = Fintype.card (E →ₐ[K] C) := by
    rw [AlgHom.card, Module.finrank_eq_card_basis b]
  -- `M Nᵀ` is the trace matrix of `b` against its dual, which is the identity.
  have hMN : Algebra.embeddingsMatrix K C b * (Algebra.embeddingsMatrix K C b.traceDual)ᵀ = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.transpose_apply, Algebra.embeddingsMatrix_apply, ← map_mul,
      ← trace_eq_sum_embeddings, Basis.trace_mul_traceDual]
    split_ifs <;> simp
  have h := congrFun (congrFun
    ((Matrix.mul_eq_one_comm_of_equiv (Fintype.equivOfCardEq hcard)).1 hMN) τ) σ
  rw [Matrix.mul_apply, Matrix.one_apply] at h
  simp only [Matrix.transpose_apply, Algebra.embeddingsMatrix_apply] at h
  simp_rw [mul_comm (τ _)] at h
  simpa only [eq_comm (a := τ)] using h

/-- **Duality of embeddings** for a basis `b` of a finite separable extension and its trace dual:
for embeddings `σ`, `τ` into a field, `∑ i, σ (b i) * τ (b.traceDual i)` is `1` when `σ = τ` and
`0` otherwise. -/
theorem sum_apply_mul_apply_traceDual {C : Type*} [Field C] [Algebra K C]
    [DecidableEq (E →ₐ[K] C)] (b : Basis ι K E) (σ τ : E →ₐ[K] C) :
    ∑ i, σ (b i) * τ (b.traceDual i) = if σ = τ then 1 else 0 := by
  classical
  -- Compose with the embedding of `C` into its algebraic closure, which is injective.
  let ι' := IsScalarTower.toAlgHom K C (AlgebraicClosure C)
  have hinj : Function.Injective ι' := (algebraMap C (AlgebraicClosure C)).injective
  have hcomp : ι'.comp σ = ι'.comp τ ↔ σ = τ :=
    ⟨fun h ↦ AlgHom.ext fun x ↦ hinj (DFunLike.congr_fun h x), fun h ↦ h ▸ rfl⟩
  apply hinj
  have h := sum_apply_mul_apply_traceDual_of_isAlgClosed b (ι'.comp σ) (ι'.comp τ)
  simp only [AlgHom.comp_apply, ← map_mul, ← map_sum, hcomp] at h
  rw [h]
  split_ifs <;> simp

end TraceDual

section Conjugates

variable {K E ι : Type*} [Field K] [Field E] [Algebra K E] [FiniteDimensional K E]
  [Algebra.IsSeparable K E] [Finite ι]

/-- **Coordinates from conjugates.** For a basis `b` of a finite separable extension `E / K` and an
algebraically closed field `C`, the coordinate `b.repr y i`, mapped to `C`, is
`∑ σ, σ (b.traceDual i) * σ y` over the `K`-embeddings `σ : E → C`. -/
theorem algebraMap_repr_apply_eq_sum [DecidableEq ι] {C : Type*} [Field C] [Algebra K C]
    [IsAlgClosed C] (b : Basis ι K E) (y : E) (i : ι) :
    algebraMap K C (b.repr y i) = ∑ σ : E →ₐ[K] C, σ (b.traceDual i) * σ y := by
  -- `b` is the trace dual of `b.traceDual`, so `b.repr y i = Tr (y * b.traceDual i)`.
  conv_lhs => rw [← b.traceDual_traceDual, traceDual_repr_apply, Algebra.traceForm_apply,
    trace_eq_sum_embeddings]
  simp only [map_mul, mul_comm]

omit [Finite ι] in
/-- **Coordinates of a point whose conjugates lie in a subspace.** Let `b` be a basis of a finite
separable extension `E / K` and `V` a subspace of `C ^ I` over an algebraically closed field `C`.
If the conjugate `σ ∘ x` of a point `x : I → E` lies in `V` for every `K`-embedding `σ : E → C`,
then so does the vector of `i`-th coordinates of `x` in `b`, mapped to `C`. -/
theorem algebraMap_repr_mem_of_forall_algHom_mem {C I : Type*} [Field C] [Algebra K C]
    [IsAlgClosed C] (b : Basis ι K E) {V : Submodule C (I → C)} {x : I → E}
    (hx : ∀ σ : E →ₐ[K] C, (fun j ↦ σ (x j)) ∈ V) (i : ι) :
    (fun j ↦ algebraMap K C (b.repr (x j) i)) ∈ V := by
  classical
  have := Module.Finite.finite_basis b
  have h : (fun j ↦ algebraMap K C (b.repr (x j) i)) =
      ∑ σ : E →ₐ[K] C, σ (b.traceDual i) • fun j ↦ σ (x j) := by
    ext j
    simp only [algebraMap_repr_apply_eq_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [h]
  exact V.sum_mem fun σ _ ↦ V.smul_mem _ (hx σ)

end Conjugates

end Module.Basis

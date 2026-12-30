/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Module.Alternating.Topology
import Mathlib.LinearAlgebra.StdBasis
import TauCeti.Algebra.BigOperators.Finset.Pairs
import TauCeti.Data.Fin.VecNotation
import TauCeti.LinearAlgebra.Alternating.LinearDependent

/-!
# Basic lemmas for continuous alternating maps

This file collects general API lemmas for `ContinuousAlternatingMap` (and related maps on
`ContinuousMultilinearMap` and `ContinuousLinearMap`):

* **Pullback and postcomposition:** functoriality of `compContinuousLinearMap` and the identity
  law for `compContinuousAlternatingMap`, compatibility with `toContinuousMultilinearMap`,
  linearity of pullback (`ContinuousAlternatingMap.compContinuousLinearMapLinear`) and
  semilinearity of postcomposition (`ContinuousLinearMap.compContinuousAlternatingMapSemilinear`)
  over additional scalars acting on the codomain, decomposable forms `a z` as postcompositions,
  and evaluation of `pr₁^* ω₁ + pr₂^* ω₂` on a product.
* **Subsingleton and degree-one forms:** extensionality on constant families
  (`ContinuousAlternatingMap.ext_of_subsingleton`), vanishing criteria for `Fin 1` and
  `ofSubsingleton`.
* **Operations on `Matrix.vecCons` arguments:** swapping the first two vectors, linearity and
  oddness in the second argument, oddness in the first argument, and displacements along a shared
  vector.
* **Coordinate expansions of two-forms:** expanding a two-form in a basis (in the second argument,
  in both arguments, over ordered pairs `i < j`, in the standard basis of `ι → R`, and on `Fin 4`).
* **Linear dependence and alternatization:** vanishing on linearly dependent families
  (`ContinuousAlternatingMap.map_linearDependent`), agreement of `alternatizationL` with
  `alternatization`, and recovery of an alternating map by normalized alternatization
  (`ContinuousAlternatingMap.inv_factorial_smul_alternatization`).

## Main declarations

* `ContinuousAlternatingMap.toContinuousMultilinearMap_compContinuousLinearMap`: taking the
  underlying multilinear map commutes with pullback.
* `ContinuousAlternatingMap.compContinuousLinearMap_id`,
  `ContinuousAlternatingMap.compContinuousLinearMap_compContinuousLinearMap`: functoriality of
  pullback.
* `ContinuousAlternatingMap.compContinuousLinearMapLinear`: pullback as a linear map over any
  scalars acting on the codomain.
* `ContinuousAlternatingMap.compContinuousLinearMap_fst_add_snd_apply`: the two-form
  `pr₁^* ω₁ + pr₂^* ω₂` on a product evaluated on two vectors.
* `ContinuousAlternatingMap.ext_of_subsingleton`: two alternating maps of a subsingleton family
  of vectors agree when they agree on every constant family.
* `ContinuousAlternatingMap.eq_zero_iff_forall_apply_fin_one`: an alternating map of one vector
  vanishes exactly when it vanishes on every vector.
* `ContinuousAlternatingMap.ofSubsingleton_eq_zero_iff`: a linear map read as an alternating map
  of one vector vanishes exactly when the linear map does.
* `ContinuousAlternatingMap.apply_vecCons_vecCons_swap`,
  `ContinuousAlternatingMap.apply_vecCons_swap`: an alternating map changes sign when its first two
  vectors are exchanged.
* `ContinuousAlternatingMap.apply_vecCons_add_right`,
  `ContinuousAlternatingMap.apply_vecCons_smul_right`,
  `ContinuousAlternatingMap.apply_vecCons_neg_right`: an alternating map of two vectors is linear
  in the second vector.
* `ContinuousAlternatingMap.apply_vecCons_neg_left`: an alternating map is odd in its first vector.
* `ContinuousAlternatingMap.apply_vecCons_add_smul_add_smul`: an alternating map of two vectors
  displaced by multiples of a third vector.
* `ContinuousAlternatingMap.apply_vecCons_eq_sum_repr_right`,
  `ContinuousAlternatingMap.apply_vecCons_eq_sum_single_right`: a two-form in the coordinates of
  its second argument, in a basis and in the standard basis of `ι → R`.
* `ContinuousAlternatingMap.apply_vecCons_eq_sum_repr`,
  `ContinuousAlternatingMap.apply_vecCons_eq_sum_repr_lt`,
  `ContinuousAlternatingMap.apply_vecCons_eq_sum_repr_fin_four`: a two-form in the coordinates of
  a basis, its ordered-pair form `∑_{i < j} (uᵢ vⱼ - uⱼ vᵢ) ω(bᵢ, bⱼ)`, and its six-term form on a
  four-dimensional space.
* `ContinuousAlternatingMap.map_linearDependent`: an alternating map vanishes on linearly
  dependent families.
* `ContinuousAlternatingMap.map_piecewise_smul_smul`: scaling the vectors indexed by a finite set
  `u` by `s` and the others by `t` multiplies the value by `s ^ #u * t ^ #uᶜ`.
* `ContinuousAlternatingMap.inv_factorial_smul_alternatization`: when the arity factorial is
  nonzero in a division semiring acting on the codomain, dividing the alternatization of the
  underlying multilinear map by the arity factorial recovers an alternating map.
* `ContinuousAlternatingMap.smulRight_eq_compContinuousAlternatingMap`: the decomposable form
  `a z` is the postcomposition of the scalar form `a` with `t ↦ t • z`.
* `ContinuousMultilinearMap.alternatizationL_eq_alternatization`: the bundled alternatization is
  the pointwise one.
* `ContinuousLinearMap.id_compContinuousAlternatingMap`: postcomposing with the identity leaves a
  continuous alternating map unchanged.
* `ContinuousLinearMap.compContinuousAlternatingMapSemilinear`: postcomposition with a semilinear
  map as a semilinear map of alternating maps.
-/

public section

namespace ContinuousAlternatingMap

section Comp

variable {R M M' M'' F ι : Type*} [Semiring R]
  [AddCommMonoid M] [Module R M] [TopologicalSpace M]
  [AddCommMonoid M'] [Module R M'] [TopologicalSpace M']
  [AddCommMonoid M''] [Module R M''] [TopologicalSpace M'']
  [AddCommMonoid F] [Module R F] [TopologicalSpace F]

/-- Taking the underlying multilinear map commutes with continuous linear pullback. -/
@[simp]
theorem toContinuousMultilinearMap_compContinuousLinearMap
    (φ : M' [⋀^ι]→L[R] F) (f : M →L[R] M') :
    (φ.compContinuousLinearMap f).toContinuousMultilinearMap =
      φ.toContinuousMultilinearMap.compContinuousLinearMap (fun _ ↦ f) :=
  (rfl)

/-- Pulling a continuous alternating map back along the identity leaves it unchanged. -/
@[simp]
theorem compContinuousLinearMap_id (a : M [⋀^ι]→L[R] F) :
    a.compContinuousLinearMap (ContinuousLinearMap.id R M) = a := by
  ext v
  simp [compContinuousLinearMap_apply]

/-- Pulling a form back along `A` and then along `B` is pulling it back along `A.comp B`. -/
@[simp]
theorem compContinuousLinearMap_compContinuousLinearMap (a : M'' [⋀^ι]→L[R] F)
    (A : M →L[R] M'') (B : M' →L[R] M) :
    (a.compContinuousLinearMap A).compContinuousLinearMap B =
      a.compContinuousLinearMap (A.comp B) :=
  (rfl)

end Comp

section CompLinear

variable {A S M M' N ι : Type*} [Semiring A] [Semiring S]
  [AddCommMonoid M] [Module A M] [TopologicalSpace M]
  [AddCommMonoid M'] [Module A M'] [TopologicalSpace M']
  [AddCommMonoid N] [Module A N] [TopologicalSpace N] [ContinuousAdd N]
  [Module S N] [ContinuousConstSMul S N] [SMulCommClass A S N]

variable (S) in
/-- `ContinuousAlternatingMap.compContinuousLinearMap` as a linear map over any scalars acting on
the codomain. This generalizes Mathlib's `ContinuousAlternatingMap.compContinuousLinearMapₗ`,
which is linear over the base ring only. -/
def compContinuousLinearMapLinear (f : M →L[A] M') :
    (M' [⋀^ι]→L[A] N) →ₗ[S] M [⋀^ι]→L[A] N where
  toFun g := g.compContinuousLinearMap f
  map_add' g g' := by ext; simp
  map_smul' c g := by ext; simp

@[simp]
theorem compContinuousLinearMapLinear_apply (f : M →L[A] M') (g : M' [⋀^ι]→L[A] N) :
    compContinuousLinearMapLinear S f g = g.compContinuousLinearMap f :=
  (rfl)

end CompLinear

section Prod

variable {R V W N : Type*} [Semiring R]
  [AddCommMonoid V] [Module R V] [TopologicalSpace V]
  [AddCommMonoid W] [Module R W] [TopologicalSpace W]
  [AddCommMonoid N] [Module R N] [TopologicalSpace N] [ContinuousAdd N]

/-- The two-form `pr₁^* ω₁ + pr₂^* ω₂` on `V × W` pairs `p` with `q` to
`ω₁(p.1, q.1) + ω₂(p.2, q.2)`. -/
theorem compContinuousLinearMap_fst_add_snd_apply (ω₁ : V [⋀^Fin 2]→L[R] N)
    (ω₂ : W [⋀^Fin 2]→L[R] N) (p q : V × W) :
    (ω₁.compContinuousLinearMap (ContinuousLinearMap.fst R V W) +
        ω₂.compContinuousLinearMap (ContinuousLinearMap.snd R V W)) ![p, q] =
      ω₁ ![p.1, q.1] + ω₂ ![p.2, q.2] := by
  simp [Matrix.comp_vec2]

end Prod

section Subsingleton

variable {R M N : Type*} [Semiring R]
  [AddCommMonoid M] [Module R M] [TopologicalSpace M]
  [AddCommMonoid N] [Module R N] [TopologicalSpace N]

/-- Two continuous alternating maps of a subsingleton family of vectors are equal when they agree
on every constant family `fun _ ↦ v`. -/
theorem ext_of_subsingleton {ι : Type*} [Subsingleton ι]
    {f g : M [⋀^ι]→L[R] N} (h : ∀ v, f (fun _ ↦ v) = g (fun _ ↦ v)) : f = g := by
  ext w
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i⟩⟩
  · rw [Subsingleton.elim w fun _ ↦ 0]
    exact h 0
  · rw [show w = fun _ ↦ w i from funext fun j ↦ by rw [Subsingleton.elim j i]]
    exact h (w i)

/-- A continuous alternating map of one vector vanishes exactly when it vanishes on every
vector. -/
theorem eq_zero_iff_forall_apply_fin_one (α : M [⋀^Fin 1]→L[R] N) :
    α = 0 ↔ ∀ v, α ![v] = 0 :=
  ⟨fun h v ↦ by simp [h], fun h ↦ ext_of_subsingleton fun v ↦ by
    simpa [Matrix.vec_single_eq_const] using h v⟩

/-- A continuous linear map read as an alternating map of a single vector vanishes exactly when
the linear map does. -/
@[simp]
theorem ofSubsingleton_eq_zero_iff {ι : Type*} [Subsingleton ι] (i : ι)
    {f : M →L[R] N} : ofSubsingleton R M N i f = 0 ↔ f = 0 := by
  refine ⟨fun h ↦ ContinuousLinearMap.ext fun v ↦ ?_, fun h ↦ ?_⟩
  · simpa using congr($h fun _ ↦ v)
  · ext
    simp [h]

end Subsingleton

section VecCons

variable {R M N : Type*} [Semiring R]
  [AddCommMonoid M] [Module R M] [TopologicalSpace M]
  [AddCommMonoid N] [Module R N] [TopologicalSpace N]

/-- A continuous alternating map changes sign when its first two vectors are exchanged. -/
theorem apply_vecCons_vecCons_swap {N : Type*} [AddCommGroup N] [Module R N] [TopologicalSpace N]
    {n : ℕ} (f : M [⋀^Fin (n + 2)]→L[R] N) (v w : M) (u : Fin n → M) :
    f (Matrix.vecCons w (Matrix.vecCons v u)) = -f (Matrix.vecCons v (Matrix.vecCons w u)) := by
  simpa using f.map_swap (Matrix.vecCons v (Matrix.vecCons w u)) (i := 0) (j := 1)
    Fin.zero_ne_one

/-- A continuous alternating map of two vectors changes sign when they are exchanged. -/
theorem apply_vecCons_swap {N : Type*} [AddCommGroup N] [Module R N] [TopologicalSpace N]
    (f : M [⋀^Fin 2]→L[R] N) (v w : M) : f ![w, v] = -f ![v, w] :=
  f.apply_vecCons_vecCons_swap v w ![]

/-- A continuous alternating map of two vectors is additive in the second vector. -/
theorem apply_vecCons_add_right (f : M [⋀^Fin 2]→L[R] N) (u v v' : M) :
    f ![u, v + v'] = f ![u, v] + f ![u, v'] := by
  simpa using f.map_update_add ![u, v] 1 v v'

/-- A continuous alternating map of two vectors is homogeneous in the second vector. -/
theorem apply_vecCons_smul_right (f : M [⋀^Fin 2]→L[R] N) (r : R) (u v : M) :
    f ![u, r • v] = r • f ![u, v] := by
  simpa using f.map_update_smul ![u, v] 1 r v

/-- A continuous alternating map of two vectors is odd in the second vector. -/
theorem apply_vecCons_neg_right {M N : Type*}
    [AddCommGroup M] [Module R M] [TopologicalSpace M]
    [AddCommGroup N] [Module R N] [TopologicalSpace N]
    (f : M [⋀^Fin 2]→L[R] N) (u v : M) : f ![u, -v] = -f ![u, v] := by
  simpa using f.toAlternatingMap.map_update_neg ![u, v] 1 v

/-- A continuous alternating map is odd in its first vector. -/
theorem apply_vecCons_neg_left {M N : Type*}
    [AddCommGroup M] [Module R M] [TopologicalSpace M]
    [AddCommGroup N] [Module R N] [TopologicalSpace N] {n : ℕ}
    (f : M [⋀^Fin (n + 1)]→L[R] N) (u : M) (v : Fin n → M) :
    f (Matrix.vecCons (-u) v) = -f (Matrix.vecCons u v) := by
  simpa [Matrix.vecCons] using f.toAlternatingMap.map_update_neg (Matrix.vecCons u v) 0 u

/-- A continuous alternating map of two vectors displaced along `v` is
`f(u + a v, u' + b v) = f(u, u') + b f(u, v) + a f(v, u')`, since `f(v, v) = 0`. -/
theorem apply_vecCons_add_smul_add_smul (f : M [⋀^Fin 2]→L[R] N) (v u u' : M) (a b : R) :
    f ![u + a • v, u' + b • v] = f ![u, u'] + b • f ![u, v] + a • f ![v, u'] := by
  have hvv : f ![v, v] = 0 := f.map_eq_zero_of_eq ![v, v] (i := 0) (j := 1) rfl Fin.zero_ne_one
  simp only [vecCons_add, vecCons_smul, f.apply_vecCons_add_right, f.apply_vecCons_smul_right, hvv,
    smul_zero, add_zero]
  abel

end VecCons

section Coordinates

variable {R M N : Type*} [Semiring R] [AddCommMonoid M] [Module R M] [TopologicalSpace M]
  [AddCommMonoid N] [Module R N] [TopologicalSpace N]

/-- **A two-form in the coordinates of its second argument.** In the coordinates of a basis `b`, a
two-form `ω` is `ω(u, v) = ∑ⱼ vⱼ ω(u, bⱼ)`. -/
theorem apply_vecCons_eq_sum_repr_right {ι : Type*} [Fintype ι] (b : Module.Basis ι R M)
    (ω : M [⋀^Fin 2]→L[R] N) (u v : M) :
    ω ![u, v] = ∑ j, b.repr v j • ω ![u, b j] := by
  -- `ω(u, ·)` is linear (`MultilinearMap.toLinearMap`), so expand `v` in `b`.
  simpa [b.sum_repr] using
    _root_.map_sum (ω.toMultilinearMap.toLinearMap ![u, v] 1) (fun j ↦ b.repr v j • b j)
      Finset.univ

/-- **A two-form on `ι → R` in the coordinates of its second argument.** In the standard basis
`eⱼ = Pi.single j 1`, a two-form `ω` is `ω(u, v) = ∑ⱼ vⱼ ω(u, eⱼ)`. -/
theorem apply_vecCons_eq_sum_single_right {ι : Type*} [Fintype ι] [DecidableEq ι]
    [TopologicalSpace R] (ω : (ι → R) [⋀^Fin 2]→L[R] N) (u v : ι → R) :
    ω ![u, v] = ∑ j, v j • ω ![u, Pi.single j 1] := by
  simpa using apply_vecCons_eq_sum_repr_right (Pi.basisFun R ι) ω u v

/-- **A two-form in coordinates.** In the coordinates of a basis `b`, a two-form `ω` is
`ω(u, v) = ∑ᵢ ∑ⱼ uᵢ vⱼ ω(bᵢ, bⱼ)`. -/
theorem apply_vecCons_eq_sum_repr {ι : Type*} [Fintype ι] (b : Module.Basis ι R M)
    (ω : M [⋀^Fin 2]→L[R] N) (u v : M) :
    ω ![u, v] = ∑ i, ∑ j, (b.repr u i * b.repr v j) • ω ![b i, b j] := by
  -- `ω(·, v)` is linear (`MultilinearMap.toLinearMap`), so expand `u` in `b`; then expand the
  -- second argument with `apply_vecCons_eq_sum_repr_right`.
  have hu : ω ![u, v] = ∑ i, b.repr u i • ω ![b i, v] := by
    simpa [b.sum_repr] using
      _root_.map_sum (ω.toMultilinearMap.toLinearMap ![u, v] 0) (fun i ↦ b.repr u i • b i)
        Finset.univ
  rw [hu]
  simp only [apply_vecCons_eq_sum_repr_right b ω _ v, Finset.smul_sum, smul_smul]

end Coordinates

section OrderedCoordinates

variable {R M N : Type*} [Ring R] [AddCommMonoid M] [Module R M] [TopologicalSpace M]
  [AddCommMonoid N] [Module R N] [TopologicalSpace N]

/-- **A two-form in ordered basis coordinates.** In the coordinates of a basis `b` indexed by a
finite linear order, a two-form `ω` is
`ω(u, v) = ∑_{i < j} (uᵢ vⱼ - uⱼ vᵢ) ω(bᵢ, bⱼ)`. -/
theorem apply_vecCons_eq_sum_repr_lt {ι : Type*} [Fintype ι] [LinearOrder ι]
    (b : Module.Basis ι R M) (ω : M [⋀^Fin 2]→L[R] N) (u v : M) :
    ω ![u, v] =
      ∑ i, ∑ j with i < j,
        (b.repr u i * b.repr v j - b.repr u j * b.repr v i) • ω ![b i, b j] := by
  let : AddCommGroup N := Module.addCommMonoidToAddCommGroup R
  have hzero (i : ι) : ω ![b i, b i] = 0 :=
    ω.map_eq_zero_of_eq ![b i, b i] (i := 0) (j := 1) rfl Fin.zero_ne_one
  -- Expand in the basis, fold the diagonal-vanishing double sum onto pairs `i < j`, and combine
  -- each `(i, j)` term with its swapped `(j, i)` term by antisymmetry.
  set c : ι → ι → N := fun i j ↦ (b.repr u i * b.repr v j) • ω ![b i, b j]
  rw [apply_vecCons_eq_sum_repr b, ← Fintype.sum_prod_type' c,
    TauCeti.sum_univ_prod_eq_sum_lt_add_swap _ fun i ↦ by simp [c, hzero],
    Finset.sum_filter, Fintype.sum_prod_type]
  simp only [Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs
  · simp only [Prod.fst_swap, Prod.snd_swap, c, ω.apply_vecCons_swap (b i) (b j), smul_neg,
      ← sub_eq_add_neg, sub_smul]
  · rfl

/-- **A two-form on a four-dimensional space in coordinates.** In the coordinates of a basis `b`
indexed by `Fin 4`, a two-form `ω` is `ω(u, v) = ∑_{i < j} (uᵢ vⱼ - uⱼ vᵢ) ω(bᵢ, bⱼ)`. -/
theorem apply_vecCons_eq_sum_repr_fin_four (b : Module.Basis (Fin 4) R M)
    (ω : M [⋀^Fin 2]→L[R] N) (u v : M) :
    ω ![u, v] =
      (b.repr u 0 * b.repr v 1 - b.repr u 1 * b.repr v 0) • ω ![b 0, b 1] +
      (b.repr u 0 * b.repr v 2 - b.repr u 2 * b.repr v 0) • ω ![b 0, b 2] +
      (b.repr u 0 * b.repr v 3 - b.repr u 3 * b.repr v 0) • ω ![b 0, b 3] +
      (b.repr u 1 * b.repr v 2 - b.repr u 2 * b.repr v 1) • ω ![b 1, b 2] +
      (b.repr u 1 * b.repr v 3 - b.repr u 3 * b.repr v 1) • ω ![b 1, b 3] +
      (b.repr u 2 * b.repr v 3 - b.repr u 3 * b.repr v 2) • ω ![b 2, b 3] := by
  rw [apply_vecCons_eq_sum_repr_lt b]
  simp [Fin.sum_univ_four, Finset.sum_filter, add_assoc]

end OrderedCoordinates

/-- A continuous alternating map vanishes on a linearly dependent family. -/
theorem map_linearDependent {R M N ι : Type*} [Ring R] [IsCancelMulZero R] [AddCommMonoid M]
    [Module R M] [TopologicalSpace M] [AddCommMonoid N] [Module R N] [TopologicalSpace N]
    [Module.IsTorsionFree R N] (f : M [⋀^ι]→L[R] N) (v : ι → M) (h : ¬LinearIndependent R v) :
    f v = 0 := by
  let : AddCommGroup N := Module.addCommMonoidToAddCommGroup R
  exact f.toAlternatingMap.map_linearDependent_of_smul_left_injective
    (fun _ ↦ smul_left_injective R) h

/-- Scaling the vectors indexed by `u` by `s` and the other vectors by `t` multiplies the value of a
continuous alternating map by `s ^ #u * t ^ #uᶜ`. -/
theorem map_piecewise_smul_smul {R M N ι : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
    [TopologicalSpace M] [AddCommMonoid N] [Module R N] [TopologicalSpace N] [Fintype ι]
    [DecidableEq ι] (f : M [⋀^ι]→L[R] N) (s t : R) (u : Finset ι) (v w : ι → M) :
    f (u.piecewise (fun i ↦ s • v i) fun i ↦ t • w i) =
      (s ^ u.card * t ^ uᶜ.card) • f (u.piecewise v w) := by
  have h := f.map_smul_univ (u.piecewise (fun _ ↦ s) fun _ ↦ t) (u.piecewise v w)
  rw [Finset.prod_piecewise] at h
  simp only [Finset.univ_inter, ← Finset.compl_eq_univ_sdiff, Finset.prod_const] at h
  rw [← h]
  congr 1 with i
  by_cases hi : i ∈ u <;> simp [hi]

/-- Normalized alternatization recovers an alternating map when the arity factorial
is nonzero in a division semiring `𝕜` acting on the codomain. -/
@[simp]
theorem inv_factorial_smul_alternatization
    {R 𝕜 E F ι : Type*} [Semiring R] [DivisionSemiring 𝕜]
    [AddCommMonoid E] [Module R E] [TopologicalSpace E]
    [AddCommGroup F] [Module R F] [TopologicalSpace F] [IsTopologicalAddGroup F]
    [Module 𝕜 F] [ContinuousConstSMul 𝕜 F] [SMulCommClass R 𝕜 F]
    [Fintype ι] [DecidableEq ι] [NeZero ((Fintype.card ι).factorial : 𝕜)]
    (φ : E [⋀^ι]→L[R] F) :
    ((Fintype.card ι).factorial : 𝕜)⁻¹ •
      ContinuousMultilinearMap.alternatization φ.toContinuousMultilinearMap = φ := by
  rw [ContinuousAlternatingMap.alternatization_toContinuousMultilinearMap,
    ← Nat.cast_smul_eq_nsmul 𝕜,
    inv_smul_smul₀ (NeZero.ne ((Fintype.card ι).factorial : 𝕜))]

section SmulRight

variable {R M N ι : Type*} [CommSemiring R] [TopologicalSpace R]
  [AddCommMonoid M] [Module R M] [TopologicalSpace M]
  [AddCommMonoid N] [Module R N] [TopologicalSpace N] [ContinuousSMul R N]

/-- The decomposable form `a z`, with `a` scalar-valued, is the image of `a` under the continuous
linear map `t ↦ t • z` of the coefficients. -/
theorem smulRight_eq_compContinuousAlternatingMap (a : M [⋀^ι]→L[R] R) (z : N) :
    a.smulRight z = ((ContinuousLinearMap.id R R).smulRight z).compContinuousAlternatingMap a := by
  ext v
  simp

end SmulRight

end ContinuousAlternatingMap

namespace ContinuousMultilinearMap

/-- The bundled alternatization `alternatizationL` agrees with the pointwise alternatization
`alternatization` of a continuous multilinear map. -/
@[simp]
theorem alternatizationL_eq_alternatization
    {𝕜 E F ι : Type*} [NormedField 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
    [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] [IsTopologicalAddGroup F]
    [ContinuousConstSMul 𝕜 F] [Fintype ι] [DecidableEq ι]
    (f : ContinuousMultilinearMap 𝕜 (fun _ : ι ↦ E) F) :
    alternatizationL f = alternatization f := by
  ext v
  rw [alternatizationL_apply, alternatization_apply_apply]

end ContinuousMultilinearMap

namespace ContinuousLinearMap

/-- Postcomposing a continuous alternating map with the identity leaves it unchanged. -/
@[simp]
theorem id_compContinuousAlternatingMap
    {R E F ι : Type*} [Semiring R]
    [AddCommMonoid E] [Module R E] [TopologicalSpace E]
    [AddCommMonoid F] [Module R F] [TopologicalSpace F]
    (f : E [⋀^ι]→L[R] F) :
    (ContinuousLinearMap.id R F).compContinuousAlternatingMap f = f := by
  ext; simp

section CompSemilinear

variable {A S S₂ M N N' ι : Type*} [Semiring A] [Semiring S] [Semiring S₂]
  [AddCommMonoid M] [Module A M] [TopologicalSpace M]
  [AddCommMonoid N] [Module A N] [TopologicalSpace N] [ContinuousAdd N]
  [Module S N] [ContinuousConstSMul S N] [SMulCommClass A S N]
  [AddCommMonoid N'] [Module A N'] [TopologicalSpace N'] [ContinuousAdd N']
  [Module S₂ N'] [ContinuousConstSMul S₂ N'] [SMulCommClass A S₂ N']

/-- Postcomposition with a continuous linear map `L` that is `σ`-semilinear for additional
scalar actions on its domain and codomain, as a `σ`-semilinear map of alternating maps. -/
def compContinuousAlternatingMapSemilinear {σ : S →+* S₂} (L : N →L[A] N')
    (hL : ∀ (c : S) x, L (c • x) = σ c • L x) :
    (M [⋀^ι]→L[A] N) →ₛₗ[σ] M [⋀^ι]→L[A] N' where
  toFun ω := L.compContinuousAlternatingMap ω
  map_add' ω ω' := by ext; simp
  map_smul' c ω := by ext; simp [hL]

@[simp]
theorem compContinuousAlternatingMapSemilinear_apply {σ : S →+* S₂} (L : N →L[A] N')
    (hL : ∀ (c : S) x, L (c • x) = σ c • L x) (ω : M [⋀^ι]→L[A] N) :
    compContinuousAlternatingMapSemilinear L hL ω = L.compContinuousAlternatingMap ω :=
  (rfl)

end CompSemilinear

end ContinuousLinearMap

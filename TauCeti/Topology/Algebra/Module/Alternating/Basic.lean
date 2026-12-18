/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Module.Alternating.Topology
import Mathlib.LinearAlgebra.StdBasis
import TauCeti.Data.Fin.VecNotation

/-!
# Alternating pullbacks and postcompositions

The underlying continuous multilinear map of an alternating pullback is the
multilinear pullback. This identity allows consumers to move between the two APIs
without unfolding their implementations.

Postcomposing a continuous alternating map with the identity continuous linear map
leaves it unchanged.

The two-form `pr₁^* ω₁ + pr₂^* ω₂` on `V × W` pairs `p` with `q` to `ω₁(p.1, q.1) + ω₂(p.2, q.2)`.

Pullback along a continuous linear map is linear, and postcomposition with a continuous linear
map that is semilinear for an additional scalar action is semilinear, over any scalars acting on
the codomain compatibly with the base ring. For instance, complex-valued real alternating forms
form a complex vector space, and these operations are complex-linear or conjugate-linear.

## Main declarations

* `ContinuousAlternatingMap.compContinuousLinearMapLinear`: pullback as a linear map over the
  scalars of the codomain.
* `ContinuousLinearMap.compContinuousAlternatingMapSemilinear`: postcomposition with a semilinear
  map as a semilinear map of alternating maps.
* `ContinuousAlternatingMap.eq_zero_iff_forall_apply_fin_one`: an alternating map of one vector
  vanishes exactly when it vanishes on every vector.
* `ContinuousAlternatingMap.ext_of_subsingleton`: two alternating maps of a subsingleton family
  of vectors agree when they agree on every constant family.
* `ContinuousAlternatingMap.ofSubsingleton_eq_zero_iff`: a linear map read as an alternating map
  of one vector vanishes exactly when the linear map does.
* `ContinuousAlternatingMap.apply_vecCons_vecCons_swap`,
  `ContinuousAlternatingMap.apply_vecCons_swap`: an alternating map changes sign when its first two
  vectors are exchanged.
* `ContinuousAlternatingMap.apply_vecCons_add_right`,
  `ContinuousAlternatingMap.apply_vecCons_smul_right` and
  `ContinuousAlternatingMap.apply_vecCons_neg_right`: an alternating map of two vectors is linear in
  the second vector.
* `ContinuousAlternatingMap.apply_vecCons_neg_left`: it is odd in the first vector.
* `ContinuousAlternatingMap.apply_vecCons_add_smul_add_smul`: an alternating map of two vectors
  displaced by multiples of a third vector.
* `ContinuousAlternatingMap.apply_vecCons_eq_sum_repr`,
  `ContinuousAlternatingMap.apply_vecCons_eq_sum_repr_fin_four`: a two-form in the coordinates of
  a basis, and its six-term form on a four-dimensional space.
* `ContinuousAlternatingMap.apply_vecCons_eq_sum_repr_right`,
  `ContinuousAlternatingMap.apply_vecCons_eq_sum_single_right`: a two-form in the coordinates of
  its second argument, in a basis and in the standard basis of `ι → R`.
* `ContinuousAlternatingMap.compContinuousLinearMap_compContinuousLinearMap`: pulling back along
  `A` and then along `B` is pulling back along `A.comp B`.
* `ContinuousAlternatingMap.compContinuousLinearMap_fst_add_snd_apply`: the two-form
  `pr₁^* ω₁ + pr₂^* ω₂` on a product evaluated on two vectors.
* `ContinuousAlternatingMap.map_linearDependent`: an alternating map vanishes on linearly
  dependent families.
* `ContinuousAlternatingMap.inv_factorial_smul_alternatization`: when the arity factorial is
  nonzero in the scalar semifield, dividing the alternatization of the underlying multilinear
  map by the arity factorial recovers an alternating map.
* `ContinuousMultilinearMap.alternatizationL_eq_alternatization`: the bundled alternatization is
  the pointwise one.
-/

public section

namespace ContinuousAlternatingMap

/-- Taking the underlying multilinear map commutes with continuous linear pullback. -/
@[simp] theorem toContinuousMultilinearMap_compContinuousLinearMap
    {R E F G ι : Type*} [Semiring R]
    [AddCommMonoid E] [Module R E] [TopologicalSpace E]
    [AddCommMonoid F] [Module R F] [TopologicalSpace F]
    [AddCommMonoid G] [Module R G] [TopologicalSpace G]
    (φ : F [⋀^ι]→L[R] G) (f : E →L[R] F) :
    (φ.compContinuousLinearMap f).toContinuousMultilinearMap =
      φ.toContinuousMultilinearMap.compContinuousLinearMap (fun _ ↦ f) := (rfl)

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

/-- A continuous alternating map of one vector vanishes exactly when it vanishes on every
vector. -/
theorem eq_zero_iff_forall_apply_fin_one {R M N : Type*} [Semiring R]
    [AddCommMonoid M] [Module R M] [TopologicalSpace M]
    [AddCommMonoid N] [Module R N] [TopologicalSpace N]
    (α : M [⋀^Fin 1]→L[R] N) : α = 0 ↔ ∀ v, α ![v] = 0 := by
  refine ⟨fun h v ↦ by simp [h], fun h ↦ ?_⟩
  ext w
  obtain ⟨v, rfl⟩ : ∃ v, w = ![v] := ⟨w 0, funext fun i ↦ by rw [Fin.fin_one_eq_zero i]; rfl⟩
  exact h v

/-- Two continuous alternating maps of a subsingleton family of vectors are equal when they agree
on every constant family `fun _ ↦ v`. -/
theorem ext_of_subsingleton {R M N ι : Type*} [Semiring R]
    [AddCommMonoid M] [Module R M] [TopologicalSpace M]
    [AddCommMonoid N] [Module R N] [TopologicalSpace N] [Subsingleton ι]
    {f g : M [⋀^ι]→L[R] N} (h : ∀ v, f (fun _ ↦ v) = g (fun _ ↦ v)) : f = g := by
  ext w
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i⟩⟩
  · rw [Subsingleton.elim w fun _ ↦ 0]
    exact h 0
  · rw [show w = fun _ ↦ w i from funext fun j ↦ by rw [Subsingleton.elim j i]]
    exact h (w i)

/-- A continuous linear map read as an alternating map of a single vector vanishes exactly when
the linear map does. -/
@[simp]
theorem ofSubsingleton_eq_zero_iff {R M N ι : Type*} [Semiring R]
    [AddCommMonoid M] [Module R M] [TopologicalSpace M]
    [AddCommMonoid N] [Module R N] [TopologicalSpace N] [Subsingleton ι] (i : ι)
    {f : M →L[R] N} : ofSubsingleton R M N i f = 0 ↔ f = 0 := by
  refine ⟨fun h ↦ ContinuousLinearMap.ext fun v ↦ ?_, fun h ↦ ?_⟩
  · simpa using congr($h fun _ ↦ v)
  · ext
    simp [h]

/-- A continuous alternating map changes sign when its first two vectors are exchanged. -/
theorem apply_vecCons_vecCons_swap {R M N : Type*} [Semiring R]
    [AddCommMonoid M] [Module R M] [TopologicalSpace M]
    [AddCommGroup N] [Module R N] [TopologicalSpace N] {n : ℕ}
    (f : M [⋀^Fin (n + 2)]→L[R] N) (v w : M) (u : Fin n → M) :
    f (Matrix.vecCons w (Matrix.vecCons v u)) = -f (Matrix.vecCons v (Matrix.vecCons w u)) := by
  simpa using f.map_swap (Matrix.vecCons v (Matrix.vecCons w u)) (i := 0) (j := 1)
    Fin.zero_ne_one

/-- A continuous alternating map of two vectors changes sign when they are exchanged. -/
theorem apply_vecCons_swap {R M N : Type*} [Semiring R]
    [AddCommMonoid M] [Module R M] [TopologicalSpace M]
    [AddCommGroup N] [Module R N] [TopologicalSpace N]
    (f : M [⋀^Fin 2]→L[R] N) (v w : M) : f ![w, v] = -f ![v, w] :=
  f.apply_vecCons_vecCons_swap v w ![]

/-- A continuous alternating map of two vectors is additive in the second vector. -/
theorem apply_vecCons_add_right {R M N : Type*} [Semiring R]
    [AddCommMonoid M] [Module R M] [TopologicalSpace M]
    [AddCommMonoid N] [Module R N] [TopologicalSpace N]
    (f : M [⋀^Fin 2]→L[R] N) (u v v' : M) : f ![u, v + v'] = f ![u, v] + f ![u, v'] := by
  simpa using f.toContinuousMultilinearMap.toMultilinearMap.snoc_add ![u] v v'

/-- A continuous alternating map of two vectors is homogeneous in the second vector. -/
theorem apply_vecCons_smul_right {R M N : Type*} [Semiring R]
    [AddCommMonoid M] [Module R M] [TopologicalSpace M]
    [AddCommMonoid N] [Module R N] [TopologicalSpace N]
    (f : M [⋀^Fin 2]→L[R] N) (r : R) (u v : M) : f ![u, r • v] = r • f ![u, v] := by
  simpa using f.toContinuousMultilinearMap.toMultilinearMap.snoc_smul ![u] r v

/-- A continuous alternating map of two vectors is odd in the second vector. -/
theorem apply_vecCons_neg_right {R M N : Type*} [Semiring R]
    [AddCommGroup M] [Module R M] [TopologicalSpace M]
    [AddCommGroup N] [Module R N] [TopologicalSpace N]
    (f : M [⋀^Fin 2]→L[R] N) (u v : M) : f ![u, -v] = -f ![u, v] := by
  have h := f.apply_vecCons_add_right u (-v) v
  have h0 : f ![u, 0] = 0 := by simpa using f.apply_vecCons_smul_right (0 : R) u v
  rw [neg_add_cancel, h0] at h
  exact eq_neg_of_add_eq_zero_left h.symm

/-- A continuous alternating map of two vectors is odd in the first vector. -/
theorem apply_vecCons_neg_left {R M N : Type*} [Semiring R]
    [AddCommGroup M] [Module R M] [TopologicalSpace M]
    [AddCommGroup N] [Module R N] [TopologicalSpace N]
    (f : M [⋀^Fin 2]→L[R] N) (u v : M) : f ![-u, v] = -f ![u, v] := by
  rw [f.apply_vecCons_swap v (-u), f.apply_vecCons_neg_right, f.apply_vecCons_swap u v, neg_neg]

/-- A continuous alternating map of two vectors displaced along `v` is
`f(u + a v, u' + b v) = f(u, u') + b f(u, v) + a f(v, u')`, since `f(v, v) = 0`. -/
theorem apply_vecCons_add_smul_add_smul {R M N : Type*} [Semiring R]
    [AddCommMonoid M] [Module R M] [TopologicalSpace M]
    [AddCommMonoid N] [Module R N] [TopologicalSpace N]
    (f : M [⋀^Fin 2]→L[R] N) (v u u' : M) (a b : R) :
    f ![u + a • v, u' + b • v] = f ![u, u'] + b • f ![u, v] + a • f ![v, u'] := by
  have hvv : f ![v, v] = 0 := f.map_eq_zero_of_eq ![v, v] (i := 0) (j := 1) rfl Fin.zero_ne_one
  simp only [vecCons_add, vecCons_smul, f.apply_vecCons_add_right, f.apply_vecCons_smul_right, hvv,
    smul_zero, add_zero]
  abel

section Coordinates

variable {R M N : Type*} [Semiring R] [AddCommMonoid M] [Module R M] [TopologicalSpace M]
  [AddCommMonoid N] [Module R N] [TopologicalSpace N]

/-- **A two-form in the coordinates of its second argument.** In the coordinates of a basis `b`, a
two-form `ω` is `ω(u, v) = ∑ⱼ vⱼ ω(u, bⱼ)`. -/
theorem apply_vecCons_eq_sum_repr_right {ι : Type*} [Fintype ι] (b : Module.Basis ι R M)
    (ω : M [⋀^Fin 2]→L[R] N) (u v : M) :
    ω ![u, v] = ∑ j, b.repr v j • ω ![u, b j] := by
  -- `ω(u, ·)` is linear (`MultilinearMap.toLinearMap`), so expand `v` in `b`.
  have h (x : M) : Function.update ![u, v] 1 x = ![u, x] := by
    ext k; fin_cases k <;> simp
  simpa [b.sum_repr, h] using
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
    have h (x : M) : Function.update ![u, v] 0 x = ![x, v] := by
      ext k; fin_cases k <;> simp
    simpa [b.sum_repr, h] using
      _root_.map_sum (ω.toMultilinearMap.toLinearMap ![u, v] 0) (fun i ↦ b.repr u i • b i)
        Finset.univ
  rw [hu]
  simp only [apply_vecCons_eq_sum_repr_right b ω _ v, Finset.smul_sum, smul_smul]

end Coordinates

section FinFour

variable {R M N : Type*} [Ring R] [AddCommMonoid M] [Module R M] [TopologicalSpace M]
  [AddCommGroup N] [Module R N] [TopologicalSpace N]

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
  have hzero : ∀ i, ω ![b i, b i] = 0 := fun i ↦
    ω.map_eq_zero_of_eq ![b i, b i] (i := 0) (j := 1) rfl Fin.zero_ne_one
  rw [apply_vecCons_eq_sum_repr b]
  simp only [Fin.sum_univ_four, hzero, smul_zero, apply_vecCons_swap ω (b 0) (b 1),
    apply_vecCons_swap ω (b 0) (b 2), apply_vecCons_swap ω (b 0) (b 3),
    apply_vecCons_swap ω (b 1) (b 2), apply_vecCons_swap ω (b 1) (b 3),
    apply_vecCons_swap ω (b 2) (b 3), smul_neg, sub_smul]
  abel

end FinFour

section CompComp

variable {R M M' M'' F ι : Type*} [Semiring R]
  [AddCommMonoid M] [Module R M] [TopologicalSpace M]
  [AddCommMonoid M'] [Module R M'] [TopologicalSpace M']
  [AddCommMonoid M''] [Module R M''] [TopologicalSpace M'']
  [AddCommMonoid F] [Module R F] [TopologicalSpace F]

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
  rfl

end CompComp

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

/-- A continuous alternating map vanishes on a linearly dependent family. -/
theorem map_linearDependent {R M N ι : Type*} [Ring R] [IsDomain R] [AddCommGroup M]
    [Module R M] [TopologicalSpace M] [AddCommGroup N] [Module R N] [TopologicalSpace N]
    [Module.IsTorsionFree R N] (f : M [⋀^ι]→L[R] N) (v : ι → M) (h : ¬LinearIndependent R v) :
    f v = 0 := by
  rw [← coe_toAlternatingMap]
  exact f.toAlternatingMap.map_linearDependent v h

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

namespace ContinuousAlternatingMap

/-- Normalized alternatization recovers an alternating map when the arity factorial
is nonzero in the scalar semifield `𝕜`. -/
@[simp]
theorem inv_factorial_smul_alternatization
    {𝕜 E F ι : Type*} [Semifield 𝕜] [AddCommMonoid E] [Module 𝕜 E] [TopologicalSpace E]
    [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] [IsTopologicalAddGroup F]
    [ContinuousConstSMul 𝕜 F] [Fintype ι] [DecidableEq ι]
    [NeZero ((Fintype.card ι).factorial : 𝕜)] (φ : E [⋀^ι]→L[𝕜] F) :
    ((Fintype.card ι).factorial : 𝕜)⁻¹ •
      ContinuousMultilinearMap.alternatization φ.toContinuousMultilinearMap = φ := by
  rw [ContinuousAlternatingMap.alternatization_toContinuousMultilinearMap,
    ← Nat.cast_smul_eq_nsmul 𝕜,
    inv_smul_smul₀ (NeZero.ne ((Fintype.card ι).factorial : 𝕜))]

end ContinuousAlternatingMap

namespace ContinuousLinearMap

/-- Postcomposing a continuous alternating map with the identity leaves it unchanged. -/
@[simp] theorem id_compContinuousAlternatingMap
    {R E F ι : Type*} [Semiring R]
    [AddCommMonoid E] [Module R E] [TopologicalSpace E]
    [AddCommMonoid F] [Module R F] [TopologicalSpace F]
    (f : E [⋀^ι]→L[R] F) :
    (ContinuousLinearMap.id R F).compContinuousAlternatingMap f = f := by
  ext; simp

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

end ContinuousLinearMap

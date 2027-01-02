/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
public import Mathlib.Topology.Algebra.Module.Spaces.ContinuousLinearMap
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Algebra.Star.Module
public import Mathlib.Topology.Algebra.Star
public import Mathlib.LinearAlgebra.Multilinear.Basic
-- Supplies importers with the finiteness instances on spaces of linear and multilinear maps.
public import Mathlib.LinearAlgebra.Multilinear.FiniteDimensional
public import Mathlib.Topology.Algebra.Module.Alternating.Basic
public import Mathlib.Analysis.Normed.Module.Seminorm.Basic
public import Mathlib.Topology.Algebra.Ring.Ideal
public import Mathlib.Topology.Algebra.ContinuousAffineMap
public import Mathlib.Topology.Algebra.Module.Star
public import TauCeti.LinearAlgebra.Basis.Semilinear
-- Private: used only inside proofs.
import Mathlib.LinearAlgebra.Dual.Lemmas
import TauCeti.Topology.Algebra.Module.Multilinear.ModuleTopology
import TauCeti.LinearAlgebra.LinearMap.PseudoInverse
import TauCeti.LinearAlgebra.Matrix.Nonsingular.Inverse
import TauCeti.LinearAlgebra.Multilinear.Span
import TauCeti.LinearAlgebra.Quotient.Lift
import TauCeti.RingTheory.Noetherian.LinearMap
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.FiniteDimensional

/-!
# Finite-dimensional topological vector spaces

Unless stated otherwise, the scalar field `𝕜` is a complete nontrivially normed field, and
"finite-dimensional space" means a finite-dimensional Hausdorff topological vector space over it.
Completeness matters: the field `ℚ(√2)` with the topology of `ℝ` is a finite-dimensional Hausdorff
topological vector space over `ℚ` with a discontinuous linear functional. The results that need
less are:

* any semiring or commutative semiring of scalars, possibly without a topology:
  `ContinuousLinearMap.comp_eq_one_comm`, `ContinuousLinearMap.comp_eq_sum_coord` and the Noetherian
  modules of continuous linear, multilinear and alternating maps;
* any normed field: `LinearMap.continuous_of_strongDual` and `LinearMap.compCoeStrongDual`;
* any nontrivially normed field: `LinearMap.continuous_of_finrank_eq_one` and
  `ContinuousLinearMap.continuousLinearEquivOfRankOne`.

## Linear maps

A star operation on a finite-dimensional space that is compatible with a continuous star of the
scalar field is continuous (`FiniteDimensional.continuousStar`).

The linear-map conversion API preserves composition and recovers a continuous linear map after
forgetting continuity. `LinearMap.toContinuousLinearMap_coe` only needs finite dimension on the
source. `LinearMap.toContinuousLinearMap_comp` needs finite dimension on the source and
intermediate space; the target may be any topological vector space.
`Module.End.toContinuousLinearMap_apply` identifies the values of an endomorphism and its
continuous version.

When the continuous dual of a topological vector space over a normed field is finite-dimensional, a
linear map `T` on the algebraic dual is read as the continuous linear map
`LinearMap.compCoeStrongDual T` on the continuous dual (`LinearMap.compCoeStrongDual_apply`), since
every linear map out of the continuous dual is continuous (`LinearMap.continuous_of_strongDual`).
The scalar field need not be complete here.

A linear map out of a Hausdorff line is continuous even when the scalar field is not complete
(`LinearMap.continuous_of_finrank_eq_one`), so a nonzero continuous linear map from a line to a
Hausdorff line is an equivalence (`ContinuousLinearMap.continuousLinearEquivOfRankOne`).

Over a complete field, every linear functional on a finite-dimensional space is continuous, so the
continuous dual `E →L[𝕜] 𝕜` has the same dimension as `E`: `ContinuousLinearMap.dual_finrank_eq`.
For a basis `b` of the continuous dual, `Module.Basis.predualVector` represents coordinate `i`
as evaluation at a primal vector (`Module.Basis.apply_predualVector`). Every vector `v` is the
combination `∑ᵢ bᵢ(v) • b.predualVector i` of these vectors
(`Module.Basis.sum_apply_smul_predualVector`).

Over a complete field, a continuous linear map into a finite-dimensional space, from a space of the
same `finrank`, is invertible as soon as it is injective
(`ContinuousLinearMap.isInvertible_iff_injective_of_finrank_eq`), and similarly for surjectivity
when the domain is finite-dimensional
(`ContinuousLinearMap.isInvertible_iff_surjective_of_finrank_eq`).

Continuous `R`-linear maps from a finite `R`-module into a module that is Noetherian over a second
ring `S`, acting continuously and commuting with `R`, form a Noetherian (hence finite) `S`-module,
for instance finite-dimensional over `ℂ` for real-linear maps into a complex space
(`ContinuousLinearMap.isNoetherian_of_smulCommClass`). This is the continuous form of
`TauCeti.isNoetherian_linearMap_of_finite`, from which it follows. No topology on the scalars and no
relation between `R` and `S` is needed.

## Multilinear maps, alternating maps and seminorms

A multilinear map `f : MultilinearMap (RingHom.id 𝕜) M N` on finitely many finite-dimensional
spaces over a complete field is continuous when addition and scalar multiplication are continuous in
the codomain: `MultilinearMap.continuous_of_finiteDimensional`. The codomain need only be an
additive commutative monoid. No norm is required on the domain modules or codomain, and no bound on
the map is assumed.

This is the multilinear companion of `LinearMap.continuous_of_finiteDimensional`. Mathlib's
`MultilinearMap.continuous_of_bound` asks for an explicit bound, which is exactly what one does
not have when the multilinear map arrives from algebra — a tensor or symmetric-power
construction, say — rather than from analysis. In particular alternating maps on such a space, in
any number of arguments, are the same as continuous alternating maps:
`AlternatingMap.toContinuousAlternatingMap` is the alternating companion of
`LinearMap.toContinuousLinearMap`.

Over any semiring `R`, the continuous multilinear maps from finitely many finite modules, and the
continuous alternating maps in any number of arguments from a finite module, into a module that is
Noetherian over a ring `S` commuting with `R` form Noetherian `S`-modules
(`ContinuousMultilinearMap.instIsNoetherian`, `ContinuousAlternatingMap.instIsNoetherian`), hence
finite ones (`ContinuousMultilinearMap.instModuleFinite`,
`ContinuousAlternatingMap.instModuleFinite`, the multilinear and alternating companions of Mathlib's
`ContinuousLinearMap.instModuleFinite`). Over a field this says that spaces of continuous
multilinear maps between finite-dimensional spaces are finite-dimensional.

Every seminorm on a finite-dimensional space over a complete field is continuous:
`Seminorm.continuous_of_finiteDimensional`. This is how a norm defined by algebra, such as the
spectral norm of a finite field extension, is compared with a topology given in advance.

## Coordinates and rank-one maps

Over a complete field, the inverse of the continuous coordinate equivalence `Module.Basis.equivFunL`
of a finite basis `v` sends a coordinate vector `x` to the linear combination `∑ i, x i • v i`:
`Module.Basis.equivFunL_symm_apply`, the continuous counterpart of
`Module.Basis.equivFun_symm_apply`. If the field also has a continuous star, the conjugation of the
coordinates `Module.Basis.coordConj` in a finite basis is continuous: `Module.Basis.coordConjL`.
The matrix of a continuous endomorphism in a finite basis `b` is a continuous linear map
`ContinuousLinearMap.toMatrixCLM b : (E →L[𝕜] E) →L[𝕜] Matrix ι ι 𝕜`, whose determinant is the
determinant of the endomorphism (`ContinuousLinearMap.det_toMatrixCLM`), and which commutes with
composition and total inverses (`ContinuousLinearMap.toMatrixCLM_comp`,
`ContinuousLinearMap.toMatrixCLM_inverse`).

On a finite free module over a stably finite semiring, a right inverse of a continuous endomorphism
is a left inverse: `ContinuousLinearMap.comp_eq_one_comm`, the continuous companion of
`LinearMap.comp_eq_id_comm`. Over a commutative semiring, a composition `S ∘ T` of continuous linear
maps expands in the products `b l ∘ a k` of finite bases `b` and `a` of the spaces of continuous
linear maps containing `S` and `T`, with the products of their coordinates as coefficients:
`ContinuousLinearMap.comp_eq_sum_coord`.

Over a complete field, every continuous linear map `L : E →L[𝕜] G` out of a finite-dimensional space
is the finite sum of the rank-one maps `eᵏ ⊗ L(eₖ)`, `w ↦ eᵏ(w) L(eₖ)`
(`ContinuousLinearMap.smulRight`), over a basis `(eₖ)` of `E` with coordinate functionals `(eᵏ)`
(`Module.Basis.sum_coord_smulRight`). So a linear map out of `E →L[𝕜] G` is determined by its values
on the rank-one maps `ξ ⊗ v` (`LinearMap.ext_smulRight`), and a linear map out of
`E →L[𝕜] E' →L[𝕜] G` by its values on the rank-one maps `ξ ⊗ η ⊗ v`
(`LinearMap.ext_smulRight_smulRight`). A continuous functional `ξ` is `∑ₖ ξ(eₖ) eᵏ`
(`Module.Basis.sum_apply_smul_coord_toContinuousLinearMap`). Likewise a continuous multilinear map
`A : F₁ × ⋯ × Fₘ → G` is the sum of the rank-one maps
`e^{k₁} ⊗ ⋯ ⊗ e^{kₘ} ⊗ A(e_{k₁}, …, e_{kₘ})` (`ContinuousMultilinearMap.sum_smulRight_apply_basis`),
so a linear map out of these multilinear maps is determined by its values on the rank-one maps
`ξ₁ ⊗ ⋯ ⊗ ξₘ ⊗ v`, built with `ContinuousMultilinearMap.mkPiRing`
(`LinearMap.ext_mkPiRing_compContinuousLinearMap`).

## Dense subspaces, finite-rank maps and affine maps

The scalar field is complete and nontrivially normed throughout this section.

A closed subspace `S` of finite codimension has a topological complement inside every dense
subspace `D`: `Submodule.exists_le_isTopCompl_of_dense`. Consequently `S ⊔ D` is the whole space
(`Submodule.sup_eq_top_of_dense`) and `S ⊓ D` is dense in `S`
(`Submodule.closure_inf_eq_of_dense`). For instance, an ideal of finite codimension in a Banach
algebra all of whose ideals are closed is generated by its intersection with a dense subalgebra.

A linear map with dense range out of a finite-dimensional vector space, which needs no topology,
into a Hausdorff topological vector space is surjective: `LinearMap.surjective_of_denseRange`. For
an algebra map `f : A → B` with dense range into a `K`-algebra with continuous addition and
`K`-scalar multiplication, this makes `A ⧸ f⁻¹(J) → B ⧸ J` bijective for a two-sided ideal `J`
whenever `B ⧸ J` is Hausdorff and `A ⧸ f⁻¹(J)` is finite over `K`:
`Ideal.quotientMapₐ_bijective_of_denseRange`. A dense-range linear map into a finite-dimensional
space sends spanning sets to spanning sets over the larger field, even when it is only linear over
the smaller ring: `DenseRange.span_image_eq_top`.

A linear map `Λ` vanishing on the kernel of a continuous finite-rank linear map `J` with Hausdorff
range is continuous: `LinearMap.continuous_of_ker_le_ker`. No topological assumption on the domain
is needed.

When every linear relation between vectors `f i` of a finite-dimensional space also holds between
vectors `T i` of a topological vector space, some continuous linear map sends each `f i` to `T i`:
`TauCeti.exists_forall_apply_eq_of_ker_linearCombination_le`.

An injective continuous affine map between topological affine spaces whose domain direction space
is finite-dimensional and whose codomain is Hausdorff is a closed embedding, hence proper:
`ContinuousAffineMap.isClosedEmbedding_of_injective`, the affine companion of Mathlib's
`LinearMap.isClosedEmbedding_of_injective`.

Every action by `𝕜`-linear maps on a finite-dimensional space is by continuous maps:
`FiniteDimensional.continuousConstSMul`. This is not an instance, since the field cannot be inferred
from the action. It is one for the action of the linear automorphisms themselves, where the type
`E ≃ₗ[𝕜] E` names the field (`LinearEquiv.continuousConstSMul`), and so, through
`SetLike.continuousConstSMul`, for any of their subgroups.
-/

public section

/-- A star operation compatible with a finite-dimensional Hausdorff topological vector space over
a complete nontrivially normed field with a continuous star is continuous. -/
theorem FiniteDimensional.continuousStar (𝕜 E : Type*) [NontriviallyNormedField 𝕜]
    [CompleteSpace 𝕜] [Star 𝕜] [ContinuousStar 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E] [T2Space E]
    [FiniteDimensional 𝕜 E] [StarAddMonoid E] [StarModule 𝕜 E] : ContinuousStar E := by
  let b := Module.finBasis 𝕜 E
  refine ⟨?_⟩
  have hstar : (star : E → E) = fun x ↦ ∑ i, star (b.equivFun x i) • star (b i) := by
    ext x
    calc star x = star (∑ i, b.equivFun x i • b i) := by rw [b.sum_equivFun]
      _ = ∑ i, star (b.equivFun x i) • star (b i) := by rw [star_sum]; simp_rw [star_smul]
  rw [hstar]
  exact continuous_finsetSum _ fun i _ ↦
    (continuous_star.comp ((continuous_apply i).comp (continuous_equivFun_basis b))).smul
      continuous_const

namespace LinearMap

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  [AddCommGroup E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [Module 𝕜 E] [ContinuousSMul 𝕜 E] [T2Space E] [FiniteDimensional 𝕜 E]
  [AddCommGroup F] [TopologicalSpace F] [IsTopologicalAddGroup F]
  [Module 𝕜 F] [ContinuousSMul 𝕜 F]

/-- Passing a continuous linear map to a linear map and back returns the original map. -/
@[simp]
theorem toContinuousLinearMap_coe (T : E →L[𝕜] F) :
    (T : E →ₗ[𝕜] F).toContinuousLinearMap = T :=
  ContinuousLinearMap.ext fun _ ↦ rfl

variable [T2Space F] [FiniteDimensional 𝕜 F]
  {G : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
  [Module 𝕜 G] [ContinuousSMul 𝕜 G]

/-- Passing a composition of linear maps to continuous linear maps preserves composition. -/
@[simp]
theorem toContinuousLinearMap_comp (g : F →ₗ[𝕜] G) (f : E →ₗ[𝕜] F) :
    (g ∘ₗ f).toContinuousLinearMap =
      g.toContinuousLinearMap ∘L f.toContinuousLinearMap :=
  ContinuousLinearMap.ext fun _ ↦ rfl

end LinearMap

/-- A linear map out of a Hausdorff line is continuous. Unlike for
`LinearMap.continuous_of_finiteDimensional`, the scalar field need not be complete. -/
theorem LinearMap.continuous_of_finrank_eq_one {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [AddCommGroup E] [TopologicalSpace E] [IsTopologicalAddGroup E] [Module 𝕜 E]
    [ContinuousSMul 𝕜 E] [T2Space E] [AddCommMonoid F] [TopologicalSpace F] [Module 𝕜 F]
    [ContinuousSMul 𝕜 F] (hE : Module.finrank 𝕜 E = 1) (f : E →ₗ[𝕜] F) : Continuous f := by
  let b := Module.basisUnique Unit hE
  -- The coordinate is continuous because its kernel is a point.
  have hker : ker (b.coord ()) = ⊥ :=
    ker_eq_bot'.2 fun x hx ↦ b.ext_elem fun _ ↦ by simpa using hx
  have hb : Continuous (b.coord ()) := (b.coord ()).continuous_of_isClosed_ker <| by
    rw [hker]
    exact isClosed_singleton
  have hf : ⇑f = fun x ↦ b.coord () x • f (b ()) := by
    ext x
    rw [← map_smul]
    simpa using congrArg f (b.sum_repr x).symm
  rw [hf]
  exact hb.smul continuous_const

namespace LinearMap

variable {𝕜 F V : Type*} [NormedField 𝕜]
  [AddCommGroup F] [TopologicalSpace F] [Module 𝕜 F] [ContinuousSMul 𝕜 F]
  [FiniteDimensional 𝕜 (StrongDual 𝕜 F)]
  [AddCommMonoid V] [TopologicalSpace V] [ContinuousAdd V]
  [Module 𝕜 V] [ContinuousSMul 𝕜 V]

/-- A linear map out of a finite-dimensional continuous dual is continuous. The scalar field need
not be complete: every linear functional on the continuous dual is evaluation at a vector. -/
theorem continuous_of_strongDual (T : StrongDual 𝕜 F →ₗ[𝕜] V) : Continuous T := by
  let b := Module.finBasis 𝕜 (StrongDual 𝕜 F)
  have hB : Function.Surjective (topDualPairing 𝕜 F).flip :=
    flip_surjective_iff₁.2 topDualPairing_injective
  choose v hv using fun i ↦ hB (b.coord i)
  have hT : ⇑T = fun ν ↦ ∑ i, ν (v i) • T (b i) := by
    ext ν
    have hν (i) : ν (v i) = b.repr ν i := by
      simpa only [flip_apply, topDualPairing_apply, Module.Basis.coord_apply] using
        LinearMap.congr_fun (hv i) ν
    simp only [hν, ← map_smul, ← map_sum, b.sum_repr]
  rw [hT]
  exact continuous_finsetSum _ fun i _ ↦
    (continuous_eval_const (v i)).smul continuous_const

/-- A linear map `T : F* → V` on the algebraic dual of a space `F` with finite-dimensional
continuous dual, read as a continuous linear map on the continuous dual `StrongDual 𝕜 F`: the
composite of `T` with the inclusion of the continuous dual into the algebraic one. -/
noncomputable def compCoeStrongDual (T : Module.Dual 𝕜 F →ₗ[𝕜] V) : StrongDual 𝕜 F →L[𝕜] V :=
  ⟨T ∘ₗ ContinuousLinearMap.coeLM 𝕜, continuous_of_strongDual _⟩

@[simp]
theorem compCoeStrongDual_apply (T : Module.Dual 𝕜 F →ₗ[𝕜] V) (ν : StrongDual 𝕜 F) :
    T.compCoeStrongDual ν = T ν :=
  (rfl)

end LinearMap

namespace ContinuousLinearMap

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  [AddCommGroup E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [Module 𝕜 E] [ContinuousSMul 𝕜 E] [T2Space E]

/-- The continuous dual `E →L[𝕜] 𝕜` of a finite-dimensional Hausdorff topological vector space `E`
over a complete nontrivially normed field has the same dimension as `E`. -/
theorem dual_finrank_eq [FiniteDimensional 𝕜 E] :
    Module.finrank 𝕜 (E →L[𝕜] 𝕜) = Module.finrank 𝕜 E := by
  rw [← LinearEquiv.finrank_eq
    (LinearMap.toContinuousLinearMap : (E →ₗ[𝕜] 𝕜) ≃ₗ[𝕜] E →L[𝕜] 𝕜)]
  exact Subspace.dual_finrank_eq

/-- The matrix in a finite basis `b` of a continuous endomorphism of a Hausdorff topological vector
space over a complete nontrivially normed field, as a continuous linear map. -/
noncomputable def toMatrixCLM {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι 𝕜 E) : (E →L[𝕜] E) →L[𝕜] Matrix ι ι 𝕜 :=
  have := b.finiteDimensional_of_finite
  LinearMap.toContinuousLinearMap
    ((LinearMap.toMatrix b b).toLinearMap.comp (ContinuousLinearMap.coeLM 𝕜))

/-- `toMatrixCLM b` evaluates to `LinearMap.toMatrix b b`. -/
@[simp]
theorem toMatrixCLM_apply {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι 𝕜 E)
    (f : E →L[𝕜] E) : toMatrixCLM b f = LinearMap.toMatrix b b (f : E →ₗ[𝕜] E) :=
  (rfl)

/-- The determinant of the matrix of `f` in any basis is the determinant of `f`. -/
theorem det_toMatrixCLM {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι 𝕜 E)
    (f : E →L[𝕜] E) : (toMatrixCLM b f).det = LinearMap.det (f : E →ₗ[𝕜] E) :=
  LinearMap.det_toMatrix b _

/-- Matrix coordinates preserve composition. -/
theorem toMatrixCLM_comp {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι 𝕜 E) (A B : E →L[𝕜] E) :
    toMatrixCLM b (A.comp B) = toMatrixCLM b A * toMatrixCLM b B := by
  simp only [toMatrixCLM_apply, toLinearMap_comp, LinearMap.toMatrix_comp b b b]

/-- Matrix coordinates commute with the total inverse, including at singular operators. -/
theorem toMatrixCLM_inverse {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι 𝕜 E) (A : E →L[𝕜] E) :
    toMatrixCLM b A.inverse = (toMatrixCLM b A)⁻¹ := by
  have := b.finiteDimensional_of_finite
  simp only [toMatrixCLM_apply, toLinearMap_inverse, LinearMap.toMatrix_ringInverse]

/-- Matrix coordinates of composition with a total inverse. -/
theorem toMatrixCLM_comp_inverse {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι 𝕜 E) (A B : E →L[𝕜] E) :
    toMatrixCLM b (A.comp B.inverse) = toMatrixCLM b A * (toMatrixCLM b B)⁻¹ := by
  rw [toMatrixCLM_comp, toMatrixCLM_inverse]

end ContinuousLinearMap

namespace Module.Basis

variable {𝕜 F ι : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  [AddCommGroup F] [TopologicalSpace F] [IsTopologicalAddGroup F]
  [Module 𝕜 F] [ContinuousSMul 𝕜 F] [T2Space F] [FiniteDimensional 𝕜 F]

/-- The primal vector representing coordinate `i` of a basis of continuous linear functionals on a
finite-dimensional Hausdorff topological vector space over a complete nontrivially normed field. It
is obtained by applying the inverse double-dual evaluation map to that coordinate. -/
noncomputable def predualVector (b : Basis ι 𝕜 (F →L[𝕜] 𝕜)) (i : ι) : F :=
  (Module.evalEquiv 𝕜 F).symm
    ((b.coord i).comp LinearMap.toContinuousLinearMap.toLinearMap)

/-- Evaluating a continuous functional at the primal coordinate vector gives its basis
coordinate. -/
@[simp]
theorem apply_predualVector (b : Basis ι 𝕜 (F →L[𝕜] 𝕜)) (i : ι) (ℓ : F →L[𝕜] 𝕜) :
    ℓ (b.predualVector i) = b.repr ℓ i := by
  simpa only [predualVector, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearMap.toContinuousLinearMap_coe, Basis.coord_apply, ContinuousLinearMap.coe_coe] using
    Module.apply_evalEquiv_symm_apply 𝕜 F ℓ.toLinearMap
      ((b.coord i).comp LinearMap.toContinuousLinearMap.toLinearMap)

/-- **Reconstruction from a basis of the continuous dual.** A vector of a finite-dimensional
Hausdorff topological vector space over a complete nontrivially normed field is the combination of
the primal coordinate vectors with the values at it of the basis functionals. -/
theorem sum_apply_smul_predualVector [Fintype ι] (b : Basis ι 𝕜 (F →L[𝕜] 𝕜)) (v : F) :
    ∑ i, b i v • b.predualVector i = v := by
  classical
  let w := (b.map LinearMap.toContinuousLinearMap.symm).dualBasis.map (Module.evalEquiv 𝕜 F).symm
  have hw (i : ι) : w i = b.predualVector i := by
    simp only [w, predualVector, Basis.map_apply]
    congr 1
    ext f
    simp
  have hrepr (i : ι) : w.repr v i = b i v := by
    simp [w]
  simpa only [hrepr, hw] using w.sum_repr v

end Module.Basis

namespace ContinuousLinearMap

variable {R M : Type*} [Semiring R] [IsStablyFiniteRing R] [AddCommMonoid M] [Module R M]
  [TopologicalSpace M] [Module.Free R M] [Module.Finite R M]

/-- On a finite free module over a stably finite semiring, such as a finite-dimensional vector
space, continuous endomorphisms are inverse to each other on one side if and only if they are
inverse to each other on the other side. -/
theorem comp_eq_one_comm {f g : M →L[R] M} : f ∘L g = 1 ↔ g ∘L f = 1 := by
  simp only [← coe_inj, one_def, coe_id]
  exact LinearMap.comp_eq_id_comm R M

end ContinuousLinearMap

namespace ContinuousLinearMap

variable {𝕜 U G : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  [AddCommGroup U] [TopologicalSpace U] [IsTopologicalAddGroup U]
  [Module 𝕜 U] [ContinuousSMul 𝕜 U]
  [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
  [Module 𝕜 G] [ContinuousSMul 𝕜 G] [T2Space G] [FiniteDimensional 𝕜 G]

/-- Over a complete nontrivially normed field, a continuous linear map into a finite-dimensional
Hausdorff topological vector space, from a topological vector space of the same `finrank`, is
invertible exactly when it is injective. The domain need not be assumed finite-dimensional or
Hausdorff: an injective continuous linear map embeds it into the codomain. -/
theorem isInvertible_iff_injective_of_finrank_eq {A : U →L[𝕜] G}
    (hdim : Module.finrank 𝕜 U = Module.finrank 𝕜 G) : A.IsInvertible ↔ Function.Injective A := by
  refine ⟨IsInvertible.injective, fun hinj ↦ ?_⟩
  have : T2Space U := .of_injective_continuous hinj A.continuous
  have := FiniteDimensional.of_injective (A : U →ₗ[𝕜] G) hinj
  exact ⟨((A : U →ₗ[𝕜] G).linearEquivOfInjective hinj hdim).toContinuousLinearEquiv, by ext; simp⟩

/-- Over a complete nontrivially normed field, a continuous linear map from a finite-dimensional
topological vector space into a finite-dimensional Hausdorff topological vector space of the same
`finrank` is invertible exactly when it is surjective. -/
theorem isInvertible_iff_surjective_of_finrank_eq [FiniteDimensional 𝕜 U] {A : U →L[𝕜] G}
    (hdim : Module.finrank 𝕜 U = Module.finrank 𝕜 G) :
    A.IsInvertible ↔ Function.Surjective A :=
  (isInvertible_iff_injective_of_finrank_eq hdim).trans
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := (A : U →ₗ[𝕜] G)) hdim)

/-- A nonzero continuous linear map between lines over a nontrivially normed field, with Hausdorff
codomain, is an equivalence. Neither completeness of the field nor a Hausdorff domain is needed. -/
noncomputable def continuousLinearEquivOfRankOne {𝕜 X Y : Type*} [NontriviallyNormedField 𝕜]
    [TopologicalSpace X] [TopologicalSpace Y] [AddCommGroup X] [AddCommGroup Y]
    [Module 𝕜 X] [Module 𝕜 Y] [IsTopologicalAddGroup Y] [ContinuousSMul 𝕜 X]
    [ContinuousSMul 𝕜 Y] [T2Space Y] (f : X →L[𝕜] Y)
    (hX : Module.finrank 𝕜 X = 1) (hY : Module.finrank 𝕜 Y = 1) (hf : f ≠ 0) :
    X ≃L[𝕜] Y :=
  have := Module.finite_of_finrank_eq_succ hX
  have := Module.finite_of_finrank_eq_succ hY
  have hn : f.toLinearMap ≠ 0 := fun h ↦ hf (coe_injective h)
  have hs := surjective_of_ne_zero_of_finrank_eq_one hY hn
  have hi := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (hX.trans hY.symm)).mpr hs
  let e := LinearEquiv.ofBijective f.toLinearMap ⟨hi, hs⟩
  { e with
    continuous_toFun := f.continuous
    continuous_invFun := e.symm.toLinearMap.continuous_of_finrank_eq_one hY }

/-- The rank-one equivalence coerces to the original continuous linear map. -/
@[simp]
theorem coe_continuousLinearEquivOfRankOne {𝕜 X Y : Type*} [NontriviallyNormedField 𝕜]
    [TopologicalSpace X] [TopologicalSpace Y] [AddCommGroup X] [AddCommGroup Y]
    [Module 𝕜 X] [Module 𝕜 Y] [IsTopologicalAddGroup Y] [ContinuousSMul 𝕜 X]
    [ContinuousSMul 𝕜 Y] [T2Space Y] (f : X →L[𝕜] Y)
    (hX : Module.finrank 𝕜 X = 1) (hY : Module.finrank 𝕜 Y = 1) (hf : f ≠ 0) :
    (f.continuousLinearEquivOfRankOne hX hY hf : X →L[𝕜] Y) = f :=
  ContinuousLinearMap.ext fun _ ↦ rfl

/-- The rank-one equivalence acts by the original continuous linear map. -/
@[simp]
theorem continuousLinearEquivOfRankOne_apply {𝕜 X Y : Type*} [NontriviallyNormedField 𝕜]
    [TopologicalSpace X] [TopologicalSpace Y] [AddCommGroup X] [AddCommGroup Y]
    [Module 𝕜 X] [Module 𝕜 Y] [IsTopologicalAddGroup Y] [ContinuousSMul 𝕜 X]
    [ContinuousSMul 𝕜 Y] [T2Space Y] (f : X →L[𝕜] Y)
    (hX : Module.finrank 𝕜 X = 1) (hY : Module.finrank 𝕜 Y = 1) (hf : f ≠ 0) (x : X) :
    f.continuousLinearEquivOfRankOne hX hY hf x = f x :=
  (rfl)

omit [FiniteDimensional 𝕜 G] in
/-- **Completing a surjection to an isomorphism.** Over a complete nontrivially normed field, a
surjective continuous linear map `A : U → G` from a finite-dimensional Hausdorff topological vector
space to a Hausdorff topological vector space extends, for every finite-dimensional Hausdorff `F`
with `dim F + dim G = dim U`, to an invertible map `(c, A) : U → F × G`. -/
theorem exists_isInvertible_prod_of_surjective {F : Type*} [AddCommGroup F] [TopologicalSpace F]
    [IsTopologicalAddGroup F] [Module 𝕜 F] [ContinuousSMul 𝕜 F] [T2Space F] [FiniteDimensional 𝕜 F]
    [T2Space U] [FiniteDimensional 𝕜 U] {A : U →L[𝕜] G} (hA : Function.Surjective A)
    (hdim : Module.finrank 𝕜 F + Module.finrank 𝕜 G = Module.finrank 𝕜 U) :
    ∃ c : U →L[𝕜] F, (c.prod A).IsInvertible := by
  have := FiniteDimensional.of_surjective (A : U →ₗ[𝕜] G) hA
  -- By rank–nullity the kernel `K` of `A` has the dimension of `F`.
  have h := LinearMap.finrank_range_add_finrank_ker (A : U →ₗ[𝕜] G)
  rw [LinearMap.range_eq_top_of_surjective _ hA, finrank_top] at h
  set K := LinearMap.ker (A : U →ₗ[𝕜] G)
  have hK : Module.finrank 𝕜 K = Module.finrank 𝕜 F := by omega
  -- A projection of `U` onto the kernel, followed by an isomorphism of the kernel with `F`.
  obtain ⟨π, hπ⟩ := LinearMap.exists_leftInverse_of_injective K.subtype K.ker_subtype
  set e : K ≃ₗ[𝕜] F := LinearEquiv.ofFinrankEq K F hK
  refine ⟨LinearMap.toContinuousLinearMap (e.toLinearMap ∘ₗ π),
    (isInvertible_iff_injective_of_finrank_eq (by rw [Module.finrank_prod, hdim])).2 ?_⟩
  rw [injective_iff_map_eq_zero]
  intro z hz
  rw [prod_apply, Prod.mk_eq_zero] at hz
  -- `z` lies in the kernel of `A`, on which the projection is the identity.
  have hzK : z ∈ K := LinearMap.mem_ker.2 hz.2
  have hπz : π z = ⟨z, hzK⟩ := by simpa using LinearMap.congr_fun hπ ⟨z, hzK⟩
  have h0 : e (π z) = 0 := by simpa using hz.1
  rw [hπz, LinearEquiv.map_eq_zero_iff] at h0
  exact congrArg Subtype.val h0

end ContinuousLinearMap

namespace ContinuousLinearMap

variable {R S E F : Type*} [Semiring R] [Ring S]
  [AddCommMonoid E] [TopologicalSpace E] [Module R E] [Module.Finite R E]
  [AddCommGroup F] [TopologicalSpace F] [ContinuousAdd F] [Module R F] [Module S F]
  [SMulCommClass R S F] [ContinuousConstSMul S F] [IsNoetherian S F]

/-- Continuous `R`-linear maps from a finite `R`-module into a module that is Noetherian over a
second ring `S`, acting continuously and commuting with `R`, form a Noetherian (hence finite)
`S`-module. For instance real-linear maps into a finite-dimensional complex space form a
finite-dimensional complex space. The two scalar rings need not be related. The maps embed in
the space of all `R`-linear maps, which is Noetherian by
`TauCeti.isNoetherian_linearMap_of_finite`. -/
theorem isNoetherian_of_smulCommClass : IsNoetherian S (E →L[R] F) :=
  isNoetherian_of_injective (coeLM S : (E →L[R] F) →ₗ[S] E →ₗ[R] F) coe_injective

end ContinuousLinearMap

namespace Module.End

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]

/-- An endomorphism of a finite-dimensional normed space over a complete nontrivially normed field
and its continuous version have the same values. -/
@[simp]
theorem toContinuousLinearMap_apply (f : E →ₗ[𝕜] E) (v : E) :
    toContinuousLinearMap E f v = f v :=
  rfl

end Module.End

/-- Every action by `𝕜`-linear maps on a finite-dimensional Hausdorff topological vector space over
a complete nontrivially normed field `𝕜` is by continuous maps. -/
theorem FiniteDimensional.continuousConstSMul (𝕜 G E : Type*) [NontriviallyNormedField 𝕜]
    [CompleteSpace 𝕜] [AddCommGroup E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [Module 𝕜 E] [ContinuousSMul 𝕜 E] [T2Space E] [FiniteDimensional 𝕜 E] [DistribSMul G E]
    [SMulCommClass G 𝕜 E] : ContinuousConstSMul G E :=
  ⟨fun g ↦ (DistribSMul.toLinearMap 𝕜 E g).continuous_of_finiteDimensional⟩

/-- The linear automorphisms of a finite-dimensional Hausdorff topological vector space over a
complete nontrivially normed field act by continuous maps. -/
instance LinearEquiv.continuousConstSMul {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [CompleteSpace 𝕜] [AddCommGroup E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [Module 𝕜 E] [ContinuousSMul 𝕜 E] [T2Space E] [FiniteDimensional 𝕜 E] :
    ContinuousConstSMul (E ≃ₗ[𝕜] E) E :=
  FiniteDimensional.continuousConstSMul 𝕜 _ E

namespace MultilinearMap

variable {𝕜 ι : Type*} {M : ι → Type*} {N : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  [Finite ι] [∀ i, AddCommGroup (M i)] [∀ i, Module 𝕜 (M i)] [∀ i, TopologicalSpace (M i)]
  [∀ i, IsTopologicalAddGroup (M i)] [∀ i, ContinuousSMul 𝕜 (M i)] [∀ i, T2Space (M i)]
  [∀ i, FiniteDimensional 𝕜 (M i)] [AddCommMonoid N] [Module 𝕜 N] [TopologicalSpace N]
  [ContinuousAdd N] [ContinuousSMul 𝕜 N]

/-- A multilinear map on finitely many finite-dimensional Hausdorff topological vector spaces
over a complete nontrivially normed field is continuous when its codomain is an additive
commutative monoid with continuous addition and scalar multiplication. No bound is required. -/
theorem continuous_of_finiteDimensional (f : MultilinearMap (RingHom.id 𝕜) M N) :
    Continuous f :=
  have := fun i ↦ isModuleTopologyOfFiniteDimensional (𝕜 := 𝕜) (E := M i)
  IsModuleTopology.continuous_multilinearMap f

end MultilinearMap

namespace AlternatingMap

variable {𝕜 ι M N : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  [AddCommGroup M] [Module 𝕜 M] [TopologicalSpace M] [IsTopologicalAddGroup M]
  [ContinuousSMul 𝕜 M] [T2Space M] [FiniteDimensional 𝕜 M] [AddCommMonoid N] [Module 𝕜 N]
  [TopologicalSpace N] [ContinuousAdd N] [ContinuousSMul 𝕜 N]

/-- On a finite-dimensional Hausdorff topological vector space over a complete nontrivially
normed field, every alternating map is continuous, so alternating maps and continuous alternating
maps form linearly equivalent spaces. The number of arguments need not be finite: alternating maps
in infinitely many arguments from a finite-dimensional space are zero. -/
def toContinuousAlternatingMap : (M [⋀^ι]→ₗ[𝕜] N) ≃ₗ[𝕜] M [⋀^ι]→L[𝕜] N where
  toFun f :=
    { f with
      cont := by
        cases finite_or_infinite ι
        · exact f.toMultilinearMap.continuous_of_finiteDimensional
        · rw [f.eq_zero_of_infinite]
          exact continuous_const }
  invFun f := f.toAlternatingMap
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- An alternating map and its continuous version have the same values. -/
@[simp]
theorem coe_toContinuousAlternatingMap (f : M [⋀^ι]→ₗ[𝕜] N) :
    ⇑(toContinuousAlternatingMap f) = f :=
  (rfl)

/-- The inverse of `AlternatingMap.toContinuousAlternatingMap` forgets continuity. -/
@[simp]
theorem toContinuousAlternatingMap_symm_apply (f : M [⋀^ι]→L[𝕜] N) :
    toContinuousAlternatingMap.symm f = f.toAlternatingMap :=
  (rfl)

/-- Forgetting the continuity of the continuous version of an alternating map returns the original
map. -/
@[simp]
theorem toAlternatingMap_toContinuousAlternatingMap (f : M [⋀^ι]→ₗ[𝕜] N) :
    (toContinuousAlternatingMap f).toAlternatingMap = f :=
  toContinuousAlternatingMap.symm_apply_apply f

/-- Passing a continuous alternating map to an alternating map and back returns the original
map. -/
@[simp]
theorem toContinuousAlternatingMap_toAlternatingMap (f : M [⋀^ι]→L[𝕜] N) :
    toContinuousAlternatingMap f.toAlternatingMap = f :=
  toContinuousAlternatingMap.apply_symm_apply f

end AlternatingMap

namespace ContinuousMultilinearMap

variable {R S ι N : Type*} {M : ι → Type*} [Semiring R] [Ring S] [Finite ι]
  [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)] [∀ i, TopologicalSpace (M i)]
  [∀ i, Module.Finite R (M i)] [AddCommGroup N] [Module R N] [Module S N] [SMulCommClass R S N]
  [TopologicalSpace N] [ContinuousAdd N] [ContinuousConstSMul S N] [IsNoetherian S N]

/-- The continuous `R`-multilinear maps from finitely many finite `R`-modules into a module that is
Noetherian over a ring `S`, acting continuously and commuting with `R`, form a Noetherian (hence
finite) `S`-module. -/
instance instIsNoetherian : IsNoetherian S (ContinuousMultilinearMap R M N) :=
  isNoetherian_of_injective (toMultilinearMapLinear (R' := S)) toMultilinearMap_injective

/-- The finite-module form of `ContinuousMultilinearMap.instIsNoetherian`, as a direct instance so
that searches for `Module.Finite` stay short. -/
instance instModuleFinite : Module.Finite S (ContinuousMultilinearMap R M N) :=
  inferInstance

end ContinuousMultilinearMap

namespace ContinuousAlternatingMap

variable {R S ι M N : Type*} [Semiring R] [Ring S] [AddCommMonoid M]
  [Module R M] [TopologicalSpace M] [Module.Finite R M] [AddCommGroup N]
  [Module R N] [Module S N] [SMulCommClass R S N] [TopologicalSpace N] [ContinuousAdd N]
  [ContinuousConstSMul S N] [IsNoetherian S N]

/-- The continuous `R`-alternating maps from a finite `R`-module into a module that is Noetherian
over a ring `S`, acting continuously and commuting with `R`, form a Noetherian (hence finite)
`S`-module, for any number of arguments. -/
instance instIsNoetherian : IsNoetherian S (M [⋀^ι]→L[R] N) := by
  cases finite_or_infinite ι
  · exact isNoetherian_of_injective (toContinuousMultilinearMapLinear (R := S))
      toContinuousMultilinearMap_injective
  · have : Subsingleton (M [⋀^ι]→L[R] N) := ⟨fun f g ↦ toAlternatingMap_injective <| by
      rw [f.toAlternatingMap.eq_zero_of_infinite, g.toAlternatingMap.eq_zero_of_infinite]⟩
    infer_instance

/-- The finite-module form of `ContinuousAlternatingMap.instIsNoetherian`, as a direct instance so
that searches for `Module.Finite` stay short. -/
instance instModuleFinite : Module.Finite S (M [⋀^ι]→L[R] N) :=
  inferInstance

end ContinuousAlternatingMap

namespace Seminorm

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [AddCommGroup E]
  [Module 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E] [T2Space E]
  [FiniteDimensional 𝕜 E]

/-- A seminorm on a finite-dimensional Hausdorff topological vector space over a complete
nontrivially normed field is continuous. -/
theorem continuous_of_finiteDimensional (p : Seminorm 𝕜 E) : Continuous p := by
  let b := Module.finBasis 𝕜 E
  -- `p` is dominated by `C` times the sup norm of the coordinates in `b`, with `C = ∑ᵢ p (b i)`
  have hle (x : E) : p x ≤ (∑ i, p (b i)) * ‖b.equivFun x‖ :=
    calc p x = p (∑ i, b.equivFun x i • b i) := by rw [b.sum_equivFun]
      _ ≤ ∑ i, p (b.equivFun x i • b i) :=
        Finset.le_sum_of_subadditive p (map_zero p).le (map_add_le_add p) _ _
      _ = ∑ i, ‖b.equivFun x i‖ * p (b i) := by simp only [map_smul_eq_mul]
      _ ≤ ∑ i, ‖b.equivFun x‖ * p (b i) := by
        gcongr with i
        exact norm_le_pi_norm (b.equivFun x) i
      _ = (∑ i, p (b i)) * ‖b.equivFun x‖ := by
        rw [← Finset.mul_sum, mul_comm]
  refine Seminorm.continuous_of_continuousAt_zero ?_
  rw [ContinuousAt, map_zero]
  refine squeeze_zero (fun x ↦ apply_nonneg p x) hle ?_
  have hc : Continuous fun x ↦ (∑ i, p (b i)) * ‖b.equivFun x‖ :=
    continuous_const.mul (continuous_norm.comp (continuous_equivFun_basis b))
  simpa using hc.tendsto 0

end Seminorm

namespace Module.Basis

variable {𝕜 E ι : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [AddCommGroup E]
  [Module 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E] [T2Space E]

/-- Forgetting continuity in the coordinate equivalence recovers the algebraic coordinate
equivalence. -/
@[simp] theorem equivFunL_toLinearEquiv [Finite ι] (v : Basis ι 𝕜 E) :
    v.equivFunL.toLinearEquiv = v.equivFun := by
  ext x i
  simp [equivFun_apply]

/-- The inverse of the continuous coordinate equivalence of a finite basis `v`, over a complete
nontrivially normed field, sends a coordinate vector `x` to the linear combination
`∑ i, x i • v i`. -/
@[simp] theorem equivFunL_symm_apply [Fintype ι] (v : Basis ι 𝕜 E) (x : ι → 𝕜) :
    v.equivFunL.symm x = ∑ i, x i • v i :=
  v.equivFunL.symm_apply_eq.2 <| funext fun i ↦ by
    rw [equivFunL_apply, ← equivFun_apply, ← v.equivFun_symm_apply, LinearEquiv.apply_symm_apply]

variable [Finite ι] [StarRing 𝕜] [ContinuousStar 𝕜]

/-- The conjugation of the coordinates `Module.Basis.coordConj` in a finite basis `v`, over a
complete nontrivially normed field with a continuous star, as a continuous conjugate-linear
automorphism. -/
noncomputable def coordConjL (v : Basis ι 𝕜 E) : E ≃SL[starRingEnd 𝕜] E :=
  v.equivFunL.trans ((starL 𝕜 : (ι → 𝕜) ≃L⋆[𝕜] (ι → 𝕜)).trans v.equivFunL.symm)

/-- Forgetting continuity in the continuous conjugation of the coordinates recovers the algebraic
one. -/
@[simp] theorem coordConjL_toLinearEquiv (v : Basis ι 𝕜 E) :
    v.coordConjL.toLinearEquiv = v.coordConj :=
  LinearEquiv.ext fun x ↦ v.ext_elem fun i ↦ by
    simp [coordConjL, ← equivFun_apply]

/-- The continuous conjugation of the coordinates evaluates as the algebraic one. -/
@[simp] theorem coordConjL_apply (v : Basis ι 𝕜 E) (x : E) : v.coordConjL x = v.coordConj x :=
  LinearEquiv.congr_fun v.coordConjL_toLinearEquiv x

/-- The continuous conjugation of the coordinates is its own inverse. -/
@[simp] theorem coordConjL_symm (v : Basis ι 𝕜 E) : v.coordConjL.symm = v.coordConjL :=
  ContinuousLinearEquiv.ext <| funext fun x ↦ v.coordConjL.injective (by simp)

end Module.Basis

namespace ContinuousLinearMap

variable {R F G H : Type*} [CommSemiring R]
  [AddCommMonoid F] [Module R F] [TopologicalSpace F]
  [AddCommMonoid G] [Module R G] [TopologicalSpace G] [ContinuousAdd G] [ContinuousConstSMul R G]
  [AddCommMonoid H] [Module R H] [TopologicalSpace H] [ContinuousAdd H] [ContinuousConstSMul R H]

/-- The composition `S ∘ T` expanded in the products `b l ∘ a k` of a finite basis `b` of
`G →L[R] H` and a finite basis `a` of `F →L[R] G`, with the products of the coordinates of `S` and
`T` as coefficients. -/
theorem comp_eq_sum_coord {ι κ : Type*} [Fintype ι] [Fintype κ]
    (a : Module.Basis κ R (F →L[R] G)) (b : Module.Basis ι R (G →L[R] H)) (S : G →L[R] H)
    (T : F →L[R] G) :
    S.comp T = ∑ lk : ι × κ, (b.coord lk.1 S * a.coord lk.2 T) • (b lk.1).comp (a lk.2) := by
  ext v
  conv_lhs => rw [← a.sum_repr T, ← b.sum_repr S]
  simp only [comp_apply, sum_apply, smul_apply, map_sum, map_smul, Finset.smul_sum, smul_smul,
    Fintype.sum_prod_type, Module.Basis.coord_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ by rw [mul_comm]

end ContinuousLinearMap

section SmulRight

variable {𝕜 E G : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [ContinuousSMul 𝕜 E] [T2Space E]
  [AddCommMonoid G] [Module 𝕜 G] [TopologicalSpace G] [ContinuousAdd G]
  [ContinuousSMul 𝕜 G]

/-- A continuous linear functional on a finite-dimensional Hausdorff topological vector space over a
complete nontrivially normed field is the combination `∑ₖ ξ(eₖ) eᵏ` of the coordinate functionals
`(eᵏ)` of a basis `(eₖ)`. -/
theorem Module.Basis.sum_apply_smul_coord_toContinuousLinearMap {ι : Type*} [Fintype ι]
    (b : Module.Basis ι 𝕜 E) (ξ : E →L[𝕜] 𝕜) :
    haveI := b.finiteDimensional_of_finite
    ∑ k, ξ (b k) • LinearMap.toContinuousLinearMap (b.coord k) = ξ := by
  ext w
  simpa using LinearMap.congr_fun (b.sum_dual_apply_smul_coord ξ.toLinearMap) w

/-- A continuous linear map out of a finite-dimensional Hausdorff topological vector space over a
complete nontrivially normed field is the sum of the rank-one maps `eᵏ ⊗ L(eₖ)` over a basis `(eₖ)`
and its coordinate functionals `(eᵏ)`. -/
theorem Module.Basis.sum_coord_smulRight {ι : Type*} [Fintype ι] (b : Module.Basis ι 𝕜 E)
    (L : E →L[𝕜] G) :
    haveI := b.finiteDimensional_of_finite
    ∑ k, (LinearMap.toContinuousLinearMap (b.coord k)).smulRight (L (b k)) = L := by
  ext w
  simp only [FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.smulRight_apply,
    LinearMap.coe_toContinuousLinearMap', Module.Basis.coord_apply]
  simp_rw [← map_smul, ← map_sum, b.sum_repr]

/-- Linear maps out of the continuous linear maps `E →L[𝕜] G`, for a finite-dimensional Hausdorff
`E` over a complete nontrivially normed field `𝕜`, agree as soon as they agree on the rank-one maps
`ξ ⊗ v`. -/
theorem LinearMap.ext_smulRight [FiniteDimensional 𝕜 E] {W : Type*} [AddCommMonoid W]
    [Module 𝕜 W] {T T' : (E →L[𝕜] G) →ₗ[𝕜] W}
    (h : ∀ (ξ : E →L[𝕜] 𝕜) (v : G), T (ξ.smulRight v) = T' (ξ.smulRight v)) : T = T' := by
  refine LinearMap.ext fun L ↦ ?_
  rw [← (Module.finBasis 𝕜 E).sum_coord_smulRight L]
  simp only [map_sum, h]

/-- Linear maps out of the continuous bilinear maps `E →L[𝕜] E' →L[𝕜] G`, for finite-dimensional
Hausdorff `E` and `E'` over a complete nontrivially normed field `𝕜`, agree as soon as they agree on
the rank-one maps `ξ ⊗ η ⊗ v`, `(u, w) ↦ ξ(u) η(w) v`. -/
theorem LinearMap.ext_smulRight_smulRight [FiniteDimensional 𝕜 E] {E' G' W : Type*}
    [AddCommGroup E'] [Module 𝕜 E'] [TopologicalSpace E'] [IsTopologicalAddGroup E']
    [ContinuousSMul 𝕜 E'] [FiniteDimensional 𝕜 E']
    [T2Space E'] [AddCommGroup G'] [Module 𝕜 G'] [TopologicalSpace G'] [IsTopologicalAddGroup G']
    [ContinuousSMul 𝕜 G'] [AddCommMonoid W] [Module 𝕜 W] {T T' : (E →L[𝕜] E' →L[𝕜] G') →ₗ[𝕜] W}
    (h : ∀ (ξ : E →L[𝕜] 𝕜) (η : E' →L[𝕜] 𝕜) (v : G'),
      T (ξ.smulRight (η.smulRight v)) = T' (ξ.smulRight (η.smulRight v))) :
    T = T' :=
  LinearMap.ext_smulRight fun ξ L ↦ LinearMap.congr_fun
    (LinearMap.ext_smulRight (T := T ∘ₗ ξ.smulRightₗ) (T' := T' ∘ₗ ξ.smulRightₗ)
      fun η v ↦ h ξ η v) L

/-- A continuous multilinear map on finite-dimensional Hausdorff spaces `F j` with bases `b j`, over
a complete nontrivially normed field, is the sum, over all tuples `r` of basis indices, of the
product of the coordinate functionals `(b j).coord (r j)` times its value on the tuple of basis
vectors `b j (r j)`. -/
theorem ContinuousMultilinearMap.sum_smulRight_apply_basis {κ : Type*} {F ι : κ → Type*}
    [Fintype κ] [DecidableEq κ] [∀ j, Fintype (ι j)] [∀ j, AddCommGroup (F j)] [∀ j, Module 𝕜 (F j)]
    [∀ j, TopologicalSpace (F j)] [∀ j, IsTopologicalAddGroup (F j)]
    [∀ j, ContinuousSMul 𝕜 (F j)] [∀ j, T2Space (F j)]
    (T : ContinuousMultilinearMap 𝕜 F G) (b : ∀ j, Module.Basis (ι j) 𝕜 (F j)) :
    haveI := fun j ↦ (b j).finiteDimensional_of_finite
    ∑ r : ∀ j, ι j, ((ContinuousMultilinearMap.mkPiAlgebra 𝕜 κ 𝕜).compContinuousLinearMap fun j ↦
        LinearMap.toContinuousLinearMap ((b j).coord (r j))).smulRight (T fun j ↦ b j (r j)) =
      T := by
  ext x
  simpa using (T.toMultilinearMap.apply_eq_sum_prod_repr_smul b x).symm

/-- Linear maps out of the continuous multilinear maps `F₁ × ⋯ × Fₘ → G`, for finite-dimensional
Hausdorff spaces `Fᵢ` over a complete nontrivially normed field, agree as soon as they agree on the
rank-one maps `ξ₁ ⊗ ⋯ ⊗ ξₘ ⊗ v`, `(u₁, …, uₘ) ↦ ξ₁(u₁) ⋯ ξₘ(uₘ) v`. -/
theorem LinearMap.ext_mkPiRing_compContinuousLinearMap {ι W : Type*} {F : ι → Type*} [Fintype ι]
    [∀ i, AddCommGroup (F i)] [∀ i, Module 𝕜 (F i)] [∀ i, TopologicalSpace (F i)]
    [∀ i, IsTopologicalAddGroup (F i)] [∀ i, ContinuousSMul 𝕜 (F i)]
    [∀ i, FiniteDimensional 𝕜 (F i)] [∀ i, T2Space (F i)]
    [AddCommMonoid W] [Module 𝕜 W] {T T' : ContinuousMultilinearMap 𝕜 F G →ₗ[𝕜] W}
    (h : ∀ (ξ : ∀ i, F i →L[𝕜] 𝕜) (v : G),
      T ((ContinuousMultilinearMap.mkPiRing 𝕜 ι v).compContinuousLinearMap ξ) =
        T' ((ContinuousMultilinearMap.mkPiRing 𝕜 ι v).compContinuousLinearMap ξ)) :
    T = T' := by
  classical
  refine LinearMap.ext fun A ↦ ?_
  rw [← A.sum_smulRight_apply_basis fun i ↦ Module.finBasis 𝕜 (F i), map_sum, map_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  -- Each summand is the rank-one map `mkPiRing` built from the coordinate functionals.
  convert h (fun i ↦ LinearMap.toContinuousLinearMap ((Module.finBasis 𝕜 (F i)).coord (r i)))
    (A fun i ↦ Module.finBasis 𝕜 (F i) (r i)) using 2 <;>
  · ext u
    simp [ContinuousMultilinearMap.mkPiRing_apply]

end SmulRight

namespace Submodule

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [AddCommGroup E]
  [Module 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E]
  {S D : Submodule 𝕜 E}

/-- Over a complete nontrivially normed field, a closed subspace of finite codimension and a dense
subspace together span the whole space. -/
theorem sup_eq_top_of_dense (hS : IsClosed (S : Set E)) [FiniteDimensional 𝕜 (E ⧸ S)]
    (hD : Dense (D : Set E)) : S ⊔ D = ⊤ := by
  -- The image of `D` in the finite-dimensional Hausdorff quotient `E ⧸ S` is dense and closed.
  have hmap : D.map S.mkQ = ⊤ := by
    rw [← coe_eq_univ, ← (D.map S.mkQ).isClosed_of_finiteDimensional.closure_eq, map_coe]
    exact (S.mkQ_surjective.denseRange.dense_image S.continuous_mkQ hD).closure_eq
  rw [← comap_map_mkQ, hmap, comap_top]

/-- Over a complete nontrivially normed field, a closed subspace of finite codimension has a
topological complement contained in any given dense subspace. -/
theorem exists_le_isTopCompl_of_dense (hS : IsClosed (S : Set E)) [FiniteDimensional 𝕜 (E ⧸ S)]
    (hD : Dense (D : Set E)) : ∃ F ≤ D, IsTopCompl S F := by
  -- Complement `S ⊓ D` inside `D`.
  obtain ⟨F, hdisj, hsup⟩ := IsModularLattice.exists_disjoint_and_sup_eq (inf_le_right : S ⊓ D ≤ D)
  have hFD : F ≤ D := hsup ▸ le_sup_right
  refine ⟨F, hFD, IsCompl.isTopCompl_of_finiteDimensional_quotient ⟨?_, ?_⟩ hS⟩
  · rw [disjoint_iff, ← inf_eq_right.mpr hFD, ← inf_assoc, ← disjoint_iff]
    exact hdisj
  · rw [codisjoint_iff, ← sup_eq_top_of_dense hS hD, ← hsup, ← sup_assoc,
      sup_inf_self]

/-- Over a complete nontrivially normed field, the intersection of a closed subspace `S` of finite
codimension with a dense subspace is dense in `S`. -/
theorem closure_inf_eq_of_dense (hS : IsClosed (S : Set E)) [FiniteDimensional 𝕜 (E ⧸ S)]
    (hD : Dense (D : Set E)) : closure ((S ⊓ D : Submodule 𝕜 E) : Set E) = S := by
  obtain ⟨F, hFD, hF⟩ := exists_le_isTopCompl_of_dense hS hD
  -- The continuous projection onto `S` along `F ≤ D` maps `D` into `S ⊓ D` and fixes `S`.
  have hPD : S.projection F hF.isCompl '' D ⊆ (S ⊓ D : Submodule 𝕜 E) := by
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨projection_apply_mem hF.isCompl x, ?_⟩
    rw [SetLike.mem_coe, projection_eq_self_sub_projection hF.isCompl.symm x]
    exact D.sub_mem hx (hFD (projection_apply_mem _ x))
  refine (closure_minimal (by simp) hS).antisymm fun x hx ↦ ?_
  rw [← (projection_eq_self_iff hF.isCompl x).mpr hx]
  exact closure_mono hPD (mem_closure_image hF.continuous_projection.continuousAt (hD x))

end Submodule

namespace LinearMap

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [FiniteDimensional 𝕜 E]
  [AddCommGroup F] [TopologicalSpace F] [IsTopologicalAddGroup F] [Module 𝕜 F]
  [ContinuousSMul 𝕜 F] [T2Space F]

/-- **A linear map with dense range out of a finite-dimensional space is surjective** when its
target is a Hausdorff topological vector space over a complete nontrivially normed field, since its
range is a finite-dimensional, hence closed, subspace. -/
theorem surjective_of_denseRange {f : E →ₗ[𝕜] F} (hf : DenseRange f) :
    Function.Surjective f := fun y ↦
  LinearMap.mem_range.mp <| (LinearMap.range f).isClosed_of_finiteDimensional.closure_subset_iff.mpr
    (LinearMap.coe_range f).ge (hf y)

end LinearMap

/-- A dense-range linear map sends a spanning set to a spanning set over the larger field, when that
field is complete and nontrivially normed and the target is finite-dimensional and Hausdorff over
it. -/
theorem DenseRange.span_image_eq_top {R 𝕜 E F : Type*} [Semiring R]
    [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [SMul R 𝕜]
    [AddCommMonoid E] [Module R E] [AddCommGroup F] [Module R F] [Module 𝕜 F]
    [IsScalarTower R 𝕜 F] [TopologicalSpace F] [IsTopologicalAddGroup F] [T2Space F]
    [ContinuousSMul 𝕜 F] [FiniteDimensional 𝕜 F] {f : E →ₗ[R] F} (hf : DenseRange f)
    {t : Set E} (ht : Submodule.span R t = ⊤) : Submodule.span 𝕜 (f '' t) = ⊤ := by
  have himage := Submodule.image_span_subset_span f t
  rw [ht, Submodule.top_coe, Set.image_univ] at himage
  let P := Submodule.span 𝕜 (f '' t)
  have hd : Dense (P : Set F) := hf.mono (himage.trans (Submodule.span_subset_span R 𝕜 _))
  exact SetLike.coe_injective (P.isClosed_of_finiteDimensional.dense_iff.mp hd)

namespace LinearMap

variable {𝕜 X F G : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X]
  [AddCommGroup F] [TopologicalSpace F] [IsTopologicalAddGroup F] [Module 𝕜 F]
  [ContinuousSMul 𝕜 F]
  [AddCommMonoid G] [TopologicalSpace G] [ContinuousAdd G] [Module 𝕜 G]
  [ContinuousSMul 𝕜 G]

/-- **A linear map vanishing on the kernel of a continuous finite-rank map is continuous.** If `J`
is continuous into a topological vector space over a complete nontrivially normed field, its range
is finite-dimensional and Hausdorff, and `Λ` vanishes on the kernel of `J`, then `Λ` is
continuous. -/
theorem continuous_of_ker_le_ker {J : X →ₗ[𝕜] F} [FiniteDimensional 𝕜 (range J)]
    [T2Space (range J)] {Λ : X →ₗ[𝕜] G} (hJ : Continuous J) (h : ker J ≤ ker Λ) :
    Continuous Λ := by
  let : AddCommGroup G := Module.addCommMonoidToAddCommGroup 𝕜
  -- `Λ` factors through the range of `J`.
  obtain ⟨g, rfl, -⟩ := (existsUnique_comp_eq_iff_ker_le Λ J.rangeRestrict
    J.surjective_rangeRestrict).2 (by rwa [ker_rangeRestrict])
  have := isModuleTopologyOfFiniteDimensional (𝕜 := 𝕜) (E := range J)
  exact (IsModuleTopology.continuous_of_linearMap g).comp (hJ.subtype_mk _)

end LinearMap

namespace ContinuousAffineMap

variable {𝕜 V P W Q : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  [AddCommGroup V] [TopologicalSpace V] [Module 𝕜 V] [ContinuousSMul 𝕜 V] [FiniteDimensional 𝕜 V]
  [TopologicalSpace P] [AddTorsor V P] [IsTopologicalAddTorsor P]
  [AddCommGroup W] [TopologicalSpace W] [Module 𝕜 W] [ContinuousSMul 𝕜 W]
  [TopologicalSpace Q] [AddTorsor W Q] [IsTopologicalAddTorsor Q] [T2Space Q]

/-- Over a complete nontrivially normed field, an injective continuous affine map between
topological affine spaces whose domain direction space is finite-dimensional and whose codomain is
Hausdorff is a closed embedding. This is the affine companion of
`LinearMap.isClosedEmbedding_of_injective`. -/
theorem isClosedEmbedding_of_injective {f : P →ᴬ[𝕜] Q} (hf : Function.Injective f) :
    Topology.IsClosedEmbedding f := by
  have := IsTopologicalAddTorsor.to_isTopologicalAddGroup V P
  have := IsTopologicalAddTorsor.to_isTopologicalAddGroup W Q
  have : T2Space W := (Homeomorph.vaddConst (Classical.arbitrary Q)).symm.t2Space
  have hinj : Function.Injective f.contLinear := f.toAffineMap.linear_injective_iff.2 hf
  have : T2Space V := T2Space.of_injective_continuous hinj f.contLinear.continuous
  exact AffineMap.isClosedEmbedding_linear_iff.1 <|
    LinearMap.isClosedEmbedding_of_injective (LinearMap.ker_eq_bot.2 hinj)

end ContinuousAffineMap

/-- **Vectors with the linear relations of a family are linear images of it.** Let `f i` be vectors
in a finite-dimensional Hausdorff topological vector space `V` over a complete nontrivially normed
field, and `T i` vectors in a topological vector space `W` over the same field, such that every
linear relation between the `f i` holds between the `T i`. Then there is a continuous linear map `L`
from `V` to `W` with `L (f i) = T i` for every `i`. -/
theorem TauCeti.exists_forall_apply_eq_of_ker_linearCombination_le {𝕜 ι V W : Type*}
    [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [AddCommGroup V] [Module 𝕜 V]
    [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul 𝕜 V] [T2Space V]
    [FiniteDimensional 𝕜 V] [AddCommGroup W] [Module 𝕜 W] [TopologicalSpace W]
    [IsTopologicalAddGroup W] [ContinuousSMul 𝕜 W] {f : ι → V} {T : ι → W}
    (h : LinearMap.ker (Finsupp.linearCombination 𝕜 f) ≤
      LinearMap.ker (Finsupp.linearCombination 𝕜 T)) :
    ∃ L : V →L[𝕜] W, ∀ i, L (f i) = T i := by
  obtain ⟨L, hL⟩ := (LinearMap.exists_comp_eq_iff_ker_le_of_isSemisimpleModule _ _).2 h
  exact ⟨LinearMap.toContinuousLinearMap L, fun i ↦ by
    simpa using LinearMap.congr_fun hL (Finsupp.single i 1)⟩

/-- The affine line `t ↦ y + t • e` through `y` in a nonzero direction `e` of a Hausdorff
topological vector space over a complete nontrivially normed field is a closed embedding of the
scalars. -/
theorem TauCeti.isClosedEmbedding_add_smul_left {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [CompleteSpace 𝕜] [AddCommGroup E] [TopologicalSpace E] [IsTopologicalAddGroup E] [Module 𝕜 E]
    [ContinuousSMul 𝕜 E] [T2Space E] (y : E) {e : E} (he : e ≠ 0) :
    Topology.IsClosedEmbedding fun t : 𝕜 => y + t • e :=
  (Homeomorph.addLeft y).isClosedEmbedding.comp (isClosedEmbedding_smul_left he)

/-- A function continuous along an affine line parametrization of a Hausdorff topological vector
space over a complete nontrivially normed field is continuous on the range of the
parametrization. -/
theorem Continuous.continuousOn_range_affineLine {𝕜 E Y : Type*}
    [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [AddCommGroup E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [Module 𝕜 E] [ContinuousSMul 𝕜 E] [T2Space E] [TopologicalSpace Y]
    {f : E → Y} {a v : E} (h : Continuous fun t : 𝕜 ↦ f (a + t • v)) :
    ContinuousOn f (Set.range fun t : 𝕜 ↦ a + t • v) := by
  by_cases hv : v = 0
  · simp [hv]
  · have he := TauCeti.isClosedEmbedding_add_smul_left (𝕜 := 𝕜) a hv
    rw [← Set.image_univ]
    exact he.isInducing.continuousOn_image_iff.mpr h.continuousOn

/-- **Finite quotients along a dense algebra map.** Let `K` be a complete nontrivially normed field,
`f : A → B` a `K`-algebra map with dense range into a `K`-algebra with continuous addition and
`K`-scalar multiplication, and `J` a two-sided ideal of `B` with `B ⧸ J` Hausdorff. If `A ⧸ f⁻¹(J)`
is finite over `K`, then the induced map `A ⧸ f⁻¹(J) → B ⧸ J` is bijective. The algebras need not be
commutative. -/
theorem Ideal.quotientMapₐ_bijective_of_denseRange {K A B : Type*} [NontriviallyNormedField K]
    [CompleteSpace K] [Ring A] [Algebra K A] [Ring B] [Algebra K B] [TopologicalSpace B]
    [ContinuousAdd B] [ContinuousSMul K B] {f : A →ₐ[K] B} (hf : DenseRange f) (J : Ideal B)
    [J.IsTwoSided] [T2Space (B ⧸ J)] [Module.Finite K (A ⧸ J.comap (f : A →+* B))] :
    Function.Bijective (Ideal.quotientMapₐ J f le_rfl) := by
  have : ContinuousNeg B := .of_continuousConstSMul K B
  have : IsTopologicalAddGroup B := {}
  have : IsTopologicalAddGroup (B ⧸ J) := QuotientAddGroup.instIsTopologicalAddGroup _
  have : ContinuousSMul K (B ⧸ J) :=
    inferInstanceAs (ContinuousSMul K (B ⧸ J.restrictScalars K))
  -- The range contains the dense image of `A` in `B ⧸ J`.
  refine ⟨Ideal.quotientMap_injective, LinearMap.surjective_of_denseRange
    (f := (Ideal.quotientMapₐ J f le_rfl).toLinearMap) (Dense.mono ?_
      ((Ideal.Quotient.mk_surjective (I := J)).denseRange.comp hf continuous_quotient_mk'))⟩
  rintro _ ⟨a, rfl⟩
  exact ⟨Ideal.Quotient.mk _ a, rfl⟩

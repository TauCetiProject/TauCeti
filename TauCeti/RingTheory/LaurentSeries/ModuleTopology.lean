/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.LaurentSeries.Lattice
public import TauCeti.RingTheory.HahnSeries.TensorProduct
public import TauCeti.RingTheory.LaurentSeries.Module.StandardTopology
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.Topology.Algebra.Module.ModuleTopology
import TauCeti.RingTheory.LaurentSeries.Module.Exact
import TauCeti.Topology.Algebra.Module.ModuleTopology

/-!
# Laurent modules with finite coefficients and their topology

Let `V` be a finitely generated left module over a ring `R`, not necessarily commutative. The
lattice topology of `V((t))` is the standard topology of a module over `R((t))`
(`TauCeti.HahnModule.isLaurentModuleTopology`). For finite-dimensional `V` over a field `K` this can
be made explicit.

A finite basis of `V` identifies `V((t))` with a finite product of copies of `K((t))`.
This identification is a homeomorphism for the lattice topology: membership in `U_a(V)`
is equivalent to membership of every scalar coordinate in `U_a(K)`. Thus the lattice topology
agrees with the module topology over the Laurent field, independently of the chosen basis,
and the resulting uniform additive group is complete.

The algebraic comparison uses `HahnModule.tensorProductEquiv` and Mathlib's
`Module.Basis.baseChange`. These results make `V((t))` a complete topological module over
`K((t))` for use in continuous residue duality.
-/

public section

noncomputable section

open HahnSeries HahnModule Filter Topology
open scoped LaurentSeries TensorProduct

namespace Module.Basis

-- Use the coefficientwise action in the tensor product, as in the Hahn-module comparison.
-- The default Laurent algebra has a propositionally equal action.
attribute [local instance 2000] HahnSeries.instAlgebra

section Algebra

variable {R V ι : Type*} [CommSemiring R] [AddCommMonoid V] [Module R V] [Finite ι]

/-- Scalar coordinate series in a finite basis of the coefficient space. -/
def laurentSeriesEquiv (b : Basis ι R V) : HahnModule ℤ R V ≃ₗ[R⸨X⸩] (ι → R⸨X⸩) := by
  haveI := Module.Free.of_basis b
  haveI := Module.Finite.of_basis b
  exact (tensorProductEquiv ℤ R V).symm ≪≫ₗ (b.baseChange R⸨X⸩).equivFun

/-- The coordinate comparison agrees with base change on scalar-extended vectors. -/
@[simp]
theorem laurentSeriesEquiv_tensorProductToHahnModule (b : Basis ι R V)
    (z : HahnSeries ℤ R ⊗[R] V) :
    b.laurentSeriesEquiv (tensorProductToHahnModule ℤ R V z) =
      (b.baseChange R⸨X⸩).equivFun z := by
  have := Module.Free.of_basis b
  have := Module.Finite.of_basis b
  simp [laurentSeriesEquiv, ← tensorProductEquiv_apply]

/-- The coefficient of a scalar coordinate series is the corresponding coordinate of the
vector coefficient. -/
@[simp]
theorem coeff_laurentSeriesEquiv (b : Basis ι R V) (x : HahnModule ℤ R V) (i : ι) (n : ℤ) :
    (b.laurentSeriesEquiv x i).coeff n = b.repr (((of R).symm x).coeff n) i := by
  have := Module.Free.of_basis b
  have := Module.Finite.of_basis b
  obtain ⟨z, rfl⟩ := (tensorProductEquiv ℤ R V).surjective x
  rw [tensorProductEquiv_apply, laurentSeriesEquiv_tensorProductToHahnModule]
  induction z using TensorProduct.inductionOn with
  | tmul f v => simp [Basis.equivFun_apply, mul_comm]
  | add z w hz hw => simp_all [Basis.equivFun_apply]

/-- The inverse comparison reconstructs each vector coefficient from its coordinates. -/
@[simp]
theorem repr_coeff_laurentSeriesEquiv_symm (b : Basis ι R V) (y : ι → R⸨X⸩)
    (i : ι) (n : ℤ) :
    b.repr (((of R).symm (b.laurentSeriesEquiv.symm y)).coeff n) i = (y i).coeff n := by
  rw [← coeff_laurentSeriesEquiv, LinearEquiv.apply_symm_apply]

/-- In a finite coefficient basis, the lattice condition is a condition on every scalar
coordinate series, with the same lower bound. -/
theorem mem_lattice_iff_laurentSeriesEquiv (b : Basis ι R V) (x : HahnModule ℤ R V) (a : ℤ) :
    x ∈ TauCeti.HahnModule.lattice R V a ↔
      ∀ i, b.laurentSeriesEquiv x i ∈ TauCeti.LaurentSeries.lattice R R a := by
  simp only [TauCeti.HahnModule.mem_lattice_iff, TauCeti.LaurentSeries.mem_lattice_iff,
    coeff_laurentSeriesEquiv]
  simp_rw [← b.forall_coord_eq_zero_iff, Basis.coord_apply]
  exact ⟨fun h i n hn ↦ h n hn i, fun h n hn i ↦ h i n hn⟩

end Algebra

/-- For a finite free module `V`, the topology of `V((t))` is the standard one. -/
private theorem isLaurentModuleTopology_hahnModule {R V ι : Type*} [Ring R] [AddCommGroup V]
    [Module R V] [Finite ι] (b : Basis ι R V) :
    TauCeti.IsLaurentModuleTopology R (HahnModule ℤ R V) := by
  let _ := Fintype.ofFinite ι
  let _ := TauCeti.LaurentSeries.latticeTopology R
  have : ContinuousSMul R⸨X⸩ (HahnModule ℤ R V) :=
    TauCeti.LaurentSeries.continuousSMul_latticeTopology_iff.mpr continuous_of_symm_smul
  -- A linear map `f` sends `x` to the sum of the products of the coordinate series of `x` with the
  -- images of the constant basis vectors, so it is continuous.
  have key {N : Type _} [AddCommGroup N] [Module R⸨X⸩ N] [TopologicalSpace N] [ContinuousAdd N]
      [ContinuousSMul R⸨X⸩ N] (f : HahnModule ℤ R V →ₗ[R⸨X⸩] N) : Continuous f := by
    have hc (i : ι) : Continuous fun x : HahnModule ℤ R V ↦ ((of R).symm x).map (b.coord i) :=
      (TauCeti.LaurentSeries.isHomeomorph_hahnModuleOf R).isInducing.continuous_iff.mpr <|
        (b.coord i).hahnModuleMap.continuous.congr fun x ↦ (b.coord i).hahnModuleMap_apply x
    refine (continuous_finsetSum Finset.univ fun i _ ↦
      (hc i).smul (continuous_const (y := f (of R (single 0 (b i)))))).congr fun x ↦ ?_
    conv_rhs => rw [← sum_map_coord_smul_single b x, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ (f.map_smul _ _).symm
  exact TauCeti.isLaurentModuleTopology_iff.mpr <| .of_continuous_id <|
    @key _ _ _ (moduleTopology ..) (ModuleTopology.continuousAdd ..)
      (ModuleTopology.continuousSMul ..) .id

variable {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V] [Finite ι]

/-- Scalar coordinate series identify the lattice topology with the finite product valuation
topology. Such an equivalence exists for every finite basis; the equivalence itself depends
on the basis. -/
def laurentSeriesContinuousLinearEquiv (b : Basis ι K V) :
    HahnModule ℤ K V ≃L[K⸨X⸩] (ι → K⸨X⸩) :=
  haveI := TauCeti.isLaurentModuleTopology_iff_isModuleTopology.mp
    b.isLaurentModuleTopology_hahnModule
  b.laurentSeriesEquiv.toContinuousLinearEquivOfIsModuleTopology

/-- The topological comparison has the scalar coordinate map as its underlying function. -/
theorem laurentSeriesContinuousLinearEquiv_apply (b : Basis ι K V) (x : HahnModule ℤ K V) :
    b.laurentSeriesContinuousLinearEquiv x = b.laurentSeriesEquiv x := by
  simp [laurentSeriesContinuousLinearEquiv]

/-- The scalar coordinate homeomorphism reads the coordinates of each vector coefficient. -/
@[simp]
theorem coeff_laurentSeriesContinuousLinearEquiv (b : Basis ι K V) (x : HahnModule ℤ K V)
    (i : ι) (n : ℤ) :
    (b.laurentSeriesContinuousLinearEquiv x i).coeff n =
      b.repr (((of K).symm x).coeff n) i := by
  rw [laurentSeriesContinuousLinearEquiv_apply, coeff_laurentSeriesEquiv]

/-- The inverse topological comparison has the inverse coordinate map as its function. -/
theorem laurentSeriesContinuousLinearEquiv_symm_apply (b : Basis ι K V) (y : ι → K⸨X⸩) :
    b.laurentSeriesContinuousLinearEquiv.symm y = b.laurentSeriesEquiv.symm y := by
  simp [laurentSeriesContinuousLinearEquiv]

/-- The inverse coordinate homeomorphism reconstructs each vector coefficient. -/
@[simp]
theorem repr_coeff_laurentSeriesContinuousLinearEquiv_symm (b : Basis ι K V) (y : ι → K⸨X⸩)
    (i : ι) (n : ℤ) :
    b.repr (((of K).symm (b.laurentSeriesContinuousLinearEquiv.symm y)).coeff n) i =
      (y i).coeff n := by
  rw [laurentSeriesContinuousLinearEquiv_symm_apply, repr_coeff_laurentSeriesEquiv_symm]

end Module.Basis

namespace TauCeti.HahnModule

/-- For a finitely generated module `V` over any ring, the topology of `V((t))` is the standard
one. -/
theorem isLaurentModuleTopology {R V : Type*} [Ring R] [AddCommGroup V] [Module R V]
    [Module.Finite R V] : IsLaurentModuleTopology R (HahnModule ℤ R V) := by
  obtain ⟨n, u, hu⟩ := Module.Finite.exists_fin' R V
  let f : HahnModule ℤ R (Fin n → R) →ₗ[R⸨X⸩] HahnModule ℤ R V :=
    { u.hahnModuleMap.toLinearMap with map_smul' := u.hahnModuleMap_smul }
  exact (Pi.basisFun R (Fin n)).isLaurentModuleTopology_hahnModule.of_isQuotientMap (f := f)
    ((u.isOpenMap_hahnModuleMap hu).isQuotientMap u.hahnModuleMap.continuous
      (LinearMap.hahnModuleMap_surjective hu))

variable (K V : Type*) [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- For finite-dimensional coefficients, the lattice topology is the module topology over the
valued Laurent field. In particular this topology does not depend on a coefficient basis. -/
instance instIsModuleTopology : IsModuleTopology K⸨X⸩ (HahnModule ℤ K V) :=
  isLaurentModuleTopology_iff_isModuleTopology.mp isLaurentModuleTopology

end TauCeti.HahnModule

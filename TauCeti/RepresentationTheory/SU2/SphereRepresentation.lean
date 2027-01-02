/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.FunLeft
public import TauCeti.RepresentationTheory.SU2.SphericalHarmonic.Basic

/-!
# The representations of `SO(3)` on spherical harmonics

The rotation group `SO(3)` acts on the complex functions on the unit sphere `S²` of `ℝ³` by
`(R · f)(x) = f(R⁻¹ x)`; this is `Representation.funLeft` for the trivial representation on `ℂ`.
For each `l` the span `H_l` of the restrictions to `S²` of the spherical harmonics `Y_l^m`,
`-l ≤ m ≤ l`, is invariant. Pulled back to `SU(2)` along the double cover `TauCeti.SU2.toSO3` it
is equivalent to the unitary model of dimension `2l + 1`. Hence `H_l` is an irreducible
representation of `SO(3)` of dimension `2l + 1`, and the functions `Y_l^m` on `S²` are linearly
independent.

## Main definitions

* `TauCeti.SU2.sphericalHarmonicSubrepresentation l`: the invariant subspace `H_l`.
* `TauCeti.SU2.unitaryModelEquivSphericalHarmonic l`: the equivalence `v ↦ Σ_m v_m Y_l^m` from
  the unitary model of dimension `2l + 1` to `H_l`, as representations of `SU(2)`.

## Main results

* `TauCeti.SU2.funLeft_toSO3_sphericalHarmonic`: the rotation law as an identity of functions on
  the sphere.
* `TauCeti.SU2.isIrreducible_sphericalHarmonicSubrepresentation`: `H_l` is irreducible.
* `TauCeti.SU2.finrank_sphericalHarmonicSubrepresentation`: `H_l` has dimension `2l + 1`.
* `TauCeti.SU2.linearIndependent_sphericalHarmonic`: the `Y_l^m` are linearly independent on `S²`.

## Implementation notes

The map `v ↦ Σ_m v_m Y_l^m` is equivariant by `TauCeti.SU2.sphericalHarmonic_rotation`, and it is
not zero, since `Y_l^0` does not vanish at the north pole. It is therefore injective by the
irreducibility of the unitary model. No measure on the sphere is used.

## References

* A. R. Edmonds, *Angular Momentum in Quantum Mechanics*, Princeton University Press, 1957,
  (4.1.25), p. 59.
* N. Ja. Vilenkin and A. U. Klimyk, *Representation of Lie Groups and Special Functions*, Vol. 1,
  Kluwer, 1991, §6.3.11, p. 297; §6.10.3, p. 370.
-/

public section

noncomputable section

open Matrix Metric Representation

namespace TauCeti.SU2

local notation "S²" => sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

local notation "SO₃" => specialOrthogonalGroup (Fin 3) ℝ

/-- **The rotation law on functions**: under the rotation of `g`, the function `Y_l^m` on the
sphere goes to `Σ_{m'} D^l_{m'm}(g) Y_l^{m'}`. -/
theorem funLeft_toSO3_sphericalHarmonic (l : ℕ) (i : Fin (2 * l + 1)) (g : SU2) :
    (trivial ℂ SO₃ ℂ).funLeft S² (toSO3 g) (fun x ↦ sphericalHarmonic l i x) =
      ∑ j : Fin (2 * l + 1),
        matrixElement (2 * l) j i g • fun x : S² ↦ sphericalHarmonic l j x := by
  ext x
  simpa [← map_inv] using sphericalHarmonic_rotation l i g x (norm_eq_of_mem_sphere x)

/-- **The space `H_l` of spherical harmonics of degree `l`** on the unit sphere of `ℝ³`: the span
of the functions `Y_l^m`, `-l ≤ m ≤ l`, as a subrepresentation of the action of `SO(3)` on the
complex functions on the sphere by rotation. -/
def sphericalHarmonicSubrepresentation (l : ℕ) :
    Subrepresentation ((trivial ℂ SO₃ ℂ).funLeft S²) where
  toSubmodule := Submodule.span ℂ
    (Set.range fun (i : Fin (2 * l + 1)) (x : S²) ↦ sphericalHarmonic l i x)
  apply_mem_toSubmodule R f hf := by
    obtain ⟨g, rfl⟩ := toSO3_surjective R
    refine Submodule.span_le (p := .comap ((trivial ℂ SO₃ ℂ).funLeft S² (toSO3 g)) (.span ℂ _)) |>.2
      ?_ hf
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, funLeft_toSO3_sphericalHarmonic]
    exact Submodule.sum_smul_mem _ _ fun j _ ↦ Submodule.subset_span ⟨j, rfl⟩

/-- The underlying subspace of `H_l` is the span of the functions `Y_l^m`. -/
@[simp]
theorem toSubmodule_sphericalHarmonicSubrepresentation (l : ℕ) :
    (sphericalHarmonicSubrepresentation l).toSubmodule =
      Submodule.span ℂ (Set.range fun (i : Fin (2 * l + 1)) (x : S²) ↦ sphericalHarmonic l i x) :=
  (rfl)

/-- A function belongs to `H_l` exactly when it is a linear combination of the `Y_l^m`. -/
theorem mem_sphericalHarmonicSubrepresentation_iff {l : ℕ} {f : S² → ℂ} :
    f ∈ sphericalHarmonicSubrepresentation l ↔
      ∃ v : Fin (2 * l + 1) → ℂ, ∑ i, v i • (fun x : S² ↦ sphericalHarmonic l i x) = f := by
  rw [← Subrepresentation.mem_toSubmodule, toSubmodule_sphericalHarmonicSubrepresentation,
    Submodule.mem_span_range_iff_exists_fun]

/-- The functions `Y_l^m` lie in `H_l`. -/
theorem sphericalHarmonic_mem_sphericalHarmonicSubrepresentation (l : ℕ) (i : Fin (2 * l + 1)) :
    (fun x : S² ↦ sphericalHarmonic l i x) ∈ sphericalHarmonicSubrepresentation l :=
  Submodule.subset_span ⟨i, rfl⟩

/-- The equivariant map `v ↦ Σ_m v_m Y_l^m` from the unitary model to functions on the sphere. -/
private def harmonicSum (l : ℕ) :
    IntertwiningMap (unitaryModel (2 * l)).toRepresentation
      (((trivial ℂ SO₃ ℂ).funLeft S²).comp toSO3) where
  toLinearMap := (EuclideanSpace.basisFun (Fin (2 * l + 1)) ℂ).toBasis.constr ℂ
    fun i (x : S²) ↦ sphericalHarmonic l i x
  isIntertwining' g := (EuclideanSpace.basisFun (Fin (2 * l + 1)) ℂ).toBasis.ext fun i ↦ by
    have hg : ContRepresentation.toRepresentation ℂ SU2 _ (unitaryModel (2 * l)) g
        ((EuclideanSpace.basisFun (Fin (2 * l + 1)) ℂ).toBasis i) =
        ∑ j, matrixElement (2 * l) j i g •
          (EuclideanSpace.basisFun (Fin (2 * l + 1)) ℂ).toBasis j := by
      simpa [ContRepresentation.toMonoidHom_apply] using unitaryModel_single (2 * l) g i
    rw [LinearMap.comp_apply, LinearMap.comp_apply, hg, map_sum]
    simp only [map_smul, Module.Basis.constr_basis]
    exact (funLeft_toSO3_sphericalHarmonic l i g).symm

private theorem harmonicSum_apply (l : ℕ) (v : EuclideanSpace ℂ (Fin (2 * l + 1))) :
    harmonicSum l v = ∑ i, v i • fun x : S² ↦ sphericalHarmonic l i x := by
  rw [← IntertwiningMap.toLinearMap_apply]
  simp [harmonicSum, Module.Basis.constr_apply_fintype]

private theorem injective_harmonicSum (l : ℕ) : Function.Injective (harmonicSum l) := by
  have := isIrreducible_unitaryModel (2 * l)
  refine (IsIrreducible.injective_or_eq_zero (harmonicSum l)).resolve_right fun h ↦ ?_
  -- The value at the north pole for the coefficients `e_l` is the normalizing constant of `Y_l^0`.
  have h₀ : sphericalHarmonic l l (orbitPoint 1) = 0 := by
    have := congrFun (DFunLike.congr_fun h (EuclideanSpace.single ⟨l, by omega⟩ 1))
      ⟨orbitPoint 1, by simp⟩
    rw [harmonicSum_apply] at this
    simpa [PiLp.single_apply, ite_apply] using this
  have h₁ := sphericalHarmonic_orbitPoint l ⟨l, by omega⟩ 1
  rw [h₀, matrixElement_one, ite_eq_left rfl, map_one, mul_one, eq_comm, Complex.ofReal_eq_zero,
    Real.sqrt_eq_zero (by positivity)] at h₁
  exact (by positivity : (0 : ℝ) < (2 * l + 1) / (4 * Real.pi)).ne' h₁

/-- **`H_l` is the unitary model of dimension `2l + 1`.** The equivalence of representations of
`SU(2)` which sends `v` to `Σ_m v_m Y_l^m`, where `SU(2)` acts on `H_l` through the double cover
`TauCeti.SU2.toSO3` of `SO(3)`. -/
def unitaryModelEquivSphericalHarmonic (l : ℕ) :
    (unitaryModel (2 * l)).toRepresentation.Equiv
      ((sphericalHarmonicSubrepresentation l).res toSO3).toRepresentation :=
  (harmonicSum l).equivOfRange (injective_harmonicSum l) <| by
    rw [Subrepresentation.toSubmodule_res, toSubmodule_sphericalHarmonicSubrepresentation]
    exact Module.Basis.constr_range ..

/-- The values of the function on the sphere which corresponds to the vector `v`. -/
@[simp↓]
theorem unitaryModelEquivSphericalHarmonic_apply (l : ℕ) (v : EuclideanSpace ℂ (Fin (2 * l + 1)))
    (x : S²) :
    (unitaryModelEquivSphericalHarmonic l v : S² → ℂ) x = ∑ i, v i * sphericalHarmonic l i x := by
  rw [unitaryModelEquivSphericalHarmonic, IntertwiningMap.equivOfRange_apply_coe,
    harmonicSum_apply]
  simp

/-- **The spherical harmonics of degree `l` form an irreducible representation of `SO(3)`.** -/
theorem isIrreducible_sphericalHarmonicSubrepresentation (l : ℕ) :
    (sphericalHarmonicSubrepresentation l).toRepresentation.IsIrreducible :=
  have := (unitaryModelEquivSphericalHarmonic l).isIrreducible (isIrreducible_unitaryModel (2 * l))
  .of_comp toSO3 (hρ := by rwa [Subrepresentation.toRepresentation_res] at this)

/-- The space of spherical harmonics of degree `l` has dimension `2l + 1`. -/
@[simp]
theorem finrank_sphericalHarmonicSubrepresentation (l : ℕ) :
    Module.finrank ℂ (sphericalHarmonicSubrepresentation l).toSubmodule = 2 * l + 1 := by
  rw [← Subrepresentation.toSubmodule_res toSO3,
    ← (unitaryModelEquivSphericalHarmonic l).toLinearEquiv.finrank_eq, finrank_euclideanSpace_fin]

/-- The `2l + 1` spherical harmonics of degree `l` are linearly independent on the unit sphere. -/
theorem linearIndependent_sphericalHarmonic (l : ℕ) :
    LinearIndependent ℂ fun (i : Fin (2 * l + 1)) (x : S²) ↦ sphericalHarmonic l i x := by
  rw [linearIndependent_iff_card_eq_finrank_span, Fintype.card_fin]
  exact (finrank_sphericalHarmonicSubrepresentation l).symm

end TauCeti.SU2

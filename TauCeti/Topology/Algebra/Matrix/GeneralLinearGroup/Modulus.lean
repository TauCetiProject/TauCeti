/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Block.Triangular
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Elementary
public import TauCeti.Topology.Algebra.Group.ContinuousAut.Modulus.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Block.LeviProjection
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Elementary.TorsionFree
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Stability.SpecialLinear

/-!
# The modulus of conjugation on `GL m R` and on its standard Levi subgroups

Let `R` be a commutative ring with a topology such that `GL m R` is a locally compact
nonarchimedean group (`Matrix.GeneralLinearGroup.instNonarchimedeanGroup`). If the transvections
generate the matrices of determinant one, then `GL m R` is unimodular: conjugations have modulus
`1`. The same holds for a block diagonal subgroup, if the transvections in each block generate the
matrices of determinant one. Both hypotheses hold if `R` has finitely many maximal ideals, for
instance for a nonarchimedean local field or a finite product of such fields.

The modulus is a homomorphism to `ℚ≥0` that is trivial on the centre, and such a homomorphism is
trivial (`TauCeti.monoidHom_generalLinearGroup_eq_one_of_scalar`): it is trivial on the
transvections, which are conjugate to their inverses by elements of finite order, and some power of
every element of `GL m R` is the product of a scalar matrix and a matrix of determinant one.

## Main results

* `Matrix.GeneralLinearGroup.modulus_conj_eq_one_of_elementarySubgroup_eq_ker_det`: conjugations of
  `GL m R` have modulus `1` if the transvections generate the matrices of determinant one.
* `Matrix.GeneralLinearGroup.modulus_conj_eq_one`: this holds if `R` has finitely many maximal
  ideals.
* `TauCeti.modulus_conj_leviSubgroup_eq_one_of_elementarySubgroup_eq_ker_det`: conjugations of a
  standard Levi subgroup have modulus `1` if, in each diagonal block, the transvections generate the
  matrices of determinant one.
* `TauCeti.modulus_conj_leviSubgroup_eq_one`: this holds if `R` has finitely many maximal ideals.

## References

* C. Bushnell and G. Henniart, *The local Langlands conjecture for GL(2)*, §7.
-/

public section

open Matrix

namespace TauCeti

variable {m : Type*} [Fintype m] [DecidableEq m] {R : Type*} [CommRing R] [TopologicalSpace R]

/-- **`GL m R` is unimodular** if the transvections generate the matrices of determinant one:
conjugations have modulus `1`. -/
theorem _root_.Matrix.GeneralLinearGroup.modulus_conj_eq_one_of_elementarySubgroup_eq_ker_det
    [NonarchimedeanGroup (GL m R)] [WeaklyLocallyCompactSpace (GL m R)]
    (h : elementarySubgroup m R = GeneralLinearGroup.det.ker) (g : GL m R) :
    ContinuousAut.modulus (GL m R) (ContinuousAut.conj g) = 1 :=
  DFunLike.congr_fun (monoidHom_generalLinearGroup_eq_one_of_scalar h
    (f := (ContinuousAut.modulus (GL m R)).comp ContinuousAut.conj) fun c ↦
      ContinuousAut.modulus_conj_eq_one_of_mem_center (scalar_mem_center c)) g

/-- **`GL m R` is unimodular** over a commutative ring with finitely many maximal ideals, such as a
field: conjugations have modulus `1`. -/
@[simp]
theorem _root_.Matrix.GeneralLinearGroup.modulus_conj_eq_one [Finite (MaximalSpectrum R)]
    [NonarchimedeanGroup (GL m R)] [WeaklyLocallyCompactSpace (GL m R)] (g : GL m R) :
    ContinuousAut.modulus (GL m R) (ContinuousAut.conj g) = 1 :=
  GeneralLinearGroup.modulus_conj_eq_one_of_elementarySubgroup_eq_ker_det
    (elementarySubgroup_eq_ker_det_of_finite_maximalSpectrum m) g

section Levi

variable {α : Type*} {b : m → α} [NonarchimedeanGroup (leviSubgroup b R)]
  [WeaklyLocallyCompactSpace (leviSubgroup b R)]

/-- **A standard Levi subgroup of `GL m R` is unimodular** if, for each diagonal block, the
transvections generate the matrices of determinant one: conjugations have modulus `1`. -/
theorem modulus_conj_leviSubgroup_eq_one_of_elementarySubgroup_eq_ker_det
    (h : ∀ a [Fintype {i // b i = a}],
      elementarySubgroup {i // b i = a} R = GeneralLinearGroup.det.ker) (g : leviSubgroup b R) :
    ContinuousAut.modulus (leviSubgroup b R) (ContinuousAut.conj g) = 1 :=
  DFunLike.congr_fun (monoidHom_leviSubgroup_eq_one_of_center h
    (f := (ContinuousAut.modulus (leviSubgroup b R)).comp ContinuousAut.conj) fun _ hz ↦
      ContinuousAut.modulus_conj_eq_one_of_mem_center hz) g

/-- **The standard Levi subgroups of `GL m R` are unimodular** over a commutative ring with finitely
many maximal ideals, such as a field: conjugations have modulus `1`. -/
@[simp]
theorem modulus_conj_leviSubgroup_eq_one [Finite (MaximalSpectrum R)] (g : leviSubgroup b R) :
    ContinuousAut.modulus (leviSubgroup b R) (ContinuousAut.conj g) = 1 :=
  modulus_conj_leviSubgroup_eq_one_of_elementarySubgroup_eq_ker_det
    (fun _ _ ↦ elementarySubgroup_eq_ker_det_of_finite_maximalSpectrum _) g

end Levi

end TauCeti

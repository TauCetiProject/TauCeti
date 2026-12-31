/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Block.Triangular
public import TauCeti.Topology.Algebra.Group.ContinuousAut.Modulus.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Block.LeviProjection
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Elementary.TorsionFree
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Stability.SpecialLinear

/-!
# The modulus of conjugation on `GL m R` and on its standard Levi subgroups

Let `R` be a commutative ring with finitely many maximal ideals and with a topology such that
`GL m R` is a locally compact nonarchimedean group, for instance a nonarchimedean local field or a
finite product of such fields (`Matrix.GeneralLinearGroup.instNonarchimedeanGroup`). The group
`GL m R` and its block diagonal subgroups are unimodular: conjugations have modulus `1`.

The modulus is a homomorphism to `ℚ≥0` that is trivial on the centre, and such a homomorphism is
trivial (`TauCeti.monoidHom_generalLinearGroup_eq_one_of_scalar`): it is trivial on the
transvections, which are conjugate to their inverses by elements of finite order, and some power of
every element of `GL m R` is the product of a scalar matrix and a matrix of determinant one.

## Main results

* `Matrix.GeneralLinearGroup.modulus_conj_eq_one`: conjugations of `GL m R` have modulus `1`.
* `TauCeti.modulus_conj_leviSubgroup_eq_one`: conjugations of a standard Levi subgroup have
  modulus `1`.

## References

* C. Bushnell and G. Henniart, *The local Langlands conjecture for GL(2)*, §7.
-/

public section

open Matrix

namespace TauCeti

variable {m : Type*} [Fintype m] [DecidableEq m] {R : Type*} [CommRing R]
  [Finite (MaximalSpectrum R)] [TopologicalSpace R]

/-- **`GL m R` is unimodular**: conjugations have modulus `1`. -/
@[simp]
theorem _root_.Matrix.GeneralLinearGroup.modulus_conj_eq_one [NonarchimedeanGroup (GL m R)]
    [WeaklyLocallyCompactSpace (GL m R)] (g : GL m R) :
    ContinuousAut.modulus (GL m R) (ContinuousAut.conj g) = 1 :=
  DFunLike.congr_fun (monoidHom_generalLinearGroup_eq_one_of_scalar
    (elementarySubgroup_eq_ker_det_of_finite_maximalSpectrum m)
    (f := (ContinuousAut.modulus (GL m R)).comp ContinuousAut.conj) fun c ↦ by
      have h : GeneralLinearGroup.scalar m c ∈ (ContinuousAut.conj : GL m R →* _).ker :=
        ContinuousAut.ker_conj (G := GL m R) ▸ scalar_mem_center c
      rw [MonoidHom.comp_apply, MonoidHom.mem_ker.1 h, map_one]) g

/-- **The standard Levi subgroups of `GL m R` are unimodular**: conjugations have modulus `1`. -/
@[simp]
theorem modulus_conj_leviSubgroup_eq_one {α : Type*} {b : m → α}
    [NonarchimedeanGroup (leviSubgroup b R)] [WeaklyLocallyCompactSpace (leviSubgroup b R)]
    (g : leviSubgroup b R) :
    ContinuousAut.modulus (leviSubgroup b R) (ContinuousAut.conj g) = 1 :=
  DFunLike.congr_fun (monoidHom_leviSubgroup_eq_one_of_center
    (fun _ _ ↦ elementarySubgroup_eq_ker_det_of_finite_maximalSpectrum _)
    (f := (ContinuousAut.modulus (leviSubgroup b R)).comp ContinuousAut.conj) fun z hz ↦ by
      rw [← ContinuousAut.ker_conj, MonoidHom.mem_ker] at hz
      rw [MonoidHom.comp_apply, hz, map_one]) g

end TauCeti

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.WittVector.Isocrystal
public import TauCeti.RingTheory.Isocrystal.DecentBasis.WittVector

/-!
# Slopes of one-dimensional isocrystals

Let `k` be a field of characteristic `p`. The standard one-dimensional isocrystal
`StandardOneDimIsocrystal p k m` has Frobenius `p ^ m • φ`, where `φ` is the Frobenius of
`K(p, k)`. The integer `m` is its slope. This file shows that the slope of a one-dimensional
isocrystal is unique, so the generic slope of such an isocrystal is well defined.

## Main definitions

None.

## Main results

* `TauCeti.StandardOneDimSlope.existsUnique_slope`: over an algebraically closed field, a
  one-dimensional isocrystal is isomorphic to exactly one standard isocrystal.

## References

* Mathlib, `Mathlib.RingTheory.WittVector.Isocrystal`: `WittVector.isocrystal_classification`
  gives the existence part of `existsUnique_slope`.
* Tau Ceti, `TauCeti.RingTheory.Isocrystal.DecentBasis.WittVector`:
  `WittVector.hasNewtonSlopes_standardOneDimIsocrystal_iff` gives the Newton slope of a standard
  isocrystal. `LinearMap.HasNewtonSlopes.of_linearEquiv` in
  `TauCeti.RingTheory.Isocrystal.DecentBasis` moves this slope along an isomorphism. Together
  they give the uniqueness part of `existsUnique_slope`.
-/

public section

open WittVector Module
open scoped Isocrystal

namespace TauCeti.StandardOneDimSlope

/-- Over an algebraically closed field of characteristic `p`, a one-dimensional isocrystal `V`
is isomorphic to exactly one standard one-dimensional isocrystal. -/
theorem existsUnique_slope (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [IsAlgClosed k]
    [CharP k p] (V : Type*) [AddCommGroup V] [Isocrystal p k V]
    (h_dim : finrank K(p, k) V = 1) :
    ∃! m : ℤ, Nonempty (StandardOneDimIsocrystal p k m ≃ᶠⁱ[p, k] V) := by
  obtain ⟨m, ⟨e⟩⟩ := isocrystal_classification p k V h_dim
  refine ⟨m, ⟨e⟩, fun m' ⟨e'⟩ => ?_⟩
  -- Compose `e` with the inverse of `e'` to get an isomorphism between standard isocrystals.
  let f : StandardOneDimIsocrystal p k m ≃ᶠⁱ[p, k] StandardOneDimIsocrystal p k m' :=
    { toLinearEquiv := e.toLinearEquiv.trans e'.toLinearEquiv.symm
      frob_equivariant x := by
        apply e'.toLinearEquiv.injective
        simp only [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
        rw [← e'.frob_equivariant, LinearEquiv.apply_symm_apply, e.frob_equivariant] }
  -- The standard isocrystal of slope `m` has the Newton slope `m`.
  have hm :
      (Isocrystal.frobenius p k (V := StandardOneDimIsocrystal p k m)).toLinearMap.HasNewtonSlopes
        (p : K(p, k)) (fun _ : Fin 1 => (m : ℚ)) :=
    (WittVector.hasNewtonSlopes_standardOneDimIsocrystal_iff p k m (m : ℚ)).2 rfl
  -- The isomorphism `f` moves this Newton slope to the standard isocrystal of slope `m'`.
  have h2 :
      (Isocrystal.frobenius p k (V := StandardOneDimIsocrystal p k m')).toLinearMap.HasNewtonSlopes
        (p : K(p, k)) (fun _ : Fin 1 => (m : ℚ)) :=
    -- `f` commutes with Frobenius in the reverse direction, so use `symm`.
    hm.of_linearEquiv f.toLinearEquiv (fun x => (f.frob_equivariant x).symm)
  -- A Newton slope of the standard isocrystal of slope `m'` equals `m'`.
  have h3 := (WittVector.hasNewtonSlopes_standardOneDimIsocrystal_iff p k m' (m : ℚ)).1 h2
  exact_mod_cast h3.symm

end TauCeti.StandardOneDimSlope

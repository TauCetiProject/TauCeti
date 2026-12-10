/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.BaseChange
public import TauCeti.RepresentationTheory.LinearCharacter.Eigenspace

/-!
# Character eigensubmodules of permutation representations

Let a group `G` act on a finite set `X`, and let `χ : G →* kˣ` be a linear character with values in
a commutative ring `k`. This file computes the `χ`-eigensubmodule
`k[X]^χ = {v | g • v = χ(g) v for all g}` of the permutation representation `k[X]`.

A vector `v` lies in `k[X]^χ` exactly when its coefficients transform by
`v(g • x) = χ(g⁻¹) v(x)`. Its coefficients along an orbit are therefore determined by the
coefficient at one point `x` of the orbit, and that coefficient is killed by `χ(s) - 1` for
every `s` in the stabilizer of `x`. When `k` has no zero divisors, `v` vanishes on every orbit
containing a point whose stabilizer is not contained in the kernel of `χ`, and on the remaining
orbits any coefficient at the chosen representative extends to an eigenvector. So `k[X]^χ` is free
on the orbits all of whose stabilizers lie in `ker χ`
(`TauCeti.charEigenspaceOfMulActionBasis`). For a commutative group, or whenever `X` is a single
orbit, the stabilizers of the points of an orbit are conjugate and the condition can be checked
at any one point.

For the trivial character this recovers the orbit-sum basis of the invariants
(`TauCeti.invariantOrbitSumBasis`). For a faithful character of a finite group acting on the
primes of a number field lying above a set of primes of a subfield, the orbits are the primes
below and the stabilizers are their decomposition groups, so the dimension of the eigenspace
counts the primes that split completely. This is the count of the primes above `p` that split
completely in the fixed field of a totally odd character in Gross's `p`-adic regulator.

## Main results

* `TauCeti.mem_charEigenspace_ofMulAction_iff`: `v ∈ k[X]^χ` iff `v(g • x) = χ(g⁻¹) v(x)` for
  all `g` and `x`.
* `TauCeti.coeff_eq_zero_of_mem_charEigenspace_ofMulAction`: over a ring without zero divisors,
  an eigenvector vanishes at a point whose stabilizer is not contained in `ker χ`.
* `TauCeti.charEigenspaceOfMulActionBasis`: for finite `X` and `k` without zero divisors,
  `k[X]^χ` is free on the orbits all of whose stabilizers lie in `ker χ`, the coordinate at an
  orbit being the coefficient at its chosen representative; at another point `g • ω.out` of the
  orbit the coefficient is the coordinate times the unit `χ(g⁻¹)`
  (`TauCeti.coeff_smul_out_eq_mul_repr`).
* `TauCeti.finrank_charEigenspace_ofMulAction`: over a domain, the rank of `k[X]^χ` is the number
  of those orbits; `TauCeti.finrank_charEigenspace_baseChange_ofMulAction` is the same count for
  a permutation lattice `R[X]` after scalar extension to a domain.

## References

* B. H. Gross, *p-adic L-series at s = 0*, J. Fac. Sci. Univ. Tokyo Sect. IA Math. 28 (1981),
  979–994, §1.
* S. Dasgupta, M. Kakde and K. Ventullo, *On the Gross–Stark conjecture*, Ann. of Math. 188
  (2018), 833–870, §1.
-/

public section

namespace TauCeti

open Representation MulAction MonoidAlgebra

variable {k G X : Type*} [CommRing k] [Group G] [MulAction G X] (χ : G →* kˣ)

/-- **Eigenvectors of a permutation representation**: a vector `v` of `k[X]` lies in the
`χ`-eigensubmodule exactly when its coefficients transform by `v(g • x) = χ(g⁻¹) v(x)`. -/
theorem mem_charEigenspace_ofMulAction_iff {v : k[X]} :
    v ∈ (ofMulAction k G X).charEigenspace χ ↔
      ∀ (g : G) (x : X), v.coeff (g • x) = (χ g⁻¹ : k) * v.coeff x := by
  rw [mem_charEigenspace_iff]
  refine ⟨fun hv g x ↦ ?_, fun hv g ↦ ?_⟩
  · have h := congrArg (fun w : k[X] ↦ w.coeff x) (hv g⁻¹)
    simpa only [coeff_ofMulAction, inv_inv, coeff_smul_apply, smul_eq_mul] using h
  · ext x
    rw [coeff_ofMulAction, hv, coeff_smul_apply, smul_eq_mul, inv_inv]

variable {χ}

/-- **Eigenvectors vanish at points with large stabilizers**: over a ring without zero divisors,
a vector of the `χ`-eigensubmodule of `k[X]` has zero coefficient at every point whose stabilizer
is not contained in the kernel of `χ`. -/
theorem coeff_eq_zero_of_mem_charEigenspace_ofMulAction [NoZeroDivisors k] {v : k[X]}
    (hv : v ∈ (ofMulAction k G X).charEigenspace χ) {x : X} (hx : ¬stabilizer G x ≤ χ.ker) :
    v.coeff x = 0 := by
  obtain ⟨g, hg, hgχ⟩ := not_le_iff_exists_mem_notMem.1 hx
  have h := (mem_charEigenspace_ofMulAction_iff χ).1 hv g⁻¹ x
  rw [inv_smul_eq_iff.2 (mem_stabilizer_iff.1 hg).symm, inv_inv] at h
  have hne : (χ g : k) - 1 ≠ 0 := by
    rw [sub_ne_zero, Ne, Units.val_eq_one]
    exact hgχ
  refine (mul_eq_zero.1 ?_).resolve_left hne
  rw [sub_mul, one_mul, ← h, sub_self]

/-- An eigenvector vanishes on the whole orbit of a point whose stabilizer is not contained in the
kernel of `χ`. -/
private theorem coeff_eq_zero_of_mem_orbit_of_not_le [NoZeroDivisors k] {v : k[X]}
    (hv : v ∈ (ofMulAction k G X).charEigenspace χ) {x y : X} (hy : y ∈ orbit G x)
    (hx : ¬stabilizer G x ≤ χ.ker) : v.coeff y = 0 := by
  obtain ⟨g, rfl⟩ := hy
  rw [(mem_charEigenspace_ofMulAction_iff χ).1 hv, coeff_eq_zero_of_mem_charEigenspace_ofMulAction
    hv hx, mul_zero]

variable (χ)

/-- A group element carrying the chosen representative of the orbit of `y` to `y`. -/
private noncomputable def toOrbitOut (y : X) : G :=
  (Classical.choose (Quotient.mk_out (s := orbitRel G X) y : ∃ g : G, g • y = _))⁻¹

private theorem toOrbitOut_smul_out (y : X) :
    toOrbitOut (G := G) y • (Quotient.mk'' y : orbitRel.Quotient G X).out = y := by
  rw [toOrbitOut, inv_smul_eq_iff]
  exact (Classical.choose_spec (Quotient.mk_out (s := orbitRel G X) y :
    ∃ g : G, g • y = _)).symm

/-- The orbits all of whose points have stabilizers contained in the kernel of `χ`. -/
private abbrev GoodOrbit (χ : G →* kˣ) (X : Type*) [MulAction G X] :=
  {ω : orbitRel.Quotient G X // ∀ x ∈ ω.orbit, stabilizer G x ≤ χ.ker}

open Classical in
/-- The coefficient function of the eigenvector with coefficient `c ω` at the chosen
representative of each good orbit `ω`, and zero on the other orbits. -/
private noncomputable def eigenCoeff (c : GoodOrbit χ X → k) (y : X) : k :=
  if h : ∀ x ∈ orbit G y, stabilizer G x ≤ χ.ker then
    (χ (toOrbitOut y)⁻¹ : k) * c ⟨Quotient.mk'' y, h⟩
  else 0

/-- Two points of one orbit have related chosen elements: `χ(t_{g • y}) = χ(g) χ(t_y)`, when the
stabilizer of the representative lies in `ker χ`. -/
private theorem map_toOrbitOut_smul (g : G) (y : X)
    (h : stabilizer G (Quotient.mk'' y : orbitRel.Quotient G X).out ≤ χ.ker) :
    χ (toOrbitOut (g • y)) = χ g * χ (toOrbitOut y) := by
  have hmk : (Quotient.mk'' (g • y) : orbitRel.Quotient G X) = Quotient.mk'' y :=
    Quotient.sound' (mem_orbit y g)
  have hmem : (toOrbitOut (g • y))⁻¹ * (g * toOrbitOut y) ∈
      stabilizer G (Quotient.mk'' y : orbitRel.Quotient G X).out := by
    rw [mem_stabilizer_iff, mul_smul, mul_smul, toOrbitOut_smul_out, inv_smul_eq_iff, ← hmk,
      toOrbitOut_smul_out]
  have := h hmem
  rw [MonoidHom.mem_ker, map_mul, map_inv, inv_mul_eq_one] at this
  rw [this, map_mul]

private theorem eigenCoeff_smul (c : GoodOrbit χ X → k) (g : G) (y : X) :
    eigenCoeff χ c (g • y) = (χ g⁻¹ : k) * eigenCoeff χ c y := by
  have hmk : (Quotient.mk'' (g • y) : orbitRel.Quotient G X) = Quotient.mk'' y :=
    Quotient.sound' (mem_orbit y g)
  unfold eigenCoeff
  by_cases h : ∀ x ∈ orbit G y, stabilizer G x ≤ χ.ker
  · have h' : ∀ x ∈ orbit G (g • y), stabilizer G x ≤ χ.ker := orbit_smul g y ▸ h
    have hout := h _ ⟨_, inv_smul_eq_iff.2 (toOrbitOut_smul_out y).symm⟩
    have hc : c ⟨Quotient.mk'' (g • y), h'⟩ = c ⟨Quotient.mk'' y, h⟩ :=
      congrArg c (Subtype.ext hmk)
    rw [dite_eq_left h, dite_eq_left h', hc]
    simp only [map_inv, map_toOrbitOut_smul χ g y hout, mul_inv_rev, Units.val_mul]
    ring
  · have h' : ¬∀ x ∈ orbit G (g • y), stabilizer G x ≤ χ.ker := orbit_smul g y ▸ h
    rw [dite_eq_right h, dite_eq_right h', mul_zero]

variable (k G X) [Finite X] [NoZeroDivisors k]

/-- The coordinates of an eigenvector at the representatives of the good orbits; the inverse
extends such coordinates along the orbits by the character. -/
private noncomputable def charEigenspaceEquivFun :
    (ofMulAction k G X).charEigenspace χ ≃ₗ[k] (GoodOrbit χ X → k) where
  toFun v ω := (v : k[X]).coeff ω.val.out
  map_add' v w := by ext; simp
  map_smul' r v := by ext; simp
  invFun c := ⟨ofCoeff (Finsupp.equivFunOnFinite.symm (eigenCoeff χ c)),
    (mem_charEigenspace_ofMulAction_iff χ).2 fun g y ↦ by
      simpa [coeff_ofCoeff] using eigenCoeff_smul χ c g y⟩
  left_inv v := by
    refine Subtype.ext (MonoidAlgebra.coeff_injective (Finsupp.ext fun y ↦ ?_))
    simp only [Finsupp.coe_equivFunOnFinite_symm, eigenCoeff]
    split_ifs with h
    · conv_rhs => rw [← toOrbitOut_smul_out (G := G) y]
      rw [(mem_charEigenspace_ofMulAction_iff χ).1 v.property]
    · simp only [not_forall, exists_prop] at h
      obtain ⟨x, hx, hxχ⟩ := h
      exact (coeff_eq_zero_of_mem_orbit_of_not_le v.property (mem_orbit_symm.1 hx) hxχ).symm
  right_inv c := by
    ext ⟨ω, hω⟩
    simp only [Finsupp.coe_equivFunOnFinite_symm, eigenCoeff]
    have hmk : (Quotient.mk'' ω.out : orbitRel.Quotient G X) = ω := Quotient.out_eq' ω
    have h : ∀ x ∈ orbit G ω.out, stabilizer G x ≤ χ.ker := by
      rw [← orbitRel.Quotient.orbit_mk, hmk]
      exact hω
    rw [dite_eq_left h]
    have hst : toOrbitOut ω.out ∈ stabilizer G ω.out := by
      rw [mem_stabilizer_iff]
      conv_rhs => rw [← toOrbitOut_smul_out (G := G) ω.out]
      rw [hmk]
    have hone : χ (toOrbitOut ω.out) = 1 := hω _ (orbitRel.Quotient.mem_orbit.2 hmk) hst
    rw [map_inv, hone, inv_one, Units.val_one, one_mul]
    exact congrArg c (Subtype.ext hmk)

/-- **The eigenvector basis of a permutation representation.** For a group `G` acting on a finite
set `X` and a linear character `χ : G →* kˣ` with values in a ring without zero divisors, the
`χ`-eigensubmodule of `k[X]` is free on the orbits all of whose stabilizers are contained in
`ker χ`. The coordinate of an eigenvector at such an orbit `ω` is its coefficient at the chosen
representative `ω.out` (`TauCeti.charEigenspaceOfMulActionBasis_repr_apply`), and the basis
vector at `ω` has coefficient `χ(g⁻¹)` at `g • ω.out`
(`TauCeti.coeff_charEigenspaceOfMulActionBasis_smul_out`). -/
noncomputable def charEigenspaceOfMulActionBasis :
    Module.Basis {ω : orbitRel.Quotient G X // ∀ x ∈ ω.orbit, stabilizer G x ≤ χ.ker} k
      ((ofMulAction k G X).charEigenspace χ) :=
  .ofEquivFun (charEigenspaceEquivFun k G X χ)

variable {k G X χ}

/-- The coordinate of an eigenvector at an orbit is its coefficient at the representative. -/
@[simp]
theorem charEigenspaceOfMulActionBasis_repr_apply (v : (ofMulAction k G X).charEigenspace χ)
    (ω : {ω : orbitRel.Quotient G X // ∀ x ∈ ω.orbit, stabilizer G x ≤ χ.ker}) :
    (charEigenspaceOfMulActionBasis k G X χ).repr v ω = (v : k[X]).coeff ω.val.out :=
  Module.Basis.ofEquivFun_repr_apply _ v ω

/-- The coefficient of an eigenvector at the point `g • ω.out` of an orbit `ω` is `χ(g⁻¹)` times
its coordinate at `ω`. -/
theorem coeff_smul_out_eq_mul_repr (v : (ofMulAction k G X).charEigenspace χ)
    (ω : {ω : orbitRel.Quotient G X // ∀ x ∈ ω.orbit, stabilizer G x ≤ χ.ker}) (g : G) :
    (v : k[X]).coeff (g • ω.val.out) =
      (χ g⁻¹ : k) * (charEigenspaceOfMulActionBasis k G X χ).repr v ω := by
  rw [charEigenspaceOfMulActionBasis_repr_apply,
    (mem_charEigenspace_ofMulAction_iff χ).1 v.property]

/-- The basis vector at an orbit `ω` has coefficient `χ(g⁻¹)` at the point `g • ω.out`. -/
@[simp]
theorem coeff_charEigenspaceOfMulActionBasis_smul_out
    (ω : {ω : orbitRel.Quotient G X // ∀ x ∈ ω.orbit, stabilizer G x ≤ χ.ker}) (g : G) :
    (charEigenspaceOfMulActionBasis k G X χ ω : k[X]).coeff (g • ω.val.out) = (χ g⁻¹ : k) := by
  rw [coeff_smul_out_eq_mul_repr, Module.Basis.repr_self, Finsupp.single_eq_same, mul_one]

/-- The basis vector at an orbit `ω` vanishes off `ω`. -/
theorem coeff_charEigenspaceOfMulActionBasis_of_notMem
    (ω : {ω : orbitRel.Quotient G X // ∀ x ∈ ω.orbit, stabilizer G x ≤ χ.ker}) {y : X}
    (hy : y ∉ ω.val.orbit) : (charEigenspaceOfMulActionBasis k G X χ ω : k[X]).coeff y = 0 := by
  classical
  rw [charEigenspaceOfMulActionBasis, Module.Basis.coe_ofEquivFun]
  change eigenCoeff χ (Pi.single ω 1) y = 0
  unfold eigenCoeff
  split_ifs with h
  · rw [Pi.single_eq_of_ne (fun he ↦ hy (orbitRel.Quotient.mem_orbit.2 (congrArg Subtype.val he))),
      mul_zero]
  · rfl

variable (k G X χ)

/-- **The rank of an eigensubmodule of a permutation representation**: over a domain, the
`χ`-eigensubmodule of `k[X]` has rank the number of orbits all of whose stabilizers are contained
in `ker χ`. -/
theorem finrank_charEigenspace_ofMulAction [IsDomain k] :
    Module.finrank k ((ofMulAction k G X).charEigenspace χ) =
      Nat.card {ω : orbitRel.Quotient G X // ∀ x ∈ ω.orbit, stabilizer G x ≤ χ.ker} := by
  rw [Module.finrank_eq_nat_card_basis (charEigenspaceOfMulActionBasis k G X χ)]

/-- **The rank of an eigensubmodule of a base-changed permutation lattice**: for an `R`-algebra
`A` which is a domain, the `χ`-eigensubmodule of `A ⊗[R] R[X]` has rank the number of orbits all
of whose stabilizers are contained in `ker χ`. For `R = ℤ` this computes the `χ`-component of a
permutation lattice tensored with a field. -/
theorem finrank_charEigenspace_baseChange_ofMulAction (R : Type*) [CommSemiring R] {A : Type*}
    [CommRing A] [IsDomain A] [Algebra R A] (χ : G →* Aˣ) :
    Module.finrank A (((ofMulAction R G X).baseChange A).charEigenspace χ) =
      Nat.card {ω : orbitRel.Quotient G X // ∀ x ∈ ω.orbit, stabilizer G x ≤ χ.ker} := by
  rw [((baseChangeOfMulActionEquiv R A G X).charEigenspaceEquiv χ).finrank_eq,
    finrank_charEigenspace_ofMulAction]

end TauCeti

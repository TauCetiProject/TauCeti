/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.QuotientGroup.Basic
public import TauCeti.NumberTheory.HeckeRing.NormalSubgroup
public import TauCeti.RepresentationTheory.OfMulAction.Hecke.DoubleCoset

/-!
# The Hecke algebra of a normal level is a group algebra

Let `U` be a normal subgroup of a group `G` and `A` a commutative ring. Then `G` acts on the
quotient group `Q = G ⧸ U` by left multiplication through `G → Q`, the point stabilizers are all
equal to `U`, and `U` acts trivially on `Q`, so the stabilizer orbits are points
(`TauCeti.FiniteStabilizerOrbits.of_normal`). An element `h` of the Hecke algebra
of level `U`, `H(G, U; A) = Fun_G(Q × Q, A)` (`TauCeti.HeckeAlgebraLevel`), is determined by its
first row: `h(x, y) = h(1, x⁻¹ y)` by invariance. The map `h ↦ ∑_q h(1, q) q` is an isomorphism
of `A`-algebras `H(G, U; A) ≃ₐ[A] A[G ⧸ U]` (`TauCeti.HeckeAlgebraLevel.toMonoidAlgebraAlgEquiv`):
it is the comparison of `H(G, U; A)` with the double-coset Hecke ring
(`TauCeti.HeckeAlgebraLevel.toHeckeRingAlgEquiv`) followed by the isomorphism of that ring with the
group algebra (`HeckeCosetModule.quotientAlgEquiv`). It sends the basis element of the double coset
`UgU = gU` to `g U` (`TauCeti.HeckeAlgebraLevel.toMonoidAlgebraAlgEquiv_indicator_orbit`).

## Main definitions

* `TauCeti.HeckeAlgebraLevel.toMonoidAlgebraAlgEquiv`: for `U` normal, the isomorphism
  `H(G, U; A) ≃ₐ[A] A[G ⧸ U]`, `h ↦ ∑_q h(1, q) q`.

## Main results

* `TauCeti.HeckeAlgebraLevel.apply_eq_apply_one_inv_mul`: `h(x, y) = h(1, x⁻¹ y)`.
* `TauCeti.HeckeAlgebraLevel.coeff_toMonoidAlgebraAlgEquiv_apply`,
  `TauCeti.HeckeAlgebraLevel.toMonoidAlgebraAlgEquiv_symm_apply`: the isomorphism and its inverse
  on coefficients.
* `TauCeti.HeckeAlgebraLevel.toMonoidAlgebraAlgEquiv_indicator_orbit`: the isomorphism sends the
  indicator of the diagonal orbit of `(x, y)` to `x⁻¹ y`.
* `TauCeti.HeckeAlgebraLevel.coe_rightAction_indicator_orbit`: the basis element of the double
  coset `UgU = gU` acts on `V^U` by `ρ(g)⁻¹`.

## References

* D. Treumann and A. Venkatesh, *Functoriality, Smith theory, and the Brauer homomorphism*,
  Ann. of Math. 183 (2016), §2.10, (2.10.1)–(2.10.3), pp. 187–188 (arXiv:1407.2346v1 §2.10).
-/

public section
noncomputable section

open MulAction

namespace TauCeti

namespace HeckeAlgebraLevel

variable {G : Type*} [Group G] {U : Subgroup G} [U.Normal] {A : Type*} [CommRing A]

/-- An element of the Hecke algebra of a normal level is determined by its first row:
`h(x, y) = h(1, x⁻¹ y)`. -/
theorem apply_eq_apply_one_inv_mul (h : HeckeAlgebraLevel G U A) (x y : G ⧸ U) :
    (h : (G ⧸ U) × (G ⧸ U) → A) (x, y) = (h : (G ⧸ U) × (G ⧸ U) → A) (1, x⁻¹ * y) := by
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
  rw [← PermutationHecke.apply_smul h a⁻¹, QuotientGroup.smul_eq_mk_mul,
    QuotientGroup.smul_eq_mk_mul, QuotientGroup.mk_inv, inv_mul_cancel]

variable (G U A) in
/-- **The Hecke algebra of a normal level is the group algebra of the quotient**: for `U` normal,
`h ↦ ∑_q h(1, q) q` is an isomorphism of `A`-algebras `H(G, U; A) ≃ₐ[A] A[G ⧸ U]`. It is the
composite through the double-coset Hecke ring of `U`. -/
def toMonoidAlgebraAlgEquiv : HeckeAlgebraLevel G U A ≃ₐ[A] MonoidAlgebra A (G ⧸ U) :=
  (toHeckeRingAlgEquiv G U A).trans (HeckeCosetModule.quotientAlgEquiv U A)

/-- The coefficient of `q` in the image of `h` is `h(1, q)`. -/
@[simp]
theorem coeff_toMonoidAlgebraAlgEquiv_apply (h : HeckeAlgebraLevel G U A) (q : G ⧸ U) :
    (toMonoidAlgebraAlgEquiv G U A h).coeff q = (h : (G ⧸ U) × (G ⧸ U) → A) (1, q) := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
  rw [toMonoidAlgebraAlgEquiv, AlgEquiv.trans_apply, HeckeCosetModule.coeff_quotientAlgEquiv_apply,
    HeckeCoset.quotientEquiv_symm_mk, toHeckeRingAlgEquiv_apply_mk, QuotientGroup.mk_one]

/-- The inverse sends `f` to `(x, y) ↦ f(x⁻¹ y)`. -/
@[simp]
theorem toMonoidAlgebraAlgEquiv_symm_apply (f : MonoidAlgebra A (G ⧸ U)) (x y : G ⧸ U) :
    ((toMonoidAlgebraAlgEquiv G U A).symm f : (G ⧸ U) × (G ⧸ U) → A) (x, y) =
      f.coeff (x⁻¹ * y) := by
  rw [apply_eq_apply_one_inv_mul, ← coeff_toMonoidAlgebraAlgEquiv_apply, AlgEquiv.apply_symm_apply]

/-- The basis element of the diagonal orbit of `(x, y)`, its indicator, is sent to `x⁻¹ y`. In
particular the basis element of the double coset `UgU = gU` is sent to `g U`. -/
@[simp]
theorem toMonoidAlgebraAlgEquiv_indicator_orbit (x y : G ⧸ U) :
    toMonoidAlgebraAlgEquiv G U A ⟨_, PermutationHecke.indicator_orbit_mem (x, y)⟩ =
      MonoidAlgebra.single (x⁻¹ * y) 1 := by
  classical
  refine MonoidAlgebra.coeff_injective (Finsupp.ext fun q ↦ ?_)
  rw [coeff_toMonoidAlgebraAlgEquiv_apply, MonoidAlgebra.coeff_single, Finsupp.single_apply]
  simp only [Set.indicator_apply, Pi.one_apply]
  refine if_congr ⟨fun ⟨g, hg⟩ ↦ ?_, fun h ↦ ?_⟩ rfl rfl
  · simp only [Prod.smul_mk, Prod.mk.injEq, QuotientGroup.smul_eq_mk_mul] at hg
    rw [← hg.2, eq_inv_of_mul_eq_one_left hg.1]
  · obtain ⟨a, ha⟩ := QuotientGroup.mk_surjective x⁻¹
    exact ⟨a, by simp [QuotientGroup.smul_eq_mk_mul, ha, h]⟩

/-- **A double coset of a normal level acts on invariants by the inverse.** For `U` normal, the
basis element of the double coset `UgU = gU`, the indicator of the orbit of `(U, gU)`, acts on
`V^U` by `v * [UgU] = ρ(g)⁻¹ v`. -/
theorem coe_rightAction_indicator_orbit {V : Type*} [AddCommGroup V] [Module A V]
    (ρ : Representation A G V) (g : G) (v : Representation.invariants (ρ.comp U.subtype)) :
    (rightAction ρ (MulOpposite.op ⟨_, PermutationHecke.indicator_orbit_mem
      (((1 : G) : G ⧸ U), (g : G ⧸ U))⟩) v : V) = ρ g⁻¹ v := by
  classical
  -- The column at `U` is the point mass at the coset `g⁻¹ U`.
  have hcol : PermutationHecke.column (⟨_, PermutationHecke.indicator_orbit_mem
      (((1 : G) : G ⧸ U), (g : G ⧸ U))⟩ : HeckeAlgebraLevel G U A) ((1 : G) : G ⧸ U) =
      Finsupp.single ((g⁻¹ : G) : G ⧸ U) 1 := by
    ext t
    -- Through `H(G, U; A) ≃ A[G ⧸ U]` the column entry at `t` is the coefficient of `t` in `gU`.
    rw [PermutationHecke.column_apply, apply_eq_apply_one_inv_mul,
      ← coeff_toMonoidAlgebraAlgEquiv_apply, toMonoidAlgebraAlgEquiv_indicator_orbit]
    simp [MonoidAlgebra.coeff_single, Finsupp.single_apply, inv_eq_iff_eq_inv]
  rw [coe_rightAction_apply, hcol, Finsupp.sum_single_index (by rw [zero_smul]), one_smul]
  obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul U g⁻¹
  rw [hu, map_mul, mul_apply_eq_comp]
  congr 1
  exact v.property u

end HeckeAlgebraLevel

end TauCeti

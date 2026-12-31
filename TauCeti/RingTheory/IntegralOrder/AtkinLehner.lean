/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

-- The standard orders `O₀(r)`, the orders `End(A ⊕ uA)` and `O₀(r) = M₂(A) ∩ End(A ⊕ rA)`.
public import TauCeti.RingTheory.IntegralOrder.Eichler
-- The Atkin–Lehner element `w_u = (0 1; u 0)` and its conjugation formulas.
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.AtkinLehner
-- The Iwahori subgroup occurs in the statement that `w_ϖ` normalizes it.
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Iwahori.Basic
-- Non-public: the index `[GL₂(A) : K₀(𝔭ᵉ)]` over a discrete valuation ring.
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Congruence.Level.Index.Local
-- Non-public: membership in the image of a principal ideal.
import TauCeti.Algebra.Algebra.Subalgebra.Span

/-!
# The Atkin–Lehner element normalizes the standard order

For a unit `u` of a commutative semiring `K`, conjugation by the Atkin–Lehner element
`w_u = (0 1; u 0)` (`TauCeti.atkinLehnerUnitGL`) exchanges the diagonal entries of a `2 × 2` matrix
and swaps the off-diagonal entries, rescaled by `u` and `u⁻¹`.

Let `A` be a commutative ring with an `A`-algebra `K` that is a field, and `r ∈ A` with nonzero
image in `K`. The standard order `O₀(r)` of `M₂(K)`, the integral matrices with lower-left entry in
`rA`, is the intersection of the orders `M₂(A)` and `End(A ⊕ rA) = d M₂(A) d⁻¹`, `d = diag(1, r)`,
the endomorphism rings of the column lattices `A ⊕ A` and `A ⊕ rA`
(`TauCeti.IntegralOrder.map_M2O0_span_singleton_eq_inf`). Conjugation by `w_r`

* carries `M₂(A)` onto `End(A ⊕ rA)` and `End(A ⊕ rA)` onto `M₂(A)`, so it exchanges the two
  orders whose intersection is `O₀(r)`;
* hence carries `O₀(r)` onto itself, and `O₀(r) = M₂(A) ∩ w_r M₂(A) w_r⁻¹`;
* normalizes the unit group `O₀(r)ˣ`.

When `A` is integrally closed and `K` is its fraction field, `M₂(A)` and `End(A ⊕ rA)` are maximal
orders (`TauCeti.IntegralOrder.isMaximalOrder_bot_matrix`), and `O₀(r)` is an Eichler order
(`TauCeti.IntegralOrder.isEichlerOrder_map_M2O0_span_singleton`). Over a local principal ideal
domain they are the only pair of maximal orders meeting in `O₀(r)`
(`TauCeti.IntegralOrder.isMaximalOrder_and_isMaximalOrder_and_inf_eq_map_M2O0_span_singleton_iff`);
over a discrete valuation ring with `rA = 𝔭ᵉ` they are the endomorphism rings of the two ends of a
path of length `e` in the tree of lattices. For `r = ϖ` a uniformizer this is the local form of the
*adjacent order* of an Eichler order at a split place: the Eichler order of level `𝔭` attached to
the maximal order `M₂(A)` is `M₂(A) ∩ n M₂(A) n⁻¹` for `n = (0 1; ϖ 0)`, and `n` normalizes it.

When `A → K` is injective, the units of the image of `O₀(r)` in `M₂(K)` are the image of the
congruence level `K₀(r) ⊆ GL₂(A)`, and those of `M₂(A)` are the image of `GL₂(A)`
(`TauCeti.relIndex_units_map_M2O0_bot_matrix`). Transporting by `w_r`, the two orders meeting in
`O₀(r)` give the same unit index:

```text
[End(A ⊕ rA)ˣ : O₀(r)ˣ] = [M₂(A)ˣ : O₀(r)ˣ] = [GL₂(A) : K₀(r)].
```

Over a discrete valuation ring with residue field of size `q` this index is `qᵉ⁻¹ (q + 1)` at
level `𝔭ᵉ`, `e ≥ 1`, for either of these two orders.

## Main results

* `TauCeti.IntegralOrder.map_innerAut_atkinLehnerUnitGL_bot_matrix` and
  `TauCeti.IntegralOrder.map_innerAut_atkinLehnerUnitGL_map_innerAut_diagonal_bot_matrix`:
  conjugation by `w_u` exchanges `M₂(A)` and `End(A ⊕ uA)`.
* `TauCeti.IntegralOrder.map_innerAut_atkinLehnerUnitGL_map_M2O0`: `w_r O₀(r) w_r⁻¹ = O₀(r)`.
* `TauCeti.IntegralOrder.inf_map_innerAut_atkinLehnerUnitGL_bot_matrix`:
  `M₂(A) ∩ w_r M₂(A) w_r⁻¹ = O₀(r)`.
* `TauCeti.IntegralOrder.atkinLehnerUnitGL_mem_normalizer_units_map_M2O0`: `w_r` normalizes
  `O₀(r)ˣ`.
* `TauCeti.atkinLehnerUnitGL_mem_normalizer_map_iwahori`: over a local ring with maximal ideal
  `(ϖ)`, `w_ϖ` normalizes the Iwahori subgroup of `GL₂`.
* `TauCeti.IntegralOrder.relIndex_units_map_M2O0_map_innerAut_diagonal_bot_matrix`: the order
  `End(A ⊕ rA)` has unit index `[GL₂(A) : K₀(r)]` over `O₀(r)`, as `M₂(A)` does.
* `TauCeti.IntegralOrder.relIndex_units_map_M2O0_maximalIdeal_pow_map_innerAut_diagonal_bot_matrix`:
  over a discrete valuation ring this index is `qᵉ⁻¹ (q + 1)` at level `𝔭ᵉ`.

## References

* J. Voight, *Quaternion Algebras*, GTM 288, 23.4.1–23.4.3 (pp. 382–383), for the standard order
  `O₀(𝔭ᵉ)` and the two maximal orders containing it, and Lemma 26.6.7 (p. 446), for the index of
  the unit group of an Eichler order.
* A. O. L. Atkin and J. Lehner, *Hecke operators on `Γ₀(m)`*, Math. Ann. 185 (1970), 134–160, for
  the involution `(0 1; N 0)` of the level `Γ₀(N)`.
-/

public section

open Matrix Matrix.GeneralLinearGroup

namespace TauCeti.IntegralOrder

section CommSemiring

variable {A K : Type*} [CommSemiring A] [CommSemiring K] [Algebra A K]

/-- **The Atkin–Lehner element carries `M₂(A)` onto `End(A ⊕ uA)`**: for a unit `u` of `K`,
`w_u M₂(A) w_u⁻¹ = d M₂(A) d⁻¹` with `d = diag(1, u)`. -/
theorem map_innerAut_atkinLehnerUnitGL_bot_matrix (u : Kˣ) :
    (⊥ : Subalgebra A K).matrix.map
        ((innerAut (atkinLehnerUnitGL u)).restrictScalars A :
          Matrix (Fin 2) (Fin 2) K →ₐ[A] Matrix (Fin 2) (Fin 2) K) =
      (⊥ : Subalgebra A K).matrix.map
        ((innerAut (GeneralLinearGroup.diagonal ![1, u])).restrictScalars A :
          Matrix (Fin 2) (Fin 2) K →ₐ[A] Matrix (Fin 2) (Fin 2) K) := by
  ext x
  rw [mem_map_innerAut_iff, mem_map_innerAut_iff, inv_mul_mul_atkinLehnerUnitGL,
    Subalgebra.mem_matrix_iff_fin_two, Subalgebra.mem_matrix_iff_fin_two]
  -- both sides list the entries `x₀₀, x₁₁, u x₀₁, u⁻¹ x₁₀`, in different orders
  simp only [coe_diagGL_inv_mul_mul_apply]
  simp [mul_comm]
  tauto

/-- **The Atkin–Lehner element carries `End(A ⊕ uA)` onto `M₂(A)`**: for a unit `u` of `K`,
`w_u (d M₂(A) d⁻¹) w_u⁻¹ = M₂(A)` with `d = diag(1, u)`. -/
theorem map_innerAut_atkinLehnerUnitGL_map_innerAut_diagonal_bot_matrix (u : Kˣ) :
    ((⊥ : Subalgebra A K).matrix.map
        ((innerAut (GeneralLinearGroup.diagonal ![1, u])).restrictScalars A :
          Matrix (Fin 2) (Fin 2) K →ₐ[A] Matrix (Fin 2) (Fin 2) K)).map
        ((innerAut (atkinLehnerUnitGL u)).restrictScalars A :
          Matrix (Fin 2) (Fin 2) K →ₐ[A] Matrix (Fin 2) (Fin 2) K) =
      (⊥ : Subalgebra A K).matrix := by
  ext x
  rw [mem_map_innerAut_iff, mem_map_innerAut_iff, inv_mul_mul_atkinLehnerUnitGL,
    Subalgebra.mem_matrix_iff_fin_two, Subalgebra.mem_matrix_iff_fin_two]
  -- the factors `u` and `u⁻¹` cancel, leaving the entries of `x`
  simp only [coe_diagGL_inv_mul_mul_apply]
  simp [mul_comm]
  tauto

end CommSemiring

section Field

variable {A K : Type*} [CommRing A] [Field K] [Algebra A K]

/-- **The Atkin–Lehner element normalizes the standard order**: for `r ∈ A` with nonzero image in
`K`, `w_r O₀(r) w_r⁻¹ = O₀(r)`. On entries, `(a b; rc d) ↦ (d, c; r b, a)`. -/
theorem map_innerAut_atkinLehnerUnitGL_map_M2O0 {r : A} (hr : algebraMap A K r ≠ 0) :
    ((M2O0 (Ideal.span {r})).map (Algebra.ofId A K).mapMatrix).map
        ((innerAut (atkinLehnerUnitGL (Units.mk0 _ hr))).restrictScalars A :
          Matrix (Fin 2) (Fin 2) K →ₐ[A] Matrix (Fin 2) (Fin 2) K) =
      (M2O0 (Ideal.span {r})).map (Algebra.ofId A K).mapMatrix := by
  ext x
  rw [mem_map_innerAut_iff, inv_mul_mul_atkinLehnerUnitGL, mem_map_M2O0_iff, mem_map_M2O0_iff,
    Subalgebra.mem_matrix_iff_fin_two, Subalgebra.mem_matrix_iff_fin_two,
    Algebra.mem_map_linearMap_span_singleton_iff hr,
    Algebra.mem_map_linearMap_span_singleton_iff hr]
  simp only [of_apply, cons_val', cons_val_zero, cons_val_one, empty_val', cons_val_fin_one,
    Units.val_inv_eq_inv_val, Units.val_mk0, inv_mul_cancel_left₀ hr]
  constructor
  · rintro ⟨⟨h11, h10, -, h00⟩, h01⟩
    refine ⟨⟨h00, h01, ?_, h11⟩, h10⟩
    simpa [mul_inv_cancel_left₀ hr] using
      Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ r) h10
  · rintro ⟨⟨h00, h01, -, h11⟩, h10⟩
    exact ⟨⟨h11, h10, Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ r) h01, h00⟩, h01⟩

/-- **`O₀(r) = M₂(A) ∩ w_r M₂(A) w_r⁻¹`**: for `r ∈ A` with nonzero image in `K`, the standard order
`O₀(r)` is the intersection of `M₂(A)` with its conjugate by the Atkin–Lehner element
`w_r = (0 1; r 0)`. -/
theorem inf_map_innerAut_atkinLehnerUnitGL_bot_matrix {r : A} (hr : algebraMap A K r ≠ 0) :
    (⊥ : Subalgebra A K).matrix ⊓ (⊥ : Subalgebra A K).matrix.map
        ((innerAut (atkinLehnerUnitGL (Units.mk0 _ hr))).restrictScalars A :
          Matrix (Fin 2) (Fin 2) K →ₐ[A] Matrix (Fin 2) (Fin 2) K) =
      (M2O0 (Ideal.span {r})).map (Algebra.ofId A K).mapMatrix := by
  rw [map_innerAut_atkinLehnerUnitGL_bot_matrix, map_M2O0_span_singleton_eq_inf hr]

/-- **The Atkin–Lehner element normalizes `O₀(r)ˣ`**: for `r ∈ A` with nonzero image in `K`,
`w_r` lies in the normalizer in `GL₂(K)` of the unit group of `O₀(r)`. -/
theorem atkinLehnerUnitGL_mem_normalizer_units_map_M2O0 {r : A} (hr : algebraMap A K r ≠ 0) :
    atkinLehnerUnitGL (Units.mk0 _ hr) ∈
      Subgroup.normalizer
        (((M2O0 (Ideal.span {r})).map (Algebra.ofId A K).mapMatrix).toSubmonoid.units :
          Set (GL (Fin 2) K)) := by
  rw [Subgroup.mem_normalizer_iff_map_conj_eq, ← MulEquiv.toMonoidHom_eq_coe,
    ← units_toSubmonoid_map_innerAut,
    map_innerAut_atkinLehnerUnitGL_map_M2O0]

variable [FaithfulSMul A K]

open _root_.IsLocalRing in
/-- **The Atkin–Lehner element of a generator of the maximal ideal normalizes the Iwahori
subgroup**: for a local ring `A` with maximal ideal `(ϖ)`, the Iwahori subgroup is the congruence
level `K₀(ϖ)`, whose image in `GL₂(K)` is `O₀(ϖ)ˣ`. -/
theorem _root_.TauCeti.atkinLehnerUnitGL_mem_normalizer_map_iwahori [IsLocalRing A] {ϖ : A}
    (hϖ : maximalIdeal A = Ideal.span {ϖ}) {u : Kˣ} (hu : (u : K) = algebraMap A K ϖ) :
    atkinLehnerUnitGL u ∈ Subgroup.normalizer
      ((iwahori (Fin 2) A).map (GeneralLinearGroup.map (algebraMap A K)) :
        Set (GL (Fin 2) K)) := by
  have hI : iwahori (Fin 2) A = GL2K0 (Ideal.span {ϖ}) := by
    ext g
    rw [GL2K0.mem_iff, mem_upperTriangularCongruenceSubgroup_iff, hϖ]
    simp [Fin.forall_fin_two]
  have hϖ0 : algebraMap A K ϖ ≠ 0 := hu ▸ u.ne_zero
  rw [show u = Units.mk0 _ hϖ0 from Units.ext hu, hI, ← units_toSubmonoid_map_M2O0]
  exact atkinLehnerUnitGL_mem_normalizer_units_map_M2O0 _

/-- **`End(A ⊕ rA)` and `M₂(A)` have the same unit index over `O₀(r)`**: for `r ∈ A` with nonzero
image in `K` and `A → K` injective, `[End(A ⊕ rA)ˣ : O₀(r)ˣ] = [GL₂(A) : K₀(r)]`, where
`End(A ⊕ rA) = d M₂(A) d⁻¹` with `d = diag(1, r)`. Conjugation by the Atkin–Lehner element carries
the pair `O₀(r) ⊆ M₂(A)` onto `O₀(r) ⊆ End(A ⊕ rA)`. -/
theorem relIndex_units_map_M2O0_map_innerAut_diagonal_bot_matrix {r : A}
    (hr : algebraMap A K r ≠ 0) :
    ((M2O0 (Ideal.span {r})).map (Algebra.ofId A K).mapMatrix).toSubmonoid.units.relIndex
        ((⊥ : Subalgebra A K).matrix.map
          ((innerAut (GeneralLinearGroup.diagonal ![1, Units.mk0 _ hr])).restrictScalars A :
            Matrix (Fin 2) (Fin 2) K →ₐ[A] Matrix (Fin 2) (Fin 2) K)).toSubmonoid.units =
      (GL2K0 (Ideal.span {r})).index := by
  rw [← map_innerAut_atkinLehnerUnitGL_bot_matrix, ← map_innerAut_atkinLehnerUnitGL_map_M2O0 hr,
    units_toSubmonoid_map_innerAut, units_toSubmonoid_map_innerAut,
    Subgroup.relIndex_map_map_of_injective _ _ (MulAut.conj _).injective,
    relIndex_units_map_M2O0_bot_matrix]

end Field

section IsDiscreteValuationRing

open _root_.IsLocalRing

variable {A : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [Finite (ResidueField A)] {e : ℕ}

/-- **`[End(A ⊕ 𝔭ᵉ)ˣ : O₀(𝔭ᵉ)ˣ] = qᵉ⁻¹ (q + 1)`** for a discrete valuation ring `A` with uniformizer
`ϖ` and residue field of size `q`, inside `M₂(K)` for `A → K` injective, and `e ≥ 1`. Here
`End(A ⊕ 𝔭ᵉ) = d M₂(A) d⁻¹` with `d = diag(1, ϖᵉ)` is the endomorphism ring of the lattice
`A ⊕ 𝔭ᵉ`, whose intersection with `M₂(A)` is `O₀(𝔭ᵉ)`. -/
theorem relIndex_units_map_M2O0_maximalIdeal_pow_map_innerAut_diagonal_bot_matrix {K : Type*}
    [Field K] [Algebra A K] [FaithfulSMul A K] {ϖ : A} (hϖ : Irreducible ϖ) (he : e ≠ 0) :
    ((M2O0 (maximalIdeal A ^ e)).map (Algebra.ofId A K).mapMatrix).toSubmonoid.units.relIndex
        ((⊥ : Subalgebra A K).matrix.map
          ((innerAut (GeneralLinearGroup.diagonal ![1, Units.mk0 (algebraMap A K (ϖ ^ e))
            ((map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective A K)).2
              (pow_ne_zero e hϖ.ne_zero))])).restrictScalars A :
            Matrix (Fin 2) (Fin 2) K →ₐ[A] Matrix (Fin 2) (Fin 2) K)).toSubmonoid.units =
      Nat.card (ResidueField A) ^ (e - 1) * (Nat.card (ResidueField A) + 1) := by
  have hm : maximalIdeal A ^ e = Ideal.span {ϖ ^ e} := by
    rw [hϖ.maximalIdeal_eq, Ideal.span_singleton_pow]
  rw [← GL2K0.index_maximalIdeal_pow he, hm]
  exact relIndex_units_map_M2O0_map_innerAut_diagonal_bot_matrix _

end IsDiscreteValuationRing

end TauCeti.IntegralOrder

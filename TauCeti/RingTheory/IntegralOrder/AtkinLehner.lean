/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

-- The standard orders `O₀(r)`, the orders `End(A ⊕ uA)` and `O₀(r) = M₂(A) ∩ End(A ⊕ rA)`.
public import TauCeti.RingTheory.IntegralOrder.Eichler
-- Non-public: the index `[GL₂(A) : K₀(𝔭ᵉ)]` over a discrete valuation ring.
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Congruence.Level.Index.Local
-- Non-public: which invertible matrices over `K` come from `A`.
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map

/-!
# The Atkin–Lehner element of a standard order

For a unit `u` of a commutative ring `K`, the **Atkin–Lehner element** is

```text
w_u = (0 1; u 0) ∈ GL₂(K),   w_u⁻¹ = (0 u⁻¹; 1 0),   w_u² = u,
```

(`TauCeti.atkinLehnerGL`). Conjugation by it exchanges the diagonal entries of a `2 × 2` matrix and
swaps the off-diagonal entries, rescaled by `u` and `u⁻¹`:

```text
w_u (a b; c d) w_u⁻¹ = (d, u⁻¹c; u b, a).
```

Since `w_u²` is a scalar, conjugation by `w_u` is an involution.

Now let `A` be a commutative ring with an `A`-algebra `K` that is a field, and `r ∈ A` with nonzero
image in `K`. The standard order `O₀(r)` of `M₂(K)`, the integral matrices with lower-left entry in
`rA`, is the intersection of the two maximal orders `M₂(A)` and `End(A ⊕ rA) = d M₂(A) d⁻¹`,
`d = diag(1, r)` (`TauCeti.IntegralOrder.map_M2O0_span_singleton_eq_inf`). Conjugation by `w_r`

* carries `M₂(A)` onto `End(A ⊕ rA)` and `End(A ⊕ rA)` onto `M₂(A)`, so it exchanges the two
  maximal orders whose intersection is `O₀(r)` (over a discrete valuation ring with `rA = 𝔭ᵉ`,
  the endomorphism rings of the two ends of a path of length `e` in the tree of lattices);
* hence carries `O₀(r)` onto itself, and `O₀(r) = M₂(A) ∩ w_r M₂(A) w_r⁻¹`;
* normalizes the unit group `O₀(r)ˣ`.

For `r = ϖ` a uniformizer of a discrete valuation ring this is the local form of the *adjacent
order* of an Eichler order at a split place: the Eichler order of level `𝔭` attached to a maximal
order `M₂(A)` is `M₂(A) ∩ n M₂(A) n⁻¹` for `n = (0 1; ϖ 0)`, and `n` normalizes it.

When `A → K` is injective, the units of the image of `O₀(I)` in `M₂(K)` are the image of the
congruence level `K₀(I) ⊆ GL₂(A)`, and those of `M₂(A)` are the image of `GL₂(A)`. Transporting by
`w_r`, the two maximal orders meeting in `O₀(r)` give the same unit index:

```text
[End(A ⊕ rA)ˣ : O₀(r)ˣ] = [M₂(A)ˣ : O₀(r)ˣ] = [GL₂(A) : K₀(r)].
```

Over a discrete valuation ring with residue field of size `q` this index is `qᵉ⁻¹ (q + 1)` at
level `𝔭ᵉ`, `e ≥ 1`, for either of these two maximal orders.

## Main definitions

* `TauCeti.atkinLehnerGL u`: the Atkin–Lehner element `(0 1; u 0)` of `GL₂(K)`.

## Main results

* `TauCeti.atkinLehnerGL_mul_self`: `w_u² = u`.
* `TauCeti.innerAut_atkinLehnerGL_apply`: the entries of `w_u x w_u⁻¹`.
* `TauCeti.IntegralOrder.map_innerAut_atkinLehnerGL_bot_matrix` and
  `TauCeti.IntegralOrder.map_innerAut_atkinLehnerGL_map_innerAut_diagonal_bot_matrix`: conjugation
  by `w_u` exchanges `M₂(A)` and `End(A ⊕ uA)`.
* `TauCeti.IntegralOrder.map_innerAut_atkinLehnerGL_map_M2O0`: `w_r O₀(r) w_r⁻¹ = O₀(r)`.
* `TauCeti.IntegralOrder.inf_map_innerAut_atkinLehnerGL_bot_matrix`:
  `M₂(A) ∩ w_r M₂(A) w_r⁻¹ = O₀(r)`.
* `TauCeti.IntegralOrder.atkinLehnerGL_mem_normalizer_units_map_M2O0`: `w_r` normalizes `O₀(r)ˣ`.
* `TauCeti.IntegralOrder.units_toSubmonoid_map_M2O0` and
  `TauCeti.IntegralOrder.units_toSubmonoid_bot_matrix`: the unit
  groups of `O₀(I)` and `M₂(A)` inside `GL₂(K)` are the images of `K₀(I)` and `GL₂(A)`.
* `TauCeti.IntegralOrder.relIndex_units_map_M2O0_bot_matrix`,
  `TauCeti.IntegralOrder.relIndex_units_map_M2O0_map_innerAut_diagonal_bot_matrix`: the two
  maximal orders meeting in `O₀(r)` have unit index `[GL₂(A) : K₀(r)]` over it.
* `TauCeti.IntegralOrder.relIndex_units_map_M2O0_maximalIdeal_pow_bot_matrix`,
  `TauCeti.IntegralOrder.relIndex_units_map_M2O0_maximalIdeal_pow_map_innerAut_diagonal_bot_matrix`:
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

namespace TauCeti

section CommSemiring

variable {K : Type*} [CommSemiring K]

/-- The **Atkin–Lehner element** `w_u = (0 1; u 0)` of `GL₂(K)` for a unit `u` of `K`, with inverse
`(0 u⁻¹; 1 0)` and square the scalar `u` (`TauCeti.atkinLehnerGL_mul_self`). For `u = r` it
normalizes the standard order `O₀(r)` and exchanges the maximal orders `M₂(A)` and `End(A ⊕ rA)`
containing it (`TauCeti.IntegralOrder.map_innerAut_atkinLehnerGL_bot_matrix`). -/
def atkinLehnerGL (u : Kˣ) : GL (Fin 2) K where
  val := !![0, 1; (u : K), 0]
  inv := !![0, ((u⁻¹ : Kˣ) : K); 1, 0]
  val_inv := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
  inv_val := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

@[simp]
theorem coe_atkinLehnerGL (u : Kˣ) :
    (atkinLehnerGL u : Matrix (Fin 2) (Fin 2) K) = !![0, 1; (u : K), 0] :=
  (rfl)

@[simp]
theorem coe_atkinLehnerGL_inv (u : Kˣ) :
    (↑(atkinLehnerGL u)⁻¹ : Matrix (Fin 2) (Fin 2) K) = !![0, ((u⁻¹ : Kˣ) : K); 1, 0] :=
  (rfl)

/-- The square of the Atkin–Lehner element `w_u` is the scalar `u`. -/
theorem atkinLehnerGL_mul_self (u : Kˣ) : atkinLehnerGL u * atkinLehnerGL u = u • 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Units.smul_def]

/-- **Conjugation by the Atkin–Lehner element**: `w_u (a b; c d) w_u⁻¹ = (d, u⁻¹c; u b, a)`. This
is not a simp lemma: simp rewrites `innerAut` with `innerAut_apply` first. -/
theorem innerAut_atkinLehnerGL_apply (u : Kˣ) (x : Matrix (Fin 2) (Fin 2) K) :
    innerAut (atkinLehnerGL u) x =
      !![x 1 1, ((u⁻¹ : Kˣ) : K) * x 1 0; u * x 0 1, x 0 0] := by
  rw [innerAut_apply, coe_atkinLehnerGL, coe_atkinLehnerGL_inv]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, mul_comm]

/-- Conjugation by the inverse of the Atkin–Lehner element agrees with conjugation by it, as `w_u²`
is a scalar: `w_u⁻¹ (a b; c d) w_u = (d, u⁻¹c; u b, a)`. -/
theorem inv_mul_mul_atkinLehnerGL (u : Kˣ) (x : Matrix (Fin 2) (Fin 2) K) :
    (↑(atkinLehnerGL u)⁻¹ : Matrix (Fin 2) (Fin 2) K) * x * atkinLehnerGL u =
      !![x 1 1, ((u⁻¹ : Kˣ) : K) * x 1 0; u * x 0 1, x 0 0] := by
  rw [coe_atkinLehnerGL, coe_atkinLehnerGL_inv]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, mul_comm]

end CommSemiring

/-- The determinant of the Atkin–Lehner element `w_u` is `-u`. -/
theorem det_atkinLehnerGL {K : Type*} [CommRing K] (u : Kˣ) :
    (atkinLehnerGL u : Matrix (Fin 2) (Fin 2) K).det = -u := by
  simp [Matrix.det_fin_two]

namespace IntegralOrder

section Field

variable {A K : Type*} [CommRing A] [Field K] [Algebra A K]

/-- An element of `K` lies in the image of the ideal `rA` exactly when its quotient by `r` lies in
the image of `A`. -/
private theorem mem_map_span_singleton_iff {r : A} (hr : algebraMap A K r ≠ 0) {y : K} :
    y ∈ Submodule.map (Algebra.linearMap A K) (Ideal.span {r}) ↔
      (algebraMap A K r)⁻¹ * y ∈ (⊥ : Subalgebra A K) := by
  constructor
  · rintro ⟨c, hc, rfl⟩
    obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.1 hc
    refine Algebra.mem_bot.2 ⟨a, ?_⟩
    rw [Algebra.linearMap_apply, map_mul]
    field_simp
  · intro h
    obtain ⟨a, ha⟩ := Algebra.mem_bot.1 h
    refine ⟨a * r, Ideal.mem_span_singleton'.2 ⟨a, rfl⟩, ?_⟩
    rw [Algebra.linearMap_apply, map_mul, ha]
    field_simp

/-- **The Atkin–Lehner element carries `M₂(A)` onto `End(A ⊕ uA)`**: for a unit `u` of `K`,
`w_u M₂(A) w_u⁻¹ = d M₂(A) d⁻¹` with `d = diag(1, u)`. -/
theorem map_innerAut_atkinLehnerGL_bot_matrix (u : Kˣ) :
    (⊥ : Subalgebra A K).matrix.map
        ((innerAut (atkinLehnerGL u)).restrictScalars A :
          Matrix (Fin 2) (Fin 2) K →ₐ[A] Matrix (Fin 2) (Fin 2) K) =
      (⊥ : Subalgebra A K).matrix.map
        ((innerAut (GeneralLinearGroup.diagonal ![1, u])).restrictScalars A :
          Matrix (Fin 2) (Fin 2) K →ₐ[A] Matrix (Fin 2) (Fin 2) K) := by
  ext x
  rw [mem_map_innerAut_iff, inv_mul_mul_atkinLehnerGL, mem_map_innerAut_diagonal_bot_matrix_iff,
    Subalgebra.mem_matrix_iff_fin_two]
  simp only [of_apply, cons_val', cons_val_zero, cons_val_one, empty_val', cons_val_fin_one,
    Units.val_inv_eq_inv_val, mul_comm (x 0 1)]
  tauto

/-- **The Atkin–Lehner element carries `End(A ⊕ uA)` onto `M₂(A)`**: for a unit `u` of `K`,
`w_u (d M₂(A) d⁻¹) w_u⁻¹ = M₂(A)` with `d = diag(1, u)`. -/
theorem map_innerAut_atkinLehnerGL_map_innerAut_diagonal_bot_matrix (u : Kˣ) :
    ((⊥ : Subalgebra A K).matrix.map
        ((innerAut (GeneralLinearGroup.diagonal ![1, u])).restrictScalars A :
          Matrix (Fin 2) (Fin 2) K →ₐ[A] Matrix (Fin 2) (Fin 2) K)).map
        ((innerAut (atkinLehnerGL u)).restrictScalars A :
          Matrix (Fin 2) (Fin 2) K →ₐ[A] Matrix (Fin 2) (Fin 2) K) =
      (⊥ : Subalgebra A K).matrix := by
  ext x
  rw [mem_map_innerAut_iff, inv_mul_mul_atkinLehnerGL, mem_map_innerAut_diagonal_bot_matrix_iff,
    Subalgebra.mem_matrix_iff_fin_two]
  simp only [of_apply, cons_val', cons_val_zero, cons_val_one, empty_val', cons_val_fin_one,
    Units.val_inv_eq_inv_val]
  rw [mul_right_comm, inv_mul_cancel₀ u.ne_zero, one_mul, ← mul_assoc, inv_mul_cancel₀ u.ne_zero,
    one_mul]
  tauto

/-- **The Atkin–Lehner element normalizes the standard order**: for `r ∈ A` with nonzero image in
`K`, `w_r O₀(r) w_r⁻¹ = O₀(r)`. On entries, `(a b; rc d) ↦ (d, c; r b, a)`. -/
theorem map_innerAut_atkinLehnerGL_map_M2O0 {r : A} (hr : algebraMap A K r ≠ 0) :
    ((M2O0 (Ideal.span {r})).map (Algebra.ofId A K).mapMatrix).map
        ((innerAut (atkinLehnerGL (Units.mk0 _ hr))).restrictScalars A :
          Matrix (Fin 2) (Fin 2) K →ₐ[A] Matrix (Fin 2) (Fin 2) K) =
      (M2O0 (Ideal.span {r})).map (Algebra.ofId A K).mapMatrix := by
  ext x
  rw [mem_map_innerAut_iff, inv_mul_mul_atkinLehnerGL, mem_map_M2O0_iff, mem_map_M2O0_iff,
    Subalgebra.mem_matrix_iff_fin_two, Subalgebra.mem_matrix_iff_fin_two,
    mem_map_span_singleton_iff hr, mem_map_span_singleton_iff hr]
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
theorem inf_map_innerAut_atkinLehnerGL_bot_matrix {r : A} (hr : algebraMap A K r ≠ 0) :
    (⊥ : Subalgebra A K).matrix ⊓ (⊥ : Subalgebra A K).matrix.map
        ((innerAut (atkinLehnerGL (Units.mk0 _ hr))).restrictScalars A :
          Matrix (Fin 2) (Fin 2) K →ₐ[A] Matrix (Fin 2) (Fin 2) K) =
      (M2O0 (Ideal.span {r})).map (Algebra.ofId A K).mapMatrix := by
  rw [map_innerAut_atkinLehnerGL_bot_matrix, map_M2O0_span_singleton_eq_inf hr]

/-- **The Atkin–Lehner element normalizes `O₀(r)ˣ`**: for `r ∈ A` with nonzero image in `K`,
`w_r` lies in the normalizer in `GL₂(K)` of the unit group of `O₀(r)`. -/
theorem atkinLehnerGL_mem_normalizer_units_map_M2O0 {r : A} (hr : algebraMap A K r ≠ 0) :
    atkinLehnerGL (Units.mk0 _ hr) ∈
      Subgroup.normalizer
        (((M2O0 (Ideal.span {r})).map (Algebra.ofId A K).mapMatrix).toSubmonoid.units :
          Set (GL (Fin 2) K)) := by
  rw [Subgroup.mem_normalizer_iff_map_conj_eq, ← MulEquiv.toMonoidHom_eq_coe,
    ← units_toSubmonoid_map_innerAut,
    map_innerAut_atkinLehnerGL_map_M2O0]

end Field

/-! ### Unit groups and their indices -/

section Units

variable {A K : Type*} [CommRing A] [CommRing K] [Algebra A K] [FaithfulSMul A K]

/-- An invertible matrix over `A` lies in the image of `O₀(I)` in `M₂(K)` exactly when it lies in
`K₀(I)`, for `A → K` injective. -/
private theorem coe_map_mem_map_M2O0_iff {I : Ideal A} (g : GL (Fin 2) A) :
    (Matrix.GeneralLinearGroup.map (algebraMap A K) g : Matrix (Fin 2) (Fin 2) K) ∈
        (M2O0 I).map (Algebra.ofId A K).mapMatrix ↔ g ∈ GL2K0 I := by
  rw [mem_map_M2O0_iff, GL2K0.mem_iff, Matrix.GeneralLinearGroup.map_apply]
  refine ⟨fun ⟨_, c, hc, hcx⟩ ↦ ?_, fun h ↦ ⟨fun i j ↦ ?_, _, h, rfl⟩⟩
  · rwa [← FaithfulSMul.algebraMap_injective A K hcx]
  · rw [Matrix.GeneralLinearGroup.map_apply]
    exact Subalgebra.algebraMap_mem _ _

/-- **The units of `M₂(A)` in `GL₂(K)`**: when `A → K` is injective, they are the image of
`GL₂(A)`. -/
theorem units_toSubmonoid_bot_matrix :
    ((⊥ : Subalgebra A K).matrix (n := Fin 2)).toSubmonoid.units =
      (Matrix.GeneralLinearGroup.map (n := Fin 2) (algebraMap A K)).range := by
  ext h
  rw [Submonoid.mem_units_iff,
    mem_range_map_iff_of_injective (FaithfulSMul.algebraMap_injective A K)]
  -- An entry lies in `⊥ : Subalgebra A K` exactly when it lies in the range of `algebraMap A K`.
  have key (x : Matrix (Fin 2) (Fin 2) K) :
      x ∈ (⊥ : Subalgebra A K).matrix ↔ ∀ i j, x i j ∈ (algebraMap A K).range :=
    ⟨fun hx i j ↦ RingHom.mem_range.2 (Algebra.mem_bot.1 (hx i j)),
      fun hx i j ↦ Algebra.mem_bot.2 (RingHom.mem_range.1 (hx i j))⟩
  exact and_congr (key _) (key _)

/-- **The units of `O₀(I)` in `GL₂(K)`**: when `A → K` is injective, the invertible matrices of
`M₂(K)` that lie with their inverses in the image of `O₀(I)` are the image of the congruence level
`K₀(I) ⊆ GL₂(A)`. -/
theorem units_toSubmonoid_map_M2O0 (I : Ideal A) :
    ((M2O0 I).map (Algebra.ofId A K).mapMatrix).toSubmonoid.units =
      (GL2K0 I).map (Matrix.GeneralLinearGroup.map (algebraMap A K)) := by
  ext h
  constructor
  · intro hh
    have hb : h ∈ ((⊥ : Subalgebra A K).matrix (n := Fin 2)).toSubmonoid.units :=
      Submonoid.units_mono (fun x hx ↦ (mem_map_M2O0_iff.1 hx).1) hh
    rw [units_toSubmonoid_bot_matrix] at hb
    obtain ⟨g, rfl⟩ := hb
    exact ⟨g, (coe_map_mem_map_M2O0_iff g).1 ((Submonoid.mem_units_iff _ _).1 hh).1, rfl⟩
  · rintro ⟨g, hg, rfl⟩
    refine (Submonoid.mem_units_iff _ _).2 ⟨(coe_map_mem_map_M2O0_iff g).2 hg, ?_⟩
    rw [← map_inv]
    exact (coe_map_mem_map_M2O0_iff _).2 (inv_mem hg)

/-- **The unit index of `O₀(I)` in `M₂(A)`** is the index of the congruence level `K₀(I)` in
`GL₂(A)`, when `A → K` is injective: `[M₂(A)ˣ : O₀(I)ˣ] = [GL₂(A) : K₀(I)]`. -/
theorem relIndex_units_map_M2O0_bot_matrix (I : Ideal A) :
    ((M2O0 I).map (Algebra.ofId A K).mapMatrix).toSubmonoid.units.relIndex
        ((⊥ : Subalgebra A K).matrix (n := Fin 2)).toSubmonoid.units = (GL2K0 I).index := by
  rw [units_toSubmonoid_map_M2O0, units_toSubmonoid_bot_matrix, MonoidHom.range_eq_map,
    Subgroup.relIndex_map_map_of_injective _ _
      (map_injective (FaithfulSMul.algebraMap_injective A K)), Subgroup.relIndex_top_right]

end Units

section Field

variable {A K : Type*} [CommRing A] [Field K] [Algebra A K] [FaithfulSMul A K]

/-- **The two maximal orders meeting in `O₀(r)` give the same unit index**: for `r ∈ A` with
nonzero image in `K` and `A → K` injective, `[End(A ⊕ rA)ˣ : O₀(r)ˣ] = [GL₂(A) : K₀(r)]`, where
`End(A ⊕ rA) = d M₂(A) d⁻¹` with `d = diag(1, r)`. Conjugation by the Atkin–Lehner element carries
the pair `O₀(r) ⊆ M₂(A)` onto `O₀(r) ⊆ End(A ⊕ rA)`. -/
theorem relIndex_units_map_M2O0_map_innerAut_diagonal_bot_matrix {r : A}
    (hr : algebraMap A K r ≠ 0) :
    ((M2O0 (Ideal.span {r})).map (Algebra.ofId A K).mapMatrix).toSubmonoid.units.relIndex
        ((⊥ : Subalgebra A K).matrix.map
          ((innerAut (GeneralLinearGroup.diagonal ![1, Units.mk0 _ hr])).restrictScalars A :
            Matrix (Fin 2) (Fin 2) K →ₐ[A] Matrix (Fin 2) (Fin 2) K)).toSubmonoid.units =
      (GL2K0 (Ideal.span {r})).index := by
  rw [← map_innerAut_atkinLehnerGL_bot_matrix, ← map_innerAut_atkinLehnerGL_map_M2O0 hr,
    units_toSubmonoid_map_innerAut, units_toSubmonoid_map_innerAut,
    Subgroup.relIndex_map_map_of_injective _ _ (MulAut.conj _).injective,
    relIndex_units_map_M2O0_bot_matrix]

end Field

section IsDiscreteValuationRing

open _root_.IsLocalRing

variable {A : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [Finite (ResidueField A)] {e : ℕ}

/-- **`[M₂(A)ˣ : O₀(𝔭ᵉ)ˣ] = qᵉ⁻¹ (q + 1)`** for a discrete valuation ring `A` with residue field
of size `q`, inside `M₂(K)` for `A → K` injective, and `e ≥ 1`. -/
theorem relIndex_units_map_M2O0_maximalIdeal_pow_bot_matrix {K : Type*} [CommRing K]
    [Algebra A K] [FaithfulSMul A K] (he : e ≠ 0) :
    ((M2O0 (maximalIdeal A ^ e)).map (Algebra.ofId A K).mapMatrix).toSubmonoid.units.relIndex
        ((⊥ : Subalgebra A K).matrix (n := Fin 2)).toSubmonoid.units =
      Nat.card (ResidueField A) ^ (e - 1) * (Nat.card (ResidueField A) + 1) := by
  rw [relIndex_units_map_M2O0_bot_matrix, GL2K0.index_maximalIdeal_pow he]

/-- **`[End(A ⊕ 𝔭ᵉ)ˣ : O₀(𝔭ᵉ)ˣ] = qᵉ⁻¹ (q + 1)`** for a discrete valuation ring `A` with uniformizer
`ϖ` and residue field of size `q`, inside `M₂(K)` for `A → K` injective, and `e ≥ 1`. Here
`End(A ⊕ 𝔭ᵉ) = d M₂(A) d⁻¹` with `d = diag(1, ϖᵉ)` is the maximal order other than `M₂(A)` whose
intersection with `M₂(A)` is `O₀(𝔭ᵉ)`. -/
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

end IntegralOrder

end TauCeti

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Coboundary
public import TauCeti.RepresentationTheory.SurfaceGroup.SpecialUnitary.Linearization
import TauCeti.LinearAlgebra.Matrix.SpecialUnitaryGroup.Basic
import TauCeti.LinearAlgebra.Matrix.SpecialUnitaryGroup.Center

/-!
# The deformation complex of the commutator relation in `SU(r)`

For a tuple `x = (A₁, B₁, …, A_g, B_g)` in `SU(r)` with ordered commutator product
`P = [A₁, B₁] ⋯ [A_g, B_g]` (`TauCeti.commutatorProduct`), this file studies the sequence of
real-linear maps

`𝔰𝔲(r) --δ--> 𝔰𝔲(r)^{2g} --L--> 𝔰𝔲(r)`.

Here `L` is the linearized relation `TauCeti.commutatorProductLinearizationSpecialUnitary`, and
`δ` (`TauCeti.commutatorProductCoboundary`) is the infinitesimal conjugation action

`δ Y = (Aⱼ⁻¹ Y Aⱼ - Y, Bⱼ⁻¹ Y Bⱼ - Y)ⱼ`:

moving every entry of `x` by `u ↦ (1 + t Y) u (1 - t Y)` moves `Aⱼ` to `Aⱼ (1 + t (δ Y)ⱼ.1)` to
first order. In the Fox-calculus description of the cochains of the surface group
`π₁Σ = ⟨a₁, b₁, …, a_g, b_g | [a₁, b₁] ⋯ [a_g, b_g]⟩` with coefficients in `𝔰𝔲(r)` twisted by the
adjoint action of `x`, `δ` is the coboundary of degree zero and `L` the coboundary of degree one;
the kernel of `L` is the space `Z¹` of first-order deformations of `x` preserving the commutator
product, the range of `δ` is the space `B¹` of deformations tangent to the conjugation orbit of
`x`, and the kernel of `δ` is the trace-free infinitesimal centralizer `H⁰` of `x`
(`TauCeti.mem_ker_commutatorProductCoboundary_iff`), which vanishes when the trace-free
centralizer of `x` does (`TauCeti.ker_commutatorProductCoboundary_eq_bot`).

* **The composite.** The four terms of the `j`-th summand of `L (δ Y)` telescope, and
  `L (δ Y) = Y - P Y P⁻¹`
  (`TauCeti.coe_commutatorProductLinearizationSpecialUnitary_commutatorProductCoboundary`). So
  `L ∘ δ = 0` exactly when `P` commutes with `𝔰𝔲(r)`, for instance on every twisted relation set
  `P = ζ • 1`
  (`TauCeti.range_commutatorProductCoboundary_le_ker_commutatorProductLinearizationSpecialUnitary`).
* **Duality.** For the invariant inner product `⟪X, Y⟫ = Re tr(X Yᴴ)` on `𝔰𝔲(r)`, the orthogonal
  complement of the range of `L` is the kernel of `δ`
  (`TauCeti.orthogonal_range_commutatorProductLinearizationSpecialUnitary`, Goldman). Hence
  `dim range L + dim H⁰ = r² - 1`
  (`TauCeti.finrank_range_commutatorProductLinearizationSpecialUnitary_add_finrank_ker`), and
  `dim Z¹ + (r² - 1) = 2g (r² - 1) + dim H⁰`
  (`TauCeti.finrank_ker_commutatorProductLinearizationSpecialUnitary_add`), so that for `g ≥ 1`
  `dim Z¹ = (2g - 1)(r² - 1) + dim H⁰`
  (`TauCeti.finrank_ker_commutatorProductLinearizationSpecialUnitary_eq_add`), with no hypothesis
  on the centralizer: this is the dimension of the space of first-order deformations of a framed
  representation at a possibly reducible point. When the trace-free centralizer vanishes it is
  `(2g - 1)(r² - 1)` (`TauCeti.finrank_ker_commutatorProductLinearizationSpecialUnitary`).
* **The Euler formula.** On a twisted relation set, the quotient `H¹ = Z¹ / B¹` has dimension
  `dim H¹ = (2g - 2)(r² - 1) + 2 dim H⁰`
  (`TauCeti.finrank_ker_quotient_range_commutatorProductCoboundary_add`, and
  `TauCeti.finrank_ker_quotient_range_commutatorProductCoboundary_eq_add` for `g ≥ 1`), since `B¹`
  is the image of `𝔰𝔲(r) / H⁰`. For a primitive `r`-th root of unity `ζ` the centralizer vanishes
  and `dim H¹ = (2g - 2)(r² - 1)`
  (`TauCeti.finrank_ker_quotient_range_commutatorProductCoboundary_of_isPrimitiveRoot`); for
  `r = 2`, `ζ = -1` this is `6g - 6`.
* **Central twists.** Multiplying the entries of `x` by central elements of `SU(r)` changes neither
  `δ` (`TauCeti.commutatorProductCoboundary_center_mul`) nor `L`
  (`TauCeti.commutatorProductLinearizationSpecialUnitary_center_mul`), so the deformation complex
  of `x` depends only on the image of `x` in `PSU(r)^{2g}`.

The named carrier `TauCeti.SpecialUnitaryDeformation.SurfaceH1` packages this quotient using
`TauCeti.SpecialUnitaryDeformation.surfaceCoboundary`, the coboundary with codomain restricted
to the cocycles. This permits linear maps on cocycles that preserve coboundaries to descend
using `Submodule.mapQ`.

## References

* W. M. Goldman, *The symplectic nature of fundamental groups of surfaces*, Advances in
  Mathematics 54 (1984), 200–225, §§1.4 and 3 (Proposition 3.7 and its proof).
* J. Huebschmann, *Symplectic and Poisson structures of certain moduli spaces*, Duke
  Mathematical Journal 80 (1995), 737–756, §1.
-/

public section

open Matrix Module
open scoped commutatorElement

namespace TauCeti

variable {r g : ℕ}

/-! ### The coboundary -/

/-- **The coboundary of the deformation complex.** For a tuple `x = (A₁, B₁, …, A_g, B_g)` in
`SU(r)`, the real-linear map `𝔰𝔲(r) → 𝔰𝔲(r)^{2g}`,

`Y ↦ (Aⱼ⁻¹ Y Aⱼ - Y, Bⱼ⁻¹ Y Bⱼ - Y)ⱼ`,

the infinitesimal action of conjugation on `x`, read through left translation as in
`TauCeti.commutatorProductLinearizationSpecialUnitary`. It is the degree-zero coboundary
`Representation.coboundary` of the adjoint action of `U(r)` on `𝔰𝔲(r)`, evaluated at the
inverses of the entries of `x`. Its kernel is the trace-free infinitesimal centralizer of `x`. -/
noncomputable def commutatorProductCoboundary
    (x : Fin g → specialUnitaryGroup (Fin r) ℂ × specialUnitaryGroup (Fin r) ℂ) :
    specialUnitaryLieAlgebra (Fin r) →ₗ[ℝ]
      (Fin g → specialUnitaryLieAlgebra (Fin r) × specialUnitaryLieAlgebra (Fin r)) :=
  (LinearMap.pi fun j ↦
      (LinearMap.proj (Submonoid.inclusion specialUnitaryGroup_le_unitaryGroup (x j).1⁻¹)).prod
        (LinearMap.proj (Submonoid.inclusion specialUnitaryGroup_le_unitaryGroup (x j).2⁻¹))) ∘ₗ
    (specialUnitaryAdjointRepresentation (Fin r)).coboundary

@[simp]
theorem coe_fst_commutatorProductCoboundary_apply
    (x : Fin g → specialUnitaryGroup (Fin r) ℂ × specialUnitaryGroup (Fin r) ℂ)
    (Y : specialUnitaryLieAlgebra (Fin r)) (j : Fin g) :
    ((commutatorProductCoboundary x Y j).1 : Matrix (Fin r) (Fin r) ℂ) =
      star ((x j).1 : Matrix (Fin r) (Fin r) ℂ) * Y * (x j).1 - Y := by
  simp [commutatorProductCoboundary, ← Matrix.star_eq_inv]

@[simp]
theorem coe_snd_commutatorProductCoboundary_apply
    (x : Fin g → specialUnitaryGroup (Fin r) ℂ × specialUnitaryGroup (Fin r) ℂ)
    (Y : specialUnitaryLieAlgebra (Fin r)) (j : Fin g) :
    ((commutatorProductCoboundary x Y j).2 : Matrix (Fin r) (Fin r) ℂ) =
      star ((x j).2 : Matrix (Fin r) (Fin r) ℂ) * Y * (x j).2 - Y := by
  simp [commutatorProductCoboundary, ← Matrix.star_eq_inv]

/-- **The kernel of the coboundary is the infinitesimal centralizer**: `δ Y = 0` exactly when `Y`
commutes with every entry of `x`. -/
theorem mem_ker_commutatorProductCoboundary_iff
    {x : Fin g → specialUnitaryGroup (Fin r) ℂ × specialUnitaryGroup (Fin r) ℂ}
    {Y : specialUnitaryLieAlgebra (Fin r)} :
    Y ∈ LinearMap.ker (commutatorProductCoboundary x) ↔
      ∀ j, Commute (Y : Matrix (Fin r) (Fin r) ℂ) ((x j).1 : Matrix (Fin r) (Fin r) ℂ) ∧
        Commute (Y : Matrix (Fin r) (Fin r) ℂ) ((x j).2 : Matrix (Fin r) (Fin r) ℂ) := by
  simp only [LinearMap.mem_ker, funext_iff, Pi.zero_apply, Prod.ext_iff, Prod.fst_zero,
    Prod.snd_zero, ← Subtype.coe_inj, coe_fst_commutatorProductCoboundary_apply,
    coe_snd_commutatorProductCoboundary_apply, ZeroMemClass.coe_zero, sub_eq_zero]
  refine forall_congr' fun j ↦ and_congr ?_ ?_ <;>
    rw [Commute.symm_iff, commute_unitary_iff_star_left_conjugate
      (specialUnitaryGroup_le_unitaryGroup (Subtype.property _))]

/-- If the only trace-free matrix commuting with every entry of `x` is `0`, the coboundary is
injective. -/
theorem ker_commutatorProductCoboundary_eq_bot
    {x : Fin g → specialUnitaryGroup (Fin r) ℂ × specialUnitaryGroup (Fin r) ℂ}
    (hcent : ∀ Y : Matrix (Fin r) (Fin r) ℂ, (∀ j, Commute Y ((x j).1 : Matrix (Fin r) (Fin r) ℂ) ∧
      Commute Y ((x j).2 : Matrix (Fin r) (Fin r) ℂ)) → Y.trace = 0 → Y = 0) :
    LinearMap.ker (commutatorProductCoboundary x) = ⊥ :=
  (Submodule.eq_bot_iff _).mpr fun Y hY ↦ Subtype.ext <|
    hcent Y (mem_ker_commutatorProductCoboundary_iff.mp hY) (trace_coe_specialUnitaryLieAlgebra Y)

/-! ### The composite of the coboundary and the linearized relation -/

/-- The `j`-th summand of `L (δ Y)` telescopes: with `p = pⱼ`, `A = Aⱼ`, `B = Bⱼ`, it is
`p Y p⁻¹ - pⱼ₊₁ Y pⱼ₊₁⁻¹` for `pⱼ₊₁ = p [A, B]`. -/
private theorem summand_coboundary (p A B : specialUnitaryGroup (Fin r) ℂ)
    (Y : Matrix (Fin r) (Fin r) ℂ) :
    ((p * A : specialUnitaryGroup (Fin r) ℂ) : Matrix (Fin r) (Fin r) ℂ) *
          (star (A : Matrix (Fin r) (Fin r) ℂ) * Y * A - Y) *
          star ((p * A : specialUnitaryGroup (Fin r) ℂ) : Matrix (Fin r) (Fin r) ℂ) -
        ((p * A * B : specialUnitaryGroup (Fin r) ℂ) : Matrix (Fin r) (Fin r) ℂ) *
          (star (A : Matrix (Fin r) (Fin r) ℂ) * Y * A - Y) *
          star ((p * A * B : specialUnitaryGroup (Fin r) ℂ) : Matrix (Fin r) (Fin r) ℂ) +
        ((p * A * B : specialUnitaryGroup (Fin r) ℂ) : Matrix (Fin r) (Fin r) ℂ) *
          (star (B : Matrix (Fin r) (Fin r) ℂ) * Y * B - Y) *
          star ((p * A * B : specialUnitaryGroup (Fin r) ℂ) : Matrix (Fin r) (Fin r) ℂ) -
        ((p * ⁅A, B⁆ * B : specialUnitaryGroup (Fin r) ℂ) : Matrix (Fin r) (Fin r) ℂ) *
          (star (B : Matrix (Fin r) (Fin r) ℂ) * Y * B - Y) *
          star ((p * ⁅A, B⁆ * B : specialUnitaryGroup (Fin r) ℂ) : Matrix (Fin r) (Fin r) ℂ) =
      (p : Matrix (Fin r) (Fin r) ℂ) * Y * star (p : Matrix (Fin r) (Fin r) ℂ) -
        ((p * ⁅A, B⁆ : specialUnitaryGroup (Fin r) ℂ) : Matrix (Fin r) (Fin r) ℂ) * Y *
          star ((p * ⁅A, B⁆ : specialUnitaryGroup (Fin r) ℂ) : Matrix (Fin r) (Fin r) ℂ) := by
  -- Conjugating `a⁻¹ Y a` by `c` is conjugating `Y` by `c a⁻¹`, as unitary conjugations compose.
  have hconj (c a : specialUnitaryGroup (Fin r) ℂ) :
      (c : Matrix (Fin r) (Fin r) ℂ) * (star (a : Matrix (Fin r) (Fin r) ℂ) * Y * a) *
          star (c : Matrix (Fin r) (Fin r) ℂ) =
        ((c * a⁻¹ : specialUnitaryGroup (Fin r) ℂ) : Matrix (Fin r) (Fin r) ℂ) * Y *
          star ((c * a⁻¹ : specialUnitaryGroup (Fin r) ℂ) : Matrix (Fin r) (Fin r) ℂ) := by
    simp [Matrix.mul_assoc, ← Matrix.star_eq_inv]
  -- In `SU(r)`, `p A B A⁻¹ = p ⁅A, B⁆ B`; the other products `c a⁻¹` cancel by `simp`.
  have hcomm : p * A * B * A⁻¹ = p * ⁅A, B⁆ * B := by
    rw [commutatorElement_def]
    group
  simp only [Matrix.mul_sub, Matrix.sub_mul, hconj, mul_inv_cancel_right, hcomm]
  abel

/-- **The linearized relation of an infinitesimal conjugation.** For every tuple `x` with
commutator product `P` and every `Y ∈ 𝔰𝔲(r)`, `L (δ Y) = Y - P Y P⁻¹`: conjugation moves `P` to
`(1 + t Y) P (1 - t Y) = (1 + t (Y - P Y P⁻¹)) P` to first order. -/
theorem coe_commutatorProductLinearizationSpecialUnitary_commutatorProductCoboundary
    (x : Fin g → specialUnitaryGroup (Fin r) ℂ × specialUnitaryGroup (Fin r) ℂ)
    (Y : specialUnitaryLieAlgebra (Fin r)) :
    (commutatorProductLinearizationSpecialUnitary x (commutatorProductCoboundary x Y) :
        Matrix (Fin r) (Fin r) ℂ) =
      Y - (commutatorProduct r g x : Matrix (Fin r) (Fin r) ℂ) * Y *
        star (commutatorProduct r g x : Matrix (Fin r) (Fin r) ℂ) := by
  rw [coe_commutatorProductLinearizationSpecialUnitary_apply, commutatorProductLinearization_apply]
  simp only [coe_fst_commutatorProductCoboundary_apply, coe_snd_commutatorProductCoboundary_apply]
  -- The `j`-th summand is `f j - f (j + 1)` for the conjugates `f n = pₙ Y pₙ⁻¹` by the prefix
  -- products, so the sum telescopes from `p₀ = 1` to `p_g = P`.
  set f : ℕ → Matrix (Fin r) (Fin r) ℂ := fun n ↦
    (commutatorPrefix x n : Matrix (Fin r) (Fin r) ℂ) * Y *
      star (commutatorPrefix x n : Matrix (Fin r) (Fin r) ℂ) with hf
  calc _ = ∑ j : Fin g, (f j - f (j + 1)) :=
        Finset.sum_congr rfl fun j _ ↦ by
          rw [hf]
          beta_reduce
          rw [commutatorPrefix_succ]
          exact summand_coboundary _ _ _ _
    _ = _ := by
        rw [Fin.sum_univ_eq_sum_range (fun n ↦ f n - f (n + 1)), Finset.sum_range_sub', hf]
        simp [commutatorPrefix_of_le x le_rfl]

/-- The linearized relation kills `δ Y` exactly when `Y` commutes with the commutator product. -/
theorem commutatorProductLinearizationSpecialUnitary_commutatorProductCoboundary_eq_zero_iff
    {x : Fin g → specialUnitaryGroup (Fin r) ℂ × specialUnitaryGroup (Fin r) ℂ}
    {Y : specialUnitaryLieAlgebra (Fin r)} :
    commutatorProductLinearizationSpecialUnitary x (commutatorProductCoboundary x Y) = 0 ↔
      Commute (Y : Matrix (Fin r) (Fin r) ℂ)
        (commutatorProduct r g x : Matrix (Fin r) (Fin r) ℂ) := by
  rw [← Subtype.coe_inj,
    coe_commutatorProductLinearizationSpecialUnitary_commutatorProductCoboundary,
    ZeroMemClass.coe_zero, sub_eq_zero, eq_comm, ← commute_unitary_iff_star_right_conjugate
      (specialUnitaryGroup_le_unitaryGroup (commutatorProduct r g x).property)]
  exact Commute.symm_iff

/-- **The deformation complex is a complex on a twisted relation set**: if the commutator product
of `x` is a scalar matrix `ζ • 1`, every infinitesimal conjugation of `x` preserves it to first
order. -/
theorem range_commutatorProductCoboundary_le_ker_commutatorProductLinearizationSpecialUnitary
    {ζ : ℂ} {x : Fin g → specialUnitaryGroup (Fin r) ℂ × specialUnitaryGroup (Fin r) ℂ}
    (hx : x ∈ relationSet r ζ g) :
    LinearMap.range (commutatorProductCoboundary x) ≤
      LinearMap.ker (commutatorProductLinearizationSpecialUnitary x) := by
  rintro _ ⟨Y, rfl⟩
  rw [LinearMap.mem_ker,
    commutatorProductLinearizationSpecialUnitary_commutatorProductCoboundary_eq_zero_iff,
    mem_relationSet.mp hx]
  exact (Commute.one_right _).smul_right ζ

/-! ### Dimensions -/

/-- **The orthogonal complement of the image of the linearized relation** (Goldman). For the
invariant inner product `⟪X, Y⟫ = Re tr(X Yᴴ)` on `𝔰𝔲(r)`, the elements orthogonal to every
value of `L` are exactly the elements of the infinitesimal centralizer, the kernel of `δ`. -/
theorem orthogonal_range_commutatorProductLinearizationSpecialUnitary
    (x : Fin g → specialUnitaryGroup (Fin r) ℂ × specialUnitaryGroup (Fin r) ℂ) :
    (specialUnitaryLieAlgebra (Fin r)).reTraceForm.orthogonal
        (LinearMap.range (commutatorProductLinearizationSpecialUnitary x)) =
      LinearMap.ker (commutatorProductCoboundary x) := by
  ext Y
  simp only [LinearMap.BilinForm.mem_orthogonal_iff, LinearMap.mem_range, forall_exists_index,
    forall_apply_eq_imp_iff, mem_ker_commutatorProductCoboundary_iff]
  exact forall_reTraceForm_commutatorProductLinearizationSpecialUnitary_eq_zero_iff x Y

/-- **The image of the linearized relation** is the orthogonal complement, for
`⟪X, Y⟫ = Re tr(X Yᴴ)`, of the infinitesimal centralizer of `x`. -/
theorem range_commutatorProductLinearizationSpecialUnitary
    (x : Fin g → specialUnitaryGroup (Fin r) ℂ × specialUnitaryGroup (Fin r) ℂ) :
    LinearMap.range (commutatorProductLinearizationSpecialUnitary x) =
      (specialUnitaryLieAlgebra (Fin r)).reTraceForm.orthogonal
        (LinearMap.ker (commutatorProductCoboundary x)) := by
  rw [← orthogonal_range_commutatorProductLinearizationSpecialUnitary,
    LinearMap.BilinForm.orthogonal_orthogonal (LieSubalgebra.nondegenerate_reTraceForm _)
      (LieSubalgebra.isSymm_reTraceForm _).isRefl]

/-- The image of the linearized relation and the infinitesimal centralizer, the kernel of `δ`,
have complementary dimensions in `𝔰𝔲(r)`. -/
theorem finrank_range_commutatorProductLinearizationSpecialUnitary_add_finrank_ker
    (x : Fin g → specialUnitaryGroup (Fin r) ℂ × specialUnitaryGroup (Fin r) ℂ) :
    finrank ℝ (LinearMap.range (commutatorProductLinearizationSpecialUnitary x)) +
        finrank ℝ (LinearMap.ker (commutatorProductCoboundary x)) =
      r * r - 1 := by
  have h := LinearMap.BilinForm.finrank_orthogonal (LieSubalgebra.nondegenerate_reTraceForm _)
    (LinearMap.range (commutatorProductLinearizationSpecialUnitary x))
  have hle := Submodule.finrank_le
    (LinearMap.range (commutatorProductLinearizationSpecialUnitary x))
  rw [orthogonal_range_commutatorProductLinearizationSpecialUnitary,
    finrank_specialUnitaryLieAlgebra, Fintype.card_fin] at h
  rw [finrank_specialUnitaryLieAlgebra, Fintype.card_fin] at hle
  omega

/-- The space `𝔰𝔲(r)^{2g}` of first-order deformations of a tuple `x` has real dimension
`2g (r² - 1)`. -/
theorem finrank_fin_fun_specialUnitaryLieAlgebra_prod :
    finrank ℝ (Fin g → specialUnitaryLieAlgebra (Fin r) × specialUnitaryLieAlgebra (Fin r)) =
      2 * g * (r * r - 1) := by
  simp only [Module.finrank_pi_fintype, Module.finrank_prod, finrank_specialUnitaryLieAlgebra,
    Fintype.card_fin, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  ring

/-- **Dimension of the space of first-order deformations.** For every tuple `x`, the kernel `Z¹`
of the linearized relation on `𝔰𝔲(r)^{2g}` satisfies `dim Z¹ + (r² - 1) = 2g (r² - 1) + dim H⁰`,
where `H⁰`, the kernel of `δ`, is the trace-free infinitesimal centralizer of `x`. It is stated
additively, so that it holds also for `g = 0`. -/
theorem finrank_ker_commutatorProductLinearizationSpecialUnitary_add
    (x : Fin g → specialUnitaryGroup (Fin r) ℂ × specialUnitaryGroup (Fin r) ℂ) :
    finrank ℝ (LinearMap.ker (commutatorProductLinearizationSpecialUnitary x)) + (r * r - 1) =
      2 * g * (r * r - 1) + finrank ℝ (LinearMap.ker (commutatorProductCoboundary x)) := by
  have h := LinearMap.finrank_range_add_finrank_ker (commutatorProductLinearizationSpecialUnitary x)
  have hc := finrank_range_commutatorProductLinearizationSpecialUnitary_add_finrank_ker x
  rw [finrank_fin_fun_specialUnitaryLieAlgebra_prod] at h
  omega

/-- For `g ≥ 1` and every tuple `x`, the kernel of the linearized relation on `𝔰𝔲(r)^{2g}` has
real dimension `(2g - 1)(r² - 1) + dim H⁰`, where `H⁰`, the kernel of `δ`, is the trace-free
infinitesimal centralizer of `x`: this is the dimension of the space of first-order deformations
of a framed representation at a possibly reducible point. -/
theorem finrank_ker_commutatorProductLinearizationSpecialUnitary_eq_add (hg : g ≠ 0)
    (x : Fin g → specialUnitaryGroup (Fin r) ℂ × specialUnitaryGroup (Fin r) ℂ) :
    finrank ℝ (LinearMap.ker (commutatorProductLinearizationSpecialUnitary x)) =
      (2 * g - 1) * (r * r - 1) + finrank ℝ (LinearMap.ker (commutatorProductCoboundary x)) := by
  have h := finrank_ker_commutatorProductLinearizationSpecialUnitary_add x
  have hg' : 2 * g * (r * r - 1) = (2 * g - 1) * (r * r - 1) + (r * r - 1) := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
  omega

/-- **Dimension of the linearized relation set.** At a tuple `x` whose trace-free centralizer
vanishes, for instance a point of the coprime twisted relation set
(`TauCeti.eq_zero_of_commute_relationSet_of_trace_eq_zero`), the kernel of the linearized relation
on `𝔰𝔲(r)^{2g}` has real dimension `(2g - 1)(r² - 1)`. -/
theorem finrank_ker_commutatorProductLinearizationSpecialUnitary
    {x : Fin g → specialUnitaryGroup (Fin r) ℂ × specialUnitaryGroup (Fin r) ℂ}
    (hcent : ∀ Y : Matrix (Fin r) (Fin r) ℂ, (∀ j, Commute Y ((x j).1 : Matrix (Fin r) (Fin r) ℂ) ∧
      Commute Y ((x j).2 : Matrix (Fin r) (Fin r) ℂ)) → Y.trace = 0 → Y = 0) :
    finrank ℝ (LinearMap.ker (commutatorProductLinearizationSpecialUnitary x)) =
      (2 * g - 1) * (r * r - 1) := by
  have h := finrank_ker_commutatorProductLinearizationSpecialUnitary_add x
  rw [ker_commutatorProductCoboundary_eq_bot hcent, finrank_bot, add_zero] at h
  rw [Nat.sub_mul, one_mul]
  omega

/-- **The Euler formula.** On a twisted relation set, the first cohomology `H¹ = Z¹ / B¹` of the
deformation complex, the quotient of the kernel of the linearized relation by the image of the
coboundary, has dimension `(2g - 2)(r² - 1) + 2 dim H⁰`, where `H⁰`, the kernel of `δ`, is the
trace-free infinitesimal centralizer of `x`. It is stated additively, so that it holds also for
`g = 0`. -/
theorem finrank_ker_quotient_range_commutatorProductCoboundary_add {ζ : ℂ}
    {x : Fin g → specialUnitaryGroup (Fin r) ℂ × specialUnitaryGroup (Fin r) ℂ}
    (hx : x ∈ relationSet r ζ g) :
    finrank ℝ (LinearMap.ker (commutatorProductLinearizationSpecialUnitary x) ⧸
        (LinearMap.range (commutatorProductCoboundary x)).comap
          (LinearMap.ker (commutatorProductLinearizationSpecialUnitary x)).subtype) +
        2 * (r * r - 1) =
      2 * g * (r * r - 1) + 2 * finrank ℝ (LinearMap.ker (commutatorProductCoboundary x)) := by
  have hq := Submodule.finrank_quotient_add_finrank
    ((LinearMap.range (commutatorProductCoboundary x)).comap
      (LinearMap.ker (commutatorProductLinearizationSpecialUnitary x)).subtype)
  rw [(Submodule.comapSubtypeEquivOfLe
    (range_commutatorProductCoboundary_le_ker_commutatorProductLinearizationSpecialUnitary
      hx)).finrank_eq] at hq
  have hδ := LinearMap.finrank_range_add_finrank_ker (commutatorProductCoboundary x)
  have hL := finrank_ker_commutatorProductLinearizationSpecialUnitary_add x
  rw [finrank_specialUnitaryLieAlgebra, Fintype.card_fin] at hδ
  omega

/-- **The Euler formula**, for positive genus: on a twisted relation set, the first cohomology
`H¹ = Z¹ / B¹` of the deformation complex has dimension `(2g - 2)(r² - 1) + 2 dim H⁰`, where
`H⁰`, the kernel of `δ`, is the trace-free infinitesimal centralizer of `x`. For the untwisted
relation set `ζ = 1` this is the Euler characteristic count `dim H¹ = (2g - 2) dim G + 2 dim H⁰`
of the group cohomology of the surface group with coefficients in `𝔰𝔲(r)` twisted by `Ad x`, for
`G = SU(r)`. -/
theorem finrank_ker_quotient_range_commutatorProductCoboundary_eq_add (hg : g ≠ 0) {ζ : ℂ}
    {x : Fin g → specialUnitaryGroup (Fin r) ℂ × specialUnitaryGroup (Fin r) ℂ}
    (hx : x ∈ relationSet r ζ g) :
    finrank ℝ (LinearMap.ker (commutatorProductLinearizationSpecialUnitary x) ⧸
        (LinearMap.range (commutatorProductCoboundary x)).comap
          (LinearMap.ker (commutatorProductLinearizationSpecialUnitary x)).subtype) =
      (2 * g - 2) * (r * r - 1) +
        2 * finrank ℝ (LinearMap.ker (commutatorProductCoboundary x)) := by
  have h := finrank_ker_quotient_range_commutatorProductCoboundary_add hx
  have hle : 2 * (r * r - 1) ≤ 2 * g * (r * r - 1) :=
    Nat.mul_le_mul_right _ (by omega)
  rw [Nat.sub_mul]
  omega

/-- **The Euler formula at an irreducible point.** For a primitive `r`-th root of unity `ζ`, the
first cohomology of the deformation complex at a point of the twisted relation set `relationSet
r ζ g` has dimension `(2g - 2)(r² - 1)`; for `r = 2`, `ζ = -1` this is `6g - 6`. -/
theorem finrank_ker_quotient_range_commutatorProductCoboundary_of_isPrimitiveRoot {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ r)
    {x : Fin g → specialUnitaryGroup (Fin r) ℂ × specialUnitaryGroup (Fin r) ℂ}
    (hx : x ∈ relationSet r ζ g) :
    finrank ℝ (LinearMap.ker (commutatorProductLinearizationSpecialUnitary x) ⧸
        (LinearMap.range (commutatorProductCoboundary x)).comap
          (LinearMap.ker (commutatorProductLinearizationSpecialUnitary x)).subtype) =
      (2 * g - 2) * (r * r - 1) := by
  have h := finrank_ker_quotient_range_commutatorProductCoboundary_add hx
  rw [ker_commutatorProductCoboundary_eq_bot
    (eq_zero_of_commute_relationSet_of_trace_eq_zero hζ hx), finrank_bot, mul_zero, add_zero] at h
  rw [Nat.sub_mul]
  omega

/-- Infinitesimal conjugation acts coordinatewise when a pair of holonomies is appended. -/
@[simp]
theorem commutatorProductCoboundary_snoc
    (x : Fin g → specialUnitaryGroup (Fin r) ℂ × specialUnitaryGroup (Fin r) ℂ)
    (a : specialUnitaryGroup (Fin r) ℂ × specialUnitaryGroup (Fin r) ℂ)
    (Y : specialUnitaryLieAlgebra (Fin r)) :
    commutatorProductCoboundary (Fin.snoc x a) Y =
      Fin.snoc (commutatorProductCoboundary x Y)
        ((specialUnitaryAdjointRepresentation (Fin r)).coboundary Y
            (Submonoid.inclusion specialUnitaryGroup_le_unitaryGroup a.1⁻¹),
          (specialUnitaryAdjointRepresentation (Fin r)).coboundary Y
            (Submonoid.inclusion specialUnitaryGroup_le_unitaryGroup a.2⁻¹)) := by
  funext j
  refine Fin.lastCases ?_ (fun i ↦ ?_) j <;>
    apply Prod.ext <;> apply Subtype.ext <;> simp [← Matrix.star_eq_inv]

/-- **Central twists do not change the coboundary.** Multiplying the entries of a tuple by central
elements of `SU(r)` leaves the infinitesimal conjugation action `δ` unchanged, since conjugation of
matrices by a central element, a scalar of modulus one, is trivial. Together with
`TauCeti.commutatorProductLinearizationSpecialUnitary_center_mul`, the deformation complex of a
tuple depends only on its image in `PSU(r)^{2g}`. -/
@[simp]
theorem commutatorProductCoboundary_center_mul
    (ε : Fin g → Subgroup.center (specialUnitaryGroup (Fin r) ℂ) ×
      Subgroup.center (specialUnitaryGroup (Fin r) ℂ))
    (x : Fin g → specialUnitaryGroup (Fin r) ℂ × specialUnitaryGroup (Fin r) ℂ) :
    commutatorProductCoboundary (fun j ↦ ((ε j).1.val * (x j).1, (ε j).2.val * (x j).2)) =
      commutatorProductCoboundary x := by
  -- Conjugation of matrices by `(z a)⁻¹` with `z` central is conjugation by `a⁻¹`.
  have hconj {z : specialUnitaryGroup (Fin r) ℂ}
      (hz : z ∈ Subgroup.center (specialUnitaryGroup (Fin r) ℂ))
      (a : specialUnitaryGroup (Fin r) ℂ) (Y : Matrix (Fin r) (Fin r) ℂ) :
      star ((z * a : specialUnitaryGroup (Fin r) ℂ) : Matrix (Fin r) (Fin r) ℂ) * Y *
          ((z * a : specialUnitaryGroup (Fin r) ℂ) : Matrix (Fin r) (Fin r) ℂ) =
        star (a : Matrix (Fin r) (Fin r) ℂ) * Y * (a : Matrix (Fin r) (Fin r) ℂ) := by
    obtain ⟨ω, -, hω⟩ := specialUnitaryGroup.mem_center_iff.mp hz
    have hcomm : (z : Matrix (Fin r) (Fin r) ℂ) * Y = Y * (z : Matrix (Fin r) (Fin r) ℂ) := by
      rw [← hω]
      exact (scalar_commute ω (fun _ ↦ Commute.all _ _) Y).eq
    calc _ = star (a : Matrix (Fin r) (Fin r) ℂ) *
            (star (z : Matrix (Fin r) (Fin r) ℂ) * (Y * (z : Matrix (Fin r) (Fin r) ℂ))) *
            (a : Matrix (Fin r) (Fin r) ℂ) := by
          rw [Submonoid.coe_mul, star_mul]
          simp only [Matrix.mul_assoc]
      _ = _ := by
          rw [← hcomm, ← Matrix.mul_assoc (star (z : Matrix (Fin r) (Fin r) ℂ)),
            specialUnitaryGroup.star_mul_self, Matrix.one_mul]
  refine LinearMap.ext fun Y ↦ funext fun j ↦ Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
  · rw [coe_fst_commutatorProductCoboundary_apply, coe_fst_commutatorProductCoboundary_apply,
      hconj (ε j).1.property]
  · rw [coe_snd_commutatorProductCoboundary_apply, coe_snd_commutatorProductCoboundary_apply,
      hconj (ε j).2.property]

namespace SpecialUnitaryDeformation

variable {ζ : ℂ}

/-- First-order deformations preserving the surface relation, in left-trivialized coordinates. -/
noncomputable abbrev surfaceCocycles (x : relationSet r ζ g) :=
  LinearMap.ker (commutatorProductLinearizationSpecialUnitary x.val)

/-- Infinitesimal conjugations, regarded as surface cocycles. -/
noncomputable def surfaceCoboundary (x : relationSet r ζ g) :
    specialUnitaryLieAlgebra (Fin r) →ₗ[ℝ] surfaceCocycles x :=
  (commutatorProductCoboundary x.val).codRestrict _ fun Y ↦
    range_commutatorProductCoboundary_le_ker_commutatorProductLinearizationSpecialUnitary
      x.property (LinearMap.mem_range_self _ Y)

/-- The surface coboundary has the usual infinitesimal conjugation coordinates. -/
@[simp]
theorem coe_surfaceCoboundary_apply (x : relationSet r ζ g) (Y : specialUnitaryLieAlgebra (Fin r)) :
    (surfaceCoboundary x Y).val = commutatorProductCoboundary x.val Y := (rfl)

/-- Surface coboundaries are the infinitesimal conjugations inside the surface cocycles. -/
theorem range_surfaceCoboundary (x : relationSet r ζ g) :
    LinearMap.range (surfaceCoboundary x) =
      (LinearMap.range (commutatorProductCoboundary x.val)).comap
        (LinearMap.ker (commutatorProductLinearizationSpecialUnitary x.val)).subtype :=
  LinearMap.range_codRestrict _ _ _

/-- First deformation cohomology of a surface tuple, cocycles modulo infinitesimal conjugation. -/
abbrev SurfaceH1 (x : relationSet r ζ g) :=
  surfaceCocycles x ⧸ LinearMap.range (surfaceCoboundary x)

/-- At a primitive twist a surface tuple has no infinitesimal stabilizer, so infinitesimal
conjugation into its cocycles is injective. -/
theorem surfaceCoboundary_injective (hζ : IsPrimitiveRoot ζ r) (x : relationSet r ζ g) :
    Function.Injective (surfaceCoboundary x) := by
  intro Y Z h
  exact (LinearMap.ker_eq_bot.mp (ker_commutatorProductCoboundary_eq_bot
    (eq_zero_of_commute_relationSet_of_trace_eq_zero hζ x.property)))
      (congrArg Subtype.val h)

/-- At a primitive twist, surface deformation cohomology has dimension `(2g - 2)(r² - 1)`. -/
theorem finrank_surfaceH1 (hζ : IsPrimitiveRoot ζ r) (x : relationSet r ζ g) :
    finrank ℝ (SurfaceH1 x) = (2 * g - 2) * (r * r - 1) := by
  unfold SurfaceH1
  rw [range_surfaceCoboundary]
  exact finrank_ker_quotient_range_commutatorProductCoboundary_of_isPrimitiveRoot hζ x.property

end SpecialUnitaryDeformation

end TauCeti

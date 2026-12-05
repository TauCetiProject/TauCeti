/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Unitary.Special
public import TauCeti.RepresentationTheory.SurfaceGroup.SpecialUnitary
import Mathlib.Algebra.Star.UnitaryStarAlgAut
import TauCeti.Algebra.Lie.GeneralLinear.TraceForm
import TauCeti.Algebra.Star.Basic
import TauCeti.LinearAlgebra.Matrix.SpecialUnitaryGroup.Basic
import TauCeti.LinearAlgebra.Matrix.Trace.Hermitian

/-!
# The linearized commutator relation in `SU(r)`

For a tuple `x = (A₁, B₁, …, A_g, B_g)` in `SU(r)`, write `cⱼ = ⁅Aⱼ, Bⱼ⁆` and
`pⱼ = c₁ ⋯ cⱼ₋₁` for the ordered product of the commutators before the `j`-th one
(`TauCeti.commutatorPrefix`). Moving `Aⱼ` to `Aⱼ (1 + t ξⱼ)` and `Bⱼ` to `Bⱼ (1 + t ηⱼ)` moves the
commutator product `P = c₁ ⋯ c_g` (`TauCeti.commutatorProduct`) to first order in `t` to
`P + t L(ξ, η) P`, where `L = L_x` is the complex-linear map
(`TauCeti.commutatorProductLinearization`)

`L(ξ, η) = ∑ⱼ (Ad_{aⱼ} ξⱼ - Ad_{bⱼ} ξⱼ + Ad_{bⱼ} ηⱼ - Ad_{dⱼ} ηⱼ)`,

`aⱼ = pⱼ Aⱼ`, `bⱼ = pⱼ Aⱼ Bⱼ`, `dⱼ = pⱼ Aⱼ Bⱼ Aⱼ⁻¹ = pⱼ₊₁ Bⱼ`, with `Ad_u M = u M u⁻¹`. This is
the Fox-calculus formula for the right-trivialized differential of the surface-group relation.
The identification of `L` with the Fréchet derivative of the commutator product is made in
`TauCeti.Geometry.Symplectic.GaugeModuli.RelationModel.Submersion`.

The trace pairing `(Y, M) ↦ tr (Y M)` is nondegenerate, and conjugation by a unitary matrix is its
own adjoint up to inversion. So a matrix `Y` pairs to zero with the whole image of `L` exactly when
it commutes with every `Aⱼ` and `Bⱼ`
(`TauCeti.forall_trace_mul_commutatorProductLinearization_eq_zero_iff`): the annihilator of the
image is the infinitesimal centralizer of the tuple (Goldman). Every value of `L` is trace-free
(`TauCeti.trace_commutatorProductLinearization`).

If the trace-free centralizer of `x` vanishes, that is, the only trace-free matrix commuting with
every `Aⱼ` and `Bⱼ` is `0`, the image of `L` is therefore the whole space of trace-free matrices
(`TauCeti.range_commutatorProductLinearization`). This holds for `x` in the twisted relation set
`TauCeti.relationSet r ζ g` with `ζ` a primitive `r`-th root of unity, by Schur's lemma
(`TauCeti.eq_zero_of_commute_relationSet_of_trace_eq_zero`).

The same holds on the real forms. `L` commutes with `M ↦ Mᴴ` and kills scalar matrices, so it
restricts to a real-linear map `𝔰𝔲(r)^{2g} → 𝔰𝔲(r)`
(`TauCeti.commutatorProductLinearizationSpecialUnitary`), the linearized relation on the tangent
space of `SU(r)^{2g}` at `x`, and this restriction is onto
(`TauCeti.commutatorProductLinearizationSpecialUnitary_surjective`). Its kernel, the space of
first-order deformations of `x` inside the relation set, therefore has real dimension
`(2g - 1)(r² - 1)`
(`TauCeti.finrank_ker_commutatorProductLinearizationSpecialUnitary`). This is the dimension of
the space of first-order deformations (the Zariski tangent space) of the framed representation
variety at a point with trivial trace-free infinitesimal stabilizer.

At a reducible tuple the image of `L_x` is smaller, by exactly the infinitesimal centralizer
`𝔷(x) ⊆ 𝔰𝔲(r)` of the tuple, the trace-free skew-Hermitian matrices commuting with every `Aⱼ`
and `Bⱼ` (`TauCeti.infinitesimalCentralizer`). For the Killing form of `𝔰𝔲(r)`, which is
nondegenerate, the orthogonal complement of the image of `L_x` on `𝔰𝔲(r)^{2g}` is `𝔷(x)`
(`TauCeti.orthogonal_range_commutatorProductLinearizationSpecialUnitary`), and the image is the
orthogonal complement of `𝔷(x)` (`TauCeti.range_commutatorProductLinearizationSpecialUnitary`).
This is again Goldman's annihilator computation, read on the real form: the trace of a product of
two elements of `𝔰𝔲(r)` is real, and every value of `L_x` is a value on `𝔰𝔲(r)^{2g}` plus `i`
times another.
Hence, at every tuple `x`, the kernel of `L_x` on `𝔰𝔲(r)^{2g}` has real dimension
`(2g - 1)(r² - 1) + dim 𝔷(x)`
(`TauCeti.finrank_ker_commutatorProductLinearizationSpecialUnitary_eq_add`).

Simultaneous conjugation of `x` by `exp(t X)` gives, to first order, the *infinitesimal
conjugation* `δ_x X = (Aⱼ⁻¹ X Aⱼ - X, Bⱼ⁻¹ X Bⱼ - X)ⱼ` (`TauCeti.infinitesimalConjugation`), whose
kernel is `𝔷(x)` (`TauCeti.ker_infinitesimalConjugation`). The linearized relation moves the
commutator product `P` along it by `L_x (δ_x X) = X - P X P⁻¹`
(`TauCeti.coe_commutatorProductLinearizationSpecialUnitary_infinitesimalConjugation`), a telescoping
sum over the prefix products. On a twisted relation set `P` is scalar, so every infinitesimal
conjugation lies in the kernel of `L_x`
(`TauCeti.range_infinitesimalConjugation_le_ker_commutatorProductLinearizationSpecialUnitary`), and
the sequence

`0 → 𝔰𝔲(r) ⧸ 𝔷(x) → ker L_x → ker L_x ⧸ range δ_x → 0`

counts the deformations of `x` modulo conjugation: `ker L_x ⧸ range δ_x` has real dimension
`(2g - 2)(r² - 1) + 2 dim 𝔷(x)`
(`TauCeti.finrank_quotient_range_infinitesimalConjugation_eq_add`). For the untwisted relation
`P = 1`, the kernel of `L_x` is the space of group `1`-cocycles of the surface group with
coefficients in `𝔰𝔲(r)` twisted by `Ad x`, written through their values on the generators, the
values of `δ_x` are the coboundaries and `𝔷(x)` is `H⁰`; the two dimension counts are then
`dim Z¹ = (2g - 1) dim 𝔨 + dim H⁰` and `dim H¹ = (2g - 2) dim 𝔨 + 2 dim H⁰` for `𝔨 = 𝔰𝔲(r)`.

## Main definitions

* `TauCeti.commutatorPrefix`: the ordered product of the first `j` commutators of a tuple.
* `TauCeti.commutatorProductLinearization`: the right-trivialized linearization `L_x` of the
  commutator product, a complex-linear map `(Mₙ(ℂ) × Mₙ(ℂ))^g → Mₙ(ℂ)`.
* `TauCeti.commutatorProductLinearizationSpecialUnitary`: its restriction `𝔰𝔲(r)^{2g} → 𝔰𝔲(r)`.
* `TauCeti.infinitesimalCentralizer`: the elements of `𝔰𝔲(r)` commuting with every entry of a
  tuple.
* `TauCeti.infinitesimalConjugation`: the infinitesimal conjugation `𝔰𝔲(r) → 𝔰𝔲(r)^{2g}` at a
  tuple.

## Main results

* `TauCeti.forall_trace_mul_commutatorProductLinearization_eq_zero_iff`: the trace annihilator of
  the image of `L_x` is the commutant of the entries of `x`.
* `TauCeti.range_commutatorProductLinearization`: when the trace-free centralizer of `x` vanishes,
  the image of `L_x` is the space of trace-free matrices.
* `TauCeti.commutatorProductLinearizationSpecialUnitary_surjective`,
  `TauCeti.finrank_ker_commutatorProductLinearizationSpecialUnitary`: there, the linearized
  relation on `𝔰𝔲(r)^{2g}` is onto `𝔰𝔲(r)`, with kernel of dimension `(2g - 1)(r² - 1)`.
* `TauCeti.orthogonal_range_commutatorProductLinearizationSpecialUnitary`,
  `TauCeti.range_commutatorProductLinearizationSpecialUnitary`,
  `TauCeti.finrank_range_commutatorProductLinearizationSpecialUnitary_add`: at any tuple, the
  image of the linearized relation on `𝔰𝔲(r)^{2g}` and the infinitesimal centralizer are each
  other's Killing orthogonals, of complementary dimensions.
* `TauCeti.finrank_ker_commutatorProductLinearizationSpecialUnitary_add`,
  `TauCeti.finrank_ker_commutatorProductLinearizationSpecialUnitary_eq_add`: at any tuple, the
  kernel has dimension `(2g - 1)(r² - 1) + dim 𝔷(x)`.
* `TauCeti.ker_infinitesimalConjugation`,
  `TauCeti.coe_commutatorProductLinearizationSpecialUnitary_infinitesimalConjugation`,
  `TauCeti.range_infinitesimalConjugation_le_ker_commutatorProductLinearizationSpecialUnitary`:
  infinitesimal conjugation has kernel `𝔷(x)`, moves the commutator product by `X - P X P⁻¹`, and
  lands in the kernel of the linearized relation on a twisted relation set.
* `TauCeti.finrank_quotient_range_infinitesimalConjugation_add`,
  `TauCeti.finrank_quotient_range_infinitesimalConjugation_eq_add`: on a twisted relation set, the
  deformations modulo infinitesimal conjugation have dimension `(2g - 2)(r² - 1) + 2 dim 𝔷(x)`.

## References

* W. M. Goldman, *The symplectic nature of fundamental groups of surfaces*, Advances in
  Mathematics 54 (1984), 200–225, §1 (the cocycles `Z¹(π; 𝔤_{Ad φ})` of a surface group and
  their dimension) and §3 (Proposition 3.7 and its proof).
* K. Wehrheim and C. T. Woodward, *Floer field theory for coprime rank and degree*,
  arXiv:1601.04924, §3 (Theorem 3.3.3).
-/

public section

open Matrix Module
open scoped commutatorElement

namespace TauCeti

variable {r g : ℕ}

/-! ### Prefix products of commutators -/

/-- The ordered product `c₁ ⋯ cⱼ` of the first `j` commutators `cᵢ = ⁅Aᵢ, Bᵢ⁆` of a tuple
`(A₁, B₁, …, A_g, B_g)` in `SU(r)`; for `j ≥ g` it is the full commutator product. -/
def commutatorPrefix
    (x : Fin g → specialUnitaryGroup (Fin r) ℂ × specialUnitaryGroup (Fin r) ℂ) (j : ℕ) :
    specialUnitaryGroup (Fin r) ℂ :=
  ((List.ofFn fun i => ⁅(x i).1, (x i).2⁆).take j).prod

theorem commutatorPrefix_def
    (x : Fin g → specialUnitaryGroup (Fin r) ℂ × specialUnitaryGroup (Fin r) ℂ) (j : ℕ) :
    commutatorPrefix x j = ((List.ofFn fun i => ⁅(x i).1, (x i).2⁆).take j).prod :=
  (rfl)

@[simp]
theorem commutatorPrefix_zero
    (x : Fin g → specialUnitaryGroup (Fin r) ℂ × specialUnitaryGroup (Fin r) ℂ) :
    commutatorPrefix x 0 = 1 := by
  simp [commutatorPrefix]

/-- Appending the next commutator to a prefix product. -/
theorem commutatorPrefix_succ
    (x : Fin g → specialUnitaryGroup (Fin r) ℂ × specialUnitaryGroup (Fin r) ℂ) (j : Fin g) :
    commutatorPrefix x (j + 1) = commutatorPrefix x j * ⁅(x j).1, (x j).2⁆ := by
  rw [commutatorPrefix, commutatorPrefix, List.prod_take_succ _ _ (by simp), List.getElem_ofFn]

/-- A prefix product covering all the commutators is the commutator product. -/
theorem commutatorPrefix_of_le
    (x : Fin g → specialUnitaryGroup (Fin r) ℂ × specialUnitaryGroup (Fin r) ℂ) {j : ℕ}
    (hj : g ≤ j) :
    commutatorPrefix x j = commutatorProduct r g x := by
  rw [commutatorPrefix, List.take_of_length_le (by simpa using hj), commutatorProduct_apply]

/-! ### The linearization -/

/-- **The linearized commutator relation.** For a tuple `x = (A₁, B₁, …, A_g, B_g)` in `SU(r)`,
the complex-linear map

`(ξ, η) ↦ ∑ⱼ (Ad_{aⱼ} ξⱼ - Ad_{bⱼ} ξⱼ + Ad_{bⱼ} ηⱼ - Ad_{dⱼ} ηⱼ)`,

with `aⱼ = pⱼ Aⱼ`, `bⱼ = pⱼ Aⱼ Bⱼ`, `dⱼ = pⱼ₊₁ Bⱼ = pⱼ Aⱼ Bⱼ Aⱼ⁻¹` for the prefix products
`pⱼ = TauCeti.commutatorPrefix x j`, and `Ad_u M = u M u⁻¹`. Moving `Aⱼ` to `Aⱼ (1 + t ξⱼ)` and
`Bⱼ` to `Bⱼ (1 + t ηⱼ)` moves the commutator product `P` to `P + t L(ξ, η) P` to first order. -/
noncomputable def commutatorProductLinearization
    (x : Fin g → specialUnitaryGroup (Fin r) ℂ × specialUnitaryGroup (Fin r) ℂ) :
    (Fin g → Matrix (Fin r) (Fin r) ℂ × Matrix (Fin r) (Fin r) ℂ) →ₗ[ℂ]
      Matrix (Fin r) (Fin r) ℂ where
  toFun v := ∑ j : Fin g,
    (((commutatorPrefix x j * (x j).1 : specialUnitaryGroup (Fin r) ℂ) : Matrix (Fin r) (Fin r) ℂ) *
        (v j).1 * star ((commutatorPrefix x j * (x j).1 : specialUnitaryGroup (Fin r) ℂ) :
          Matrix (Fin r) (Fin r) ℂ) -
      ((commutatorPrefix x j * (x j).1 * (x j).2 : specialUnitaryGroup (Fin r) ℂ) :
          Matrix (Fin r) (Fin r) ℂ) * (v j).1 *
        star ((commutatorPrefix x j * (x j).1 * (x j).2 : specialUnitaryGroup (Fin r) ℂ) :
          Matrix (Fin r) (Fin r) ℂ) +
      ((commutatorPrefix x j * (x j).1 * (x j).2 : specialUnitaryGroup (Fin r) ℂ) :
          Matrix (Fin r) (Fin r) ℂ) * (v j).2 *
        star ((commutatorPrefix x j * (x j).1 * (x j).2 : specialUnitaryGroup (Fin r) ℂ) :
          Matrix (Fin r) (Fin r) ℂ) -
      ((commutatorPrefix x (j + 1) * (x j).2 : specialUnitaryGroup (Fin r) ℂ) :
          Matrix (Fin r) (Fin r) ℂ) * (v j).2 *
        star ((commutatorPrefix x (j + 1) * (x j).2 : specialUnitaryGroup (Fin r) ℂ) :
          Matrix (Fin r) (Fin r) ℂ))
  map_add' v w := by
    simp only [Pi.add_apply, Prod.fst_add, Prod.snd_add, Matrix.mul_add, Matrix.add_mul,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by abel
  map_smul' c v := by
    simp only [Pi.smul_apply, Prod.smul_fst, Prod.smul_snd, Matrix.mul_smul, Matrix.smul_mul,
      Finset.smul_sum, smul_add, smul_sub, RingHom.id_apply]

/-- Evaluation of `TauCeti.commutatorProductLinearization`. -/
theorem commutatorProductLinearization_apply
    (x : Fin g → specialUnitaryGroup (Fin r) ℂ × specialUnitaryGroup (Fin r) ℂ)
    (v : Fin g → Matrix (Fin r) (Fin r) ℂ × Matrix (Fin r) (Fin r) ℂ) :
    commutatorProductLinearization x v = ∑ j : Fin g,
      (((commutatorPrefix x j * (x j).1 : specialUnitaryGroup (Fin r) ℂ) :
          Matrix (Fin r) (Fin r) ℂ) * (v j).1 *
          star ((commutatorPrefix x j * (x j).1 : specialUnitaryGroup (Fin r) ℂ) :
            Matrix (Fin r) (Fin r) ℂ) -
        ((commutatorPrefix x j * (x j).1 * (x j).2 : specialUnitaryGroup (Fin r) ℂ) :
            Matrix (Fin r) (Fin r) ℂ) * (v j).1 *
          star ((commutatorPrefix x j * (x j).1 * (x j).2 : specialUnitaryGroup (Fin r) ℂ) :
            Matrix (Fin r) (Fin r) ℂ) +
        ((commutatorPrefix x j * (x j).1 * (x j).2 : specialUnitaryGroup (Fin r) ℂ) :
            Matrix (Fin r) (Fin r) ℂ) * (v j).2 *
          star ((commutatorPrefix x j * (x j).1 * (x j).2 : specialUnitaryGroup (Fin r) ℂ) :
            Matrix (Fin r) (Fin r) ℂ) -
        ((commutatorPrefix x (j + 1) * (x j).2 : specialUnitaryGroup (Fin r) ℂ) :
            Matrix (Fin r) (Fin r) ℂ) * (v j).2 *
          star ((commutatorPrefix x (j + 1) * (x j).2 : specialUnitaryGroup (Fin r) ℂ) :
            Matrix (Fin r) (Fin r) ℂ)) :=
  (rfl)

/-! ### Conjugation by special unitary matrices -/

section Conj

/-- Conjugation `Ad_u : M ↦ u M u⁻¹` of matrices by an element `u` of `SU(r)`, as a star-algebra
automorphism: `Unitary.conjStarAlgAut` restricted to `SU(r)`. The inverse `M ↦ u⁻¹ M u` is the
adjoint of `Ad_u` for the trace pairing. -/
private noncomputable def conjAut : specialUnitaryGroup (Fin r) ℂ →*
    (Matrix (Fin r) (Fin r) ℂ ≃⋆ₐ[ℂ] Matrix (Fin r) (Fin r) ℂ) :=
  (Unitary.conjStarAlgAut ℂ _).comp (Submonoid.inclusion specialUnitaryGroup_le_unitaryGroup)

variable (u : specialUnitaryGroup (Fin r) ℂ) (Y M : Matrix (Fin r) (Fin r) ℂ)

private theorem conjAut_inv_apply :
    (conjAut u)⁻¹ Y = star (u : Matrix (Fin r) (Fin r) ℂ) * Y * u := by
  rw [StarAlgEquiv.aut_inv, conjAut, MonoidHom.comp_apply, Unitary.conjStarAlgAut_symm_apply,
    Submonoid.coe_inclusion]

/-- `(conjAut u)⁻¹` fixes `Y` exactly when `Y` commutes with `u`. -/
private theorem conjAut_inv_apply_eq_self_iff :
    (conjAut u)⁻¹ Y = Y ↔ Commute Y (u : Matrix (Fin r) (Fin r) ℂ) := by
  rw [conjAut_inv_apply]
  constructor
  · intro h
    have := congrArg (fun Z ↦ (u : Matrix (Fin r) (Fin r) ℂ) * Z) h
    simp only [← Matrix.mul_assoc, specialUnitaryGroup.mul_star_self, Matrix.one_mul] at this
    exact this
  · intro h
    rw [Matrix.mul_assoc, h.eq, ← Matrix.mul_assoc, specialUnitaryGroup.star_mul_self,
      Matrix.one_mul]

/-- `Ad_u` and its inverse are adjoint for the trace pairing:
`tr (Y (u M u⁻¹)) = tr (M (u⁻¹ Y u))`. -/
private theorem trace_mul_conj_eq_trace_mul_conjAut_inv :
    (Y * ((u : Matrix (Fin r) (Fin r) ℂ) * M * star (u : Matrix (Fin r) (Fin r) ℂ))).trace =
      (M * (conjAut u)⁻¹ Y).trace := by
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, trace_mul_comm, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, ← conjAut_inv_apply]
  exact trace_mul_comm _ _

/-- `(conjAut a)⁻¹ Y = (conjAut b)⁻¹ Y` as soon as `Y` pairs to zero, under the trace pairing,
with `Ad_a M - Ad_b M` for every `M`. -/
private theorem conjAut_inv_apply_eq_of_forall_trace {a b : specialUnitaryGroup (Fin r) ℂ}
    {Y : Matrix (Fin r) (Fin r) ℂ}
    (h : ∀ M, (Y * ((a : Matrix (Fin r) (Fin r) ℂ) * M * star (a : Matrix (Fin r) (Fin r) ℂ) -
      (b : Matrix (Fin r) (Fin r) ℂ) * M * star (b : Matrix (Fin r) (Fin r) ℂ))).trace = 0) :
    (conjAut a)⁻¹ Y = (conjAut b)⁻¹ Y := by
  refine Matrix.ext_iff_trace_mul_left.mpr fun M ↦ ?_
  have hM := h M
  rwa [Matrix.mul_sub, trace_sub, sub_eq_zero, trace_mul_conj_eq_trace_mul_conjAut_inv,
    trace_mul_conj_eq_trace_mul_conjAut_inv] at hM

end Conj

/-! ### The annihilator of the image -/

/-- The value of `L_x` on a tuple concentrated in the first slot `j`. -/
private theorem commutatorProductLinearization_single_fst
    (x : Fin g → specialUnitaryGroup (Fin r) ℂ × specialUnitaryGroup (Fin r) ℂ) (j : Fin g)
    (M : Matrix (Fin r) (Fin r) ℂ) :
    commutatorProductLinearization x (Pi.single j (M, 0)) =
      ((commutatorPrefix x j * (x j).1 : specialUnitaryGroup (Fin r) ℂ) :
          Matrix (Fin r) (Fin r) ℂ) * M *
          star ((commutatorPrefix x j * (x j).1 : specialUnitaryGroup (Fin r) ℂ) :
            Matrix (Fin r) (Fin r) ℂ) -
        ((commutatorPrefix x j * (x j).1 * (x j).2 : specialUnitaryGroup (Fin r) ℂ) :
            Matrix (Fin r) (Fin r) ℂ) * M *
          star ((commutatorPrefix x j * (x j).1 * (x j).2 : specialUnitaryGroup (Fin r) ℂ) :
            Matrix (Fin r) (Fin r) ℂ) := by
  rw [commutatorProductLinearization_apply, Finset.sum_eq_single j (fun i _ hi ↦ by
    simp [hi]) (by simp)]
  simp

/-- The value of `L_x` on a tuple concentrated in the second slot `j`. -/
private theorem commutatorProductLinearization_single_snd
    (x : Fin g → specialUnitaryGroup (Fin r) ℂ × specialUnitaryGroup (Fin r) ℂ) (j : Fin g)
    (M : Matrix (Fin r) (Fin r) ℂ) :
    commutatorProductLinearization x (Pi.single j (0, M)) =
      ((commutatorPrefix x j * (x j).1 * (x j).2 : specialUnitaryGroup (Fin r) ℂ) :
            Matrix (Fin r) (Fin r) ℂ) * M *
          star ((commutatorPrefix x j * (x j).1 * (x j).2 : specialUnitaryGroup (Fin r) ℂ) :
            Matrix (Fin r) (Fin r) ℂ) -
        ((commutatorPrefix x (j + 1) * (x j).2 : specialUnitaryGroup (Fin r) ℂ) :
            Matrix (Fin r) (Fin r) ℂ) * M *
          star ((commutatorPrefix x (j + 1) * (x j).2 : specialUnitaryGroup (Fin r) ℂ) :
            Matrix (Fin r) (Fin r) ℂ) := by
  rw [commutatorProductLinearization_apply, Finset.sum_eq_single j (fun i _ hi ↦ by
    simp [hi]) (by simp)]
  simp

/-- One step of the induction behind
`TauCeti.forall_trace_mul_commutatorProductLinearization_eq_zero_iff`: if `Y` commutes with `p`,
`Ad_{p A}⁻¹ Y = Ad_{p A B}⁻¹ Y` and `Ad_{p A B}⁻¹ Y = Ad_{p ⁅A, B⁆ B}⁻¹ Y`, then `Y` commutes with
`A` and with `B`. -/
private theorem commute_of_conjAut_inv_apply_eq (p A B : specialUnitaryGroup (Fin r) ℂ)
    {Y : Matrix (Fin r) (Fin r) ℂ} (hp : Commute Y (p : Matrix (Fin r) (Fin r) ℂ))
    (h₁ : (conjAut (p * A))⁻¹ Y = (conjAut (p * A * B))⁻¹ Y)
    (h₂ : (conjAut (p * A * B))⁻¹ Y = (conjAut (p * ⁅A, B⁆ * B))⁻¹ Y) :
    Commute Y (A : Matrix (Fin r) (Fin r) ℂ) ∧ Commute Y (B : Matrix (Fin r) (Fin r) ℂ) := by
  rw [← conjAut_inv_apply_eq_self_iff] at hp
  -- Expand the three conjugations in the group of star-algebra automorphisms.
  have hpA : (conjAut (p * A))⁻¹ = (conjAut A)⁻¹ * (conjAut p)⁻¹ := by
    rw [map_mul, _root_.mul_inv_rev]
  have hpAB : (conjAut (p * A * B))⁻¹ = (conjAut B)⁻¹ * (conjAut A)⁻¹ * (conjAut p)⁻¹ := by
    simp only [map_mul]
    group
  have hpc : (conjAut (p * ⁅A, B⁆ * B))⁻¹ =
      conjAut A * (conjAut B)⁻¹ * (conjAut A)⁻¹ * (conjAut p)⁻¹ := by
    simp only [commutatorElement_def, map_mul, map_inv]
    group
  simp only [hpA, hpAB, hpc, StarAlgEquiv.mul_apply, hp] at h₁ h₂
  -- `h₁` says that `Ad_B⁻¹` fixes `Ad_A⁻¹ Y`, and then `h₂` says that `Ad_A⁻¹` fixes `Y`.
  rw [← h₁, ← StarAlgEquiv.mul_apply, mul_inv_cancel, StarAlgEquiv.one_apply] at h₂
  rw [h₂] at h₁
  exact ⟨(conjAut_inv_apply_eq_self_iff A Y).mp h₂, (conjAut_inv_apply_eq_self_iff B Y).mp h₁.symm⟩

/-- A matrix pairing to zero with every value of `L_x` commutes with every entry of `x`: testing
against single slots shows that `Y` commutes with `Aⱼ` and `Bⱼ` as soon as it commutes with the
prefix product `pⱼ`, and the prefix products are built from these entries. -/
private theorem commute_of_forall_trace_mul_commutatorProductLinearization_eq_zero
    (x : Fin g → specialUnitaryGroup (Fin r) ℂ × specialUnitaryGroup (Fin r) ℂ)
    {Y : Matrix (Fin r) (Fin r) ℂ}
    (hY : ∀ v, (Y * commutatorProductLinearization x v).trace = 0) (j : Fin g) :
    Commute Y ((x j).1 : Matrix (Fin r) (Fin r) ℂ) ∧
      Commute Y ((x j).2 : Matrix (Fin r) (Fin r) ℂ) := by
  -- Testing against single slots gives two families of equations.
  have hfst (j : Fin g) : (conjAut (commutatorPrefix x j * (x j).1))⁻¹ Y =
      (conjAut (commutatorPrefix x j * (x j).1 * (x j).2))⁻¹ Y :=
    conjAut_inv_apply_eq_of_forall_trace fun M ↦ by
      rw [← commutatorProductLinearization_single_fst]
      exact hY _
  have hsnd (j : Fin g) : (conjAut (commutatorPrefix x j * (x j).1 * (x j).2))⁻¹ Y =
      (conjAut (commutatorPrefix x j * ⁅(x j).1, (x j).2⁆ * (x j).2))⁻¹ Y :=
    conjAut_inv_apply_eq_of_forall_trace fun M ↦ by
      rw [← commutatorPrefix_succ, ← commutatorProductLinearization_single_snd]
      exact hY _
  -- By induction along the prefix products, `Y` commutes with each of them.
  have hpre (j : ℕ) (hj : j ≤ g) :
      Commute Y (commutatorPrefix x j : Matrix (Fin r) (Fin r) ℂ) := by
    induction j with
    | zero => simp
    | succ j ih =>
      have hc := commute_of_conjAut_inv_apply_eq _ _ _ (ih (by omega)) (hfst ⟨j, hj⟩)
        (hsnd ⟨j, hj⟩)
      let S := Y.specialUnitaryCentralizer
      have hA : (x ⟨j, hj⟩).1 ∈ S := mem_specialUnitaryCentralizer_iff.mpr hc.1
      have hB : (x ⟨j, hj⟩).2 ∈ S := mem_specialUnitaryCentralizer_iff.mpr hc.2
      rw [commutatorPrefix_succ x ⟨j, hj⟩, ← mem_specialUnitaryCentralizer_iff]
      exact S.mul_mem (mem_specialUnitaryCentralizer_iff.mpr (ih (by omega)))
        (S.commutator_le_self (Subgroup.commutator_mem_commutator hA hB))
  exact commute_of_conjAut_inv_apply_eq _ _ _ (hpre j j.isLt.le) (hfst j) (hsnd j)

/-- A matrix commuting with every entry of `x` pairs to zero with every value of `L_x`: it is fixed
by every conjugation in the formula for `L_x`, and the four terms then cancel. -/
private theorem trace_mul_commutatorProductLinearization_eq_zero_of_commute
    (x : Fin g → specialUnitaryGroup (Fin r) ℂ × specialUnitaryGroup (Fin r) ℂ)
    {Y : Matrix (Fin r) (Fin r) ℂ}
    (hY : ∀ j, Commute Y ((x j).1 : Matrix (Fin r) (Fin r) ℂ) ∧
      Commute Y ((x j).2 : Matrix (Fin r) (Fin r) ℂ))
    (v : Fin g → Matrix (Fin r) (Fin r) ℂ × Matrix (Fin r) (Fin r) ℂ) :
    (Y * commutatorProductLinearization x v).trace = 0 := by
  -- Every conjugating element is a product of entries of `x` and their inverses, so it lies
  -- in the subgroup of elements commuting with `Y`, and its conjugation fixes `Y`.
  let S := Y.specialUnitaryCentralizer
  have hA (j : Fin g) : (x j).1 ∈ S := mem_specialUnitaryCentralizer_iff.mpr (hY j).1
  have hB (j : Fin g) : (x j).2 ∈ S := mem_specialUnitaryCentralizer_iff.mpr (hY j).2
  have hc (j : Fin g) : ⁅(x j).1, (x j).2⁆ ∈ S :=
    S.commutator_le_self (Subgroup.commutator_mem_commutator (hA j) (hB j))
  have hpre (j : ℕ) : commutatorPrefix x j ∈ S :=
    S.list_prod_mem fun c hc' ↦ by
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp (List.mem_of_mem_take hc')
      exact hc i
  have hfix {u : specialUnitaryGroup (Fin r) ℂ} (hu : u ∈ S) (M : Matrix (Fin r) (Fin r) ℂ) :
      (Y * ((u : Matrix (Fin r) (Fin r) ℂ) * M * star (u : Matrix (Fin r) (Fin r) ℂ))).trace =
        (Y * M).trace := by
    rw [trace_mul_conj_eq_trace_mul_conjAut_inv,
      (conjAut_inv_apply_eq_self_iff u Y).mpr (mem_specialUnitaryCentralizer_iff.mp hu),
      trace_mul_comm]
  rw [commutatorProductLinearization_apply, Matrix.mul_sum, trace_sum]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have ha := S.mul_mem (hpre j) (hA j)
  have hb := S.mul_mem ha (hB j)
  have hd := S.mul_mem (hpre (j + 1)) (hB j)
  rw [Matrix.mul_sub, Matrix.mul_add, Matrix.mul_sub, trace_sub, trace_add, trace_sub,
    hfix ha, hfix hb, hfix hb, hfix hd]
  ring

/-- **The annihilator of the linearized relation** (Goldman). A matrix `Y` pairs to zero, under
the trace pairing, with every value of `L_x` exactly when it commutes with every entry of `x`. -/
theorem forall_trace_mul_commutatorProductLinearization_eq_zero_iff
    (x : Fin g → specialUnitaryGroup (Fin r) ℂ × specialUnitaryGroup (Fin r) ℂ)
    (Y : Matrix (Fin r) (Fin r) ℂ) :
    (∀ v, (Y * commutatorProductLinearization x v).trace = 0) ↔
      ∀ j, Commute Y ((x j).1 : Matrix (Fin r) (Fin r) ℂ) ∧
        Commute Y ((x j).2 : Matrix (Fin r) (Fin r) ℂ) :=
  ⟨commute_of_forall_trace_mul_commutatorProductLinearization_eq_zero x,
    trace_mul_commutatorProductLinearization_eq_zero_of_commute x⟩

/-- Every value of the linearized relation is trace-free. -/
@[simp]
theorem trace_commutatorProductLinearization
    (x : Fin g → specialUnitaryGroup (Fin r) ℂ × specialUnitaryGroup (Fin r) ℂ)
    (v : Fin g → Matrix (Fin r) (Fin r) ℂ × Matrix (Fin r) (Fin r) ℂ) :
    (commutatorProductLinearization x v).trace = 0 := by
  simpa using (forall_trace_mul_commutatorProductLinearization_eq_zero_iff x 1).mpr
    (fun _ ↦ ⟨Commute.one_left _, Commute.one_left _⟩) v

/-- The linearized relation commutes with the conjugate transpose. -/
theorem commutatorProductLinearization_star
    (x : Fin g → specialUnitaryGroup (Fin r) ℂ × specialUnitaryGroup (Fin r) ℂ)
    (v : Fin g → Matrix (Fin r) (Fin r) ℂ × Matrix (Fin r) (Fin r) ℂ) :
    commutatorProductLinearization x (fun j ↦ (star (v j).1, star (v j).2)) =
      star (commutatorProductLinearization x v) := by
  simp only [commutatorProductLinearization_apply, star_sum, star_sub, star_add, star_mul,
    star_star, Matrix.mul_assoc]

/-- The linearized relation vanishes on scalar matrices. -/
private theorem commutatorProductLinearization_smul_one
    (x : Fin g → specialUnitaryGroup (Fin r) ℂ × specialUnitaryGroup (Fin r) ℂ)
    (a b : Fin g → ℂ) :
    commutatorProductLinearization x (fun j ↦ (a j • 1, b j • 1)) = 0 := by
  simp only [commutatorProductLinearization_apply, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_one]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  simp only [specialUnitaryGroup.mul_star_self]
  abel

/-- **The linearized relation is onto the trace-free matrices** at a tuple `x` whose trace-free
centralizer vanishes: if the only trace-free matrix commuting with every entry of `x` is `0`, the
image of `L_x` is the space of trace-free matrices, since its trace annihilator consists of the
matrices commuting with every entry of `x`. On the coprime twisted relation set this hypothesis is
`TauCeti.eq_zero_of_commute_relationSet_of_trace_eq_zero`. -/
theorem range_commutatorProductLinearization
    {x : Fin g → specialUnitaryGroup (Fin r) ℂ × specialUnitaryGroup (Fin r) ℂ}
    (hcent : ∀ Y : Matrix (Fin r) (Fin r) ℂ, (∀ j, Commute Y ((x j).1 : Matrix (Fin r) (Fin r) ℂ) ∧
      Commute Y ((x j).2 : Matrix (Fin r) (Fin r) ℂ)) → Y.trace = 0 → Y = 0) :
    LinearMap.range (commutatorProductLinearization x) =
      LinearMap.ker (traceLinearMap (Fin r) ℂ ℂ) := by
  refine le_antisymm (fun _ ⟨v, hv⟩ ↦ hv ▸ trace_commutatorProductLinearization x v) ?_
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · intro Z _
    exact (Subsingleton.elim Z 0) ▸ Submodule.zero_mem _
  have hr0 : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
  -- The image together with the scalars is everything.
  have htop : LinearMap.range (commutatorProductLinearization x) ⊔
      Submodule.span ℂ {(1 : Matrix (Fin r) (Fin r) ℂ)} = ⊤ := by
    by_contra hne
    obtain ⟨φ, hφ0, hφ⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr hne)
    obtain ⟨Y, rfl⟩ := ((traceBilinForm ℂ (Fin r)).toDual
      (traceBilinForm_nondegenerate ℂ (Fin r))).surjective φ
    have hY : ∀ v, (Y * commutatorProductLinearization x v).trace = 0 := fun v ↦ by
      simpa [LinearMap.BilinForm.toDual_def] using
        hφ (Submodule.mem_sup_left (LinearMap.mem_range_self _ v))
    have htr : Y.trace = 0 := by
      simpa [LinearMap.BilinForm.toDual_def] using
        hφ (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))
    obtain rfl := hcent Y ((forall_trace_mul_commutatorProductLinearization_eq_zero_iff x Y).mp hY)
      htr
    exact hφ0 (by ext; simp)
  intro Z hZ
  obtain ⟨w, hw, s, hs, rfl⟩ := Submodule.mem_sup.mp (htop ▸ Submodule.mem_top (x := Z))
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hs
  obtain ⟨v, rfl⟩ := hw
  have ha : (r : ℂ) * a = 0 := by
    simpa [mul_comm] using hZ
  obtain rfl : a = 0 := (mul_eq_zero.mp ha).resolve_left hr0
  simp

/-! ### The real form -/

/-- `L_x` maps tuples of trace-free skew-Hermitian matrices to trace-free skew-Hermitian
matrices. -/
private theorem commutatorProductLinearization_mem_specialUnitaryLieAlgebra
    (x : Fin g → specialUnitaryGroup (Fin r) ℂ × specialUnitaryGroup (Fin r) ℂ)
    (w : Fin g → specialUnitaryLieAlgebra (Fin r) × specialUnitaryLieAlgebra (Fin r)) :
    commutatorProductLinearization x (fun j ↦ (((w j).1 : Matrix (Fin r) (Fin r) ℂ),
      ((w j).2 : Matrix (Fin r) (Fin r) ℂ))) ∈ specialUnitaryLieAlgebra (Fin r) := by
  refine mem_specialUnitaryLieAlgebra_iff.mpr ⟨?_, trace_commutatorProductLinearization x _⟩
  rw [← star_eq_conjTranspose, ← commutatorProductLinearization_star, ← map_neg]
  congr 1
  funext j
  simp [star_eq_conjTranspose]

/-- **The linearized relation on `𝔰𝔲(r)`.** For a tuple `x = (A₁, B₁, …, A_g, B_g)` in `SU(r)`, the
real-linear map `𝔰𝔲(r)^{2g} → 𝔰𝔲(r)` induced by `TauCeti.commutatorProductLinearization x`. Read
through left translation, `(ξ, η) ↦ (Aⱼ ξⱼ, Bⱼ ηⱼ)`, its domain is the tangent space of
`SU(r)^{2g}` at `x`; its kernel is the space of first-order deformations of `x` preserving the
commutator product. -/
noncomputable def commutatorProductLinearizationSpecialUnitary
    (x : Fin g → specialUnitaryGroup (Fin r) ℂ × specialUnitaryGroup (Fin r) ℂ) :
    (Fin g → specialUnitaryLieAlgebra (Fin r) × specialUnitaryLieAlgebra (Fin r)) →ₗ[ℝ]
      specialUnitaryLieAlgebra (Fin r) where
  toFun w := ⟨_, commutatorProductLinearization_mem_specialUnitaryLieAlgebra x w⟩
  map_add' w w' := Subtype.ext <|
    (congrArg (commutatorProductLinearization x) (funext fun j ↦ by simp)).trans (map_add _ _ _)
  map_smul' c w := Subtype.ext <|
    (congrArg (commutatorProductLinearization x) (funext fun j ↦ by simp [Complex.coe_smul])).trans
      (map_smul _ (c : ℂ) _)

@[simp]
theorem coe_commutatorProductLinearizationSpecialUnitary_apply
    (x : Fin g → specialUnitaryGroup (Fin r) ℂ × specialUnitaryGroup (Fin r) ℂ)
    (w : Fin g → specialUnitaryLieAlgebra (Fin r) × specialUnitaryLieAlgebra (Fin r)) :
    (commutatorProductLinearizationSpecialUnitary x w : Matrix (Fin r) (Fin r) ℂ) =
      commutatorProductLinearization x
        (fun j ↦ (((w j).1 : Matrix (Fin r) (Fin r) ℂ), ((w j).2 : Matrix (Fin r) (Fin r) ℂ))) :=
  (rfl)

/-- `L_x` of the trace-free skew-Hermitian parts is the skew-Hermitian part of `L_x`: `L_x`
commutes with `M ↦ Mᴴ` and kills the scalar parts. -/
private theorem commutatorProductLinearization_suPart
    (x : Fin g → specialUnitaryGroup (Fin r) ℂ × specialUnitaryGroup (Fin r) ℂ)
    (v : Fin g → Matrix (Fin r) (Fin r) ℂ × Matrix (Fin r) (Fin r) ℂ) :
    commutatorProductLinearization x (fun j ↦ ((specialUnitaryPart (Fin r) (v j).1 :
      Matrix (Fin r) (Fin r) ℂ), (specialUnitaryPart (Fin r) (v j).2 : Matrix (Fin r) (Fin r) ℂ))) =
      skewAdjointPart ℝ (commutatorProductLinearization x v) := by
  have hdecomp : (fun j ↦ ((specialUnitaryPart (Fin r) (v j).1 : Matrix (Fin r) (Fin r) ℂ),
      (specialUnitaryPart (Fin r) (v j).2 : Matrix (Fin r) (Fin r) ℂ))) =
      (⅟2 : ℝ) • (v - fun j ↦ (star (v j).1, star (v j).2)) -
        fun j ↦ (((skewAdjointPart ℝ (v j).1 : Matrix (Fin r) (Fin r) ℂ).trace / r) • 1,
          ((skewAdjointPart ℝ (v j).2 : Matrix (Fin r) (Fin r) ℂ).trace / r) • 1) := by
    ext j : 1
    refine Prod.ext ?_ ?_ <;> simp [skewAdjointPart_apply_coe]
  rw [hdecomp, map_sub, commutatorProductLinearization_smul_one, sub_zero,
    LinearMap.map_smul_of_tower, map_sub, commutatorProductLinearization_star,
    skewAdjointPart_apply_coe]

/-- **The linearized relation is onto `𝔰𝔲(r)`** at a tuple `x` whose trace-free centralizer
vanishes: every trace-free skew-Hermitian matrix is a value of `L_x` on a tuple of trace-free
skew-Hermitian matrices. -/
theorem commutatorProductLinearizationSpecialUnitary_surjective
    {x : Fin g → specialUnitaryGroup (Fin r) ℂ × specialUnitaryGroup (Fin r) ℂ}
    (hcent : ∀ Y : Matrix (Fin r) (Fin r) ℂ, (∀ j, Commute Y ((x j).1 : Matrix (Fin r) (Fin r) ℂ) ∧
      Commute Y ((x j).2 : Matrix (Fin r) (Fin r) ℂ)) → Y.trace = 0 → Y = 0) :
    Function.Surjective (commutatorProductLinearizationSpecialUnitary x) := by
  intro Z
  obtain ⟨v, hv⟩ : (Z : Matrix (Fin r) (Fin r) ℂ) ∈
      LinearMap.range (commutatorProductLinearization x) := by
    rw [range_commutatorProductLinearization hcent]
    exact trace_coe_specialUnitaryLieAlgebra Z
  refine ⟨fun j ↦ (specialUnitaryPart (Fin r) (v j).1, specialUnitaryPart (Fin r) (v j).2),
    Subtype.ext ?_⟩
  rw [coe_commutatorProductLinearizationSpecialUnitary_apply]
  dsimp only
  rw [commutatorProductLinearization_suPart, hv]
  exact skewAdjoint.coe_skewAdjointPart_apply ℝ (star_coe_specialUnitaryLieAlgebra Z)

/-! ### The infinitesimal centralizer and the image of the linearization -/

/-- The **infinitesimal centralizer** of a tuple `x = (A₁, B₁, …, A_g, B_g)` in `SU(r)`: the
trace-free skew-Hermitian matrices commuting with every `Aⱼ` and `Bⱼ`. It is the subspace of
`𝔰𝔲(r)` fixed by conjugation by every entry of `x`, that is, the invariants `H⁰` of the adjoint
representation of the subgroup generated by the entries of `x`. -/
def infinitesimalCentralizer
    (x : Fin g → specialUnitaryGroup (Fin r) ℂ × specialUnitaryGroup (Fin r) ℂ) :
    Submodule ℝ (specialUnitaryLieAlgebra (Fin r)) where
  carrier := {Y | ∀ j, Commute (Y : Matrix (Fin r) (Fin r) ℂ) ((x j).1 : Matrix (Fin r) (Fin r) ℂ) ∧
    Commute (Y : Matrix (Fin r) (Fin r) ℂ) ((x j).2 : Matrix (Fin r) (Fin r) ℂ)}
  add_mem' hY hZ j := ⟨(hY j).1.add_left (hZ j).1, (hY j).2.add_left (hZ j).2⟩
  zero_mem' _ := ⟨Commute.zero_left _, Commute.zero_left _⟩
  smul_mem' c _ hY j := ⟨(hY j).1.smul_left c, (hY j).2.smul_left c⟩

@[simp]
theorem mem_infinitesimalCentralizer_iff
    {x : Fin g → specialUnitaryGroup (Fin r) ℂ × specialUnitaryGroup (Fin r) ℂ}
    {Y : specialUnitaryLieAlgebra (Fin r)} :
    Y ∈ infinitesimalCentralizer x ↔
      ∀ j, Commute (Y : Matrix (Fin r) (Fin r) ℂ) ((x j).1 : Matrix (Fin r) (Fin r) ℂ) ∧
        Commute (Y : Matrix (Fin r) (Fin r) ℂ) ((x j).2 : Matrix (Fin r) (Fin r) ℂ) :=
  Iff.rfl

/-- A complex matrix is its skew-Hermitian part plus `i` times the skew-Hermitian part of `-i M`. -/
private theorem skewAdjointPart_add_I_smul_skewAdjointPart (M : Matrix (Fin r) (Fin r) ℂ) :
    (skewAdjointPart ℝ M : Matrix (Fin r) (Fin r) ℂ) +
      Complex.I • (skewAdjointPart ℝ (-Complex.I • M) : Matrix (Fin r) (Fin r) ℂ) = M := by
  rw [skewAdjointPart_eq_I_smul_imaginaryPart, skewAdjointPart_eq_I_smul_imaginaryPart,
    imaginaryPart_smul]
  simpa [smul_smul, add_comm] using realPart_add_I_smul_imaginaryPart M

/-- A matrix pairing to zero with every value of the linearized relation on `𝔰𝔲(r)` pairs to zero
with every value of the complex linearized relation: every value of `L_x` is a value on
trace-free skew-Hermitian matrices plus `i` times another. -/
private theorem trace_mul_commutatorProductLinearization_eq_zero_of_forall_re
    (x : Fin g → specialUnitaryGroup (Fin r) ℂ × specialUnitaryGroup (Fin r) ℂ)
    {Y : specialUnitaryLieAlgebra (Fin r)}
    (hY : ∀ w, ((Y : Matrix (Fin r) (Fin r) ℂ) *
      commutatorProductLinearizationSpecialUnitary x w).trace.re = 0)
    (v : Fin g → Matrix (Fin r) (Fin r) ℂ × Matrix (Fin r) (Fin r) ℂ) :
    ((Y : Matrix (Fin r) (Fin r) ℂ) * commutatorProductLinearization x v).trace = 0 := by
  have hreal (w) : ((Y : Matrix (Fin r) (Fin r) ℂ) *
      commutatorProductLinearizationSpecialUnitary x w).trace = 0 := by
    have him := Matrix.im_trace_mul_eq_zero_of_conjTranspose_eq_neg
      (conjTranspose_coe_specialUnitaryLieAlgebra Y)
      (conjTranspose_coe_specialUnitaryLieAlgebra
        (commutatorProductLinearizationSpecialUnitary x w))
    exact Complex.ext (hY w) (by simpa using him)
  -- The value of `L_x` on `v` is `L_x (w₁) + i L_x (w₂)` for tuples `w₁`, `w₂` in `𝔰𝔲(r)`.
  have hsu (u : Fin g → Matrix (Fin r) (Fin r) ℂ × Matrix (Fin r) (Fin r) ℂ) :
      (skewAdjointPart ℝ (commutatorProductLinearization x u) : Matrix (Fin r) (Fin r) ℂ) =
        commutatorProductLinearizationSpecialUnitary x
          (fun j ↦ (specialUnitaryPart (Fin r) (u j).1, specialUnitaryPart (Fin r) (u j).2)) := by
    rw [coe_commutatorProductLinearizationSpecialUnitary_apply,
      commutatorProductLinearization_suPart]
  rw [← skewAdjointPart_add_I_smul_skewAdjointPart (commutatorProductLinearization x v),
    ← map_smul, hsu, hsu, Matrix.mul_add, Matrix.mul_smul, trace_add, trace_smul, hreal, hreal,
    smul_zero, add_zero]

/-- **The annihilator of the image of the linearized relation on `𝔰𝔲(r)`.** For the Killing form
of `𝔰𝔲(r)`, the orthogonal complement of the image of the linearized relation
`𝔰𝔲(r)^{2g} → 𝔰𝔲(r)` at any tuple `x` is the infinitesimal centralizer of `x`. -/
theorem orthogonal_range_commutatorProductLinearizationSpecialUnitary
    (x : Fin g → specialUnitaryGroup (Fin r) ℂ × specialUnitaryGroup (Fin r) ℂ) :
    (killingForm ℝ (specialUnitaryLieAlgebra (Fin r))).orthogonal
      (LinearMap.range (commutatorProductLinearizationSpecialUnitary x)) =
      infinitesimalCentralizer x := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · exact Subsingleton.elim _ _
  have hr2 : (2 * r : ℝ) ≠ 0 := by positivity
  ext Y
  simp only [LinearMap.BilinForm.mem_orthogonal_iff, LinearMap.mem_range, forall_exists_index,
    forall_apply_eq_imp_iff, killingForm_specialUnitaryLieAlgebra_apply,
    Fintype.card_fin, mul_eq_zero, hr2, false_or, trace_mul_comm _ (Y : Matrix (Fin r) (Fin r) ℂ),
    mem_infinitesimalCentralizer_iff]
  refine ⟨fun hY ↦ (forall_trace_mul_commutatorProductLinearization_eq_zero_iff x Y).mp
    (trace_mul_commutatorProductLinearization_eq_zero_of_forall_re x hY), fun hY w ↦ ?_⟩
  rw [coe_commutatorProductLinearizationSpecialUnitary_apply,
    (forall_trace_mul_commutatorProductLinearization_eq_zero_iff x Y).mpr hY, Complex.zero_re]

/-- **The image of the linearized relation on `𝔰𝔲(r)`.** At any tuple `x`, the image of the
linearized relation `𝔰𝔲(r)^{2g} → 𝔰𝔲(r)` is the orthogonal complement of the infinitesimal
centralizer of `x` for the Killing form of `𝔰𝔲(r)`. -/
theorem range_commutatorProductLinearizationSpecialUnitary
    (x : Fin g → specialUnitaryGroup (Fin r) ℂ × specialUnitaryGroup (Fin r) ℂ) :
    LinearMap.range (commutatorProductLinearizationSpecialUnitary x) =
      (killingForm ℝ (specialUnitaryLieAlgebra (Fin r))).orthogonal
        (infinitesimalCentralizer x) := by
  rw [← orthogonal_range_commutatorProductLinearizationSpecialUnitary,
    LinearMap.BilinForm.orthogonal_orthogonal
      (nondegenerate_killingForm_specialUnitaryLieAlgebra (Fin r))
      (LieModule.traceForm_isSymm ℝ _ _).isRefl]

/-- **The rank of the linearized relation.** At any tuple `x`, the image of the linearized relation
`𝔰𝔲(r)^{2g} → 𝔰𝔲(r)` and the infinitesimal centralizer of `x` have complementary dimensions in
`𝔰𝔲(r)`. -/
theorem finrank_range_commutatorProductLinearizationSpecialUnitary_add
    (x : Fin g → specialUnitaryGroup (Fin r) ℂ × specialUnitaryGroup (Fin r) ℂ) :
    finrank ℝ (LinearMap.range (commutatorProductLinearizationSpecialUnitary x)) +
      finrank ℝ (infinitesimalCentralizer x) = r * r - 1 := by
  rw [← orthogonal_range_commutatorProductLinearizationSpecialUnitary,
    LinearMap.BilinForm.finrank_orthogonal
      (nondegenerate_killingForm_specialUnitaryLieAlgebra (Fin r)),
    finrank_specialUnitaryLieAlgebra, Fintype.card_fin]
  have := Submodule.finrank_le (LinearMap.range (commutatorProductLinearizationSpecialUnitary x))
  rw [finrank_specialUnitaryLieAlgebra, Fintype.card_fin] at this
  omega

/-- **Dimension of the first-order deformations at any tuple.** At every tuple `x` in `SU(r)`,
reducible or not, the kernel of the linearized relation on `𝔰𝔲(r)^{2g}` has real dimension
`(2g - 1)(r² - 1) + dim 𝔷(x)`, where `𝔷(x)` is the infinitesimal centralizer of `x`. Stated here
without subtraction, so that it also holds for `g = 0`; see
`TauCeti.finrank_ker_commutatorProductLinearizationSpecialUnitary_eq_add` for `g ≠ 0`. -/
theorem finrank_ker_commutatorProductLinearizationSpecialUnitary_add
    (x : Fin g → specialUnitaryGroup (Fin r) ℂ × specialUnitaryGroup (Fin r) ℂ) :
    finrank ℝ (LinearMap.ker (commutatorProductLinearizationSpecialUnitary x)) + (r * r - 1) =
      2 * g * (r * r - 1) + finrank ℝ (infinitesimalCentralizer x) := by
  have h := LinearMap.finrank_range_add_finrank_ker (commutatorProductLinearizationSpecialUnitary x)
  have hz := finrank_range_commutatorProductLinearizationSpecialUnitary_add x
  simp only [Module.finrank_pi_fintype, Module.finrank_prod, finrank_specialUnitaryLieAlgebra,
    Fintype.card_fin, Finset.sum_const, Finset.card_univ, smul_eq_mul] at h
  have h2 : g * (r * r - 1 + (r * r - 1)) = 2 * g * (r * r - 1) := by ring
  omega

/-- **Dimension of the first-order deformations at any tuple**, for positive genus: the kernel of
the linearized relation on `𝔰𝔲(r)^{2g}` at a tuple `x` has real dimension
`(2g - 1)(r² - 1) + dim 𝔷(x)`. This is Goldman's dimension `(2g - 1) dim G + dim 𝔷(x)` of the
Zariski tangent space of the representation variety, for `G = SU(r)`. -/
theorem finrank_ker_commutatorProductLinearizationSpecialUnitary_eq_add (hg : g ≠ 0)
    (x : Fin g → specialUnitaryGroup (Fin r) ℂ × specialUnitaryGroup (Fin r) ℂ) :
    finrank ℝ (LinearMap.ker (commutatorProductLinearizationSpecialUnitary x)) =
      (2 * g - 1) * (r * r - 1) + finrank ℝ (infinitesimalCentralizer x) := by
  have h := finrank_ker_commutatorProductLinearizationSpecialUnitary_add x
  have hle : r * r - 1 ≤ 2 * g * (r * r - 1) :=
    Nat.le_mul_of_pos_left _ (by omega)
  rw [Nat.sub_mul, one_mul]
  omega

/-- **Dimension of the linearized relation set.** At a tuple `x` whose trace-free centralizer
vanishes, for instance a point of the coprime twisted relation set
(`TauCeti.eq_zero_of_commute_relationSet_of_trace_eq_zero`), the kernel of the linearized relation
on `𝔰𝔲(r)^{2g}` has real dimension `(2g - 1)(r² - 1)`. This is the case of a vanishing
infinitesimal centralizer in `TauCeti.finrank_ker_commutatorProductLinearizationSpecialUnitary_add`.
-/
theorem finrank_ker_commutatorProductLinearizationSpecialUnitary
    {x : Fin g → specialUnitaryGroup (Fin r) ℂ × specialUnitaryGroup (Fin r) ℂ}
    (hcent : ∀ Y : Matrix (Fin r) (Fin r) ℂ, (∀ j, Commute Y ((x j).1 : Matrix (Fin r) (Fin r) ℂ) ∧
      Commute Y ((x j).2 : Matrix (Fin r) (Fin r) ℂ)) → Y.trace = 0 → Y = 0) :
    finrank ℝ (LinearMap.ker (commutatorProductLinearizationSpecialUnitary x)) =
      (2 * g - 1) * (r * r - 1) := by
  have hz : infinitesimalCentralizer x = ⊥ := (Submodule.eq_bot_iff _).mpr fun Y hY ↦
    Subtype.ext (hcent Y hY (trace_coe_specialUnitaryLieAlgebra Y))
  have h := finrank_ker_commutatorProductLinearizationSpecialUnitary_add x
  rw [hz, finrank_bot] at h
  rw [Nat.sub_mul, one_mul]
  omega

/-! ### Infinitesimal conjugation -/

/-- **Infinitesimal conjugation** at a tuple `x = (A₁, B₁, …, A_g, B_g)` in `SU(r)`: the
real-linear map `𝔰𝔲(r) → 𝔰𝔲(r)^{2g}`,

`X ↦ (Aⱼ⁻¹ X Aⱼ - X, Bⱼ⁻¹ X Bⱼ - X)ⱼ`.

Conjugating `x` by `exp(t X)` moves `Aⱼ` to `Aⱼ (1 + t (Aⱼ⁻¹ X Aⱼ - X))` to first order, so this
is the first-order effect of simultaneous conjugation, read in the left-translation coordinates of
`TauCeti.commutatorProductLinearizationSpecialUnitary`. Its values are the coboundaries of the
deformation theory of `x`. -/
noncomputable def infinitesimalConjugation
    (x : Fin g → specialUnitaryGroup (Fin r) ℂ × specialUnitaryGroup (Fin r) ℂ) :
    specialUnitaryLieAlgebra (Fin r) →ₗ[ℝ]
      (Fin g → specialUnitaryLieAlgebra (Fin r) × specialUnitaryLieAlgebra (Fin r)) :=
  LinearMap.pi fun j ↦
    ((specialUnitaryAdjoint (Submonoid.inclusion specialUnitaryGroup_le_unitaryGroup
        (x j).1⁻¹)).toLinearMap - LinearMap.id).prod
      ((specialUnitaryAdjoint (Submonoid.inclusion specialUnitaryGroup_le_unitaryGroup
        (x j).2⁻¹)).toLinearMap - LinearMap.id)

@[simp]
theorem coe_infinitesimalConjugation_apply_fst
    (x : Fin g → specialUnitaryGroup (Fin r) ℂ × specialUnitaryGroup (Fin r) ℂ)
    (X : specialUnitaryLieAlgebra (Fin r)) (j : Fin g) :
    ((infinitesimalConjugation x X j).1 : Matrix (Fin r) (Fin r) ℂ) =
      star ((x j).1 : Matrix (Fin r) (Fin r) ℂ) * X * (x j).1 - X := by
  simp [infinitesimalConjugation, ← star_eq_inv]

@[simp]
theorem coe_infinitesimalConjugation_apply_snd
    (x : Fin g → specialUnitaryGroup (Fin r) ℂ × specialUnitaryGroup (Fin r) ℂ)
    (X : specialUnitaryLieAlgebra (Fin r)) (j : Fin g) :
    ((infinitesimalConjugation x X j).2 : Matrix (Fin r) (Fin r) ℂ) =
      star ((x j).2 : Matrix (Fin r) (Fin r) ℂ) * X * (x j).2 - X := by
  simp [infinitesimalConjugation, ← star_eq_inv]

/-- The kernel of infinitesimal conjugation at `x` is the infinitesimal centralizer of `x`. -/
theorem ker_infinitesimalConjugation
    (x : Fin g → specialUnitaryGroup (Fin r) ℂ × specialUnitaryGroup (Fin r) ℂ) :
    LinearMap.ker (infinitesimalConjugation x) = infinitesimalCentralizer x := by
  ext X
  simp only [LinearMap.mem_ker, mem_infinitesimalCentralizer_iff, funext_iff, Pi.zero_apply,
    Prod.ext_iff, Prod.fst_zero, Prod.snd_zero, ← Subtype.coe_inj,
    coe_infinitesimalConjugation_apply_fst, coe_infinitesimalConjugation_apply_snd,
    ZeroMemClass.coe_zero, sub_eq_zero, ← conjAut_inv_apply, conjAut_inv_apply_eq_self_iff]

/-- Conjugation by an element of `SU(r)` as the automorphism `conjAut`. -/
private theorem conjAut_apply (u : specialUnitaryGroup (Fin r) ℂ) (M : Matrix (Fin r) (Fin r) ℂ) :
    conjAut u M = (u : Matrix (Fin r) (Fin r) ℂ) * M * star (u : Matrix (Fin r) (Fin r) ℂ) := by
  rw [conjAut, MonoidHom.comp_apply, Unitary.conjStarAlgAut_apply, Submonoid.coe_inclusion]

/-- One summand of `L_x` on an infinitesimal conjugation: with `p` the prefix product before the
pair `(A, B)`, it is `Ad_p X - Ad_{p ⁅A, B⁆} X`. -/
private theorem linearization_summand_conj (p A B : specialUnitaryGroup (Fin r) ℂ)
    (X : Matrix (Fin r) (Fin r) ℂ) :
    conjAut (p * A) (star (A : Matrix (Fin r) (Fin r) ℂ) * X * A - X) -
        conjAut (p * A * B) (star (A : Matrix (Fin r) (Fin r) ℂ) * X * A - X) +
        conjAut (p * A * B) (star (B : Matrix (Fin r) (Fin r) ℂ) * X * B - X) -
        conjAut (p * ⁅A, B⁆ * B) (star (B : Matrix (Fin r) (Fin r) ℂ) * X * B - X) =
      conjAut p X - conjAut (p * ⁅A, B⁆) X := by
  have hinv (u : specialUnitaryGroup (Fin r) ℂ) :
      star (u : Matrix (Fin r) (Fin r) ℂ) * X * u = conjAut u⁻¹ X := by
    rw [map_inv, conjAut_inv_apply]
  simp only [hinv, map_sub, ← StarAlgEquiv.mul_apply, ← map_mul]
  have h₁ : p * A * A⁻¹ = p := by group
  have h₂ : p * A * B * B⁻¹ = p * A := by group
  have h₃ : p * ⁅A, B⁆ * B * B⁻¹ = p * ⁅A, B⁆ := by group
  have h₄ : p * ⁅A, B⁆ * B = p * A * B * A⁻¹ := by rw [commutatorElement_def]; group
  rw [h₁, h₂, h₃, h₄]
  abel

/-- **The linearized relation on infinitesimal conjugations.** Infinitesimal conjugation of a tuple
`x` with commutator product `P` by `X` moves `P` to first order by `X - P X P⁻¹`:
`L_x (δ X) = X - P X P⁻¹`. -/
theorem coe_commutatorProductLinearizationSpecialUnitary_infinitesimalConjugation
    (x : Fin g → specialUnitaryGroup (Fin r) ℂ × specialUnitaryGroup (Fin r) ℂ)
    (X : specialUnitaryLieAlgebra (Fin r)) :
    (commutatorProductLinearizationSpecialUnitary x (infinitesimalConjugation x X) :
        Matrix (Fin r) (Fin r) ℂ) =
      X - (commutatorProduct r g x : Matrix (Fin r) (Fin r) ℂ) * X *
        star (commutatorProduct r g x : Matrix (Fin r) (Fin r) ℂ) := by
  rw [coe_commutatorProductLinearizationSpecialUnitary_apply, commutatorProductLinearization_apply]
  simp only [coe_infinitesimalConjugation_apply_fst, coe_infinitesimalConjugation_apply_snd,
    ← conjAut_apply]
  -- Each summand is a difference of conjugations by consecutive prefix products, so the sum
  -- telescopes from `p₀ = 1` to `p_g = P`.
  have hsum (j : Fin g) :
      conjAut (commutatorPrefix x j * (x j).1)
          (star ((x j).1 : Matrix (Fin r) (Fin r) ℂ) * X * (x j).1 - X) -
        conjAut (commutatorPrefix x j * (x j).1 * (x j).2)
          (star ((x j).1 : Matrix (Fin r) (Fin r) ℂ) * X * (x j).1 - X) +
        conjAut (commutatorPrefix x j * (x j).1 * (x j).2)
          (star ((x j).2 : Matrix (Fin r) (Fin r) ℂ) * X * (x j).2 - X) -
        conjAut (commutatorPrefix x (j + 1) * (x j).2)
          (star ((x j).2 : Matrix (Fin r) (Fin r) ℂ) * X * (x j).2 - X) =
      conjAut (commutatorPrefix x j) (X : Matrix (Fin r) (Fin r) ℂ) -
        conjAut (commutatorPrefix x (j + 1)) X := by
    rw [commutatorPrefix_succ]
    exact linearization_summand_conj _ _ _ _
  rw [Finset.sum_congr rfl fun j _ ↦ hsum j,
    Fin.sum_univ_eq_sum_range (fun n ↦ conjAut (commutatorPrefix x n) (X : Matrix _ _ ℂ) -
      conjAut (commutatorPrefix x (n + 1)) X), Finset.sum_range_sub', commutatorPrefix_zero,
    commutatorPrefix_of_le x le_rfl, map_one, StarAlgEquiv.one_apply, conjAut_apply]

/-- On a twisted relation set, where the commutator product is a scalar matrix, every infinitesimal
conjugation is a first-order deformation: the coboundaries are cocycles. -/
theorem range_infinitesimalConjugation_le_ker_commutatorProductLinearizationSpecialUnitary {ζ : ℂ}
    {x : Fin g → specialUnitaryGroup (Fin r) ℂ × specialUnitaryGroup (Fin r) ℂ}
    (hx : x ∈ relationSet r ζ g) :
    LinearMap.range (infinitesimalConjugation x) ≤
      LinearMap.ker (commutatorProductLinearizationSpecialUnitary x) := by
  rintro _ ⟨X, rfl⟩
  have hP : Commute (commutatorProduct r g x : Matrix (Fin r) (Fin r) ℂ) X := by
    rw [mem_relationSet.mp hx]
    exact (Commute.one_left _).smul_left ζ
  rw [LinearMap.mem_ker, ← Subtype.coe_inj,
    coe_commutatorProductLinearizationSpecialUnitary_infinitesimalConjugation, hP.eq,
    Matrix.mul_assoc, specialUnitaryGroup.mul_star_self, Matrix.mul_one, sub_self,
    ZeroMemClass.coe_zero]

/-- **Dimension of the deformations modulo conjugation, at any point of a relation set.** For `x`
in a twisted relation set, the first-order deformations of `x` modulo infinitesimal conjugations,
`ker L_x ⧸ range δ_x`, have real dimension `(2g - 2)(r² - 1) + 2 dim 𝔷(x)`. Stated here without
subtraction, so that it also holds for `g = 0`; see
`TauCeti.finrank_quotient_range_infinitesimalConjugation_eq_add` for `g ≠ 0`. -/
theorem finrank_quotient_range_infinitesimalConjugation_add {ζ : ℂ}
    {x : Fin g → specialUnitaryGroup (Fin r) ℂ × specialUnitaryGroup (Fin r) ℂ}
    (hx : x ∈ relationSet r ζ g) :
    finrank ℝ (LinearMap.ker (commutatorProductLinearizationSpecialUnitary x) ⧸
        (LinearMap.range (infinitesimalConjugation x)).comap
          (LinearMap.ker (commutatorProductLinearizationSpecialUnitary x)).subtype) +
        2 * (r * r - 1) =
      2 * g * (r * r - 1) + 2 * finrank ℝ (infinitesimalCentralizer x) := by
  have hq := Submodule.finrank_quotient_add_finrank
    ((LinearMap.range (infinitesimalConjugation x)).comap
      (LinearMap.ker (commutatorProductLinearizationSpecialUnitary x)).subtype)
  have hle := range_infinitesimalConjugation_le_ker_commutatorProductLinearizationSpecialUnitary hx
  rw [(Submodule.comapSubtypeEquivOfLe hle).finrank_eq] at hq
  have hδ := LinearMap.finrank_range_add_finrank_ker (infinitesimalConjugation x)
  rw [ker_infinitesimalConjugation, finrank_specialUnitaryLieAlgebra, Fintype.card_fin] at hδ
  have hk := finrank_ker_commutatorProductLinearizationSpecialUnitary_add x
  omega

/-- **Dimension of the deformations modulo conjugation**, for positive genus: for `x` in a twisted
relation set, `ker L_x ⧸ range δ_x` has real dimension `(2g - 2)(r² - 1) + 2 dim 𝔷(x)`. For the
untwisted relation set `ζ = 1` this is the Euler characteristic count
`dim H¹ = (2g - 2) dim G + 2 dim H⁰` of the group cohomology of the surface group with
coefficients in `𝔰𝔲(r)` twisted by `Ad x`, for `G = SU(r)`. -/
theorem finrank_quotient_range_infinitesimalConjugation_eq_add (hg : g ≠ 0) {ζ : ℂ}
    {x : Fin g → specialUnitaryGroup (Fin r) ℂ × specialUnitaryGroup (Fin r) ℂ}
    (hx : x ∈ relationSet r ζ g) :
    finrank ℝ (LinearMap.ker (commutatorProductLinearizationSpecialUnitary x) ⧸
        (LinearMap.range (infinitesimalConjugation x)).comap
          (LinearMap.ker (commutatorProductLinearizationSpecialUnitary x)).subtype) =
      (2 * g - 2) * (r * r - 1) + 2 * finrank ℝ (infinitesimalCentralizer x) := by
  have h := finrank_quotient_range_infinitesimalConjugation_add hx
  have hle : 2 * (r * r - 1) ≤ 2 * g * (r * r - 1) :=
    Nat.mul_le_mul_right _ (by omega)
  rw [Nat.sub_mul]
  omega

end TauCeti

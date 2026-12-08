/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.CartanInvolution.Matrix
public import TauCeti.Algebra.Lie.Unitary.Special
public import TauCeti.RepresentationTheory.SurfaceGroup.SpecialUnitary
import Mathlib.Algebra.Star.UnitaryStarAlgAut
import TauCeti.Algebra.Lie.GeneralLinear.TraceForm
import TauCeti.Algebra.Star.Basic
import TauCeti.GroupTheory.Commutator
import TauCeti.LinearAlgebra.Matrix.SpecialUnitaryGroup.Basic
import TauCeti.LinearAlgebra.Matrix.SpecialUnitaryGroup.Center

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
(`TauCeti.commutatorProductLinearizationSpecialUnitary_surjective`).

At an arbitrary tuple the annihilator statement holds on the real forms too: an element `Y` of
`𝔰𝔲(r)` is orthogonal, for the invariant inner product `⟪X, Y⟫ = Re tr(X Yᴴ)`, to every value of
the restricted map exactly when it commutes with every `Aⱼ` and `Bⱼ`
(`TauCeti.forall_reTraceForm_commutatorProductLinearizationSpecialUnitary_eq_zero_iff`). The
resulting dimension of the kernel, `(2g - 1)(r² - 1)` at a point with trivial trace-free
infinitesimal stabilizer, is computed in
`TauCeti.RepresentationTheory.SurfaceGroup.SpecialUnitary.Deformation`.

## Main definitions

* `TauCeti.commutatorPrefix`: the ordered product of the first `j` commutators of a tuple.
* `TauCeti.commutatorProductLinearization`: the right-trivialized linearization `L_x` of the
  commutator product, a complex-linear map `(Mₙ(ℂ) × Mₙ(ℂ))^g → Mₙ(ℂ)`.
* `TauCeti.commutatorProductLinearizationSpecialUnitary`: its restriction `𝔰𝔲(r)^{2g} → 𝔰𝔲(r)`.

## Main results

* `TauCeti.forall_trace_mul_commutatorProductLinearization_eq_zero_iff`: the trace annihilator of
  the image of `L_x` is the commutant of the entries of `x`.
* `TauCeti.range_commutatorProductLinearization`: when the trace-free centralizer of `x` vanishes,
  the image of `L_x` is the space of trace-free matrices.
* `TauCeti.commutatorProductLinearizationSpecialUnitary_surjective`: there, the linearized
  relation on `𝔰𝔲(r)^{2g}` is onto `𝔰𝔲(r)`.
* `TauCeti.forall_reTraceForm_commutatorProductLinearizationSpecialUnitary_eq_zero_iff`: the
  orthogonal complement in `𝔰𝔲(r)` of the image of the linearized relation on `𝔰𝔲(r)^{2g}` is the
  trace-free commutant of the entries of `x`.
* `TauCeti.commutatorProductLinearization_center_mul`: multiplying the entries of `x` by central
  elements of `SU(r)` does not change `L_x`.

## References

* W. M. Goldman, *The symplectic nature of fundamental groups of surfaces*, Advances in
  Mathematics 54 (1984), 200–225, §3 (Proposition 3.7 and its proof).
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

/-- **The annihilator of the linearized relation on `𝔰𝔲(r)`.** An element `Y` of `𝔰𝔲(r)` is
orthogonal, for the invariant inner product `⟪X, Y⟫ = Re tr(X Yᴴ)`, to every value of the
linearized relation on `𝔰𝔲(r)^{2g}` exactly when it commutes with every entry of `x`. This is the
real form of `TauCeti.forall_trace_mul_commutatorProductLinearization_eq_zero_iff`. -/
theorem forall_reTraceForm_commutatorProductLinearizationSpecialUnitary_eq_zero_iff
    (x : Fin g → specialUnitaryGroup (Fin r) ℂ × specialUnitaryGroup (Fin r) ℂ)
    (Y : specialUnitaryLieAlgebra (Fin r)) :
    (∀ w, (specialUnitaryLieAlgebra (Fin r)).reTraceForm
        (commutatorProductLinearizationSpecialUnitary x w) Y = 0) ↔
      ∀ j, Commute (Y : Matrix (Fin r) (Fin r) ℂ) ((x j).1 : Matrix (Fin r) (Fin r) ℂ) ∧
        Commute (Y : Matrix (Fin r) (Fin r) ℂ) ((x j).2 : Matrix (Fin r) (Fin r) ℂ) := by
  rw [← forall_trace_mul_commutatorProductLinearization_eq_zero_iff]
  -- On the value `L (su v)` the inner product with `Y` is `-Re tr (Y L v)`.
  have hsu (v : Fin g → Matrix (Fin r) (Fin r) ℂ × Matrix (Fin r) (Fin r) ℂ) :
      (specialUnitaryLieAlgebra (Fin r)).reTraceForm (commutatorProductLinearizationSpecialUnitary x
        fun j ↦ (specialUnitaryPart (Fin r) (v j).1, specialUnitaryPart (Fin r) (v j).2)) Y =
        -((Y : Matrix (Fin r) (Fin r) ℂ) * commutatorProductLinearization x v).trace.re := by
    rw [LieSubalgebra.reTraceForm_apply, coe_commutatorProductLinearizationSpecialUnitary_apply,
      commutatorProductLinearization_suPart, reTraceForm_skewAdjointPart_of_conjTranspose_eq_neg
        (conjTranspose_coe_specialUnitaryLieAlgebra Y), RCLike.re_to_complex]
  refine ⟨fun h v ↦ ?_, fun h w ↦ ?_⟩
  · -- Testing against `su v` and `su (i v)` kills the real and imaginary parts of `tr (Y L v)`.
    have hre := hsu v
    have him := hsu (Complex.I • v)
    rw [h, eq_comm, neg_eq_zero] at hre him
    exact Complex.ext hre (by simpa using him)
  · simp [conjTranspose_coe_specialUnitaryLieAlgebra,
      trace_mul_comm _ (Y : Matrix (Fin r) (Fin r) ℂ), h]

/-- Appending holonomies does not change a prefix contained in the original tuple. -/
theorem commutatorPrefix_snoc
    (x : Fin g → specialUnitaryGroup (Fin r) ℂ × specialUnitaryGroup (Fin r) ℂ)
    (a : specialUnitaryGroup (Fin r) ℂ × specialUnitaryGroup (Fin r) ℂ)
    {i : ℕ} (hi : i ≤ g) :
    commutatorPrefix (Fin.snoc x a) i = commutatorPrefix x i := by
  induction i with
  | zero => simp
  | succ i ih =>
    have hi' : i < g := by omega
    calc
      _ = commutatorPrefix (Fin.snoc x a) i * ⁅(x ⟨i, hi'⟩).1, (x ⟨i, hi'⟩).2⁆ := by
        simpa only [Fin.val_castSucc, Fin.snoc_castSucc] using
          commutatorPrefix_succ (Fin.snoc x a) (Fin.castSucc ⟨i, hi'⟩)
      _ = _ := by
        rw [ih (by omega)]
        exact (commutatorPrefix_succ x ⟨i, hi'⟩).symm

/-- A variation extending across a one-handle has the same linearized relation as its incoming
restriction: the new pair `(C, 1)` is varied only in its first entry. -/
@[simp]
theorem commutatorProductLinearizationSpecialUnitary_snoc_one
    (x : Fin g → specialUnitaryGroup (Fin r) ℂ × specialUnitaryGroup (Fin r) ℂ)
    (C : specialUnitaryGroup (Fin r) ℂ)
    (w : Fin g → specialUnitaryLieAlgebra (Fin r) × specialUnitaryLieAlgebra (Fin r))
    (v : specialUnitaryLieAlgebra (Fin r)) :
    commutatorProductLinearizationSpecialUnitary (Fin.snoc x (C, 1)) (Fin.snoc w (v, 0)) =
      commutatorProductLinearizationSpecialUnitary x w := by
  apply Subtype.ext
  simp only [coe_commutatorProductLinearizationSpecialUnitary_apply,
    commutatorProductLinearization_apply]
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.snoc_last, ZeroMemClass.coe_zero, mul_one,
    Matrix.mul_zero, Matrix.zero_mul, sub_self, add_zero]
  apply Finset.sum_congr rfl
  intro j _
  simp [commutatorPrefix_snoc x (C, 1) (Nat.le_of_lt j.isLt),
    commutatorPrefix_snoc x (C, 1) (Nat.succ_le_of_lt j.isLt)]

/-! ### Central twists -/

/-- Multiplying the entries of a tuple by central elements of `SU(r)` does not change the prefix
products of its commutators. -/
@[simp]
theorem commutatorPrefix_center_mul
    (ε : Fin g → Subgroup.center (specialUnitaryGroup (Fin r) ℂ) ×
      Subgroup.center (specialUnitaryGroup (Fin r) ℂ))
    (x : Fin g → specialUnitaryGroup (Fin r) ℂ × specialUnitaryGroup (Fin r) ℂ) (j : ℕ) :
    commutatorPrefix (fun i ↦ ((ε i).1.val * (x i).1, (ε i).2.val * (x i).2)) j =
      commutatorPrefix x j := by
  have hcomm (i : Fin g) :
      ⁅(ε i).1.val * (x i).1, (ε i).2.val * (x i).2⁆ = ⁅(x i).1, (x i).2⁆ := by
    rw [(Subgroup.mem_center_iff.mp (ε i).1.property (x i).1).symm,
      (Subgroup.mem_center_iff.mp (ε i).2.property (x i).2).symm]
    exact commutatorElement_mul_mul_of_mem_center (ε i).1.property (ε i).2.property
  simp [commutatorPrefix_def, hcomm]

/-- **Central twists do not change the linearized relation.** Multiplying the entries of a tuple
by central elements of `SU(r)` leaves `L_x` unchanged: every term of `L_x` is a conjugation by a
product of entries and prefixes, which changes by a central factor, and conjugation by a central
element, a scalar of modulus one, is trivial. -/
@[simp]
theorem commutatorProductLinearization_center_mul
    (ε : Fin g → Subgroup.center (specialUnitaryGroup (Fin r) ℂ) ×
      Subgroup.center (specialUnitaryGroup (Fin r) ℂ))
    (x : Fin g → specialUnitaryGroup (Fin r) ℂ × specialUnitaryGroup (Fin r) ℂ) :
    commutatorProductLinearization (fun j ↦ ((ε j).1.val * (x j).1, (ε j).2.val * (x j).2)) =
      commutatorProductLinearization x := by
  -- Conjugation of matrices by `z c` with `z` central is conjugation by `c`.
  have hconj {z : specialUnitaryGroup (Fin r) ℂ}
      (hz : z ∈ Subgroup.center (specialUnitaryGroup (Fin r) ℂ))
      (c : specialUnitaryGroup (Fin r) ℂ) (M : Matrix (Fin r) (Fin r) ℂ) :
      ((z * c : specialUnitaryGroup (Fin r) ℂ) : Matrix (Fin r) (Fin r) ℂ) * M *
          star ((z * c : specialUnitaryGroup (Fin r) ℂ) : Matrix (Fin r) (Fin r) ℂ) =
        (c : Matrix (Fin r) (Fin r) ℂ) * M * star (c : Matrix (Fin r) (Fin r) ℂ) := by
    obtain ⟨ω, -, hω⟩ := specialUnitaryGroup.mem_center_iff.mp hz
    have hcomm (N : Matrix (Fin r) (Fin r) ℂ) :
        (z : Matrix (Fin r) (Fin r) ℂ) * N = N * (z : Matrix (Fin r) (Fin r) ℂ) := by
      rw [← hω]
      exact (scalar_commute ω (fun _ ↦ Commute.all _ _) N).eq
    calc _ = (z : Matrix (Fin r) (Fin r) ℂ) *
            ((c : Matrix (Fin r) (Fin r) ℂ) * M * star (c : Matrix (Fin r) (Fin r) ℂ)) *
            star (z : Matrix (Fin r) (Fin r) ℂ) := by
          rw [Submonoid.coe_mul, star_mul]
          simp only [Matrix.mul_assoc]
      _ = _ := by
          rw [hcomm, Matrix.mul_assoc, specialUnitaryGroup.mul_star_self, Matrix.mul_one]
  have hmul {z : specialUnitaryGroup (Fin r) ℂ}
      (hz : z ∈ Subgroup.center (specialUnitaryGroup (Fin r) ℂ))
      (p a : specialUnitaryGroup (Fin r) ℂ) : p * (z * a) = z * (p * a) := by
    rw [← mul_assoc, Subgroup.mem_center_iff.mp hz p, mul_assoc]
  refine LinearMap.ext fun v ↦ ?_
  rw [commutatorProductLinearization_apply, commutatorProductLinearization_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have h₁ := (ε j).1.property
  have h₂ := (ε j).2.property
  have e : (ε j).1.val * (commutatorPrefix x j * (x j).1) * ((ε j).2.val * (x j).2) =
      (ε j).2.val * ((ε j).1.val * (commutatorPrefix x j * (x j).1 * (x j).2)) := by
    rw [hmul h₂, mul_assoc]
  simp only [commutatorPrefix_center_mul]
  rw [hmul h₁, e, hmul h₂]
  simp only [hconj h₁, hconj h₂]

/-- Central twists do not change the linearized relation on `𝔰𝔲(r)^{2g}`. -/
@[simp]
theorem commutatorProductLinearizationSpecialUnitary_center_mul
    (ε : Fin g → Subgroup.center (specialUnitaryGroup (Fin r) ℂ) ×
      Subgroup.center (specialUnitaryGroup (Fin r) ℂ))
    (x : Fin g → specialUnitaryGroup (Fin r) ℂ × specialUnitaryGroup (Fin r) ℂ) :
    commutatorProductLinearizationSpecialUnitary
        (fun j ↦ ((ε j).1.val * (x j).1, (ε j).2.val * (x j).2)) =
      commutatorProductLinearizationSpecialUnitary x :=
  LinearMap.ext fun w ↦ Subtype.ext <| by
    simp only [coe_commutatorProductLinearizationSpecialUnitary_apply,
      commutatorProductLinearization_center_mul]

end TauCeti

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Monotone.Monovary
public import TauCeti.Algebra.Order.BigOperators.Majorization
public import TauCeti.RingTheory.AffineGrassmannian.Lattice.Cartan
public import TauCeti.RingTheory.AffineGrassmannian.Lattice.QuotientType
public import TauCeti.Algebra.Module.Lattice.ElementaryDivisors.Chain
import Mathlib.Algebra.Order.Monovary
import TauCeti.Algebra.Algebra.IsUnit
import TauCeti.Algebra.BigOperators.ZPow
import TauCeti.Algebra.Group.Pi.Lemmas
import TauCeti.Algebra.Module.DiscreteValuationRing.ElementaryDivisors
import TauCeti.Algebra.Module.Submodule.Quotient.Basic
import TauCeti.Algebra.Order.BigOperators.Majorization.RobinHood
import TauCeti.Algebra.Order.BigOperators.Majorization.SubsetSum
import TauCeti.Algebra.Order.BigOperators.Majorization.TwoValued
import TauCeti.Data.Fin.PartialProd
import TauCeti.Data.Fintype.Fiber.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Cartan.Composition
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Normalizer
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.DoubleCoset
import TauCeti.RingTheory.DiscreteValuationRing.FractionRing

/-!
# The relative position of two lattices

Let `B` be a commutative ring, `K` a `B`-algebra with `B → K` injective, and `ξ ∈ B` an element
that becomes a unit in `K`. For `a : n → ℤ`, two lattices `Λ, Λ' ⊆ Kⁿ` are in *relative position*
`a` (`TauCeti.ProjectiveLattice.HasRelativePosition`) when one element `g ∈ GLₙ(K)` carries the
standard lattice to `Λ` and the lattice `diag(ξ^a) Bⁿ` to `Λ'`. Equivalently `Λ` has a basis
`e` such that `ξ ^ aᵢ eᵢ` is a basis of `Λ'`. For `Λ = g Bⁿ` and `Λ' = g' Bⁿ` this says that
`g⁻¹ g'` lies in the double coset `GLₙ(B) diag(ξ^a) GLₙ(B)`
(`TauCeti.ProjectiveLattice.hasRelativePosition_smul_standard_iff`). The relation is invariant
under `GLₙ(K)` and under permuting `a`, and it is preserved by base change of lattices along ring
maps `B → B'`. Rescaling `Λ'` by `ξ ^ m` adds `m` to every exponent. If `a` is natural,
the quotient `Λ ⧸ Λ'` is `∏ B ⧸ (ξ ^ aᵢ)`.

They are in relative position *at most* `μ` (`TauCeti.ProjectiveLattice.HasRelativePositionLE`)
when they are in relative position `a` for some `a` majorized by `μ`. In mixed characteristic,
with `B = W(k)` and `ξ = p`, this is the condition `Inv(Λ, Λ') ≤ μ` in the dominance order which
bounds the modifications in the affine Grassmannian of `GLₙ`.

Over a discrete valuation ring `R` with uniformizer `ϖ` the relative position is the Cartan
invariant: every two lattices are in relative position `a` for a monotone `a`, it is unique up to
permutation, and its entries are the elementary divisors
`Submodule.latticeElementaryDivisors` of the pair. So relative position at most `μ` is a
condition on the invariant of the pair, and relative position exactly `μ` means relative
position at most `μ` and not at most any strictly smaller `ν`. For `Λ' ⊆ Λ` with
`Λ ⧸ Λ' ≅ ∏ R ⧸ 𝔪 ^ νₗ` and natural `μ`, relative position at most `μ` is the comparison of
truncated sums `∑ᵢ min k μᵢ ≤ ∑ₗ min k νₗ` together with equality of the totals; relative to the
standard lattice it is `TauCeti.ProjectiveLattice.HasQuotientTypeLE`.

## Main definitions

* `TauCeti.ProjectiveLattice.HasRelativePosition hξ a Λ Λ'`: `Λ` and `Λ'` are in relative
  position `a`.
* `TauCeti.ProjectiveLattice.HasRelativePositionLE hξ μ Λ Λ'`: they are in relative position at
  most `μ`.

## Main results

* `TauCeti.ProjectiveLattice.hasRelativePosition_smul_standard_iff`: the double coset form.
* `TauCeti.ProjectiveLattice.hasRelativePosition_standard_iff`: the lattices in a given relative
  position to the standard lattice form one orbit of `GLₙ(B)`.
* `TauCeti.ProjectiveLattice.HasRelativePosition.eq_scalar_smul`: lattices in a constant relative
  position `(m, …, m)` differ by the scalar `ξ ^ m`.
* `TauCeti.ProjectiveLattice.HasRelativePositionLE.scalar_smul_le` and
  `TauCeti.ProjectiveLattice.HasRelativePosition.scalar_smul_le_iff`: the multiples of `Λ` which are
  contained in `Λ'`.
* `TauCeti.ProjectiveLattice.hasRelativePositionLE_iff_of_forall_eq_or_eq`: for `μ` with entries `m`
  and `m + 1`, relative position at most `μ` is relative position `μ`.
* `TauCeti.ProjectiveLattice.HasRelativePosition.abs_apply_le_of_isBoundedBy`: if `ξ` is not a
  unit in `B`, then lattices bounded by `ξ ^ N` and `ξ ^ N'` are in relative positions with entries
  between `-(N + N')` and `N + N'`.
* `TauCeti.ProjectiveLattice.HasRelativePosition.exists_det_eq`: the determinants of the two
  frames differ by a unit times `ξ ^ ∑ᵢ aᵢ`.
* `TauCeti.ProjectiveLattice.HasRelativePosition.sum_eq_add`: if `ξ` is not a unit, the sums of the
  exponents add up for three lattices.
* `TauCeti.ProjectiveLattice.HasRelativePosition.minorSpan_le_span_singleton_zpow`: a bound on the
  minors of a lattice in relative position `a` to the standard lattice.
* `TauCeti.ProjectiveLattice.HasRelativePosition.baseChange`,
  `TauCeti.ProjectiveLattice.HasRelativePositionLE.baseChange`: preservation under base change of
  lattices along `B → B'`.
* `TauCeti.ProjectiveLattice.HasRelativePosition.awayNatCastBaseChange`,
  `TauCeti.ProjectiveLattice.HasRelativePositionLE.awayNatCastBaseChange`: the same for lattices in
  `B[1/m]ⁿ`.
* `TauCeti.ProjectiveLattice.exists_hasRelativePosition`,
  `TauCeti.ProjectiveLattice.exists_monotone_hasRelativePosition`,
  `TauCeti.ProjectiveLattice.HasRelativePosition.exists_perm`: over a discrete valuation ring the
  relative position exists, and it is unique up to permutation whenever `ξ` is not a unit.
* `TauCeti.ProjectiveLattice.exists_hasRelativePosition_fin_two` and
  `TauCeti.ProjectiveLattice.HasRelativePosition.fin_two_unique`: the relative position `(b + h, b)`
  in rank two.
* `TauCeti.ProjectiveLattice.hasRelativePosition_baseChange_iff`,
  `TauCeti.ProjectiveLattice.hasRelativePositionLE_baseChange_iff`: descent along extensions of
  discrete valuation rings.
* `TauCeti.ProjectiveLattice.hasRelativePosition_iff_latticeElementaryDivisors_eq`: it is given by
  the elementary divisors.
* `TauCeti.ProjectiveLattice.hasRelativePositionLE_iff_isTypeLE`: over a discrete valuation ring,
  relative position at most `μ` is the bound `Submodule.IsTypeLE` on the elementary divisors.
* `TauCeti.ProjectiveLattice.hasRelativePosition_iff_forall_not_hasRelativePositionLE`: the exact
  relative position in terms of the bounded ones.
* `TauCeti.ProjectiveLattice.hasRelativePositionLE_natCast_iff_sum_min_le`,
  `TauCeti.ProjectiveLattice.hasRelativePositionLE_standard_natCast_iff`,
  `TauCeti.ProjectiveLattice.hasRelativePosition_standard_natCast_iff`: comparison with the type
  of the quotient.
* `TauCeti.ProjectiveLattice.HasRelativePositionLE.trans`,
  `TauCeti.ProjectiveLattice.hasRelativePositionLE_of_chain`: over a discrete valuation ring, the
  bounds add along a chain of lattices when they are ordered the same way.
* `TauCeti.ProjectiveLattice.HasRelativePositionLE.exists_chain`: conversely, over any base ring,
  lattices in relative position at most a sum are joined by a chain with the summands as bounds.

## References

* X. Zhu, *Affine Grassmannians and the geometric Satake in mixed characteristic*, Ann. of Math.
  185 (2017), §1.1 and Lemma 1.22.
* X. Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*, in
  *Geometry of Moduli Spaces and Representation Theory*, IAS/Park City Math. Ser. 24 (2017),
  §2.1.
-/

public section

open Matrix DoubleCoset Module

namespace TauCeti.ProjectiveLattice

section Basic

variable {B K : Type*} [CommRing B] [CommRing K] [Algebra B K] [FaithfulSMul B K]
  {n : Type*} [Fintype n] [DecidableEq n] {ξ : B}

/-- **Relative position of two lattices.** For `a : n → ℤ`, the lattices `Λ` and `Λ'` in `Kⁿ` are
in relative position `a` when a single `g ∈ GLₙ(K)` carries the standard lattice `Bⁿ` to `Λ` and
the lattice `diag(ξ^a) Bⁿ` to `Λ'`, that is, when `Λ` has a basis `e` such that the vectors
`ξ ^ aᵢ eᵢ` form a basis of `Λ'`. -/
def HasRelativePosition (hξ : IsUnit (algebraMap B K ξ)) (a : n → ℤ)
    (Λ Λ' : ProjectiveLattice B K (n → K)) : Prop :=
  ∃ g : GL n K, g • standard B K n = Λ ∧ g • diagonal a hξ = Λ'

variable {hξ : IsUnit (algebraMap B K ξ)} {a b : n → ℤ} {Λ Λ' : ProjectiveLattice B K (n → K)}

/-- Unfolds `TauCeti.ProjectiveLattice.HasRelativePosition`. -/
theorem hasRelativePosition_iff : HasRelativePosition hξ a Λ Λ' ↔
    ∃ g : GL n K, g • standard B K n = Λ ∧ g • diagonal a hξ = Λ' :=
  Iff.rfl

/-- The relative position is invariant under `GLₙ(K)`. -/
theorem HasRelativePosition.smul (h : HasRelativePosition hξ a Λ Λ') (g : GL n K) :
    HasRelativePosition hξ a (g • Λ) (g • Λ') := by
  obtain ⟨x, rfl, rfl⟩ := h
  exact ⟨g * x, mul_smul _ _ _, mul_smul _ _ _⟩

/-- Translating both lattices by `g ∈ GLₙ(K)` does not change their relative position. -/
@[simp]
theorem hasRelativePosition_smul_iff (g : GL n K) :
    HasRelativePosition hξ a (g • Λ) (g • Λ') ↔ HasRelativePosition hξ a Λ Λ' :=
  ⟨fun h ↦ by simpa only [inv_smul_smul] using h.smul g⁻¹, fun h ↦ h.smul g⟩

variable (hξ a) in
/-- The standard lattice and `diag(ξ^a) Bⁿ` are in relative position `a`. -/
theorem hasRelativePosition_standard_diagonal :
    HasRelativePosition hξ a (standard B K n) (diagonal a hξ) :=
  ⟨1, one_smul _ _, one_smul _ _⟩

/-- The lattices `diag(ξ^a) Bⁿ` and `diag(ξ^b) Bⁿ` are in relative position `b - a`. -/
theorem hasRelativePosition_diagonal_diagonal (a b : n → ℤ) :
    HasRelativePosition hξ (b - a) (diagonal a hξ) (diagonal b hξ) :=
  ⟨_, diagGL_smul_standard a hξ, by rw [diagGL_smul_diagonal, add_sub_cancel]⟩

/-- Two lattices in some relative position are translates of each other. -/
theorem HasRelativePosition.exists_smul_eq (h : HasRelativePosition hξ a Λ Λ') :
    ∃ g : GL n K, g • Λ = Λ' := by
  obtain ⟨g, rfl, rfl⟩ := hasRelativePosition_iff.1 h
  exact ⟨g * (GeneralLinearGroup.diagonal fun i ↦ hξ.unit ^ a i) * g⁻¹, by
    rw [mul_smul, inv_smul_smul, mul_smul, diagGL_smul_standard]⟩

/-- If `Λ` and `Λ'` are in some relative position, then there are infinitely many lattices `M` such
that `Λ` and `M` are in relative position `b` exactly when this holds for `Λ'`. -/
theorem HasRelativePosition.infinite_setOf_iff (h : HasRelativePosition hξ a Λ Λ') :
    {M | HasRelativePosition hξ b Λ M}.Infinite ↔ {M | HasRelativePosition hξ b Λ' M}.Infinite := by
  obtain ⟨g, rfl⟩ := h.exists_smul_eq
  rw [← Set.infinite_image_iff (MulAction.injective g).injOn]
  congr! 1
  ext M
  obtain ⟨M, rfl⟩ := MulAction.surjective g M
  simp

/-- Exchanging the two lattices negates the relative position. -/
theorem HasRelativePosition.symm (h : HasRelativePosition hξ a Λ Λ') :
    HasRelativePosition hξ (-a) Λ' Λ := by
  obtain ⟨g, rfl, rfl⟩ := h
  refine ⟨g * GeneralLinearGroup.diagonal fun i ↦ hξ.unit ^ a i, ?_, ?_⟩
  · rw [mul_smul, diagGL_smul_standard]
  · rw [mul_smul, diagGL_smul_diagonal, add_neg_cancel, diagonal_zero]

/-- Exchanging the two lattices negates the relative position. -/
theorem hasRelativePosition_comm :
    HasRelativePosition hξ (-a) Λ' Λ ↔ HasRelativePosition hξ a Λ Λ' :=
  ⟨fun h ↦ neg_neg a ▸ h.symm, fun h ↦ h.symm⟩

/-- Lattices in relative position zero are equal. -/
theorem HasRelativePosition.eq (h : HasRelativePosition hξ 0 Λ Λ') : Λ = Λ' := by
  obtain ⟨g, rfl, rfl⟩ := h
  rw [diagonal_zero]

/-- Over a local ring, if `K` is a localization of `B`, two lattices are in relative position zero
exactly when they are equal. -/
theorem hasRelativePosition_zero_iff [IsLocalRing B] (S : Submonoid B) [IsLocalization S K] :
    HasRelativePosition hξ 0 Λ Λ' ↔ Λ = Λ' := by
  refine ⟨HasRelativePosition.eq, ?_⟩
  rintro rfl
  obtain ⟨g, hg⟩ := exists_GL_smul_standard_eq S Λ
  exact ⟨g, hg, by rw [diagonal_zero, hg]⟩

/-- If `ξ'` is a unit multiple of `ξ ^ d`, then the relative position `a` with respect to `ξ'` is
the relative position `d a` with respect to `ξ`. -/
theorem hasRelativePosition_congr_of_associated_pow {ξ' : B} {d : ℕ} (h : Associated ξ' (ξ ^ d))
    {hξ' : IsUnit (algebraMap B K ξ')} :
    HasRelativePosition hξ' a Λ Λ' ↔ HasRelativePosition hξ (d • a) Λ Λ' := by
  rw [hasRelativePosition_iff, hasRelativePosition_iff,
    diagonal_eq_diagonal_nsmul_of_associated_pow h a hξ' hξ]

/-- If `ξ` is a unit, lattices in any relative position are equal. -/
theorem HasRelativePosition.eq_of_isUnit (h : HasRelativePosition hξ a Λ Λ') (hξB : IsUnit ξ) :
    Λ = Λ' := by
  have h' := (hasRelativePosition_congr_of_associated_pow (d := 0) (hξ := hξ)
    (by rwa [pow_zero, associated_one_iff_isUnit])).1 h
  rw [zero_smul] at h'
  exact h'.eq

/-- Rescaling the second lattice by `ξ ^ m` adds `m` to every exponent of the relative position. -/
theorem hasRelativePosition_scalar_smul_iff (m : ℤ) :
    HasRelativePosition hξ (fun i ↦ a i + m) Λ
      (GeneralLinearGroup.scalar n (hξ.unit ^ m) • Λ') ↔ HasRelativePosition hξ a Λ Λ' := by
  simp only [hasRelativePosition_iff, add_comm _ m, smul_diagonal_const_add, smul_left_cancel_iff]

/-- If `Λ` is in some relative position to another lattice, that is, if `Λ` is a translate of the
standard lattice, then `Λ` and `ξ ^ m Λ` are in relative position `(m, …, m)`. -/
theorem HasRelativePosition.self_scalar_smul (h : HasRelativePosition hξ a Λ Λ') (m : ℤ) :
    HasRelativePosition hξ (fun _ ↦ m) Λ (GeneralLinearGroup.scalar n (hξ.unit ^ m) • Λ) := by
  obtain ⟨g, rfl, -⟩ := hasRelativePosition_iff.1 h
  have h₀ : HasRelativePosition hξ 0 (g • standard B K n) (g • standard B K n) :=
    hasRelativePosition_iff.2 ⟨g, rfl, by rw [diagonal_zero]⟩
  simpa using (hasRelativePosition_scalar_smul_iff m).2 h₀

/-- Lattices in relative position `(m, …, m)` differ by the scalar `ξ ^ m`. -/
theorem HasRelativePosition.eq_scalar_smul {m : ℤ} (h : HasRelativePosition hξ (fun _ ↦ m) Λ Λ') :
    Λ' = GeneralLinearGroup.scalar n (hξ.unit ^ m) • Λ := by
  have h' : HasRelativePosition hξ (fun i ↦ (0 : n → ℤ) i + m) Λ
      (GeneralLinearGroup.scalar n (hξ.unit ^ m) •
        (GeneralLinearGroup.scalar n (hξ.unit ^ m))⁻¹ • Λ') := by
    simpa using h
  rw [hasRelativePosition_scalar_smul_iff] at h'
  rw [h'.eq, smul_inv_smul]

/-- **The double coset form of the relative position.** The lattices `g Bⁿ` and `g' Bⁿ` are in
relative position `a` exactly when `g⁻¹ g'` lies in `GLₙ(B) diag(ξ^a) GLₙ(B)`. -/
theorem hasRelativePosition_smul_standard_iff {g g' : GL n K} :
    HasRelativePosition hξ a (g • standard B K n) (g' • standard B K n) ↔
      g⁻¹ * g' ∈ doubleCoset (GeneralLinearGroup.diagonal fun i ↦ hξ.unit ^ a i)
        (GeneralLinearGroup.map (n := n) (algebraMap B K)).range
        (GeneralLinearGroup.map (n := n) (algebraMap B K)).range := by
  rw [mem_doubleCoset]
  constructor
  · rintro ⟨x, hx, hx'⟩
    rw [← diagGL_smul_standard, smul_smul, eq_comm, smul_standard_eq_smul_standard_iff] at hx'
    rw [eq_comm, smul_standard_eq_smul_standard_iff] at hx
    refine ⟨_, hx, _, inv_mem hx', ?_⟩
    group
  · rintro ⟨x, hx, y, hy, h⟩
    refine ⟨g * x, ?_, ?_⟩
    · rw [eq_comm, smul_standard_eq_smul_standard_iff]
      simpa using hx
    · rw [← diagGL_smul_standard, smul_smul, eq_comm, smul_standard_eq_smul_standard_iff]
      convert inv_mem hy using 1
      rw [show g' = g * (x * _ * y) from by rw [← h]; group]
      group

/-- The lattices in relative position `a` to the standard lattice are the translates of
`diag(ξ^a) Bⁿ` by `GLₙ(B)`. -/
theorem hasRelativePosition_standard_iff : HasRelativePosition hξ a (standard B K n) Λ ↔
    ∃ g : GL n B, GeneralLinearGroup.map (algebraMap B K) g • diagonal a hξ = Λ := by
  simp only [hasRelativePosition_iff, ← MulAction.mem_stabilizer_iff, stabilizer_standard,
    MonoidHom.mem_range, exists_exists_eq_and]

/-- The relative position to the standard lattice is invariant under `GLₙ(B)`. -/
@[simp]
theorem hasRelativePosition_standard_map_smul_iff (g : GL n B) :
    HasRelativePosition hξ a (standard B K n) (GeneralLinearGroup.map (algebraMap B K) g • Λ) ↔
      HasRelativePosition hξ a (standard B K n) Λ := by
  conv_lhs => rw [← map_smul_standard g]
  exact hasRelativePosition_smul_iff _

/-- **Minors of a lattice in relative position `a` to the standard lattice.** If every sum of `#κ`
entries of `a` is at least `m`, then all minors of size `κ` of the lattice are multiples of
`ξ ^ m`. -/
theorem HasRelativePosition.minorSpan_le_span_singleton_zpow {κ : Type*} [Fintype κ] [DecidableEq κ]
    (h : HasRelativePosition hξ a (standard B K n) Λ) {m : ℤ}
    (hm : ∀ s : Finset n, s.card = Fintype.card κ → m ≤ ∑ i ∈ s, a i) (f : κ → n) :
    minorSpan Λ f ≤ Submodule.span B {((hξ.unit ^ m : Kˣ) : K)} := by
  obtain ⟨g, rfl⟩ := hasRelativePosition_standard_iff.mp h
  refine minorSpan_map_smul_le (fun f ↦ ?_) g f
  by_cases hf : Function.Injective f
  · rw [minorSpan_diagonal a hξ hf]
    refine hξ.span_singleton_zpow_antitone ((hm (Finset.univ.map ⟨f, hf⟩) (by simp)).trans_eq ?_)
    exact Finset.sum_map _ _ _
  · rw [minorSpan_eq_bot_of_not_injective _ hf]
    exact bot_le

/-- The determinant module of a lattice in relative position `a` to the standard lattice is
generated by `ξ ^ ∑ i, a i`. -/
theorem HasRelativePosition.detSpan_eq (h : HasRelativePosition hξ a (standard B K n) Λ) :
    detSpan Λ = Submodule.span B {((hξ.unit ^ ∑ i, a i : Kˣ) : K)} := by
  obtain ⟨g, rfl⟩ := hasRelativePosition_standard_iff.mp h
  rw [detSpan_map_smul, detSpan_diagonal]

/-- The relative position is only defined up to permutation of the exponents. -/
@[simp]
theorem hasRelativePosition_comp_perm_iff (σ : Equiv.Perm n) :
    HasRelativePosition hξ (a ∘ σ) Λ Λ' ↔ HasRelativePosition hξ a Λ Λ' := by
  -- For translates of the standard lattice, this is the invariance of the double coset.
  have key (g g' : GL n K) :
      HasRelativePosition hξ (a ∘ σ) (g • standard B K n) (g' • standard B K n) ↔
        HasRelativePosition hξ a (g • standard B K n) (g' • standard B K n) := by
    rw [hasRelativePosition_smul_standard_iff, hasRelativePosition_smul_standard_iff]
    exact Set.ext_iff.mp
      (doubleCoset_diagGL_comp_perm (algebraMap B K) (fun i ↦ hξ.unit ^ a i) σ) _
  constructor <;>
  · intro h
    obtain ⟨g, rfl, hg⟩ := id h
    rw [← diagGL_smul_standard, smul_smul] at hg
    subst hg
    simpa only [key] using h

/-- **Determinants.** If `g Bⁿ` and `g' Bⁿ` are in relative position `a`, then `det g'` is
`det g` times `ξ ^ ∑ᵢ aᵢ` times a unit of `B`. -/
theorem HasRelativePosition.exists_det_eq {g g' : GL n K}
    (h : HasRelativePosition hξ a (g • standard B K n) (g' • standard B K n)) :
    ∃ u : Bˣ, GeneralLinearGroup.det g' =
      Units.map (algebraMap B K) u * hξ.unit ^ (∑ i, a i) * GeneralLinearGroup.det g := by
  rw [hasRelativePosition_smul_standard_iff, mem_doubleCoset] at h
  obtain ⟨_, ⟨x, rfl⟩, _, ⟨y, rfl⟩, h⟩ := h
  refine ⟨GeneralLinearGroup.det x * GeneralLinearGroup.det y, ?_⟩
  have hdet := congrArg GeneralLinearGroup.det h
  simp only [map_mul, map_inv, GeneralLinearGroup.map_det, det_diagGL,
    Finset.prod_zpow_eq_zpow_sum] at hdet
  rw [inv_mul_eq_iff_eq_mul.mp hdet, map_mul]
  simp only [mul_comm, mul_left_comm]

/-- **The sums of the exponents add up.** If `ξ` is not a unit, and `Λ`, `Λ'` are in relative
position `a`, `Λ'`, `Λ''` in relative position `b` and `Λ`, `Λ''` in relative position `c`, then
`∑ᵢ cᵢ = ∑ᵢ aᵢ + ∑ᵢ bᵢ`. -/
theorem HasRelativePosition.sum_eq_add {c : n → ℤ} {Λ'' : ProjectiveLattice B K (n → K)}
    (hξB : ¬ IsUnit ξ) (h₁ : HasRelativePosition hξ a Λ Λ') (h₂ : HasRelativePosition hξ b Λ' Λ'')
    (h₃ : HasRelativePosition hξ c Λ Λ'') : ∑ i, c i = ∑ i, a i + ∑ i, b i := by
  obtain ⟨g'', rfl, -⟩ := hasRelativePosition_iff.1 h₃.symm
  obtain ⟨g', rfl, -⟩ := hasRelativePosition_iff.1 h₂
  obtain ⟨g, rfl, -⟩ := hasRelativePosition_iff.1 h₁
  obtain ⟨u₁, hu₁⟩ := h₁.exists_det_eq
  obtain ⟨u₂, hu₂⟩ := h₂.exists_det_eq
  obtain ⟨u₃, hu₃⟩ := h₃.exists_det_eq
  have key : Units.map (algebraMap B K) u₃ * hξ.unit ^ ∑ i, c i =
      Units.map (algebraMap B K) (u₂ * u₁) * hξ.unit ^ (∑ i, a i + ∑ i, b i) := by
    refine mul_right_cancel (b := GeneralLinearGroup.det g) (hu₃.symm.trans (hu₂.trans ?_))
    rw [hu₁, map_mul, _root_.zpow_add]
    ac_rfl
  -- So the two powers of `ξ` generate the same `B`-submodule of `K`.
  rw [← hξ.span_singleton_zpow_inj hξB, ← Submodule.span_singleton_smul_eq u₃.isUnit,
    ← Submodule.span_singleton_smul_eq (u₂ * u₁).isUnit ((hξ.unit ^ (_ + _) : Kˣ) : K)]
  simpa [Algebra.smul_def] using congrArg (fun x : Kˣ ↦ Submodule.span B {(x : K)}) key

/-- If `Λ` and `Λ'` are in relative position `a` for natural `a`, then `Λ ⧸ Λ' ≅ ∏ B ⧸ (ξ ^ aᵢ)`.
That `Λ' ⊆ Λ` in this case is `TauCeti.ProjectiveLattice.HasRelativePositionLE.ge`. -/
theorem HasRelativePosition.nonempty_relQuotient_equiv {a : n → ℕ}
    (h : HasRelativePosition hξ (fun i ↦ (a i : ℤ)) Λ Λ') :
    Nonempty (RelQuotient Λ Λ' ≃ₗ[B] ∀ i, B ⧸ Ideal.span {ξ ^ a i}) := by
  obtain ⟨g, rfl, rfl⟩ := h
  unfold RelQuotient
  rw [GL_smul_def, GL_smul_def, toSubmodule_map, toSubmodule_map]
  exact ⟨(LinearMap.mapSubquotientEquivOfInjective _ (LinearEquiv.injective _) _ _).trans
    (relQuotientDiagonalEquiv a hξ)⟩

/-- Base change of lattices along `B → B'` preserves the relative position. -/
theorem HasRelativePosition.baseChange (h : HasRelativePosition hξ a Λ Λ') {B' K' : Type*}
    [CommRing B'] [CommRing K'] [Algebra B' K'] [Algebra B B'] [Algebra K K'] [Algebra B K']
    [IsScalarTower B K K'] [IsScalarTower B B' K'] (S : Submonoid B) [IsLocalization S K]
    [IsLocalization (Algebra.algebraMapSubmonoid B' S) K'] [FaithfulSMul B' K']
    (hξ' : IsUnit (algebraMap B' K' (algebraMap B B' ξ))) :
    HasRelativePosition hξ' a (Λ.baseChange B' S (.finitePow n (.linearMap K K')))
      (Λ'.baseChange B' S (.finitePow n (.linearMap K K'))) := by
  obtain ⟨g, rfl, rfl⟩ := h
  exact ⟨GeneralLinearGroup.map (algebraMap K K') g,
    by rw [baseChange_GL_smul, baseChange_standard],
    by rw [baseChange_GL_smul, baseChange_diagonal S a hξ hξ']⟩

/-- Base change of lattices in `B[1/m]ⁿ` along a ring map `f : B → B'` preserves the relative
position. -/
theorem HasRelativePosition.awayNatCastBaseChange {B B' : Type*} [CommRing B] [CommRing B']
    {m : ℕ}
    [FaithfulSMul B (Localization.Away (m : B))] [FaithfulSMul B' (Localization.Away (m : B'))]
    {hB : IsUnit (algebraMap B (Localization.Away (m : B)) m)}
    {Λ Λ' : ProjectiveLattice B (Localization.Away (m : B)) (n → Localization.Away (m : B))}
    (h : HasRelativePosition hB a Λ Λ') (f : B →+* B')
    (hB' : IsUnit (algebraMap B' (Localization.Away (m : B')) m)) :
    HasRelativePosition hB' a (Λ.awayNatCastBaseChange f) (Λ'.awayNatCastBaseChange f) := by
  let := f.toAlgebra
  let := (Localization.awayNatCastMap m f).toAlgebra
  have := Localization.isScalarTower_awayNatCastMap m f
  have := Localization.isLocalization_algebraMapSubmonoid_powers_natCast m f
  rw [awayNatCastBaseChange_eq_baseChange, awayNatCastBaseChange_eq_baseChange]
  simpa only [map_natCast] using
    h.baseChange (B' := B') (Submonoid.powers (m : B)) (by rwa [map_natCast])

/-- **Bounded relative position.** For `μ : n → ℤ`, the lattices `Λ` and `Λ'` are in relative
position at most `μ` when they are in relative position `a` for some `a` majorized by `μ`. For
antitone (dominant) `a` and `μ` on `Fin n`, majorization is the dominance order
`TauCeti.Dominates a μ`. -/
def HasRelativePositionLE (hξ : IsUnit (algebraMap B K ξ)) (μ : n → ℤ)
    (Λ Λ' : ProjectiveLattice B K (n → K)) : Prop :=
  ∃ a, HasRelativePosition hξ a Λ Λ' ∧ Majorizes a μ

variable {μ μ' : n → ℤ}

/-- Unfolds `TauCeti.ProjectiveLattice.HasRelativePositionLE`. -/
theorem hasRelativePositionLE_iff : HasRelativePositionLE hξ μ Λ Λ' ↔
    ∃ a, HasRelativePosition hξ a Λ Λ' ∧ Majorizes a μ :=
  Iff.rfl

/-- Relative position `μ` is in particular relative position at most `μ`. -/
theorem HasRelativePosition.hasRelativePositionLE (h : HasRelativePosition hξ μ Λ Λ') :
    HasRelativePositionLE hξ μ Λ Λ' :=
  ⟨μ, h, .refl μ⟩

/-- The bounded relative position is monotone in the bound for majorization. -/
theorem HasRelativePositionLE.mono (h : HasRelativePositionLE hξ μ Λ Λ') (hμ : Majorizes μ μ') :
    HasRelativePositionLE hξ μ' Λ Λ' :=
  let ⟨a, ha, haμ⟩ := h
  ⟨a, ha, haμ.trans hμ⟩

/-- In rank at most one, relative position at most `μ` is relative position `μ`. -/
theorem hasRelativePositionLE_iff_of_subsingleton [Subsingleton n] :
    HasRelativePositionLE hξ μ Λ Λ' ↔ HasRelativePosition hξ μ Λ Λ' := by
  refine ⟨?_, HasRelativePosition.hasRelativePositionLE⟩
  rintro ⟨a, ha, haμ⟩
  obtain rfl : a = μ := funext fun i ↦ by
    simpa only [Fintype.sum_subsingleton _ i] using haμ.sum
  exact ha

/-- Relative position at most zero is relative position zero. -/
@[simp]
theorem hasRelativePositionLE_zero_iff_hasRelativePosition_zero :
    HasRelativePositionLE hξ 0 Λ Λ' ↔ HasRelativePosition hξ 0 Λ Λ' := by
  simp only [hasRelativePositionLE_iff, majorizes_zero_iff, exists_eq_right]

/-- If `ξ` is not a unit and `Λ` and `Λ'` are in relative position `a`, then `Λ'` is contained in
`Λ` exactly when the entries of `a` are nonnegative. -/
theorem HasRelativePosition.ge_iff_nonneg (ha : HasRelativePosition hξ a Λ Λ')
    (hξB : ¬ IsUnit ξ) : Λ' ≤ Λ ↔ 0 ≤ a := by
  obtain ⟨g, rfl, rfl⟩ := ha
  rw [ProjectiveLattice.smul_le_smul_iff, ← diagonal_zero hξ, diagonal_le_diagonal_iff hξB]

/-- If `ξ` is not a unit and `Λ` and `Λ'` are in relative position `a`, then `ξ ^ m Λ` is contained
in `Λ'` exactly when the entries of `a` are at most `m`. -/
theorem HasRelativePosition.scalar_smul_le_iff (ha : HasRelativePosition hξ a Λ Λ')
    (hξB : ¬ IsUnit ξ) (m : ℤ) :
    GeneralLinearGroup.scalar n (hξ.unit ^ m) • Λ ≤ Λ' ↔ ∀ i, a i ≤ m := by
  rw [((hasRelativePosition_scalar_smul_iff m).2 ha.symm).ge_iff_nonneg hξB, Pi.le_def]
  simp

/-- Let `ν` be the relative position of the standard lattice and `Λ`, for a nonunit `ξ`. If the
minors of `Λ` with the rows in `s` contain `ξ ^ ∑ i ∈ s, a i` for every set `s`, and the
determinants are generated by `ξ ^ ∑ i, a i`, then `a` is majorized by `ν`. -/
theorem HasRelativePosition.majorizes_of_zpow_sum_mem_minorSpan
    (hν : HasRelativePosition hξ b (standard B K n) Λ) (hξB : ¬ IsUnit ξ)
    (hdet : detSpan Λ = Submodule.span B {((hξ.unit ^ ∑ i, a i : Kˣ) : K)})
    (hmem : ∀ s : Finset n,
      ((hξ.unit ^ ∑ i ∈ s, a i : Kˣ) : K) ∈ minorSpan Λ (Subtype.val : s → n)) :
    Majorizes a b := by
  refine majorizes_iff_forall_exists_sum_le.2 ⟨?_, fun s ↦ ?_⟩
  · exact (hξ.span_singleton_zpow_inj hξB).1 (hdet.symm.trans hν.detSpan_eq)
  · obtain ⟨t, ht, hle⟩ := exists_card_eq_forall_sum_le b s
    exact ⟨t, ht, (hξ.span_singleton_zpow_le_iff hξB).1 <|
      (Submodule.span_singleton_le_iff_mem _ _).2 <|
        hν.minorSpan_le_span_singleton_zpow (κ := s) (by simpa using hle) _ (hmem s)⟩

/-- If `ξ` is not a unit, for example a uniformizer of a discrete valuation ring, and `Λ` and `Λ'`
are in relative position `a`, then they are in relative position at most `b` exactly when `a` is
majorized by `b`. -/
theorem HasRelativePosition.hasRelativePositionLE_iff_majorizes
    (ha : HasRelativePosition hξ a Λ Λ') (hξB : ¬ IsUnit ξ) :
    HasRelativePositionLE hξ b Λ Λ' ↔ Majorizes a b := by
  refine ⟨fun h ↦ ?_, ha.hasRelativePositionLE.mono⟩
  obtain ⟨c, hc, hcb⟩ := hasRelativePositionLE_iff.1 h
  obtain ⟨g, rfl, rfl⟩ := hasRelativePosition_iff.1 ha
  rw [hasRelativePosition_smul_iff] at hc
  -- The minors of `diag(ξ^a) Bⁿ` show that `a` is majorized by `c`.
  refine (hc.majorizes_of_zpow_sum_mem_minorSpan hξB (detSpan_diagonal a hξ) fun s ↦ ?_).trans hcb
  rw [minorSpan_diagonal a hξ Subtype.val_injective, Finset.sum_coe_sort s a]
  exact Submodule.mem_span_singleton_self _

/-- **Uniqueness of the relative position.** If `ξ` is not a unit, for example a uniformizer of a
discrete valuation ring, the relative position of two lattices is unique up to permutation. -/
theorem HasRelativePosition.exists_perm (ha : HasRelativePosition hξ a Λ Λ')
    (hb : HasRelativePosition hξ b Λ Λ') (hξB : ¬ IsUnit ξ) : ∃ σ : Equiv.Perm n, a = b ∘ σ :=
  majorizes_both_iff_exists_perm.1
    ⟨(ha.hasRelativePositionLE_iff_majorizes hξB).1 hb.hasRelativePositionLE,
      (hb.hasRelativePositionLE_iff_majorizes hξB).1 ha.hasRelativePositionLE⟩

/-- If `ξ` is not a unit, the relative positions of `Λ` and `Λ'` are the permutations of any one of
them. -/
theorem HasRelativePosition.hasRelativePosition_iff_exists_perm
    (ha : HasRelativePosition hξ a Λ Λ') (hξB : ¬ IsUnit ξ) :
    HasRelativePosition hξ b Λ Λ' ↔ ∃ σ : Equiv.Perm n, a = b ∘ σ := by
  refine ⟨fun hb ↦ ha.exists_perm hb hξB, ?_⟩
  rintro ⟨σ, rfl⟩
  exact (hasRelativePosition_comp_perm_iff σ).mp ha

/-- **Exact relative position from the bounded ones.** If `ξ` is not a unit, two lattices are
in relative position `μ` exactly when they are in relative position at most `μ` but not at most any
`ν` strictly majorized by `μ`. -/
theorem hasRelativePosition_iff_forall_not_hasRelativePositionLE (hξB : ¬ IsUnit ξ) :
    HasRelativePosition hξ μ Λ Λ' ↔ HasRelativePositionLE hξ μ Λ Λ' ∧
      ∀ ν, Majorizes ν μ → ¬ Majorizes μ ν → ¬ HasRelativePositionLE hξ ν Λ Λ' := by
  refine ⟨fun h ↦ ⟨h.hasRelativePositionLE, fun ν _ hν hle ↦
    hν ((h.hasRelativePositionLE_iff_majorizes hξB).mp hle)⟩, ?_⟩
  rintro ⟨⟨a, ha, haμ⟩, h⟩
  have hμa : Majorizes μ a := by
    by_contra hμa
    exact h a haμ hμa ha.hasRelativePositionLE
  exact (ha.hasRelativePosition_iff_exists_perm hξB).mpr
    (majorizes_both_iff_exists_perm.mp ⟨haμ, hμa⟩)

/-- In rank two, if `ξ` is not a unit, the numbers `b` and `h` in the relative position `(b + h, b)`
are unique. -/
theorem HasRelativePosition.fin_two_unique {Λ Λ' : ProjectiveLattice B K (Fin 2 → K)} {b c : ℤ}
    {h g : ℕ} (hξB : ¬ IsUnit ξ) (h₁ : HasRelativePosition hξ ![b + h, b] Λ Λ')
    (h₂ : HasRelativePosition hξ ![c + g, c] Λ Λ') : b = c ∧ h = g := by
  obtain ⟨σ, hσ⟩ := h₁.exists_perm h₂ hξB
  have h0 := congrFun hσ 0
  have h1 := congrFun hσ 1
  have key : ∀ i j : Fin 2, i ≠ j → i = 0 ∧ j = 1 ∨ i = 1 ∧ j = 0 := by decide
  rw [Function.comp_apply] at h0 h1
  obtain ⟨h0', h1'⟩ | ⟨h0', h1'⟩ := key (σ 0) (σ 1) (σ.injective.ne zero_ne_one)
  all_goals
    simp only [h0', h1', cons_val_zero, cons_val_one] at h0 h1
    omega

/-- **Relative positions of bounded lattices are bounded.** Suppose that `ξ` is not a unit in `B`.
If `Λ` is bounded by `ξ ^ N` and `Λ'` by `ξ ^ N'`, then the entries of their relative position have
absolute value at most `N + N'`. -/
theorem HasRelativePosition.abs_apply_le_of_isBoundedBy (h : HasRelativePosition hξ a Λ Λ')
    (hξB : ¬IsUnit ξ) {N N' : ℕ} (hN : Λ.IsBoundedBy (ξ ^ N)) (hN' : Λ'.IsBoundedBy (ξ ^ N'))
    (i : n) : |a i| ≤ N + N' := by
  have key {a : n → ℤ} {Λ Λ' : ProjectiveLattice B K (n → K)} {N N' : ℕ}
      (h : HasRelativePosition hξ a Λ Λ') (hN : Λ.IsBoundedBy (ξ ^ N))
      (hN' : Λ'.IsBoundedBy (ξ ^ N')) : 0 ≤ a i + (N + N' : ℕ) := by
    refine ((hasRelativePosition_scalar_smul_iff _).2 h).ge_iff_nonneg hξB |>.1 ?_ i
    refine (ProjectiveLattice.scalar_smul_le_iff _ hξ).2 fun v hv ↦ ?_
    rw [pow_add, mul_smul]
    exact (isBoundedBy_iff.1 hN).1 _ ((isBoundedBy_iff.1 hN').2 v hv)
  have h₁ := key h hN hN'
  have h₂ := key h.symm hN' hN
  rw [Pi.neg_apply] at h₂
  rw [abs_le]
  omega

/-- If the bound has nonnegative entries, the second lattice is contained in the first. -/
theorem HasRelativePositionLE.ge (h : HasRelativePositionLE hξ μ Λ Λ') (hμ : 0 ≤ μ) : Λ' ≤ Λ := by
  obtain ⟨_, ⟨g, rfl, rfl⟩, haμ⟩ := h
  rw [ProjectiveLattice.smul_le_smul_iff, ← diagonal_zero hξ]
  exact diagonal_antitone hξ (haμ.le_apply hμ)

/-- Translating both lattices by `g ∈ GLₙ(K)` does not change whether their relative position is
at most `μ`. -/
@[simp]
theorem hasRelativePositionLE_smul_iff (g : GL n K) :
    HasRelativePositionLE hξ μ (g • Λ) (g • Λ') ↔ HasRelativePositionLE hξ μ Λ Λ' := by
  simp only [hasRelativePositionLE_iff, hasRelativePosition_smul_iff]

/-- Bounds on the relative position to the standard lattice are invariant under `GLₙ(B)`. -/
@[simp]
theorem hasRelativePositionLE_standard_map_smul_iff (g : GL n B) :
    HasRelativePositionLE hξ μ (standard B K n) (GeneralLinearGroup.map (algebraMap B K) g • Λ) ↔
      HasRelativePositionLE hξ μ (standard B K n) Λ := by
  simp only [hasRelativePositionLE_iff, hasRelativePosition_standard_map_smul_iff]

/-- Exchanging the two lattices negates the bound on the relative position. -/
theorem hasRelativePositionLE_comm :
    HasRelativePositionLE hξ (-μ) Λ' Λ ↔ HasRelativePositionLE hξ μ Λ Λ' :=
  ⟨fun ⟨a, ha, haμ⟩ ↦ ⟨-a, ha.symm, majorizes_neg_iff.mp (by rwa [neg_neg])⟩,
    fun ⟨a, ha, haμ⟩ ↦ ⟨-a, ha.symm, majorizes_neg_iff.mpr haμ⟩⟩

/-- Base change of lattices along `B → B'` preserves the bounds on the relative position. -/
theorem HasRelativePositionLE.baseChange (h : HasRelativePositionLE hξ μ Λ Λ') {B' K' : Type*}
    [CommRing B'] [CommRing K'] [Algebra B' K'] [Algebra B B'] [Algebra K K'] [Algebra B K']
    [IsScalarTower B K K'] [IsScalarTower B B' K'] (S : Submonoid B) [IsLocalization S K]
    [IsLocalization (Algebra.algebraMapSubmonoid B' S) K'] [FaithfulSMul B' K']
    (hξ' : IsUnit (algebraMap B' K' (algebraMap B B' ξ))) :
    HasRelativePositionLE hξ' μ (Λ.baseChange B' S (.finitePow n (.linearMap K K')))
      (Λ'.baseChange B' S (.finitePow n (.linearMap K K'))) :=
  let ⟨a, ha, haμ⟩ := h
  ⟨a, ha.baseChange S hξ', haμ⟩

/-- Base change of lattices in `B[1/m]ⁿ` along a ring map `f : B → B'` preserves the bounds on
the relative position. -/
theorem HasRelativePositionLE.awayNatCastBaseChange {B B' : Type*} [CommRing B] [CommRing B']
    {m : ℕ} [FaithfulSMul B (Localization.Away (m : B))]
    [FaithfulSMul B' (Localization.Away (m : B'))]
    {hB : IsUnit (algebraMap B (Localization.Away (m : B)) m)}
    {Λ Λ' : ProjectiveLattice B (Localization.Away (m : B)) (n → Localization.Away (m : B))}
    (h : HasRelativePositionLE hB μ Λ Λ') (f : B →+* B')
    (hB' : IsUnit (algebraMap B' (Localization.Away (m : B')) m)) :
    HasRelativePositionLE hB' μ (Λ.awayNatCastBaseChange f) (Λ'.awayNatCastBaseChange f) :=
  let ⟨a, ha, haμ⟩ := h
  ⟨a, ha.awayNatCastBaseChange f hB', haμ⟩

/-- The bound on the relative position is only defined up to permutation. -/
@[simp]
theorem hasRelativePositionLE_comp_perm_iff (σ : Equiv.Perm n) :
    HasRelativePositionLE hξ (μ ∘ σ) Λ Λ' ↔ HasRelativePositionLE hξ μ Λ Λ' := by
  simp only [hasRelativePositionLE_iff, majorizes_comp_perm_right_iff]

/-- If the entries of `μ` are all `m` or `m + 1`, relative position at most `μ` is relative position
`μ`. -/
theorem hasRelativePositionLE_iff_of_forall_eq_or_eq {m : ℤ}
    (hμ : ∀ i, μ i = m ∨ μ i = m + 1) :
    HasRelativePositionLE hξ μ Λ Λ' ↔ HasRelativePosition hξ μ Λ Λ' := by
  refine ⟨?_, HasRelativePosition.hasRelativePositionLE⟩
  rw [hasRelativePositionLE_iff]
  rintro ⟨a, ha, haμ⟩
  obtain ⟨σ, rfl⟩ := haμ.exists_perm_eq_comp (by omega) hμ fun i ↦ by omega
  exact (hasRelativePosition_comp_perm_iff σ).1 ha

/-- Rescaling the second lattice by `ξ ^ m` adds `m` to every entry of the bound. -/
theorem hasRelativePositionLE_scalar_smul_iff (m : ℤ) :
    HasRelativePositionLE hξ (fun i ↦ μ i + m) Λ
      (GeneralLinearGroup.scalar n (hξ.unit ^ m) • Λ') ↔ HasRelativePositionLE hξ μ Λ Λ' := by
  constructor
  · rintro ⟨a, ha, haμ⟩
    obtain ⟨b, rfl⟩ : ∃ b : n → ℤ, a = fun i ↦ b i + m := ⟨fun i ↦ a i - m, by simp⟩
    exact ⟨b, (hasRelativePosition_scalar_smul_iff m).mp ha, (majorizes_add_const_iff m).mp haμ⟩
  · rintro ⟨a, ha, haμ⟩
    exact ⟨_, (hasRelativePosition_scalar_smul_iff m).mpr ha, (majorizes_add_const_iff m).mpr haμ⟩

/-- If `Λ` and `Λ'` are in relative position at most `μ` and the entries of `μ` are at most `m`,
then `ξ ^ m Λ` is contained in `Λ'`. -/
theorem HasRelativePositionLE.scalar_smul_le (h : HasRelativePositionLE hξ μ Λ Λ') {m : ℤ}
    (hm : ∀ i, μ i ≤ m) : GeneralLinearGroup.scalar n (hξ.unit ^ m) • Λ ≤ Λ' :=
  ((hasRelativePositionLE_scalar_smul_iff m).2 (hasRelativePositionLE_comm.2 h)).ge fun i ↦ by
    simpa using hm i

/-- If `Λ` and `Λ'` are in relative position `a` and the entries of `a` are at most `m`, then
`ξ ^ m Λ` is contained in `Λ'`. -/
theorem HasRelativePosition.scalar_smul_le (ha : HasRelativePosition hξ a Λ Λ') {m : ℤ}
    (hm : ∀ i, a i ≤ m) : GeneralLinearGroup.scalar n (hξ.unit ^ m) • Λ ≤ Λ' :=
  ha.hasRelativePositionLE.scalar_smul_le hm

/-- **Bounded chains reach every pair within the summed bound.** Lattices in relative position at
most `∑ j, μ j` are the end points of a chain of lattices whose `j`-th step has relative position at
most `μ j`. The bounds need not be ordered the same way. -/
theorem HasRelativePositionLE.exists_chain {m : ℕ} {μ : Fin m → n → ℤ}
    (h : HasRelativePositionLE hξ (∑ j, μ j) Λ Λ') :
    ∃ Γ : Fin (m + 1) → ProjectiveLattice B K (n → K), Γ 0 = Λ ∧ Γ (Fin.last m) = Λ' ∧
      ∀ j, HasRelativePositionLE hξ (μ j) (Γ j.castSucc) (Γ j.succ) := by
  obtain ⟨_, ⟨g, rfl, rfl⟩, haμ⟩ := h
  -- Split the relative position into summands `x j` bounded by the `μ j`.
  obtain ⟨x, rfl, hx⟩ := haμ.exists_eq_sum
  refine ⟨fun j ↦ g • diagonal (Fin.partialSum x j) hξ, ?_, ?_, fun j ↦ ?_⟩
  · simp
  · simp [Fin.partialSum_last]
  · rw [hasRelativePositionLE_smul_iff, Fin.partialSum_succ]
    exact ⟨x j, ⟨_, diagGL_smul_standard _ _, diagGL_smul_diagonal _ _ _⟩,
      hx j (Finset.mem_univ j)⟩

end Basic

section DiscreteValuationRing

variable {R K : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [CommRing K]
  [Algebra R K] [IsFractionRing R K] {ϖ : R} {hξ : IsUnit (algebraMap R K ϖ)}

section Fintype

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {a b μ ν : ι → ℤ}
  {Λ Λ' Λ'' : ProjectiveLattice R K (ι → K)}

/-- Over a discrete valuation ring with uniformizer `ϖ`, the exponents of a relative position are
the elementary divisors of the pair of lattices. -/
theorem HasRelativePosition.latticeElementaryDivisors_eq {K : Type*} [Field K] [Algebra R K]
    [IsFractionRing R K] {hξ : IsUnit (algebraMap R K ϖ)} {Λ Λ' : ProjectiveLattice R K (ι → K)}
    (h : HasRelativePosition hξ a Λ Λ')
    (hϖ : Irreducible ϖ) :
    haveI := Λ.isFullLattice (nonZeroDivisors R)
    haveI := Λ'.isFullLattice (nonZeroDivisors R)
    Λ.toSubmodule.latticeElementaryDivisors K Λ'.toSubmodule = Finset.univ.val.map a := by
  have (g : GL ι K) := (g • standard R K ι).isFullLattice (nonZeroDivisors R)
  obtain ⟨g, rfl, h⟩ := h
  rw [← diagGL_smul_standard, smul_smul] at h
  subst h
  -- The columns of `g`, and those of `g` rescaled by the powers of `ϖ`, are adapted bases.
  refine Submodule.latticeElementaryDivisors_eq_of_basis _ _ hϖ
    ((Pi.basisFun R ι).map (piEquivGLSmulStandard g))
    ((Pi.basisFun R ι).map (piEquivGLSmulStandard _)) a fun i ↦ ?_
  ext j
  simp [map_comp_single, mul_comm]

variable (hξ Λ Λ') in
/-- **Existence of the relative position.** Over a discrete valuation ring with uniformizer `ϖ`,
every two lattices are in some relative position. -/
theorem exists_hasRelativePosition (hϖ : Irreducible ϖ) :
    ∃ a : ι → ℤ, HasRelativePosition hξ a Λ Λ' := by
  let := IsFractionRing.toField R (K := K)
  obtain ⟨g, rfl⟩ := exists_GL_smul_standard_eq (nonZeroDivisors R) Λ
  obtain ⟨g', rfl⟩ := exists_GL_smul_standard_eq (nonZeroDivisors R) Λ'
  -- Number the coordinates and apply the Cartan decomposition of `GLₙ(K)`.
  let e := Fintype.equivFin ι
  obtain ⟨a, -, h⟩ := exists_monotone_mem_doubleCoset_diagGL_zpow hϖ hξ.unit_spec.symm
    (GeneralLinearGroup.reindex K e (g⁻¹ * g'))
  have h := GeneralLinearGroup.reindex_mem_doubleCoset_diagonal e.symm (algebraMap R K) h
  rw [← GeneralLinearGroup.symm_reindex, MulEquiv.symm_apply_apply] at h
  exact ⟨a ∘ e, hasRelativePosition_smul_standard_iff.mpr h⟩

variable (hξ) in
/-- **Relative positions in rank two.** Over a discrete valuation ring with uniformizer `ϖ`, every
two lattices are in relative position `(b + h, b)` for some `b ∈ ℤ` and `h ∈ ℕ`. -/
theorem exists_hasRelativePosition_fin_two (Λ Λ' : ProjectiveLattice R K (Fin 2 → K))
    (hϖ : Irreducible ϖ) : ∃ (b : ℤ) (h : ℕ), HasRelativePosition hξ ![b + h, b] Λ Λ' := by
  obtain ⟨a, ha⟩ := exists_hasRelativePosition hξ Λ Λ' hϖ
  obtain h | h := le_total (a 1) (a 0)
  · refine ⟨a 1, (a 0 - a 1).toNat, ?_⟩
    rwa [show ![a 1 + ((a 0 - a 1).toNat : ℤ), a 1] = a from
      funext fun i ↦ by fin_cases i <;> simp [h]]
  · refine ⟨a 0, (a 1 - a 0).toNat, ?_⟩
    rwa [show ![a 0 + ((a 1 - a 0).toNat : ℤ), a 0] = a ∘ Equiv.swap 0 1 from
      funext fun i ↦ by fin_cases i <;> simp [h], hasRelativePosition_comp_perm_iff]

/-- Over a discrete valuation ring with uniformizer `ϖ`, two lattices are in relative position `a`
exactly when their elementary divisors are the entries of `a`. -/
theorem hasRelativePosition_iff_latticeElementaryDivisors_eq {K : Type*} [Field K] [Algebra R K]
    [IsFractionRing R K] {hξ : IsUnit (algebraMap R K ϖ)}
    {Λ Λ' : ProjectiveLattice R K (ι → K)} (hϖ : Irreducible ϖ) :
    haveI := Λ.isFullLattice (nonZeroDivisors R)
    haveI := Λ'.isFullLattice (nonZeroDivisors R)
    HasRelativePosition hξ a Λ Λ' ↔
      Λ.toSubmodule.latticeElementaryDivisors K Λ'.toSubmodule = Finset.univ.val.map a := by
  refine ⟨fun h ↦ h.latticeElementaryDivisors_eq hϖ, fun h ↦ ?_⟩
  obtain ⟨b, hb⟩ := exists_hasRelativePosition hξ Λ Λ' hϖ
  obtain ⟨σ, rfl⟩ :=
    Function.exists_perm_of_map_univ_eq (h.symm.trans (hb.latticeElementaryDivisors_eq hϖ))
  exact (hasRelativePosition_comp_perm_iff σ).mpr hb

/-- Over a discrete valuation ring with uniformizer `ϖ`, two lattices are in relative position at
most `μ` exactly when their elementary divisors are bounded by `μ`. -/
theorem hasRelativePositionLE_iff_isTypeLE {K : Type*} [Field K] [Algebra R K]
    [IsFractionRing R K] {hξ : IsUnit (algebraMap R K ϖ)}
    {Λ Λ' : ProjectiveLattice R K (ι → K)} (hϖ : Irreducible ϖ) :
    haveI := Λ.isFullLattice (nonZeroDivisors R)
    haveI := Λ'.isFullLattice (nonZeroDivisors R)
    HasRelativePositionLE hξ μ Λ Λ' ↔ Λ.toSubmodule.IsTypeLE K Λ'.toSubmodule μ := by
  simp only [hasRelativePositionLE_iff, Submodule.isTypeLE_iff,
    hasRelativePosition_iff_latticeElementaryDivisors_eq hϖ]

/-- **The relative position descends along extensions of discrete valuation rings** `R → R'`,
ramified or not, and for exponents of any element `ϖ` that is invertible in `K`: two lattices in
`Kⁿ` are in relative position `b` as soon as their base changes to `R'` are. -/
theorem hasRelativePosition_baseChange_iff {R' K' : Type*} [CommRing R'] [IsDomain R']
    [IsDiscreteValuationRing R'] [CommRing K'] [Algebra R' K'] [IsFractionRing R' K']
    [Algebra R R'] [Algebra K K'] [Algebra R K'] [IsScalarTower R K K'] [IsScalarTower R R' K']
    (S : Submonoid R) [IsLocalization S K] [IsLocalization (Algebra.algebraMapSubmonoid R' S) K']
    {hξ' : IsUnit (algebraMap R' K' (algebraMap R R' ϖ))} :
    HasRelativePosition hξ' b (Λ.baseChange R' S (.finitePow ι (.linearMap K K')))
      (Λ'.baseChange R' S (.finitePow ι (.linearMap K K'))) ↔ HasRelativePosition hξ b Λ Λ' := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.baseChange S hξ'⟩
  let := IsFractionRing.toField R (K := K)
  let := IsFractionRing.toField R' (K := K')
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible R
  obtain ⟨π', hπ'⟩ := IsDiscreteValuationRing.exists_irreducible R'
  have hπK : IsUnit (algebraMap R K π) := by simpa using hπ.ne_zero
  have hπK' : IsUnit (algebraMap R' K' π') := by simpa using hπ'.ne_zero
  have hπ₀ : IsUnit (algebraMap R' K' (algebraMap R R' π)) := by
    rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply R K K']
    exact hπK.map _
  obtain ⟨d, hd⟩ := IsDiscreteValuationRing.associated_pow_irreducible
    (fun h ↦ by simp [h] at hξ : ϖ ≠ 0) hπ
  obtain ⟨e, he⟩ := IsDiscreteValuationRing.associated_pow_irreducible
    (fun h ↦ by simp [h] at hπ₀ : algebraMap R R' π ≠ 0) hπ'
  have he₀ : e ≠ 0 := by
    rintro rfl
    exact hπ.not_isUnit_algebraMap_of_isLocalization (IsDiscreteValuationRing.not_isField R') S K'
      (associated_one_iff_isUnit.mp (by simpa using he))
  obtain ⟨a, ha⟩ := exists_hasRelativePosition hπK Λ Λ' hπ
  have hd' : Associated (algebraMap R R' ϖ) (algebraMap R R' π ^ d) := by
    simpa using hd.map (algebraMap R R')
  rw [hasRelativePosition_congr_of_associated_pow hd' (hξ := hπ₀),
    hasRelativePosition_congr_of_associated_pow he (hξ := hπK')] at h
  have ha' := (hasRelativePosition_congr_of_associated_pow he (hξ := hπK')).mp (ha.baseChange S hπ₀)
  obtain ⟨σ, hσ⟩ := ha'.exists_perm h hπ'.not_isUnit
  rw [hasRelativePosition_congr_of_associated_pow hd (hξ := hπK)]
  exact (ha.hasRelativePosition_iff_exists_perm hπ.not_isUnit).mpr
    ⟨σ, smul_right_injective _ he₀ hσ⟩

/-- **The bound on the relative position descends along extensions of discrete valuation rings**
`R → R'`, ramified or not: two lattices in `Kⁿ` are in relative position at most `b` as soon as
their base changes to `R'` are. -/
theorem hasRelativePositionLE_baseChange_iff {R' K' : Type*} [CommRing R'] [IsDomain R']
    [IsDiscreteValuationRing R'] [CommRing K'] [Algebra R' K'] [IsFractionRing R' K']
    [Algebra R R'] [Algebra K K'] [Algebra R K'] [IsScalarTower R K K'] [IsScalarTower R R' K']
    (S : Submonoid R) [IsLocalization S K] [IsLocalization (Algebra.algebraMapSubmonoid R' S) K']
    {hξ' : IsUnit (algebraMap R' K' (algebraMap R R' ϖ))} :
    HasRelativePositionLE hξ' b (Λ.baseChange R' S (.finitePow ι (.linearMap K K')))
      (Λ'.baseChange R' S (.finitePow ι (.linearMap K K'))) ↔
        HasRelativePositionLE hξ b Λ Λ' :=
  exists_congr fun _ ↦ and_congr_left' (hasRelativePosition_baseChange_iff S)

/-- Over a discrete valuation ring with maximal ideal `𝔪`, if `Λ` and `Λ'` are in a natural relative
position `a`, then `Λ ⧸ Λ'` is `∏ᵢ R ⧸ 𝔪 ^ aᵢ`. -/
private theorem HasRelativePosition.nonempty_relQuotient_equiv_maximalIdeal {a : ι → ℕ}
    (h : HasRelativePosition hξ (fun i ↦ (a i : ℤ)) Λ Λ') (hϖ : Irreducible ϖ) :
    Nonempty (RelQuotient Λ Λ' ≃ₗ[R] ∀ i, R ⧸ IsLocalRing.maximalIdeal R ^ a i) :=
  h.nonempty_relQuotient_equiv.map fun e ↦ e.trans (hϖ.piQuotientSpanPowEquiv a)

/-- **Bounded relative position and the quotient.** Over a discrete valuation ring with maximal
ideal `𝔪`, let `Λ' ⊆ Λ` with `Λ ⧸ Λ' ≅ ∏ₗ R ⧸ 𝔪 ^ νₗ`. For natural `μ`, the lattices are in
relative position at most `μ` exactly when `∑ᵢ μᵢ = ∑ₗ νₗ` and
`∑ᵢ min k μᵢ ≤ ∑ₗ min k νₗ` for all `k`. -/
theorem hasRelativePositionLE_natCast_iff_sum_min_le (hϖ : Irreducible ϖ) (hΛ : Λ' ≤ Λ)
    {μ : ι → ℕ} {κ : Type*} [Fintype κ] {ν : κ → ℕ}
    (f : RelQuotient Λ Λ' ≃ₗ[R] ∀ l, R ⧸ IsLocalRing.maximalIdeal R ^ ν l) :
    HasRelativePositionLE hξ (fun i ↦ (μ i : ℤ)) Λ Λ' ↔
      ∑ i, μ i = ∑ l, ν l ∧ ∀ k, ∑ i, min k (μ i) ≤ ∑ l, min k (ν l) := by
  obtain ⟨a, ha⟩ := exists_hasRelativePosition hξ Λ Λ' hϖ
  lift a to ι → ℕ using (ha.ge_iff_nonneg hϖ.not_isUnit).mp hΛ
  obtain ⟨e'⟩ := ha.nonempty_relQuotient_equiv_maximalIdeal hϖ
  -- Both `f` and `e'` decompose `Λ ⧸ Λ'`, and the condition on the truncated sums depends only on
  -- this module: it says that a Demazure filtration of type `μ` exists. So `a` may replace `ν`.
  rw [ha.hasRelativePositionLE_iff_majorizes hϖ.not_isUnit,
    ← Ideal.DemazureFiltration.nonempty_iff_sum_min_le f,
    Ideal.DemazureFiltration.nonempty_iff_sum_min_le e', eq_comm]
  exact majorizes_natCast_iff_forall_sum_min_le

/-- Over a discrete valuation ring, the standard lattice and `Λ` are in relative position at most
a natural `μ` exactly when `Λ` has quotient type at most `μ`. -/
theorem hasRelativePositionLE_standard_natCast_iff (hϖ : Irreducible ϖ) {μ : ι → ℕ} :
    HasRelativePositionLE hξ (fun i ↦ (μ i : ℤ)) (standard R K ι) Λ ↔
      Λ.HasQuotientTypeLE μ :=
  let := IsFractionRing.toField R (K := K)
  (hasRelativePositionLE_iff_isTypeLE hϖ).trans isTypeLE_standard_iff_hasQuotientTypeLE

/-- Over a discrete valuation ring, the standard lattice and `Λ` are in a natural relative position
`μ` exactly when `Λ` has quotient type `μ`. -/
theorem hasRelativePosition_standard_natCast_iff (hϖ : Irreducible ϖ) {μ : ι → ℕ} :
    HasRelativePosition hξ (fun i ↦ (μ i : ℤ)) (standard R K ι) Λ ↔ Λ.HasQuotientType μ := by
  refine ⟨fun h ↦ hasQuotientType_iff.mpr
    ⟨h.hasRelativePositionLE.ge fun _ ↦ Int.natCast_nonneg _,
      h.nonempty_relQuotient_equiv_maximalIdeal hϖ⟩, fun h ↦ ?_⟩
  -- The position `a` is majorized by `μ`, and the quotient shows that it also majorizes `μ`.
  obtain ⟨a, ha, haμ⟩ :=
    (hasRelativePositionLE_standard_natCast_iff (hξ := hξ) hϖ).mpr h.hasQuotientTypeLE
  lift a to ι → ℕ using haμ.le_apply fun _ ↦ Int.natCast_nonneg _
  obtain ⟨hΛ, ⟨f⟩⟩ := hasQuotientType_iff.mp h
  obtain ⟨hsum, hmin⟩ :=
    (hasRelativePositionLE_natCast_iff_sum_min_le hϖ hΛ f).mp ha.hasRelativePositionLE
  exact (ha.hasRelativePosition_iff_exists_perm hϖ.not_isUnit).mpr
    (majorizes_both_iff_exists_perm.mp
      ⟨haμ, majorizes_natCast_iff_forall_sum_min_le.mpr ⟨hsum.symm, hmin⟩⟩)

/-- **Triangle inequality for relative positions.** Over a discrete valuation ring with uniformizer
`ϖ`, if `Λ` and `Λ'` are in relative position at most `μ`, and `Λ'` and `Λ''` at most `ν`, then `Λ`
and `Λ''` are in relative position at most `μ + ν`, provided `μ` and `ν` are ordered the same way,
for example both dominant. Without this condition the bound fails: for `μ = (1, 0)` and
`ν = (0, 1)` both steps can multiply the same basis vector by `ϖ`. -/
theorem HasRelativePositionLE.trans (h : HasRelativePositionLE hξ μ Λ Λ')
    (h' : HasRelativePositionLE hξ ν Λ' Λ'') (hϖ : Irreducible ϖ) (hμν : Monovary μ ν) :
    HasRelativePositionLE hξ (μ + ν) Λ Λ'' := by
  let := IsFractionRing.toField R (K := K)
  obtain ⟨a, ha, haμ⟩ := hasRelativePositionLE_iff.mp h
  obtain ⟨b, hb, hbν⟩ := hasRelativePositionLE_iff.mp h'
  obtain ⟨c, hc⟩ := exists_hasRelativePosition hξ Λ Λ'' hϖ
  refine hasRelativePositionLE_iff.mpr ⟨c, hc, ?_⟩
  obtain ⟨g, rfl⟩ := exists_GL_smul_standard_eq (nonZeroDivisors R) Λ
  obtain ⟨g', rfl⟩ := exists_GL_smul_standard_eq (nonZeroDivisors R) Λ'
  obtain ⟨g'', rfl⟩ := exists_GL_smul_standard_eq (nonZeroDivisors R) Λ''
  rw [hasRelativePosition_smul_standard_iff] at ha hb hc
  -- After numbering the coordinates, the positions are permutations of the Cartan exponents.
  let e := Fintype.equivFin ι
  have key {x : GL ι K} {d : ι → ℤ}
      (hd : x ∈ doubleCoset (GeneralLinearGroup.diagonal fun i ↦ hξ.unit ^ d i)
        (GeneralLinearGroup.map (n := ι) (algebraMap R K)).range
        (GeneralLinearGroup.map (n := ι) (algebraMap R K)).range) :
      (GeneralLinearGroup.reindex K e x).cartanExponents R =
        (d ∘ e.symm) ∘ Tuple.sort (d ∘ e.symm) :=
    GeneralLinearGroup.cartanExponents_eq_comp_sort_of_mem_doubleCoset hϖ hξ.unit_spec.symm
      (GeneralLinearGroup.reindex_mem_doubleCoset_diagonal e (algebraMap R K) hd)
  have h := GeneralLinearGroup.majorizes_cartanExponents_mul (R := R)
    (GeneralLinearGroup.reindex K e (g⁻¹ * g')) (GeneralLinearGroup.reindex K e (g'⁻¹ * g''))
  rw [← map_mul, show g⁻¹ * g' * (g'⁻¹ * g'') = g⁻¹ * g'' by group, key ha, key hb, key hc] at h
  rw [← majorizes_comp_equiv_iff e.symm, ← majorizes_comp_perm_left_iff (Tuple.sort (c ∘ e.symm))]
  refine h.trans (Majorizes.add_of_monovary ?_ ?_ (hμν.comp_right e.symm))
  · exact (majorizes_comp_perm_left_iff _).mpr ((majorizes_comp_equiv_iff e.symm).mpr haμ)
  · exact (majorizes_comp_perm_left_iff _).mpr ((majorizes_comp_equiv_iff e.symm).mpr hbν)

/-- **The end points of a bounded chain.** Over a discrete valuation ring with uniformizer `ϖ`, if
the `j`-th step of a chain of lattices has relative position at most `μ j`, and the bounds are
ordered the same way, then the end points are in relative position at most `∑ j, μ j`. -/
theorem hasRelativePositionLE_of_chain {m : ℕ} {μ : Fin m → ι → ℤ}
    {Λ : Fin (m + 1) → ProjectiveLattice R K (ι → K)}
    (h : ∀ j, HasRelativePositionLE hξ (μ j) (Λ j.castSucc) (Λ j.succ)) (hϖ : Irreducible ϖ)
    (hμ : Pairwise fun i j ↦ Monovary (μ i) (μ j)) :
    HasRelativePositionLE hξ (∑ j, μ j) (Λ 0) (Λ (Fin.last m)) := by
  induction m with
  | zero => simp [hasRelativePosition_zero_iff (nonZeroDivisors R)]
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    refine (ih (Λ := Λ ∘ Fin.castSucc) (fun j ↦ h j.castSucc)
      (hμ.comp_of_injective (Fin.castSucc_injective m))).trans (h (Fin.last m)) hϖ ?_
    exact Finset.sum_induction _ (Monovary · (μ (Fin.last m))) (fun _ _ ↦ Monovary.add_left)
      (monovary_const_left _ _) fun j _ ↦ hμ (Fin.castSucc_ne_last j)

end Fintype

variable (hξ) in
/-- Over a discrete valuation ring with uniformizer `ϖ`, two lattices in `Kⁿ` are in relative
position `a` for some monotone `a`. -/
theorem exists_monotone_hasRelativePosition {n : ℕ} (Λ Λ' : ProjectiveLattice R K (Fin n → K))
    (hϖ : Irreducible ϖ) : ∃ a : Fin n → ℤ, Monotone a ∧ HasRelativePosition hξ a Λ Λ' :=
  let ⟨a, ha⟩ := exists_hasRelativePosition hξ Λ Λ' hϖ
  ⟨a ∘ Tuple.sort a, Tuple.monotone_sort a, (hasRelativePosition_comp_perm_iff _).mpr ha⟩

end DiscreteValuationRing

end TauCeti.ProjectiveLattice

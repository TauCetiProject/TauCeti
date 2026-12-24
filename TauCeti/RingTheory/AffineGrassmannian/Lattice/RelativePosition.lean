/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Order.BigOperators.Majorization
public import TauCeti.RingTheory.AffineGrassmannian.Lattice.Cartan
public import TauCeti.RingTheory.AffineGrassmannian.Lattice.QuotientType
public import TauCeti.Algebra.Module.Lattice.ElementaryDivisors
import TauCeti.Algebra.BigOperators.ZPow
import TauCeti.Data.Fintype.Fiber
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map

/-!
# The relative position of two lattices

Let `B` be a commutative ring, `K` a `B`-algebra with `B → K` injective, and `ξ ∈ B` an element
that becomes a unit in `K`. For `a : n → ℤ`, two lattices `Λ, Λ' ⊆ Kⁿ` are in *relative position*
`a` (`TauCeti.ProjectiveLattice.HasRelativePosition`) when one element `g ∈ GLₙ(K)` carries the
standard lattice to `Λ` and the lattice `diag(ξ^a) Bⁿ` to `Λ'`. Equivalently `Λ` has a basis
`e` such that `ξ ^ aᵢ eᵢ` is a basis of `Λ'`. For `Λ = g Bⁿ` and `Λ' = g' Bⁿ` this says that
`g⁻¹ g'` lies in the double coset `GLₙ(B) diag(ξ^a) GLₙ(B)`
(`TauCeti.ProjectiveLattice.hasRelativePosition_smul_standard_iff`). The relation is invariant
under `GLₙ(K)`, under permuting `a`, and under base change of lattices along ring maps. Rescaling
`Λ'` by `ξ ^ m` adds `m` to every exponent. If `a` is natural, the quotient `Λ ⧸ Λ'` is
`∏ B ⧸ (ξ ^ aᵢ)`.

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
* `TauCeti.ProjectiveLattice.HasRelativePosition.exists_det_eq`: the determinants of the two
  frames differ by a unit times `ξ ^ ∑ᵢ aᵢ`.
* `TauCeti.ProjectiveLattice.HasRelativePosition.awayNatCastBaseChange`,
  `TauCeti.ProjectiveLattice.HasRelativePositionLE.awayNatCastBaseChange`: invariance under base
  change of lattices in `B[1/m]ⁿ`.
* `TauCeti.ProjectiveLattice.exists_monotone_hasRelativePosition`,
  `TauCeti.ProjectiveLattice.HasRelativePosition.exists_perm`: over a discrete valuation ring the
  relative position exists and is unique up to permutation.
* `TauCeti.ProjectiveLattice.hasRelativePosition_iff_latticeElementaryDivisors_eq`: it is given by
  the elementary divisors.
* `TauCeti.ProjectiveLattice.hasRelativePosition_iff_forall_not_hasRelativePositionLE`: the exact
  relative position in terms of the bounded ones.
* `TauCeti.ProjectiveLattice.hasRelativePositionLE_natCast_iff_sum_min_le`,
  `TauCeti.ProjectiveLattice.hasRelativePositionLE_standard_natCast_iff`: comparison with the type
  of the quotient.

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

/-- Rescaling the second lattice by `ξ ^ m` adds `m` to every exponent of the relative position. -/
theorem hasRelativePosition_scalar_smul_iff (m : ℤ) :
    HasRelativePosition hξ (fun i ↦ a i + m) Λ
      (GeneralLinearGroup.scalar n (hξ.unit ^ m) • Λ') ↔ HasRelativePosition hξ a Λ Λ' := by
  have key (g : GL n K) : g • diagonal (fun i ↦ a i + m) hξ =
      GeneralLinearGroup.scalar n (hξ.unit ^ m) • g • diagonal a hξ := by
    rw [smul_smul, GeneralLinearGroup.scalar_commute, mul_smul, ← diagGL_const,
      diagGL_smul_diagonal]
    congr 2
    exact funext fun i ↦ add_comm _ _
  simp only [hasRelativePosition_iff, key, smul_left_cancel_iff]

/-- The relative position is only defined up to permutation of the exponents. -/
@[simp]
theorem hasRelativePosition_comp_perm_iff (σ : Equiv.Perm n) :
    HasRelativePosition hξ (a ∘ σ) Λ Λ' ↔ HasRelativePosition hξ a Λ Λ' := by
  suffices H : ∀ (a : n → ℤ) (σ : Equiv.Perm n), HasRelativePosition hξ a Λ Λ' →
      HasRelativePosition hξ (a ∘ σ) Λ Λ' by
    refine ⟨fun h ↦ ?_, H a σ⟩
    simpa [Function.comp_assoc] using H _ σ⁻¹ h
  rintro a σ ⟨g, rfl, rfl⟩
  -- The matrix `P` permuting the coordinates fixes the standard lattice and permutes exponents.
  let P : GL n K := GeneralLinearGroup.toLin.symm
    ((LinearMap.GeneralLinearGroup.generalLinearEquiv K _).symm
      (LinearEquiv.funCongrLeft K K σ.symm))
  have hP (Λ : ProjectiveLattice B K (n → K)) (y : n → K) : y ∈ P • Λ ↔ y ∘ σ ∈ Λ := by
    rw [GL_smul_def, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply, mem_map]
    rfl
  refine ⟨g * P, ?_, ?_⟩
  · rw [mul_smul]
    congr 1
    ext y
    rw [hP, mem_standard, mem_standard]
    exact (σ.surjective.forall (p := fun i ↦ y i ∈ Set.range (algebraMap B K))).symm
  · rw [mul_smul]
    congr 1
    ext y
    rw [hP, mem_diagonal, mem_diagonal]
    exact (σ.surjective.forall
      (p := fun i ↦ ∃ b : B, y i = ((hξ.unit ^ a i : Kˣ) : K) * algebraMap B K b)).symm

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

/-- If `Λ` and `Λ'` are in relative position `a` for natural `a`, then `Λ' ⊆ Λ`
(`TauCeti.ProjectiveLattice.HasRelativePositionLE.le`) and `Λ ⧸ Λ' ≅ ∏ B ⧸ (ξ ^ aᵢ)`. -/
theorem HasRelativePosition.nonempty_relQuotient_equiv {a : n → ℕ}
    (h : HasRelativePosition hξ (fun i ↦ (a i : ℤ)) Λ Λ') :
    Nonempty (RelQuotient Λ Λ' ≃ₗ[B] ∀ i, B ⧸ Ideal.span {ξ ^ a i}) := by
  obtain ⟨g, rfl, rfl⟩ := h
  rw [GL_smul_def, GL_smul_def]
  exact ⟨(relQuotientMapEquiv _ _ _).symm.trans (relQuotientDiagonalEquiv a hξ)⟩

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
  obtain ⟨g, rfl, rfl⟩ := h
  exact ⟨GeneralLinearGroup.map (Localization.awayNatCastMap m f) g,
    by rw [awayNatCastBaseChange_GL_smul, awayNatCastBaseChange_standard],
    by rw [awayNatCastBaseChange_GL_smul, awayNatCastBaseChange_diagonal]⟩

/-- **Bounded relative position.** For `μ : n → ℤ`, the lattices `Λ` and `Λ'` are in relative
position at most `μ` when they are in relative position `a` for some `a` majorized by `μ`. For
monotone `a` and `μ` this is the dominance order `a ≤ μ`. -/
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

/-- If the bound has nonnegative entries, the second lattice is contained in the first. -/
theorem HasRelativePositionLE.le (h : HasRelativePositionLE hξ μ Λ Λ') (hμ : 0 ≤ μ) : Λ' ≤ Λ := by
  obtain ⟨_, ⟨g, rfl, rfl⟩, haμ⟩ := h
  rw [ProjectiveLattice.smul_le_smul_iff, ← diagonal_zero hξ]
  refine diagonal_antitone hξ fun i ↦ ?_
  -- The positive parts of the exponents have at most the total of `μ`, which is their total.
  have h0 := weaklyMajorizes_iff_forall_sum_max_sub_le _ _ |>.mp haμ.weaklyMajorizes 0
  simp only [sub_zero] at h0
  rw [Finset.sum_congr rfl fun i _ ↦ max_eq_left (by exact hμ i : (0 : ℤ) ≤ μ i), ← haμ.sum] at h0
  have := (Finset.sum_eq_sum_iff_of_le fun i _ ↦ le_max_left _ (0 : ℤ)).mp
    (le_antisymm (Finset.sum_le_sum fun i _ ↦ le_max_left _ _) h0) i (Finset.mem_univ i)
  exact this.symm ▸ le_max_right _ _

/-- Translating both lattices by `g ∈ GLₙ(K)` does not change whether their relative position is
at most `μ`. -/
@[simp]
theorem hasRelativePositionLE_smul_iff (g : GL n K) :
    HasRelativePositionLE hξ μ (g • Λ) (g • Λ') ↔ HasRelativePositionLE hξ μ Λ Λ' := by
  simp only [hasRelativePositionLE_iff, hasRelativePosition_smul_iff]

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

end Basic

section DiscreteValuationRing

variable {R K : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [CommRing K]
  [Algebra R K] [IsFractionRing R K] {ϖ : R} {hξ : IsUnit (algebraMap R K ϖ)}

section Fintype

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {a b : ι → ℤ}
  {Λ Λ' : ProjectiveLattice R K (ι → K)}

/-- Over a discrete valuation ring with uniformizer `ϖ`, the exponents of a relative position are
the elementary divisors of the pair of lattices. -/
theorem HasRelativePosition.latticeElementaryDivisors_eq {K : Type*} [Field K] [Algebra R K]
    [IsFractionRing R K] {hξ : IsUnit (algebraMap R K ϖ)} {Λ Λ' : ProjectiveLattice R K (ι → K)}
    (h : HasRelativePosition hξ a Λ Λ')
    (hϖ : Irreducible ϖ) :
    haveI := Λ.isFullLattice (nonZeroDivisors R)
    haveI := Λ'.isFullLattice (nonZeroDivisors R)
    Λ.toSubmodule.latticeElementaryDivisors K Λ'.toSubmodule = Finset.univ.val.map a := by
  have := Λ.isFullLattice (nonZeroDivisors R)
  have := Λ'.isFullLattice (nonZeroDivisors R)
  obtain ⟨g, rfl, rfl⟩ := h
  -- The columns of `g` form a basis of `g • R^ι`.
  have hspan (g : GL ι K) : Submodule.span R (Set.range fun i ↦ g.val *ᵥ Pi.single i 1) =
      (g • standard R K ι).toSubmodule := by
    rw [toSubmodule_GL_smul, toSubmodule_standard_eq_span, Submodule.map_span, ← Set.range_comp]
    rfl
  refine Submodule.latticeElementaryDivisors_eq_of_linearIndependent
    (v := fun i ↦ g.val *ᵥ Pi.single i 1) ?_ (hspan g) hϖ a ?_
  · simpa [Function.comp_def] using (Pi.basisFun K ι).linearIndependent.map' g.val.mulVecLin
      (LinearMap.ker_eq_bot.mpr (mulVec_injective_of_isUnit g.isUnit))
  · rw [← diagGL_smul_standard, smul_smul, ← hspan]
    congr 2
    ext i j
    simp [mul_comm]

/-- **Uniqueness of the relative position.** Over a discrete valuation ring, the relative position
of two lattices is unique up to permutation. -/
theorem HasRelativePosition.exists_perm (ha : HasRelativePosition hξ a Λ Λ')
    (hb : HasRelativePosition hξ b Λ Λ') (hϖ : Irreducible ϖ) :
    ∃ σ : Equiv.Perm ι, a = b ∘ σ :=
  let := IsFractionRing.toField R (K := K)
  let ⟨σ, hσ⟩ := Function.exists_perm_of_map_univ_eq
    ((ha.latticeElementaryDivisors_eq hϖ).symm.trans (hb.latticeElementaryDivisors_eq hϖ))
  ⟨σ, hσ.symm⟩

/-- Over a discrete valuation ring, the relative positions of `Λ` and `Λ'` are the permutations of
any one of them. -/
theorem HasRelativePosition.iff_exists_perm (ha : HasRelativePosition hξ a Λ Λ')
    (hϖ : Irreducible ϖ) :
    HasRelativePosition hξ b Λ Λ' ↔ ∃ σ : Equiv.Perm ι, a = b ∘ σ := by
  refine ⟨fun hb ↦ ha.exists_perm hb hϖ, ?_⟩
  rintro ⟨σ, rfl⟩
  exact (hasRelativePosition_comp_perm_iff σ).mp ha

/-- Over a discrete valuation ring, if `Λ` and `Λ'` are in relative position `a`, they are in
relative position at most `b` exactly when `a` is majorized by `b`. -/
theorem HasRelativePosition.hasRelativePositionLE_iff_majorizes
    (ha : HasRelativePosition hξ a Λ Λ') (hϖ : Irreducible ϖ) :
    HasRelativePositionLE hξ b Λ Λ' ↔ Majorizes a b := by
  refine ⟨?_, fun h ↦ ⟨a, ha, h⟩⟩
  rintro ⟨c, hc, hcb⟩
  obtain ⟨σ, rfl⟩ := ha.exists_perm hc hϖ
  exact (majorizes_comp_perm_left_iff σ).mpr hcb

/-- Over a discrete valuation ring, two lattices are in relative position zero exactly when they
are equal. -/
@[simp]
theorem hasRelativePosition_zero_iff :
    HasRelativePosition hξ (0 : ι → ℤ) Λ Λ' ↔ Λ = Λ' := by
  constructor
  · rintro ⟨g, rfl, rfl⟩
    rw [diagonal_zero]
  · rintro rfl
    obtain ⟨g, rfl⟩ := exists_GL_smul_standard_eq (nonZeroDivisors R) Λ
    exact ⟨g, rfl, by rw [diagonal_zero]⟩

end Fintype

variable {n : ℕ} {a μ : Fin n → ℤ} {Λ Λ' : ProjectiveLattice R K (Fin n → K)}

variable (hξ Λ Λ') in
/-- **Existence of the relative position.** Over a discrete valuation ring with uniformizer `ϖ`,
two lattices in `Kⁿ` are in relative position `a` for some monotone `a`. -/
theorem exists_monotone_hasRelativePosition (hϖ : Irreducible ϖ) :
    ∃ a : Fin n → ℤ, Monotone a ∧ HasRelativePosition hξ a Λ Λ' := by
  let := IsFractionRing.toField R (K := K)
  obtain ⟨h, rfl⟩ := exists_GL_smul_standard_eq (nonZeroDivisors R) Λ
  obtain ⟨a, ha, g, hg⟩ := exists_monotone_map_smul_diagonal_eq hϖ hξ (h⁻¹ • Λ')
  refine ⟨a, ha, h * GeneralLinearGroup.map (algebraMap R K) g, mul_map_smul_standard _ _, ?_⟩
  rw [mul_smul, hg, smul_inv_smul]

/-- Over a discrete valuation ring with uniformizer `ϖ`, two lattices are in relative position `a`
exactly when their elementary divisors are the entries of `a`. -/
theorem hasRelativePosition_iff_latticeElementaryDivisors_eq {K : Type*} [Field K] [Algebra R K]
    [IsFractionRing R K] {hξ : IsUnit (algebraMap R K ϖ)}
    {Λ Λ' : ProjectiveLattice R K (Fin n → K)} (hϖ : Irreducible ϖ) :
    haveI := Λ.isFullLattice (nonZeroDivisors R)
    haveI := Λ'.isFullLattice (nonZeroDivisors R)
    HasRelativePosition hξ a Λ Λ' ↔
      Λ.toSubmodule.latticeElementaryDivisors K Λ'.toSubmodule = Finset.univ.val.map a := by
  refine ⟨fun h ↦ h.latticeElementaryDivisors_eq hϖ, fun h ↦ ?_⟩
  obtain ⟨b, -, hb⟩ := exists_monotone_hasRelativePosition hξ Λ Λ' hϖ
  obtain ⟨σ, rfl⟩ :=
    Function.exists_perm_of_map_univ_eq (h.symm.trans (hb.latticeElementaryDivisors_eq hϖ))
  exact (hasRelativePosition_comp_perm_iff σ).mpr hb

/-- **Exact relative position from the bounded ones.** Over a discrete valuation ring, two lattices
are in relative position `μ` exactly when they are in relative position at most `μ` but not at
most any `ν` strictly majorized by `μ`. -/
theorem hasRelativePosition_iff_forall_not_hasRelativePositionLE (hϖ : Irreducible ϖ) :
    HasRelativePosition hξ μ Λ Λ' ↔ HasRelativePositionLE hξ μ Λ Λ' ∧
      ∀ ν, Majorizes ν μ → ¬ Majorizes μ ν → ¬ HasRelativePositionLE hξ ν Λ Λ' := by
  refine ⟨fun h ↦ ⟨h.hasRelativePositionLE, fun ν _ hν hle ↦
    hν ((h.hasRelativePositionLE_iff_majorizes hϖ).mp hle)⟩, ?_⟩
  rintro ⟨⟨a, ha, haμ⟩, h⟩
  have hμa : Majorizes μ a := by
    by_contra hμa
    exact h a haμ hμa ha.hasRelativePositionLE
  exact (ha.iff_exists_perm hϖ).mpr (majorizes_both_iff_exists_perm.mp ⟨haμ, hμa⟩)

/-- **Bounded relative position and the quotient.** Over a discrete valuation ring with maximal
ideal `𝔪`, let `Λ' ⊆ Λ` with `Λ ⧸ Λ' ≅ ∏ₗ R ⧸ 𝔪 ^ νₗ`. For natural `μ`, the lattices are in
relative position at most `μ` exactly when `∑ᵢ μᵢ = ∑ₗ νₗ` and
`∑ᵢ min k μᵢ ≤ ∑ₗ min k νₗ` for all `k`. -/
theorem hasRelativePositionLE_natCast_iff_sum_min_le (hϖ : Irreducible ϖ) (hΛ : Λ' ≤ Λ)
    {μ : Fin n → ℕ} {κ : Type*} [Fintype κ] {ν : κ → ℕ}
    (f : RelQuotient Λ Λ' ≃ₗ[R] ∀ l, R ⧸ IsLocalRing.maximalIdeal R ^ ν l) :
    HasRelativePositionLE hξ (fun i ↦ (μ i : ℤ)) Λ Λ' ↔
      ∑ i, μ i = ∑ l, ν l ∧ ∀ k, ∑ i, min k (μ i) ≤ ∑ l, min k (ν l) := by
  obtain ⟨a, -, ha⟩ := exists_monotone_hasRelativePosition hξ Λ Λ' hϖ
  have ha₀ : 0 ≤ a := by
    obtain ⟨g, rfl, rfl⟩ := ha
    rwa [ProjectiveLattice.smul_le_smul_iff, ← diagonal_zero hξ,
      diagonal_le_diagonal_iff hϖ.not_isUnit] at hΛ
  lift a to Fin n → ℕ using ha₀
  obtain ⟨e⟩ := HasRelativePosition.nonempty_relQuotient_equiv ha
  have e' : RelQuotient Λ Λ' ≃ₗ[R] ∀ i, R ⧸ IsLocalRing.maximalIdeal R ^ a i :=
    e.trans (LinearEquiv.piCongrRight fun i ↦
      Submodule.quotEquivOfEq _ _ (by rw [hϖ.maximalIdeal_eq, Ideal.span_singleton_pow]))
  rw [ha.hasRelativePositionLE_iff_majorizes hϖ,
    ← Ideal.DemazureFiltration.nonempty_iff_sum_min_le f,
    Ideal.DemazureFiltration.nonempty_iff_sum_min_le e', eq_comm]
  exact majorizes_natCast_iff_forall_sum_min_le

/-- Over a discrete valuation ring, the standard lattice and `Λ` are in relative position at most
a natural `μ` exactly when `Λ` has quotient type at most `μ`. -/
theorem hasRelativePositionLE_standard_natCast_iff (hϖ : Irreducible ϖ) {μ : Fin n → ℕ} :
    HasRelativePositionLE hξ (fun i ↦ (μ i : ℤ)) (standard R K (Fin n)) Λ ↔
      Λ.HasQuotientTypeLE μ := by
  obtain ⟨ν, ⟨f⟩⟩ := exists_linearEquiv_relQuotient_standard (nonZeroDivisors R) Λ
  have key (h : Λ ≤ standard R K (Fin n)) := (hasRelativePositionLE_natCast_iff_sum_min_le
    (hξ := hξ) (μ := μ) hϖ h f).trans (hasQuotientTypeLE_iff_sum_min_le h f).symm
  exact ⟨fun h ↦ (key (h.le fun i ↦ Int.natCast_nonneg _)).mp h, fun h ↦ (key h.le_standard).mpr h⟩

end DiscreteValuationRing

end TauCeti.ProjectiveLattice

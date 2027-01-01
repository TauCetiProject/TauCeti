/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Coinvariants.CharTwist
public import TauCeti.RepresentationTheory.Smooth.CompactSupport
public import TauCeti.Topology.Algebra.Group.SmoothCharacter

/-!
# Equivariant distributions

Let a group `H` act on a space `X` by homeomorphisms, and let `χ : H →* kˣ` be a character. A
distribution `T` on `X`, that is, a linear form on the compactly supported locally constant
functions, is *`χ`-equivariant* if `T (h • f) = χ h • T f` for all `h` and `f`. The equivariant
distributions are the linear forms which vanish on the span of the functions `h • f - χ h • f`, here
called `TauCeti.eigendistributionKer X χ`. A statement about all equivariant distributions is thus a
statement about this subspace, in which no distribution appears.

## Main definitions

* `TauCeti.eigendistributionKer`: the span of the functions `h • f - χ h • f`.

## Main results

* `TauCeti.eigendistributionKer_le_iff`: a submodule contains this subspace if and only if it
  contains the functions `h • f - χ h • f`.
* `TauCeti.eigendistributionKer_le_ker_iff`: a linear map vanishes on this subspace if and only if
  it is `χ`-equivariant.
* `TauCeti.mem_eigendistributionKer_of_apply_eq`: over a field, it contains every function fixed by
  some `h` with `χ h ≠ 1`.
* `TauCeti.map_mem_eigendistributionKer`: functoriality.
* `TauCeti.map_coinvariantsKer_charTwist_inv_eq_eigendistributionKer`: it is the image of the
  corresponding subspace of any representation which maps onto the test functions.
* `TauCeti.congrLeftₗ_mem_eigendistributionKer`: a homeomorphism which intertwines the action with
  a twist of it preserving `χ` maps the subspace to itself.
* `TauCeti.eigendistributionKer_eq_top_of_not_isSmoothCharacter`: over a field, and for a continuous
  action of a topological group, the subspace is everything if the kernel of `χ` is not open.

## References

* I. N. Bernstein and A. V. Zelevinsky, *Representations of the group `GL(n,F)`, where `F` is a
  local non-Archimedean field*, Russian Math. Surveys 31 (1976), no. 3, 1–68, §§1 and 6.
-/

public section

open LocallyConstant MulAction Representation

namespace TauCeti

variable {k H X : Type*} [CommRing k] [Group H] [TopologicalSpace X] [MulAction H X]
  [ContinuousConstSMul H X]

variable (X) in
/-- The subspace of the test functions on `X` spanned by the functions `h • f - χ h • f`. A linear
map `T` on the test functions vanishes on it if and only if `T (h • f) = χ h • T f` for all `h` and
`f`; see `TauCeti.eigendistributionKer_le_ker_iff`. -/
def eigendistributionKer (χ : H →* kˣ) : Submodule k (compactlySupported k X k) :=
  Coinvariants.ker (charTwist χ⁻¹ (compactlySupportedRep k H X k))

variable {χ : H →* kˣ}

variable (X χ) in
/-- The eigendistribution kernel is the coinvariant kernel of the twist by `χ⁻¹` of the
representation on the test functions. -/
theorem eigendistributionKer_def : eigendistributionKer X χ =
    Coinvariants.ker (charTwist χ⁻¹ (compactlySupportedRep k H X k)) :=
  (rfl)

/-- The eigendistribution kernel is the span of the functions `h • f - χ h • f`: it lies in a
submodule `M` if and only if `M` contains all of them. -/
theorem eigendistributionKer_le_iff {M : Submodule k (compactlySupported k X k)} :
    eigendistributionKer X χ ≤ M ↔
      ∀ h f, compactlySupportedRep k H X k h f - (χ h : k) • f ∈ M := by
  rw [eigendistributionKer_def, coinvariantsKer_charTwist_inv_le_iff]

/-- The functions `h • f - χ h • f` lie in the eigendistribution kernel. -/
theorem apply_sub_smul_mem_eigendistributionKer (h : H) (f : compactlySupported k X k) :
    compactlySupportedRep k H X k h f - (χ h : k) • f ∈ eigendistributionKer X χ :=
  eigendistributionKer_le_iff.1 le_rfl h f

/-- Over a field, a test function fixed by some `h` with `χ h ≠ 1` lies in the eigendistribution
kernel. -/
theorem mem_eigendistributionKer_of_apply_eq {k : Type*} [Field k] {χ : H →* kˣ} {h : H}
    {f : compactlySupported k X k} (hf : compactlySupportedRep k H X k h f = f) (hχ : χ h ≠ 1) :
    f ∈ eigendistributionKer X χ :=
  eigendistributionKer_def X χ ▸ mem_coinvariantsKer_charTwist_inv_of_apply_eq hf hχ

/-- A linear map `T` on the test functions vanishes on the eigendistribution kernel if and only if
it is `χ`-equivariant, that is, `T (h • f) = χ h • T f` for all `h` and `f`. -/
theorem eigendistributionKer_le_ker_iff {M : Type*} [AddCommGroup M] [Module k M]
    {T : compactlySupported k X k →ₗ[k] M} :
    eigendistributionKer X χ ≤ LinearMap.ker T ↔
      ∀ h f, T (compactlySupportedRep k H X k h f) = χ h • T f := by
  simp [eigendistributionKer_le_iff, sub_eq_zero, Units.smul_def]

/-- Let `L` be a linear map from the test functions on `X` to those on `X'` with
`L (h • f) = θ h • L f`, where `χ' (θ h) = χ h`. Then `L` maps the eigendistribution kernel of `χ`
into that of `χ'`. -/
theorem map_mem_eigendistributionKer {H' X' : Type*} [Group H'] [TopologicalSpace X']
    [MulAction H' X'] [ContinuousConstSMul H' X'] {χ' : H' →* kˣ}
    {L : compactlySupported k X k →ₗ[k] compactlySupported k X' k} {θ : H → H'}
    (hL : ∀ h f, L (compactlySupportedRep k H X k h f) =
      compactlySupportedRep k H' X' k (θ h) (L f)) (hθ : ∀ h, χ' (θ h) = χ h)
    {f : compactlySupported k X k} (hf : f ∈ eigendistributionKer X χ) :
    L f ∈ eigendistributionKer X' χ' := by
  rw [eigendistributionKer_def] at hf ⊢
  exact coinvariantsKer_map_le _ (ρ' := charTwist χ'⁻¹ (compactlySupportedRep k H' X' k)) θ L
    (fun h f ↦ by simp [hL, hθ]) ⟨f, hf, rfl⟩

/-- Let `φ` be a surjective intertwining map from a representation `ρ` of `H` onto the test
functions on `X`. Then the eigendistribution kernel is the image of the coinvariant kernel of the
twist of `ρ` by `χ⁻¹`, that is, of the span of the vectors `ρ h v - χ h • v`. -/
theorem map_coinvariantsKer_charTwist_inv_eq_eigendistributionKer {V : Type*} [AddCommGroup V]
    [Module k V] {ρ : Representation k H V} {φ : IntertwiningMap ρ (compactlySupportedRep k H X k)}
    (hφ : Function.Surjective φ) :
    (Coinvariants.ker (charTwist χ⁻¹ ρ)).map φ.toLinearMap = eigendistributionKer X χ := by
  have : (IntertwiningMap.charTwistLinearEquiv χ⁻¹ φ).toLinearMap = φ.toLinearMap :=
    LinearMap.ext fun v ↦ by simp
  rw [eigendistributionKer_def, ← this]
  exact IntertwiningMap.map_coinvariantsKer_of_surjective _ (by simpa using hφ)

/-- Let `τ` be a homeomorphism of `X` with `τ (h • x) = θ h • τ x`, where `θ` preserves `χ`. Then
transport along `τ` maps the eigendistribution kernel to itself. -/
theorem congrLeftₗ_mem_eigendistributionKer {τ : X ≃ₜ X} {θ : H → H}
    (hτ : ∀ h x, τ (h • x) = θ h • τ x) (hθ : ∀ h, χ (θ h) = χ h) {f : compactlySupported k X k}
    (hf : f ∈ eigendistributionKer X χ) :
    compactlySupported.congrLeftₗ k k τ f ∈ eigendistributionKer X χ := by
  refine map_mem_eigendistributionKer (L := (compactlySupported.congrLeftₗ k k τ).toLinearMap)
    (fun h f ↦ compactlySupported.ext fun x ↦ ?_) hθ hf
  have : h⁻¹ • τ.symm x = τ.symm ((θ h)⁻¹ • x) := by
    rw [inv_smul_eq_iff, τ.symm_apply_eq, hτ, τ.apply_symm_apply, smul_inv_smul]
  simp [this]

/-- Let `k` be a field, and let the action be continuous. If the kernel of `χ` is not open, then the
eigendistribution kernel is the space of all test functions, so that zero is the only
`χ`-equivariant distribution on `X`. -/
theorem eigendistributionKer_eq_top_of_not_isSmoothCharacter {k H X : Type*} [Field k] [Group H]
    [TopologicalSpace H] [IsTopologicalGroup H] [TopologicalSpace X] [MulAction H X]
    [ContinuousSMul H X] {χ : H →* kˣ} (hχ : ¬ IsSmoothCharacter χ) :
    eigendistributionKer X χ = ⊤ := by
  refine eq_top_iff.2 fun f _ ↦ ?_
  -- some `h` with `χ h ≠ 1` fixes `f`
  obtain ⟨h, hhf, hh⟩ : ∃ h ∈ (compactlySupportedRep k H X k).stabilizer f, χ h ≠ 1 := by
    by_contra! h
    exact hχ (isSmoothCharacter_iff.2 (Subgroup.isOpen_mono h (IsSmooth.isOpen_stabilizer f)))
  exact mem_eigendistributionKer_of_apply_eq (mem_stabilizer.1 hhf) hh

end TauCeti

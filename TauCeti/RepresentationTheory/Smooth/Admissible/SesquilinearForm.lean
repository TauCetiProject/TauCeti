/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import TauCeti.Analysis.InnerProductSpace.PairingSpace
public import TauCeti.RepresentationTheory.InvariantForm.Hermitian
public import TauCeti.RepresentationTheory.Smooth.Admissible
public import TauCeti.Topology.Algebra.Group.Profinite.UnitProOrder
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.RepresentationTheory.Smooth.Admissible.IntertwiningMap
import TauCeti.RepresentationTheory.Smooth.Averaging
import TauCeti.RepresentationTheory.Smooth.Dual.SesquilinearForm

/-!
# Uniqueness of invariant sesquilinear forms on irreducible admissible representations

Let `ρ` be an irreducible admissible representation of a group `G` over an algebraically closed
field with an involution, for instance `ℂ`, and let `G` have a compact open subgroup of pro-order
invertible in the field. Then a nonzero invariant sesquilinear form `B` on `ρ` is unique up to a
scalar. It is nondegenerate, and pairing with it represents every linear form fixed by a small
compact open subgroup. Hence each invariant form is `(x, y) ↦ B (T x) y` for an endomorphism `T` of
`ρ`, which is a scalar by Schur's lemma.

## Main results

* `Representation.IsInvariantSesqForm.exists_eq_smul`: every invariant sesquilinear form on an
  irreducible admissible representation over an algebraically closed field is a multiple of a given
  nonzero one, if the group has a compact open subgroup of pro-order invertible in the field.
* `Representation.IsInvariantSesqForm.exists_pos_eq_smul`: over `ℂ`, two positive definite invariant
  forms on an irreducible admissible representation of a group with a compact open subgroup differ
  by a positive scalar.

## References

* J. Bernstein (notes by K. Rumelhart), *Draft of: Representations of p-adic groups*, Harvard
  lectures (1992), for Schur's lemma for irreducible admissible representations.
-/

public section

namespace Representation.IsInvariantSesqForm

variable {G V : Type*} [Group G] [TopologicalSpace G] [SeparatelyContinuousMul G] [AddCommGroup V]

/-- **Invariant sesquilinear forms on an irreducible admissible representation are unique up to a
scalar**, over an algebraically closed field and for a group with a compact open subgroup of
pro-order invertible in the field: if `B` is a nonzero invariant form, then every invariant form `H`
is a multiple of `B`. -/
theorem exists_eq_smul {k : Type*} [Field k] [StarRing k] [IsAlgClosed k] [Module k V]
    {ρ : Representation k G V} [ρ.IsIrreducible] [IsAdmissible ρ]
    (hG : ∃ U : OpenSubgroup G, IsCompact (U : Set G) ∧ TauCeti.HasUnitProOrder k U)
    {B H : V →ₗ⋆[k] V →ₗ[k] k} (hB : IsInvariantSesqForm ρ B) (hB0 : B ≠ 0)
    (hH : IsInvariantSesqForm ρ H) : ∃ c : k, H = c • B := by
  obtain ⟨hl, hr⟩ := hB.nondegenerate hB0
  obtain ⟨U, hU, hUk⟩ := hG
  have hinj : Function.Injective B :=
    LinearMap.ker_eq_bot.1 (LinearMap.separatingLeft_iff_ker_eq_bot.1 hl)
  -- Each linear form `H x` is the pairing `B v` with some `v`.
  have hrange (x : V) : H x ∈ LinearMap.range B := by
    obtain ⟨J, hJ, hJk, hJx⟩ := exists_openSubgroup_forall_apply_eq_self_of_mem_smoothVectors ρ hU
      hUk (IsSmooth.mem_smoothVectors x)
    have : CompactSpace J.toSubgroup := isCompact_iff_compactSpace.1 hJ
    have := IsAdmissible.finite_invariants (ρ := ρ) J hJ
    obtain ⟨v, -, hv⟩ := hB.exists_forall_apply_eq_of_separatingRight hr J.toSubgroup hJk
      (l := H x) fun g hg ↦ mem_stabilizer_dual_iff.2 fun y ↦ by
        simpa only [hJx g hg] using hH.apply g x y
    exact ⟨v, LinearMap.ext hv⟩
  let T : V →ₗ[k] V :=
    (LinearEquiv.ofInjective B hinj).symm.toLinearMap.comp
      (H.codRestrict (LinearMap.range B) hrange)
  have hT (x : V) : B (T x) = H x := by
    rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.ofInjective_symm_apply (h := hinj), LinearMap.codRestrict_apply]
  obtain ⟨c, hc⟩ := (IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAdmissible ⟨U, hU⟩).2
    (T.intertwiningMap_of_isIntertwiningMap ρ ρ fun g x ↦ hinj (LinearMap.ext fun y ↦ by
      rw [hT, hH.apply_left, hB.apply_left, hT]))
  refine ⟨starRingEnd k c, LinearMap.ext₂ fun x y ↦ ?_⟩
  have hx : T x = c • x := by
    simpa [IntertwiningMap.algebraMap_apply] using (DFunLike.congr_fun hc x).symm
  rw [← hT, hx, LinearMap.map_smulₛₗ₂, LinearMap.smul_apply, LinearMap.smul_apply]

/-- **Positive definite invariant forms on an irreducible admissible complex representation are
unique up to a positive scalar**, for a group with a compact open subgroup. -/
theorem exists_pos_eq_smul [Module ℂ V] {ρ : Representation ℂ G V} [ρ.IsIrreducible]
    [IsAdmissible ρ] (hG : ∃ U : OpenSubgroup G, IsCompact (U : Set G))
    {B H : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ} [B.IsPosDef] [H.IsPosDef] (hB : IsInvariantSesqForm ρ B)
    (hH : IsInvariantSesqForm ρ H) : ∃ c : ℝ, 0 < c ∧ H = (c : ℂ) • B := by
  open scoped ComplexOrder in
  have := IsIrreducible.nontrivial (ρ := ρ) inferInstance
  obtain ⟨x, hx⟩ := exists_ne (0 : V)
  obtain ⟨c, rfl⟩ := hB.exists_eq_smul (hG.imp fun _ hU ↦ ⟨hU, hU.hasUnitProOrder_of_algebra ℚ⟩)
    (LinearMap.IsPosDef.ne_zero B) hH
  obtain ⟨c, hc, rfl⟩ := RCLike.pos_iff_exists_ofReal.1 <| pos_of_mul_pos_left
    (LinearMap.IsPosDef.apply_self_pos (P := c • B) hx)
    (LinearMap.IsPosDef.apply_self_pos (P := B) hx).le
  exact ⟨c, hc, rfl⟩

end Representation.IsInvariantSesqForm

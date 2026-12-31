/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Coinvariants
public import Mathlib.RepresentationTheory.Invariants
public import TauCeti.RepresentationTheory.BaseChange
import TauCeti.LinearAlgebra.Isomorphisms
import TauCeti.LinearAlgebra.TensorProduct.Torsion

/-!
# The norm of a finite group into the invariants

Mathlib's `Representation.norm` is the endomorphism `x ↦ ∑ g, ρ g x` of a representation of a
finite group. Its values are invariant (`Representation.self_norm_apply`), so it factors through
the invariants `ρ.invariants`; this file names that factorization. The norm is also unchanged by
precomposition with the action (`Representation.norm_comp_self`), so it factors through the
coinvariants as well, giving the norm map `V_G → V^G` from the coinvariants to the invariants
whose kernel and cokernel are the Tate cohomology groups in degrees `-1` and `0`.

The norm also occurs as one of the two composites of a restriction map `res : U → V` and a transfer
map `tr : V → U`, as in Galois descent: `tr ∘ res` is multiplication by `|G|` and `res ∘ tr` is the
norm. If `|G|` is invertible, `res` is then an isomorphism from `U` onto the invariants of `V`, with
inverse `tr / |G|`. Sometimes only a multiple `c tr` of the transfer is defined on `V`, so the
statements allow a factor `c`; it must be invertible too.

For an integral representation the order of `G` becomes invertible in `V ⊗ ℚ`. The average
`v ↦ |G|⁻¹ ∑ g, ρ g v` is then a map `V_G → V ⊗ ℚ` on the integral coinvariants, whose kernel is
the torsion subgroup of `V_G`.

## Main definitions

* `Representation.normInvariants`: the norm `V →ₗ[k] ρ.invariants`.
* `Representation.normCoinvariants`: the norm `ρ.Coinvariants →ₗ[k] ρ.invariants`.
* `Representation.rationalAverage`: the average `ρ.Coinvariants →+ V ⊗[ℤ] ℚ` of an integral
  representation.
* `Representation.invariantsEquivOfTransfer`: the isomorphism `U ≃ₗ[k] ρ.invariants` given by a
  restriction and a transfer map, when `c |G|` is invertible in `k`.
* `Representation.baseChangeInvariantsEquivOfTransfer`: the isomorphism
  `A ⊗ U ≃ₗ[A] (A ⊗ V)^G` for a `k`-algebra `A` in which `c |G|` is invertible.

## Main results

* `Representation.coe_normInvariants_apply`: the norm into the invariants followed by the
  inclusion is `Representation.norm`.
* `Representation.normCoinvariants_mk`, `Representation.normCoinvariants_comp_mk`: the norm out of
  the coinvariants is induced by `Representation.normInvariants`.
* `Representation.Coinvariants.mk_norm_apply`: the class of `N x` in the coinvariants is `|G|`
  times the class of `x`.
* `Representation.Coinvariants.ker_le_ker_norm`: the norm vanishes on the coinvariant kernel.
* `Representation.norm_apply_of_mem_invariants`: the norm is `|G|` on the invariants.
* `Representation.norm_baseChange`: the norm commutes with extension of scalars.
* `Representation.rationalAverage_eq_zero_iff`: the kernel of the average is the torsion subgroup
  of the coinvariants.
* `Representation.rationalAverage_map`: the average commutes with intertwining maps.
* `Representation.mul_card_nsmul_invariantsEquivOfTransfer_symm_apply`: the inverse of
  `Representation.invariantsEquivOfTransfer` is `tr / (c |G|)`.
-/

public section

open scoped TensorProduct

namespace Representation

variable {k G V : Type*} [CommRing k] [Group G] [Fintype G] [AddCommGroup V] [Module k V]
  (ρ : Representation k G V)

/-- The norm `x ↦ ∑ g, ρ g x` of a representation of a finite group, as a linear map into the
invariants. -/
noncomputable def normInvariants : V →ₗ[k] ρ.invariants :=
  ρ.norm.codRestrict _ fun x ↦ (mem_invariants _ _).mpr fun g ↦ self_norm_apply ρ g x

@[simp]
theorem coe_normInvariants_apply (x : V) : (ρ.normInvariants x : V) = ρ.norm x := (rfl)

/-- The norm `x ↦ ∑ g, ρ g x` of a representation of a finite group, as a linear map from the
coinvariants to the invariants. -/
noncomputable def normCoinvariants : ρ.Coinvariants →ₗ[k] ρ.invariants :=
  Coinvariants.lift ρ ρ.normInvariants fun g ↦ LinearMap.ext fun x ↦
    Subtype.ext (norm_self_apply ρ g x)

@[simp]
theorem normCoinvariants_mk (x : V) :
    ρ.normCoinvariants (Coinvariants.mk ρ x) = ρ.normInvariants x := (rfl)

@[simp]
theorem normCoinvariants_comp_mk :
    ρ.normCoinvariants ∘ₗ Coinvariants.mk ρ = ρ.normInvariants := (rfl)

/-- The class of the norm of `x` in the coinvariants is `|G|` times the class of `x`. -/
@[simp]
theorem Coinvariants.mk_norm_apply (x : V) :
    Coinvariants.mk ρ (ρ.norm x) = Nat.card G • Coinvariants.mk ρ x := by
  simp [norm, Nat.card_eq_fintype_card]

/-- The norm vanishes on the coinvariant kernel. -/
theorem Coinvariants.ker_le_ker_norm : Coinvariants.ker ρ ≤ LinearMap.ker ρ.norm := fun x hx ↦ by
  rw [LinearMap.mem_ker, ← Coinvariants.lift_mk ρ ρ.norm ρ.norm_comp_self,
    (Coinvariants.mk_eq_zero ρ).2 hx, map_zero]

/-- On an invariant vector the norm is multiplication by `|G|`. -/
theorem norm_apply_of_mem_invariants {v : V} (hv : v ∈ ρ.invariants) :
    ρ.norm v = Nat.card G • v := by
  simp [norm, (mem_invariants ρ v).1 hv, Nat.card_eq_fintype_card]

/-- **The norm commutes with extension of scalars.** -/
@[simp]
theorem norm_baseChange {k G V : Type*} [CommSemiring k] [Group G] [Fintype G] [AddCommMonoid V]
    [Module k V] (ρ : Representation k G V) (A : Type*) [Semiring A] [Algebra k A] :
    (ρ.baseChange A).norm = ρ.norm.baseChange A := by
  simp [norm, baseChange_apply, ← LinearMap.baseChangeHom_apply]

section RationalAverage

variable {G V W : Type*} [Group G] [Fintype G] [AddCommGroup V] [AddCommGroup W]
  (ρ : Representation ℤ G V) (σ : Representation ℤ G W)

/-- **The rational average** of an integral representation `V` of a finite group `G`, as a map from
the coinvariants to `V ⊗ ℚ`. It sends the class of `v` to `|G|⁻¹ ∑ g, ρ g v`. -/
noncomputable def rationalAverage : ρ.Coinvariants →+ V ⊗[ℤ] ℚ :=
  ((TensorProduct.mk ℤ V ℚ).flip (Nat.card G : ℚ)⁻¹ ∘ₗ ρ.invariants.subtype).toAddMonoidHom.comp
    ρ.normCoinvariants.toAddMonoidHom

/-- The rational average of the class of `v` is `|G|⁻¹ ∑ g, ρ g v`. -/
@[simp]
theorem rationalAverage_mk (v : V) :
    ρ.rationalAverage (Coinvariants.mk ρ v) = ρ.norm v ⊗ₜ (Nat.card G : ℚ)⁻¹ := by
  simp [rationalAverage]

/-- The rational average is invariant under `G`, which acts trivially on `ℚ`. -/
theorem rationalAverage_mem_invariants (c : ρ.Coinvariants) :
    ρ.rationalAverage c ∈ (ρ.tprod (trivial ℤ G ℚ)).invariants := fun g ↦ by
  induction c using Coinvariants.induction_on with | _ v => ?_
  rw [rationalAverage_mk, tprod_apply, TensorProduct.map_tmul, self_norm_apply, trivial_apply]

/-- **The kernel of the rational average is the torsion of the coinvariants.** -/
@[simp]
theorem rationalAverage_eq_zero_iff {c : ρ.Coinvariants} :
    ρ.rationalAverage c = 0 ↔ IsOfFinAddOrder c := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · induction c using Coinvariants.induction_on with | _ v => ?_
    have hv : (1 : ℚ) ⊗ₜ[ℤ] ρ.norm v = 0 := by
      have := congrArg (fun x ↦ Nat.card G • _root_.TensorProduct.comm ℤ V ℚ x) h
      simpa [TensorProduct.smul_tmul'] using this
    have := (Coinvariants.mk ρ).toAddMonoidHom.isOfFinAddOrder
      (TauCeti.one_tmul_eq_zero_iff_isOfFinAddOrder.1 hv)
    rw [LinearMap.toAddMonoidHom_coe, Coinvariants.mk_norm_apply] at this
    exact (isOfFinAddOrder_nsmul.1 this).resolve_right Nat.card_pos.ne'
  · rw [← (_root_.TensorProduct.comm ℤ V ℚ).map_eq_zero_iff]
    induction c using Coinvariants.induction_on with | _ v => ?_
    rw [rationalAverage_mk, _root_.TensorProduct.comm_tmul]
    refine TauCeti.tmul_eq_zero_of_isOfFinAddOrder _ ?_
    simpa using (ρ.invariants.subtype.toAddMonoidHom.comp
      ρ.normCoinvariants.toAddMonoidHom).isOfFinAddOrder h

variable {ρ σ} in
/-- **Naturality of the rational average** in the representation. -/
theorem rationalAverage_map (f : ρ.IntertwiningMap σ) (c : ρ.Coinvariants) :
    σ.rationalAverage (Coinvariants.map ρ σ f c) =
      f.toLinearMap.rTensor ℚ (ρ.rationalAverage c) := by
  induction c using Coinvariants.induction_on with | _ v => ?_
  simp [norm, f.isIntertwining]

end RationalAverage

section Transfer

variable {U : Type*} [AddCommGroup U] [Module k U] {res : U →ₗ[k] V} {tr tr' : V →ₗ[k] U}
  {c c' : ℕ}

/-- **Descent along a transfer.** Let `res : U → V` and `tr : V → U` be linear maps such that
`tr ∘ res` is multiplication by `c |G|` and `res ∘ tr` is `c` times the norm of `V`; for `c = 1`,
`tr` is a transfer. If `c |G|` is invertible, then `res` is an isomorphism from `U` onto the
invariants of `V`. Its inverse is `tr / (c |G|)`
(`Representation.mul_card_nsmul_invariantsEquivOfTransfer_symm_apply`). -/
noncomputable def invariantsEquivOfTransfer (hG : IsUnit ((c * Nat.card G : ℕ) : k))
    (h₁ : tr ∘ₗ res = (c * Nat.card G) • LinearMap.id) (h₂ : res ∘ₗ tr = c • ρ.norm) :
    U ≃ₗ[k] ρ.invariants :=
  have h₁' : tr ∘ₗ res = ((c * Nat.card G : ℕ) : k) • LinearMap.id := by
    rw [h₁, Nat.cast_smul_eq_nsmul]
  .ofBijective
    (res.codRestrict ρ.invariants fun x ↦ (mem_invariants _ _).2 fun g ↦
      have hx : ((c * Nat.card G : ℕ) : k) • res x = c • ρ.norm (res x) := by
        simpa using congrArg res (LinearMap.congr_fun h₁' x).symm |>.trans
          (LinearMap.congr_fun h₂ (res x))
      hG.smul_left_cancel.1 <| by rw [← map_smul, hx, map_nsmul, self_norm_apply])
    (LinearMap.bijective_of_comp_eq_smul (g := tr ∘ₗ ρ.invariants.subtype) hG
      (by rw [LinearMap.comp_assoc, LinearMap.subtype_comp_codRestrict, h₁'])
      (LinearMap.ext fun v ↦ Subtype.ext <| by
        simpa [Nat.cast_smul_eq_nsmul, norm_apply_of_mem_invariants ρ v.property, mul_smul] using
          LinearMap.congr_fun h₂ v))

/-- `Representation.invariantsEquivOfTransfer` is the restriction map. -/
@[simp]
theorem coe_invariantsEquivOfTransfer_apply (hG : IsUnit ((c * Nat.card G : ℕ) : k))
    (h₁ : tr ∘ₗ res = (c * Nat.card G) • LinearMap.id) (h₂ : res ∘ₗ tr = c • ρ.norm) (x : U) :
    (ρ.invariantsEquivOfTransfer hG h₁ h₂ x : V) = res x :=
  (rfl)

/-- **The inverse of `Representation.invariantsEquivOfTransfer` is the transfer divided by
`c' |G|`.** This holds for every `tr'` such that `res ∘ tr'` is `c'` times the norm, not only for
the map that occurs in the definition. -/
theorem mul_card_nsmul_invariantsEquivOfTransfer_symm_apply (hG : IsUnit ((c * Nat.card G : ℕ) : k))
    (h₁ : tr ∘ₗ res = (c * Nat.card G) • LinearMap.id) (h₂ : res ∘ₗ tr = c • ρ.norm)
    (h₂' : res ∘ₗ tr' = c' • ρ.norm) (v : ρ.invariants) :
    (c' * Nat.card G) • (ρ.invariantsEquivOfTransfer hG h₁ h₂).symm v = tr' v := by
  rw [← map_nsmul, LinearEquiv.symm_apply_eq]
  ext
  rw [coe_invariantsEquivOfTransfer_apply, ← LinearMap.comp_apply, h₂',
    LinearMap.smul_apply, norm_apply_of_mem_invariants ρ v.property, Submodule.coe_smul_of_tower,
    mul_smul]

variable (A : Type*) [CommRing A] [Algebra k A]

/-- **Descent along a transfer after extension of scalars.** Let `res : U → V` and `tr : V → U` be
linear maps such that `tr ∘ res` is multiplication by `c |G|` and `res ∘ tr` is `c` times the norm
of `V`. If `c |G|` is invertible in the `k`-algebra `A`, then `A ⊗ res` is an isomorphism from
`A ⊗ U` onto the invariants of `A ⊗ V`. For `k = ℤ` and `c ≠ 0` one can take `A = ℚ`. -/
noncomputable def baseChangeInvariantsEquivOfTransfer (hG : IsUnit ((c * Nat.card G : ℕ) : A))
    (h₁ : tr ∘ₗ res = (c * Nat.card G) • LinearMap.id) (h₂ : res ∘ₗ tr = c • ρ.norm) :
    A ⊗[k] U ≃ₗ[A] (ρ.baseChange A).invariants :=
  (ρ.baseChange A).invariantsEquivOfTransfer (res := res.baseChange A) (tr := tr.baseChange A) hG
    (by rw [← LinearMap.baseChange_comp, h₁, ← Nat.cast_smul_eq_nsmul k, LinearMap.baseChange_smul,
      LinearMap.baseChange_id, Nat.cast_smul_eq_nsmul k])
    (by rw [← LinearMap.baseChange_comp, h₂, norm_baseChange, ← Nat.cast_smul_eq_nsmul k,
      LinearMap.baseChange_smul, Nat.cast_smul_eq_nsmul k])

/-- `Representation.baseChangeInvariantsEquivOfTransfer` is the base change of the restriction
map. -/
@[simp]
theorem coe_baseChangeInvariantsEquivOfTransfer_apply (hG : IsUnit ((c * Nat.card G : ℕ) : A))
    (h₁ : tr ∘ₗ res = (c * Nat.card G) • LinearMap.id) (h₂ : res ∘ₗ tr = c • ρ.norm)
    (x : A ⊗[k] U) :
    (ρ.baseChangeInvariantsEquivOfTransfer A hG h₁ h₂ x : A ⊗[k] V) = res.baseChange A x :=
  (rfl)

/-- **The inverse of `Representation.baseChangeInvariantsEquivOfTransfer` is the base change of the
transfer divided by `c' |G|`**, for every `tr'` such that `res ∘ tr'` is `c'` times the norm. -/
theorem mul_card_nsmul_baseChangeInvariantsEquivOfTransfer_symm_apply
    (hG : IsUnit ((c * Nat.card G : ℕ) : A))
    (h₁ : tr ∘ₗ res = (c * Nat.card G) • LinearMap.id) (h₂ : res ∘ₗ tr = c • ρ.norm)
    (h₂' : res ∘ₗ tr' = c' • ρ.norm) (v : (ρ.baseChange A).invariants) :
    (c' * Nat.card G) • (ρ.baseChangeInvariantsEquivOfTransfer A hG h₁ h₂).symm v =
      tr'.baseChange A (v : A ⊗[k] V) :=
  (ρ.baseChange A).mul_card_nsmul_invariantsEquivOfTransfer_symm_apply hG _ _
    (by rw [← LinearMap.baseChange_comp, h₂', norm_baseChange, ← Nat.cast_smul_eq_nsmul k,
      LinearMap.baseChange_smul, Nat.cast_smul_eq_nsmul k]) v

end Transfer

end Representation

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.RingTheory.Finiteness.Cardinality

import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Finitely generated modules with finitely many elements

A module `M` over a ring `A` is a module over `A ⧸ ann_A M`, on which it is faithful.
Hence the quotient `A ⧸ ann_A M` embeds into the additive endomorphisms of `M`, and is finite
when `M` is. Conversely a finitely generated module over a finite ring is finite. So a finitely
generated module is finite exactly when the quotient of the ring by its annihilator is.

If a submodule of a finitely generated module has finite index, then some common nonzero power of
all automorphisms of the module is the identity modulo the submodule.

## Main results

* `Module.finite_quotient_annihilator`: the quotient of the ring by the annihilator of a finite
  module is finite.
* `Module.finite_iff_finite_quotient_annihilator`: a finitely generated module is finite iff the
  quotient of the ring by its annihilator is finite.
* `Submodule.finite_quotient_smul_top`: a finitely generated module `M` has finite quotient
  `M ⧸ J • M` when `R ⧸ J` is finite.
* `Module.End.exists_ne_zero_forall_pow_apply_sub_mem`: for a submodule `W` of finite index in a
  finitely generated module, there is an `N ≠ 0` such that `u ^ N` is the identity modulo `W` for
  every automorphism `u`.
-/

public section

namespace Module

variable {A M : Type*} [Ring A] [AddCommMonoid M] [Module A M]

/-- The quotient of the ring by the annihilator of a finite module is finite: it embeds into the
additive endomorphisms of the module. -/
theorem finite_quotient_annihilator [Finite M] : Finite (A ⧸ annihilator A M) :=
  -- `annihilator A M` is by definition the kernel of `toAddMonoidEnd A M`.
  Finite.of_injective (fun x ↦ ⇑(RingHom.kerLift (toAddMonoidEnd A M) x))
    (DFunLike.coe_injective.comp (RingHom.kerLift_injective _))

/-- A finitely generated module is finite iff the quotient of the ring by its annihilator is
finite. -/
theorem finite_iff_finite_quotient_annihilator [Module.Finite A M] :
    Finite M ↔ Finite (A ⧸ annihilator A M) := by
  refine ⟨fun _ ↦ finite_quotient_annihilator, fun _ ↦ ?_⟩
  -- Over a ring `M` is an additive group, which `quotientAnnihilator` needs.
  let := addCommMonoidToAddCommGroup A (M := M)
  let := quotientAnnihilator (R := A) (M := M)
  have : Module.Finite (A ⧸ annihilator A M) M := .of_restrictScalars_finite A _ M
  exact finite_of_finite (A ⧸ annihilator A M)

/-- A finitely generated module killed by an ideal of finite index is finite. -/
theorem finite_of_le_annihilator [Module.Finite A M] {I : Ideal A} [I.IsTwoSided]
    [Finite (A ⧸ I)] (h : I ≤ annihilator A M) : Finite M :=
  (finite_iff_finite_quotient_annihilator (A := A)).mpr
    (_root_.Finite.of_surjective _ (Ideal.Quotient.factor_surjective h))

end Module

/-- A finite module over `R` has finite quotient by `J • M` when `R ⧸ J` is finite. -/
instance Submodule.finite_quotient_smul_top {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] [Module.Finite R M] (J : Ideal R) [Finite (R ⧸ J)] :
    Finite (M ⧸ (J • ⊤ : Submodule R M)) :=
  Module.finite_of_finite (R ⧸ J)

/-- **Uniform powers of automorphisms modulo a submodule of finite index.** Let `W` be a submodule
of finite index in a finitely generated module `M`. There is an `N ≠ 0` such that `u ^ N` is the
identity modulo `W` for every automorphism `u` of `M`. The automorphisms need not preserve `W`. -/
theorem Module.End.exists_ne_zero_forall_pow_apply_sub_mem {R M : Type*} [Ring R] [AddCommGroup M]
    [Module R M] [Module.Finite R M] (W : Submodule R M) [Finite (M ⧸ W)] :
    ∃ N ≠ 0, ∀ (u : (Module.End R M)ˣ) (m : M), ((u : Module.End R M) ^ N) m - m ∈ W := by
  obtain ⟨n, v, hv⟩ := Module.Finite.exists_fin (R := R) (M := M)
  have : Finite (M →ₗ[R] M ⧸ W) :=
    .of_injective (fun f i ↦ f (v i)) fun f g h ↦ LinearMap.ext_on_range hv (congrFun h)
  -- The automorphisms act on the finite set of linear maps `M → M ⧸ W` by precomposition.
  let φ : (Module.End R M)ˣ →* Equiv.Perm (M →ₗ[R] M ⧸ W) :=
    { toFun u :=
        { toFun f := f ∘ₗ (u⁻¹ : (Module.End R M)ˣ)
          invFun f := f ∘ₗ u
          left_inv f := by ext; simp [← mul_apply_eq_comp]
          right_inv f := by ext; simp [← mul_apply_eq_comp] }
      map_one' := by ext; simp
      map_mul' u w := by ext; simp }
  refine ⟨Nat.card (Equiv.Perm (M →ₗ[R] M ⧸ W)), Nat.card_pos.ne', fun u m ↦ ?_⟩
  have h : φ (u⁻¹ ^ Nat.card (Equiv.Perm (M →ₗ[R] M ⧸ W))) W.mkQ = W.mkQ := by
    rw [map_pow, pow_card_eq_one', Equiv.Perm.one_apply]
  rw [← Submodule.Quotient.eq]
  simpa [φ] using LinearMap.congr_fun h m

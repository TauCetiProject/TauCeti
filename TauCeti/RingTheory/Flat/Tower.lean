/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.EssentialFiniteness
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import Mathlib.RingTheory.Unramified.Basic
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.Unramified.Finite
import TauCeti.LinearAlgebra.TensorProduct.Tower

/-!
# Detecting flatness and exactness in a tower

Let `R` be a commutative semiring and `S` a commutative ring with an `R`-algebra structure.
Let `M` be a faithfully flat `S`-module whose `R`-action comes from its `S`-action via `R → S`
(`IsScalarTower R S M`). Then `S` is flat over `R` if and only if `M` is flat over `R`.

In particular, flatness of a composite `R → S → T` descends to `R → S` when `S → T` is faithfully
flat. This is useful when `T` is a completion whose flatness over `R` can be proved from an
explicit presentation. The descent requires neither Noetherianity nor finiteness.

Tensoring over `R` with `M` or with `S` also gives the same test for exactness. For example,
over a Dedekind domain a sequence becomes exact after tensoring with the completion at a
nonzero prime if and only if it becomes exact after localization there.

## Main results

All three results assume `IsScalarTower R S M` and faithful flatness of `M` over `S`.

* `Module.Flat.of_faithfullyFlat_of_flat`: if `M` is flat over `R`, then `S` is flat over `R`.
* `Module.Flat.iff_of_faithfullyFlat`: `S` is flat over `R` if and only if `M` is flat over `R`.
* `Module.Flat.of_formallyUnramified`: if `S` is essentially of finite type and formally
  unramified over `R` and `T` is a flat `R`-algebra over `S`, then `T` is flat over `S`.
* `Module.FaithfullyFlat.lTensor_exact_iff_lTensor_exact`: a sequence of `R`-modules is exact
  after tensoring with `M` over `R` if and only if it is exact after tensoring with `S`.

## Proofs

Mathlib's `Module.FaithfullyFlat.lTensor_injective_iff_injective` and
`Module.FaithfullyFlat.lTensor_exact_iff_exact` let us test injectivity and exactness after
tensoring over `S` with `M`. Mathlib's `TensorProduct.AlgebraTensorModule.cancelBaseChange`
identifies `M ⊗[S] (S ⊗[R] N)` with `M ⊗[R] N` naturally in `N`. The exactness proof uses
this equivalence directly. For flatness descent, Tau Ceti's
`LinearMap.injective_lTensor_baseChange_iff` gives the resulting injectivity comparison.

## References

* [Stacks Project, Lemma 10.39.10, Tag 039V](https://stacks.math.columbia.edu/tag/039V)
  for flatness descent over a commutative ring.
-/

public section

open TensorProduct

namespace Module.Flat

variable (R S M : Type*) [CommSemiring R] [CommRing S] [Algebra R S]
  [AddCommGroup M] [Module R M] [Module S M] [IsScalarTower R S M]

/-- Let `M` be a faithfully flat `S`-module with `R`-action induced by `R → S`.
If `M` is flat over `R`, then `S` is flat over `R`. For an `S`-algebra `M`, this descends
flatness from the composite `R → S → M`. -/
theorem of_faithfullyFlat_of_flat [FaithfullyFlat S M] [Flat R M] : Flat R S := by
  rw [iff_lTensor_injectiveₛ]
  intro P _ _ N
  rw [← LinearMap.baseChange_eq_lTensor, ← FaithfullyFlat.lTensor_injective_iff_injective S M,
    LinearMap.injective_lTensor_baseChange_iff]
  exact lTensor_preserves_injective_linearMap N.subtype Subtype.val_injective

/-- Let `M` be a faithfully flat `S`-module with `R`-action induced by `R → S`.
Then `S` is flat over `R` if and only if `M` is flat over `R`. -/
theorem iff_of_faithfullyFlat [FaithfullyFlat S M] : Flat R S ↔ Flat R M :=
  ⟨fun _ ↦ .trans R S M, fun _ ↦ .of_faithfullyFlat_of_flat R S M⟩

/-- **Flatness cancellation along an unramified algebra.** Let `R → S → T` be a tower of
commutative rings with `S` essentially of finite type and formally unramified over `R`. If `T` is
flat over `R`, then `T` is flat over `S`. -/
theorem of_formallyUnramified (R S T : Type*) [CommRing R] [CommRing S] [CommRing T]
    [Algebra R S] [Algebra S T] [Algebra R T] [IsScalarTower R S T]
    [Algebra.EssFiniteType R S] [Algebra.FormallyUnramified R S] [Flat R T] : Flat S T := by
  let μ : S ⊗[R] T →ₐ[R] T :=
    Algebra.TensorProduct.lift (IsScalarTower.toAlgHom R S T) (AlgHom.id R T) fun _ _ ↦ .all _ _
  let e : S ⊗[R] T :=
    Algebra.TensorProduct.map (AlgHom.id R S) (IsScalarTower.toAlgHom R S T)
      (Algebra.FormallyUnramified.elem R S)
  have hμe : μ e = 1 := by
    have hcomp : μ.comp (Algebra.TensorProduct.map (AlgHom.id R S)
        (IsScalarTower.toAlgHom R S T)) =
        (IsScalarTower.toAlgHom R S T).comp (Algebra.TensorProduct.lmul' R) := by
      ext s <;> simp [μ]
    simpa [e] using (AlgHom.congr_fun hcomp (Algebra.FormallyUnramified.elem R S)).trans
      (by simp [Algebra.FormallyUnramified.lmul_elem])
  have hmul (x : S ⊗[R] T) : x * e = (1 ⊗ₜ[R] μ x) * e := by
    induction x using TensorProduct.inductionOn with
    | tmul s t =>
      have hs : (s ⊗ₜ[R] (1 : T)) * e = (1 ⊗ₜ[R] algebraMap S T s) * e := by
        simpa [e, map_mul] using congrArg
          (Algebra.TensorProduct.map (AlgHom.id R S) (IsScalarTower.toAlgHom R S T))
          (Algebra.FormallyUnramified.one_tmul_mul_elem (R := R) s).symm
      calc (s ⊗ₜ[R] t) * e = ((1 : S) ⊗ₜ[R] t) * ((s ⊗ₜ[R] (1 : T)) * e) := by
            rw [← mul_assoc]; simp
        _ = ((1 : S) ⊗ₜ[R] t) * (((1 : S) ⊗ₜ[R] algebraMap S T s) * e) := by rw [hs]
        _ = (1 ⊗ₜ[R] μ (s ⊗ₜ[R] t)) * e := by rw [← mul_assoc]; simp [μ, mul_comm]
    | add x y hx hy => rw [add_mul, hx, hy, map_add, TensorProduct.tmul_add, add_mul]
  algebraize [μ.toRingHom]
  have : IsScalarTower S (S ⊗[R] T) T := .of_algebraMap_eq fun s ↦ by
    simp [RingHom.algebraMap_toAlgebra, μ]
  have : IsLocalization.Away e T := IsLocalization.Away.mk e
    (by rw [RingHom.algebraMap_toAlgebra, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hμe]
        exact isUnit_one)
    (fun z ↦ ⟨0, 1 ⊗ₜ[R] z, by simp [RingHom.algebraMap_toAlgebra, μ]⟩)
    (fun {x y} hxy ↦ ⟨1, by
      simp only [pow_one]
      rw [mul_comm e x, mul_comm e y, hmul x, hmul y]
      simpa [RingHom.algebraMap_toAlgebra] using congrArg (fun z ↦ (1 ⊗ₜ[R] z) * e) hxy⟩)
  have : Flat (S ⊗[R] T) T := IsLocalization.flat T (Submonoid.powers e)
  exact .trans S (S ⊗[R] T) T

end Module.Flat

namespace Module.FaithfullyFlat

variable {R S M : Type*} [CommSemiring R] [CommRing S] [Algebra R S]
  [AddCommGroup M] [Module R M] [Module S M] [IsScalarTower R S M]

/-- Let `M` be a faithfully flat `S`-module with `R`-action induced by `R → S`.
A sequence of `R`-modules becomes exact after tensoring over `R` with `M` if and only if
it becomes exact after tensoring over `R` with `S`. -/
theorem lTensor_exact_iff_lTensor_exact [FaithfullyFlat S M]
    {N₁ N₂ N₃ : Type*} [AddCommMonoid N₁] [Module R N₁] [AddCommMonoid N₂] [Module R N₂]
    [AddCommMonoid N₃] [Module R N₃] (f : N₁ →ₗ[R] N₂) (g : N₂ →ₗ[R] N₃) :
    Function.Exact (f.lTensor M) (g.lTensor M) ↔ Function.Exact (f.lTensor S) (g.lTensor S) := by
  rw [← AlgebraTensorModule.coe_lTensor (A := S) (M := S) f,
    ← AlgebraTensorModule.coe_lTensor (A := S) (M := S) g, ← lTensor_exact_iff_exact S M]
  simp_rw [← AlgebraTensorModule.coe_lTensor (A := S) (M := M)]
  exact Function.Exact.iff_of_ladder_linearEquiv
    (e₁ := AlgebraTensorModule.cancelBaseChange R S S M N₁)
    (e₂ := AlgebraTensorModule.cancelBaseChange R S S M N₂)
    (e₃ := AlgebraTensorModule.cancelBaseChange R S S M N₃)
    (AlgebraTensorModule.lTensor_comp_cancelBaseChange R S S (M := M) f)
    (AlgebraTensorModule.lTensor_comp_cancelBaseChange R S S (M := M) g)

end Module.FaithfullyFlat

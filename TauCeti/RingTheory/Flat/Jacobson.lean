/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import Mathlib.RingTheory.Jacobson.Ideal
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
import Mathlib.LinearAlgebra.TensorProduct.Quotient
import Mathlib.RingTheory.Nakayama

/-!
# Faithful flatness criteria via the Jacobson radical

A flat `A`-algebra `B`, not necessarily commutative, is faithfully flat as soon as, for some
ideal `J` contained in the Jacobson radical of `A`, the quotient map `A → A ⧸ J` factors through
`B`. Every maximal ideal `𝔪` of `A` contains `J`, so its image in `A ⧸ J` is proper; hence `𝔪 B`
is proper as well.

The criterion needs no finiteness or locality hypothesis. It applies, for instance, to the
henselization of a pair `(A, J)` with `J` in the Jacobson radical, and to an adic completion of
`A` along such an ideal once that completion is known to be flat. In both cases the factorization
through `A ⧸ J` comes from the identification of the closed fibre.

The same argument works for modules with the factorization replaced by faithful flatness of the
reduction: a flat `A`-module `M` is faithfully flat as soon as `M ⧸ J M` is faithfully flat over
`A ⧸ J`. If `𝔪 M = M` for a maximal ideal `𝔪 ⊇ J`, then the maximal ideal `𝔪 ⧸ J` of `A ⧸ J`
would satisfy the same equation on `M ⧸ J M`. Together with the infinitesimal local flatness
criterion (`Module.Flat.of_forall_flat_quotient_pow_of_isHausdorff`), this gives faithful flatness
of a module from faithful flatness of its reduction, as in the proof of Bosch–Lütkebohmert's
flatness criterion for formal schemes. Conversely, every reduction `M ⧸ J M` of a faithfully flat
`A`-module is faithfully flat over `A ⧸ J` (`Module.FaithfullyFlat.quotient_smul_top`).

For a local ring `A` and a commutative `A`-algebra `C`, a nonzero finite `C`-module that
is flat over `A` is faithfully flat over `A` if the maximal ideal of `A` maps into the
Jacobson radical of `C`.

## Main results

* `Module.FaithfullyFlat.of_le_jacobson_of_algHom`: the criterion for algebras above.
* `Module.FaithfullyFlat.of_faithfullyFlat_quotient_smul_top`: the criterion for modules.
* `Module.FaithfullyFlat.quotient_smul_top`: reductions of faithfully flat modules are faithfully
  flat.
* `Module.FaithfullyFlat.of_flat_of_map_maximalIdeal_le_jacobson`: the criterion for finite
  modules over an algebra of a local ring.

## References

* S. Bosch, W. Lütkebohmert, *Formal and rigid geometry I. Rigid spaces*, Math. Ann. 295 (1993),
  §1, Lemma 1.6.
-/

public section

namespace Module.FaithfullyFlat

variable {A B : Type*} [CommRing A] [Ring B] [Algebra A B]

/-- A flat `A`-algebra `B` is faithfully flat if, for an ideal `J` in the Jacobson radical of
`A`, the quotient map `A → A ⧸ J` factors through an `A`-algebra map `B → A ⧸ J`. -/
theorem of_le_jacobson_of_algHom [Module.Flat A B] {J : Ideal A}
    (hJ : J ≤ Ring.jacobson A) (f : B →ₐ[A] A ⧸ J) : Module.FaithfullyFlat A B := by
  refine ⟨fun m hm h ↦ hm.ne_top ?_⟩
  have hJm : J ≤ m := hJ.trans (Ring.jacobson_le_of_isMaximal m)
  have hf : Function.Surjective f := fun y ↦ by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact ⟨algebraMap A B a, by rw [f.commutes, Ideal.Quotient.algebraMap_eq]⟩
  -- The image of `m` in `A ⧸ J` is the image of `m B` under `f`, hence the unit ideal.
  have hmap : m.map (Ideal.Quotient.mk J) = ⊤ := by
    have := congrArg (Submodule.map f.toLinearMap) h
    rwa [Submodule.map_smul'', Submodule.map_top, LinearMap.range_eq_top.mpr hf,
      Ideal.smul_top_eq_map, Submodule.restrictScalars_eq_top_iff,
      Ideal.Quotient.algebraMap_eq] at this
  have := Ideal.comap_map_of_surjective' (Ideal.Quotient.mk J) Ideal.Quotient.mk_surjective m
  rwa [hmap, Ideal.comap_top, Ideal.mk_ker, sup_eq_left.mpr hJm, eq_comm] at this

variable {M : Type*} [AddCommGroup M] [Module A M]

/-- A flat `A`-module `M` is faithfully flat if, for an ideal `J` in the Jacobson radical of `A`,
the reduction `M ⧸ J M` is faithfully flat over `A ⧸ J`. -/
theorem of_faithfullyFlat_quotient_smul_top [Module.Flat A M] {J : Ideal A}
    (hJ : J ≤ (⊥ : Ideal A).jacobson)
    [Module.FaithfullyFlat (A ⧸ J) (M ⧸ J • (⊤ : Submodule A M))] :
    Module.FaithfullyFlat A M := by
  refine ⟨fun m hm h ↦ ?_⟩
  have hJm : J ≤ m := hJ.trans (sInf_le ⟨bot_le, hm⟩)
  -- The image of `m` in `A ⧸ J` is maximal, and it would act surjectively on `M ⧸ J M`.
  have : (m.map (Ideal.Quotient.mk J)).IsMaximal :=
    hm.map_of_surjective_of_ker_le Ideal.Quotient.mk_surjective (by rwa [Ideal.mk_ker])
  refine Module.FaithfullyFlat.submodule_ne_top (M := M ⧸ J • (⊤ : Submodule A M)) this
    (eq_top_iff.mpr fun x _ ↦ ?_)
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  have hx : x ∈ m • (⊤ : Submodule A M) := by rw [h]; exact Submodule.mem_top
  -- The quotient map sends `m M` into `m (M ⧸ J M)`, which is `(m ⧸ J) (M ⧸ J M)`.
  rw [← Submodule.restrictScalars_mem A, ← Ideal.Quotient.algebraMap_eq,
    Ideal.smul_restrictScalars, Submodule.restrictScalars_top]
  exact Submodule.smul_top_le_comap_smul_top m (J • ⊤ : Submodule A M).mkQ hx

/-- If `M` is faithfully flat over `A`, then `M ⧸ J M` is faithfully flat over `A ⧸ J`: it is the
base change `(A ⧸ J) ⊗[A] M`. -/
instance quotient_smul_top [Module.FaithfullyFlat A M] (J : Ideal A) :
    Module.FaithfullyFlat (A ⧸ J) (M ⧸ J • (⊤ : Submodule A M)) :=
  .of_linearEquiv _ _ ((TensorProduct.quotTensorEquivQuotSMul M J).symm.extendScalarsOfSurjective
    Ideal.Quotient.mk_surjective)

/-- A nonzero finite `C`-module that is flat over a local ring `A` is faithfully flat over
`A` if the maximal ideal of `A` maps into the Jacobson radical of the `A`-algebra `C`. -/
theorem of_flat_of_map_maximalIdeal_le_jacobson
    {C : Type*} [CommRing C] [Algebra A C]
    [Module C M] [IsScalarTower A C M] [Module.Finite C M] [Nontrivial M] [IsLocalRing A]
    [Module.Flat A M]
    (hAC : (IsLocalRing.maximalIdeal A).map (algebraMap A C) ≤ Ring.jacobson C) :
    FaithfullyFlat A M := by
  refine ⟨fun I hI hsmul ↦ ?_⟩
  rw [IsLocalRing.eq_maximalIdeal hI] at hsmul
  have htop : (IsLocalRing.maximalIdeal A).map (algebraMap A C) • (⊤ : Submodule C M) = ⊤ := by
    apply Submodule.restrictScalars_injective A
    rw [Submodule.restrictScalars_map_smul_eq, Submodule.restrictScalars_top, hsmul]
  exact top_ne_bot
    (Submodule.eq_bot_of_le_smul_of_le_jacobson _ _ Module.Finite.fg_top htop.ge hAC)

end Module.FaithfullyFlat

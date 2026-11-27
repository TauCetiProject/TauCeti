/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import Mathlib.RingTheory.Jacobson.Ideal

/-!
# Faithful flatness through a quotient by a Jacobson ideal

A flat `A`-algebra `B` is faithfully flat as soon as, for some ideal `J` contained in the
Jacobson radical of `A`, the quotient map `A → A ⧸ J` factors through `B`. Every maximal ideal
`𝔪` of `A` contains `J`, so its image in `A ⧸ J` is proper; hence `𝔪 B` is proper as well.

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
flatness criterion for formal schemes.

## Main results

* `Module.FaithfullyFlat.of_le_jacobson_of_algHom`: the criterion for algebras above.
* `Module.FaithfullyFlat.of_faithfullyFlat_quotient_smul_top`: the criterion for modules.

## References

* S. Bosch, W. Lütkebohmert, *Formal and rigid geometry I. Rigid spaces*, Math. Ann. 295 (1993),
  §1, Lemma 1.6.
-/

public section

namespace Module.FaithfullyFlat

variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]

/-- A flat `A`-algebra `B` is faithfully flat if, for an ideal `J` in the Jacobson radical of
`A`, the quotient map `A → A ⧸ J` factors through an `A`-algebra map `B → A ⧸ J`. -/
theorem of_le_jacobson_of_algHom [Module.Flat A B] {J : Ideal A}
    (hJ : J ≤ (⊥ : Ideal A).jacobson) (f : B →ₐ[A] A ⧸ J) : Module.FaithfullyFlat A B := by
  refine ⟨fun m hm h ↦ hm.ne_top ?_⟩
  rw [Ideal.smul_top_eq_map, Submodule.restrictScalars_eq_top_iff] at h
  have hJm : J ≤ m := hJ.trans (sInf_le ⟨bot_le, hm⟩)
  -- The image of `m` in `A ⧸ J` is the image of `m B` under `f`, hence the unit ideal.
  have hmap : m.map (Ideal.Quotient.mk J) = ⊤ := by
    rw [← Ideal.Quotient.algebraMap_eq, ← f.comp_algebraMap, ← Ideal.map_map, h, Ideal.map_top]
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
  refine Submodule.smul_induction_on (p := fun x : M ↦ (Submodule.Quotient.mk x :
    M ⧸ J • (⊤ : Submodule A M)) ∈ m.map (Ideal.Quotient.mk J) • ⊤) hx (fun r hr y _ ↦ ?_)
    fun y z hy hz ↦ ?_
  · rw [← Module.Quotient.mk_smul_mk]
    exact Submodule.smul_mem_smul (Ideal.mem_map_of_mem _ hr) Submodule.mem_top
  · rw [Submodule.Quotient.mk_add]
    exact add_mem hy hz

end Module.FaithfullyFlat

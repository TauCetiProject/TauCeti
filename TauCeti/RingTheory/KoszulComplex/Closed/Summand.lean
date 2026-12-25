/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.KoszulComplex.FirstHomology

/-!
# First Koszul homology after adjoining closed generators

Let `φ : M → R` and let `I` be its image ideal. On `M × N` extend `φ` by zero on `N`.
In degree one the old Koszul boundaries survive in the first factor. The mixed
wedges contribute exactly `I • N` in the second. Thus the new first homology is the
product of the original one and `N / I N`, with no exactness or freeness assumption.
-/

public section

noncomputable section

namespace TauCeti

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] (φ : Module.Dual R M)
  (N : Type*) [AddCommGroup N] [Module R N]

namespace koszulComplex

private theorem fst_mem_ker (z : LinearMap.ker (φ.coprod (0 : Module.Dual R N))) :
    z.val.1 ∈ LinearMap.ker φ := by
  simpa only [LinearMap.mem_ker, LinearMap.coprod_apply, LinearMap.zero_apply, add_zero]
    using z.property

private def splitClass : LinearMap.ker (φ.coprod (0 : Module.Dual R N)) →ₗ[R]
    (koszulComplex φ).homology 1 × (N ⧸ (LinearMap.range φ • (⊤ : Submodule R N))) :=
  let f := (LinearMap.ker (φ.coprod (0 : Module.Dual R N))).subtype
  let g := ((LinearMap.fst R M N) ∘ₗ f).codRestrict (LinearMap.ker φ) (fst_mem_ker φ N)
  (classOne φ ∘ₗ g).prod
    ((LinearMap.range φ • (⊤ : Submodule R N)).mkQ ∘ₗ (LinearMap.snd R M N) ∘ₗ f)

private theorem splitClass_apply (z : LinearMap.ker (φ.coprod (0 : Module.Dual R N))) :
    splitClass φ N z =
      (classOne φ ⟨z.val.1, fst_mem_ker φ N z⟩, Submodule.Quotient.mk z.val.2) :=
  rfl

private theorem splitClass_surjective : Function.Surjective (splitClass φ N) := by
  rintro ⟨x, y⟩
  obtain ⟨m, rfl⟩ := classOne_surjective φ x
  obtain ⟨n, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  exact ⟨⟨(m.val, n), by simp [LinearMap.mem_ker, LinearMap.mem_ker.mp m.property]⟩, rfl⟩

private theorem splitClass_eq_zero_iff (z : LinearMap.ker (φ.coprod (0 : Module.Dual R N))) :
    splitClass φ N z = 0 ↔ z.val ∈ koszulRelations (φ.coprod (0 : Module.Dual R N)) := by
  rw [splitClass_apply, koszulRelations_coprod_zero, Submodule.mem_prod]
  rw [Prod.mk_eq_zero, classOne_eq_zero_iff, Submodule.Quotient.mk_eq_zero]

/-- First Koszul homology splits into the old homology and the closed summand reduced
modulo the equation ideal. This holds even when the old complex is not exact. -/
def homologyOneCoprodZeroEquiv :
    (koszulComplex (φ.coprod (0 : Module.Dual R N))).homology 1 ≃ₗ[R]
      (koszulComplex φ).homology 1 × (N ⧸ (LinearMap.range φ • (⊤ : Submodule R N))) :=
  homologyOneEquivOfSurjective _ (splitClass φ N) (splitClass_surjective φ N)
    (splitClass_eq_zero_iff φ N)

@[simp] theorem homologyOneCoprodZeroEquiv_classOne
    (z : LinearMap.ker (φ.coprod (0 : Module.Dual R N))) :
    homologyOneCoprodZeroEquiv φ N (classOne _ z) =
      (classOne φ ⟨z.val.1, by
        simpa only [LinearMap.mem_ker, LinearMap.coprod_apply, LinearMap.zero_apply, add_zero]
          using z.property⟩, Submodule.Quotient.mk z.val.2) := by
  rw [homologyOneCoprodZeroEquiv, homologyOneEquivOfSurjective_classOne, splitClass_apply]

end koszulComplex

end TauCeti

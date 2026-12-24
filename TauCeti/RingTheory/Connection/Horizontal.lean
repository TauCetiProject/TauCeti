/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Connection.Basic

/-!
# Horizontal sections and horizontal homomorphisms

For a derivation `d : Derivation R A Ω` and `A`-modules `M, N` with connections `c, c'`, this file
provides the `R`-module structure on horizontal sections and horizontal maps:

* `TauCeti.ModuleConnection.horizontalSections c`: the `R`-submodule `M^∇ = {m : M | c m = 0}` of
  horizontal sections;
* `TauCeti.ModuleConnection.horizontalHom c c'`: the `R`-submodule of horizontal `A`-linear maps
  `M →ₗ[A] N`;
* closure of `IsHorizontal` under `0`, `+`, `-`, `R`-scalar multiplication, and cancellation along
  horizontal maps that are surjective, or that remain injective after tensoring with `Ω`.

## Main definitions

* `TauCeti.ModuleConnection.horizontalSections`: the `R`-submodule of horizontal sections `M^∇`.
* `TauCeti.ModuleConnection.horizontalHom`: the `R`-submodule of horizontal `A`-linear maps.

## Main results

* `TauCeti.ModuleConnection.IsHorizontal.zero`, `.add`, `.neg`, `.sub`, `.smul`: `R`-module
  closure of horizontal maps.
* `TauCeti.ModuleConnection.IsHorizontal.map_mem_horizontalSections`: horizontal maps preserve
  horizontal sections.
* `TauCeti.ModuleConnection.IsHorizontal.of_comp_injective`, `.of_comp_surjective`: cancellation
  criteria for horizontality.

## References

* N. M. Katz, *Nilpotent connections and the monodromy theorem*, Publ. Math. IHÉS **39** (1970),
  §1.0.
-/

public section

open scoped TensorProduct

namespace TauCeti.ModuleConnection

section Semiring

variable {R A Ω : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
  [AddCommMonoid Ω] [Module A Ω] [Module R Ω] {d : Derivation R A Ω}
  {M N P : Type*} [AddCommMonoid M] [Module A M] [AddCommMonoid N] [Module A N]
  [AddCommMonoid P] [Module A P]

/-- The zero map between modules with connection is horizontal. -/
@[simp]
theorem isHorizontal_zero (c : ModuleConnection d M) (c' : ModuleConnection d N) :
    c.IsHorizontal c' (0 : M →ₗ[A] N) :=
  (isHorizontal_iff ..).mpr fun m ↦ by simp

/-- The sum of two horizontal maps is horizontal. -/
theorem IsHorizontal.add {c : ModuleConnection d M} {c' : ModuleConnection d N}
    {f g : M →ₗ[A] N} (hf : c.IsHorizontal c' f) (hg : c.IsHorizontal c' g) :
    c.IsHorizontal c' (f + g) :=
  (isHorizontal_iff ..).mpr fun m ↦ by
    simp only [LinearMap.add_apply, map_add, LinearMap.rTensor_add,
      (isHorizontal_iff ..).mp hf m, (isHorizontal_iff ..).mp hg m]

/-- Scaling a horizontal map by an element of the base semiring `R` preserves horizontality. -/
theorem IsHorizontal.smul [Module R N] [IsScalarTower R A N]
    {c : ModuleConnection d M} {c' : ModuleConnection d N} {f : M →ₗ[A] N}
    (hf : c.IsHorizontal c' f) (r : R) : c.IsHorizontal c' (r • f) :=
  (isHorizontal_iff ..).mpr fun m ↦ by
    rw [LinearMap.smul_apply, map_smul_of_tower, (isHorizontal_iff ..).mp hf m,
      ← algebraMap_smul A r f, LinearMap.rTensor_smul, LinearMap.smul_apply, algebraMap_smul]

/-- The `R`-submodule of horizontal sections `M^∇ = ker ∇` of a module with connection. -/
def horizontalSections [Module R M] [IsScalarTower R A M] (c : ModuleConnection d M) :
    Submodule R M :=
  LinearMap.ker c.toLinearMap

@[simp]
theorem mem_horizontalSections [Module R M] [IsScalarTower R A M] (c : ModuleConnection d M)
    {m : M} : m ∈ c.horizontalSections ↔ c m = 0 := by
  rw [horizontalSections, LinearMap.mem_ker, toLinearMap_apply]

/-- A horizontal map sends horizontal sections to horizontal sections. -/
theorem IsHorizontal.map_mem_horizontalSections [Module R M] [IsScalarTower R A M]
    [Module R N] [IsScalarTower R A N] {c : ModuleConnection d M} {c' : ModuleConnection d N}
    {f : M →ₗ[A] N} (hf : c.IsHorizontal c' f) {m : M} (hm : m ∈ c.horizontalSections) :
    f m ∈ c'.horizontalSections := by
  rw [mem_horizontalSections] at hm ⊢
  rw [(isHorizontal_iff ..).mp hf m, hm, map_zero]

/-- The `R`-submodule of horizontal `A`-linear maps between two modules with connection. -/
def horizontalHom [Module R N] [IsScalarTower R A N] (c : ModuleConnection d M)
    (c' : ModuleConnection d N) : Submodule R (M →ₗ[A] N) where
  carrier := {f | c.IsHorizontal c' f}
  zero_mem' := isHorizontal_zero c c'
  add_mem' hf hg := hf.add hg
  smul_mem' r _ hf := hf.smul r

@[simp]
theorem mem_horizontalHom [Module R N] [IsScalarTower R A N] (c : ModuleConnection d M)
    (c' : ModuleConnection d N) {f : M →ₗ[A] N} :
    f ∈ c.horizontalHom c' ↔ c.IsHorizontal c' f :=
  Iff.rfl

/-- If `g ∘ f` and `g` are horizontal and `g ⊗ id_Ω` is injective, then `f` is horizontal. -/
theorem IsHorizontal.of_comp_injective {c : ModuleConnection d M} {c' : ModuleConnection d N}
    {c'' : ModuleConnection d P} {f : M →ₗ[A] N} {g : N →ₗ[A] P}
    (hgf : c.IsHorizontal c'' (g.comp f)) (hg : c'.IsHorizontal c'' g)
    (hinj : Function.Injective (g.rTensor Ω)) : c.IsHorizontal c' f :=
  (isHorizontal_iff ..).mpr fun m ↦ hinj <| by
    rw [← (isHorizontal_iff ..).mp hg (f m), ← LinearMap.comp_apply,
      (isHorizontal_iff ..).mp hgf m, LinearMap.rTensor_comp, LinearMap.comp_apply]

/-- If `g ∘ f` and `f` are horizontal and `f` is surjective, then `g` is horizontal. -/
theorem IsHorizontal.of_comp_surjective {c : ModuleConnection d M} {c' : ModuleConnection d N}
    {c'' : ModuleConnection d P} {f : M →ₗ[A] N} {g : N →ₗ[A] P}
    (hgf : c.IsHorizontal c'' (g.comp f)) (hf : c.IsHorizontal c' f)
    (hsurj : Function.Surjective f) : c'.IsHorizontal c'' g :=
  (isHorizontal_iff ..).mpr fun n ↦ by
    obtain ⟨m, rfl⟩ := hsurj n
    rw [← LinearMap.comp_apply, (isHorizontal_iff ..).mp hgf m, LinearMap.rTensor_comp,
      LinearMap.comp_apply, ← (isHorizontal_iff ..).mp hf m]

end Semiring

section Neg

variable {R A Ω : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
  [AddCommMonoid Ω] [Module A Ω] [Module R Ω] {d : Derivation R A Ω}
  {M N : Type*} [AddCommMonoid M] [Module A M] [AddCommGroup N] [Module A N]

/-- The negation of a horizontal map is horizontal. -/
theorem IsHorizontal.neg {c : ModuleConnection d M} {c' : ModuleConnection d N}
    {f : M →ₗ[A] N} (hf : c.IsHorizontal c' f) : c.IsHorizontal c' (-f) :=
  -- Both sides are additive inverses of `c' (f m)`.
  (isHorizontal_iff ..).mpr fun m ↦ left_neg_eq_right_neg (a := c' (f m))
    (by rw [← map_add, LinearMap.neg_apply, neg_add_cancel, map_zero])
    (by rw [(isHorizontal_iff ..).mp hf m, ← LinearMap.add_apply, ← LinearMap.rTensor_add,
      add_neg_cancel, LinearMap.rTensor_zero, LinearMap.zero_apply])

/-- The difference of two horizontal maps is horizontal. -/
theorem IsHorizontal.sub {c : ModuleConnection d M} {c' : ModuleConnection d N}
    {f g : M →ₗ[A] N} (hf : c.IsHorizontal c' f) (hg : c.IsHorizontal c' g) :
    c.IsHorizontal c' (f - g) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

end Neg

end TauCeti.ModuleConnection

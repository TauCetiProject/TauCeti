/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Flat.Basic
public import TauCeti.RingTheory.Connection.Flat

/-!
# The connection on a horizontal submodule

Let `∇` be a connection on `M` and `P ⊆ M` a submodule such that `P ⊗ Ω → M ⊗ Ω` is injective, for
example with `Ω` flat or `P` a direct summand. If `∇ P ⊆ P ⊗ Ω`, there is a unique connection on
`P` for which the inclusion is horizontal. For flat `Ω` this applies to the kernel of a horizontal
map.

## References

* N. M. Katz, *Nilpotent connections and the monodromy theorem*, Publ. Math. IHÉS 39 (1970), §1.
-/

public section

open TensorProduct

namespace TauCeti.ModuleConnection

variable {R A Ω M N : Type*} [CommRing R] [CommRing A] [Algebra R A] [AddCommGroup Ω] [Module A Ω]
  [Module R Ω] [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N] {d : Derivation R A Ω}

/-- **The connection on a horizontal submodule** `P` of a module with connection `∇`: if
`P ⊗ Ω → M ⊗ Ω` is injective and `∇ P ⊆ P ⊗ Ω`, then `∇` restricts to a connection on `P`. -/
noncomputable def restrict (c : ModuleConnection d M) (P : Submodule A M)
    (hP : Function.Injective (P.subtype.rTensor Ω))
    (h : ∀ m ∈ P, c m ∈ LinearMap.range (P.subtype.rTensor Ω)) : ModuleConnection d P where
  toFun m := (LinearEquiv.ofInjective _ hP).symm ⟨c m, h m m.property⟩
  map_zero' := hP (by simp)
  map_add' m n := hP (by simp)
  leibniz' a m := hP (by simp [c.leibniz])

variable {c : ModuleConnection d M} {P : Submodule A M}

/-- The restricted connection has the values of the given one. -/
@[simp]
theorem rTensor_subtype_restrict (hP : Function.Injective (P.subtype.rTensor Ω))
    (h : ∀ m ∈ P, c m ∈ LinearMap.range (P.subtype.rTensor Ω)) (m : P) :
    P.subtype.rTensor Ω (c.restrict P hP h m) = c m :=
  LinearEquiv.ofInjective_symm_apply (h := hP) (P.subtype.rTensor Ω) ⟨c m, h m m.property⟩

/-- The inclusion of a horizontal submodule is horizontal. -/
theorem isHorizontal_subtype_restrict (hP : Function.Injective (P.subtype.rTensor Ω))
    (h : ∀ m ∈ P, c m ∈ LinearMap.range (P.subtype.rTensor Ω)) :
    (c.restrict P hP h).IsHorizontal c P.subtype :=
  (isHorizontal_iff ..).2 fun m ↦ (rTensor_subtype_restrict hP h m).symm

/-- The restricted connection is the only one for which the inclusion is horizontal. -/
theorem eq_restrict_iff (hP : Function.Injective (P.subtype.rTensor Ω))
    (h : ∀ m ∈ P, c m ∈ LinearMap.range (P.subtype.rTensor Ω)) (c' : ModuleConnection d P) :
    c' = c.restrict P hP h ↔ c'.IsHorizontal c P.subtype := by
  refine ⟨by rintro rfl; exact isHorizontal_subtype_restrict hP h, fun hc ↦ ?_⟩
  ext m
  exact hP (((isHorizontal_iff ..).1 hc m).symm.trans (rTensor_subtype_restrict hP h m).symm)

/-- A horizontal map with values in a horizontal submodule is horizontal for the restricted
connection. -/
theorem IsHorizontal.codRestrict {cN : ModuleConnection d N} {f : N →ₗ[A] M}
    (hf : cN.IsHorizontal c f) (hP : Function.Injective (P.subtype.rTensor Ω))
    (h : ∀ m ∈ P, c m ∈ LinearMap.range (P.subtype.rTensor Ω)) (hfP : ∀ n, f n ∈ P) :
    cN.IsHorizontal (c.restrict P hP h) (f.codRestrict P hfP) := by
  refine (isHorizontal_iff ..).2 fun n ↦ hP ?_
  rw [rTensor_subtype_restrict, ← LinearMap.comp_apply, ← LinearMap.rTensor_comp,
    LinearMap.subtype_comp_codRestrict]
  exact (isHorizontal_iff ..).1 hf n

/-- The kernel of a horizontal map is a horizontal submodule when `Ω` is flat. -/
theorem IsHorizontal.apply_mem_range_rTensor_ker [Module.Flat A Ω] {cN : ModuleConnection d N}
    {f : M →ₗ[A] N} (hf : c.IsHorizontal cN f) {m : M} (hm : m ∈ LinearMap.ker f) :
    c m ∈ LinearMap.range ((LinearMap.ker f).subtype.rTensor Ω) := by
  refine (Module.Flat.rTensor_exact Ω (LinearMap.exact_subtype_ker_map f) (c m)).1 ?_
  rw [← (isHorizontal_iff ..).1 hf m, LinearMap.mem_ker.1 hm, map_zero]

/-- **The connection on the kernel of a horizontal map**, for flat `Ω`. -/
noncomputable def ker [Module.Flat A Ω] {cN : ModuleConnection d N} {f : M →ₗ[A] N}
    (hf : c.IsHorizontal cN f) : ModuleConnection d (LinearMap.ker f) :=
  c.restrict _ (Module.Flat.rTensor_preserves_injective_linearMap _ (Submodule.subtype_injective _))
    fun _ ↦ hf.apply_mem_range_rTensor_ker

/-- The inclusion of the kernel of a horizontal map is horizontal. -/
theorem isHorizontal_subtype_ker [Module.Flat A Ω] {cN : ModuleConnection d N} {f : M →ₗ[A] N}
    (hf : c.IsHorizontal cN f) : (ker hf).IsHorizontal c (LinearMap.ker f).subtype :=
  isHorizontal_subtype_restrict ..

end TauCeti.ModuleConnection

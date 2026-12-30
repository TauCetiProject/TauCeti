/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Flat.Basic
public import TauCeti.RingTheory.Connection.Flat
import TauCeti.LinearAlgebra.Exact

/-!
# The connection on a horizontal submodule

Let `∇` be a connection on `M` and `P ⊆ M` a submodule such that `P ⊗ Ω → M ⊗ Ω` is injective, for
example when `Ω` is flat or `P` is a direct summand. If `∇ P ⊆ P ⊗ Ω`, there is a unique connection
on `P` for which the inclusion is horizontal (`TauCeti.ModuleConnection.restrict`).

For a horizontal map `f : M →ₗ[A] N`, right-exactness of tensor products shows that `ker f` is a
horizontal submodule as soon as `(range f) ⊗ Ω → N ⊗ Ω` is injective
(`TauCeti.ModuleConnection.IsHorizontal.apply_mem_range_rTensor_ker`), and if `(ker f) ⊗ Ω → M ⊗ Ω`
is also injective, `ker f` carries the unique induced connection
`TauCeti.ModuleConnection.IsHorizontal.kerConnection`. Both injectivity hypotheses hold whenever `Ω`
is flat or the relevant submodule is a direct summand
(`LinearMap.rTensor_injective_of_isComplemented`).

## Main definitions

* `TauCeti.ModuleConnection.restrict`: the connection on a horizontal submodule `P`.
* `TauCeti.ModuleConnection.IsHorizontal.kerConnection`: the connection on the kernel of a
  horizontal map.

## Main results

* `TauCeti.ModuleConnection.rTensor_subtype_restrict`,
  `TauCeti.ModuleConnection.isHorizontal_subtype_restrict`,
  `TauCeti.ModuleConnection.eq_restrict_iff`,
  `TauCeti.ModuleConnection.IsHorizontal.codRestrict`: characteristic API for `restrict`.
* `TauCeti.ModuleConnection.IsHorizontal.apply_mem_range_rTensor_ker`,
  `TauCeti.ModuleConnection.IsHorizontal.apply_mem_range_rTensor_ker_of_flat`: `ker f` is a
  horizontal submodule.
* `TauCeti.ModuleConnection.coe_contract_restrict`,
  `TauCeti.ModuleConnection.coe_evalDerivation_restrict`,
  `TauCeti.ModuleConnection.IsFlat.restrict`: contraction, covariant derivative, and flatness on a
  horizontal submodule.
* `TauCeti.ModuleConnection.IsHorizontal.rTensor_subtype_kerConnection`,
  `TauCeti.ModuleConnection.IsHorizontal.isHorizontal_subtype_kerConnection`,
  `TauCeti.ModuleConnection.IsHorizontal.eq_kerConnection_iff`,
  `TauCeti.ModuleConnection.IsHorizontal.codRestrict_kerConnection`,
  `TauCeti.ModuleConnection.IsHorizontal.coe_evalDerivation_kerConnection`,
  `TauCeti.ModuleConnection.IsFlat.kerConnection`: characteristic API, universal property,
  covariant derivative, and flatness for `kerConnection`.

The image of a horizontal map is stable by
`TauCeti.ModuleConnection.IsHorizontal.apply_mem_range_rTensor_range`. When the tensor
of the image inclusion is injective, the factorization onto the image is horizontal by
`TauCeti.ModuleConnection.IsHorizontal.rangeRestrict`.

## References

* N. M. Katz, *Nilpotent connections and the monodromy theorem*, Publ. Math. IHÉS 39 (1970), §1.
-/

public section

open TensorProduct

namespace TauCeti.ModuleConnection

section Restrict

variable {R A Ω M N : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A] [AddCommMonoid Ω]
  [Module A Ω] [Module R Ω] [AddCommMonoid M] [Module A M] [AddCommMonoid N] [Module A N]
  {d : Derivation R A Ω}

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

/-- A horizontal map takes values in a stable submodule, its image. This uses no
injectivity assumption on the tensor of the image inclusion. -/
theorem IsHorizontal.apply_mem_range_rTensor_range {cN : ModuleConnection d N} {f : M →ₗ[A] N}
    (hf : c.IsHorizontal cN f) {n : N} (hn : n ∈ LinearMap.range f) :
    cN n ∈ LinearMap.range ((LinearMap.range f).subtype.rTensor Ω) := by
  obtain ⟨m, rfl⟩ := hn
  rw [← LinearMap.rTensor_range]
  exact ⟨c m, ((isHorizontal_iff ..).mp hf m).symm⟩

/-- The surjection onto the image of a horizontal map is horizontal for the induced
connection. Together with `isHorizontal_subtype_restrict` this gives the image factorization. -/
theorem IsHorizontal.rangeRestrict {cN : ModuleConnection d N} {f : M →ₗ[A] N}
    (hf : c.IsHorizontal cN f) (hi : Function.Injective ((LinearMap.range f).subtype.rTensor Ω)) :
    c.IsHorizontal (cN.restrict (LinearMap.range f) hi
      fun _ hn ↦ hf.apply_mem_range_rTensor_range hn) f.rangeRestrict :=
  hf.codRestrict hi (fun _ hn ↦ hf.apply_mem_range_rTensor_range hn) (LinearMap.mem_range_self f)

/-- Contraction of `c.restrict P hP h` agrees with contraction of `c` on `P`. -/
@[simp]
theorem coe_contract_restrict [Module R M] [IsScalarTower R A M]
    (c : ModuleConnection d M) (P : Submodule A M)
    (hP : Function.Injective (P.subtype.rTensor Ω))
    (h : ∀ m ∈ P, c m ∈ LinearMap.range (P.subtype.rTensor Ω)) (φ : Ω →ₗ[A] A) (m : P) :
    ((c.restrict P hP h).contract φ m : M) = c.contract φ m :=
  ((isHorizontal_subtype_restrict hP h).contract φ m).symm

end Restrict

section Ker

variable {R A Ω M N L : Type*} [CommSemiring R] [CommRing A] [Algebra R A] [AddCommGroup Ω]
  [Module A Ω] [Module R Ω] [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
  [AddCommMonoid L] [Module A L] {d : Derivation R A Ω} {c : ModuleConnection d M}

/-- The kernel of a horizontal map is a horizontal submodule whenever `(range f) ⊗ Ω → N ⊗ Ω` is
injective. -/
theorem IsHorizontal.apply_mem_range_rTensor_ker {cN : ModuleConnection d N} {f : M →ₗ[A] N}
    (hf : c.IsHorizontal cN f) (hr : Function.Injective ((LinearMap.range f).subtype.rTensor Ω))
    {m : M} (hm : m ∈ LinearMap.ker f) :
    c m ∈ LinearMap.range ((LinearMap.ker f).subtype.rTensor Ω) := by
  have hex : Function.Exact ((LinearMap.ker f).subtype.rTensor Ω) (f.rangeRestrict.rTensor Ω) :=
    rTensor_exact Ω f.exact_subtype_rangeRestrict f.surjective_rangeRestrict
  refine (hex (c m)).1 (hr ?_)
  rw [← LinearMap.comp_apply, ← LinearMap.rTensor_comp, LinearMap.subtype_comp_rangeRestrict,
    ← (isHorizontal_iff ..).1 hf m, LinearMap.mem_ker.1 hm, map_zero, map_zero]

/-- The kernel of a horizontal map is a horizontal submodule when `Ω` is flat. -/
theorem IsHorizontal.apply_mem_range_rTensor_ker_of_flat [Module.Flat A Ω]
    {cN : ModuleConnection d N} {f : M →ₗ[A] N} (hf : c.IsHorizontal cN f) {m : M}
    (hm : m ∈ LinearMap.ker f) :
    c m ∈ LinearMap.range ((LinearMap.ker f).subtype.rTensor Ω) :=
  hf.apply_mem_range_rTensor_ker
    (Module.Flat.rTensor_preserves_injective_linearMap _ (Submodule.subtype_injective _)) hm

/-- **The connection on the kernel of a horizontal map**, whenever `(range f) ⊗ Ω → N ⊗ Ω` and
`(ker f) ⊗ Ω → M ⊗ Ω` are injective (for example when `Ω` is flat or the submodules are direct
summands). -/
noncomputable def IsHorizontal.kerConnection {cN : ModuleConnection d N} {f : M →ₗ[A] N}
    (hf : c.IsHorizontal cN f) (hr : Function.Injective ((LinearMap.range f).subtype.rTensor Ω))
    (hk : Function.Injective ((LinearMap.ker f).subtype.rTensor Ω)) :
    ModuleConnection d (LinearMap.ker f) :=
  c.restrict _ hk fun _ ↦ hf.apply_mem_range_rTensor_ker hr

/-- The kernel connection has the values of `c` under the inclusion `(ker f) ⊗ Ω → M ⊗ Ω`. -/
@[simp]
theorem IsHorizontal.rTensor_subtype_kerConnection {cN : ModuleConnection d N} {f : M →ₗ[A] N}
    (hf : c.IsHorizontal cN f) (hr : Function.Injective ((LinearMap.range f).subtype.rTensor Ω))
    (hk : Function.Injective ((LinearMap.ker f).subtype.rTensor Ω)) (m : LinearMap.ker f) :
    (LinearMap.ker f).subtype.rTensor Ω (hf.kerConnection hr hk m) = c m :=
  rTensor_subtype_restrict hk (fun _ ↦ hf.apply_mem_range_rTensor_ker hr) m

/-- The inclusion of the kernel of a horizontal map is horizontal. -/
theorem IsHorizontal.isHorizontal_subtype_kerConnection {cN : ModuleConnection d N} {f : M →ₗ[A] N}
    (hf : c.IsHorizontal cN f) (hr : Function.Injective ((LinearMap.range f).subtype.rTensor Ω))
    (hk : Function.Injective ((LinearMap.ker f).subtype.rTensor Ω)) :
    (hf.kerConnection hr hk).IsHorizontal c (LinearMap.ker f).subtype :=
  isHorizontal_subtype_restrict ..

/-- The kernel connection is the unique connection on `ker f` for which the inclusion is
horizontal. -/
theorem IsHorizontal.eq_kerConnection_iff {cN : ModuleConnection d N} {f : M →ₗ[A] N}
    (hf : c.IsHorizontal cN f) (hr : Function.Injective ((LinearMap.range f).subtype.rTensor Ω))
    (hk : Function.Injective ((LinearMap.ker f).subtype.rTensor Ω))
    (c' : ModuleConnection d (LinearMap.ker f)) :
    c' = hf.kerConnection hr hk ↔ c'.IsHorizontal c (LinearMap.ker f).subtype :=
  eq_restrict_iff hk (fun _ ↦ hf.apply_mem_range_rTensor_ker hr) c'

/-- Universal property of the kernel connection: a horizontal map `g : L →ₗ[A] M` factoring through
`ker f` is horizontal for `hf.kerConnection`. -/
theorem IsHorizontal.codRestrict_kerConnection {cN : ModuleConnection d N}
    {cL : ModuleConnection d L}
    {f : M →ₗ[A] N} (hf : c.IsHorizontal cN f)
    (hr : Function.Injective ((LinearMap.range f).subtype.rTensor Ω))
    (hk : Function.Injective ((LinearMap.ker f).subtype.rTensor Ω)) {g : L →ₗ[A] M}
    (hg : cL.IsHorizontal c g) (hfg : ∀ x, g x ∈ LinearMap.ker f) :
    cL.IsHorizontal (hf.kerConnection hr hk) (g.codRestrict (LinearMap.ker f) hfg) :=
  hg.codRestrict hk (fun _ ↦ hf.apply_mem_range_rTensor_ker hr) hfg

/-- Contraction of `hf.kerConnection hr hk` agrees with contraction of `c` on `ker f`. -/
@[simp]
theorem IsHorizontal.coe_contract_kerConnection [Module R M] [IsScalarTower R A M]
    {cN : ModuleConnection d N} {f : M →ₗ[A] N}
    (hf : c.IsHorizontal cN f) (hr : Function.Injective ((LinearMap.range f).subtype.rTensor Ω))
    (hk : Function.Injective ((LinearMap.ker f).subtype.rTensor Ω))
    (φ : Ω →ₗ[A] A) (m : LinearMap.ker f) :
    ((hf.kerConnection hr hk).contract φ m : M) = c.contract φ m :=
  ((hf.isHorizontal_subtype_kerConnection hr hk).contract φ m).symm

end Ker

section EvalRestrict

variable {R A M : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [AddCommMonoid M] [Module A M] [Module R M] [IsScalarTower R A M]

/-- Covariant derivative of `c.restrict P hP h` agrees with `c.evalDerivation` on `P`. -/
@[simp]
theorem coe_evalDerivation_restrict (c : ModuleConnection (KaehlerDifferential.D R A) M)
    (P : Submodule A M) (hP : Function.Injective (P.subtype.rTensor Ω[A⁄R]))
    (h : ∀ m ∈ P, c m ∈ LinearMap.range (P.subtype.rTensor Ω[A⁄R]))
    (D : Derivation R A A) (m : P) :
    ((c.restrict P hP h).evalDerivation D m : M) = c.evalDerivation D m :=
  ((isHorizontal_subtype_restrict hP h).evalDerivation D m).symm

end EvalRestrict

section Eval

variable {R A M : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [AddCommGroup M] [Module A M] [Module R M] [IsScalarTower R A M]

/-- A horizontal submodule of a flat connection is flat. -/
theorem IsFlat.restrict {c : ModuleConnection (KaehlerDifferential.D R A) M} (hc : c.IsFlat)
    (P : Submodule A M) (hP : Function.Injective (P.subtype.rTensor Ω[A⁄R]))
    (h : ∀ m ∈ P, c m ∈ LinearMap.range (P.subtype.rTensor Ω[A⁄R])) :
    (c.restrict P hP h).IsFlat :=
  (isHorizontal_subtype_restrict hP h).isFlat_of_injective Subtype.val_injective hc

section KerEval

variable {N : Type*} [AddCommGroup N] [Module A N]

/-- Covariant derivative of `hf.kerConnection hr hk` agrees with `c.evalDerivation` on
`ker f`. -/
@[simp]
theorem IsHorizontal.coe_evalDerivation_kerConnection
    {c : ModuleConnection (KaehlerDifferential.D R A) M}
    {cN : ModuleConnection (KaehlerDifferential.D R A) N} {f : M →ₗ[A] N}
    (hf : c.IsHorizontal cN f)
    (hr : Function.Injective ((LinearMap.range f).subtype.rTensor Ω[A⁄R]))
    (hk : Function.Injective ((LinearMap.ker f).subtype.rTensor Ω[A⁄R]))
    (D : Derivation R A A) (m : LinearMap.ker f) :
    ((hf.kerConnection hr hk).evalDerivation D m : M) = c.evalDerivation D m :=
  coe_evalDerivation_restrict c (LinearMap.ker f) hk
    (fun _ ↦ hf.apply_mem_range_rTensor_ker hr) D m

/-- The kernel connection of a horizontal map out of a flat connection is flat. -/
theorem IsFlat.kerConnection {c : ModuleConnection (KaehlerDifferential.D R A) M}
    (hc : c.IsFlat) {cN : ModuleConnection (KaehlerDifferential.D R A) N} {f : M →ₗ[A] N}
    (hf : c.IsHorizontal cN f)
    (hr : Function.Injective ((LinearMap.range f).subtype.rTensor Ω[A⁄R]))
    (hk : Function.Injective ((LinearMap.ker f).subtype.rTensor Ω[A⁄R])) :
    (hf.kerConnection hr hk).IsFlat :=
  hc.restrict (LinearMap.ker f) hk (fun _ ↦ hf.apply_mem_range_rTensor_ker hr)

end KerEval

end Eval

end TauCeti.ModuleConnection

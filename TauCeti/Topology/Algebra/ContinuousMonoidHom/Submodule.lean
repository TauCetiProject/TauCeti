/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Submodule.Defs
public import Mathlib.Algebra.Module.Hom
public import Mathlib.Topology.Algebra.ConstMulAction
public import Mathlib.Topology.Algebra.Monoid.Defs
public import Mathlib.Topology.LocallyConstant.Basic

/-!
# Continuous and locally constant additive homomorphisms as submodules

Let `A` be a topological additive monoid and `M` a topological `R`-module whose additive structure
is a commutative group. The additive homomorphisms `A →+ M` form an `R`-module, and this file
singles out two submodules of it:

* `TauCeti.continuousAddHom A R M`, the continuous homomorphisms;
* `TauCeti.locallyConstantAddHom A R M`, the locally constant ones, which lie among the continuous
  ones (`TauCeti.locallyConstantAddHom_le_continuousAddHom`).

For `A = Additive Kˣ` and `M = E`, with `K` and `E` finite extensions of `ℚ_p`, these are the
spaces of continuous additive characters of `Kˣ` and of smooth ones, and for the diagonal torus
`A = Additive (Fin n → Kˣ)` those of `T(K)`. Ding (§2.1) writes `Hom(Kˣ, E)` and `Hom(T(K), E)`
for the locally `ℚ_p`-analytic characters; that these agree with the continuous ones is a known
fact that the library does not prove. Their smooth subspaces are `Hom_sm(Kˣ, E)` and
`Hom_sm(T(K), E)`. An additive homomorphism out of a topological group is locally constant
exactly when its kernel is open (`AddMonoidHom.isOpen_ker_iff_eventually_eq_zero` and
`AddMonoidHom.isLocallyConstant_of_isOpen_ker`).

## References

* Y. Ding, *p-adic Hodge parameters in the crystabelline representations of `GL_n`*,
  Publ. Math. IHÉS 142 (2025), §2.1.
-/

public section

namespace TauCeti

variable (A R M : Type*) [AddMonoid A] [TopologicalSpace A] [Semiring R] [AddCommGroup M]
  [Module R M]

/-- The continuous additive homomorphisms `A →+ M`, as an `R`-submodule. -/
def continuousAddHom [TopologicalSpace M] [ContinuousAdd M] [ContinuousConstSMul R M] :
    Submodule R (A →+ M) where
  carrier := {f | Continuous f}
  add_mem' hf hg := hf.add hg
  zero_mem' := continuous_const
  smul_mem' c _ hf := hf.const_smul c

/-- The locally constant additive homomorphisms `A →+ M`, as an `R`-submodule. -/
def locallyConstantAddHom : Submodule R (A →+ M) where
  carrier := {f | IsLocallyConstant f}
  add_mem' hf hg := hf.add hg
  zero_mem' := IsLocallyConstant.const 0
  smul_mem' c _ hf := hf.comp (c • ·)

variable {A R M}

@[simp]
theorem mem_continuousAddHom [TopologicalSpace M] [ContinuousAdd M] [ContinuousConstSMul R M]
    {f : A →+ M} : f ∈ continuousAddHom A R M ↔ Continuous f :=
  Iff.rfl

@[simp]
theorem mem_locallyConstantAddHom {f : A →+ M} :
    f ∈ locallyConstantAddHom A R M ↔ IsLocallyConstant f :=
  Iff.rfl

variable (A R M) in
/-- A locally constant additive homomorphism is continuous. -/
theorem locallyConstantAddHom_le_continuousAddHom [TopologicalSpace M] [ContinuousAdd M]
    [ContinuousConstSMul R M] :
    locallyConstantAddHom A R M ≤ continuousAddHom A R M :=
  fun _ hf ↦ IsLocallyConstant.continuous hf

end TauCeti

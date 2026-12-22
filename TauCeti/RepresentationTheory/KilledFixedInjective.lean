/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Basic.Finite.Defs
public import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Data.Fintype.EquivFin

/-!
# Finite modules killed by `n`, fixed by `U`, with `z - a` injective

Let `R` be a semiring, `G` a group and `M` an `R`-module with an action of `G`. For
`n : ℕ`, a subgroup `U ≤ G`, `z ∈ G` and `a ∈ R`, the module `M` *satisfies `(n, U, z, a)`*
(`TauCeti.FiniteKilledFixedInjective R n U z a M`) if it is finite and killed by `n`, `U` acts
trivially on it, and `m ↦ z • m - a • m` is injective on it.

The condition passes to submodules (`FiniteKilledFixedInjective.of_injective`), is monotone in `n`
and `U`, and depends on `z` only through its coset `z U`.

It is the hypothesis on the coefficient module in Selmer group counts at split places. There `G` is
the absolute Galois group of a number field, `M` a finite Galois module killed by a prime power `n`,
`U` a subgroup cut out by the split places that acts trivially on `M`, `z ∈ G`, and `a` the value
at `z` of the cyclotomic character modulo `n`. Together with Higman-projectivity of `M` over
`G ⧸ U` (`TauCeti.IsHigmanProjective`), it enters the bound on the trivialised cocycles
(`TauCeti.ContCohomology.trivializedCocycles`) and on the Selmer groups attached to the split
places. Injectivity of `z - a` on the finite module `M` makes `z - a` surjective, so a
homomorphism `M → μ_n` fixed by `G` vanishes: the dual module has no invariants.

## Main definitions

* `TauCeti.FiniteKilledFixedInjective R n U z a M`: `M` is finite, killed by `n`, fixed by `U`,
  and `z - a` is injective on `M`.

## Main results

* `TauCeti.FiniteKilledFixedInjective.of_injective`: the property passes along an injective
  `G`-equivariant `R`-linear map, so to submodules and to the first term of a short exact
  sequence.
* `TauCeti.FiniteKilledFixedInjective.of_dvd`, `TauCeti.FiniteKilledFixedInjective.of_le`:
  monotonicity in `n` and in `U`.
* `TauCeti.FiniteKilledFixedInjective.mul_right`: `z` may be replaced by `z * u` for `u ∈ U`.

## Provenance

`New.DiscreteModule.FiniteKilledFixedInj` and
`New.DiscreteModule.FiniteKilledFixedInj.left_of_isShortExact` in
`src/Lib/General/Algebra/CartanMap.lean` of grh-lean (https://github.com/lsernau/grh-lean, commit
`72fead1`, Apache 2.0, Copyright 2026 Anthropic, PBC). **Adapted**: the source asks for a discrete
topological module and `a : ℕ`; here `M` is any module with an action of `G`, `a` lies
in `R`, and the passage to the first term of a short exact sequence is stated for any injective
equivariant linear map.
-/

public section

namespace TauCeti

variable (R : Type*) {G : Type*} [Semiring R] [Group G] (n : ℕ) (U : Subgroup G) (z : G) (a : R)
  (M : Type*) [AddCommGroup M] [Module R M] [MulAction G M]

/-- **The condition `(n, U, z, a)`.** The module `M` is finite and killed by `n`, the subgroup `U`
acts trivially on it, and `m ↦ z • m - a • m` is injective on it. -/
structure FiniteKilledFixedInjective : Prop where
  /-- The module is finite. -/
  finite : Finite M
  /-- The module is killed by `n`. -/
  nsmul_eq_zero (m : M) : n • m = 0
  /-- The subgroup `U` acts trivially. -/
  smul_eq_self (g : G) (hg : g ∈ U) (m : M) : g • m = m
  /-- The map `m ↦ z • m - a • m` is injective. -/
  injective : Function.Injective fun m : M ↦ z • m - a • m

namespace FiniteKilledFixedInjective

variable {R n U z a M} {N : Type*} [AddCommGroup N] [Module R N] [MulAction G N]

/-- **Passing to submodules.** If `f : M → N` is injective, `R`-linear and `G`-equivariant and `N`
satisfies `(n, U, z, a)`, then so does `M`. In particular the first term of a short exact sequence
satisfies `(n, U, z, a)` when the middle term does. -/
theorem of_injective (h : FiniteKilledFixedInjective R n U z a N) (f : M →ₗ[R] N)
    (hf : Function.Injective f) (hf_smul : ∀ (g : G) (m : M), f (g • m) = g • f m) :
    FiniteKilledFixedInjective R n U z a M where
  finite := have := h.finite; Finite.of_injective f hf
  nsmul_eq_zero m := hf <| by rw [map_nsmul, h.nsmul_eq_zero, map_zero]
  smul_eq_self g hg m := hf <| by rw [hf_smul, h.smul_eq_self g hg]
  injective m m' hm := hf <| h.injective <| by
    simpa only [map_sub, hf_smul, map_smul] using congrArg f hm

/-- **Monotonicity in `n`.** A module killed by `n` is killed by every multiple of `n`. -/
theorem of_dvd (h : FiniteKilledFixedInjective R n U z a M) {n' : ℕ} (hn : n ∣ n') :
    FiniteKilledFixedInjective R n' U z a M where
  finite := h.finite
  nsmul_eq_zero m := by
    obtain ⟨k, rfl⟩ := hn
    rw [mul_comm, mul_nsmul, h.nsmul_eq_zero]
  smul_eq_self := h.smul_eq_self
  injective := h.injective

/-- **Monotonicity in `U`.** A module fixed by `U` is fixed by every subgroup of `U`. -/
theorem of_le (h : FiniteKilledFixedInjective R n U z a M) {U' : Subgroup G} (hU : U' ≤ U) :
    FiniteKilledFixedInjective R n U' z a M where
  finite := h.finite
  nsmul_eq_zero := h.nsmul_eq_zero
  smul_eq_self g hg := h.smul_eq_self g (hU hg)
  injective := h.injective

/-- **Changing `z` within its coset.** Since `U` acts trivially, `z` may be replaced by `z * u`
for any `u ∈ U`. -/
theorem mul_right (h : FiniteKilledFixedInjective R n U z a M) {u : G} (hu : u ∈ U) :
    FiniteKilledFixedInjective R n U (z * u) a M where
  finite := h.finite
  nsmul_eq_zero := h.nsmul_eq_zero
  smul_eq_self := h.smul_eq_self
  injective m m' hm := h.injective <| by
    simpa only [mul_smul, h.smul_eq_self u hu] using hm

end FiniteKilledFixedInjective

end TauCeti

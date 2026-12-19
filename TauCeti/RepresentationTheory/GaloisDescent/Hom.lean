/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Finite.Defs
public import Mathlib.RepresentationTheory.Invariants
public import TauCeti.Algebra.Module.LinearMap.SemilinearConj

import TauCeti.RepresentationTheory.GaloisDescent.Span

/-!
# Galois descent for linear maps between semilinear representations

Let a finite group `G` act faithfully on a field `L`, and semilinearly on two `L`-vector spaces `M`
and `N`. Then `G` acts semilinearly on the space of `L`-linear maps from `M` to `N` by conjugation,
and the fixed vectors are the equivariant maps. So Galois descent applies to this space: the
equivariant maps span it over `L`. The spaces `M` and `N` can have infinite dimension.

## Main definitions

* `TauCeti.GaloisDescent.semilinearHomRep`: the conjugation action on linear maps, as a
  representation over `ℤ`.

## Main results

* `TauCeti.GaloisDescent.mem_invariants_semilinearHomRep`: the invariants are the equivariant maps.
* `TauCeti.GaloisDescent.span_equivariant_eq_top`: the equivariant maps span the space of linear
  maps.

## References

* K. S. Kedlaya, *Local monodromy of p-adic differential equations: an overview* (2005),
  Remark 4.2.5 and Lemma 4.3.2.
-/

public section

namespace TauCeti.GaloisDescent

section Rep

variable (G L M N : Type*) [Group G] [CommSemiring L] [MulAction G L]
  [AddCommMonoid M] [Module L M] [DistribMulAction G M] [SMulDistribClass G L M]
  [AddCommGroup N] [Module L N] [DistribMulAction G N] [SMulDistribClass G L N]

/-- The action of `G` by semilinear conjugation on the `L`-linear maps from `M` to `N`, as a
representation over `ℤ`. -/
def semilinearHomRep : Representation ℤ G (M →ₗ[L] N) where
  toFun g := AddMonoidHom.toIntLinearMap
    { toFun := fun f ↦ f.semilinearConj g
      map_zero' := LinearMap.semilinearConj_zero g
      map_add' := fun f₁ f₂ ↦ LinearMap.semilinearConj_add f₁ f₂ g }
  map_one' := LinearMap.ext fun f ↦ f.semilinearConj_one
  map_mul' g h := LinearMap.ext fun f ↦ f.semilinearConj_mul g h

variable {G L M N}

/-- The action on linear maps is semilinear conjugation. -/
@[simp]
theorem semilinearHomRep_apply (g : G) (f : M →ₗ[L] N) :
    semilinearHomRep G L M N g f = f.semilinearConj g :=
  (rfl)

/-- The invariants of the conjugation action on linear maps are the equivariant maps. -/
theorem mem_invariants_semilinearHomRep {f : M →ₗ[L] N} :
    f ∈ (semilinearHomRep G L M N).invariants ↔ ∀ (g : G) (x : M), f (g • x) = g • f x := by
  simp only [Representation.mem_invariants, semilinearHomRep_apply, f.semilinearConj_eq_self_iff]

end Rep

/-- **Galois descent for linear maps.** Let a finite group `G` act faithfully on a field `L`, and
semilinearly on `M` and `N`. The equivariant `L`-linear maps from `M` to `N` span the space of all
`L`-linear maps over `L`. -/
theorem span_equivariant_eq_top {G L M N : Type*} [Group G] [Finite G] [Field L]
    [MulSemiringAction G L] [FaithfulSMul G L]
    [AddCommMonoid M] [Module L M] [DistribMulAction G M] [SMulDistribClass G L M]
    [AddCommGroup N] [Module L N] [DistribMulAction G N] [SMulDistribClass G L N] :
    Submodule.span L {f : M →ₗ[L] N | ∀ (g : G) (x : M), f (g • x) = g • f x} = ⊤ := by
  rw [← span_invariants_eq_top (ρ := semilinearHomRep G L M N) fun g a f ↦
    LinearMap.semilinearConj_smul a f g]
  exact congrArg (Submodule.span L) (Set.ext fun f ↦ mem_invariants_semilinearHomRep.symm)

end TauCeti.GaloisDescent

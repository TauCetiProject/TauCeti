/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Connection.Quotient

/-!
# The connection on the cokernel of a horizontal map

Let `f : M →ₗ[A] N` be a horizontal map between modules with connection. The connection on `N`
sends the range of `f` into the range of `f ⊗ Ω`, so it induces a connection on the cokernel
`N ⧸ range f`. In contrast to the kernel, no flatness of `Ω` is needed. The cokernel has the
expected universal property among modules with connection, so cokernels of horizontal maps are
computed on the underlying modules.

## Main declarations

* `TauCeti.ModuleConnection.IsHorizontal.cokerConnection`: the connection on `N ⧸ range f`.
* `TauCeti.ModuleConnection.IsHorizontal.eq_cokerConnection_iff`: it is the only connection for
  which the projection from `N` is horizontal.
* `TauCeti.ModuleConnection.IsHorizontal.liftQ_cokerConnection`: its universal property.
* `TauCeti.ModuleConnection.IsHorizontal.isFlat_cokerConnection`: it is flat if the connection on
  `N` is flat.

## References

* N. M. Katz, *Nilpotent connections and the monodromy theorem*, Publ. Math. IHÉS 39 (1970), §1.
  <https://www.numdam.org/item/PMIHES_1970__39__175_0/>
-/

public section

open TensorProduct

namespace TauCeti.ModuleConnection

variable {R A Ω M N : Type*} [CommSemiring R] [CommRing A] [Algebra R A]
  [AddCommMonoid Ω] [Module A Ω] [Module R Ω] {d : Derivation R A Ω}
  [AddCommMonoid M] [Module A M] [AddCommGroup N] [Module A N]
  {c : ModuleConnection d M} {cN : ModuleConnection d N} {f : M →ₗ[A] N}

/-- The range of a horizontal map is a horizontal submodule. -/
theorem IsHorizontal.rTensor_mkQ_range_apply_eq_zero (hf : c.IsHorizontal cN f) {n : N}
    (hn : n ∈ LinearMap.range f) : (LinearMap.range f).mkQ.rTensor Ω (cN n) = 0 := by
  obtain ⟨m, rfl⟩ := hn
  rw [(isHorizontal_iff _ _ _).1 hf m, ← LinearMap.comp_apply, ← LinearMap.rTensor_comp,
    LinearMap.range_mkQ_comp, LinearMap.rTensor_zero, LinearMap.zero_apply]

/-- **The connection on the cokernel of a horizontal map.** -/
noncomputable def IsHorizontal.cokerConnection (hf : c.IsHorizontal cN f) :
    ModuleConnection d (N ⧸ LinearMap.range f) :=
  cN.quotient _ fun _ ↦ hf.rTensor_mkQ_range_apply_eq_zero

/-- The cokernel connection on the class of `n` is the class of `cN n`. -/
@[simp]
theorem IsHorizontal.cokerConnection_mk (hf : c.IsHorizontal cN f) (n : N) :
    hf.cokerConnection (Submodule.Quotient.mk n) = (LinearMap.range f).mkQ.rTensor Ω (cN n) :=
  cN.quotient_mk ..

/-- The projection to the cokernel of a horizontal map is horizontal. -/
theorem IsHorizontal.isHorizontal_mkQ_cokerConnection (hf : c.IsHorizontal cN f) :
    cN.IsHorizontal hf.cokerConnection (LinearMap.range f).mkQ :=
  cN.isHorizontal_mkQ ..

/-- The cokernel connection is the unique connection on `N ⧸ range f` for which the projection is
horizontal. -/
theorem IsHorizontal.eq_cokerConnection_iff (hf : c.IsHorizontal cN f)
    (c' : ModuleConnection d (N ⧸ LinearMap.range f)) :
    c' = hf.cokerConnection ↔ cN.IsHorizontal c' (LinearMap.range f).mkQ :=
  cN.eq_quotient_iff ..

/-- **Universal property of the cokernel connection:** a horizontal map out of `N` that vanishes on
the range of `f` induces a horizontal map out of the cokernel. -/
theorem IsHorizontal.liftQ_cokerConnection {P : Type*} [AddCommGroup P] [Module A P]
    {cP : ModuleConnection d P} (hf : c.IsHorizontal cN f) {g : N →ₗ[A] P}
    (hg : cN.IsHorizontal cP g) (hgf : LinearMap.range f ≤ LinearMap.ker g) :
    hf.cokerConnection.IsHorizontal cP ((LinearMap.range f).liftQ g hgf) :=
  (cN.isHorizontal_quotient_iff ..).2 (by rwa [Submodule.liftQ_mkQ])

/-- The cokernel connection of a horizontal map into a module with flat connection is flat. -/
theorem IsHorizontal.isFlat_cokerConnection {R : Type*} [CommRing R] [Algebra R A]
    [Module R N] [IsScalarTower R A N]
    {c : ModuleConnection (KaehlerDifferential.D R A) M}
    {cN : ModuleConnection (KaehlerDifferential.D R A) N} (hf : c.IsHorizontal cN f)
    (hN : cN.IsFlat) : hf.cokerConnection.IsFlat :=
  hN.quotient ..

end TauCeti.ModuleConnection

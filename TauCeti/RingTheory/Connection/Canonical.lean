/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Connection.Integrable.Basic
import TauCeti.LinearAlgebra.TensorProduct.Submodule.Basic

/-!
# The canonical connection on an extended module

Let `d : A → Ω` be a derivation and `K → A` a ring homomorphism whose image is killed by `d`. For
every `K`-module `N`, the `A`-module `A ⊗[K] N` carries the canonical connection
`a ⊗ n ↦ (1 ⊗ n) ⊗ d a`, for which the sections `1 ⊗ n` are horizontal and span `A ⊗[K] N`.
Consequently, the canonical connection is integrable for any exterior derivative `D` extending `d`,
and in particular flat for the universal derivation of `A` over `R`, with covariant derivative
`∇_D(a ⊗ n) = D a ⊗ n`.

## Main declarations

* `TauCeti.ModuleConnection.canonical` and `TauCeti.ModuleConnection.canonical_def`:
  the canonical connection on `A ⊗[K] N` as a base change.
* `TauCeti.ModuleConnection.span_setOf_canonical_eq_zero_eq_top`: its horizontal sections span
  `A ⊗[K] N`.
* `TauCeti.ModuleConnection.isHorizontal_canonical_baseChange`: `K`-linear maps induce horizontal
  maps between canonical connections.
* `TauCeti.ModuleConnection.isIntegrable_canonical`: the canonical connection is integrable.
* `TauCeti.ModuleConnection.evalDerivation_canonical_tmul`: the covariant derivative is
  `∇_D(a ⊗ n) = D a ⊗ n`.
* `TauCeti.ModuleConnection.isFlat_canonical`: the canonical connection is flat.

The universal property `TauCeti.ModuleConnection.existsUnique_isHorizontal_canonical_iff`
characterizes maps out of this connection by their values on the original module.

## References

* N. M. Katz, *Nilpotent connections and the monodromy theorem*, Theorem 5.1.
  <https://www.numdam.org/item/PMIHES_1970__39__175_0/>
-/

public section

open TensorProduct

namespace TauCeti.ModuleConnection

section Semiring

variable {R A Ω K : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
  [AddCommMonoid Ω] [Module A Ω] [Module R Ω] [CommSemiring K] [Algebra K A]
  (d : Derivation R A Ω) (hd : ∀ k : K, d (algebraMap K A k) = 0)
  (N : Type*) [AddCommMonoid N] [Module K N]

/-- The canonical connection `a ⊗ n ↦ (1 ⊗ n) ⊗ d a` on `A ⊗[K] N`, for a derivation `d` of `A`
that vanishes on the image of `K`: the pullback to `A` of the zero connection on `N`. -/
def canonical : ModuleConnection d (A ⊗[K] N) :=
  (⟨0, by simp⟩ : ModuleConnection (0 : Derivation K K K) N).baseChange d 0 fun k ↦ by simp [hd]

/-- The canonical connection is the base change of the zero connection over `K`. -/
theorem canonical_def :
    canonical d hd N =
      (⟨0, by simp⟩ : ModuleConnection (0 : Derivation K K K) N).baseChange d 0
        (fun k ↦ by simp [hd]) := (rfl)

variable {N}

@[simp]
theorem canonical_tmul (a : A) (n : N) :
    canonical d hd N (a ⊗ₜ n) = ((1 : A) ⊗ₜ[K] n) ⊗ₜ[A] d a := by
  simp [canonical]

variable (N) in
/-- The horizontal sections of the canonical connection span the module. -/
theorem span_setOf_canonical_eq_zero_eq_top :
    Submodule.span A {m : A ⊗[K] N | canonical d hd N m = 0} = ⊤ :=
  top_le_iff.mp <|
    (span_one_tmul_eq_top (R := K) (A := A) (X := (id : N → N)) (by simp)).ge.trans <|
      Submodule.span_mono <| by
        rintro _ ⟨n, rfl⟩
        simp

/-- A `K`-linear map induces a horizontal map between the canonical connections. -/
theorem isHorizontal_canonical_baseChange {N' : Type*} [AddCommMonoid N'] [Module K N']
    (f : N →ₗ[K] N') :
    (canonical d hd N).IsHorizontal (canonical d hd N') (f.baseChange A) :=
  (isHorizontal_iff_one_tmul _ _ _ _).mpr fun n ↦ by simp

variable {d} in
/-- A map on the original module extends uniquely to a horizontal map from the canonical
connection exactly when its values are horizontal. This is the extension property used
in Cartier descent. -/
theorem existsUnique_isHorizontal_canonical_iff {M : Type*} [AddCommMonoid M] [Module A M]
    [Module K M] [IsScalarTower K A M] (c : ModuleConnection d M)
    (hd : ∀ k : K, d (algebraMap K A k) = 0) (f : N →ₗ[K] M) :
    (∃! g : A ⊗[K] N →ₗ[A] M, (canonical d hd N).IsHorizontal c g ∧
      ∀ n, g ((1 : A) ⊗ₜ[K] n) = f n) ↔ ∀ n, c (f n) = 0 := by
  constructor
  · rintro ⟨g, ⟨hg, h⟩, -⟩ n
    simpa [h] using (isHorizontal_iff_one_tmul _ _ _ _).mp hg n
  · intro h
    refine ⟨f.liftBaseChange A, ⟨?_, LinearMap.liftBaseChange_one_tmul A f⟩, ?_⟩
    · exact (isHorizontal_iff_one_tmul _ _ _ _).mpr fun n ↦ by simp [h]
    · intro g hg
      apply (LinearMap.liftBaseChangeEquiv A).symm.injective
      refine LinearMap.ext fun n ↦ ?_
      simp only [LinearMap.liftBaseChangeEquiv_symm_apply, LinearMap.liftBaseChange_one_tmul, hg.2]

end Semiring

section Ring

variable {R A Ω K : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [AddCommGroup Ω] [Module A Ω] [Module R Ω] [IsScalarTower R A Ω] [CommSemiring K] [Algebra K A]
  (d : Derivation R A Ω) (hd : ∀ k : K, d (algebraMap K A k) = 0)
  (N : Type*) [AddCommMonoid N] [Module K N]

/-- The canonical connection on `A ⊗[K] N` is integrable for any exterior derivative extending
`d`. -/
theorem isIntegrable_canonical {D : ExteriorAlgebra A Ω →ₗ[R] ExteriorAlgebra A Ω}
    (hD : d.IsExtDeriv D) : (canonical d hd N).IsIntegrable hD :=
  isIntegrable_of_span_eq_top hD (span_setOf_canonical_eq_zero_eq_top d hd N)

end Ring

section Kaehler

variable {R A K : Type*} [CommRing R] [CommRing A] [Algebra R A] [CommSemiring K] [Algebra K A]
  (hd : ∀ k : K, KaehlerDifferential.D R A (algebraMap K A k) = 0)
  (N : Type*) [AddCommMonoid N] [Module K N]

/-- The covariant derivative of the canonical connection along `D` sends `a ⊗ n` to `D a ⊗ n`. -/
@[simp]
theorem evalDerivation_canonical_tmul (D : Derivation R A A) (a : A) (n : N) :
    (canonical (KaehlerDifferential.D R A) hd N).evalDerivation D (a ⊗ₜ n) = D a ⊗ₜ n := by
  rw [evalDerivation_eq_contract, contract_apply, canonical_tmul]
  simp [TensorProduct.smul_tmul']

/-- The canonical connection on `A ⊗[K] N` is flat. -/
theorem isFlat_canonical : (canonical (KaehlerDifferential.D R A) hd N).IsFlat :=
  (isIntegrable_canonical (KaehlerDifferential.D R A) hd N
    (KaehlerDeRham.isExtDeriv_extDeriv R A)).isFlat

end Kaehler

end TauCeti.ModuleConnection

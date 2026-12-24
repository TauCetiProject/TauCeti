/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Connection.Integrable
public import TauCeti.RingTheory.Derivation.PCurvature.Basic

/-!
# The canonical connection on an extended module

Let `d : A → Ω` be a derivation and `K → A` a ring homomorphism whose image is killed by `d`. For
every `K`-module `N`, the `A`-module `A ⊗[K] N` carries the canonical connection
`a ⊗ n ↦ (1 ⊗ n) ⊗ d a`, for which the sections `1 ⊗ n` are horizontal. For the universal
derivation of `A` over `R`, they make this connection flat with vanishing `p`-curvature. In
characteristic `p` one takes `K = TauCeti.frobeniusImage R A p`, on which every derivation vanishes
(`TauCeti.apply_eq_zero_of_mem_frobeniusImage`): this is the converse direction of Cartier descent.

## Main declarations

* `TauCeti.ModuleConnection.isFlat_of_span_eq_top`: horizontal sections that span force flatness.
* `TauCeti.ModuleConnection.canonical`: the canonical connection on `A ⊗[K] N`.
* `TauCeti.ModuleConnection.pCurvature_canonical`: it has vanishing `p`-curvature.

## References

* N. M. Katz, *Nilpotent connections and the monodromy theorem*, Theorem 5.1.
  <https://www.numdam.org/item/PMIHES_1970__39__175_0/>
-/

public section

open TensorProduct

namespace TauCeti.ModuleConnection

/-- A connection whose horizontal sections span the module is flat. -/
theorem isFlat_of_span_eq_top {R A M : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [AddCommGroup M] [Module A M] [Module R M] [IsScalarTower R A M]
    {c : ModuleConnection (KaehlerDifferential.D R A) M}
    (h : Submodule.span A {m : M | c m = 0} = ⊤) : c.IsFlat :=
  isFlat_iff_forall_evalCurvature_eq_zero.mpr fun D E ↦ LinearMap.ext_on h fun m hm ↦ by
    have h0 (D : Derivation R A A) : c.evalDerivation D m = 0 :=
      c.evalDerivation_apply_eq_zero_of_apply_eq_zero D hm
    simp [Ring.lie_def, h0]

section Canonical

variable {R A Ω K : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
  [AddCommMonoid Ω] [Module A Ω] [Module R Ω] [CommSemiring K] [Algebra K A]
  (d : Derivation R A Ω) (hd : ∀ k : K, d (algebraMap K A k) = 0)
  (N : Type*) [AddCommMonoid N] [Module K N]

/-- The canonical connection `a ⊗ n ↦ (1 ⊗ n) ⊗ d a` on `A ⊗[K] N`, for a derivation `d` of `A`
that vanishes on the image of `K`: the pullback to `A` of the zero connection on `N`. -/
def canonical : ModuleConnection d (A ⊗[K] N) :=
  (⟨0, by simp⟩ : ModuleConnection (0 : Derivation K K K) N).baseChange d 0 fun k ↦ by simp [hd]

variable {N}

@[simp]
theorem canonical_tmul (a : A) (n : N) :
    canonical d hd N (a ⊗ₜ n) = ((1 : A) ⊗ₜ[K] n) ⊗ₜ[A] d a := by
  simp [canonical]

variable (N) in
/-- The horizontal sections of the canonical connection span the module. -/
theorem span_canonical_eq_top :
    Submodule.span A {m : A ⊗[K] N | canonical d hd N m = 0} = ⊤ := by
  refine top_le_iff.mp fun x _ ↦ ?_
  induction x with
  | add x y hx hy => exact add_mem (hx trivial) (hy trivial)
  | tmul a n =>
    rw [← mul_one a, ← smul_eq_mul, ← smul_tmul']
    exact Submodule.smul_mem _ a (Submodule.subset_span (by simp))

/-- A `K`-linear map induces a horizontal map between the canonical connections. -/
theorem isHorizontal_canonical {N' : Type*} [AddCommMonoid N'] [Module K N'] (f : N →ₗ[K] N') :
    (canonical d hd N).IsHorizontal (canonical d hd N') (f.baseChange A) :=
  (isHorizontal_iff_one_tmul _ _ _ _).mpr fun n ↦ by simp

end Canonical

variable {R A K : Type*} [CommRing R] [CommRing A] [Algebra R A] [CommRing K] [Algebra K A]
  (hd : ∀ k : K, KaehlerDifferential.D R A (algebraMap K A k) = 0)
  (N : Type*) [AddCommGroup N] [Module K N]

/-- The canonical connection on `A ⊗[K] N` is flat. -/
theorem isFlat_canonical : (canonical (KaehlerDifferential.D R A) hd N).IsFlat :=
  isFlat_of_span_eq_top (span_canonical_eq_top _ hd N)

/-- The canonical connection on `A ⊗[K] N` has vanishing `p`-curvature. -/
@[simp]
theorem pCurvature_canonical (p : ℕ) [ExpChar A p] (D : Derivation R A A) :
    (canonical (KaehlerDifferential.D R A) hd N).pCurvature p D = 0 :=
  pCurvature_eq_zero_of_span_eq_top _ p D (span_canonical_eq_top _ hd N)

end TauCeti.ModuleConnection

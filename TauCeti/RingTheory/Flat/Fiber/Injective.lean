/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.AssociatedPrime.Basic
public import TauCeti.RingTheory.Flat.LocalCriterion
import Mathlib.RingTheory.LocalRing.Module
import TauCeti.LinearAlgebra.TensorProduct.Quotient.SMulTop
import TauCeti.LinearAlgebra.TensorProduct.Tower

/-!
# Maps to flat modules that are injective on a fibre

Let `f : N → P` be a map of modules over a ring `R`, with `P` flat. This file draws two conclusions
from injectivity of `f` on a fibre.

If `R` is a Noetherian algebra over a Noetherian ring `A`, `P` is flat over `A` and the cokernel of
`f` is finite over `R`, then injectivity of `N ⧸ I N → P ⧸ I P` for an ideal `I` of `A` with `I R`
in the radical of `R` makes the cokernel of `f` flat over `A`, as soon as it is flat modulo `I`.
This is a form of the local criterion for flatness, in which `N` may be arbitrary.

If `N` is finite, then injectivity on the fibre at a prime `p` of `R` implies that `p` is not
associated to the kernel of `f`.

## Main results

* `LinearMap.flat_quotient_range_of_lTensor_quotient_map_injective`: the cokernel of a map
  `N → P` of `R`-modules, with `P` flat over `A`, is flat over `A` if it is finite over `R` and
  flat modulo `I`, the map `N ⊗ R ⧸ I R → P ⊗ R ⧸ I R` is injective, and `I R` lies in the Jacobson
  radical of `R`.
* `LinearMap.notMem_associatedPrimes_ker_of_lTensor_residueField_injective`: a prime at which a map
  from a finite module to a flat module is injective on the fibre is not associated to its kernel.

## References

* Stacks Project, Lemma 10.99.1 (Tag 00ME).
-/

public section

open LinearMap TensorProduct

section Cokernel

variable {A R N P : Type*} [CommRing A] [IsNoetherianRing A] [CommRing R] [IsNoetherianRing R]
  [Algebra A R] [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P] [Module A P]
  [IsScalarTower A R P] [Module.Flat A P]

/-- **Flatness of a cokernel from injectivity modulo an ideal.** Let `R` be a Noetherian algebra
over a Noetherian ring `A`, and `I` an ideal of `A` with `I R` in the Jacobson radical of `R`. Let
`f : N → P` be a map of `R`-modules with `P` flat over `A`, whose cokernel is finite over `R`. If
`f` is injective after tensoring with `R ⧸ I R`, and the cokernel of `f` is flat modulo `I`, for
instance because `I` is maximal, then the cokernel of `f` is flat over `A`. The module `N` need not
be finite or flat. -/
theorem LinearMap.flat_quotient_range_of_lTensor_quotient_map_injective (f : N →ₗ[R] P)
    [Module.Finite R (P ⧸ range f)] (I : Ideal A) (hI : I.map (algebraMap A R) ≤ Ring.jacobson R)
    [Module.Flat (A ⧸ I) ((P ⧸ range f) ⧸ I • (⊤ : Submodule A (P ⧸ range f)))]
    (hf : Function.Injective (f.lTensor (R ⧸ I.map (algebraMap A R)))) :
    Module.Flat A (P ⧸ range f) := by
  let : Module A N := .compHom N (algebraMap A R)
  have : IsScalarTower A R N := .of_compHom A R N
  refine Module.Flat.of_subtype_rTensor_injective hI ?_
  rw [← LinearMap.lTensor_inj_iff_rTensor_inj]
  -- `I ⊗ P ⧸ range f → P ⧸ range f` is injective by the snake lemma for `N → P → P ⧸ range f` and
  -- `I → A → A ⧸ I`.
  refine lTensor_injective_of_exact_of_exact_of_rTensor_injective
    (f₁ := f.restrictScalars A) (f₂ := (range f).mkQ.restrictScalars A)
    (LinearMap.exact_map_mkQ_range f) (range f).mkQ_surjective
    (LinearMap.exact_subtype_mkQ I) I.mkQ_surjective ?_
    (Module.Flat.lTensor_preserves_injective_linearMap _ I.subtype_injective)
  rw [← LinearMap.lTensor_inj_iff_rTensor_inj]
  refine (injective_iff_map_eq_zero _).2 fun x hx ↦ ?_
  obtain ⟨n, rfl⟩ := TensorProduct.mk_surjective A N (A ⧸ I) Ideal.Quotient.mk_surjective x
  refine (I.one_tmul_eq_zero_iff_one_tmul_map_eq_zero n).2 (hf ?_)
  simpa using
    (I.one_tmul_eq_zero_iff_one_tmul_map_eq_zero (f n)).1 (by simpa using hx)

end Cokernel

section AssociatedPrimes

variable {R N P : Type*} [CommRing R] [AddCommGroup N] [Module R N]
  [Module.Finite R N] [AddCommGroup P] [Module R P] [Module.Flat R P]

/-- If a map from a finite module to a flat module is injective on the fibre at a prime `p`, then
`p` is not an associated prime of its kernel. -/
theorem LinearMap.notMem_associatedPrimes_ker_of_lTensor_residueField_injective (f : N →ₗ[R] P)
    (p : Ideal R) [p.IsPrime] (hf : Function.Injective (f.lTensor p.ResidueField)) :
    p ∉ associatedPrimes R (ker f) := by
  rintro ⟨-, ⟨x, hx⟩, hp⟩
  let B := Localization.AtPrime p
  have hinj := (f.baseChange B).injective_of_lTensor_residueField_injective
    ((f.injective_lTensor_baseChange_iff _ p.ResidueField).2 hf)
  have h0 : (1 : B) ⊗ₜ[R] x = 0 := hinj (by simp [LinearMap.mem_ker.1 hx])
  have : IsLocalizedModule p.primeCompl (TensorProduct.mk R B N 1) :=
    (isLocalizedModule_iff_isBaseChange p.primeCompl B _).2 (TensorProduct.isBaseChange R N B)
  obtain ⟨⟨s, hsp⟩, hs⟩ :=
    (IsLocalizedModule.eq_zero_iff p.primeCompl (TensorProduct.mk R B N 1)).1 h0
  have hs' : s ∈ p := by
    rw [hp]
    exact Ideal.le_radical (Submodule.mem_colon_singleton.2 (Subtype.ext (by simpa using hs)))
  exact hsp hs'

end AssociatedPrimes

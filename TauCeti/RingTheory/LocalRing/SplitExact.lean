/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.LocalRing.Module
import TauCeti.Algebra.Module.Projective.Complement
import TauCeti.LinearAlgebra.LinearMap.Comp
import TauCeti.LinearAlgebra.TensorProduct.TensorKer
import TauCeti.RingTheory.LocalProperties.Fiber.Splitting

/-!
# Exactness and splitting of a complex detected on the residue field

Let `R` be a local ring with residue field `k`, and let `M --f→ N --g→ P` be a complex of
`R`-modules (`range f ≤ ker g`) with `N` finite and `P` projective. If the reduced complex
`k ⊗ M → k ⊗ N → k ⊗ P` is exact at `k ⊗ N`, then:

* the complex is exact at `N`;
* the map `N ⧸ range f → P` induced by `g` is a split injection, so `range g` is a direct summand
  of `P`;
* `range f = ker g` is a direct summand of `N`;
* if `N` is also projective, `ker f` is a direct summand of `M`.

Conversely, exactness at `N` together with a complement of `range g` in `P` gives exactness of
the complex tensored with any module. No Noetherian hypothesis is needed, and nothing is claimed
about injectivity of `f` or surjectivity of `g`. Over a discrete valuation ring with uniformizer
`π` the complex `R --π→ R --0→ R` is neither exact in the middle nor residually exact there,
since its reduction is `k --0→ k --0→ k`.

For a complex of finite free modules over a local ring this says that a degree in which the
reduction to the residue field is exact is a degree in which the complex is exact, with cycles,
boundaries and the next boundaries all direct summands of their terms.

The key input is `LinearMap.exists_leftInverse_iff_forall_injective_lTensor_residueField`: a
linear map from a finite module to a projective module is a split injection as soon as it is
injective after tensoring with the residue field of every maximal ideal, which over a local ring
is `k`. The reduced complex is exact in the middle exactly when the map `N ⧸ range f → P` induced
by `g` stays injective after tensoring with `k`
(`LinearMap.exact_lTensor_iff_injective_lTensor_liftQ`, over any ring and for any module), so
that lemma applies to this induced map. The summands in `N` and `M` then come from
`LinearMap.isComplemented_range_of_projective_quotient` and
`LinearMap.isComplemented_ker_of_projective_quotient`, and the converse direction is
`LinearMap.exact_lTensor_of_isComplemented_range`. The splitting over an arbitrary ring, with
vanishing fibre homology at every maximal ideal, is in
`TauCeti.RingTheory.LocalProperties.Fiber.Homology`.

## Main results

* `LinearMap.exists_comp_liftQ_eq_id_of_exact_lTensor_residueField`: over a local ring, residual
  exactness in the middle makes `N ⧸ range f → P` a split injection.
* `LinearMap.projective_quotient_range_of_exact_lTensor_residueField`: the cokernel `N ⧸ range f`
  is then projective.
* `LinearMap.exact_of_exact_lTensor_residueField`: residual exactness in the middle implies
  exactness in the middle.
* `LinearMap.exact_lTensor_residueField_iff`: residual exactness in the middle holds if and only
  if the complex is exact in the middle and `range g` has a complement in `P`.
* `LinearMap.isComplemented_range_right_of_exact_lTensor_residueField`,
  `LinearMap.isComplemented_range_left_of_exact_lTensor_residueField` and
  `LinearMap.isComplemented_ker_left_of_exact_lTensor_residueField`: `range g`, `range f` and
  `ker f` are direct summands of `P`, `N` and `M`.

## References

* The Stacks Project, Tag 00MT and Lemma 15.77.6 (Tag 0BCC).
-/

public section

open TensorProduct IsLocalRing

namespace LinearMap

variable {R : Type*} [CommRing R] {M N P : Type*} [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P] {f : M →ₗ[R] N} {g : N →ₗ[R] P}

variable [IsLocalRing R] [Module.Finite R N] [Module.Projective R P]

/-- **Residual exactness splits the induced map on the cokernel.** Over a local ring `R` with
residue field `k`, let `M --f→ N --g→ P` be a complex with `N` finite and `P` projective.
If the reduced complex `k ⊗ M → k ⊗ N → k ⊗ P` is exact at `k ⊗ N`, then the map
`N ⧸ range f → P` induced by `g` has a left inverse. -/
theorem exists_comp_liftQ_eq_id_of_exact_lTensor_residueField (h : range f ≤ ker g)
    (hk : Function.Exact (f.lTensor (ResidueField R)) (g.lTensor (ResidueField R))) :
    ∃ r : P →ₗ[R] N ⧸ range f, r ∘ₗ (range f).liftQ g h = id := by
  refine ((range f).liftQ g h).exists_leftInverse_iff_forall_injective_lTensor_residueField.mpr
    fun I hI ↦ ?_
  obtain rfl := eq_maximalIdeal hI
  -- `ResidueField R` is by definition `R ⧸ maximalIdeal R`, which maps isomorphically onto the
  -- residue field of the maximal ideal.
  let e : ResidueField R ≃ₗ[R] (maximalIdeal R).ResidueField := .ofBijective
    (IsScalarTower.toAlgHom R (R ⧸ maximalIdeal R) _).toLinearMap
    (maximalIdeal R).bijective_algebraMap_quotient_residueField
  have hc : ((range f).liftQ g h).lTensor _ ∘ₗ (e.rTensor (N ⧸ range f)).toLinearMap =
      (e.rTensor P).toLinearMap ∘ₗ ((range f).liftQ g h).lTensor _ := by
    rw [LinearEquiv.coe_rTensor, LinearEquiv.coe_rTensor, lTensor_comp_rTensor,
      rTensor_comp_lTensor]
  rw [← EquivLike.injective_comp (e.rTensor (N ⧸ range f)), ← LinearEquiv.coe_toLinearMap,
    ← coe_comp, hc, coe_comp]
  exact (e.rTensor P).injective.comp ((exact_lTensor_iff_injective_lTensor_liftQ _ h).mp hk)

/-- **Residual exactness makes the cokernel projective.** Over a local ring `R` with residue field
`k`, let `M --f→ N --g→ P` be a complex with `N` finite and `P` projective. If the reduced
complex is exact at `k ⊗ N`, then `N ⧸ range f` is projective, being a retract of `P`. -/
theorem projective_quotient_range_of_exact_lTensor_residueField (h : range f ≤ ker g)
    (hk : Function.Exact (f.lTensor (ResidueField R)) (g.lTensor (ResidueField R))) :
    Module.Projective R (N ⧸ range f) :=
  have ⟨r, hr⟩ := exists_comp_liftQ_eq_id_of_exact_lTensor_residueField h hk
  .of_split _ r hr

/-- **Residual exactness implies exactness.** Over a local ring `R` with residue field `k`, let
`M --f→ N --g→ P` be a complex with `N` finite and `P` projective. If the reduced complex
`k ⊗ M → k ⊗ N → k ⊗ P` is exact at `k ⊗ N`, then the complex is exact at `N`. -/
theorem exact_of_exact_lTensor_residueField (h : range f ≤ ker g)
    (hk : Function.Exact (f.lTensor (ResidueField R)) (g.lTensor (ResidueField R))) :
    Function.Exact f g := by
  obtain ⟨r, hr⟩ := exists_comp_liftQ_eq_id_of_exact_lTensor_residueField h hk
  rw [exact_iff, ← ker_eq_bot_range_liftQ_iff h, ker_eq_bot]
  exact injective_of_comp_eq_id _ r hr

/-- **Residual exactness splits off the image of the second map.** Over a local ring `R` with
residue field `k`, let `M --f→ N --g→ P` be a complex with `N` finite and `P` projective.
If the reduced complex is exact at `k ⊗ N`, then `range g` is a direct summand of `P`. -/
theorem isComplemented_range_right_of_exact_lTensor_residueField (h : range f ≤ ker g)
    (hk : Function.Exact (f.lTensor (ResidueField R)) (g.lTensor (ResidueField R))) :
    IsComplemented (range g) := by
  obtain ⟨r, hr⟩ := exists_comp_liftQ_eq_id_of_exact_lTensor_residueField h hk
  rw [← Submodule.range_liftQ (range f) g h]
  exact ⟨ker r, isCompl_range_ker_of_leftInverse (LinearMap.congr_fun hr)⟩

/-- **Residual exactness in the middle, characterized.** Over a local ring `R` with residue field
`k`, let `M --f→ N --g→ P` be a complex with `N` finite and `P` projective. The reduced
complex `k ⊗ M → k ⊗ N → k ⊗ P` is exact at `k ⊗ N` if and only if the complex is exact at `N`
and `range g` is a direct summand of `P`. -/
theorem exact_lTensor_residueField_iff (h : range f ≤ ker g) :
    Function.Exact (f.lTensor (ResidueField R)) (g.lTensor (ResidueField R)) ↔
      Function.Exact f g ∧ IsComplemented (range g) :=
  ⟨fun hk ↦ ⟨exact_of_exact_lTensor_residueField h hk,
      isComplemented_range_right_of_exact_lTensor_residueField h hk⟩,
    fun ⟨hfg, hC⟩ ↦ exact_lTensor_of_isComplemented_range _ hfg hC⟩

/-- **Residual exactness splits off the image of the first map.** Over a local ring `R` with
residue field `k`, let `M --f→ N --g→ P` be a complex with `N` finite and `P` projective.
If the reduced complex is exact at `k ⊗ N`, then `range f`, which is `ker g` by
`LinearMap.exact_of_exact_lTensor_residueField`, is a direct summand of `N`. -/
theorem isComplemented_range_left_of_exact_lTensor_residueField (h : range f ≤ ker g)
    (hk : Function.Exact (f.lTensor (ResidueField R)) (g.lTensor (ResidueField R))) :
    IsComplemented (range f) :=
  have := projective_quotient_range_of_exact_lTensor_residueField h hk
  f.isComplemented_range_of_projective_quotient

/-- **Residual exactness splits off the kernel of the first map.** Over a local ring `R` with
residue field `k`, let `M --f→ N --g→ P` be a complex with `N` finite projective and `P`
projective. If the reduced complex is exact at `k ⊗ N`, then `ker f` is a direct summand of `M`. -/
theorem isComplemented_ker_left_of_exact_lTensor_residueField [Module.Projective R N]
    (h : range f ≤ ker g)
    (hk : Function.Exact (f.lTensor (ResidueField R)) (g.lTensor (ResidueField R))) :
    IsComplemented (ker f) :=
  have := projective_quotient_range_of_exact_lTensor_residueField h hk
  f.isComplemented_ker_of_projective_quotient

end LinearMap

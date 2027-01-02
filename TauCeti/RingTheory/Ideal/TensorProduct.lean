/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import Mathlib.RingTheory.TensorProduct.Quotient
public import TauCeti.Algebra.Module.Submodule.LinearMap.Basic
public import TauCeti.LinearAlgebra.TensorProduct.Kernel
public import TauCeti.LinearAlgebra.TensorProduct.Submodule.Basic
public import TauCeti.LinearAlgebra.TensorProduct.Torsion
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.PicardGroup
public import TauCeti.RingTheory.Ideal.Maps

import Mathlib.RingTheory.TensorProduct.DirectLimitFG
import TauCeti.Algebra.Regular.SMul
import TauCeti.LinearAlgebra.TensorProduct.Quotient
import TauCeti.RingTheory.Ideal.Operations

/-!
# Extended ideals and annihilators under scalar extension

The scalar multiplication equivalence `S ⊗[R] R ≃ₗ[S] S` identifies the base change of
an ideal with its extension along `algebraMap R S`. This permits kernel computations
on tensor products to be read as membership statements in extended ideals.
A two-sided ideal with flat quotient is recovered by contracting its scalar extension along an
injective scalar map (`Ideal.comap_map_includeRight_of_flat_quotient_of_injective`). In particular,
a flat closed subscheme over a domain is the schematic closure of its generic fibre.
Contraction of a two-sided ideal to the coefficients commutes with flat scalar extension
(`Ideal.map_comap_algebraMap_eq_of_flat`). The base change of a nilpotent ideal to a commutative
algebra consists of nilpotent elements (`Ideal.isNilpotent_of_mem_baseChange`).
The extension of a module annihilator is contained in its annihilator after arbitrary
scalar extension, without a flatness hypothesis. The coefficient algebra `S` need not be
commutative; extended ideals are left ideals.

For an ideal `I` and a module `M` over a commutative ring `R`, injectivity of `I ⊗ M → R ⊗ M` is
the vanishing of `Tor₁(R ⧸ I, M)`; over a commutative semiring only the injectivity is meaningful.
`Ideal.sup_subtype_rTensor_injective` propagates it from `I` and `J` to `I ⊔ J`,
provided `I M ∩ J M = (I ⊓ J) M`. For an `M`-regular element `x` it holds for the ideal `(x)`
(`IsSMulRegular.span_singleton_subtype_rTensor_injective`), for instance if `M` is an `R`-algebra in
which `x` is a nonzerodivisor (`Ideal.span_singleton_subtype_lTensor_injective`). For a flat module
`M` it holds for every ideal. Whenever it holds, multiplication identifies `I ⊗[R] M` with the
submodule `I M` (`Ideal.tensorEquivSMulTop`): a bilinear map `B` on `I × M` gives a map on `I M`
with `a • x ↦ B a x`.

Along a flat ring map `R → S` the base change `S ⊗[R] I` is the extended ideal `I S`
(`Ideal.liftBaseChange_idealMap_bijective`; `Ideal.liftBaseChange_idealMap_bijective_of_injective`
only assumes that `S ⊗[R] I → S ⊗[R] R` is injective), so the fibres of `I` and `I S` at a
field-valued point of `S` have the same dimension (`Ideal.finrank_tensor_map_of_flat`). Without
flatness, over a commutative `S`, the map `S ⊗[R] I → I S` is still surjective
(`Ideal.liftBaseChange_idealMap_surjective`), hence bijective when `I` and `I S` are invertible
(`Ideal.liftBaseChange_idealMap_bijective_of_invertible`), and its kernel
is killed by `I S` (`Ideal.isTorsionBySet_ker_liftBaseChange_idealMap`). For an invertible ideal
`I` over a commutative ring, `I S` is invertible exactly when `S` has no `I`-torsion
(`Ideal.invertible_map_iff`). For a commutative semiring `S` over a commutative semiring `R` and an
`S`-module `M` with `R`-action induced by `R → S`, if `I ⊗[R] M → M` is injective, then so is
`I S ⊗[S] M → M`; over rings, this says that `Tor₁ˢ(S ⧸ I S, M) = 0`
(`Ideal.map_subtype_rTensor_injective`,
`Ideal.map_subtype_lTensor_injective_of_subtype_lTensor_injective`); in particular this holds when
`M` is flat over `R` (`Ideal.map_subtype_rTensor_injective_of_flat`). For an idempotent ideal `I`,
`I S • (S ⊗[R] I) = S ⊗[R] I` (`Ideal.smul_top_baseChange_eq_top`), and it follows that
`S ⊗[R] (I ⊗[R] I) ≅ I S ⊗[S] I S` (`Ideal.baseChangeTensorSelfEquiv`), which is how basic
setups of almost mathematics base change (Gabber–Ramero, *Almost ring theory*, Remark 2.1.4(ii)).
For a flat ideal `I`, the elements of `I` killed by a scalar form the product of `I` with the
annihilator of that scalar (`Ideal.inf_ker_mulLeft_eq_mul_of_flat`).

If the image of a tensor in `M ⊗[R] I` vanishes in `M ⊗[R] I.map (algebraMap R A)`,
then its image vanishes in `M ⊗[R] I.map (algebraMap R B)` for every `R`-subalgebra `B`
containing a suitable finite set of coefficients (`Ideal.exists_finset_lTensor_idealMap_eq_zero`).
If the inclusion of the extended ideal into `A` stays injective after tensoring with `M` over `R`,
it suffices that the original inclusion `I → R` kills the tensor after tensoring with `M`
(`Ideal.exists_finset_lTensor_idealMap_eq_zero_of_injective`).

For an ideal `J` of `S` with `R → S ⧸ J` surjective, every element of `S ⊗[R] M` is `1 ⊗ m` modulo
`J (S ⊗[R] M)` (`TensorProduct.exists_sub_one_tmul_mem_smul_top`). For an ideal `J` of `R`,
`m ∈ J M` gives `1 ⊗ m ∈ (J S) (S ⊗[R] M)` (`TensorProduct.one_tmul_mem_map_smul_top`).

For a flat ideal `I` of a commutative ring `R`, a reduced commutative `R`-algebra `S`, and `t : R`,
if every element of `I` factors as `s * k` with `k ∈ I` and `s ∈ √(t)`, then `t` is regular on
`I ⊗[R] S` (`Ideal.isSMulRegular_tensorProduct_of_isReduced`); when this holds for every regular
`t`, `I ⊗[R] S` is torsion-free over `R` (`Ideal.isTorsionFree_tensorProduct_of_isReduced`).

When `algebraMap S A t` is radical in `A` and `(Ideal.span {t}).radical • ⊤ = ⊤` on an
`S`-module `M` annihilated by `t : S`, the entire tensor product `A ⊗[S] M` is subsingleton
(`TauCeti.subsingleton_tensorProduct_of_isRadical`). For an `R`-module `Q`
with `K • ⊤ = ⊤`, the extended ideal satisfies `K S • ⊤ = ⊤` on `D ⊗[R] Q`
(`Ideal.smul_top_eq_top_tensorProduct`), and if `K ≤ (Ideal.span {t}).radical` then the radical of
`(algebraMap R S t)` generates `D ⊗[R] Q` (`Ideal.radical_smul_top_eq_top_tensorProduct`).
Combining these for an idempotent ideal `K : Ideal R` with `K ≤ (Ideal.span {t}).radical` and an
`R`-module `N` annihilated by `t`, the quotient map `A → A ⧸ I` induces a bijection after
tensoring with `D ⊗[R] (N ⊗[R] K)` whenever `I ⊆ (algebraMap R A t)` or `algebraMap R A t` is
radical in `A` (`Ideal.rTensor_mkQ_bijective_of_isIdempotentElem`).

For ideals `I ≤ J` of a commutative ring `A`, one has `(J/I) (A/I ⊗ M) = A/I ⊗ M` exactly when
`J M = M` (`Ideal.map_smul_top_quotient_tensorProduct_eq_top_iff`).

## References

* [Stacks Project, Lemma 10.128.3](https://stacks.math.columbia.edu/tag/00R6) for the
  finite-coefficient step in spreading kernel-tensor vanishing.
* `grh-lean`, https://github.com/lsernau/grh-lean (at commit `647eeedb4f0a`, Apache 2.0,
  Copyright 2026 Anthropic, PBC), file `src/Lib/PadicComparison/Descent/AlmostDescent.lean`
  (`New.Variety.MaxIdealTensor.isTorsionFree_of_isReduced`).
* [ShortProof]: `grh-lean`,
  https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207,
  file `src/Lib/PadicComparison/Descent/AlmostDescent.lean`
  (`New.Variety.rTensor_ideal_subtype_eq_zero`, `New.Variety.tensorPush_quotient_ne_zero`);
  Apache 2.0, Copyright 2026 Anthropic, PBC. Source of the generalized radical-vanishing,
  ideal-generation, and quotient-bijectivity theorems
  `TauCeti.subsingleton_tensorProduct_of_isRadical`, `Ideal.smul_top_eq_top_tensorProduct`,
  `Ideal.radical_smul_top_eq_top_tensorProduct`, and
  `Ideal.rTensor_mkQ_bijective_of_isIdempotentElem`.
-/

public section

open TensorProduct
open scoped Pointwise

namespace Ideal

section FiniteCoefficients

open LinearMap

variable {R A M : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
  [AddCommMonoid M] [Module R M]

/-- If the image of a tensor vanishes in `M ⊗[R] I.map (algebraMap R A)`, a finite coefficient
set ensures that its image vanishes in `M ⊗[R] I.map (algebraMap R B)` for every `R`-subalgebra
`B` that contains the set. -/
theorem exists_finset_lTensor_idealMap_eq_zero (I : Ideal R)
    {t : M ⊗[R] I} (ht : (Algebra.idealMap A I).lTensor M t = 0) :
    ∃ s : Finset A, ∀ B : Subalgebra R A, (↑s : Set A) ⊆ B →
      (Algebra.idealMap B I).lTensor M t = 0 := by
  obtain ⟨D, hD, w, hw⟩ := TensorProduct.exists_of_fg (TensorProduct.comm R M I t)
  let f := Algebra.idealMap A I ∘ₗ D.subtype
  let P := LinearMap.range f
  have hP : P.FG := by
    simpa only [P, f, LinearMap.range_comp, Submodule.range_subtype] using
      hD.map (Algebra.idealMap A I)
  let u := f.rangeRestrict.rTensor M w
  have hu : P.subtype.rTensor M u = 0 := by
    have h := congrArg (fun k ↦ LinearMap.rTensor M k w) f.subtype_comp_rangeRestrict
    simpa only [rTensor_comp_apply, f, hw, rTensor_comm, ht, map_zero, u] using h
  obtain ⟨Q, hPQ, hQ, hvanish⟩ := TensorProduct.eq_zero_of_fg_of_subtype_eq_zero hP hu
  obtain ⟨s, hs⟩ := I.exists_finset_le_range_idealMap Q hQ
  refine ⟨s, fun B hB ↦ ?_⟩
  let g := B.val.idealMap I
  have hg : Function.Injective g := B.val.idealMap_injective I Subtype.val_injective
  let liftQ := Q.subtype.codRestrictOfInjective g hg (fun x ↦ hs B hB x.property)
  have hcomp :
      liftQ ∘ₗ Submodule.inclusion hPQ ∘ₗ f.rangeRestrict = Algebra.idealMap B I ∘ₗ D.subtype := by
    apply (LinearMap.cancel_left hg).mp
    simp only [← LinearMap.comp_assoc, liftQ, LinearMap.codRestrictOfInjective_comp,
      Submodule.subtype_comp_inclusion, P, LinearMap.subtype_comp_rangeRestrict, g,
      AlgHom.idealMap_comp_idealMap, f]
  have h := congrArg (fun k ↦ LinearMap.rTensor M k w) hcomp
  have hEval : liftQ.rTensor M ((Submodule.inclusion hPQ).rTensor M u) =
      TensorProduct.comm R M _ ((Algebra.idealMap B I).lTensor M t) := by
    simpa only [rTensor_comp_apply, hw, rTensor_comm, u] using h
  exact (TensorProduct.comm R M _).map_eq_zero_iff.mp (hEval.symm.trans (by rw [hvanish, map_zero]))

/-- If the extended ideal inclusion into `A` stays injective after tensoring with `M` over `R`,
a tensor killed by the original ideal inclusion has zero image in `M ⊗[R] I.map (algebraMap R B)`
for every `R`-subalgebra `B` containing a suitable finite set of coefficients. -/
theorem exists_finset_lTensor_idealMap_eq_zero_of_injective (I : Ideal R)
    (hA : Function.Injective
      (((I.map (algebraMap R A)).subtype.restrictScalars R).lTensor M))
    {t : M ⊗[R] I} (ht : I.subtype.lTensor M t = 0) :
    ∃ s : Finset A, ∀ B : Subalgebra R A, (↑s : Set A) ⊆ B →
      (Algebra.idealMap B I).lTensor M t = 0 := by
  apply I.exists_finset_lTensor_idealMap_eq_zero
  apply hA
  have h := congrArg (fun k ↦ LinearMap.lTensor M k t) (I.map_subtype_comp_idealMap (A := A))
  simpa only [lTensor_comp_apply, ht, map_zero] using h

end FiniteCoefficients

variable {R S : Type*} [CommSemiring R] [Semiring S] [Algebra R S]

/-- The extended ideal is the image of its tensor base change under scalar multiplication. -/
theorem map_eq_baseChange_map_rid (I : Ideal R) :
    I.map (algebraMap R S) =
      (I.baseChange S).map (AlgebraTensorModule.rid R S S).toLinearMap := by
  rw [Submodule.baseChange_eq_span, Submodule.map_span, Submodule.map_coe,
    Set.image_image]
  simp only [LinearEquiv.coe_toLinearMap, TensorProduct.mk_apply,
    AlgebraTensorModule.rid_tmul, Algebra.smul_def, mul_one]
  rfl

/-- A two-sided ideal with flat quotient is recovered by contracting its scalar extension along an
injective scalar map. The scalar extension need not be faithfully flat. -/
theorem comap_map_includeRight_of_flat_quotient_of_injective {R A B : Type*} [CommRing R]
    [Ring A] [Ring B] [Algebra R A] [Algebra R B] (I : Ideal B) [I.IsTwoSided]
    [Module.Flat R (B ⧸ I)] (h : Function.Injective (algebraMap R A)) :
    (I.map (Algebra.TensorProduct.includeRight : B →ₐ[R] A ⊗[R] B)).comap
      ((Algebra.TensorProduct.includeRight : B →ₐ[R] A ⊗[R] B) : B →+* A ⊗[R] B) = I := by
  have hker := Algebra.TensorProduct.lTensor_ker (A := A) (Ideal.Quotient.mkₐ R I)
    (Ideal.Quotient.mkₐ_surjective R I)
  rw [Ideal.Quotient.mkₐ_ker] at hker
  refine le_antisymm ?_ Ideal.le_comap_map
  intro b hb
  have hb' : Algebra.TensorProduct.map (AlgHom.id R A) (Ideal.Quotient.mkₐ R I)
      (1 ⊗ₜ[R] b) = 0 := by
    exact RingHom.mem_ker.mp (hker.ge hb)
  have hzero : Ideal.Quotient.mk I b = 0 := by
    apply Algebra.TensorProduct.includeRight_injective (B := B ⧸ I) h
    simpa only [Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.map_tmul,
      AlgHom.id_apply, Ideal.Quotient.mkₐ_eq_mk, TensorProduct.tmul_zero] using hb'
  exact Ideal.Quotient.eq_zero_iff_mem.mp hzero

/-- For a nilpotent ideal `I` of an `R`-algebra `A` and a commutative `R`-algebra `S`, every element
of the base change `S ⊗[R] I` is nilpotent. -/
theorem isNilpotent_of_mem_baseChange {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    (S : Type*) [CommSemiring S] [Algebra R S] {I : Ideal A} (hI : IsNilpotent I)
    {x : S ⊗[R] A} (hx : x ∈ (I.restrictScalars R).baseChange S) : IsNilpotent x := by
  obtain ⟨n, hn⟩ := hI
  have hx' := Submodule.pow_mem_pow _ hx (n + 1)
  rw [← Submodule.baseChange_pow, ← Submodule.restrictScalars_pow n.succ_ne_zero] at hx'
  exact ⟨n + 1, by simpa [Submodule.pow_succ, hn] using hx'⟩

end Ideal

namespace LinearMap

variable {R S M : Type*} [CommRing R] [Ring S] [Algebra R S]
  [AddCommGroup M] [Module R M]

/-- Flatness tests membership in an extended scalar-source kernel on `s ⊗ₜ 1`. -/
theorem mem_map_ker_iff_of_flat [Module.Flat R S] (f : R →ₗ[R] M) (s : S) :
    s ∈ Ideal.map (algebraMap R S) (ker f) ↔ f.baseChange S (s ⊗ₜ[R] 1) = 0 := by
  rw [Ideal.map_eq_baseChange_map_rid, ← f.ker_baseChange_of_flat S,
    Submodule.mem_map_equiv, AlgebraTensorModule.rid_symm_apply, mem_ker]

end LinearMap

namespace Ideal

variable {R S T : Type*} [CommRing R] [Ring S] [Ring T]
  [Algebra R S] [Algebra R T]

/-- Extension along a flat coefficient algebra commutes with contracting a two-sided ideal to
the coefficient ring. The ideal of `T` is extended along the right tensor inclusion and
contracted along the left tensor inclusion. -/
theorem map_comap_algebraMap_eq_of_flat [Module.Flat R S] (I : Ideal T) [I.IsTwoSided] :
    (I.comap (algebraMap R T)).map (algebraMap R S) =
      (I.map (Algebra.TensorProduct.includeRight : T →ₐ[R] S ⊗[R] T)).comap
        ((Algebra.TensorProduct.includeLeft : S →ₐ[R] S ⊗[R] T) : S →+* S ⊗[R] T) := by
  let f := (Algebra.ofId R (T ⧸ I)).toLinearMap
  have hf : LinearMap.ker f = I.comap (algebraMap R T) := by
    ext r
    rw [LinearMap.mem_ker, Ideal.mem_comap]
    exact Ideal.Quotient.eq_zero_iff_mem
  let q := Ideal.Quotient.mkₐ R I
  have hq : RingHom.ker
      (Algebra.TensorProduct.map (AlgHom.id R S) q : S ⊗[R] T →+* S ⊗[R] (T ⧸ I)) =
      I.map ((Algebra.TensorProduct.includeRight : T →ₐ[R] S ⊗[R] T) : T →+* S ⊗[R] T) := by
    have h := Algebra.TensorProduct.lTensor_ker (A := S) q (Ideal.Quotient.mkₐ_surjective R I)
    rw [Ideal.Quotient.mkₐ_ker] at h
    exact h
  ext s
  simp only [← hf, LinearMap.mem_map_ker_iff_of_flat, Ideal.mem_comap, ← hq,
    RingHom.mem_ker, RingHom.coe_coe, LinearMap.baseChange_tmul,
    Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
    f, AlgHom.toLinearMap_apply, map_one]

end Ideal

namespace TauCeti

section Semiring

variable {R S M : Type*} [CommSemiring R] [Semiring S] [Algebra R S]
  [AddCommMonoid M] [Module R M]

/-- Extension of the annihilator is contained in the annihilator after arbitrary base change. -/
theorem annihilator_map_le_baseChange :
    (Module.annihilator R M).map (algebraMap R S) ≤
      Module.annihilator S (S ⊗[R] M) := by
  refine Ideal.map_le_iff_le_comap.mpr fun r hr ↦ Module.mem_annihilator.mpr fun x ↦ ?_
  have h := isTorsionBy_tensorProduct_right (R := R) (M := S) (S := R)
    ((Module.isTorsionBy_iff_mem_annihilator R M).mpr hr)
  simpa only [algebraMap_smul] using h (x := x)

end Semiring

end TauCeti

namespace Ideal

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- If `I ⊗ M → R ⊗ M` and `J ⊗ M → R ⊗ M` are injective, that is, if
`Tor₁(R ⧸ I, M) = Tor₁(R ⧸ J, M) = 0`, and `I M ∩ J M = (I ⊓ J) M`, then `(I ⊔ J) ⊗ M → R ⊗ M` is
injective as well. -/
theorem sup_subtype_rTensor_injective {I J : Ideal R}
    (hI : Function.Injective (I.subtype.rTensor M))
    (hJ : Function.Injective (J.subtype.rTensor M))
    (hIJ : I • (⊤ : Submodule R M) ⊓ J • ⊤ ≤ (I ⊓ J) • ⊤) :
    Function.Injective ((I ⊔ J).subtype.rTensor M) := by
  rw [injective_iff_map_eq_zero]
  intro t ht
  obtain ⟨a, b, rfl⟩ := Submodule.exists_eq_rTensor_inclusion_add I J t
  simp only [map_add, ← LinearMap.rTensor_comp_apply, Submodule.subtype_comp_inclusion] at ht
  -- The image of `a` in `M` lies in `I M ∩ J M`, hence comes from some `s : (I ⊓ J) ⊗ M`.
  obtain ⟨s, hs⟩ : TensorProduct.lid R M (I.subtype.rTensor M a) ∈
      LinearMap.range ((TensorProduct.lid R M).comp ((I ⊓ J).subtype.rTensor M)) := by
    rw [subtype_rTensor_range]
    refine hIJ ⟨?_, ?_⟩
    · rw [← subtype_rTensor_range]
      exact ⟨a, rfl⟩
    · rw [eq_neg_of_add_eq_zero_left ht, map_neg, ← subtype_rTensor_range]
      exact neg_mem ⟨b, rfl⟩
  rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      (TensorProduct.lid R M).injective.eq_iff] at hs
  -- Since `I ⊗ M → R ⊗ M` and `J ⊗ M → R ⊗ M` are injective, `a` and `-b` both come from `s`.
  have ha : (Submodule.inclusion inf_le_left).rTensor M s = a := hI (by
    rw [← LinearMap.rTensor_comp_apply, Submodule.subtype_comp_inclusion, hs])
  have hb : (Submodule.inclusion inf_le_right).rTensor M (-s) = b := hJ (by
    rw [← LinearMap.rTensor_comp_apply, Submodule.subtype_comp_inclusion, map_neg, hs,
      eq_neg_of_add_eq_zero_right ht])
  simp only [← ha, ← hb, ← LinearMap.rTensor_comp_apply, Submodule.inclusion_comp_inclusion,
    map_neg, add_neg_cancel]

variable (I : Ideal R) (M)

/-- When `I ⊗[R] M → R ⊗[R] M` is injective (for instance when `M` is flat), multiplication
`a ⊗ x ↦ a • x` identifies `I ⊗[R] M` with the submodule `I M`. -/
noncomputable def tensorEquivSMulTop (hI : Function.Injective (I.subtype.rTensor M)) :
    I ⊗[R] M ≃ₗ[R] (I • ⊤ : Submodule R M) :=
  (LinearEquiv.ofInjective ((TensorProduct.lid R M).toLinearMap ∘ₗ I.subtype.rTensor M)
    ((TensorProduct.lid R M).injective.comp hI)).trans
    (LinearEquiv.ofEq _ _ (I.subtype_rTensor_range M))

variable {I M}

@[simp]
theorem coe_tensorEquivSMulTop_tmul (hI : Function.Injective (I.subtype.rTensor M)) (a : I)
    (x : M) : (I.tensorEquivSMulTop M hI (a ⊗ₜ x) : M) = (a : R) • x := by
  simp [tensorEquivSMulTop]

theorem tensorEquivSMulTop_symm_smul (hI : Function.Injective (I.subtype.rTensor M)) {a : R}
    (ha : a ∈ I) (x : M) (h : a • x ∈ (I • ⊤ : Submodule R M)) :
    (I.tensorEquivSMulTop M hI).symm ⟨a • x, h⟩ = ⟨a, ha⟩ ⊗ₜ x :=
  (LinearEquiv.symm_apply_eq _).mpr (Subtype.ext (coe_tensorEquivSMulTop_tmul hI ⟨a, ha⟩ x).symm)

end Ideal

section IsSMulRegular

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]

/-- If `x` is `M`-regular, the map `(x) ⊗[R] M → R ⊗[R] M` is injective. For a commutative ring `R`
and an `R`-module `M`, this says `Tor₁ᴿ(R ⧸ (x), M) = 0`. -/
theorem IsSMulRegular.span_singleton_subtype_rTensor_injective {x : R}
    (reg : IsSMulRegular M x) :
    Function.Injective ((Ideal.span {x}).subtype.rTensor M) := by
  let x' : Ideal.span {x} := ⟨x, Ideal.mem_span_singleton_self x⟩
  have h (t : Ideal.span {x} ⊗[R] M) : ∃ m, t = x' ⊗ₜ m := by
    induction t using TensorProduct.inductionOn with
    | tmul y m =>
      obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp y.property
      exact ⟨a • m, by rw [← smul_tmul]; congr 1; ext; simp [x', ← ha]⟩
    | add t u ht hu =>
      obtain ⟨m, rfl⟩ := ht
      obtain ⟨n, rfl⟩ := hu
      exact ⟨m + n, (tmul_add _ _ _).symm⟩
  intro t u htu
  obtain ⟨m, rfl⟩ := h t
  obtain ⟨n, rfl⟩ := h u
  have : x • m = x • n := by simpa [x'] using congr(TensorProduct.lid R M $htu)
  rw [reg this]

end IsSMulRegular

namespace Ideal

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]

/-- If the image of `x : R` in an `R`-algebra `S` is a nonzerodivisor, the map
`S ⊗[R] (x) → S ⊗[R] R` is injective, that is, `Tor₁ᴿ(S, R ⧸ (x)) = 0`. -/
theorem span_singleton_subtype_lTensor_injective {x : R}
    (hx : algebraMap R S x ∈ nonZeroDivisors S) :
    Function.Injective ((span {x}).subtype.lTensor S) :=
  (LinearMap.lTensor_inj_iff_rTensor_inj _ _).2
    (IsSMulRegular.span_singleton_subtype_rTensor_injective
      ((isSMulRegular_algebraMap_iff S).1
        ((TauCeti.isSMulRegular_iff_mem_nonZeroDivisors _).2 hx)))

end Ideal

namespace Ideal

variable {R S D Q : Type*} [CommSemiring R] [Semiring S] [Algebra R S]
  [AddCommMonoid D] [Module R D] [Module S D] [IsScalarTower R S D]
  [AddCommMonoid Q] [Module R Q]

/-- If `K • ⊤ = ⊤` on an `R`-module `Q`, then `K.map (algebraMap R S) • ⊤ = ⊤` on `D ⊗[R] Q`. -/
theorem smul_top_eq_top_tensorProduct (K : Ideal R) (hQ : K • (⊤ : Submodule R Q) = ⊤) :
    K.map (algebraMap R S) • (⊤ : Submodule S (D ⊗[R] Q)) = ⊤ := by
  refine top_unique fun z _ ↦ ?_
  induction z with
  | add _ _ hz₁ hz₂ => exact add_mem (hz₁ Submodule.mem_top) (hz₂ Submodule.mem_top)
  | tmul w q =>
    have hq : q ∈ K • (⊤ : Submodule R Q) := hQ.symm ▸ Submodule.mem_top
    refine Submodule.smul_induction_on
      (p := fun q : Q ↦ w ⊗ₜ[R] q ∈ K.map (algebraMap R S) • (⊤ : Submodule S (D ⊗[R] Q)))
      hq (fun s hs q' _ ↦ ?_) fun _ _ h₁ h₂ ↦ by rw [tmul_add]; exact add_mem h₁ h₂
    rw [tmul_smul, ← algebraMap_smul S s (w ⊗ₜ[R] q')]
    exact Submodule.smul_mem_smul (Ideal.mem_map_of_mem _ hs) Submodule.mem_top

/-- For ideals `I ≤ J` of `A`, the ideal `J/I` of `A/I` satisfies `(J/I) (A/I ⊗ M) = A/I ⊗ M`
exactly when `J M = M`. -/
theorem map_smul_top_quotient_tensorProduct_eq_top_iff {A M : Type*} [CommRing A]
    [AddCommGroup M] [Module A M] {I J : Ideal A} (h : I ≤ J) :
    J.map (Ideal.Quotient.mk I) • (⊤ : Submodule (A ⧸ I) ((A ⧸ I) ⊗[A] M)) = ⊤ ↔
      J • (⊤ : Submodule A M) = ⊤ := by
  -- The map `M → A/I ⊗ M` is surjective with kernel `I M ≤ J M`.
  let π := TensorProduct.mk A (A ⧸ I) M 1
  have hπ : LinearMap.range π = ⊤ := LinearMap.range_eq_top.2 <|
    TensorProduct.mk_surjective A M (A ⧸ I) Ideal.Quotient.mk_surjective
  have hker : LinearMap.ker π ≤ J • (⊤ : Submodule A M) := by
    rw [LinearMap.ker_tensorProductMk]
    exact Submodule.smul_mono_left h
  have hmap : (J • (⊤ : Submodule A M)).map π = J • ⊤ := by
    rw [Submodule.map_smul'', Submodule.map_top, hπ]
  rw [← Submodule.restrictScalars_eq_top_iff A, ← Ideal.Quotient.algebraMap_eq,
    Ideal.smul_restrictScalars, Submodule.restrictScalars_top, ← hmap,
    LinearMap.map_eq_top_iff hπ, sup_eq_left.2 hker]

end Ideal

namespace Ideal

variable {R : Type*} (S : Type*) [CommSemiring R] [CommSemiring S] [Algebra R S] (I : Ideal R)

/-- The map `S ⊗[R] I → I S` induced by `I → I S` is surjective. -/
theorem liftBaseChange_idealMap_surjective :
    Function.Surjective ((Algebra.idealMap S I).liftBaseChange S) := by
  let J := I.map (algebraMap R S)
  have hle : J ≤ (LinearMap.range ((Algebra.idealMap S I).liftBaseChange S)).map J.subtype :=
    map_le_iff_le_comap.mpr fun a ha ↦
      ⟨⟨algebraMap R S a, mem_map_of_mem _ ha⟩, ⟨1 ⊗ₜ ⟨a, ha⟩, by ext; simp⟩, rfl⟩
  intro y
  obtain ⟨z, hz, hzy⟩ := hle y.property
  obtain ⟨x, rfl⟩ := hz
  exact ⟨x, Subtype.ext hzy⟩

/-- If `S ⊗[R] I → S ⊗[R] R` is injective, for instance when `S` is flat over `R`, the map
`S ⊗[R] I → I S` induced by `I → I S` is bijective. -/
theorem liftBaseChange_idealMap_bijective_of_injective
    (h : Function.Injective (I.subtype.lTensor S)) :
    Function.Bijective ((Algebra.idealMap S I).liftBaseChange S) := by
  refine ⟨?_, liftBaseChange_idealMap_surjective S I⟩
  have hcomp : (I.map (algebraMap R S)).subtype ∘ₗ (Algebra.idealMap S I).liftBaseChange S =
      (AlgebraTensorModule.rid R S S).toLinearMap ∘ₗ I.subtype.baseChange S := by
    apply LinearMap.restrictScalars_injective R
    ext s x
    simp [Algebra.smul_def, mul_comm]
  exact Function.Injective.of_comp (f := (I.map (algebraMap R S)).subtype) <| by
    rw [← LinearMap.coe_comp, hcomp, LinearMap.coe_comp, LinearMap.baseChange_eq_lTensor]
    exact (AlgebraTensorModule.rid R S S).injective.comp h

/-- If an ideal `I` and its extension `I S` are invertible, the map `S ⊗[R] I → I S` induced by
`I → I S` is bijective. -/
theorem liftBaseChange_idealMap_bijective_of_invertible [Module.Invertible R I]
    [Module.Invertible S (I.map (algebraMap R S))] :
    Function.Bijective ((Algebra.idealMap S I).liftBaseChange S) :=
  Module.Invertible.bijective_of_surjective (liftBaseChange_idealMap_surjective S I)

/-- The kernel of the surjection `S ⊗[R] I → I S` is killed by the extended ideal `I S`. -/
theorem isTorsionBySet_ker_liftBaseChange_idealMap :
    Module.IsTorsionBySet S (LinearMap.ker ((Algebra.idealMap S I).liftBaseChange S))
      (I.map (algebraMap R S)) := by
  rw [Module.isTorsionBySet_iff_subset_annihilator, SetLike.coe_subset_coe,
    map_le_iff_le_comap]
  intro ε hε
  rw [mem_comap, Module.mem_annihilator]
  rintro ⟨k, hk⟩
  -- `s ⊗ a ↦ s ⊗ (a ε) = (ε s) ⊗ a` factors multiplication by `ε` through `S ⊗[R] I → I S`.
  have key : ∀ x : S ⊗[R] I, ((Algebra.idealMap S I).liftBaseChange S x : S) •
      (1 ⊗ₜ[R] ⟨ε, hε⟩) = algebraMap R S ε • x := by
    intro x
    induction x using TensorProduct.inductionOn with
    | tmul w a =>
      simp only [LinearMap.liftBaseChange_tmul, SetLike.val_smul, Algebra.idealMap_apply_coe,
        TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [mul_comm, ← Algebra.smul_def, ← Algebra.smul_def, TensorProduct.smul_tmul,
        TensorProduct.smul_tmul]
      congr 1
      ext; simp [mul_comm]
    | add x y hx hy => simp only [map_add, Submodule.coe_add, add_smul, hx, hy, smul_add]
  apply Subtype.ext
  rw [Submodule.coe_smul, ← key, LinearMap.mem_ker.mp hk, Submodule.coe_zero, zero_smul,
    Submodule.coe_zero]

variable {I}

/-- For an idempotent ideal `I`, `I S • (S ⊗[R] I) = S ⊗[R] I`. -/
theorem smul_top_baseChange_eq_top (hI : IsIdempotentElem I) :
    I.map (algebraMap R S) • (⊤ : Submodule S (S ⊗[R] I)) = ⊤ :=
  I.smul_top_eq_top_tensorProduct (smul_top_eq_top_of_isIdempotentElem hI)

end Ideal

namespace Module

open LinearMap

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]

/-- Let `M` be an `S`-module with `R`-action induced by `R → S`, and let `J` be an ideal of `R`.
If `J ⊗[R] M → M` is injective, then so is `J S ⊗[S] M → M`. Over commutative rings this says that
if `Tor₁ᴿ(R ⧸ J, M) = 0`, then `Tor₁ˢ(S ⧸ J S, M) = 0`. -/
theorem _root_.Ideal.map_subtype_rTensor_injective {S : Type*} [CommSemiring S] [Algebra R S]
    [Module S M] [IsScalarTower R S M] {J : Ideal R}
    (hJ : Function.Injective (J.subtype.rTensor M)) :
    Function.Injective ((J.map (algebraMap R S)).subtype.rTensor M) := by
  rw [← lTensor_inj_iff_rTensor_inj] at hJ ⊢
  -- `M ⊗[S] (S ⊗[R] J) → M ⊗[S] J S → M` is `M ⊗[R] J → M`, and `S ⊗[R] J → J S` is onto.
  let ψ := (Algebra.idealMap S J).liftBaseChange S
  let e := AlgebraTensorModule.cancelBaseChange R S S M J
  have key (x : M ⊗[S] (S ⊗[R] J)) :
      TensorProduct.rid S M ((J.map (algebraMap R S)).subtype.lTensor M (ψ.lTensor M x)) =
        TensorProduct.rid R M (J.subtype.lTensor M (e x)) := by
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul m y =>
      induction y using TensorProduct.inductionOn with
      | add y z hy hz => simp only [tmul_add, map_add, hy, hz]
      | tmul s j =>
        simpa [ψ, e, algebraMap_smul] using smul_comm s (j : R) m
  have hinj : Function.Injective
      (TensorProduct.rid S M ∘ (J.map (algebraMap R S)).subtype.lTensor M ∘ ψ.lTensor M) := by
    have : (TensorProduct.rid S M ∘ (J.map (algebraMap R S)).subtype.lTensor M ∘ ψ.lTensor M) =
        TensorProduct.rid R M ∘ J.subtype.lTensor M ∘ e := funext key
    rw [this]
    exact (TensorProduct.rid R M).injective.comp (hJ.comp e.injective)
  exact (Function.Injective.of_comp hinj).of_comp_right
    (lTensor_surjective M (Ideal.liftBaseChange_idealMap_surjective S J))

/-- Let `M` be an `S`-module with `R`-action induced by `R → S`, and let `J` be an ideal of `R`.
If `M ⊗[R] J → M` is injective, then so is `M ⊗[S] J S → M`. This is
`Ideal.map_subtype_rTensor_injective` with the factors exchanged. -/
theorem _root_.Ideal.map_subtype_lTensor_injective_of_subtype_lTensor_injective
    {S : Type*} [CommSemiring S] [Algebra R S] [Module S M] [IsScalarTower R S M] {J : Ideal R}
    (hJ : Function.Injective (J.subtype.lTensor M)) :
    Function.Injective ((J.map (algebraMap R S)).subtype.lTensor M) :=
  (lTensor_inj_iff_rTensor_inj _ _).2
    (Ideal.map_subtype_rTensor_injective ((lTensor_inj_iff_rTensor_inj _ _).1 hJ))

/-- Let `M` be an `S`-module with `R`-action induced by `R → S`. If `M` is flat over `R`, then
`J S ⊗[S] M → M` is injective for every ideal `J` of `R`. Over commutative rings this says that
`Tor₁ˢ(S ⧸ J S, M) = 0`. -/
theorem _root_.Ideal.map_subtype_rTensor_injective_of_flat {S : Type*} [CommSemiring S]
    [Algebra R S] [Module S M] [IsScalarTower R S M] [Flat R M] (J : Ideal R) :
    Function.Injective ((J.map (algebraMap R S)).subtype.rTensor M) :=
  Ideal.map_subtype_rTensor_injective
    (Flat.rTensor_preserves_injective_linearMap _ J.injective_subtype)

end Module

namespace Ideal

variable {R : Type*} (S : Type*) [CommRing R] [CommRing S] [Algebra R S] {I : Ideal R}

/-- Over a flat `R`-algebra `S`, the map `S ⊗[R] I → I S` induced by `I → I S` is bijective. -/
theorem liftBaseChange_idealMap_bijective [Module.Flat R S] (I : Ideal R) :
    Function.Bijective ((Algebra.idealMap S I).liftBaseChange S) :=
  liftBaseChange_idealMap_bijective_of_injective S I
    (Module.Flat.lTensor_preserves_injective_linearMap _ I.injective_subtype)

variable {S} in
/-- Along a flat ring map `R → S`, the fibre of the extended ideal `I S` at a field-valued point
`S → F` has the same dimension as the fibre of `I`: by flatness, `S ⊗[R] I` is `I S`
(`Ideal.liftBaseChange_idealMap_bijective`). -/
theorem finrank_tensor_map_of_flat {F : Type*} [Field F] [Algebra R F] [Algebra S F]
    [IsScalarTower R S F] [Module.Flat R S] (I : Ideal R) :
    Module.finrank F (F ⊗[S] I.map (algebraMap R S)) = Module.finrank F (F ⊗[R] I) := by
  let e := LinearEquiv.ofBijective _ (liftBaseChange_idealMap_bijective S I)
  rw [← (e.baseChange S F _ _).finrank_eq,
    (AlgebraTensorModule.cancelBaseChange R S F F I).finrank_eq]

/-- For an idempotent ideal `I`, the square `π ⊗ π` of `π : S ⊗[R] I → I S` is bijective: its
kernel is generated by `ker π ⊗ (S ⊗[R] I)` and `(S ⊗[R] I) ⊗ ker π`, which vanish since `I S`
kills `ker π` and `I S • (S ⊗[R] I) = S ⊗[R] I`. -/
private theorem map_liftBaseChange_idealMap_bijective (hI : IsIdempotentElem I) :
    Function.Bijective (TensorProduct.map ((Algebra.idealMap S I).liftBaseChange S)
      ((Algebra.idealMap S I).liftBaseChange S)) := by
  set π := (Algebra.idealMap S I).liftBaseChange S
  have hπ : Function.Surjective π := liftBaseChange_idealMap_surjective S I
  have hex := LinearMap.exact_subtype_ker_map π
  refine ⟨?_, TensorProduct.map_surjective hπ hπ⟩
  have := TauCeti.subsingleton_tensorProduct_of_isTorsionBySet_right
    (smul_top_baseChange_eq_top S hI) (isTorsionBySet_ker_liftBaseChange_idealMap S I)
  have := TauCeti.subsingleton_tensorProduct_of_isTorsionBySet_left
    (isTorsionBySet_ker_liftBaseChange_idealMap S I) (smul_top_baseChange_eq_top S hI)
  refine (injective_iff_map_eq_zero _).mpr fun x hx ↦ ?_
  have hx : x ∈ LinearMap.ker (TensorProduct.map π π) := hx
  -- The kernel types are given explicitly so that both exactness hypotheses unify.
  rw [TensorProduct.map_ker (M := LinearMap.ker π) (M' := LinearMap.ker π) hex hπ hex hπ] at hx
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hx
  obtain ⟨y, rfl⟩ := hy
  obtain ⟨z, rfl⟩ := hz
  rw [Subsingleton.elim y 0, Subsingleton.elim z 0, map_zero, map_zero, add_zero]

/-- For an idempotent ideal `I`, the base change of `I ⊗[R] I` is the tensor square of the
extended ideal: `S ⊗[R] (I ⊗[R] I) ≅ I S ⊗[S] I S` (Gabber–Ramero Remark 2.1.4(ii)). -/
noncomputable def baseChangeTensorSelfEquiv (hI : IsIdempotentElem I) :
    S ⊗[R] (I ⊗[R] I) ≃ₗ[S] I.map (algebraMap R S) ⊗[S] I.map (algebraMap R S) :=
  AlgebraTensorModule.distribBaseChange R S I I ≪≫ₗ
    LinearEquiv.ofBijective _ (map_liftBaseChange_idealMap_bijective S hI)

@[simp]
theorem baseChangeTensorSelfEquiv_tmul (hI : IsIdempotentElem I) (s : S) (a b : I) :
    baseChangeTensorSelfEquiv S hI (s ⊗ₜ (a ⊗ₜ b)) =
      s • (Algebra.idealMap S I a ⊗ₜ[S] Algebra.idealMap S I b) := by
  simp [baseChangeTensorSelfEquiv, TensorProduct.smul_tmul']

/-- For an invertible ideal `I`, if `S` has no `I`-torsion, then `S ⊗[R] I → I S` is injective. -/
theorem liftBaseChange_idealMap_injective_of_invertible [Module.Invertible R I]
    (h : ∀ s : S, (∀ a ∈ I, algebraMap R S a * s = 0) → s = 0) :
    Function.Injective ((Algebra.idealMap S I).liftBaseChange S) := by
  refine (injective_iff_map_eq_zero _).mpr fun x hx ↦ ?_
  -- For a linear form `φ` and `a ∈ I`, `a φ(x) = φ(a x) = 0` since `I S` kills the kernel.
  refine (Module.forall_dual_apply_eq_zero_iff S x).mp fun φ ↦ h _ fun a ha ↦ ?_
  have key := congrArg (φ ∘ Subtype.val) (isTorsionBySet_ker_liftBaseChange_idealMap S I
    (x := ⟨x, hx⟩) (a := ⟨algebraMap R S a, mem_map_of_mem _ ha⟩))
  simpa [Algebra.smul_def] using key

/-- **The extension of an invertible ideal is invertible exactly when there is no torsion**: for an
invertible ideal `I` of `R`, the extended ideal `I S` is an invertible `S`-module if and only if no
nonzero `s : S` is killed by `I`. -/
theorem invertible_map_iff [Module.Invertible R I] :
    Module.Invertible S (I.map (algebraMap R S)) ↔
      ∀ s : S, (∀ a ∈ I, algebraMap R S a * s = 0) → s = 0 := by
  refine ⟨fun _ s hs ↦ ?_, fun h ↦ ?_⟩
  · have hle : I.map (algebraMap R S) ≤ LinearMap.ker (LinearMap.mulLeft S s) :=
      Ideal.map_le_iff_le_comap.mpr fun a ha ↦ by simp [mul_comm s, hs a ha]
    refine FaithfulSMul.eq_of_smul_eq_smul (M := S) (α := I.map (algebraMap R S))
      (m₂ := 0) fun m ↦ Subtype.ext ?_
    simpa using hle m.property
  · exact .congr (.ofBijective _ ⟨liftBaseChange_idealMap_injective_of_invertible S h,
      liftBaseChange_idealMap_surjective S I⟩)

/-- For a flat ideal `I`, the elements of `I` killed by `a` form the product of `I` with
the kernel of multiplication by `a` on `R`. -/
theorem inf_ker_mulLeft_eq_mul_of_flat (I : Ideal R) [Module.Flat R I] (a : R) :
    I ⊓ LinearMap.ker (LinearMap.mulLeft R a) = I * LinearMap.ker (LinearMap.mulLeft R a) := by
  let K := LinearMap.ker (LinearMap.mulLeft R a)
  refine le_antisymm ?_ Ideal.mul_le_inf
  intro x hx
  let y : I := ⟨x, hx.1⟩
  let e := TensorProduct.rid R I
  have hy : a • y = 0 := Subtype.ext (LinearMap.mem_ker.mp hx.2)
  have ha : LinearMap.mulLeft R a = a • LinearMap.id := by
    apply LinearMap.ext_ring
    simp only [LinearMap.mulLeft_apply, LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul]
  have hscalar : a • e.symm y = 0 := by rw [← map_smul, hy, map_zero]
  have he : (LinearMap.mulLeft R a).lTensor I (e.symm y) = 0 := by
    simpa only [ha, LinearMap.lTensor_smul, LinearMap.lTensor_id, LinearMap.smul_apply,
      LinearMap.id_apply] using hscalar
  have hex : Function.Exact (K.subtype.lTensor I) ((LinearMap.mulLeft R a).lTensor I) :=
    Module.Flat.lTensor_exact I (LinearMap.exact_subtype_ker_map _)
  obtain ⟨w, hw⟩ := (hex _).mp he
  let f := I.subtype.comp e.toLinearMap
  have hf : f.comp (K.subtype.lTensor I) = Submodule.mulMap I K := by
    ext i k
    simp [f, e, mul_comm]
  rw [← Submodule.mulMap_range, ← hf]
  exact ⟨w, by rw [LinearMap.comp_apply, hw]; simp [f, y]⟩

end Ideal

namespace TensorProduct

section Monoid

variable {R S M : Type*} [CommSemiring R] [Semiring S] [Algebra R S] [AddCommMonoid M]
  [Module R M]

/-- If `m ∈ J M` for an ideal `J` of `R`, then `1 ⊗ m ∈ (J S) (S ⊗[R] M)`. -/
theorem one_tmul_mem_map_smul_top {J : Ideal R} {m : M} (hm : m ∈ (J • ⊤ : Submodule R M)) :
    (1 : S) ⊗ₜ[R] m ∈ (J.map (algebraMap R S) • ⊤ : Submodule S (S ⊗[R] M)) := by
  refine Submodule.smul_induction_on hm (fun a ha y _ ↦ ?_) (fun x y hx hy ↦ ?_)
  · rw [tmul_smul, ← algebraMap_smul S a]
    exact Submodule.smul_mem_smul (Ideal.mem_map_of_mem _ ha) Submodule.mem_top
  · rw [tmul_add]
    exact add_mem hx hy

end Monoid

variable {R S M : Type*} [CommRing R] [CommRing S] [Algebra R S] [AddCommGroup M] [Module R M]

/-- If `R → S ⧸ J` is surjective, then every element of `S ⊗[R] M` is of the form `1 ⊗ m` modulo
`J (S ⊗[R] M)`. -/
theorem exists_sub_one_tmul_mem_smul_top {J : Ideal S}
    (hJ : Function.Surjective ((Ideal.Quotient.mk J).comp (algebraMap R S))) (x : S ⊗[R] M) :
    ∃ m : M, x - 1 ⊗ₜ m ∈ (J • ⊤ : Submodule S (S ⊗[R] M)) := by
  induction x with
  | tmul b m =>
    obtain ⟨a, ha⟩ := hJ (Ideal.Quotient.mk J b)
    rw [RingHom.comp_apply, Ideal.Quotient.eq] at ha
    refine ⟨a • m, ?_⟩
    have : b ⊗ₜ[R] m - 1 ⊗ₜ (a • m) = (b - algebraMap R S a) • ((1 : S) ⊗ₜ[R] m) := by
      rw [tmul_smul, ← algebraMap_smul S a]
      simp only [smul_tmul', smul_eq_mul, mul_one, sub_tmul]
    rw [this]
    exact Submodule.smul_mem_smul (sub_mem_comm_iff.mp ha) Submodule.mem_top
  | add x y hx hy =>
    obtain ⟨m, hm⟩ := hx
    obtain ⟨m', hm'⟩ := hy
    refine ⟨m + m', ?_⟩
    rw [tmul_add]
    convert add_mem hm hm' using 1
    abel

end TensorProduct

namespace Ideal

section Reduced

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] [IsReduced S]

/-- For a flat ideal `I` of `R`, a reduced `R`-algebra `S`, and `t : R`, if every `m ∈ I` factors
as `s * k` with `k ∈ I` and `s ∈ √(t)`, then `t` is regular on `I ⊗[R] S`. -/
theorem isSMulRegular_tensorProduct_of_isReduced (I : Ideal R) [Module.Flat R I] {t : R}
    (hI : ∀ m ∈ I, ∃ s ∈ (Ideal.span {t}).radical, ∃ k ∈ I, s * k = m) :
    IsSMulRegular (I ⊗[R] S) t := by
  -- Every `t`-torsion element `x ∈ S` is killed by `s`, since `s ^ n ∈ (t)` makes `s • x`
  -- nilpotent in the reduced ring `S`.
  have h_ker : LinearMap.lTensor I (LinearMap.ker (LinearMap.lsmul R S t)).subtype = 0 := by
    refine TensorProduct.ext' fun ⟨m, hm⟩ ⟨x, hx⟩ ↦ ?_
    obtain ⟨s, hs, k, hk, rfl⟩ := hI m hm
    obtain ⟨n, hn⟩ := Ideal.mem_radical_iff.mp hs
    obtain ⟨d, hd⟩ := Ideal.mem_span_singleton.mp hn
    have htx : t • x = 0 := LinearMap.mem_ker.mp hx
    have hsnx : algebraMap R S s ^ n * x = 0 := by
      have : s ^ n • x = 0 := by rw [hd, mul_comm, mul_smul, htx, smul_zero]
      simpa [Algebra.smul_def] using this
    have hnil : (s • x) ^ (n + 1) = 0 := by
      rw [Algebra.smul_def]
      linear_combination algebraMap R S s * x ^ n * hsnx
    have hsx : s • x = 0 := IsReduced.eq_zero _ ⟨n + 1, hnil⟩
    have hm_eq : (⟨s * k, hm⟩ : I) = s • (⟨k, hk⟩ : I) :=
      Subtype.ext (Submodule.coe_smul s ⟨k, hk⟩).symm
    rw [LinearMap.lTensor_tmul, hm_eq, smul_tmul]
    simp [hsx]
  have h_inj : Function.Injective (LinearMap.lTensor I (LinearMap.lsmul R S t)) :=
    (LinearMap.injective_iff_eq_zero_of_exact
      (Module.Flat.lTensor_exact I (LinearMap.lsmul R S t).exact_subtype_ker_map)).mpr h_ker
  rw [LinearMap.lsmul_eq_distribSMulToLinearMap, LinearMap.lTensor_smul_action] at h_inj
  exact fun a b h ↦ h_inj (by simpa using h)

/-- For a flat ideal `I` of `R` and a reduced `R`-algebra `S`, if for every regular element `t`
of `R` each `m ∈ I` factors as `s * k` with `k ∈ I` and `s ∈ √(t)`, then `I ⊗[R] S` is
torsion-free over `R`. -/
theorem isTorsionFree_tensorProduct_of_isReduced (I : Ideal R) [Module.Flat R I]
    (hI : ∀ t : R, IsRegular t → ∀ m ∈ I,
      ∃ s ∈ (Ideal.span {t}).radical, ∃ k ∈ I, s * k = m) :
    Module.IsTorsionFree R (I ⊗[R] S) :=
  ⟨fun t ht ↦ I.isSMulRegular_tensorProduct_of_isReduced (hI t ht)⟩

end Reduced

end Ideal

namespace TauCeti

section RadicalVanishing

variable {S A M : Type*} [CommSemiring S] [Semiring A] [Algebra S A]
  [AddCommMonoid M] [Module S M]

/-- If `t : S` annihilates `M`, `(Ideal.span {t}).radical • ⊤ = ⊤` on `M`, and
`algebraMap S A t` is radical in `A`, then `A ⊗[S] M` is subsingleton. -/
theorem subsingleton_tensorProduct_of_isRadical {t : S}
    (htM : ∀ z : M, t • z = 0) (hM : (Ideal.span {t}).radical • (⊤ : Submodule S M) = ⊤)
    (htA : IsRadical (algebraMap S A t)) :
    Subsingleton (A ⊗[S] M) := by
  refine subsingleton_of_forall_eq 0 fun x ↦ ?_
  induction x with
  | add _ _ hx hy => rw [hx, hy, add_zero]
  | tmul y z =>
    have hz : z ∈ (Ideal.span {t}).radical • (⊤ : Submodule S M) := hM.symm ▸ Submodule.mem_top
    refine Submodule.smul_induction_on hz (fun s hs z' _ ↦ ?_) fun _ _ h₁ h₂ ↦ by
      rw [tmul_add, h₁, h₂, add_zero]
    obtain ⟨n, hn⟩ := hs
    have hdvd : algebraMap S A t ∣ algebraMap S A s := htA n (algebraMap S A s) <| by
      rw [← map_pow]
      exact map_dvd (algebraMap S A) (Ideal.mem_span_singleton.mp hn)
    obtain ⟨y', hy'⟩ := hdvd.mul_right y
    calc
      y ⊗ₜ[S] (s • z') = (algebraMap S A s * y) ⊗ₜ[S] z' := by rw [← smul_tmul, Algebra.smul_def]
      _ = (t • y') ⊗ₜ[S] z' := by rw [hy', Algebra.smul_def]
      _ = y' ⊗ₜ[S] (t • z') := smul_tmul t y' z'
      _ = 0 := by rw [htM z', tmul_zero]

end RadicalVanishing

end TauCeti

namespace Ideal

section RadicalQuotientInvariance

variable {R S D Q : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S]
  [AddCommMonoid D] [Module R D] [Module S D] [IsScalarTower R S D]
  [AddCommMonoid Q] [Module R Q]

/-- If `K • ⊤ = ⊤` on an `R`-module `Q` and `K ≤ (Ideal.span {t}).radical`, then
`(Ideal.span {algebraMap R S t}).radical • ⊤ = ⊤` on `D ⊗[R] Q`. -/
theorem radical_smul_top_eq_top_tensorProduct (K : Ideal R)
    (hQ : K • (⊤ : Submodule R Q) = ⊤) {t : R} (hKt : K ≤ (Ideal.span {t}).radical) :
    (Ideal.span {algebraMap R S t}).radical • (⊤ : Submodule S (D ⊗[R] Q)) = ⊤ := by
  refine top_unique <| (K.smul_top_eq_top_tensorProduct (S := S) (D := D) hQ).symm.trans_le ?_
  refine Submodule.smul_mono_left ((Ideal.map_mono hKt).trans ?_)
  simpa [Ideal.map_span] using Ideal.map_radical_le (f := algebraMap R S) (I := Ideal.span {t})

end RadicalQuotientInvariance

section QuotientInvariance

variable {R S D N : Type*} [CommRing R] [CommRing S] [Algebra R S]
  [AddCommGroup D] [Module R D] [Module S D] [IsScalarTower R S D]
  [AddCommGroup N] [Module R N]

/-- Quotient invariance for tensor products with an idempotent ideal: for an ideal `I : Ideal A`,
an idempotent ideal `K : Ideal R` with `K ≤ (Ideal.span {t}).radical`, and an `R`-module `N`
killed by `t`, if `I` is either contained in `(algebraMap R A t)` or `algebraMap R A t` is radical
in `A`, then the quotient map `A → A ⧸ I` induces a bijection
`A ⊗[S] (D ⊗[R] (N ⊗[R] K)) → (A ⧸ I) ⊗[S] (D ⊗[R] (N ⊗[R] K))`. -/
theorem rTensor_mkQ_bijective_of_isIdempotentElem {A : Type*} [Ring A] [Algebra R A]
    [Algebra S A] [IsScalarTower R S A] (I : Ideal A) (K : Ideal R) (hK : IsIdempotentElem K)
    {t : R} (hKt : K ≤ (Ideal.span {t}).radical) (hN : ∀ x : N, t • x = 0)
    (hI : (∀ y ∈ I, algebraMap R A t ∣ y) ∨ _root_.IsRadical (algebraMap R A t)) :
    Function.Bijective ((I.restrictScalars S).mkQ.rTensor (D ⊗[R] (N ⊗[R] K))) := by
  refine Submodule.rTensor_mkQ_bijective ?_
  have htM : ∀ z : D ⊗[R] (N ⊗[R] K), algebraMap R S t • z = 0 := fun z ↦ by
    rw [algebraMap_smul]
    exact TauCeti.isTorsionBy_tensorProduct_right
      (TauCeti.isTorsionBy_tensorProduct_left (fun {x} ↦ hN x)) (x := z)
  rw [IsScalarTower.algebraMap_eq R S A] at hI
  rcases hI with h_dvd | h_rad
  · exact (I.restrictScalars S).rTensor_subtype_eq_zero_of_dvd htM h_dvd
  · have hNK : K • (⊤ : Submodule R (N ⊗[R] K)) = ⊤ := by
      simpa [Ideal.map_id] using K.smul_top_eq_top_tensorProduct (S := R) (D := N)
        (smul_top_eq_top_of_isIdempotentElem hK)
    have : Subsingleton (A ⊗[S] (D ⊗[R] (N ⊗[R] K))) :=
      TauCeti.subsingleton_tensorProduct_of_isRadical htM
        (K.radical_smul_top_eq_top_tensorProduct hNK hKt) h_rad
    exact Subsingleton.elim _ _

end QuotientInvariance

end Ideal

namespace TensorProduct.AlgebraTensorModule

/-- The multiplication map from a tensored ideal restricts to the base-linear tensor map. -/
theorem restrictScalars_rid_lTensor_subtype (R A M : Type*) [CommSemiring R] [CommSemiring A]
    [Algebra R A] [AddCommMonoid M] [Module R M] [Module A M] [IsScalarTower R A M]
    (I : Ideal R) :
    ((AlgebraTensorModule.rid R A M).toLinearMap ∘ₗ
      AlgebraTensorModule.lTensor A M I.subtype).restrictScalars R =
      (TensorProduct.rid R M).toLinearMap ∘ₗ I.subtype.lTensor M := by
  apply TensorProduct.ext'
  intro m a
  rw [LinearMap.restrictScalars_comp, AlgebraTensorModule.restrictScalars_lTensor]
  simp only [LinearMap.comp_apply, LinearMap.lTensor_tmul, LinearMap.restrictScalars_apply,
    LinearEquiv.coe_toLinearMap, AlgebraTensorModule.rid_tmul, TensorProduct.rid_tmul]

end TensorProduct.AlgebraTensorModule

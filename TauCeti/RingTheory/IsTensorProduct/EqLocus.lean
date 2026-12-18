/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Flat.IsBaseChange
public import TauCeti.Algebra.Group.Idempotent
public import TauCeti.RingTheory.Adjoin.EqLocus
public import TauCeti.RingTheory.TensorProduct.IsBaseChange

import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Equalizers of ring homomorphisms under flat base change

Let `s = algebraMap A B` and `t : A →+* B` be two ring homomorphisms which agree on a ring of
coefficients `R`, `t ∘ (R → A) = s ∘ (R → A)`. Base change along a map `R → R'` replaces `A` by
`A' = R' ⊗[R] A` and `B` by `B' = A' ⊗[A] B`; these are expressed by `Algebra.IsPushout R R' A A'`
and `Algebra.IsPushout A A' B B'`, so that localizations are allowed as well as tensor products.
The results below take any `t' : A' →+* B'` which is `t` on `A` and `algebraMap A' B'` on `R'`.

If `R'` is flat over `R`, the equalizer commutes with base change: the equalizer
`{a' : s' a' = t' a'}` of `A'` is generated over `R'` by the image of the equalizer
`{a : s a = t a}` of `A` (`RingHom.eqLocus_eq_adjoin_of_isPushout`). In particular, if the
equalizer is the image of `R`, then the base-changed equalizer is the image of `R'`
(`RingHom.eqLocus_eq_range_of_isPushout`). The proof applies Mathlib's
`IsBaseChange.of_left_exact` to the exact sequence `0 → {s = t} → A → B`, `a ↦ s a - t a`.
Mathlib's `AlgHom.tensorEqualizerEquiv` is the same fact for literal tensor products
`R' ⊗[R] A → R' ⊗[R] B`.

For an affine equivalence relation `Spec B ⇉ Spec A` these equalizers are the rings of invariants,
and these results say that invariants commute with flat base change
(SGA 3, Exposé V, Théorème 4.1).

For a `K`-algebra endomorphism `φ` of `R` whose fixed elements come from `K` and a flat
`K`-algebra `S`, the elements of `S ⊗[K] R` fixed by `lTensor S φ = id ⊗ φ` are the tensors
`s ⊗ 1` (`AlgHom.lTensor_apply_eq_self_iff`). Consequently, when `K → R` is injective or `K` is a
field, the fixed idempotents of `lTensor S φ` are `0` or `1` when those of `S` are. For a finite
field `K` and the Frobenius `φ = FiniteField.frobeniusAlgHom K R`, the map `lTensor S φ` is the
partial Frobenius, and this is the step about Frobenius-invariant idempotents in the proof of
Drinfeld's lemma by V. Lafforgue (§8, proof of Lemme 8.11).

## Main results

* `RingHom.eqLocus_eq_adjoin_of_isPushout`: after flat base change, the equalizer is generated
  by the image of the equalizer.
* `RingHom.eqLocus_eq_range_of_isPushout`: flat base change of an equalizer that is the image of
  the coefficients is the image of the base-changed coefficients.
* `AlgHom.lTensor_apply_eq_self_iff`: if `S` is flat over `K` and every fixed element of a
  `K`-algebra endomorphism `φ` of `R` comes from `K`, the elements of `S ⊗[K] R` fixed by
  `Algebra.TensorProduct.lTensor S φ` are exactly the tensors `s ⊗ 1`.
* `AlgHom.eq_zero_or_eq_one_of_isIdempotentElem_of_lTensor_apply_eq_self_of_injective`: with
  the same hypotheses, if every idempotent of `S` is `0` or `1` and `K → R` is injective, then
  every idempotent of `S ⊗[K] R` fixed by `lTensor S φ` is `0` or `1`.
* `AlgHom.eq_zero_or_eq_one_of_isIdempotentElem_of_lTensor_apply_eq_self`: the
  fixed-idempotent criterion over a field, including when `R` is the zero ring.

## References

* M. Demazure and A. Grothendieck, *Schémas en groupes (SGA 3)*, Exposé V, §4.
* The Stacks Project, Chapter *Groupoid Schemes*, Section *Finite flat groupoids, affine case*.
* V. Lafforgue, *Chtoucas pour les groupes réductifs et paramétrisation de Langlands globale*,
  J. Amer. Math. Soc. 31 (2018), 719–891, §8, proof of Lemme 8.11: the fixed idempotents of the
  partial Frobenius in the proof of Drinfeld's lemma.
-/

public section

open Algebra

namespace RingHom

variable {R A B R' A' B' : Type*} [CommRing R] [CommRing A] [CommRing B] [CommRing R']
  [CommRing A'] [CommRing B'] [Algebra R A] [Algebra A B] [Algebra R R'] [Algebra R' A']
  [Algebra R A'] [Algebra A A'] [IsScalarTower R R' A'] [IsScalarTower R A A']
  [IsPushout R R' A A'] [Algebra A' B'] [Algebra B B'] [Algebra A B'] [IsScalarTower A A' B']
  [IsScalarTower A B B'] [IsPushout A A' B B']
  {t : A →+* B} {t' : A' →+* B'}

-- The R-linear map `a ↦ s a - t a` of the invariants sequence, after equipping `B` with its
-- `R`-algebra structure through `A`.
private noncomputable def diff
    (ht : t.comp (algebraMap R A) = (algebraMap A B).comp (algebraMap R A)) :
    letI : Algebra R B := ((algebraMap A B).comp (algebraMap R A)).toAlgebra
    A →ₗ[R] B :=
  letI : Algebra R B := ((algebraMap A B).comp (algebraMap R A)).toAlgebra
  { toFun a := algebraMap A B a - t a
    map_add' a b := by simp only [map_add]; abel
    map_smul' r a := by
      have hr := congr($ht r)
      simp only [RingHom.comp_apply] at hr
      simp only [Algebra.smul_def, map_mul, hr, RingHom.id_apply, RingHom.algebraMap_toAlgebra,
        RingHom.comp_apply, mul_sub] }

private theorem diff_apply
    (ht : t.comp (algebraMap R A) = (algebraMap A B).comp (algebraMap R A)) (a : A) :
    diff ht a = algebraMap A B a - t a :=
  rfl

/-- **Invariants commute with flat base change.** Let `Spec B ⇉ Spec A`, given by
`s = algebraMap A B` and `t`, agree on `R`, and let `A' = R' ⊗[R] A`, `B' = A' ⊗[A] B` and
`t' : A' →+* B'` be the base change along a flat map `R → R'`. Then the invariants
`{a' : s' a' = t' a'}` of `A'` form the `R'`-subalgebra generated by the image of the invariants
`{a : s a = t a}` of `A`. -/
theorem eqLocus_eq_adjoin_of_isPushout [Module.Flat R R']
    (ht : t.comp (algebraMap R A) = (algebraMap A B).comp (algebraMap R A))
    (ht₁ : t'.comp (algebraMap A A') = (algebraMap B B').comp t)
    (ht₂ : t'.comp (algebraMap R' A') = (algebraMap A' B').comp (algebraMap R' A')) :
    (algebraMap A' B').eqLocus t' =
      (adjoin R' (algebraMap A A' '' (algebraMap A B).eqLocus t)).toSubring := by
  -- equip `B` and `B'` with their algebra structures over `R` and `R'`
  let : Algebra R B := ((algebraMap A B).comp (algebraMap R A)).toAlgebra
  have : IsScalarTower R A B := .of_algebraMap_eq fun _ ↦ rfl
  let : Algebra R' B' := ((algebraMap A' B').comp (algebraMap R' A')).toAlgebra
  have : IsScalarTower R' A' B' := .of_algebraMap_eq fun _ ↦ rfl
  let : Algebra R B' := ((algebraMap A B').comp (algebraMap R A)).toAlgebra
  have : IsScalarTower R A B' := .of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower R B B' := .of_algebraMap_eq fun r ↦ IsScalarTower.algebraMap_apply A B B' _
  have : IsScalarTower R A' B' := .of_algebraMap_eq fun r ↦ by
    simp only [RingHom.algebraMap_toAlgebra, RingHom.comp_apply,
      IsScalarTower.algebraMap_apply R A A', ← IsScalarTower.algebraMap_apply A A' B']
  have : IsScalarTower R R' B' := .of_algebraMap_eq fun r ↦ by
    simp only [RingHom.algebraMap_toAlgebra, RingHom.comp_apply,
      ← IsScalarTower.algebraMap_apply R R' A', IsScalarTower.algebraMap_apply R A A',
      ← IsScalarTower.algebraMap_apply A A' B']
  -- `B'` is the base change of `B` along `R → R'`, by pasting the two pushout squares
  have : IsPushout R R' B B' :=
    have := IsPushout.symm (inferInstance : IsPushout R R' A A')
    ((IsPushout.comp_iff R A R' A').mpr (IsPushout.symm inferInstance)).symm
  have ht₁' (a : A) : t' (algebraMap A A' a) = algebraMap B B' (t a) := congr($ht₁ a)
  -- the invariants are the kernels of `a ↦ s a - t a` and `a' ↦ s' a' - t' a'`
  set g := diff ht
  set g' := diff ht₂
  have hg (x : A) : x ∈ (algebraMap A B).eqLocus t ↔ x ∈ LinearMap.ker g := by
    rw [mem_eqLocus, LinearMap.mem_ker, diff_apply, sub_eq_zero]
  have hg' (x : A') : x ∈ (algebraMap A' B').eqLocus t' ↔ x ∈ LinearMap.ker g' := by
    rw [mem_eqLocus, LinearMap.mem_ker, diff_apply, sub_eq_zero]
  -- base change carries the kernel of `g` to the kernel of `g'`, by flatness
  let h₁ : LinearMap.ker g →ₗ[R] LinearMap.ker g' :=
    { toFun x := ⟨algebraMap A A' x, by
        have hx : algebraMap A B x = t x := mem_eqLocus.mp ((hg x).mpr x.property)
        rw [LinearMap.mem_ker, diff_apply, ht₁', ← hx, ← IsScalarTower.algebraMap_apply,
          ← IsScalarTower.algebraMap_apply, sub_self]⟩
      map_add' x y := by ext; simp
      map_smul' r x := by ext; simp [Algebra.smul_def, IsScalarTower.algebraMap_apply R A A'] }
  have hbc : IsBaseChange R' h₁ := by
    refine IsBaseChange.of_left_exact R' h₁ (IsScalarTower.toAlgHom R A A').toLinearMap
      (IsScalarTower.toAlgHom R B B').toLinearMap (f := (LinearMap.ker g).subtype)
      (g := g) (f' := (LinearMap.ker g').subtype) (g' := g') rfl ?_ IsPushout.out IsPushout.out
      (LinearMap.exact_subtype_ker_map g) (Submodule.subtype_injective _)
      (LinearMap.exact_subtype_ker_map g') (Submodule.subtype_injective _)
    ext a
    simp [g, g', diff_apply, ht₁', ← IsScalarTower.algebraMap_apply]
  ext x
  rw [Subalgebra.mem_toSubring]
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · -- every element of the kernel of `g'` is an `R'`-combination of images of invariants
    have hx' : (⟨x, (hg' x).mp hx⟩ : LinearMap.ker g') ∈ Submodule.span R' (Set.range h₁) :=
      hbc.span_range_eq_top ▸ Submodule.mem_top
    have := Submodule.apply_mem_span_image_of_mem_span (LinearMap.ker g').subtype hx'
    exact adjoin_mono (by rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩; exact ⟨a, (hg a).mpr a.property, rfl⟩)
      (Algebra.span_le_adjoin R' _ this)
  · -- the images of the invariants of `A` and of `R'` are invariants of `A'`
    refine adjoin_image_eqLocus_subset (ψ := algebraMap B B') ?_ ht₁ ht₂.symm hx
    ext a
    simp only [RingHom.comp_apply, ← IsScalarTower.algebraMap_apply]

/-- **The ring of invariants commutes with flat base change.** If `R` is the ring of invariants
of `Spec B ⇉ Spec A`, that is, the invariants `{a : s a = t a}` are the image of `R`, then after
base change along a flat map `R → R'` the invariants of `A'` are the image of `R'`. -/
theorem eqLocus_eq_range_of_isPushout [Module.Flat R R']
    (hR : (algebraMap A B).eqLocus t = (algebraMap R A).range)
    (ht₁ : t'.comp (algebraMap A A') = (algebraMap B B').comp t)
    (ht₂ : t'.comp (algebraMap R' A') = (algebraMap A' B').comp (algebraMap R' A')) :
    (algebraMap A' B').eqLocus t' = (algebraMap R' A').range := by
  have hRt (r : R) : algebraMap R A r ∈ (algebraMap A B).eqLocus t := hR ▸ mem_range_self _ r
  have ht : t.comp (algebraMap R A) = (algebraMap A B).comp (algebraMap R A) :=
    RingHom.ext fun r ↦ (mem_eqLocus.mp (hRt r)).symm
  -- the image of the invariants lies in the image of `R'`
  have hbot : adjoin R' (algebraMap A A' '' (algebraMap A B).eqLocus t) = ⊥ := by
    refine eq_bot_iff.mpr (adjoin_le ?_)
    rintro _ ⟨_, ha, rfl⟩
    obtain ⟨r, rfl⟩ := mem_range.mp (hR ▸ ha : _ ∈ (algebraMap R A).range)
    rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply R R' A']
    exact Subalgebra.algebraMap_mem _ _
  ext x
  rw [eqLocus_eq_adjoin_of_isPushout ht ht₁ ht₂, Subalgebra.mem_toSubring, hbot, mem_bot,
    mem_range, Set.mem_range]

end RingHom

/-! ### Fixed points of `lTensor S φ` -/

open scoped TensorProduct

namespace AlgHom

attribute [local instance] Algebra.TensorProduct.rightAlgebra in
/-- If `S` is flat over `K` and every fixed element of `φ` comes from `K`, the elements fixed by
`Algebra.TensorProduct.lTensor S φ` are exactly the tensors `s ⊗ 1`. -/
theorem lTensor_apply_eq_self_iff {K S R : Type*} [CommRing K] [CommRing S] [CommRing R]
    [Algebra K S] [Algebra K R] [Module.Flat K S]
    (φ : R →ₐ[K] R) (hφ : ∀ r, φ r = r → r ∈ Set.range (algebraMap K R))
    (x : S ⊗[K] R) :
    Algebra.TensorProduct.lTensor (S := K) S φ x = x ↔ ∃ s : S, s ⊗ₜ[K] (1 : R) = x := by
  set f := Algebra.TensorProduct.lTensor (S := K) S φ with hf
  have hbase : (algebraMap R R).eqLocus φ.toRingHom = (algebraMap K R).range := by
    ext r
    rw [RingHom.mem_eqLocus, RingHom.mem_range, Algebra.algebraMap_self_apply,
      AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]
    constructor
    · intro hr
      exact hφ r hr.symm
    · rintro ⟨k, rfl⟩
      exact (φ.commutes k).symm
  -- Both compatibilities are Mathlib's composition lemmas for `map` and the two inclusions.
  have hright : f.toRingHom.comp (algebraMap R (S ⊗[K] R)) =
      (algebraMap R (S ⊗[K] R)).comp φ.toRingHom := by
    rw [Algebra.TensorProduct.algebraMap_eq_includeRight, AlgHom.toRingHom_eq_coe,
      AlgHom.toRingHom_eq_coe, ← AlgHom.comp_toRingHom, ← AlgHom.comp_toRingHom, hf,
      Algebra.TensorProduct.map_comp_includeRight]
  have hleft : f.toRingHom.comp (algebraMap S (S ⊗[K] R)) =
      (algebraMap (S ⊗[K] R) (S ⊗[K] R)).comp (algebraMap S (S ⊗[K] R)) := by
    rw [Algebra.TensorProduct.algebraMap_def, Algebra.algebraMap_self, Algebra.algebraMap_self,
      RingHom.comp_id, RingHom.id_comp, AlgHom.toRingHom_eq_coe, hf,
      Algebra.TensorProduct.map_comp_includeLeftRingHom,
      AlgHom.id_toRingHom, RingHom.comp_id]
  have hfixed := RingHom.eqLocus_eq_range_of_isPushout
    (R := K) (R' := S) (A := R) (B := R) (A' := S ⊗[K] R) (B' := S ⊗[K] R)
    hbase hright hleft
  have hrange : x ∈ (algebraMap S (S ⊗[K] R)).range ↔ ∃ s : S, s ⊗ₜ[K] (1 : R) = x := by
    simp only [RingHom.mem_range, Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self,
      RingHom.id_apply]
  rw [← hrange, ← hfixed]
  simp [RingHom.mem_eqLocus, eq_comm]

/-- If `S` is flat over `K`, every fixed element of `φ` comes from `K`, every idempotent of `S`
is `0` or `1`, and `K → R` is injective, then every idempotent fixed by
`Algebra.TensorProduct.lTensor S φ` is `0` or `1`. -/
theorem eq_zero_or_eq_one_of_isIdempotentElem_of_lTensor_apply_eq_self_of_injective
    {K S R : Type*} [CommRing K] [CommRing S] [CommRing R] [Algebra K S] [Algebra K R]
    [Module.Flat K S] (φ : R →ₐ[K] R) (hφ : ∀ r, φ r = r → r ∈ Set.range (algebraMap K R))
    (hS : ∀ e : S, IsIdempotentElem e → e = 0 ∨ e = 1) {e : S ⊗[K] R}
    (he : IsIdempotentElem e) (hfix : Algebra.TensorProduct.lTensor (S := K) S φ e = e)
    (hinj : Function.Injective (algebraMap K R)) : e = 0 ∨ e = 1 := by
  obtain ⟨s, rfl⟩ := (φ.lTensor_apply_eq_self_iff hφ e).mp hfix
  have hleft : Function.Injective
      (Algebra.TensorProduct.includeLeft : S →ₐ[K] S ⊗[K] R) :=
    Algebra.TensorProduct.includeLeft_injective (S := K) hinj
  have hs : IsIdempotentElem s := by
    rw [← IsIdempotentElem.map_iff hleft, Algebra.TensorProduct.includeLeft_apply]
    exact he
  rcases hS s hs with rfl | rfl
  · exact Or.inl (TensorProduct.zero_tmul _ _)
  · exact Or.inr Algebra.TensorProduct.one_def.symm

/-- If every fixed element of `φ` comes from the field `K` and every idempotent of `S` is
`0` or `1`, then every idempotent fixed by `Algebra.TensorProduct.lTensor S φ` is `0` or `1`. -/
theorem eq_zero_or_eq_one_of_isIdempotentElem_of_lTensor_apply_eq_self {K S R : Type*} [Field K]
    [CommRing S] [CommRing R] [Algebra K S] [Algebra K R]
    (φ : R →ₐ[K] R) (hφ : ∀ r, φ r = r → r ∈ Set.range (algebraMap K R))
    (hS : ∀ e : S, IsIdempotentElem e → e = 0 ∨ e = 1) {e : S ⊗[K] R}
    (he : IsIdempotentElem e) (hfix : Algebra.TensorProduct.lTensor (S := K) S φ e = e) :
    e = 0 ∨ e = 1 := by
  cases subsingleton_or_nontrivial R
  · exact Or.inl (Subsingleton.elim _ _)
  exact φ.eq_zero_or_eq_one_of_isIdempotentElem_of_lTensor_apply_eq_self_of_injective hφ hS he
    hfix (algebraMap K R).injective

end AlgHom

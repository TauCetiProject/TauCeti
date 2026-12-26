/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.Regular.RegularSequence
public import Mathlib.RingTheory.TensorProduct.Free
public import Mathlib.RingTheory.Valuation.ValuationRing
import Mathlib.Algebra.Module.LocalizedModule.Int
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.AdicCompletion.Functoriality
import Mathlib.RingTheory.Finiteness.Projective
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.Localization.Finiteness
import Mathlib.RingTheory.Flat.TorsionFree
import TauCeti.RingTheory.AdicCompletion.Finite
import TauCeti.RingTheory.AdicCompletion.Pi
import TauCeti.RingTheory.Regular.Pair
import TauCeti.RingTheory.Spectrum.Prime.FreeLocus
import TauCeti.RingTheory.Valuation.ValuationRing.ResidueRank

/-!
# Freeness of modules that are finite projective off the closed point

Let `A` be a domain that is adically complete for a principal ideal `(p)` with `A ⧸ (p) = V` a
valuation ring; the example is `A = W(V)` for a perfect valuation ring `V` of characteristic `p`,
such as `A_inf`. Let `x ∈ A` have nonzero image in `V`. This file proves that an `A`-module `M` is
finite free as soon as

* `A[1/p] ⊗ M` is finite projective over `A[1/p]`, and `A[1/x] ⊗ M` is finite over `A[1/x]`;
* `M` has no `p`-torsion, and `V ⊗ M = M ⧸ p M` is a torsion-free `V`-module.

The module `M` is not assumed finitely generated. The last condition is a saturation condition: it
holds for the intersection of the two charts of a vector bundle on `D(p) ∪ D(x) ⊆ Spec A`
(`TauCeti.isTorsionFree_tmul_of_isWeaklyRegular`), which is how the criterion is used to extend
vector bundles across the closed point of `Spec A_inf`. The argument also needs `W(k)`, for the
residue field `k` of `V`, in the abstract form of a principal ideal domain `B` in which `p ≠ 0` and
through which `A → k` factors.

The proof is that of Bhatt–Morrow–Scholze, Lemma 4.6. Let `d` be the rank of `M`.

* Since `A[1/x] ⊗ M` is finite, `M` has bounded denominators in a free module over `A[1/p]`: there
  are maps `M → Aⁿ → M` with composite `pᵏ` (`TauCeti.exists_comp_eq_pow_smul_id`). In particular
  `M` is `p`-adically separated.
* The image `N` of `B ⊗ M` in `Bⁿ` is then free of rank `d`, and `k ⊗ M` surjects onto `k ⊗ N`. So
  `dim_k (k ⊗ M) ≥ d` (`TauCeti.finrank_le_rank_baseChange_of_comp_eq_pow_smul_id`).
* Elements of `M` with linearly independent reductions in `V ⊗ M` are linearly independent, so
  `V ⊗ M` has rank at most `d` (`TauCeti.linearIndependent_of_one_tmul`). By the lattice criterion
  over `V` (`TauCeti.ValuationRing.nonempty_basis_of_rank_le_of_le_rank_baseChange`) it is free of
  rank `d`.
* A basis of `V ⊗ M` lifts to a basis of `M`, because `A` is `p`-adically complete and `M` is
  `p`-adically separated (`TauCeti.nonempty_basis_of_basis_tmul`).

No hypothesis on the rank of `V`, on completeness of `V`, or on its fraction field is needed.

## Main results

* `TauCeti.nonempty_basis_of_projective_away`: the freeness criterion.
* `TauCeti.isTorsionFree_tmul_of_isWeaklyRegular`: `V ⊗ M` is torsion-free if `p, x` is weakly
  `M`-regular and `A[1/x] ⊗ M` is flat.

## References

* B. Bhatt, M. Morrow, P. Scholze, *Integral `p`-adic Hodge theory*, Publ. Math. IHÉS 128 (2018),
  Lemma 4.6 ([arXiv:1602.03148](https://arxiv.org/abs/1602.03148)).
-/

public section

open IsLocalRing Module RingTheory.Sequence TensorProduct
open scoped Pointwise

namespace TauCeti

section Reduction

variable {A V M ι : Type*} [CommRing A] [CommRing V] [Algebra A V] [AddCommGroup M] [Module A M]
  {p : A}

/-- Let `V` be a quotient of `A` by an ideal contained in `(p)`, where `A` is `p`-adically separated,
and let `M` be an `A`-module without `p`-torsion. Elements of `M` whose reductions in `V ⊗ M` are
linearly independent over `V` are linearly independent over `A`. -/
theorem linearIndependent_of_one_tmul [IsHausdorff (Ideal.span {p}) A]
    (hker : RingHom.ker (algebraMap A V) ≤ Ideal.span {p}) (hM : IsSMulRegular M p) {m : ι → M}
    (hm : LinearIndependent V fun i ↦ (1 : V) ⊗ₜ[A] m i) : LinearIndependent A m := by
  refine linearIndependent_iff'.mpr fun s a ha i hi ↦ ?_
  have key (n : ℕ) : ∃ b : ι → A, (∀ i ∈ s, a i = p ^ n * b i) ∧ ∑ i ∈ s, b i • m i = 0 := by
    induction n with
    | zero => exact ⟨a, by simp, ha⟩
    | succ n ih =>
      obtain ⟨b, hab, hb⟩ := ih
      have hbV : ∑ i ∈ s, algebraMap A V (b i) • ((1 : V) ⊗ₜ[A] m i) = 0 := by
        simpa [tmul_sum] using congr((1 : V) ⊗ₜ[A] $hb)
      have hdvd (i : ι) : ∃ c, i ∈ s → b i = p * c := by
        by_cases hi : i ∈ s
        · obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp
            (hker (linearIndependent_iff'.mp hm s _ hbV i hi))
          exact ⟨c, fun _ ↦ hc⟩
        · exact ⟨0, fun h ↦ (hi h).elim⟩
      choose c hc using hdvd
      refine ⟨c, fun i hi ↦ by rw [hab i hi, hc i hi, pow_succ, mul_assoc], hM ?_⟩
      simp only [smul_zero, Finset.smul_sum, smul_smul]
      rw [← hb]
      exact Finset.sum_congr rfl fun i hi ↦ by rw [hc i hi]
  refine IsHausdorff.haus ‹_› (a i) fun n ↦ ?_
  obtain ⟨b, hab, -⟩ := key n
  rw [SModEq.zero, hab i hi, Ideal.span_singleton_pow, smul_eq_mul, Ideal.mul_top]
  exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)

/-- For a surjection `A → V` with kernel `I`, an element of `M` that vanishes in `V ⊗ M` lies in
`I M`. -/
theorem mem_ker_smul_top_of_one_tmul_eq_zero (hsurj : Function.Surjective (algebraMap A V)) {m : M}
    (hm : (1 : V) ⊗ₜ[A] m = 0) : m ∈ RingHom.ker (algebraMap A V) • (⊤ : Submodule A M) := by
  let e := Ideal.quotientKerAlgEquivOfSurjective (f := Algebra.ofId A V) hsurj
  have h := congr(e.symm.toLinearMap.rTensor M $hm)
  rw [LinearMap.rTensor_tmul, map_zero, AlgEquiv.toLinearMap_apply, map_one] at h
  rw [← LinearMap.ker_tensorProductMk]
  exact h

/-- **Lifting a basis modulo `p`.** Let `A` be `p`-adically complete with `A ⧸ (p) = V`, and let `M`
be a `p`-adically separated `A`-module without `p`-torsion. If `V ⊗ M` has a finite basis over `V`,
then `M` has a basis over `A` with the same index type. The module `M` is not assumed finitely
generated. -/
theorem nonempty_basis_of_basis_tmul [IsAdicComplete (Ideal.span {p}) A]
    (hsurj : Function.Surjective (algebraMap A V))
    (hker : RingHom.ker (algebraMap A V) = Ideal.span {p}) (hM : IsSMulRegular M p)
    [IsHausdorff (Ideal.span {p}) M] [Finite ι] (b : Basis ι V (V ⊗[A] M)) :
    Nonempty (Basis ι A M) := by
  have := Fintype.ofFinite ι
  choose m hm using fun i ↦ TensorProduct.mk_surjective A M V hsurj (b i)
  have hli : LinearIndependent A m := linearIndependent_of_one_tmul hker.le hM
    (by simpa only [← TensorProduct.mk_apply, hm] using b.linearIndependent)
  refine ⟨.mk hli ?_⟩
  rw [← Fintype.range_linearCombination, top_le_iff, LinearMap.range_eq_top]
  refine surjective_of_mkQ_comp_surjective (I := Ideal.span {p}) fun y ↦ ?_
  obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ y
  choose a ha using fun i ↦ hsurj (b.repr (1 ⊗ₜ y) i)
  refine ⟨a, (Submodule.Quotient.eq _).mpr ?_⟩
  refine hker ▸ mem_ker_smul_top_of_one_tmul_eq_zero hsurj ?_
  rw [tmul_sub, sub_eq_zero, ← TensorProduct.mk_apply, ← TensorProduct.mk_apply,
    Fintype.linearCombination_apply, map_sum]
  simp only [map_smul, hm]
  conv_rhs => rw [TensorProduct.mk_apply, ← b.sum_repr (1 ⊗ₜ y)]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [← ha, algebraMap_smul]

end Reduction

section Factor

variable {A M : Type*} [CommRing A] [AddCommGroup M] [Module A M] {p x : A}

/-- If `xᵏ y` lies in `A` for some `y ∈ A[1/p]`, where `p` is a prime not dividing `x`, then
`y ∈ A`. -/
private theorem mem_range_algebraMap_of_pow_smul [IsDomain A] {Ap : Type*} [CommRing Ap] [Algebra A Ap]
    [IsLocalization.Away p Ap] (hp : Prime p) (hx : ¬ p ∣ x) {k : ℕ} {y : Ap}
    (hy : x ^ k • y ∈ LinearMap.range (Algebra.linearMap A Ap)) :
    y ∈ LinearMap.range (Algebra.linearMap A Ap) := by
  obtain ⟨v, hv⟩ := hy
  obtain ⟨e, u, hu⟩ := IsLocalization.Away.surj p y
  have hinj : Function.Injective (algebraMap A Ap) := IsLocalization.injective Ap
    (powers_le_nonZeroDivisors_of_noZeroDivisors hp.ne_zero)
  have h : p ^ e * v = x ^ k * u := hinj <| by
    simp only [Algebra.linearMap_apply] at hv
    rw [map_mul, map_mul, hv, ← hu, Algebra.smul_def, map_pow]
    ring
  obtain ⟨w, rfl⟩ := hp.pow_dvd_of_dvd_mul_left e (fun h ↦ hx (hp.dvd_of_dvd_pow h)) ⟨v, h.symm⟩
  refine ⟨w, ((IsLocalization.Away.algebraMap_isUnit (S := Ap) p).pow e).mul_left_injective ?_⟩
  simp only [Algebra.linearMap_apply]
  rw [hu, map_mul, map_pow, mul_comm]

/-- If `A[1/x] ⊗ M` is finite over `A[1/x]`, some finitely generated submodule of `M` contains an
`x`-power multiple of each element of `M`. -/
private theorem exists_finset_pow_smul_mem_span (x : A) (Ax : Type*) [CommRing Ax] [Algebra A Ax]
    [IsLocalization.Away x Ax] [Module.Finite Ax (Ax ⊗[A] M)] :
    ∃ T : Finset M, ∀ m : M, ∃ k : ℕ, x ^ k • m ∈ Submodule.span A (T : Set M) := by
  classical
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := Ax) (M := Ax ⊗[A] M)
  let f := TensorProduct.mk A Ax M 1
  have : IsLocalizedModule (Submonoid.powers x) f :=
    (isLocalizedModule_iff_isBaseChange (Submonoid.powers x) Ax f).mpr
      (TensorProduct.isBaseChange A M Ax)
  refine ⟨IsLocalizedModule.finsetIntegerMultiple (Submonoid.powers x) f s, fun m ↦ ?_⟩
  obtain ⟨t, ht⟩ := multiple_mem_span_of_mem_localization_span (Submonoid.powers x) Ax
    (s : Set (Ax ⊗[A] M)) (f m) (hs ▸ Submodule.mem_top)
  rw [Submonoid.smul_def, ← map_smul] at ht
  obtain ⟨u, hu⟩ := IsLocalizedModule.smul_mem_finsetIntegerMultiple_span
    (Submonoid.powers x) f _ s ht
  obtain ⟨_, k, rfl⟩ := t
  obtain ⟨_, l, rfl⟩ := u
  exact ⟨l + k, by simpa [Submonoid.smul_def, pow_add, mul_smul] using hu⟩

/-- Bounded denominators: a linear map from `M` to a finite free `A[1/p]`-module has a `p`-power
multiple with values in the standard `A`-lattice, provided `A[1/x] ⊗ M` is finite over `A[1/x]`. -/
private theorem exists_pow_smul_mem_range [IsDomain A] (hp : Prime p) (hx : ¬ p ∣ x)
    (Ap : Type*) [CommRing Ap] [Algebra A Ap] [IsLocalization.Away p Ap]
    (Ax : Type*) [CommRing Ax] [Algebra A Ax] [IsLocalization.Away x Ax]
    [Module.Finite Ax (Ax ⊗[A] M)] {n : ℕ} (g : M →ₗ[A] Fin n → Ap) :
    ∃ a : ℕ, ∀ m : M,
      p ^ a • g m ∈ LinearMap.range ((Algebra.linearMap A Ap).compLeft (Fin n)) := by
  classical
  have hmem (y : Fin n → Ap) : y ∈ LinearMap.range ((Algebra.linearMap A Ap).compLeft (Fin n)) ↔
      ∀ l, y l ∈ LinearMap.range (Algebra.linearMap A Ap) := by
    simp only [LinearMap.mem_range, funext_iff, LinearMap.compLeft_apply, Function.comp_apply]
    exact (Classical.skolem (p := fun l a ↦ Algebra.linearMap A Ap a = y l)).symm
  obtain ⟨T, hT⟩ := exists_finset_pow_smul_mem_span (M := M) x Ax
  -- `p ^ a` is a common denominator of the coordinates of the `g t` for `t ∈ T`.
  obtain ⟨⟨_, a, rfl⟩, ha⟩ := IsLocalization.exist_integer_multiples_of_finset
    (Submonoid.powers p) ((T ×ˢ Finset.univ).image fun y : M × Fin n ↦ g y.1 y.2)
  refine ⟨a, fun m ↦ (hmem _).mpr fun l ↦ ?_⟩
  obtain ⟨k, hk⟩ := hT m
  refine mem_range_algebraMap_of_pow_smul hp hx (k := k) ?_
  have hspan : Submodule.span A (T : Set M) ≤
      (LinearMap.range (Algebra.linearMap A Ap)).comap (p ^ a • LinearMap.proj l ∘ₗ g) :=
    Submodule.span_le.mpr fun t ht ↦ ha _ <| Finset.mem_image.mpr
      ⟨(t, l), Finset.mem_product.mpr ⟨ht, Finset.mem_univ l⟩, rfl⟩
  simpa [smul_comm (x ^ k)] using hspan hk

/-- Let `p` be a prime of a domain `A` and `x ∈ A` not divisible by `p`. If `M` has no
`p`-torsion, `A[1/p] ⊗ M` is finite projective and `A[1/x] ⊗ M` is finite, then `M` is a direct
summand of a finite free module up to a power of `p`: there are maps `M → Aⁿ → M` with composite
`pᵏ`. The module `M` is not assumed finitely generated. -/
theorem exists_comp_eq_pow_smul_id [IsDomain A] (hp : Prime p) (hx : ¬ p ∣ x)
    (hM : IsSMulRegular M p)
    (Ap : Type*) [CommRing Ap] [Algebra A Ap] [IsLocalization.Away p Ap]
    [Module.Finite Ap (Ap ⊗[A] M)] [Module.Projective Ap (Ap ⊗[A] M)]
    (Ax : Type*) [CommRing Ax] [Algebra A Ax] [IsLocalization.Away x Ax]
    [Module.Finite Ax (Ax ⊗[A] M)] :
    ∃ (n k : ℕ) (j : M →ₗ[A] Fin n → A) (r : (Fin n → A) →ₗ[A] M),
      r ∘ₗ j = p ^ k • LinearMap.id := by
  classical
  obtain ⟨n, s, i, -, -, hsi⟩ := Module.Finite.exists_comp_eq_id_of_projective Ap (Ap ⊗[A] M)
  let c : (Fin n → A) →ₗ[A] Fin n → Ap := (Algebra.linearMap A Ap).compLeft (Fin n)
  let g : M →ₗ[A] Fin n → Ap := i.restrictScalars A ∘ₗ TensorProduct.mk A Ap M 1
  have hnz := powers_le_nonZeroDivisors_of_noZeroDivisors hp.ne_zero
  have hc : Function.Injective c := fun u v h ↦ funext fun l ↦
    IsLocalization.injective Ap hnz (congrFun h l)
  obtain ⟨a, ha⟩ := exists_pow_smul_mem_range (M := M) hp hx Ap Ax g
  -- `j` is `p ^ a • g`, which takes values in `Aⁿ`.
  let j : M →ₗ[A] Fin n → A := (LinearEquiv.ofInjective c hc).symm.toLinearMap ∘ₗ
    (p ^ a • g).codRestrict (LinearMap.range c) ha
  have hj (m : M) : c (j m) = p ^ a • g m := by
    simp [j]
  have : IsLocalizedModule (Submonoid.powers p) (TensorProduct.mk A Ap M 1) :=
    (isLocalizedModule_iff_isBaseChange (Submonoid.powers p) Ap _).mpr
      (TensorProduct.isBaseChange A M Ap)
  obtain ⟨⟨_, b, rfl⟩, hb⟩ := IsLocalizedModule.exist_integer_multiples_of_finset
    (Submonoid.powers p) (TensorProduct.mk A Ap M 1)
    (Finset.univ.image fun l : Fin n ↦ s (Pi.single l 1))
  choose m hm using fun l : Fin n ↦ hb _ (Finset.mem_image_of_mem _ (Finset.mem_univ l))
  let r : (Fin n → A) →ₗ[A] M := Fintype.linearCombination A m
  have hr (v : Fin n → A) : (1 : Ap) ⊗ₜ[A] r v = p ^ b • s (c v) := by
    have hv : c v = ∑ l, v l • Pi.single l (1 : Ap) := by
      ext l
      simp [c, Pi.single_apply, Algebra.smul_def]
    rw [hv, map_sum, Finset.smul_sum, Fintype.linearCombination_apply, tmul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [tmul_smul, LinearMap.map_smul_of_tower, smul_comm]
    exact congr(v l • $(hm l))
  refine ⟨n, a + b, j, r, LinearMap.ext fun y ↦ ?_⟩
  have hinj : Function.Injective (TensorProduct.mk A Ap M 1) := fun y z h ↦ by
    obtain ⟨⟨_, e, rfl⟩, he⟩ := (IsLocalizedModule.eq_iff_exists (Submonoid.powers p) _).mp h
    exact hM.pow e he
  refine hinj ?_
  have hsg : s (g y) = 1 ⊗ₜ y := LinearMap.congr_fun hsi _
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply, map_smul,
    TensorProduct.mk_apply]
  rw [hr, hj, LinearMap.map_smul_of_tower, hsg, smul_smul, pow_add, mul_comm]

end Factor

section Rank

variable {A M : Type*} [CommRing A] [IsDomain A] [AddCommGroup M] [Module A M] {p : A}

/-- If `A[1/p] ⊗ M` is finite projective over a domain `A`, the dimension of `L ⊗ M` is the rank of
`M` for every field `L` over `A` in which `p ≠ 0`. -/
theorem finrank_baseChange_eq_finrank_of_projective_away (Ap : Type*) [CommRing Ap] [Algebra A Ap]
    [IsLocalization.Away p Ap] [Module.Finite Ap (Ap ⊗[A] M)] [Module.Projective Ap (Ap ⊗[A] M)]
    (L : Type*) [Field L] [Algebra A L] (hL : algebraMap A L p ≠ 0) :
    finrank L (L ⊗[A] M) = finrank A M := by
  have hp : p ≠ 0 := fun h ↦ hL (by rw [h, map_zero])
  have hnz := powers_le_nonZeroDivisors_of_noZeroDivisors hp
  have : IsDomain Ap := IsLocalization.isDomain_of_le_nonZeroDivisors _ hnz
  let : Algebra Ap L := (IsLocalization.Away.lift (S := Ap) p hL.isUnit).toAlgebra
  have : IsScalarTower A Ap L := .of_algebraMap_eq fun a ↦
    (IsLocalization.Away.lift_eq (S := Ap) p hL.isUnit a).symm
  have : IsLocalizedModule (Submonoid.powers p) (TensorProduct.mk A Ap M 1) :=
    (isLocalizedModule_iff_isBaseChange (Submonoid.powers p) Ap _).mpr
      (TensorProduct.isBaseChange A M Ap)
  rw [← (AlgebraTensorModule.cancelBaseChange A Ap L L M).finrank_eq,
    TauCeti.Module.finrank_tensorProduct_eq_of_rankAtStalk_eq (n := finrank Ap (Ap ⊗[A] M))
      (funext fun q ↦ by simp),
    IsLocalization.finrank_eq Ap (Submonoid.powers p) hnz,
    IsLocalizedModule.finrank_eq (Submonoid.powers p) (TensorProduct.mk A Ap M 1) hnz]

/-- **Rank goes up under specialization.** Let `A[1/p] ⊗ M` be finite projective and let `M` be a
direct summand of a finite free module up to a power of `p`. Let `κ` be a field over `A` such that
`A → κ` factors through a principal ideal domain `B` in which `p ≠ 0`. Then the dimension of `κ ⊗ M`
is at least the rank of `M`. No finiteness of `M` is assumed, and `p` may vanish in `κ`. -/
theorem finrank_le_rank_baseChange_of_comp_eq_pow_smul_id (Ap : Type*) [CommRing Ap] [Algebra A Ap]
    [IsLocalization.Away p Ap] [Module.Finite Ap (Ap ⊗[A] M)] [Module.Projective Ap (Ap ⊗[A] M)]
    {n k : ℕ} {j : M →ₗ[A] Fin n → A} {r : (Fin n → A) →ₗ[A] M}
    (hrj : r ∘ₗ j = p ^ k • LinearMap.id)
    (B : Type*) [CommRing B] [IsDomain B] [IsPrincipalIdealRing B] [Algebra A B]
    (hB : algebraMap A B p ≠ 0)
    (κ : Type*) [Field κ] [Algebra A κ] [Algebra B κ] [IsScalarTower A B κ] :
    (finrank A M : Cardinal) ≤ Module.rank κ (κ ⊗[A] M) := by
  let L := FractionRing B
  have hL : algebraMap A L p ≠ 0 := by
    rw [IsScalarTower.algebraMap_apply A B L]
    exact (map_ne_zero_iff _ (IsFractionRing.injective B L)).mpr hB
  -- `N` is the image of `B ⊗ M` in `B ⊗ Aⁿ`, a finite free `B`-module.
  let N := LinearMap.range (j.baseChange B)
  obtain ⟨_, ⟨b⟩⟩ := Submodule.nonempty_basis_of_pid
    (Module.Free.chooseBasis B (B ⊗[A] (Fin n → A))) N
  have : Module.Free B N := .of_basis b
  have : Module.Finite B N := .of_basis b
  -- Over `L` the module `N` has dimension at least `finrank A M`.
  have h₁ : finrank A M ≤ finrank B N := by
    rw [← finrank_baseChange_eq_finrank_of_projective_away Ap L hL,
      ← (AlgebraTensorModule.cancelBaseChange A B L L M).finrank_eq,
      ← Module.finrank_baseChange (R := L) (M' := N)]
    refine LinearMap.finrank_le_finrank_of_surjective
      (f := (r.baseChange B ∘ₗ N.subtype).baseChange L) fun y ↦ ?_
    have hcomp : (r.baseChange B ∘ₗ N.subtype) ∘ₗ (j.baseChange B).rangeRestrict =
        algebraMap A B (p ^ k) • LinearMap.id := by
      ext m
      have h := congr((1 : B) ⊗ₜ[A] $(LinearMap.congr_fun hrj m))
      rw [LinearMap.smul_apply, tmul_smul, ← algebraMap_smul B (p ^ k)] at h
      simpa using h
    have hcomp' := congr($(congrArg (LinearMap.baseChange L) hcomp)
      ((algebraMap A L p ^ k)⁻¹ • y))
    rw [LinearMap.baseChange_comp, LinearMap.comp_apply] at hcomp'
    refine ⟨_, hcomp'.trans ?_⟩
    rw [LinearMap.baseChange_smul, LinearMap.baseChange_id, LinearMap.smul_apply,
      LinearMap.id_apply, ← algebraMap_smul L (algebraMap A B (p ^ k)), smul_smul,
      ← IsScalarTower.algebraMap_apply, map_pow, mul_inv_cancel₀ (pow_ne_zero k hL), one_smul]
  -- Over `κ` the module `N` is a quotient of `κ ⊗ M`.
  have h₂ := LinearMap.lift_rank_le_of_surjective ((j.baseChange B).rangeRestrict.baseChange κ ∘ₗ
      (AlgebraTensorModule.cancelBaseChange A B κ κ M).symm.toLinearMap)
    ((LinearMap.lTensor_surjective κ (j.baseChange B).surjective_rangeRestrict).comp
      (LinearEquiv.surjective _))
  rw [← Module.finrank_eq_rank, Module.finrank_baseChange, Cardinal.lift_natCast,
    Cardinal.natCast_le_lift_iff] at h₂
  exact (Nat.cast_le.mpr h₁).trans h₂

end Rank

section Main

variable {A V M : Type*} [CommRing A] [IsDomain A] [CommRing V] [IsDomain V] [ValuationRing V]
  [Algebra A V] [AddCommGroup M] [Module A M] {p x : A} [IsAdicComplete (Ideal.span {p}) A]

/-- **Freeness criterion** (Bhatt–Morrow–Scholze, proof of Lemma 4.6). Let `A` be a `p`-adically
complete domain with `A ⧸ (p) = V` a valuation ring, such that the map from `A` to the residue field
of `V` factors through a principal ideal domain `B` in which `p ≠ 0`. Let `x ∈ A` have nonzero image
in `V`. Let `M` be an `A`-module without `p`-torsion such that `V ⊗ M` is torsion-free over `V`,
`A[1/p] ⊗ M` is finite projective over `A[1/p]` and `A[1/x] ⊗ M` is finite over `A[1/x]`. Then `M`
is finite free over `A`. The module `M` is not assumed finitely generated. -/
theorem nonempty_basis_of_projective_away (hsurj : Function.Surjective (algebraMap A V))
    (hker : RingHom.ker (algebraMap A V) = Ideal.span {p}) (hx : algebraMap A V x ≠ 0)
    (B : Type*) [CommRing B] [IsDomain B] [IsPrincipalIdealRing B] [Algebra A B]
    [Algebra B (ResidueField V)] [IsScalarTower A B (ResidueField V)] (hB : algebraMap A B p ≠ 0)
    (Ap : Type*) [CommRing Ap] [Algebra A Ap] [IsLocalization.Away p Ap]
    [Module.Finite Ap (Ap ⊗[A] M)] [Module.Projective Ap (Ap ⊗[A] M)]
    (Ax : Type*) [CommRing Ax] [Algebra A Ax] [IsLocalization.Away x Ax]
    [Module.Finite Ax (Ax ⊗[A] M)]
    (hM : IsSMulRegular M p) [Module.IsTorsionFree V (V ⊗[A] M)] :
    Nonempty (Basis (Fin (finrank A M)) A M) := by
  have hp0 : p ≠ 0 := fun h ↦ hB (by rw [h, map_zero])
  have hp : Prime p := (Ideal.span_singleton_prime hp0).mp (hker ▸ RingHom.ker_isPrime _)
  have hpx : ¬ p ∣ x := fun h ↦ hx <| RingHom.mem_ker.mp <|
    hker ▸ Ideal.mem_span_singleton.mpr h
  obtain ⟨n, k, j, r, hrj⟩ := exists_comp_eq_pow_smul_id hp hpx hM Ap Ax
  have hj : Function.Injective j := fun y z h ↦ hM.pow k <| by
    simpa [h] using (LinearMap.congr_fun hrj y).symm.trans
      ((congrArg r h).trans (LinearMap.congr_fun hrj z))
  have : IsHausdorff (Ideal.span {p}) M := .of_injective _ j hj
  have hfin : Module.rank A M = finrank A M := by
    have h := LinearMap.lift_rank_le_of_injective j hj
    rw [rank_fin_fun, Cardinal.lift_natCast, Cardinal.lift_le_natCast_iff] at h
    exact (Cardinal.cast_toNat_of_lt_aleph0 (h.trans_lt (Cardinal.natCast_lt_aleph0))).symm
  -- The reduction `V ⊗ M` has rank at most `finrank A M`, by lifting independent families.
  have hrank : Module.rank V (V ⊗[A] M) ≤ finrank A M := by
    refine rank_le fun s hs ↦ ?_
    choose m hm using TensorProduct.mk_surjective A M V hsurj
    have hli : LinearIndependent A fun i : s ↦ m i :=
      linearIndependent_of_one_tmul hker.le hM
        (by simpa only [← TensorProduct.mk_apply, hm] using hs)
    simpa [hfin] using hli.cardinal_lift_le_rank
  -- Its residue dimension is at least `finrank A M`, by specialization to `B`.
  have hres : (finrank A M : Cardinal) ≤
      Module.rank (ResidueField V) (ResidueField V ⊗[V] (V ⊗[A] M)) := by
    rw [(AlgebraTensorModule.cancelBaseChange A V (ResidueField V) (ResidueField V) M).rank_eq]
    exact finrank_le_rank_baseChange_of_comp_eq_pow_smul_id Ap hrj B hB (ResidueField V)
  obtain ⟨b⟩ := ValuationRing.nonempty_basis_of_rank_le_of_le_rank_baseChange hrank hres
  exact nonempty_basis_of_basis_tmul hsurj hker hM b

omit [IsDomain A] [IsDomain V] [ValuationRing V] [IsAdicComplete (Ideal.span {p}) A] in
/-- Let `V = A ⧸ (p)` and `x ∈ A`. If `p, x` is a weakly regular sequence on `M` and `A[1/x] ⊗ M` is
flat over `A[1/x]`, then `V ⊗ M` is torsion-free over `V`. -/
theorem isTorsionFree_tmul_of_isWeaklyRegular (hsurj : Function.Surjective (algebraMap A V))
    (hker : RingHom.ker (algebraMap A V) = Ideal.span {p})
    (Ax : Type*) [CommRing Ax] [Algebra A Ax] [IsLocalization.Away x Ax]
    [Module.Flat Ax (Ax ⊗[A] M)] (hM : IsWeaklyRegular M [p, x]) :
    Module.IsTorsionFree V (V ⊗[A] M) := by
  have : Module.Flat A Ax := IsLocalization.flat Ax (Submonoid.powers x)
  have : Module.Flat A (Ax ⊗[A] M) := .trans A Ax _
  let f := TensorProduct.mk A Ax M 1
  have : IsLocalizedModule (Submonoid.powers x) f :=
    (isLocalizedModule_iff_isBaseChange (Submonoid.powers x) Ax f).mpr
      (TensorProduct.isBaseChange A M Ax)
  -- `V ⊗ M` embeds in its localization away from `x`, which is flat over `V`.
  have hf : Function.Injective (f.baseChange V) := by
    refine (injective_iff_map_eq_zero _).mpr fun t ht ↦ ?_
    obtain ⟨m, rfl⟩ := TensorProduct.mk_surjective A M V hsurj t
    have hpm := mem_ker_smul_top_of_one_tmul_eq_zero hsurj ht
    rw [hker, Submodule.ideal_span_singleton_smul] at hpm
    obtain ⟨n, -, hn⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hpm
    -- Clear the denominator of `n`, and use that powers of `x` are regular modulo `p`.
    obtain ⟨⟨m', _, k, rfl⟩, hk⟩ := IsLocalizedModule.surj (Submonoid.powers x) f n
    obtain ⟨⟨_, l, rfl⟩, hl⟩ := (IsLocalizedModule.eq_iff_exists (Submonoid.powers x) f).mp
      (show f (p • m') = f (x ^ k • m) by
        rw [map_smul, map_smul, ← hn, ← hk, Submonoid.smul_def, smul_comm])
    have hmem := isSMulRegular_quotSMulTop_iff.mp (hM.isSMulRegular_quotSMulTop_pow 1 (l + k)) m
      (x ^ l • m') (by simpa [Submonoid.smul_def, pow_add, mul_smul, smul_comm p] using hl)
    obtain ⟨c, -, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hmem
    rw [pow_one, map_smul, ← algebraMap_smul V p, RingHom.mem_ker.mp (hker ▸
      Ideal.mem_span_singleton_self p), zero_smul]
  exact hf.moduleIsTorsionFree _ fun a b ↦ map_smul _ a b

end Main

end TauCeti

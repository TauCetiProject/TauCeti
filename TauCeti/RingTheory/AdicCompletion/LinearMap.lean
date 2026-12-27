/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AdicCompletion.Functoriality
public import Mathlib.RingTheory.Artinian.Module
public import Mathlib.RingTheory.Regular.IsSMulRegular
import TauCeti.Algebra.Category.ModuleCat.Tower.MittagLeffler.Basic
import TauCeti.RingTheory.Artinian.LinearMap
import TauCeti.RingTheory.Regular.LinearMap.Divisibility

/-!
# Linear maps into an adic completion

Let `I` be an ideal of a commutative ring `R` and `M`, `N` two `R`-modules. An element of the
`I`-adic completion of `Hom(M, N)` can be evaluated at the elements of `M`, which gives a map
`AdicCompletion I (M →ₗ[R] N) → (M →ₗ[R] AdicCompletion I N)`
(`AdicCompletion.homToHomAdicCompletion`), linear over `AdicCompletion I R`. It need not be
bijective, even for a finitely generated module `M`, because the submodule `Iⁿ • Hom(M, N)` may be
smaller than the module of maps with values in `Iⁿ • N`, and because a map `M → N ⧸ Iⁿ • N` need not
lift to `N`.

For a principal ideal `I = (r)` and `r` regular on `N` the first problem disappears, and the
comparison map is injective. In particular `Hom(M, N)` is `I`-adically complete if `N` is
(`IsSMulRegular.isAdicComplete_linearMap`). The comparison map is surjective as soon as, for every
`n`, the maps `M → N ⧸ Iⁿ • N` which lift to `N ⧸ Iᵏ • N`, for a suitable `k ≥ n`, all lift to `N`
(`IsSMulRegular.bijective_homToHomAdicCompletion`). This lifting property holds when `M` is
finitely generated, `N` is `I`-adically complete and the quotients `N ⧸ Iⁿ • N` are Artinian
(`IsAdicComplete.exists_forall_exists_mkQ_comp_eq`): the modules `Hom(M, N ⧸ Iⁿ • N)` are then
Artinian, so they form a Mittag-Leffler tower, with inverse limit `Hom(M, N)`.

## Main definitions

* `AdicCompletion.homToHomAdicCompletion I M N`: evaluation of completed linear maps.

## Main results

* `IsSMulRegular.injective_homToHomAdicCompletion`,
  `IsSMulRegular.bijective_homToHomAdicCompletion`: injectivity for a regular element, and
  bijectivity under the lifting property.
* `IsSMulRegular.isAdicComplete_linearMap`: `Hom(M, N)` is `(r)`-adically complete if `N` is, for
  `r` regular on `N`.
* `IsAdicComplete.exists_forall_exists_mkQ_comp_eq`: the lifting property for complete modules
  with Artinian reductions.

## References

* The Stacks Project, Section 10.86, Mittag-Leffler systems, Tag 0594.
-/

public section

open Submodule

open scoped Pointwise

variable {R : Type*} [CommRing R]

namespace AdicCompletion

variable (I : Ideal R) (M N : Type*) [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- The map `AdicCompletion I (M →ₗ[R] N) → (M →ₗ[R] AdicCompletion I N)` evaluating an element of
the completion of `Hom(M, N)` at the elements of `M`. It is linear over `AdicCompletion I R`, and it
sends the image of `f : M →ₗ[R] N` to `m ↦ f m` (`AdicCompletion.homToHomAdicCompletion_of`). -/
noncomputable def homToHomAdicCompletion :
    AdicCompletion I (M →ₗ[R] N) →ₗ[AdicCompletion I R] M →ₗ[R] AdicCompletion I N where
  __ := LinearMap.flip <|
    (LinearMap.restrictScalarsₗ R (AdicCompletion I R) (AdicCompletion I (M →ₗ[R] N))
      (AdicCompletion I N) R) ∘ₗ map I ∘ₗ LinearMap.applyₗ
  map_smul' a x := LinearMap.ext fun m ↦ map_smul (map I (LinearMap.applyₗ m)) a x

variable {M N}

/-- The comparison map evaluates at `m` through the completion of the evaluation map
`Hom(M, N) → N` at `m`. -/
theorem homToHomAdicCompletion_apply (x : AdicCompletion I (M →ₗ[R] N)) (m : M) :
    homToHomAdicCompletion I M N x m = map I (LinearMap.applyₗ m) x :=
  (rfl)

/-- The comparison map sends a linear map `f` to `m ↦ f m`. -/
@[simp]
theorem homToHomAdicCompletion_of (f : M →ₗ[R] N) :
    homToHomAdicCompletion I M N (of I (M →ₗ[R] N) f) = of I N ∘ₗ f :=
  LinearMap.ext fun m ↦ by
    rw [homToHomAdicCompletion_apply, map_of, LinearMap.comp_apply, LinearMap.applyₗ_apply_apply]

/-- The components of the comparison map: if `f` represents `x` modulo `Iⁿ`, then `f m` represents
the value at `m` of the map attached to `x`. -/
theorem homToHomAdicCompletion_apply_val {x : AdicCompletion I (M →ₗ[R] N)} {n : ℕ}
    {f : M →ₗ[R] N} (h : x.val n = Submodule.Quotient.mk f) (m : M) :
    (homToHomAdicCompletion I M N x m).val n = Submodule.Quotient.mk (f m) := by
  rw [homToHomAdicCompletion_apply, map_val_apply, h, LinearMap.reduceModIdeal_apply,
    LinearMap.applyₗ_apply_apply]

/-- The comparison map is natural in the target. -/
theorem homToHomAdicCompletion_map_compRight {N' : Type*} [AddCommGroup N'] [Module R N']
    (g : N →ₗ[R] N') (x : AdicCompletion I (M →ₗ[R] N)) :
    homToHomAdicCompletion I M N' (map I (LinearMap.compRight R g) x) =
      (map I g).restrictScalars R ∘ₗ homToHomAdicCompletion I M N x := by
  refine LinearMap.ext fun m ↦ ?_
  rw [LinearMap.comp_apply, LinearMap.restrictScalars_apply, homToHomAdicCompletion_apply,
    homToHomAdicCompletion_apply, map_comp_apply, map_comp_apply]
  congr 2

/-- The comparison map is natural in the source. -/
theorem homToHomAdicCompletion_map_lcomp {M' : Type*} [AddCommGroup M'] [Module R M']
    (g : M' →ₗ[R] M) (x : AdicCompletion I (M →ₗ[R] N)) :
    homToHomAdicCompletion I M' N (map I (LinearMap.lcomp R N g) x) =
      homToHomAdicCompletion I M N x ∘ₗ g := by
  refine LinearMap.ext fun m ↦ ?_
  rw [LinearMap.comp_apply, homToHomAdicCompletion_apply, homToHomAdicCompletion_apply,
    map_comp_apply]
  congr 2

end AdicCompletion

namespace IsSMulRegular

open AdicCompletion

variable {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] {r : R}

/-- `IsSMulRegular.linearMap_mem_smul_top_iff` for the powers of the ideal `(r)`. -/
private theorem mem_span_singleton_pow_smul_top_iff (hN : IsSMulRegular N r) {n : ℕ}
    {f : M →ₗ[R] N} : f ∈ (Ideal.span {r} ^ n • ⊤ : Submodule R (M →ₗ[R] N)) ↔
      ∀ m, f m ∈ (Ideal.span {r} ^ n • ⊤ : Submodule R N) := by
  simp only [Ideal.span_singleton_pow, ideal_span_singleton_smul,
    (hN.pow n).linearMap_mem_smul_top_iff]

/-- **Completed linear maps are determined by their values** when the ideal is generated by an
element regular on the target. -/
theorem injective_homToHomAdicCompletion (hN : IsSMulRegular N r) :
    Function.Injective (homToHomAdicCompletion (Ideal.span {r}) M N) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx ↦ AdicCompletion.ext fun n ↦ ?_
  obtain ⟨f, hf⟩ := Submodule.Quotient.mk_surjective _ (x.val n)
  rw [← hf, val_zero_apply, Submodule.Quotient.mk_eq_zero]
  refine hN.mem_span_singleton_pow_smul_top_iff.2 fun m ↦ ?_
  rw [← Submodule.Quotient.mk_eq_zero, ← homToHomAdicCompletion_apply_val _ hf.symm, hx,
    LinearMap.zero_apply, val_zero_apply]

variable (M) in
/-- **Linear maps into a complete module form a complete module**, along an element `r` regular on
the target. No finiteness hypothesis on `M` is needed. -/
theorem isAdicComplete_linearMap (hN : IsSMulRegular N r) [IsAdicComplete (Ideal.span {r}) N] :
    IsAdicComplete (Ideal.span {r}) (M →ₗ[R] N) := by
  -- The map to the completion followed by the comparison map is composition with `N ≃ N̂`.
  have hcomp : homToHomAdicCompletion (Ideal.span {r}) M N ∘ of (Ideal.span {r}) (M →ₗ[R] N) =
      (ofLinearEquiv (Ideal.span {r}) N).congrRight (M := M) :=
    funext fun f ↦ LinearMap.ext fun m ↦ by simp
  exact of_bijective_iff.1 (.of_comp_left
    (hcomp ▸ LinearEquiv.bijective _) hN.injective_homToHomAdicCompletion)

/-- **Completion commutes with `Hom(M, -)`** along an element `r` regular on `N`, under the
following lifting property: for every `n` there is `k ≥ n` such that for each linear map
`φ : M → N ⧸ rᵏ N`, the reduction of `φ` modulo `rⁿ` lifts to a linear map `M → N`. -/
theorem bijective_homToHomAdicCompletion (hN : IsSMulRegular N r)
    (hlift : ∀ n, ∃ k, ∃ h : n ≤ k, ∀ φ : M →ₗ[R] N ⧸ (Ideal.span {r} ^ k • ⊤ : Submodule R N),
      ∃ ψ : M →ₗ[R] N, mkQ _ ∘ₗ ψ = factorPow (Ideal.span {r}) N h ∘ₗ φ) :
    Function.Bijective (homToHomAdicCompletion (Ideal.span {r}) M N) := by
  refine ⟨hN.injective_homToHomAdicCompletion, fun Φ ↦ ?_⟩
  choose k hk hlift using hlift
  choose ψ hψ using fun n ↦ hlift n (eval _ N (k n) ∘ₗ Φ)
  have hψ' (n : ℕ) (m : M) : Submodule.Quotient.mk (ψ n m) = (Φ m).val n :=
    (LinearMap.congr_fun (hψ n) m).trans (transitionMap_comp_eval_apply _ _ (hk n) (Φ m))
  refine ⟨mk _ _ (AdicCauchySequence.mk _ _ ψ fun n ↦ ?_), LinearMap.ext fun m ↦ ?_⟩
  · -- `ψₙ` and `ψₙ₊₁` agree modulo `rⁿ`, since both are lifts of `Φ`.
    refine SModEq.sub_mem.2 (hN.mem_span_singleton_pow_smul_top_iff.2 fun m ↦ ?_)
    rw [LinearMap.sub_apply, ← Submodule.Quotient.eq, hψ',
      ← transitionMap_comp_eval_apply _ _ n.le_succ, ← hψ' (n + 1)]
    rfl
  · exact AdicCompletion.ext fun n ↦
      (homToHomAdicCompletion_apply_val _ (f := ψ n) rfl m).trans (hψ' n m)

end IsSMulRegular

namespace IsAdicComplete

open CategoryTheory Opposite TauCeti

variable (I : Ideal R) (M : Type*) {N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N]

/-- The tower of modules `Hom(M, N ⧸ Iⁿ N)`. -/
private noncomputable def homTower (N : Type*) [AddCommGroup N] [Module R N] : ModuleTower R where
  obj n := ModuleCat.of R (M →ₗ[R] N ⧸ (I ^ n.unop • ⊤ : Submodule R N))
  map f := ModuleCat.ofHom (LinearMap.compRight R (factorPow I N (leOfHom f.unop)))
  map_id _ := by
    ext φ m
    simp
  map_comp f g := by
    ext φ m
    simp

private theorem homTower_transitionOfLE {n k : ℕ} (h : n ≤ k)
    (φ : M →ₗ[R] N ⧸ (I ^ k • ⊤ : Submodule R N)) :
    (homTower I M N).transitionOfLE h φ = factorPow I N h ∘ₗ φ := by
  rw [ModuleTower.transitionOfLE_def]
  rfl

/-- **Lifting linear maps into a complete module with Artinian reductions.** Let `M` be finitely
generated and `N` an `I`-adically complete module whose reductions `N ⧸ Iⁿ N` are Artinian. For
every `n` there is `k ≥ n` such that each linear map `φ : M → N ⧸ Iᵏ N` agrees modulo `Iⁿ` with
a linear map `M → N`. -/
theorem exists_forall_exists_mkQ_comp_eq [Module.Finite R M] [IsAdicComplete I N]
    [∀ n, IsArtinian R (N ⧸ (I ^ n • ⊤ : Submodule R N))] (n : ℕ) :
    ∃ k, ∃ h : n ≤ k, ∀ φ : M →ₗ[R] N ⧸ (I ^ k • ⊤ : Submodule R N),
      ∃ ψ : M →ₗ[R] N, mkQ _ ∘ₗ ψ = factorPow I N h ∘ₗ φ := by
  let F := homTower I M N
  have (n : ℕ) : IsArtinian R (F.obj (op n)) :=
    isArtinian_linearMap_of_finite (R := R) (S := R) (E := N ⧸ (I ^ n • ⊤ : Submodule R N)) M
  have hF : F.IsMittagLeffler := F.isMittagLeffler_of_isArtinian
  obtain ⟨k, hnk, hk⟩ := F.isMittagLeffler_iff_ranges.1 hF n
  refine ⟨k, hnk, fun φ ↦ ?_⟩
  -- The reduction of `φ` lies in the image of every stage, so it lifts to the limit of the tower.
  obtain ⟨y, hy⟩ := F.exists_limπ_eq_of_forall_mem_range hF (F.transitionOfLE hnk φ)
    fun j hnj ↦ by
      refine F.range_transitionOfLE_le hnj (le_max_left j k) ?_
      rw [hk (max j k) (le_max_right j k)]
      exact ⟨φ, rfl⟩
  -- A point of the limit is a compatible family of maps `M → N ⧸ Iʲ N`, hence a map `M → N`.
  let f (j : ℕ) : M →ₗ[R] N ⧸ (I ^ j • ⊤ : Submodule R N) := (y : F.Product) j
  have hf {i j : ℕ} (hij : i ≤ j) : factorPow I N hij ∘ₗ f j = f i :=
    (homTower_transitionOfLE I M hij _).symm.trans (F.transitionOfLE_coe_lim y hij)
  refine ⟨lift I f hf, (mkQ_comp_lift I hf n).trans ?_⟩
  exact ((F.limπ_apply n y).symm.trans hy).trans (homTower_transitionOfLE I M hnk φ)

end IsAdicComplete

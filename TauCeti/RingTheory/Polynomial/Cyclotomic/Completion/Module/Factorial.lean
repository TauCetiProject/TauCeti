/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.Cofinal
public import TauCeti.RingTheory.Polynomial.FamilyLimit.Module.DirectSum
import TauCeti.Algebra.DirectSum.Exact
import TauCeti.RingTheory.Ideal.Operations

/-!
# The factorial completion of a module over a polynomial ring

Let `P_N = (1 - q) (1 - q²) ⋯ (1 - q ^ N)`. The *factorial completion* of an arbitrary `R[q]`-module
`A` is the inverse limit `lim_N A/P_N A` (`TauCeti.FactorialCompletionModule R A`). It is a
polynomial-family limit module, so its projections, extensionality, topology and functoriality are
those of `TauCeti.PolyFamilyLimitModule`.

As the `P_N` are cofinal with the products of cyclotomic polynomials, it is also the limit of the
quotients of `A` by all such products (`TauCeti.FactorialCompletionModule.cycloEquiv`). For the
polynomial module `A = M[q]` of an `R`-module `M`, this is Habiro's completion
`TauCeti.CycloCompletionModule R {n | 0 < n} M` at all positive orders. No condition on `M`, such as
torsion-freeness, is needed.

On the modules `M[q]` the completion is exact in `M` (`TauCeti.CycloCompletionModule.map_exact`),
but on arbitrary `R[q]`-modules it is not. The completion of `⨁ k, R[q]` is the module of families
`(x k)` in the ring completion `R[q]^{ℕ_{>0}}` such that, for every `N`, only finitely many `x k`
are nonzero modulo `P_N` (`TauCeti.FactorialCompletionModule.directSumEquiv`). Now consider the
short exact sequence
`0 → ⨁_{k ≥ 1} R[q] → ⨁_{k ≥ 1} R[q] → ⨁_{k ≥ 1} R[q]/(P_k) → 0`
whose first map multiplies the `k`-th summand by `P_k`. The family `(P_k)` lies in the completion of
the middle term and vanishes in that of the third. Its only possible preimage is the constant
family `1`, which is nonzero modulo `P_1 = 1 - q` at every `k`, so it does not lie in the
completion of the first term. Hence the completed sequence is not exact in the middle, over any
nonzero ring `R` (`TauCeti.FactorialCompletionModule.not_exact_map_factorialDiagonal`).

## Main definitions

* `TauCeti.FactorialCompletionModule R A`: the factorial completion `lim_N A/P_N A`.
* `TauCeti.FactorialCompletionModule.cycloEquiv R A`: its comparison with the limit over the
  products of cyclotomic polynomials.
* `TauCeti.FactorialCompletionModule.directSumEquiv R κ`: the completion of `⨁ k, R[q]` as the
  module of null families in the ring completion.
* `TauCeti.FactorialCompletionModule.selfEquiv R`: the completion of `R[q]` as the ring completion.
* `TauCeti.factorialDiagonal R`, `TauCeti.factorialDiagonalMkQ R`: the maps of the short exact
  sequence above.

## Main results

* `TauCeti.FactorialCompletionModule.proj_cycloEquiv`,
  `TauCeti.FactorialCompletionModule.cycloEquiv_smul`,
  `TauCeti.FactorialCompletionModule.cycloEquiv_map`: the comparison is compatible with projections,
  with the actions of the completed rings and with induced maps.
* `TauCeti.FactorialCompletionModule.proj_directSumEquiv`,
  `TauCeti.FactorialCompletionModule.proj_directSumEquiv_symm`,
  `TauCeti.FactorialCompletionModule.proj_selfEquiv`,
  `TauCeti.FactorialCompletionModule.proj_selfEquiv_symm`: the coordinates of the descriptions of
  the completions of `⨁ k, R[q]` and `R[q]`.
* `TauCeti.FactorialCompletionModule.coe_directSumEquiv_apply`,
  `TauCeti.FactorialCompletionModule.map_component_directSumEquiv_symm`: the null family of an
  element of the completion of `⨁ k, R[q]` consists of its components.
* `TauCeti.CycloCompletion.mem_nullFamilies_iff_proj_factorialIndex`: a family in the ring
  completion is null exactly when, for every `N`, only finitely many members are nonzero modulo
  `P_N`.
* `TauCeti.FactorialCompletionModule.not_exact_map_factorialDiagonal`: the factorial completion does
  not preserve the exactness of a short exact sequence of `R[q]`-modules.

## References

* K. Habiro, *Cyclotomic completions of polynomial rings*, Publ. Res. Inst. Math. Sci. **40**
  (2004), 1127–1146, §3.1 for the inverse limits and §7.3 for polynomial modules.
-/

public section

open Filter Polynomial
open scoped DirectSum

namespace TauCeti

variable (R : Type*) [CommRing R] (A : Type*) [AddCommGroup A] [Module R[X] A]

/-- The factorial completion `lim_N A/P_N A` of an `R[q]`-module `A`, where
`P_N = (1 - q) (1 - q²) ⋯ (1 - q ^ N)`. -/
abbrev FactorialCompletionModule : Type _ :=
  PolyFamilyLimitModule (factorialPoly R) A

namespace FactorialCompletionModule

open PolyFamilyLimitModule

/-! ### Comparison with the limit over products of cyclotomic polynomials -/

/-- The factorial completion of `A` is the limit of the quotients `A/f A` over the products `f` of
cyclotomic polynomials of positive orders, by the topological isomorphism induced by the identity of
`A`. For `A = PolynomialModule R M` the target is
`TauCeti.CycloCompletionModule R {n | 0 < n} M`. -/
noncomputable def cycloEquiv : FactorialCompletionModule R A ≃L[R[X]]
    PolyFamilyLimitModule (fun f : cycloIndex R {n | 0 < n} ↦ (f : R[X])) A :=
  cofinalEquiv (directed_dvd_factorialPoly R)
    (fun f ↦ exists_dvd_factorialPoly f.property)
    (fun N ↦ ⟨factorialIndex R N, dvd_factorialIndex_iff.2 dvd_rfl⟩)

variable {R A}

/-- The coordinate of the comparison at an index `f` reduces the coordinate at any `N` with
`f ∣ P_N`. -/
theorem proj_cycloEquiv {f : cycloIndex R {n | 0 < n}} {N : ℕ} (hf : (f : R[X]) ∣ factorialPoly R N)
    (x : FactorialCompletionModule R A) :
    proj f (cycloEquiv R A x) =
      Submodule.factor (Submodule.ideal_span_singleton_smul_le_of_dvd hf ⊤) (proj N x) :=
  proj_cofinalEquiv _ _ _ hf x

/-- The coordinate at `N` of the inverse comparison reduces the coordinate at any index divisible by
`P_N`. -/
theorem proj_cycloEquiv_symm {f : cycloIndex R {n | 0 < n}} {N : ℕ} (hf : factorialPoly R N ∣ f)
    (y : PolyFamilyLimitModule (fun f : cycloIndex R {n | 0 < n} ↦ (f : R[X])) A) :
    proj N ((cycloEquiv R A).symm y) =
      Submodule.factor (Submodule.ideal_span_singleton_smul_le_of_dvd hf ⊤) (proj f y) := by
  rw [cycloEquiv, cofinalEquiv_symm]
  exact proj_cofinalEquiv _ _ _ hf y

/-- The comparison extends the identity of `A`. -/
@[simp]
theorem cycloEquiv_of (a : A) : cycloEquiv R A (of _ A a) = of _ A a :=
  cofinalEquiv_of _ _ _ a

/-- The inverse comparison extends the identity of `A`. -/
@[simp]
theorem cycloEquiv_symm_of (a : A) : (cycloEquiv R A).symm (of _ A a) = of _ A a := by
  rw [ContinuousLinearEquiv.symm_apply_eq, cycloEquiv_of]

/-- The comparison is semilinear over the identification
`TauCeti.CycloCompletion.factorialEquiv` of the limit rings that act on its two sides. -/
theorem cycloEquiv_smul (a : PolyFamilyLimit (factorialPoly R))
    (x : FactorialCompletionModule R A) :
    cycloEquiv R A (a • x) = (CycloCompletion.factorialEquiv R).symm a • cycloEquiv R A x :=
  ext fun f ↦ by
    obtain ⟨N, hN⟩ := exists_dvd_factorialPoly f.property
    rw [proj_cycloEquiv hN, proj_smul, proj_smul, AdjoinRoot.factor_smul hN,
      CycloCompletion.proj_factorialEquiv_symm hN, proj_cycloEquiv hN]

variable (R A) in
/-- The comparison `cycloEquiv`, as a semilinear equivalence over the identification of the limit
rings that act on its two sides. -/
private noncomputable def cycloSemilinearEquiv : FactorialCompletionModule R A
    ≃ₛₗ[((CycloCompletion.factorialEquiv R).symm :
      PolyFamilyLimit (factorialPoly R) →+* CycloCompletion R {n | 0 < n})]
    PolyFamilyLimitModule (fun f : cycloIndex R {n | 0 < n} ↦ (f : R[X])) A where
  __ := (cycloEquiv R A).toLinearEquiv.toAddEquiv
  map_smul' := cycloEquiv_smul

/-- The comparison is natural in the module. -/
theorem cycloEquiv_map {B : Type*} [AddCommGroup B] [Module R[X] B] (φ : A →ₗ[R[X]] B)
    (x : FactorialCompletionModule R A) :
    cycloEquiv R B (map _ φ x) = map _ φ (cycloEquiv R A x) := by
  rw [cycloEquiv, cycloEquiv, cofinalEquiv_apply, cofinalEquiv_apply, reduce_map]

/-! ### The completion of `R[q]` -/

variable (R) in
/-- The factorial completion of the module `R[q]` is the full cyclotomic completion
`R[q]^{ℕ_{>0}}`, semilinearly over the identification `TauCeti.CycloCompletion.factorialEquiv` of
the completed rings that act on the two sides. -/
noncomputable def selfEquiv : FactorialCompletionModule R R[X]
    ≃ₛₗ[((CycloCompletion.factorialEquiv R).symm :
      PolyFamilyLimit (factorialPoly R) →+* CycloCompletion R {n | 0 < n})]
    CycloCompletion R {n | 0 < n} :=
  (cycloSemilinearEquiv R R[X]).trans (LinearEquiv.refl R[X] R[X]).polyFamilyLimitModuleEquiv.symm

private theorem selfEquiv_apply (x : FactorialCompletionModule R R[X]) :
    selfEquiv R x =
      (LinearEquiv.refl R[X] R[X]).polyFamilyLimitModuleEquiv.symm (cycloEquiv R R[X] x) :=
  (rfl)

/-- An element `a` of the limit ring along the factorial polynomials acts on the completion of
`R[q]` as multiplication by its image in the full cyclotomic completion. -/
theorem selfEquiv_smul (a : PolyFamilyLimit (factorialPoly R))
    (x : FactorialCompletionModule R R[X]) :
    selfEquiv R (a • x) = (CycloCompletion.factorialEquiv R).symm a * selfEquiv R x := by
  rw [selfEquiv_apply, selfEquiv_apply, cycloEquiv_smul, map_smul, smul_eq_mul]

/-- If the polynomial `p` represents the coordinate at `N` of `x`, the image of `x` in the full
cyclotomic completion is the class of `p` modulo `P_N`. -/
theorem proj_selfEquiv {N : ℕ} {x : FactorialCompletionModule R R[X]} {p : R[X]}
    (hp : proj N x = Submodule.Quotient.mk p) :
    PolyFamilyLimit.proj (factorialIndex R N) (selfEquiv R x) =
      AdjoinRoot.mk (factorialIndex R N : R[X]) p := by
  rw [selfEquiv_apply, LinearEquiv.proj_polyFamilyLimitModuleEquiv_symm,
    proj_cycloEquiv (factorialIndex_dvd_iff.2 dvd_rfl), hp, ← Submodule.mkQ_apply,
    Submodule.factor_mk, Submodule.mkQ_apply, LinearEquiv.symm_apply_eq,
    LinearEquiv.quotientSMulTopEquiv_mk, LinearEquiv.refl_apply]

/-- If the polynomial `p` represents `a` modulo `P_N`, it represents the coordinate at `N` of the
element of the completion of `R[q]` that corresponds to `a`. -/
theorem proj_selfEquiv_symm {N : ℕ} {a : CycloCompletion R {n | 0 < n}} {p : R[X]}
    (hp : PolyFamilyLimit.proj (factorialIndex R N) a =
      AdjoinRoot.mk (factorialIndex R N : R[X]) p) :
    proj N ((selfEquiv R).symm a) = Submodule.Quotient.mk p := by
  obtain ⟨p', hp'⟩ := Submodule.Quotient.mk_surjective _ (proj N ((selfEquiv R).symm a))
  have h := proj_selfEquiv hp'.symm
  rw [LinearEquiv.apply_symm_apply, hp, AdjoinRoot.mk_eq_mk, factorialIndex_dvd_iff] at h
  obtain ⟨c, hc⟩ := h
  rw [← hp', eq_comm, Submodule.Quotient.eq]
  exact Submodule.mem_span_singleton_smul_top_iff.2 ⟨c, by rw [smul_eq_mul, hc]⟩

/-- The comparison sends the image of a polynomial `p` in the completion of the module `R[q]` to its
image in the full cyclotomic completion. -/
@[simp]
theorem selfEquiv_of (p : R[X]) :
    selfEquiv R (of (factorialPoly R) R[X] p) = CycloCompletion.fromPoly R {n | 0 < n} p := by
  rw [selfEquiv_apply, cycloEquiv_of, LinearEquiv.polyFamilyLimitModuleEquiv_symm_of,
    LinearEquiv.refl_symm, LinearEquiv.refl_apply]

/-- The inverse comparison sends the image of a polynomial `p` in the full cyclotomic completion to
its image in the completion of the module `R[q]`. -/
@[simp]
theorem selfEquiv_symm_fromPoly (p : R[X]) :
    (selfEquiv R).symm (CycloCompletion.fromPoly R {n | 0 < n} p) =
      of (factorialPoly R) R[X] p := by
  rw [LinearEquiv.symm_apply_eq, selfEquiv_of]

/-- The factorial polynomials act injectively on the factorial completion of `R[q]`. -/
theorem isSMulRegular_factorialPoly_self (N : ℕ) :
    IsSMulRegular (FactorialCompletionModule R R[X]) (factorialPoly R N) := by
  refine isSMulRegular_of_isSMulRegular (fun M ↦ ?_) (isRegular_factorialPoly N).left
  refine (exists_dvd_factorialPoly
    (mul_mem (factorialIndex R N).property (factorialIndex R M).property)).imp fun _ ↦ ?_
  exact ((associated_factorialIndex N).mul_mul (associated_factorialIndex M)).dvd_iff_dvd_left.1

variable (R) in
/-- Over a nonzero ring the factorial completion of `R[q]` is nonzero. -/
theorem nontrivial_self [Nontrivial R] : Nontrivial (FactorialCompletionModule R R[X]) :=
  have := CycloCompletion.nontrivial_of_pos (R := R) (S := {n | 0 < n}) (n := 1) Nat.one_pos
    Nat.one_pos
  (selfEquiv R).toEquiv.nontrivial

end FactorialCompletionModule

/-! ### The completion of a direct sum of copies of `R[q]` -/

variable {R} in
/-- A family in the full cyclotomic completion is null exactly when, for every `N`, all but finitely
many of its members vanish modulo the factorial polynomial `P_N`. -/
theorem CycloCompletion.mem_nullFamilies_iff_proj_factorialIndex {κ : Type*}
    {x : κ → CycloCompletion R {n | 0 < n}} :
    x ∈ PolyFamilyLimit.nullFamilies (fun f : cycloIndex R {n | 0 < n} ↦ (f : R[X])) κ ↔
      ∀ N, ∀ᶠ k in cofinite, PolyFamilyLimit.proj (factorialIndex R N) (x k) = 0 := by
  rw [PolyFamilyLimit.mem_nullFamilies]
  refine ⟨fun h N ↦ h _, fun h f ↦ ?_⟩
  obtain ⟨N, hN⟩ := (eventually_dvd_factorialIndex f).exists
  filter_upwards [h N] with k hk
  rw [← PolyFamilyLimit.algHomOfDvd_proj hN (x k), hk, map_zero]

namespace FactorialCompletionModule

open PolyFamilyLimitModule

/-- **The factorial completion of a direct sum of copies of `R[q]`** is the module of null families
in the full cyclotomic completion `R[q]^{ℕ_{>0}}`: the families `(x k)` such that, for every `N`,
only finitely many `x k` are nonzero modulo `P_N`
(`TauCeti.CycloCompletion.mem_nullFamilies_iff_proj_factorialIndex`). It is semilinear over the
identification `TauCeti.CycloCompletion.factorialEquiv` of the completed rings that act on the two
sides. -/
noncomputable def directSumEquiv (κ : Type*) : FactorialCompletionModule R (⨁ _ : κ, R[X])
    ≃ₛₗ[((CycloCompletion.factorialEquiv R).symm :
      PolyFamilyLimit (factorialPoly R) →+* CycloCompletion R {n | 0 < n})]
    PolyFamilyLimit.nullFamilies (fun f : cycloIndex R {n | 0 < n} ↦ (f : R[X])) κ :=
  (cycloSemilinearEquiv R (⨁ _ : κ, R[X])).trans (PolyFamilyLimit.directSumSelfEquiv _ κ)

variable {R} {κ : Type*}

private theorem directSumEquiv_apply (x : FactorialCompletionModule R (⨁ _ : κ, R[X])) :
    directSumEquiv R κ x = PolyFamilyLimit.directSumSelfEquiv _ κ (cycloEquiv R _ x) :=
  (rfl)

/-- The `k`-th member of the null family of `x` is the `k`-th component of `x`, under the
identification of the completion of `R[q]` with the full cyclotomic completion. -/
theorem coe_directSumEquiv_apply (x : FactorialCompletionModule R (⨁ _ : κ, R[X])) (k : κ) :
    (directSumEquiv R κ x : κ → CycloCompletion R {n | 0 < n}) k =
      selfEquiv R (map _ (DirectSum.component R[X] κ (fun _ ↦ R[X]) k) x) := by
  rw [directSumEquiv_apply, PolyFamilyLimit.coe_directSumSelfEquiv_apply, selfEquiv_apply,
    cycloEquiv_map]

/-- The `k`-th component of the element with null family `y` corresponds to the member `y k`. -/
@[simp]
theorem map_component_directSumEquiv_symm
    (y : PolyFamilyLimit.nullFamilies (fun f : cycloIndex R {n | 0 < n} ↦ (f : R[X])) κ) (k : κ) :
    map _ (DirectSum.component R[X] κ (fun _ ↦ R[X]) k) ((directSumEquiv R κ).symm y) =
      (selfEquiv R).symm ((y : κ → CycloCompletion R {n | 0 < n}) k) := by
  rw [LinearEquiv.eq_symm_apply, ← coe_directSumEquiv_apply, LinearEquiv.apply_symm_apply]

/-- The description of the completion of `⨁ k, R[q]` by null families is semilinear over the
identification `TauCeti.CycloCompletion.factorialEquiv` of the completed rings that act on its two
sides: `a` multiplies every member of the null family. -/
theorem coe_directSumEquiv_smul (a : PolyFamilyLimit (factorialPoly R))
    (x : FactorialCompletionModule R (⨁ _ : κ, R[X])) (k : κ) :
    (directSumEquiv R κ (a • x) : κ → CycloCompletion R {n | 0 < n}) k =
      (CycloCompletion.factorialEquiv R).symm a *
        (directSumEquiv R κ x : κ → CycloCompletion R {n | 0 < n}) k := by
  rw [directSumEquiv_apply, directSumEquiv_apply, cycloEquiv_smul,
    PolyFamilyLimit.coe_directSumSelfEquiv_smul]

/-- If `v ∈ ⨁ k, R[q]` represents the coordinate at `N` of `x`, the `k`-th member of the null family
of `x` is the class of `v k` modulo `P_N`. -/
theorem proj_directSumEquiv {N : ℕ} {x : FactorialCompletionModule R (⨁ _ : κ, R[X])}
    {v : ⨁ _ : κ, R[X]} (hv : proj N x = Submodule.Quotient.mk v) (k : κ) :
    PolyFamilyLimit.proj (factorialIndex R N)
        ((directSumEquiv R κ x : κ → CycloCompletion R {n | 0 < n}) k) =
      AdjoinRoot.mk _ (v k) := by
  rw [coe_directSumEquiv_apply, proj_selfEquiv (proj_map_of_proj_eq_mk _ hv),
    ← DirectSum.apply_eq_component]

/-- If, for every `k`, the polynomial `v k` represents the member `y k` of a null family modulo
`P_N`, then `v ∈ ⨁ k, R[q]` represents the coordinate at `N` of the element with null family `y`. -/
theorem proj_directSumEquiv_symm {N : ℕ}
    {y : PolyFamilyLimit.nullFamilies (fun f : cycloIndex R {n | 0 < n} ↦ (f : R[X])) κ}
    {v : ⨁ _ : κ, R[X]}
    (hv : ∀ k, PolyFamilyLimit.proj (factorialIndex R N)
      ((y : κ → CycloCompletion R {n | 0 < n}) k) =
        AdjoinRoot.mk (factorialIndex R N : R[X]) (v k)) :
    proj N ((directSumEquiv R κ).symm y) = Submodule.Quotient.mk v :=
  proj_eq_mk_iff_forall_component.2 fun k ↦ by
    rw [map_component_directSumEquiv_symm, proj_selfEquiv_symm (hv k)]

/-- The null family of the image of `v ∈ ⨁ k, R[q]` consists of the images of its components. -/
@[simp]
theorem coe_directSumEquiv_of (v : ⨁ _ : κ, R[X]) (k : κ) :
    (directSumEquiv R κ (of _ _ v) : κ → CycloCompletion R {n | 0 < n}) k =
      CycloCompletion.fromPoly R {n | 0 < n} (v k) := by
  rw [directSumEquiv_apply, cycloEquiv_of, PolyFamilyLimit.coe_directSumSelfEquiv_of]

end FactorialCompletionModule

/-! ### Failure of exactness -/

/-- The *factorial diagonal*: the endomorphism of `⨁_{k ≥ 1} R[q]` that multiplies the `k`-th
summand by `P_k`. -/
noncomputable def factorialDiagonal : (⨁ _ : ℕ+, R[X]) →ₗ[R[X]] ⨁ _ : ℕ+, R[X] :=
  DirectSum.lmap fun k ↦ LinearMap.lsmul R[X] R[X] (factorialPoly R k)

/-- The quotient map `⨁_{k ≥ 1} R[q] → ⨁_{k ≥ 1} R[q]/(P_k)`, the cokernel of the factorial
diagonal. -/
noncomputable def factorialDiagonalMkQ :
    (⨁ _ : ℕ+, R[X]) →ₗ[R[X]] ⨁ k : ℕ+, R[X] ⧸ Ideal.span {factorialPoly R k} :=
  DirectSum.lmap fun k ↦ Submodule.mkQ (Ideal.span {factorialPoly R k})

variable {R}

/-- The components of the factorial diagonal. -/
@[simp]
theorem factorialDiagonal_apply (v : ⨁ _ : ℕ+, R[X]) (k : ℕ+) :
    factorialDiagonal R v k = factorialPoly R k * v k := by
  rw [factorialDiagonal, DirectSum.lmap_apply, LinearMap.lsmul_apply, smul_eq_mul]

/-- The components of the quotient map of the factorial diagonal. -/
@[simp]
theorem factorialDiagonalMkQ_apply (v : ⨁ _ : ℕ+, R[X]) (k : ℕ+) :
    factorialDiagonalMkQ R v k = Submodule.Quotient.mk (v k) := by
  rw [factorialDiagonalMkQ, DirectSum.lmap_apply, Submodule.mkQ_apply]

variable (R)

/-- The factorial diagonal is injective. -/
theorem factorialDiagonal_injective : Function.Injective (factorialDiagonal R) :=
  (DirectSum.lmap_injective _).2 fun k ↦ (isRegular_factorialPoly (k : ℕ)).left

/-- The quotient map of the factorial diagonal is surjective. -/
theorem factorialDiagonalMkQ_surjective : Function.Surjective (factorialDiagonalMkQ R) :=
  (DirectSum.lmap_surjective _).2 fun _ ↦ Submodule.mkQ_surjective _

/-- The sequence `⨁_{k ≥ 1} R[q] → ⨁_{k ≥ 1} R[q] → ⨁_{k ≥ 1} R[q]/(P_k)` is exact. -/
theorem exact_factorialDiagonal_factorialDiagonalMkQ :
    Function.Exact (factorialDiagonal R) (factorialDiagonalMkQ R) :=
  DirectSum.exact_lmap_iff.2 fun k p ↦ by
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Ideal.mem_span_singleton]
    exact exists_congr fun _ ↦ eq_comm

/-- **The factorial completion is not exact.** Over a nonzero ring `R`, the completion
`A ↦ lim_N A/P_N A` of `R[q]`-modules does not preserve the exactness of the sequence
`0 → ⨁_{k ≥ 1} R[q] → ⨁_{k ≥ 1} R[q] → ⨁_{k ≥ 1} R[q]/(P_k) → 0`, whose first map multiplies the
`k`-th summand by `P_k`: the completed sequence is not exact in the middle. The family `(P_k)` in
the completion of the middle term is in the kernel, but its only possible preimage is the constant
family `1`, which does not lie in the completion of the first term. -/
theorem FactorialCompletionModule.not_exact_map_factorialDiagonal [Nontrivial R] :
    ¬Function.Exact (PolyFamilyLimitModule.map (factorialPoly R) (factorialDiagonal R))
      (PolyFamilyLimitModule.map (N' := ⨁ k : ℕ+, R[X] ⧸ Ideal.span {factorialPoly R k})
        (factorialPoly R) (factorialDiagonalMkQ R)) := by
  have := nontrivial_self R
  rw [factorialDiagonal, factorialDiagonalMkQ]
  refine PolyFamilyLimitModule.not_exact_map_lmap_lsmul
    (C := fun k : ℕ+ ↦ R[X] ⧸ Ideal.span {factorialPoly R k}) (fun N ↦ ?_)
    (fun k ↦ isSMulRegular_factorialPoly_self (R := R) (k : ℕ)) _
  have h : ∀ᶠ k : ℕ in cofinite, factorialPoly R N ∣ factorialPoly R k :=
    Nat.cofinite_eq_atTop ▸ (eventually_ge_atTop N).mono fun _ ↦ factorialPoly_dvd_factorialPoly
  exact PNat.coe_injective.tendsto_cofinite.eventually h

end TauCeti

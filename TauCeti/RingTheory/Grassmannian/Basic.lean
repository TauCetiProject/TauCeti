/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Grassmannian
public import TauCeti.LinearAlgebra.TensorProduct.Kernel
public import TauCeti.RingTheory.TensorProduct.IsBaseChange

import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.RingTheory.Flat.LocallyFree
import TauCeti.Algebra.Module.Projective.Complement
import TauCeti.RingTheory.Spectrum.Prime.Rank.Exact
import TauCeti.RingTheory.Spectrum.Prime.Rank.Surjective
-- Proof-only: the body of `Module.Grassmannian.baseChangeMkQ` is not exposed.
import all Mathlib.RingTheory.Grassmannian

/-!
# Complements to Mathlib's Grassmannian

Let `M` be a module over a commutative ring `R`. Mathlib's `Module.Grassmannian R M k`, written
`G(k, M; R)`, is the set of submodules `N ≤ M` whose quotient `M ⧸ N` is finite projective of
constant rank `k`. This file adds general facts about it: the kernel of a surjection onto a
finite projective module of constant rank `k` is a point of `G(k, M; R)`, a point of the
Grassmannian of a finite module is finitely generated, comparable points are equal, a point of
the Grassmannian of a finite flat module of constant rank `k + l` is a direct summand of constant
rank `l`, extreme-dimension characterisations (`G(0, M; R)` has unique point `⊤`, `G(k, M; R)` is
empty when `M` is finite of rank `< k` at some prime, and `G(n, M; R)` has unique point `⊥`
when `M` is finite projective of constant rank `n`), ranks of points over an integral domain
(`finrank_quotient`, `finrank_toSubmodule`), and the behaviour of
`Module.Grassmannian.baseChangeMkQ`, the map underlying base change of points, on pure tensors and
on vectors coming from `A ⊗[R] M`. In particular a vector of a point maps into each of its base
changes, and, when `B` is an `A`-algebra, the base change of `N` along the structure map is the
kernel of `baseChangeMkQ B N` for the given algebra structure on `B`, and in general the base
change of `N` is spanned by the image of `N`. Base change along an injective map is injective on
points.

A linear equivalence `M ≃ M'` identifies `G(k, M; R)` with `G(k, M'; R)`. For an `R`-algebra `R'`
and an `R'`-algebra `A`, the isomorphism `A ⊗[R'] (R' ⊗[R] M) ≃ A ⊗[R] M` therefore identifies the
points over `A` of the Grassmannian of the base change `R' ⊗[R] M` with those of the Grassmannian
of `M`, naturally in `A`. This is the functorial form of base change of the Grassmannian scheme.

## Main definitions

* `Module.Grassmannian.coeffMkQ`: the quotient map with coefficients in an `A`-module `I`,
  from `I ⊗[R] M` to `I ⊗[A] ((A ⊗[R] M) ⧸ N)`.
* `Module.Grassmannian.ofSurjective`: the kernel of a surjection onto a finite projective module
  of constant rank `k`, as a point of `G(k, M; R)`.
* `Module.Grassmannian.ofFinrankQuotient`: a subspace of finite codimension `k` over a field
  gives a point of `G(k, V; K)`, even if `V` is infinite-dimensional.
* `Module.Grassmannian.comap`: a surjection `M → P` pulls a point of `G(k, P; R)` back to
  a point of `G(k, M; R)`.
* `Module.Grassmannian.uniqueZero`: `G(0, M; R)` has unique point `⊤`.
* `Module.Grassmannian.uniqueOfRankAtStalkEq`: for finite projective `M` of constant rank `n`,
  `G(n, M; R)` has unique point `⊥`.
* `LinearEquiv.grassmannianCongr`: a linear equivalence `M ≃ₗ[R] M'` identifies `G(k, M; R)` with
  `G(k, M'; R)`.
* `Module.Grassmannian.baseChangeEquiv`: the points of the Grassmannian of `R' ⊗[R] M` over an
  `R'`-algebra `A` are the points of the Grassmannian of `M` over `A`.
* `IsBaseChange.grassmannianEquiv hf`: the same for any base change `f : M → M'` along
  `R → R'`, through `IsBaseChange.cancelBaseChange`.

## Main results

* `Module.Grassmannian.toSubmodule_comap`: the kernel of a pulled-back quotient is the inverse
  image of its kernel.
* `Module.Grassmannian.fg_toSubmodule`: over a finite module, every point is finitely generated.
* `Module.Grassmannian.eq_of_le`: comparable points of `G(k, M; R)` are equal.
* `Module.Grassmannian.toSubmodule_cast` and `Module.Grassmannian.map_cast`: transport of a point
  along an equality of quotient ranks keeps its kernel and commutes with base change.
* `Module.Grassmannian.rankAtStalk_toSubmodule`: a point of `G(k, M; R)` is a subbundle of rank
  `l` when `M` is finite flat of constant rank `k + l`.
* `Module.Grassmannian.toSubmodule_eq_top_zero`, `Module.Grassmannian.isEmpty_of_rankAtStalk_lt`,
  and `Module.Grassmannian.toSubmodule_eq_bot_of_rankAtStalk_eq`: extreme-dimension behaviour of
  `G(k, M; R)`.
* `Module.Grassmannian.finrank_quotient` and `Module.Grassmannian.finrank_toSubmodule`: ranks
  of `M ⧸ N` and `N` for a point `N ∈ G(k, M; R)` over an integral domain `R`.
* `Module.Grassmannian.baseChangeMkQ_tmul`: `baseChangeMkQ B N` sends `b ⊗ₜ m` to
  `b ⊗ₜ [1 ⊗ₜ m]`.
* `Module.Grassmannian.baseChangeMkQ_rTensor`: `baseChangeMkQ B N` sends the image of
  `x ∈ A ⊗[R] M` to `1 ⊗ₜ [x]`.
* `Module.Grassmannian.ker_baseChangeMkQ`: the kernel of `baseChangeMkQ B N` is spanned by the
  image of `N`, and `Module.Grassmannian.ker_baseChangeMkQ_le_ker_iff`: a linear map vanishes on it
  exactly when it vanishes on the image of `N`.
* `Module.Grassmannian.map_toAlgHom_toSubmodule`: the base change of a point along the structure
  map of an `A`-algebra `B` is the kernel of `baseChangeMkQ B N`.
* `Module.Grassmannian.map_toSubmodule_eq_span`: the base change of a point is spanned by its
  image; in particular base change is monotone (`Module.Grassmannian.map_toSubmodule_mono`).
* `Module.Grassmannian.rTensor_mem_map`: a vector of a point maps into every base change of it.
* `Module.Grassmannian.rTensor_mem_map_iff_of_injective` and
  `Module.Grassmannian.map_injective`: along an injective map, a point is recovered from its base
  change.
* `LinearEquiv.toSubmodule_grassmannianCongr_le_iff` and
  `Module.Grassmannian.toSubmodule_baseChangeEquiv_le_iff`: transport along a linear
  equivalence, in particular `baseChangeEquiv`, preserves and reflects containment of kernels
  of any two ranks.
* `Module.Grassmannian.map_toSubmodule_baseChangeEquiv_le_iff`: a linear map carries one point into
  another exactly when its base change does so before `baseChangeEquiv`.
* `Module.Grassmannian.map_toSubmodule_grassmannianCongr_baseChange_le_iff`: the same for transport
  along linear equivalences of the source and of the target of the linear map.
* `LinearEquiv.grassmannianCongr_refl` and `LinearEquiv.grassmannianCongr_trans`: functoriality
  of `grassmannianCongr` in the linear equivalence.
* `Module.Grassmannian.map_grassmannianCongr_baseChange`: transport along the base change of a
  linear equivalence is natural in the algebra.
* `Module.Grassmannian.baseChangeEquiv_map`: `baseChangeEquiv` is natural in the algebra.
* `IsBaseChange.grassmannianEquiv_map`: so is `IsBaseChange.grassmannianEquiv`, and
  `Module.Grassmannian.baseChangeEquiv_eq_grassmannianEquiv`: `baseChangeEquiv` is its case for
  the base change `m ↦ 1 ⊗ m`.
* `IsBaseChange.grassmannianCongr_grassmannianEquiv`: `IsBaseChange.grassmannianEquiv` commutes
  with transport along compatible linear equivalences of the modules and of their base changes.
* `Module.Grassmannian.baseChangeEquiv_grassmannianCongr`: `baseChangeEquiv` commutes with
  transport along a linear equivalence.
* `IsBaseChange.grassmannianEquiv_grassmannianEquiv`: `IsBaseChange.grassmannianEquiv` along two
  successive base changes is `IsBaseChange.grassmannianEquiv` along the composite.

## References

* [The Stacks Project, Tag 089R](https://stacks.math.columbia.edu/tag/089R), for the Grassmannian
  functor.

## Source

`Module.Grassmannian.toSubmodule_baseChangeEquiv_le_iff` is adapted from `baseChangeEquiv_le_iff`
in Richard Eager's unpublished Lean formalization of Grassmannians.
-/

public section

universe u v w

open TensorProduct

namespace Module.Grassmannian

variable {R : Type u} [CommRing R] {M : Type v} [AddCommGroup M] [Module R M] {k : ℕ}

section OfSurjective

variable {P : Type*} [AddCommGroup P] [Module R P] [Module.Finite R P] [Module.Projective R P]

/-- The kernel of a surjection `φ : M → P` onto a finite projective module `P` of constant rank
`k`, as a point of `G(k, M; R)`. -/
noncomputable def ofSurjective (φ : M →ₗ[R] P) (hφ : Function.Surjective φ)
    (hP : ∀ p, rankAtStalk (R := R) P p = k) : G(k, M; R) where
  toSubmodule := LinearMap.ker φ
  finite_quotient := Module.Finite.equiv (φ.quotKerEquivOfSurjective hφ).symm
  projective_quotient := Module.Projective.of_equiv (φ.quotKerEquivOfSurjective hφ).symm
  rankAtStalk_eq p := by
    rw [rankAtStalk_eq_of_equiv (φ.quotKerEquivOfSurjective hφ)]
    exact hP p

@[simp]
theorem toSubmodule_ofSurjective (φ : M →ₗ[R] P) (hφ : Function.Surjective φ)
    (hP : ∀ p, rankAtStalk (R := R) P p = k) :
    (ofSurjective φ hφ hP).toSubmodule = LinearMap.ker φ :=
  (rfl)

end OfSurjective

section Comap

variable {P : Type*} [AddCommGroup P] [Module R P]

/-- Inverse image along a surjection preserves a finite projective quotient and its rank. -/
noncomputable def comap (N : G(k, P; R)) (f : M →ₗ[R] P) (hf : Function.Surjective f) :
    G(k, M; R) :=
  ofSurjective (N.toSubmodule.mkQ ∘ₗ f) (N.toSubmodule.mkQ_surjective.comp hf) N.rankAtStalk_eq

/-- The kernel of the pulled-back quotient is the inverse image of the original kernel. -/
@[simp]
theorem toSubmodule_comap (N : G(k, P; R)) (f : M →ₗ[R] P) (hf : Function.Surjective f) :
    (N.comap f hf).toSubmodule = N.toSubmodule.comap f := by
  simp [comap, LinearMap.ker_comp]

end Comap

/-- For `M` finite over `R`, a point `N` of `G(k, M; R)` is a finitely generated submodule: its
quotient is finite projective, hence finitely presented. -/
theorem fg_toSubmodule [Module.Finite R M] (N : G(k, M; R)) : N.toSubmodule.FG := by
  have : Module.FinitePresentation R (M ⧸ N.toSubmodule) :=
    Module.finitePresentation_of_projective _ _
  simpa using Module.FinitePresentation.fg_ker N.toSubmodule.mkQ N.toSubmodule.mkQ_surjective

/-- **Points of a Grassmannian are incomparable unless equal.** If `N₁ ≤ N₂` are points of
`G(k, M; R)`, the induced surjection `M ⧸ N₁ → M ⧸ N₂` of finite projective modules of the same
constant rank `k` is bijective, so `N₁ = N₂`. -/
theorem eq_of_le {N₁ N₂ : G(k, M; R)} (h : N₁.toSubmodule ≤ N₂.toSubmodule) : N₁ = N₂ := by
  have hbij := Module.bijective_of_surjective_of_rankAtStalk_eq (Submodule.factor_surjective h)
    fun m _ ↦ (N₁.rankAtStalk_eq _).trans (N₂.rankAtStalk_eq _).symm
  ext1
  refine le_antisymm h fun x hx ↦ ?_
  have hx' : Submodule.factor h (N₁.toSubmodule.mkQ x) = Submodule.factor h 0 := by
    simpa using hx
  simpa using hbij.1 hx'

/-- Transport of a point along an equality of quotient ranks leaves the kernel unchanged. -/
@[simp]
theorem toSubmodule_cast {k' : ℕ} (h : k = k') (N : G(k, M; R)) :
    (cast (congrArg (fun n ↦ G(n, M; R)) h) N).toSubmodule = N.toSubmodule := by
  subst h
  rfl

section Extreme

/-- Every point of `G(0, M; R)` is the full submodule `⊤`. -/
@[simp]
theorem toSubmodule_eq_top_zero (N : G(0, M; R)) : N.toSubmodule = ⊤ := by
  have := (Module.rankAtStalk_eq_zero_iff_subsingleton (R := R) (M := M ⧸ N.toSubmodule)).mp
    (funext N.rankAtStalk_eq)
  ext x
  exact ⟨fun _ ↦ trivial, fun _ ↦ (Submodule.Quotient.mk_eq_zero _).mp (Subsingleton.elim _ 0)⟩

/-- `G(0, M; R)` has a unique point, namely the full submodule `⊤`, whose quotient is zero. -/
@[instance_reducible]
noncomputable instance uniqueZero : Unique G(0, M; R) where
  default := ofSurjective (0 : M →ₗ[R] Fin 0 → R)
    (fun x ↦ ⟨0, Subsingleton.elim _ x⟩)
    (fun p ↦ congrFun (Module.rankAtStalk_eq_zero_of_subsingleton (R := R) (M := Fin 0 → R)) p)
  uniq N := Grassmannian.ext ((toSubmodule_eq_top_zero N).trans (toSubmodule_eq_top_zero _).symm)

/-- If `M` is finite over `R` and has rank strictly less than `k` at some prime of `R`, then
`G(k, M; R)` is empty. Here the rank of `M` at a prime is the `Module.finrank` of the localization,
which need not be free. -/
theorem isEmpty_of_rankAtStalk_lt [Module.Finite R M]
    (h : ∃ p, rankAtStalk (R := R) M p < k) : IsEmpty G(k, M; R) := by
  refine ⟨fun N ↦ ?_⟩
  obtain ⟨p, hp⟩ := h
  have hle := N.toSubmodule.mkQ.rankAtStalk_le_of_surjective N.toSubmodule.mkQ_surjective p
  rw [N.rankAtStalk_eq] at hle
  omega

/-- If `M` is finite flat over `R` of constant rank `n`, then every point of `G(n, M; R)` is the
zero submodule `⊥`. -/
theorem toSubmodule_eq_bot_of_rankAtStalk_eq [Module.Finite R M] [Module.Flat R M] {n : ℕ}
    (h : ∀ p, rankAtStalk (R := R) M p = n) (N : G(n, M; R)) : N.toSubmodule = ⊥ := by
  have hbij := Module.bijective_of_surjective_of_rankAtStalk_eq N.toSubmodule.mkQ_surjective
    fun m _ ↦ (h _).trans (N.rankAtStalk_eq _).symm
  rw [← Submodule.ker_mkQ N.toSubmodule, LinearMap.ker_eq_bot.mpr hbij.1]

/-- If `M` is finite projective over `R` of constant rank `n`, then `G(n, M; R)` has a unique point,
namely the zero submodule `⊥`. -/
@[instance_reducible]
noncomputable def uniqueOfRankAtStalkEq [Module.Finite R M] [Module.Projective R M] {n : ℕ}
    (h : ∀ p, rankAtStalk (R := R) M p = n) : Unique G(n, M; R) where
  default := ofSurjective LinearMap.id Function.surjective_id h
  uniq N := Grassmannian.ext <|
    (toSubmodule_eq_bot_of_rankAtStalk_eq h N).trans (toSubmodule_eq_bot_of_rankAtStalk_eq h _).symm

end Extreme

section Subbundle

/-- A point of a Grassmannian of a finite module is a finite module. -/
instance finite_toSubmodule [Module.Finite R M] (N : G(k, M; R)) :
    Module.Finite R N.toSubmodule :=
  Module.Finite.iff_fg.mpr (fg_toSubmodule N)

/-- A point of a Grassmannian of a projective module is a projective module. -/
instance projective_toSubmodule [Module.Projective R M] (N : G(k, M; R)) :
    Module.Projective R N.toSubmodule := by
  obtain ⟨_, hT⟩ := N.toSubmodule.isComplemented_of_projective_quotient
  exact .of_isCompl hT

/-- **Quotients of rank `k` are subbundles of rank `l`.** If `M` is finite flat of constant rank
`k + l`, a point of `G(k, M; R)` has constant rank `l`. -/
theorem rankAtStalk_toSubmodule [Module.Finite R M] [Module.Flat R M] {l : ℕ}
    (h : ∀ p, rankAtStalk (R := R) M p = k + l) (N : G(k, M; R))
    (p : PrimeSpectrum R) : rankAtStalk (R := R) N.toSubmodule p = l := by
  have h₁ := congrFun ((LinearMap.exact_subtype_mkQ N.toSubmodule).rankAtStalk_eq_add
    N.toSubmodule.injective_subtype N.toSubmodule.mkQ_surjective) p
  simp only [Pi.add_apply, N.rankAtStalk_eq, h] at h₁
  omega

end Subbundle

section Field

variable {K : Type u} [Field K] {V : Type v} [AddCommGroup V] [Module K V]

/-- A subspace with finite-dimensional quotient of dimension `k` defines a point of the
Grassmannian of rank-`k` quotients. The ambient space may be infinite-dimensional. -/
noncomputable def ofFinrankQuotient (W : Submodule K V) [Module.Finite K (V ⧸ W)]
    (h : Module.finrank K (V ⧸ W) = k) : G(k, V; K) :=
  ofSurjective W.mkQ W.mkQ_surjective fun q ↦
    (congrFun (Module.rankAtStalk_eq_finrank_of_free (R := K) (M := V ⧸ W)) q).trans h

/-- The submodule of the point defined by a finite-codimensional subspace is that subspace. -/
@[simp]
theorem toSubmodule_ofFinrankQuotient (W : Submodule K V) [Module.Finite K (V ⧸ W)]
    (h : Module.finrank K (V ⧸ W) = k) :
    (ofFinrankQuotient W h).toSubmodule = W := by
  rw [ofFinrankQuotient, toSubmodule_ofSurjective, Submodule.ker_mkQ]

end Field

section IsDomain

/-- Over an integral domain `R`, the quotient of a point `N ∈ G(k, M; R)` has rank `k`. -/
@[simp]
theorem finrank_quotient [IsDomain R] (N : G(k, M; R)) :
    Module.finrank R (M ⧸ N.toSubmodule) = k := by
  -- The rank at the generic point is the rank over `R`, as `R` has no zero divisors.
  have hp := (⊥ : PrimeSpectrum R).asIdeal.primeCompl_le_nonZeroDivisors
  refine Eq.trans ?_ (N.rankAtStalk_eq ⊥)
  rw [rankAtStalk, IsLocalization.finrank_eq (Localization.AtPrime (⊥ : PrimeSpectrum R).asIdeal) _
    hp, IsLocalizedModule.finrank_eq _ (LocalizedModule.mkLinearMap _ _) hp]

/-- Over an integral domain `R`, a point `N ∈ G(k, M; R)` has rank `finrank R M - k`. If `M` has
infinite rank, then so does `N`, and both sides are zero. -/
theorem finrank_toSubmodule [IsDomain R] (N : G(k, M; R)) :
    Module.finrank R N.toSubmodule = Module.finrank R M - k := by
  have hsum := N.toSubmodule.rank_quotient_add_rank
  rw [← Module.finrank_eq_rank, N.finrank_quotient] at hsum
  rw [Module.finrank, Module.finrank, ← hsum]
  obtain hN | hN := lt_or_ge (Module.rank R N.toSubmodule) Cardinal.aleph0
  · rw [Cardinal.toNat_add Cardinal.natCast_lt_aleph0 hN, Cardinal.toNat_natCast,
      Nat.add_sub_cancel_left]
  · rw [Cardinal.toNat_apply_of_aleph0_le hN,
      Cardinal.toNat_apply_of_aleph0_le (hN.trans (self_le_add_left _ _)), Nat.zero_sub]

end IsDomain

section CoeffMkQ

variable {R : Type u} [CommSemiring R] {M : Type v} [AddCommMonoid M] [Module R M]
  {A : Type w} [CommRing A] [Algebra R A]
  {I : Type*} [AddCommMonoid I] [Module A I] [Module R I] [IsScalarTower R A I]

variable (I) in
/-- The map `I ⊗[R] M → I ⊗[A] ((A ⊗[R] M) ⧸ N)`, `i ⊗ m ↦ i ⊗ [1 ⊗ m]`.
This follows Mathlib's `Module.Grassmannian.baseChangeMkQ`: compose the inverse of
`AlgebraTensorModule.cancelBaseChange` with the tensor of the quotient map, using an arbitrary
coefficient module `I` in place of an algebra. -/
noncomputable def coeffMkQ (N : Submodule A (A ⊗[R] M)) :
    I ⊗[R] M →ₗ[A] I ⊗[A] ((A ⊗[R] M) ⧸ N) :=
  N.mkQ.lTensor I ∘ₗ (AlgebraTensorModule.cancelBaseChange R A A I M).symm.toLinearMap

/-- The value of `coeffMkQ` on a pure tensor. -/
@[simp]
theorem coeffMkQ_tmul (N : Submodule A (A ⊗[R] M)) (i : I) (m : M) :
    coeffMkQ I N (i ⊗ₜ m) = i ⊗ₜ Submodule.Quotient.mk (1 ⊗ₜ m) := by
  simp [coeffMkQ]

/-- For `I = A`, the map `coeffMkQ` is the quotient map, after identifying `A ⊗[A] ((A ⊗[R] M) ⧸ N)`
with `(A ⊗[R] M) ⧸ N`. -/
@[simp]
theorem lid_coeffMkQ (N : Submodule A (A ⊗[R] M)) (t : A ⊗[R] M) :
    TensorProduct.lid A _ (coeffMkQ A N t) = N.mkQ t := by
  induction t with
  | tmul a m => simp [← Submodule.Quotient.mk_smul, smul_tmul']
  | add x y hx hy => simp only [map_add, hx, hy]

/-- `coeffMkQ` is natural in the coefficient module. -/
theorem rTensor_coeffMkQ {J : Type*} [AddCommMonoid J] [Module A J] [Module R J]
    [IsScalarTower R A J] (g : I →ₗ[A] J) (N : Submodule A (A ⊗[R] M)) (t : I ⊗[R] M) :
    g.rTensor _ (coeffMkQ I N t) = coeffMkQ J N ((g.restrictScalars R).rTensor M t) := by
  induction t with
  | tmul i m => simp
  | add x y hx hy => simp only [map_add, hx, hy]

variable (I) in
/-- Every element of `I ⊗[A] ((A ⊗[R] M) ⧸ N)` is the class of an element of `I ⊗[R] M`. -/
theorem coeffMkQ_surjective (N : Submodule A (A ⊗[R] M)) :
    Function.Surjective (coeffMkQ I N) :=
  (LinearMap.lTensor_surjective I N.mkQ_surjective).comp (LinearEquiv.surjective _)

end CoeffMkQ

@[simp]
theorem baseChangeMkQ_tmul {A B : Type w} [CommRing A] [Algebra R A] [CommRing B] [Algebra R B]
    [Algebra A B] [IsScalarTower R A B] (N : Submodule A (A ⊗[R] M)) (b : B) (m : M) :
    baseChangeMkQ B N (b ⊗ₜ m) = b ⊗ₜ Submodule.Quotient.mk (1 ⊗ₜ m) := by
  simp [baseChangeMkQ]

section BaseChange

variable {A B : Type w} [CommRing A] [Algebra R A] [CommRing B] [Algebra R B]

/-- Transport along an equality of quotient ranks commutes with base change of points. -/
@[simp]
theorem map_cast (f : A →ₐ[R] B) {k' : ℕ} (h : k = k') (N : G(k, A ⊗[R] M; A)) :
    map f (cast (congrArg (fun n ↦ G(n, A ⊗[R] M; A)) h) N) =
      cast (congrArg (fun n ↦ G(n, B ⊗[R] M; B)) h) (map f N) := by
  subst h
  rfl

/-- The base change map `B ⊗[R] M → B ⊗[A] ((A ⊗[R] M) ⧸ N)` sends the image of `x ∈ A ⊗[R] M`
to `1 ⊗ₜ [x]`. -/
@[simp]
theorem baseChangeMkQ_rTensor [Algebra A B] [IsScalarTower R A B] (N : Submodule A (A ⊗[R] M))
    (x : A ⊗[R] M) :
    baseChangeMkQ B N ((IsScalarTower.toAlgHom R A B).toLinearMap.rTensor M x) =
      (1 : B) ⊗ₜ N.mkQ x := by
  induction x using TensorProduct.inductionOn with
  | tmul a m =>
    simp [Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul, ← Submodule.Quotient.mk_smul,
      TensorProduct.smul_tmul']
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, tmul_add]

/-- The native base-change kernel is transported from the scalar-extended quotient kernel
by the tensor-tower equivalence. -/
theorem ker_baseChangeMkQ_eq_map [Algebra A B] [IsScalarTower R A B]
    (N : Submodule A (A ⊗[R] M)) :
    (baseChangeMkQ B N).ker = (N.mkQ.baseChange B).ker.map
      (AlgebraTensorModule.cancelBaseChange R A B B M).toLinearMap := by
  rw [baseChangeMkQ, LinearMap.ker_comp,
    Submodule.comap_equiv_eq_map_symm, LinearEquiv.symm_symm]

/-- By right exactness of the tensor product, the kernel of `baseChangeMkQ B N` is spanned over `B`
by the image of `N`. -/
theorem ker_baseChangeMkQ [Algebra A B] [IsScalarTower R A B] (N : Submodule A (A ⊗[R] M)) :
    LinearMap.ker (baseChangeMkQ B N) =
      Submodule.span B ((IsScalarTower.toAlgHom R A B).toLinearMap.rTensor M '' N) := by
  have hcancel (x : A ⊗[R] M) : AlgebraTensorModule.cancelBaseChange R A B B M ((1 : B) ⊗ₜ x) =
      (IsScalarTower.toAlgHom R A B).toLinearMap.rTensor M x := by
    induction x using TensorProduct.inductionOn with
    | tmul a m => simp [Algebra.algebraMap_eq_smul_one]
    | add x y hx hy => simp [tmul_add, hx, hy]
  rw [ker_baseChangeMkQ_eq_map,
    LinearMap.ker_baseChange_of_surjective B _ N.mkQ_surjective, Submodule.ker_mkQ,
    Submodule.baseChange_eq_span, Submodule.map_span, Submodule.map_coe,
    ← Set.image_comp]
  exact congrArg _ (Set.image_congr fun x _ ↦ hcancel x)

/-- A `B`-linear map `Φ` out of `B ⊗[R] M` vanishes on the kernel of `baseChangeMkQ B N` exactly
when it vanishes on the image of `N`. -/
theorem ker_baseChangeMkQ_le_ker_iff [Algebra A B] [IsScalarTower R A B]
    (N : Submodule A (A ⊗[R] M)) {Y : Type*} [AddCommMonoid Y] [Module B Y]
    (Φ : B ⊗[R] M →ₗ[B] Y) :
    LinearMap.ker (baseChangeMkQ B N) ≤ LinearMap.ker Φ ↔
      ∀ x ∈ N, Φ ((IsScalarTower.toAlgHom R A B).toLinearMap.rTensor M x) = 0 := by
  simp only [ker_baseChangeMkQ, Submodule.span_le, Set.subset_def, SetLike.mem_coe,
    LinearMap.mem_ker, Set.forall_mem_image]

/-- With an algebra structure in place, the base change `map f N` along the structure map
`f : A → B` is the kernel of `baseChangeMkQ B N`. -/
theorem map_toAlgHom_toSubmodule [Algebra A B] [IsScalarTower R A B] (N : G(k, A ⊗[R] M; A)) :
    (map (IsScalarTower.toAlgHom R A B) N).toSubmodule =
      LinearMap.ker (baseChangeMkQ B N.toSubmodule) := by
  have h : (IsScalarTower.toAlgHom R A B).toRingHom.toAlgebra = ‹Algebra A B› :=
    Algebra.algebra_ext _ _ fun _ ↦ rfl
  rw [map_toSubmodule]
  -- the two sides differ only in the algebra structure, `f.toAlgebra` against the given one, and
  -- in the proofs of `IsScalarTower` built on it
  congr 2 <;> first | rw [h] | exact proof_irrel_heq _ _

/-- **The base change of a point is spanned by its image.** For `f : A →ₐ[R] B`, the base change
`map f N` of `N ∈ G(k, A ⊗[R] M; A)` is the `B`-submodule of `B ⊗[R] M` spanned by the image of
`N` under `f ⊗ id`. -/
theorem map_toSubmodule_eq_span (f : A →ₐ[R] B) (N : G(k, A ⊗[R] M; A)) :
    (map f N).toSubmodule = Submodule.span B (f.toLinearMap.rTensor M '' N.toSubmodule) := by
  algebraize [f.toRingHom]
  have hf : IsScalarTower.toAlgHom R A B = f := AlgHom.ext fun _ ↦ rfl
  rw [← hf, map_toAlgHom_toSubmodule, ker_baseChangeMkQ]

/-- **Base change is monotone.** For points `N ⊆ N'` of Grassmannians of `A ⊗[R] M`, of possibly
different quotient ranks, the base changes along `f : A →ₐ[R] B` satisfy `map f N ⊆ map f N'`. -/
theorem map_toSubmodule_mono (f : A →ₐ[R] B) {k' : ℕ} {N : G(k, A ⊗[R] M; A)}
    {N' : G(k', A ⊗[R] M; A)} (h : N.toSubmodule ≤ N'.toSubmodule) :
    (map f N).toSubmodule ≤ (map f N').toSubmodule := by
  rw [map_toSubmodule_eq_span, map_toSubmodule_eq_span]
  exact Submodule.span_mono (Set.image_mono h)

/-- A vector of `A ⊗[R] M` lying in a point `N` of the Grassmannian maps into every base change
of `N`. -/
theorem rTensor_mem_map (f : A →ₐ[R] B) {N : G(k, A ⊗[R] M; A)} {x : A ⊗[R] M}
    (hx : x ∈ N.toSubmodule) : f.toLinearMap.rTensor M x ∈ (map f N).toSubmodule := by
  algebraize [f.toRingHom]
  rw [map_toSubmodule, LinearMap.mem_ker]
  -- `algebraize` makes `f` the structure map of `B` as an `A`-algebra, so `f` is the map
  -- `IsScalarTower.toAlgHom R A B` that appears in `baseChangeMkQ_rTensor`
  have hf : IsScalarTower.toAlgHom R A B = f := AlgHom.ext fun _ ↦ rfl
  have := baseChangeMkQ_rTensor (B := B) N.toSubmodule x
  rw [hf] at this
  rw [this, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero _).mpr hx, tmul_zero]

/-- **A point is recovered from its base change along an injective map.** For an injective
`f : A →ₐ[R] B`, a vector of `A ⊗[R] M` lies in `N` exactly when its image lies in the base change
of `N` to `B`. -/
theorem rTensor_mem_map_iff_of_injective {f : A →ₐ[R] B} (hf : Function.Injective f)
    {N : G(k, A ⊗[R] M; A)} {x : A ⊗[R] M} :
    f.toLinearMap.rTensor M x ∈ (map f N).toSubmodule ↔ x ∈ N.toSubmodule := by
  algebraize [f.toRingHom]
  have hf' : IsScalarTower.toAlgHom R A B = f := AlgHom.ext fun _ ↦ rfl
  have hmk := baseChangeMkQ_rTensor (B := B) N.toSubmodule x
  rw [hf'] at hmk
  rw [map_toSubmodule, LinearMap.mem_ker, hmk]
  -- `q ↦ 1 ⊗ₜ q` is injective on the flat quotient, so `1 ⊗ₜ [x]` vanishes exactly when `[x]` does
  have : FaithfulSMul A B := (faithfulSMul_iff_algebraMap_injective A B).mpr hf
  simpa using map_eq_zero_iff _
    (Module.Flat.tensorProduct_mk_injective (R := A) (S := B) _) (x := N.mkQ x)

/-- **Base change along an injective map is injective on points.** -/
theorem map_injective {f : A →ₐ[R] B} (hf : Function.Injective f) :
    Function.Injective (map (k := k) (M := M) f) := fun N N' h ↦ by
  ext x
  rw [← rTensor_mem_map_iff_of_injective hf, h, rTensor_mem_map_iff_of_injective hf]

end BaseChange

section Congr

variable {M' : Type*} [AddCommGroup M'] [Module R M']

/-- **Transport of points along a linear equivalence.** A linear equivalence `e : M ≃ₗ[R] M'`
identifies `G(k, M; R)` with `G(k, M'; R)` by sending `N` to its image `e(N)`
(`LinearEquiv.toSubmodule_grassmannianCongr_apply`), whose quotient is isomorphic to `M ⧸ N`. -/
noncomputable def _root_.LinearEquiv.grassmannianCongr (e : M ≃ₗ[R] M') :
    G(k, M; R) ≃ G(k, M'; R) where
  toFun N := ofSurjective (N.toSubmodule.mkQ ∘ₗ e.symm.toLinearMap)
    (N.toSubmodule.mkQ_surjective.comp e.symm.surjective) N.rankAtStalk_eq
  invFun N := ofSurjective (N.toSubmodule.mkQ ∘ₗ e.toLinearMap)
    (N.toSubmodule.mkQ_surjective.comp e.surjective) N.rankAtStalk_eq
  left_inv N := by ext; simp [LinearMap.ker_comp]
  right_inv N := by ext; simp [LinearMap.ker_comp]

@[simp]
theorem _root_.LinearEquiv.toSubmodule_grassmannianCongr_apply (e : M ≃ₗ[R] M')
    (N : G(k, M; R)) :
    (e.grassmannianCongr N).toSubmodule = N.toSubmodule.map e.toLinearMap := by
  simp [LinearEquiv.grassmannianCongr, LinearMap.ker_comp, Submodule.comap_equiv_eq_map_symm]

/-- Transport along a linear equivalence preserves and reflects containment of kernels, also
between points of different ranks. -/
theorem _root_.LinearEquiv.toSubmodule_grassmannianCongr_le_iff {l : ℕ} (e : M ≃ₗ[R] M')
    (N : G(k, M; R)) (P : G(l, M; R)) :
    (e.grassmannianCongr N).toSubmodule ≤ (e.grassmannianCongr P).toSubmodule ↔
      N.toSubmodule ≤ P.toSubmodule := by
  rw [LinearEquiv.toSubmodule_grassmannianCongr_apply,
    LinearEquiv.toSubmodule_grassmannianCongr_apply,
    Submodule.map_le_map_iff_of_injective e.injective]

@[simp]
theorem _root_.LinearEquiv.grassmannianCongr_symm (e : M ≃ₗ[R] M') :
    (e.grassmannianCongr (k := k)).symm = e.symm.grassmannianCongr :=
  Equiv.ext fun N ↦ Module.Grassmannian.ext <| by
    simp [LinearEquiv.grassmannianCongr, LinearMap.ker_comp, Submodule.comap_equiv_eq_map_symm]

/-- Transport along the identity is the identity. -/
@[simp]
theorem _root_.LinearEquiv.grassmannianCongr_refl :
    (LinearEquiv.refl R M).grassmannianCongr (k := k) = Equiv.refl _ :=
  Equiv.ext fun N ↦ Module.Grassmannian.ext <| by simp

/-- Transport along a composite is the composite of the transports. -/
theorem _root_.LinearEquiv.grassmannianCongr_trans {M'' : Type*} [AddCommGroup M'']
    [Module R M''] (e : M ≃ₗ[R] M') (e' : M' ≃ₗ[R] M'') :
    (e.trans e').grassmannianCongr (k := k) = e.grassmannianCongr.trans e'.grassmannianCongr :=
  Equiv.ext fun N ↦ Module.Grassmannian.ext <| by
    simp only [LinearEquiv.toSubmodule_grassmannianCongr_apply, Equiv.trans_apply]
    rw [LinearEquiv.coe_trans, Submodule.map_comp]

variable {A B : Type w} [CommRing A] [Algebra R A] [CommRing B] [Algebra R B]

/-- Let `e` and `e₁` be linear equivalences which identify the linear map `φ : M → M₁` with
`ψ : M' → M₁'`. Then `ψ` carries the transport of a point `N` along `e` into the transport of a
point `P` along `e₁` exactly when `φ` carries `N` into `P`. -/
theorem map_toSubmodule_grassmannianCongr_baseChange_le_iff {M₁ M₁' : Type*} [AddCommGroup M₁]
    [Module R M₁] [AddCommGroup M₁'] [Module R M₁'] {l : ℕ} (e : M ≃ₗ[R] M') (e₁ : M₁ ≃ₗ[R] M₁')
    {φ : M →ₗ[R] M₁} {ψ : M' →ₗ[R] M₁'} (h : ∀ x, ψ (e x) = e₁ (φ x)) (N : G(k, A ⊗[R] M; A))
    (P : G(l, A ⊗[R] M₁; A)) :
    ((e.baseChange R A M M').grassmannianCongr N).toSubmodule.map (ψ.baseChange A) ≤
        ((e₁.baseChange R A M₁ M₁').grassmannianCongr P).toSubmodule ↔
      N.toSubmodule.map (φ.baseChange A) ≤ P.toSubmodule := by
  have h' : ψ.baseChange A ∘ₗ (e.baseChange R A M M').toLinearMap =
      (e₁.baseChange R A M₁ M₁').toLinearMap ∘ₗ φ.baseChange A := by
    ext x
    simp [h]
  rw [LinearEquiv.toSubmodule_grassmannianCongr_apply,
    LinearEquiv.toSubmodule_grassmannianCongr_apply, ← Submodule.map_comp, h', Submodule.map_comp,
    Submodule.map_le_map_iff_of_injective (e₁.baseChange R A M₁ M₁').injective]

/-- **Naturality of transport along a linear equivalence.** For `e : M ≃ₗ[R] M'`, transporting
points of `G(k, A ⊗[R] M; A)` along the base change of `e` commutes with base change of points
along an `R`-algebra map `f : A → B`. -/
theorem map_grassmannianCongr_baseChange (e : M ≃ₗ[R] M') (f : A →ₐ[R] B)
    (N : G(k, A ⊗[R] M; A)) :
    map f ((e.baseChange R A M M').grassmannianCongr N) =
      (e.baseChange R B M M').grassmannianCongr (map f N) := by
  ext : 1
  simp only [LinearEquiv.toSubmodule_grassmannianCongr_apply, map_toSubmodule_eq_span,
    Submodule.map_span, Submodule.map_coe, ← Set.image_comp]
  exact congrArg _ (Set.image_congr' rfl fun x ↦ LinearMap.rTensor_baseChange f x e.toLinearMap)

end Congr

section GrassmannianEquiv

variable {R' : Type*} [CommRing R'] [Algebra R R'] {M' : Type*} [AddCommGroup M'] [Module R' M']
  [Module R M'] [IsScalarTower R R' M'] {f : M →ₗ[R] M'} (hf : IsBaseChange R' f)
  (A : Type w) [CommRing A] [Algebra R A] [Algebra R' A] [IsScalarTower R R' A]

/-- **Points of the Grassmannian along a base change.** For a base change `f : M → M'` along
`R → R'` and an `R'`-algebra `A`, the points of the Grassmannian of `M'` over `A` are the points
of the Grassmannian of `M` over `A`, through the isomorphism `A ⊗[R'] M' ≃ A ⊗[R] M`
(`IsBaseChange.cancelBaseChange`). This bijection is natural in `A`
(`IsBaseChange.grassmannianEquiv_map`). -/
noncomputable def _root_.IsBaseChange.grassmannianEquiv :
    G(k, A ⊗[R'] M'; A) ≃ G(k, A ⊗[R] M; A) :=
  (hf.cancelBaseChange A A).grassmannianCongr

variable {A}

/-- `IsBaseChange.grassmannianEquiv` is transport along `A ⊗[R'] M' ≃ A ⊗[R] M`. -/
theorem _root_.IsBaseChange.grassmannianEquiv_apply (N : G(k, A ⊗[R'] M'; A)) :
    hf.grassmannianEquiv A N = (hf.cancelBaseChange A A).grassmannianCongr N := by
  rw [IsBaseChange.grassmannianEquiv]

@[simp]
theorem _root_.IsBaseChange.toSubmodule_grassmannianEquiv (N : G(k, A ⊗[R'] M'; A)) :
    (hf.grassmannianEquiv A N).toSubmodule =
      N.toSubmodule.map (hf.cancelBaseChange A A).toLinearMap :=
  LinearEquiv.toSubmodule_grassmannianCongr_apply _ N

variable {B : Type w} [CommRing B] [Algebra R B] [Algebra R' B] [IsScalarTower R R' B]

/-- **Naturality of `IsBaseChange.grassmannianEquiv`.** Base change of points along an
`R'`-algebra map `g : A → B` corresponds to base change along `g` as an `R`-algebra map. -/
theorem _root_.IsBaseChange.grassmannianEquiv_map (g : A →ₐ[R'] B) (N : G(k, A ⊗[R'] M'; A)) :
    hf.grassmannianEquiv B (map g N) = map (g.restrictScalars R) (hf.grassmannianEquiv A N) := by
  ext : 1
  simp only [IsBaseChange.toSubmodule_grassmannianEquiv, map_toSubmodule_eq_span,
    Submodule.map_span, Submodule.map_coe, ← Set.image_comp]
  refine congrArg _ (Set.image_congr' rfl fun x ↦ ?_)
  induction x using hf.tensorProduct_induction A with
  | add x y hx hy => simp only [Function.comp_apply, map_add] at hx hy ⊢; rw [hx, hy]
  | tmul a m => simp

/-- **Naturality of `IsBaseChange.grassmannianEquiv` in the module.** Let `f : M → M'` and
`g : P → P'` be base changes along `R → R'`, and let `e : M ≃ₗ[R] P` and `e' : M' ≃ₗ[R'] P'` be
compatible with them. Then transporting a point over an `R'`-algebra `A` along `e'` and then along
`g` is transporting it along `f` and then along `e`. -/
theorem _root_.IsBaseChange.grassmannianCongr_grassmannianEquiv {P P' : Type*} [AddCommGroup P]
    [Module R P] [AddCommGroup P'] [Module R' P'] [Module R P'] [IsScalarTower R R' P']
    {g : P →ₗ[R] P'} (hg : IsBaseChange R' g) (e : M ≃ₗ[R] P) (e' : M' ≃ₗ[R'] P')
    (he : ∀ m, g (e m) = e' (f m)) (N : G(k, A ⊗[R'] M'; A)) :
    (e.baseChange R A M P).grassmannianCongr (hf.grassmannianEquiv A N) =
      hg.grassmannianEquiv A ((e'.baseChange R' A M' P').grassmannianCongr N) := by
  ext : 1
  simp only [LinearEquiv.toSubmodule_grassmannianCongr_apply,
    IsBaseChange.toSubmodule_grassmannianEquiv, ← Submodule.map_comp]
  congr 1
  refine LinearMap.ext fun x ↦ ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_baseChange,
    LinearMap.baseChange_eq_lTensor]
  exact (hf.cancelBaseChange_lTensor hg A (φ := e.toLinearMap) (φ' := e'.toLinearMap)
    (LinearMap.ext fun m ↦ (he m).symm) x).symm

variable {R'' : Type*} [CommRing R''] [Algebra R' R''] [Algebra R R''] {M'' : Type*}
  [AddCommGroup M''] [Module R'' M''] [Module R' M''] [Module R M''] [IsScalarTower R' R'' M'']
  [IsScalarTower R R'' M''] [IsScalarTower R R' M''] {g : M' →ₗ[R'] M''} (hg : IsBaseChange R'' g)
  [Algebra R'' A] [IsScalarTower R' R'' A] [IsScalarTower R R'' A]

/-- **Points along two successive base changes.** For base changes `f : M → M'` along `R → R'`
and `g : M' → M''` along `R' → R''`, transporting a point over an `R''`-algebra `A` along `g` and
then along `f` is transporting it along the composite base change `g ∘ f`, given by any base
change `gf : M → M''` equal to it. -/
theorem _root_.IsBaseChange.grassmannianEquiv_grassmannianEquiv {gf : M →ₗ[R] M''}
    (hgf : IsBaseChange R'' gf) (h : gf = g.restrictScalars R ∘ₗ f) (N : G(k, A ⊗[R''] M''; A)) :
    hf.grassmannianEquiv A (hg.grassmannianEquiv A N) = hgf.grassmannianEquiv A N := by
  subst h
  rw [hf.grassmannianEquiv_apply, hg.grassmannianEquiv_apply, hgf.grassmannianEquiv_apply,
    ← IsBaseChange.cancelBaseChange_trans_cancelBaseChange hf hg hgf,
    LinearEquiv.grassmannianCongr_trans, Equiv.trans_apply]

end GrassmannianEquiv

section BaseChangeEquiv

variable (R' : Type*) [CommRing R'] [Algebra R R'] {A B : Type w} [CommRing A] [Algebra R A]
  [Algebra R' A] [IsScalarTower R R' A] [CommRing B] [Algebra R B] [Algebra R' B]
  [IsScalarTower R R' B]

/-- **Points of the Grassmannian of a base change.** For an `R`-algebra `R'` and an
`R'`-algebra `A`, the points of the Grassmannian of `R' ⊗[R] M` over `A` are the points of the
Grassmannian of `M` over `A`, through the isomorphism `A ⊗[R'] (R' ⊗[R] M) ≃ A ⊗[R] M`. This
bijection is natural in `A` (`Module.Grassmannian.baseChangeEquiv_map`). -/
noncomputable def baseChangeEquiv :
    G(k, A ⊗[R'] (R' ⊗[R] M); A) ≃ G(k, A ⊗[R] M; A) :=
  (AlgebraTensorModule.cancelBaseChange R R' A A M).grassmannianCongr

@[simp]
theorem toSubmodule_baseChangeEquiv (N : G(k, A ⊗[R'] (R' ⊗[R] M); A)) :
    (baseChangeEquiv R' N).toSubmodule =
      N.toSubmodule.map (AlgebraTensorModule.cancelBaseChange R R' A A M).toLinearMap :=
  LinearEquiv.toSubmodule_grassmannianCongr_apply _ N

/-- `baseChangeEquiv` preserves and reflects containment of kernels, also between points of
different ranks. -/
theorem toSubmodule_baseChangeEquiv_le_iff {l : ℕ} (N : G(k, A ⊗[R'] (R' ⊗[R] M); A))
    (P : G(l, A ⊗[R'] (R' ⊗[R] M); A)) :
    (baseChangeEquiv R' N).toSubmodule ≤ (baseChangeEquiv R' P).toSubmodule ↔
      N.toSubmodule ≤ P.toSubmodule :=
  LinearEquiv.toSubmodule_grassmannianCongr_le_iff _ N P

variable {R'} in
/-- A linear map `f : M → M'` carries the image of `N` under `A ⊗[R'] (R' ⊗[R] M) ≃ A ⊗[R] M` into
the image of `P` exactly when its base change to `R'` carries `N` into `P`. -/
theorem map_toSubmodule_baseChangeEquiv_le_iff {l : ℕ} {M' : Type*} [AddCommGroup M'] [Module R M']
    (N : G(k, A ⊗[R'] (R' ⊗[R] M); A)) (P : G(l, A ⊗[R'] (R' ⊗[R] M'); A)) (f : M →ₗ[R] M') :
    (baseChangeEquiv R' N).toSubmodule.map (f.baseChange A) ≤ (baseChangeEquiv R' P).toSubmodule ↔
      N.toSubmodule.map ((f.baseChange R').baseChange A) ≤ P.toSubmodule := by
  -- by definition `f.baseChange A` is `AlgebraTensorModule.lTensor A A f`
  have h : f.baseChange A ∘ₗ (AlgebraTensorModule.cancelBaseChange R R' A A M).toLinearMap =
      (AlgebraTensorModule.cancelBaseChange R R' A A M').toLinearMap ∘ₗ
        (f.baseChange R').baseChange A :=
    AlgebraTensorModule.lTensor_comp_cancelBaseChange R R' A (M := A) f
  rw [toSubmodule_baseChangeEquiv, toSubmodule_baseChangeEquiv, ← Submodule.map_comp, h,
    Submodule.map_comp, Submodule.map_le_map_iff_of_injective (LinearEquiv.injective _)]

variable {R'} in
/-- `baseChangeEquiv` is `IsBaseChange.grassmannianEquiv` for the base change `m ↦ 1 ⊗ m`. -/
theorem baseChangeEquiv_eq_grassmannianEquiv (N : G(k, A ⊗[R'] (R' ⊗[R] M); A)) :
    baseChangeEquiv R' N = (TensorProduct.isBaseChange R M R').grassmannianEquiv A N := by
  rw [IsBaseChange.grassmannianEquiv_apply,
    IsBaseChange.cancelBaseChange_tensorProduct_isBaseChange, baseChangeEquiv]

/-- **Naturality of `baseChangeEquiv`.** Base change of points along an `R'`-algebra map
`f : A → B` corresponds to base change along `f` as an `R`-algebra map. -/
theorem baseChangeEquiv_map (f : A →ₐ[R'] B) (N : G(k, A ⊗[R'] (R' ⊗[R] M); A)) :
    baseChangeEquiv R' (map f N) = map (f.restrictScalars R) (baseChangeEquiv R' N) := by
  rw [baseChangeEquiv_eq_grassmannianEquiv, baseChangeEquiv_eq_grassmannianEquiv,
    IsBaseChange.grassmannianEquiv_map]

/-- **`baseChangeEquiv` commutes with transport along a linear equivalence.** For
`e : M ≃ₗ[R] M'`, transporting along the base change of `e` to `R'` and then to `A` corresponds,
under `baseChangeEquiv`, to transporting along the base change of `e` to `A`. -/
theorem baseChangeEquiv_grassmannianCongr {M' : Type*} [AddCommGroup M'] [Module R M']
    (e : M ≃ₗ[R] M') (N : G(k, A ⊗[R'] (R' ⊗[R] M); A)) :
    baseChangeEquiv R' (((e.baseChange R R' M M').baseChange R' A _ _).grassmannianCongr N) =
      (e.baseChange R A M M').grassmannianCongr (baseChangeEquiv R' N) := by
  rw [baseChangeEquiv_eq_grassmannianEquiv, baseChangeEquiv_eq_grassmannianEquiv]
  exact ((TensorProduct.isBaseChange R M R').grassmannianCongr_grassmannianEquiv
    (TensorProduct.isBaseChange R M' R') e (e.baseChange R R' M M')
    (fun m ↦ by simp only [TensorProduct.mk_apply, LinearEquiv.baseChange_tmul]) N).symm

end BaseChangeEquiv

end Module.Grassmannian

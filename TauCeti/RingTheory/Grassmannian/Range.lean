/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Grassmannian.Basic
public import TauCeti.RingTheory.Grassmannian.StableLocus
public import Mathlib.LinearAlgebra.ExteriorPower.Basic

import TauCeti.LinearAlgebra.Exact
import TauCeti.LinearAlgebra.ExteriorPower.BaseChange
import TauCeti.LinearAlgebra.ExteriorPower.Invertible
import TauCeti.LinearAlgebra.Quotient.Basic
import TauCeti.LinearAlgebra.Quotient.Exact
import TauCeti.LinearAlgebra.TensorProduct.Kernel
import TauCeti.RingTheory.FittingIdeal.ExteriorPower
import TauCeti.RingTheory.Spectrum.Prime.Rank.Exact

/-!
# Points of a Grassmannian contained in the range of a linear map

Let `f : M → P` be a linear map whose cokernel `P ⧸ range f` is finite projective of constant rank
`r`. For a submodule `N ≤ range f` of `P` there is a short exact sequence
`0 → M ⧸ f⁻¹(N) → P ⧸ N → P ⧸ range f → 0`. So `N ↦ f⁻¹(N)` is a bijection from the points of
`G(n + r, P; R)` contained in `range f` to the points of `G(n, M; R)` containing `ker f`, with
inverse `N ↦ f(N)` (`LinearMap.grassmannianRangeEquiv`). For surjective `f`, where `r = 0`, this is
the description of `G(n, P; R)` by `LinearMap.grassmannianComapEquiv`.

For an endomorphism `f` of `P` and a point `N` stable under `f`, the condition `N ≤ range f` is a
condition on the endomorphism `g` of `P ⧸ N` induced by `f`: it holds exactly when `⋀ⁿ⁺¹g = 0`
(`Module.Grassmannian.exteriorPower_map_mapQ_eq_zero_iff`). In one direction, `g` factors through
the quotient by `f⁻¹(N)`, of rank `n`. In the other direction, the vanishing bounds the rank of the
cokernel of `g` from below by `r`, and the cokernel is a quotient of `P ⧸ range f`. The rings here
need not be reduced, so this is not a statement about ranks at points.

## Main definitions

* `Module.Grassmannian.comapOfLeRange`: the inverse image of a point contained in `range f`.
* `Module.Grassmannian.mapOfKerLe`: the image of a point containing `ker f`.
* `LinearMap.grassmannianRangeEquiv`: the bijection between the two kinds of points.

## Main results

* `Module.Grassmannian.map_le_range_baseChange`, `Module.Grassmannian.ker_baseChange_le_map`: the
  two kinds of points are stable under base change.
* `Module.Grassmannian.range_baseChange_le_map`: so are the points containing the range of a map.
* `Module.Grassmannian.map_mapOfKerLe`, `Module.Grassmannian.map_comapOfLeRange`: images and
  inverse images commute with base change.
* `Module.Grassmannian.exteriorPower_map_mapQ_eq_zero_iff`: for a stable point, being contained in
  the range of an endomorphism is the vanishing of an exterior power.
* `Module.Grassmannian.exteriorPower_map_mapQ_map_eq_zero`: this vanishing is stable under base
  change.

## References

* M. Rapoport, Th. Zink, *On the Drinfeld moduli problem of p-divisible groups*, Camb. J. Math. 5
  (2017), §5 of [arXiv:1408.4071v2](https://arxiv.org/abs/1408.4071v2), where this is used for the
  Eisenstein conditions over reduced and general bases.
-/

public section

universe u v w

open LinearMap

namespace Module.Grassmannian

variable {R : Type u} [CommRing R] {M : Type v} [AddCommGroup M] [Module R M]
  {P : Type*} [AddCommGroup P] [Module R P] {n r : ℕ}

section Range

variable (f : M →ₗ[R] P) [Module.Projective R (P ⧸ range f)]
  (hr : ∀ p, rankAtStalk (R := R) (P ⧸ range f) p = r)

/-- The **inverse image** `f⁻¹(N)` of a point `N` of `G(n + r, P; R)` contained in the range of `f`,
where the cokernel of `f` is projective of constant rank `r`. The quotient by it is the kernel
of the surjection `P ⧸ N → P ⧸ range f`. -/
noncomputable def comapOfLeRange (N : G(n + r, P; R)) (hN : N.toSubmodule ≤ range f) :
    G(n, M; R) :=
  have hex := Submodule.exact_mapQ_comap_factor hN
  have hinj := (Submodule.mapQ_injective_iff (N.toSubmodule.comap f) _ f le_rfl).2 le_rfl
  have hsplit := hex.exists_linearEquiv_prod_of_projective hinj (Submodule.factor_surjective hN)
  { toSubmodule := N.toSubmodule.comap f
    finite_quotient :=
      let ⟨e, _, _⟩ := hsplit
      .of_surjective (fst R _ _ ∘ₗ e.toLinearMap) (Prod.fst_surjective.comp e.surjective)
    projective_quotient :=
      let ⟨e, _, _⟩ := hsplit
      .of_split (e.symm.toLinearMap ∘ₗ inl R _ _) (fst R _ _ ∘ₗ e.toLinearMap) (by ext x; simp)
    rankAtStalk_eq p := by
      have := congrFun (hex.rankAtStalk_eq_add hinj (Submodule.factor_surjective hN)) p
      rw [Pi.add_apply, N.rankAtStalk_eq, hr] at this
      exact (Nat.add_right_cancel this).symm }

/-- The submodule underlying `Module.Grassmannian.comapOfLeRange` is `f⁻¹(N)`. -/
@[simp]
theorem toSubmodule_comapOfLeRange (N : G(n + r, P; R)) (hN : N.toSubmodule ≤ range f) :
    (N.comapOfLeRange f hr hN).toSubmodule = N.toSubmodule.comap f :=
  (rfl)

variable [Module.Finite R (P ⧸ range f)]

/-- The **image** `f(N)` of a point `N` of `G(n, M; R)` containing the kernel of `f`, where the
cokernel of `f` is finite projective of constant rank `r`. The quotient by it is an extension of
`P ⧸ range f` by `M ⧸ N`. -/
noncomputable def mapOfKerLe (N : G(n, M; R)) (hN : ker f ≤ N.toSubmodule) : G(n + r, P; R) :=
  have hle : N.toSubmodule.map f ≤ range f := map_le_range
  have hex := Submodule.exact_mapQ_comap_factor hle
  have hinj := (Submodule.mapQ_injective_iff _ (N.toSubmodule.map f) f le_rfl).2 le_rfl
  let e₀ := Submodule.quotEquivOfEq N.toSubmodule ((N.toSubmodule.map f).comap f)
    (by rw [Submodule.comap_map_eq, sup_eq_left.2 hN])
  have : Module.Finite R (M ⧸ (N.toSubmodule.map f).comap f) := .equiv e₀
  have : Module.Projective R (M ⧸ (N.toSubmodule.map f).comap f) := .of_equiv e₀
  have hfin : Module.Finite R (P ⧸ N.toSubmodule.map f) :=
    .of_exact hex (Submodule.factor_surjective hle)
  have hproj : Module.Projective R (P ⧸ N.toSubmodule.map f) :=
    .of_exact hinj (Submodule.factor_surjective hle) hex
  { toSubmodule := N.toSubmodule.map f
    finite_quotient := hfin
    projective_quotient := hproj
    rankAtStalk_eq p := by
      rw [hex.rankAtStalk_eq_add hinj (Submodule.factor_surjective hle), Pi.add_apply, hr,
        ← rankAtStalk_eq_of_equiv e₀, N.rankAtStalk_eq] }

/-- The submodule underlying `Module.Grassmannian.mapOfKerLe` is `f(N)`. -/
@[simp]
theorem toSubmodule_mapOfKerLe (N : G(n, M; R)) (hN : ker f ≤ N.toSubmodule) :
    (N.mapOfKerLe f hr hN).toSubmodule = N.toSubmodule.map f :=
  (rfl)

/-- **Points contained in the range of a linear map.** If the cokernel of `f : M → P` is finite
projective of constant rank `r`, then image and inverse image under `f` identify the points of
`G(n, M; R)` containing `ker f` with the points of `G(n + r, P; R)` contained in `range f`. -/
noncomputable def _root_.LinearMap.grassmannianRangeEquiv :
    {N : G(n, M; R) // ker f ≤ N.toSubmodule} ≃
      {N : G(n + r, P; R) // N.toSubmodule ≤ range f} where
  toFun N := ⟨N.val.mapOfKerLe f hr N.property, map_le_range⟩
  invFun N := ⟨N.val.comapOfLeRange f hr N.property, ker_le_comap f⟩
  left_inv N := Subtype.ext <| Grassmannian.ext <| by simp [Submodule.comap_map_eq, N.property]
  right_inv N := Subtype.ext <| Grassmannian.ext <| by simp [Submodule.map_comap_eq, N.property]

/-- The bijection `LinearMap.grassmannianRangeEquiv` takes images under `f`. -/
@[simp]
theorem _root_.LinearMap.grassmannianRangeEquiv_apply_val
    (N : {N : G(n, M; R) // ker f ≤ N.toSubmodule}) :
    (f.grassmannianRangeEquiv hr N).val = N.val.mapOfKerLe f hr N.property :=
  (rfl)

/-- The inverse of `LinearMap.grassmannianRangeEquiv` takes inverse images under `f`. -/
@[simp]
theorem _root_.LinearMap.grassmannianRangeEquiv_symm_apply_val
    (N : {N : G(n + r, P; R) // N.toSubmodule ≤ range f}) :
    ((f.grassmannianRangeEquiv hr).symm N).val = N.val.comapOfLeRange f hr N.property :=
  (rfl)

end Range

section BaseChange

open TensorProduct

variable {A B : Type w} [CommRing A] [Algebra R A] [CommRing B] [Algebra R B] (φ : A →ₐ[R] B)
  (f : M →ₗ[R] P)

/-- If a point over `A` contains the range of `g`, then so does its base change along `A → B`, for a
linear map `g` over `R`. -/
theorem range_baseChange_le_map {P : Type*} [AddCommMonoid P] [Module R P] (g : P →ₗ[R] M)
    {N : G(n, A ⊗[R] M; A)}
    (h : range (g.baseChange A) ≤ N.toSubmodule) :
    range (g.baseChange B) ≤ (map φ N).toSubmodule := by
  rw [range_baseChange, Submodule.baseChange_eq_span, Submodule.span_le]
  rintro _ ⟨_, ⟨d, rfl⟩, rfl⟩
  simpa using rTensor_mem_map φ (h ⟨1 ⊗ₜ d, baseChange_tmul ..⟩)

/-- If a point over `A` is contained in the range of `f`, then so is its base change along `A → B`,
for a linear map `f` over `R`. -/
theorem map_le_range_baseChange {N : G(n, A ⊗[R] P; A)}
    (hN : N.toSubmodule ≤ range (f.baseChange A)) :
    (map φ N).toSubmodule ≤ range (f.baseChange B) := by
  rw [map_toSubmodule_eq_span, Submodule.span_le]
  rintro _ ⟨_, hx, rfl⟩
  obtain ⟨y, rfl⟩ := hN hx
  exact ⟨_, (rTensor_baseChange φ y f).symm⟩

/-- If a point over `A` contains the kernel of `f`, then so does its base change along `A → B`, for
a linear map `f` over `R` whose cokernel is flat over `A`. -/
theorem ker_baseChange_le_map [Module.Flat A ((A ⊗[R] P) ⧸ range (f.baseChange A))]
    {N : G(n, A ⊗[R] M; A)} (hN : ker (f.baseChange A) ≤ N.toSubmodule) :
    ker (f.baseChange B) ≤ (map φ N).toSubmodule := by
  algebraize [φ.toRingHom]
  rw [map_toSubmodule φ N, ker_baseChangeMkQ_eq_map,
    ker_baseChange_of_surjective B _ N.toSubmodule.mkQ_surjective, Submodule.ker_mkQ]
  refine le_trans (fun x hx ↦ ?_) (Submodule.map_mono (Submodule.baseChange_mono B hN))
  obtain ⟨y, rfl⟩ := (AlgebraTensorModule.cancelBaseChange R A B B M).surjective x
  refine Submodule.mem_map_of_mem ?_
  rw [← ker_baseChange_of_flat_quotient_range, baseChange_baseChange, mem_ker, comp_apply,
    LinearEquiv.coe_toLinearMap, LinearEquiv.map_eq_zero_iff]
  exact hx

variable [Module.Projective A ((A ⊗[R] P) ⧸ range (f.baseChange A))]
  [Module.Projective B ((B ⊗[R] P) ⧸ range (f.baseChange B))]
  (hA : ∀ p, rankAtStalk (R := A) ((A ⊗[R] P) ⧸ range (f.baseChange A)) p = r)
  (hB : ∀ p, rankAtStalk (R := B) ((B ⊗[R] P) ⧸ range (f.baseChange B)) p = r)

/-- **Inverse images commute with base change** along a homomorphism `A → B` of `R`-algebras. -/
theorem map_comapOfLeRange (N : G(n + r, A ⊗[R] P; A))
    (hN : N.toSubmodule ≤ range (f.baseChange A)) :
    map φ (N.comapOfLeRange (f.baseChange A) hA hN) =
      (map φ N).comapOfLeRange (f.baseChange B) hB (map_le_range_baseChange φ f hN) := by
  refine eq_of_le ?_
  rw [map_toSubmodule_eq_span, Submodule.span_le, toSubmodule_comapOfLeRange,
    toSubmodule_comapOfLeRange]
  rintro _ ⟨x, hx, rfl⟩
  rw [SetLike.mem_coe, Submodule.mem_comap, ← rTensor_baseChange]
  exact rTensor_mem_map φ hx

variable [Module.Finite A ((A ⊗[R] P) ⧸ range (f.baseChange A))]
  [Module.Finite B ((B ⊗[R] P) ⧸ range (f.baseChange B))]

/-- **Images commute with base change** along a homomorphism `A → B` of `R`-algebras. -/
theorem map_mapOfKerLe (N : G(n, A ⊗[R] M; A)) (hN : ker (f.baseChange A) ≤ N.toSubmodule) :
    map φ (N.mapOfKerLe (f.baseChange A) hA hN) =
      (map φ N).mapOfKerLe (f.baseChange B) hB (ker_baseChange_le_map φ f hN) := by
  refine eq_of_le ?_
  rw [map_toSubmodule_eq_span, Submodule.span_le, toSubmodule_mapOfKerLe, toSubmodule_mapOfKerLe]
  rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
  exact ⟨_, rTensor_mem_map φ hx, (rTensor_baseChange φ x f).symm⟩

end BaseChange

/-- **Being contained in the range is an exterior power condition.** Let `f` be an endomorphism of
`M` whose cokernel is finite projective of constant rank `r`, and let `N` be a point of
`G(n + r, M; R)` stable under `f`. Then `N ≤ range f` exactly when the `(n + 1)`-st exterior power
of the endomorphism of `M ⧸ N` induced by `f` is zero. -/
theorem exteriorPower_map_mapQ_eq_zero_iff {f : Module.End R M} [Module.Finite R (M ⧸ range f)]
    [Module.Projective R (M ⧸ range f)] (hr : ∀ p, rankAtStalk (R := R) (M ⧸ range f) p = r)
    (N : G(n + r, M; R)) (hN : N.toSubmodule ≤ N.toSubmodule.comap f) :
    exteriorPower.map (n + 1) (N.toSubmodule.mapQ N.toSubmodule f hN) = 0 ↔
      N.toSubmodule ≤ range f := by
  set g := N.toSubmodule.mapQ N.toSubmodule f hN
  constructor
  · intro h
    -- the cokernel of `g` is a quotient of `M ⧸ range f`, by a map which has to be injective
    have hle : range f ≤ (range g).comap N.toSubmodule.mkQ := by
      rintro _ ⟨x, rfl⟩
      exact ⟨N.toSubmodule.mkQ x, by simp [g]⟩
    have hs : Function.Surjective ((range f).mapQ (range g) N.toSubmodule.mkQ hle) := by
      refine .of_comp (g := (range f).mkQ) ?_
      rw [← coe_comp, Submodule.mapQ_mkQ, coe_comp]
      exact (Submodule.mkQ_surjective _).comp (Submodule.mkQ_surjective _)
    have hi := injective_of_exteriorPower_map_eq_zero_of_surjective N.rankAtStalk_eq hr h hs
    refine ((Submodule.mapQ_injective_iff _ _ _ hle).1 hi).trans' fun x hx ↦ ?_
    simp [(Submodule.Quotient.mk_eq_zero _).2 hx]
  · intro h
    -- `g` factors through the quotient by `f⁻¹(N)`, which has rank `n`
    let N' := N.comapOfLeRange f hr h
    have : Module.Finite R (M ⧸ N.toSubmodule.comap f) := N'.finite_quotient
    have : Module.Projective R (M ⧸ N.toSubmodule.comap f) := N'.projective_quotient
    have hg : g = (N.toSubmodule.comap f).mapQ N.toSubmodule f le_rfl ∘ₗ Submodule.factor hN := by
      ext x
      simp [g]
    have : Subsingleton (⋀[R]^(n + 1) (M ⧸ N.toSubmodule.comap f)) :=
      exteriorPower.subsingleton_of_rankAtStalk_lt fun p ↦
        (N'.rankAtStalk_eq p).trans_lt n.lt_add_one
    rw [hg, exteriorPower.map_comp, Subsingleton.elim (exteriorPower.map _ (Submodule.factor hN)) 0,
      comp_zero]

open TensorProduct in
/-- **The exterior power condition is stable under base change.** Let `N` be a point of
`G(n, A ⊗[R] M; A)` stable under an endomorphism `t` of `M`. If the `k`-th exterior power of the
endomorphism induced by `t` on the quotient by `N` is zero, then so is that of the endomorphism
induced on the quotient by the base change of `N` along `A → B`. -/
theorem exteriorPower_map_mapQ_map_eq_zero {A B : Type w} [CommRing A] [Algebra R A] [CommRing B]
    [Algebra R B] (f : A →ₐ[R] B) {N : G(n, A ⊗[R] M; A)} {t : Module.End R M}
    (hN : N.toSubmodule ∈ Module.End.invtSubmodule (t.baseChange A)) {k : ℕ}
    (h : exteriorPower.map k (N.toSubmodule.mapQ N.toSubmodule (t.baseChange A)
      ((Module.End.mem_invtSubmodule _).1 hN)) = 0) :
    exteriorPower.map k ((map f N).toSubmodule.mapQ (map f N).toSubmodule (t.baseChange B)
      ((Module.End.mem_invtSubmodule _).1 (mem_invtSubmodule_map hN f))) = 0 := by
  algebraize [f.toRingHom]
  set g := N.toSubmodule.mapQ N.toSubmodule (t.baseChange A) ((Module.End.mem_invtSubmodule _).1 hN)
  have hg : exteriorPower.map k (g.baseChange B) = 0 := LinearMap.ext fun x ↦
    (exteriorPower.baseChangeEquiv A _ B k).symm.injective <| by
      simp [TauCeti.exteriorPower.baseChangeEquiv_symm_map, h]
  -- the quotient by the base change of `N` is the base change of the quotient by `N`
  let e := quotientMapEquiv f N
  have he : (map f N).toSubmodule.mapQ (map f N).toSubmodule (t.baseChange B)
      ((Module.End.mem_invtSubmodule _).1 (mem_invtSubmodule_map hN f)) =
        e.symm.toLinearMap ∘ₗ g.baseChange B ∘ₗ e.toLinearMap := by
    ext m
    simp [e, g]
  rw [he, exteriorPower.map_comp, exteriorPower.map_comp, hg, zero_comp, comp_zero]

end Module.Grassmannian

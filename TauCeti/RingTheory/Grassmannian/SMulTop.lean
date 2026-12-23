/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Grassmannian
import TauCeti.LinearAlgebra.TensorProduct.Quotient
import TauCeti.RingTheory.Flat.QuotientIdeal
import TauCeti.RingTheory.Grassmannian.BaseChange

/-!
# Grassmannian points of a reduction `M ⧸ I • M`

Let `A` be a commutative ring with an ideal `I` and let `M` be an `A`-module. A point `x` of the
Grassmannian `G(k, M ⧸ I • M; A ⧸ I)` is an `(A ⧸ I)`-submodule of the reduction `M ⧸ I • M`.
Pulling it back along the quotient map gives a submodule `x.comapMkQ` of `M`, the kernel of
`M → (M ⧸ I • M) ⧸ x`, which contains `I • M` and maps onto `x`.

For an ideal `J` of a commutative `A`-algebra `A'`, the reduction of `A' ⊗[A] M` modulo `J` is
`(A' ⧸ J) ⊗[A] M`, so the points of its Grassmannian are the points over `A' ⧸ J` of the
Grassmannian of `M`, the values of Mathlib's functor `Module.Grassmannian.functor A M k`
(`Module.Grassmannian.reductionEquiv`). When `J = I A'`, a point `x` of the Grassmannian of
`M ⧸ I • M` over `A ⧸ I` extends to such a point over `A' ⧸ I A'`, whose kernel in `A' ⊗[A] M` is
the `A'`-span of the image of `x.comapMkQ`.

## Main definitions

* `Module.Grassmannian.comapMkQ x`: the kernel of `M → (M ⧸ I • M) ⧸ x`.
* `Module.Grassmannian.reductionEquiv J`: points of the Grassmannian of `(A' ⊗[A] M) ⧸ J` over
  `A' ⧸ J` as points of the Grassmannian of `M` over `A' ⧸ J`.
* `Module.Grassmannian.reductionBaseChange x A'`: the extension of `x` to `A' ⧸ I A'`.

## Main results

* `Module.Grassmannian.smul_top_le_comapMkQ`: `I • M ≤ x.comapMkQ`.
* `Module.Grassmannian.map_mkQ_comapMkQ`: the image of `x.comapMkQ` in `M ⧸ I • M` is `x`.
* `Module.Grassmannian.comapMkQ_injective`: `x` is determined by `x.comapMkQ`.
* `Module.Grassmannian.rTensor_mem_reductionEquiv`: the kernel of `y` in `A' ⊗[A] M` is the inverse
  image of the kernel of `reductionEquiv J y`.
* `Module.Grassmannian.toSubmodule_map_reductionEquiv`: the base change of `reductionEquiv J y`
  along `A' ⧸ J → B` is spanned by the image of the kernel of `y`.
* `Module.Grassmannian.fg_comapMkQ`: `x.comapMkQ` is finitely generated when `M` and `I` are.
* `Module.Grassmannian.mem_span_rTensor_image_iff`: along compatible maps `A' → S`, surjective, and
  `B → T`, the preimage of the base change of a point is the base change of its preimage.
* `Module.Grassmannian.lTensor_subtype_comapMkQ_injective`: `A' ⊗[A] x.comapMkQ → A' ⊗[A] M` is
  injective when `A' ⊗[A] I → A' ⊗[A] A` is.
* `Module.Grassmannian.map_reductionBaseChange`: `reductionBaseChange` is natural in `A'`.
* `Module.Grassmannian.reductionEquiv_eq_reductionBaseChange_iff`: `reductionEquiv` sends `y` to the
  extension of `x` exactly when `y.comapMkQ` is the base change of `x.comapMkQ`.
-/

public section

universe w

namespace Module.Grassmannian

variable {A : Type*} [CommRing A] {I : Ideal A} {M : Type*} [AddCommGroup M] [Module A M]
  {k : ℕ}

/-- For a point `x` of the Grassmannian of quotients of `M ⧸ I • M` over `A ⧸ I`, the submodule of
the vectors of `M` whose class lies in `x`: the kernel of `M → (M ⧸ I • M) ⧸ x`. -/
def comapMkQ (x : Grassmannian (A ⧸ I) (M ⧸ I • (⊤ : Submodule A M)) k) : Submodule A M :=
  (x.toSubmodule.restrictScalars A).comap (I • ⊤ : Submodule A M).mkQ

/-- Unfolds `Module.Grassmannian.comapMkQ`. -/
theorem comapMkQ_def (x : Grassmannian (A ⧸ I) (M ⧸ I • (⊤ : Submodule A M)) k) :
    x.comapMkQ = (x.toSubmodule.restrictScalars A).comap (I • ⊤ : Submodule A M).mkQ :=
  (rfl)

/-- A vector lies in `x.comapMkQ` exactly when its class modulo `I • M` lies in `x`. -/
@[simp]
theorem mem_comapMkQ {x : Grassmannian (A ⧸ I) (M ⧸ I • (⊤ : Submodule A M)) k} {m : M} :
    m ∈ x.comapMkQ ↔ Submodule.Quotient.mk m ∈ x.toSubmodule :=
  Iff.rfl

/-- The kernel `x.comapMkQ` contains `I • M`. -/
theorem smul_top_le_comapMkQ (x : Grassmannian (A ⧸ I) (M ⧸ I • (⊤ : Submodule A M)) k) :
    I • ⊤ ≤ x.comapMkQ := fun m hm ↦ by
  rw [mem_comapMkQ, (Submodule.Quotient.mk_eq_zero _).2 hm]
  exact x.toSubmodule.zero_mem

/-- The image of `x.comapMkQ` in `M ⧸ I • M` is `x`, viewed as an `A`-submodule. -/
theorem map_mkQ_comapMkQ (x : Grassmannian (A ⧸ I) (M ⧸ I • (⊤ : Submodule A M)) k) :
    x.comapMkQ.map (I • ⊤ : Submodule A M).mkQ = x.toSubmodule.restrictScalars A :=
  Submodule.map_comap_eq_of_surjective (Submodule.mkQ_surjective _) _

/-- A point of the Grassmannian is determined by its kernel `x.comapMkQ`. -/
theorem comapMkQ_injective :
    Function.Injective
      (comapMkQ : Grassmannian (A ⧸ I) (M ⧸ I • (⊤ : Submodule A M)) k → Submodule A M) :=
  fun x y h ↦ Grassmannian.ext <| Submodule.restrictScalars_injective A _ _ <| by
    rw [← map_mkQ_comapMkQ x, h, map_mkQ_comapMkQ]

/-- Two points of the Grassmannian have the same kernel exactly when they are equal. -/
@[simp]
theorem comapMkQ_inj {x y : Grassmannian (A ⧸ I) (M ⧸ I • (⊤ : Submodule A M)) k} :
    x.comapMkQ = y.comapMkQ ↔ x = y :=
  comapMkQ_injective.eq_iff

/-- The kernel `x.comapMkQ` of a point `x` of the Grassmannian of `M ⧸ I • M` is finitely generated
when `M` and `I` are, since its cokernel `(M ⧸ I • M) ⧸ x` is finitely presented over `A ⧸ I`, hence
over `A`. -/
theorem fg_comapMkQ [Module.Finite A M] (hI : I.FG)
    (x : Grassmannian (A ⧸ I) (M ⧸ I • (⊤ : Submodule A M)) k) : x.comapMkQ.FG := by
  let g : M →ₗ[A] (M ⧸ I • (⊤ : Submodule A M)) ⧸ x.toSubmodule :=
    (x.toSubmodule.mkQ.restrictScalars A) ∘ₗ (I • ⊤ : Submodule A M).mkQ
  have : Module.FinitePresentation A (A ⧸ I) :=
    Module.finitePresentation_of_surjective I.mkQ I.mkQ_surjective (by rwa [Submodule.ker_mkQ])
  have := Module.finitePresentation_of_projective (A ⧸ I)
    ((M ⧸ I • (⊤ : Submodule A M)) ⧸ x.toSubmodule)
  have := Module.FinitePresentation.trans A ((M ⧸ I • (⊤ : Submodule A M)) ⧸ x.toSubmodule) (A ⧸ I)
  have hg : LinearMap.ker g = x.comapMkQ := by
    ext m
    simp [g]
  exact hg ▸ Module.FinitePresentation.fg_ker g
    ((Submodule.mkQ_surjective _).comp (Submodule.mkQ_surjective _))

section Reduction

open TensorProduct

variable {A' : Type*} [CommRing A'] [Algebra A A'] (J : Ideal A')

/-- **Points of the Grassmannian of a reduction.** For an ideal `J` of an `A`-algebra `A'`, the
points over `A' ⧸ J` of the Grassmannian of `(A' ⊗[A] M) ⧸ J` are the points over `A' ⧸ J` of the
Grassmannian of `M`, through `(A' ⊗[A] M) ⧸ J ≃ (A' ⧸ J) ⊗[A] M`. -/
noncomputable def reductionEquiv :
    G(k, (A' ⊗[A] M) ⧸ J • (⊤ : Submodule A' (A' ⊗[A] M)); A' ⧸ J) ≃
      G(k, (A' ⧸ J) ⊗[A] M; A' ⧸ J) :=
  (J.quotSMulTopBaseChangeEquiv M).grassmannianCongr

variable {J}

/-- The kernel of `y` in `A' ⊗[A] M` is the inverse image of the kernel of `reductionEquiv J y`
under the reduction map `A' ⊗[A] M → (A' ⧸ J) ⊗[A] M`. -/
@[simp]
theorem rTensor_mem_reductionEquiv
    {y : G(k, (A' ⊗[A] M) ⧸ J • (⊤ : Submodule A' (A' ⊗[A] M)); A' ⧸ J)} {z : A' ⊗[A] M} :
    (Ideal.Quotient.mkₐ A J).toLinearMap.rTensor M z ∈ (reductionEquiv J y).toSubmodule ↔
      z ∈ y.comapMkQ := by
  rw [← Ideal.quotSMulTopBaseChangeEquiv_mk, reductionEquiv,
    LinearEquiv.toSubmodule_grassmannianCongr_apply, mem_comapMkQ]
  exact (J.quotSMulTopBaseChangeEquiv M).injective.mem_set_image

/-- The kernel of `reductionEquiv J y` is spanned by the reduction of the kernel of `y`. -/
theorem toSubmodule_reductionEquiv
    (y : G(k, (A' ⊗[A] M) ⧸ J • (⊤ : Submodule A' (A' ⊗[A] M)); A' ⧸ J)) :
    (reductionEquiv J y).toSubmodule = Submodule.span (A' ⧸ J)
      ((Ideal.Quotient.mkₐ A J).toLinearMap.rTensor M '' y.comapMkQ) := by
  refine le_antisymm (fun w hw ↦ ?_) (Submodule.span_le.2 ?_)
  · obtain ⟨z, rfl⟩ := LinearMap.rTensor_surjective M
      (g := (Ideal.Quotient.mkₐ A J).toLinearMap) (Ideal.Quotient.mkₐ_surjective A J) w
    exact Submodule.subset_span ⟨z, rTensor_mem_reductionEquiv.1 hw, rfl⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact rTensor_mem_reductionEquiv.2 hz

/-- Base changing `reductionEquiv J y` along `f : A' ⧸ J → B` gives the point whose kernel is
spanned by the image of the kernel of `y` in `B ⊗[A] M`. -/
theorem toSubmodule_map_reductionEquiv {A' B : Type w} [CommRing A'] [Algebra A A'] {J : Ideal A'}
    [CommRing B] [Algebra A B] (f : (A' ⧸ J) →ₐ[A] B)
    (y : G(k, (A' ⊗[A] M) ⧸ J • (⊤ : Submodule A' (A' ⊗[A] M)); A' ⧸ J)) :
    (map f (reductionEquiv J y)).toSubmodule = Submodule.span B
      ((f.comp (Ideal.Quotient.mkₐ A J)).toLinearMap.rTensor M '' y.comapMkQ) := by
  rw [map_toSubmodule_eq_span, toSubmodule_reductionEquiv, Submodule.span_rTensor_image_span,
    ← Set.image_comp, ← LinearMap.coe_comp, ← LinearMap.rTensor_comp, ← AlgHom.comp_toLinearMap]

/-- Along an injective map `f : A' ⧸ J → B`, the kernel of `y` in `A' ⊗[A] M` is the inverse image
of the kernel of the base change of `reductionEquiv J y`. -/
theorem rTensor_mem_map_reductionEquiv_iff {A' B : Type w} [CommRing A'] [Algebra A A']
    {J : Ideal A'} [CommRing B] [Algebra A B] {f : (A' ⧸ J) →ₐ[A] B} (hf : Function.Injective f)
    {y : G(k, (A' ⊗[A] M) ⧸ J • (⊤ : Submodule A' (A' ⊗[A] M)); A' ⧸ J)} {z : A' ⊗[A] M} :
    (f.comp (Ideal.Quotient.mkₐ A J)).toLinearMap.rTensor M z ∈
      (map f (reductionEquiv J y)).toSubmodule ↔ z ∈ y.comapMkQ := by
  rw [AlgHom.comp_toLinearMap, LinearMap.rTensor_comp_apply, rTensor_mem_map_iff_of_injective hf,
    rTensor_mem_reductionEquiv]

/-- `mem_span_rTensor_image_iff` when `B → T` is surjective. -/
private theorem mem_span_rTensor_image_iff_of_surjective {A' B S T : Type w} [CommRing A']
    [CommRing B] [CommRing S] [CommRing T] [Algebra A A'] [Algebra A B] [Algebra A S] [Algebra A T]
    {φ : A' →ₐ[A] B} {θ : S →ₐ[A] T} {f : A' →ₐ[A] S} {g : B →ₐ[A] T} (h : g.comp φ = θ.comp f)
    (hf : Function.Surjective f) (hg : Function.Surjective g)
    (hker : RingHom.ker (g : B →+* T) ≤ (RingHom.ker (f : A' →+* S)).map (φ : A' →+* B))
    (N : G(k, S ⊗[A] M; S)) {z : B ⊗[A] M} :
    z ∈ Submodule.span B
        (φ.toLinearMap.rTensor M '' {w | f.toLinearMap.rTensor M w ∈ N.toSubmodule}) ↔
      g.toLinearMap.rTensor M z ∈ (map θ N).toSubmodule := by
  let W : Set (A' ⊗[A] M) := {w | f.toLinearMap.rTensor M w ∈ N.toSubmodule}
  let P := Submodule.span B (φ.toLinearMap.rTensor M '' W)
  -- `g ⊗ M` as a semilinear map.
  let G := (LinearMap.id : M →ₗ[A] M).baseChangeₛₗ (τ := g.toRingHom) g.commutes
  have hG : ⇑G = g.toLinearMap.rTensor M := LinearMap.coe_baseChangeₛₗ_id g
  have : RingHomSurjective g.toRingHom := ⟨hg⟩
  have hmap : P.map G = (map θ N).toSubmodule := by
    have hW : f.toLinearMap.rTensor M '' W = N.toSubmodule :=
      Set.image_preimage_eq _ (LinearMap.rTensor_surjective M hf)
    rw [Submodule.map_span, map_toSubmodule_eq_span, ← hW, hG, ← Set.image_comp, ← Set.image_comp,
      ← LinearMap.coe_comp, ← LinearMap.coe_comp, ← LinearMap.rTensor_comp,
      ← LinearMap.rTensor_comp, ← AlgHom.comp_toLinearMap, ← AlgHom.comp_toLinearMap, h]
  have hP : LinearMap.ker G ≤ P := by
    intro y hy
    obtain ⟨y, rfl⟩ := (rTensor_exact M (LinearMap.exact_subtype_ker_map g.toLinearMap) hg y).1
      (hG ▸ hy)
    clear hy
    induction y with
    | add y y' h h' => simpa only [map_add] using P.add_mem h h'
    | tmul b m =>
      have hle : (RingHom.ker (f : A' →+* S)).map (φ : A' →+* B) ≤
          P.comap (LinearMap.toSpanSingleton B (B ⊗[A] M) (1 ⊗ₜ m)) :=
        Ideal.map_le_iff_le_comap.2 fun a ha ↦ Submodule.subset_span
          ⟨a ⊗ₜ m, by
            have ha : f a = 0 := ha
            simp [W, ha], by simp [smul_tmul']⟩
      simpa [smul_tmul'] using hle (hker b.property)
  rw [← hmap, ← hG, ← Submodule.mem_comap, Submodule.comap_map_eq, sup_eq_left.2 hP]

/-- Let `φ : A' → B` be a map of `A`-algebras compatible with `θ : S → T` along a surjection
`A' → S` and a map `B → T`, where the kernel of `B → T` is generated by the kernel of `A' → S`. For
a point `N` of the Grassmannian of `M` over `S`, the `B`-span of the preimage of `N` in `A' ⊗[A] M`
is the preimage in `B ⊗[A] M` of the base change of `N` along `θ`. -/
theorem mem_span_rTensor_image_iff {A' B S T : Type w} [CommRing A'] [CommRing B] [CommRing S]
    [CommRing T] [Algebra A A'] [Algebra A B] [Algebra A S] [Algebra A T] {φ : A' →ₐ[A] B}
    {θ : S →ₐ[A] T} {f : A' →ₐ[A] S} {g : B →ₐ[A] T} (h : g.comp φ = θ.comp f)
    (hf : Function.Surjective f)
    (hker : RingHom.ker (g : B →+* T) ≤ (RingHom.ker (f : A' →+* S)).map (φ : A' →+* B))
    (N : G(k, S ⊗[A] M; S)) {z : B ⊗[A] M} :
    z ∈ Submodule.span B
        (φ.toLinearMap.rTensor M '' {w | f.toLinearMap.rTensor M w ∈ N.toSubmodule}) ↔
      g.toLinearMap.rTensor M z ∈ (map θ N).toSubmodule := by
  -- Factor `g` as a surjection onto its range, through which `θ` factors, and an inclusion.
  let θ' : S →ₐ[A] g.range := θ.codRestrict g.range fun s ↦ by
    obtain ⟨a, rfl⟩ := hf s
    exact ⟨φ a, DFunLike.congr_fun h a⟩
  have hker' : RingHom.ker (g.rangeRestrict : B →+* g.range) = RingHom.ker (g : B →+* T) :=
    RingHom.ker_rangeRestrict (g : B →+* T)
  rw [mem_span_rTensor_image_iff_of_surjective (g := g.rangeRestrict) (θ := θ')
    (AlgHom.ext fun a ↦ Subtype.ext (DFunLike.congr_fun h a)) hf g.rangeRestrict_surjective
    (hker'.trans_le hker) N, ← rTensor_mem_map_iff_of_injective (f := g.range.val)
    Subtype.val_injective, ← map_comp, ← LinearMap.rTensor_comp_apply, ← AlgHom.comp_toLinearMap,
    g.val_comp_rangeRestrict, θ.val_comp_codRestrict]

end Reduction

/-- The kernel `x.comapMkQ` of a point `x` of the Grassmannian of `M ⧸ I • M` embeds after base
change to any `A'` with `A' ⊗[A] I → A' ⊗[A] A` injective, since its cokernel `(M ⧸ I • M) ⧸ x` is
projective over `A ⧸ I`. -/
theorem lTensor_subtype_comapMkQ_injective {A' : Type*} [CommRing A'] [Algebra A A']
    (x : G(k, M ⧸ I • (⊤ : Submodule A M); A ⧸ I))
    (hI : Function.Injective (I.subtype.lTensor A')) :
    Function.Injective (x.comapMkQ.subtype.lTensor A') := by
  let g : M →ₗ[A] (M ⧸ I • (⊤ : Submodule A M)) ⧸ x.toSubmodule :=
    (x.toSubmodule.mkQ.restrictScalars A) ∘ₗ (I • ⊤ : Submodule A M).mkQ
  have hg : Function.Surjective g :=
    (Submodule.mkQ_surjective _).comp (Submodule.mkQ_surjective _)
  refine LinearMap.lTensor_injective_of_exact_of_projective_quotient I hI g hg _
    (Submodule.injective_subtype _) (LinearMap.exact_iff.2 ?_)
  ext m
  simp [g]

section ReductionBaseChange

open TensorProduct

variable {A' B : Type w} [CommRing A'] [Algebra A A'] [CommRing B] [Algebra A B]

/-- **Extending a point of the Grassmannian of a reduction.** A point `x` of the Grassmannian of
`M ⧸ I • M` over `A ⧸ I` extends along `A ⧸ I → A' ⧸ I A'` to a point over `A' ⧸ I A'` of the
Grassmannian of `M`. -/
noncomputable def reductionBaseChange (x : G(k, M ⧸ I • (⊤ : Submodule A M); A ⧸ I))
    (A' : Type w) [CommRing A'] [Algebra A A'] :
    G(k, (A' ⧸ I.map (algebraMap A A')) ⊗[A] M; A' ⧸ I.map (algebraMap A A')) :=
  (I.isBaseChange_mkQ_smul_top M).grassmannianEquiv _ (x.baseChange _)

variable (x : G(k, M ⧸ I • (⊤ : Submodule A M); A ⧸ I))

/-- The kernel of the extension of `x` is spanned by the tensors `1 ⊗ m` with `m` in the kernel
of `x`. -/
theorem toSubmodule_reductionBaseChange :
    (x.reductionBaseChange A').toSubmodule = Submodule.span (A' ⧸ I.map (algebraMap A A'))
      (TensorProduct.mk A (A' ⧸ I.map (algebraMap A A')) M 1 '' x.comapMkQ) := by
  have hx : (x.toSubmodule : Set (M ⧸ I • (⊤ : Submodule A M))) =
      (I • ⊤ : Submodule A M).mkQ '' x.comapMkQ := by
    rw [← Submodule.map_coe, map_mkQ_comapMkQ, Submodule.coe_restrictScalars]
  rw [reductionBaseChange, IsBaseChange.toSubmodule_grassmannianEquiv,
    toSubmodule_baseChange_eq_span, hx, Submodule.map_span, ← Set.image_comp, ← Set.image_comp]
  exact congrArg _ (Set.image_congr fun m _ ↦
    (I.isBaseChange_mkQ_smul_top M).cancelBaseChange_tmul _ 1 m)

/-- The extension of `x` to `A' ⧸ I A'` is natural in the `A`-algebra `A'`. -/
@[simp]
theorem map_reductionBaseChange (φ : A' →ₐ[A] B)
    (h : I.map (algebraMap A A') ≤ (I.map (algebraMap A B)).comap φ) :
    map (Ideal.quotientMapₐ _ φ h) (x.reductionBaseChange A') = x.reductionBaseChange B := by
  ext : 1
  rw [map_toSubmodule_eq_span, toSubmodule_reductionBaseChange, toSubmodule_reductionBaseChange,
    Submodule.span_rTensor_image_span, ← Set.image_comp]
  exact congrArg _ (Set.image_congr fun m _ ↦ by simp)

/-- `reductionEquiv` sends `y` to the extension of `x` exactly when the kernel of `y` in
`A' ⊗[A] M` is the base change of the kernel of `x` in `M`. -/
theorem reductionEquiv_eq_reductionBaseChange_iff
    {y : G(k, (A' ⊗[A] M) ⧸ I.map (algebraMap A A') • (⊤ : Submodule A' (A' ⊗[A] M));
      A' ⧸ I.map (algebraMap A A'))} :
    reductionEquiv _ y = x.reductionBaseChange A' ↔ y.comapMkQ = x.comapMkQ.baseChange A' := by
  -- The base change of the kernel of `x` has the same span in `(A' ⧸ I A') ⊗[A] M` as the kernel.
  have hspan : Submodule.span (A' ⧸ I.map (algebraMap A A'))
      ((Ideal.Quotient.mkₐ A (I.map (algebraMap A A'))).toLinearMap.rTensor M ''
        x.comapMkQ.baseChange A') = (x.reductionBaseChange A').toSubmodule := by
    rw [toSubmodule_reductionBaseChange, Submodule.baseChange_eq_span,
      Submodule.span_rTensor_image_span, Submodule.map_coe, ← Set.image_comp]
    exact congrArg _ (Set.image_congr fun m _ ↦ by simp)
  have hle : I.map (algebraMap A A') • (⊤ : Submodule A' (A' ⊗[A] M)) ≤
      x.comapMkQ.baseChange A' := by
    rw [← Submodule.baseChange_top, ← Submodule.baseChange_smul]
    exact Submodule.baseChange_mono A' x.smul_top_le_comapMkQ
  refine ⟨fun h ↦ ?_, fun h ↦ Grassmannian.ext ?_⟩
  · ext z
    rw [← rTensor_mem_reductionEquiv, h, ← hspan, Ideal.rTensor_mkₐ_mem_span_image_iff hle]
  · rw [toSubmodule_reductionEquiv, h, hspan]

/-- Read in `A' ⊗[A] M`, the kernel of the extension of `x` is the base change of the kernel of
`x` in `M`. -/
@[simp]
theorem comapMkQ_reductionEquiv_symm_reductionBaseChange :
    ((reductionEquiv _).symm (x.reductionBaseChange A')).comapMkQ = x.comapMkQ.baseChange A' :=
  x.reductionEquiv_eq_reductionBaseChange_iff.1 (Equiv.apply_symm_apply _ _)

end ReductionBaseChange

end Module.Grassmannian

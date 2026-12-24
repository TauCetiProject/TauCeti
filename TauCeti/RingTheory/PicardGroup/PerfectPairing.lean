/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PicardGroup
import TauCeti.RingTheory.PicardGroup.Contraction

/-!
# Perfect semilinear pairings of invertible modules

Let `σ : R → S` be a homomorphism of commutative semirings, `M` and `P` modules over `S` and `N` an
invertible module over `R`. A pairing `b : M → N → P`, linear in the first argument and
`σ`-semilinear in the second, is perfect when `x ↦ b x` is a bijection from `M` onto the
`σ`-semilinear maps `N → P`. Two other descriptions are given here.

* If `σ` is an isomorphism, the pairing is also a linear map `M ⊗ N' → P`, where `N'` is `N` with
  its scalars transported along `σ`, and `b` is perfect if and only if this map is an isomorphism
  (`LinearMap.bijective_iff_bijective_lift`). Here `N'` may be any `S`-module with a semilinear
  equivalence `N ≃ N'`.
* If `M` and `P` are invertible as well, then `b` is perfect if and only if its values span `P`
  (`LinearMap.bijective_iff_span_eq_top`).

If `M` is invertible and `b` is perfect, then `P` is invertible
(`LinearMap.invertible_of_bijective`).

For `σ` the involution of a ring with involution, these are the perfect sesquilinear forms on
invertible modules, with values in an invertible module.

## Main results

* `Module.Invertible.of_semilinearEquiv`: a module semilinearly equivalent to an invertible module
  is invertible.
* `Module.Invertible.bijective_lift_id`: evaluation `Hom(N, P) ⊗ N → P` is bijective for `N`
  invertible.
* `LinearMap.bijective_iff_bijective_lift`, `LinearMap.bijective_iff_span_eq_top`: the two
  descriptions of perfect pairings.
-/

public section

open Module TensorProduct

universe uS uN

section Semilinear

variable {R S : Type*} [CommSemiring R] [CommSemiring S] {σ : R →+* S} {τ : S →+* R}
  [RingHomInvPair σ τ] [RingHomInvPair τ σ]
  {N N' : Type*} [AddCommMonoid N] [Module R N] [AddCommMonoid N'] [Module S N']

/-- A module that is semilinearly equivalent to an invertible module, along an isomorphism of
rings, is invertible. -/
theorem Module.Invertible.of_semilinearEquiv [Module.Invertible R N] (c : N ≃ₛₗ[σ] N') :
    Module.Invertible S N' := by
  let e : R ≃ₛₗ[σ] S := .ofLinearMap σ.toSemilinearMap τ.toSemilinearMap
    (LinearMap.ext fun x ↦ RingHomInvPair.comp_apply_eq₂ (σ := σ) (σ' := τ))
    (LinearMap.ext fun x ↦ RingHomInvPair.comp_apply_eq (σ := σ) (σ' := τ))
  let d : Dual R N ≃ₛₗ[σ] Dual S N' := c.arrowCongr e
  -- The contraction of `N'` is that of `N`, transported along `c` and `σ`.
  have h : (contractLeft S N').comp (TensorProduct.congr d c).toLinearMap =
      e.toLinearMap.comp (contractLeft R N) :=
    TensorProduct.ext' fun f x ↦ by simp [d]
  refine ⟨(Function.Bijective.of_comp_iff _ (TensorProduct.congr d c).bijective).1 ?_⟩
  rw [show contractLeft S N' ∘ TensorProduct.congr d c = e ∘ contractLeft R N from
    funext fun z ↦ LinearMap.congr_fun h z]
  exact e.bijective.comp Module.Invertible.bijective

end Semilinear

namespace Module.Invertible

variable {R : Type*} [CommSemiring R] (N P : Type*) [AddCommMonoid N] [Module R N]
  [AddCommMonoid P] [Module R P]

/-- For an invertible module `N`, evaluation `Hom(N, P) ⊗ N → P`, `f ⊗ y ↦ f y`, is bijective. -/
theorem bijective_lift_id [Module.Invertible R N] :
    Function.Bijective (TensorProduct.lift (LinearMap.id : (N →ₗ[R] P) →ₗ[R] N →ₗ[R] P)) := by
  obtain ⟨s, hs⟩ := exists_finset_sum_apply_eq_one (R := R) (M := N)
  constructor
  · -- `φ y • t = φ (·) • ev t ⊗ y`, since this holds for `t = f ⊗ z`.
    have key (φ : Dual R N) (y : N) (t : (N →ₗ[R] P) ⊗[R] N) :
        φ y • t = φ.smulRight (TensorProduct.lift .id t) ⊗ₜ y := by
      induction t using TensorProduct.inductionOn with
      | tmul f z =>
        rw [← TensorProduct.tmul_smul, apply_smul_comm, TensorProduct.tmul_smul,
          TensorProduct.smul_tmul']
        congr 1
        ext x
        rw [LinearMap.smul_apply, LinearMap.smulRight_apply, TensorProduct.lift.tmul,
          LinearMap.id_apply, ← map_smul, apply_smul_comm, map_smul]
      | add t t' h h' =>
        rw [smul_add, h, h', map_add, ← TensorProduct.add_tmul]
        congr 1
        ext x
        simp
    intro t t' h
    rw [← one_smul R t, ← one_smul R t', ← hs, Finset.sum_smul, Finset.sum_smul]
    exact Finset.sum_congr rfl fun q _ ↦ by rw [key, key, h]
  · intro w
    exact ⟨∑ q ∈ s, q.1.smulRight w ⊗ₜ q.2, by simp [← Finset.sum_smul, hs]⟩

end Module.Invertible

namespace LinearMap

variable {R S : Type*} [CommSemiring R] [CommSemiring S] {σ : R →+* S}
  {M N P : Type*} [AddCommMonoid M] [Module S M] [AddCommMonoid N] [Module R N]
  [AddCommMonoid P] [Module S P]

section Lift

variable {N' : Type*} [AddCommMonoid N'] [Module S N']

/-- A bilinear pairing `b : M → N' → P` with `N'` invertible is perfect if and only if the linear
map `M ⊗ N' → P`, `x ⊗ y ↦ b x y`, is an isomorphism. -/
theorem bijective_lift_iff [Module.Invertible S N'] (b : M →ₗ[S] N' →ₗ[S] P) :
    Function.Bijective (TensorProduct.lift b) ↔ Function.Bijective b := by
  have h : TensorProduct.lift b = (TensorProduct.lift .id).comp (b.rTensor N') :=
    TensorProduct.ext' fun x y ↦ by simp
  rw [h, LinearMap.coe_comp,
    Function.Bijective.of_comp_iff' (Module.Invertible.bijective_lift_id N' P),
    Module.Invertible.rTensor_bijective_iff]

/-- A pairing `b : M → N → P` with `N` invertible, linear in the first argument and semilinear in
the second, is perfect if and only if the linear map `M ⊗ N' → P`, `x ⊗ c y ↦ b x y`, is an
isomorphism. Here `c : N ≃ N'` is a semilinear equivalence, so that `N'` is `N` with its scalars
transported. -/
theorem bijective_iff_bijective_lift {τ : S →+* R} [RingHomInvPair σ τ] [RingHomInvPair τ σ]
    [Module.Invertible R N] (b : M →ₗ[S] N →ₛₗ[σ] P) (c : N ≃ₛₗ[σ] N') :
    Function.Bijective b ↔
      Function.Bijective (TensorProduct.lift (b.compl₂ (c.symm : N' →ₛₗ[τ] N))) := by
  have := Module.Invertible.of_semilinearEquiv c
  -- Precomposition with `c` identifies semilinear maps out of `N` with linear maps out of `N'`.
  have hc : ⇑(b.compl₂ (c.symm : N' →ₛₗ[τ] N)) = c.arrowCongr (.refl S P) ∘ b := by
    ext x y
    simp
  rw [bijective_lift_iff, hc, Function.Bijective.of_comp_iff' (LinearEquiv.bijective _)]

end Lift

/-- Extension of scalars along `σ : R → S`: every semilinear map out of `N` factors uniquely
through a semilinear map `c` from `N` to an `S`-module `N'` spanned by the image of `c`, and `N'`
is invertible if `N` is. -/
private theorem exists_extendScalars {R : Type*} {S : Type uS} [CommSemiring R] [CommSemiring S]
    (σ : R →+* S) (N : Type uN) (P : Type*) [AddCommMonoid N] [Module R N]
    [Module.Invertible R N] [AddCommMonoid P] [Module S P] :
    ∃ (N' : Type max uS uN) (_ : AddCommMonoid N') (_ : Module S N') (_ : Module.Invertible S N')
      (c : N →ₛₗ[σ] N'), Submodule.span S (Set.range c) = ⊤ ∧
        ∀ f : N →ₛₗ[σ] P, ∃ g : N' →ₗ[S] P, g.comp c = f := by
  let _ : Algebra R S := σ.toAlgebra
  let _ : Module R P := Module.compHom P σ
  -- `R` acts on `P` through `σ` by definition of `Module.compHom`, so this is `mul_smul` in `P`.
  have : IsScalarTower R S P := ⟨fun r s x ↦ mul_smul (σ r) s x⟩
  let c : N →ₛₗ[σ] S ⊗[R] N :=
    { toFun y := 1 ⊗ₜ y
      map_add' := TensorProduct.tmul_add _
      map_smul' r y := by
        rw [← TensorProduct.smul_tmul, TensorProduct.smul_tmul', Algebra.smul_def,
          RingHom.algebraMap_toAlgebra, smul_eq_mul] }
  refine ⟨S ⊗[R] N, _, _, inferInstance, c, ?_, fun f ↦ ?_⟩
  · refine eq_top_iff.2 fun z _ ↦ ?_
    induction z using TensorProduct.inductionOn with
    | tmul s y =>
      have h : s ⊗ₜ[R] y = s • c y := by simp [c, TensorProduct.smul_tmul']
      exact h ▸ Submodule.smul_mem _ s (Submodule.subset_span ⟨y, rfl⟩)
    | add z z' hz hz' => exact add_mem (hz trivial) (hz' trivial)
  · -- Again by definition of `Module.compHom`, a semilinear map `N → P` is `R`-linear.
    let f' : N →ₗ[R] P := { f with map_smul' r y := f.map_smulₛₗ r y }
    refine ⟨f'.liftBaseChange S, LinearMap.ext fun y ↦ ?_⟩
    exact (f'.liftBaseChange_tmul S 1 y).trans (one_smul S _)

variable {b : M →ₗ[S] N →ₛₗ[σ] P}

/-- A pairing `b : M → N → P` with `N` invertible gives a linear map `M ⊗ N' → P`, where `N'` is
`N` with its scalars extended along `σ`. The values of `b` span the range of this map, and `b` is
perfect if and only if the map is an isomorphism. -/
private theorem exists_bijective_iff_bijective {S : Type uS} [CommSemiring S] {σ : R →+* S}
    [Module S M] {N : Type uN} [AddCommMonoid N] [Module R N] [Module S P] [Module.Invertible R N]
    (b : M →ₗ[S] N →ₛₗ[σ] P) :
    ∃ (N' : Type max uS uN) (_ : AddCommMonoid N') (_ : Module S N') (_ : Module.Invertible S N')
      (g : M ⊗[S] N' →ₗ[S] P), (Function.Bijective b ↔ Function.Bijective g) ∧
        LinearMap.range g = Submodule.span S {z | ∃ x y, b x y = z} := by
  obtain ⟨N', _, _, _, c, hc, hf⟩ := exists_extendScalars σ N P
  -- Composition with `c` identifies linear maps out of `N'` with semilinear maps out of `N`.
  let e : (N' →ₗ[S] P) ≃ₗ[S] (N →ₛₗ[σ] P) :=
    .ofBijective (LinearMap.lcompₛₗ (R₅ := S) (P := P) (σ₂₃ := .id S) c)
      ⟨fun f g h ↦ LinearMap.ext_on_range hc fun y ↦ LinearMap.congr_fun h y, hf⟩
  have he (x : M) (y : N) : e.symm (b x) (c y) = b x y :=
    LinearMap.congr_fun (e.apply_symm_apply (b x)) y
  refine ⟨N', _, _, inferInstance, TensorProduct.lift (e.symm.toLinearMap.comp b), ?_, ?_⟩
  · rw [bijective_lift_iff, LinearMap.coe_comp]
    exact (Function.Bijective.of_comp_iff' e.symm.bijective b).symm
  · refine le_antisymm ?_ (Submodule.span_le.2 ?_)
    · rw [LinearMap.range_eq_map, ← TensorProduct.map₂_mk_top_top_eq_top, ← hc,
        ← Submodule.span_univ, Submodule.map₂_span_span, Submodule.map_span, Submodule.span_le]
      rintro _ ⟨_, ⟨x, -, _, ⟨y, rfl⟩, rfl⟩, rfl⟩
      exact Submodule.subset_span ⟨x, y, by simp [he]⟩
    · rintro _ ⟨x, y, rfl⟩
      exact ⟨x ⊗ₜ c y, by simp [he]⟩

/-- If two invertible modules `M` and `N` are perfectly paired with values in `P`, then `P` is
invertible: it is isomorphic to `M ⊗ N'`, where `N'` is `N` with its scalars extended. -/
theorem invertible_of_bijective [Module.Invertible S M] [Module.Invertible R N]
    (hb : Function.Bijective b) : Module.Invertible S P := by
  obtain ⟨_, _, _, _, g, hg, -⟩ := exists_bijective_iff_bijective b
  exact .congr (.ofBijective g (hg.1 hb))

/-- The values of a perfect pairing `b : M → N → P` with `N` invertible span `P`. -/
theorem span_eq_top_of_bijective [Module.Invertible R N] (hb : Function.Bijective b) :
    Submodule.span S {z | ∃ x y, b x y = z} = ⊤ := by
  obtain ⟨_, _, _, _, g, hg, hrange⟩ := exists_bijective_iff_bijective b
  exact hrange ▸ LinearMap.range_eq_top.2 (hg.1 hb).2

/-- **Perfect pairings of invertible modules.** A pairing `b : M → N → P` of invertible modules,
linear in the first argument and semilinear in the second, is perfect, in the sense that every
semilinear map `N → P` is `b x` for a unique `x`, if and only if its values span `P`. -/
theorem bijective_iff_span_eq_top [Module.Invertible S M] [Module.Invertible R N]
    [Module.Invertible S P] :
    Function.Bijective b ↔ Submodule.span S {z | ∃ x y, b x y = z} = ⊤ := by
  refine ⟨span_eq_top_of_bijective, fun hb ↦ ?_⟩
  obtain ⟨_, _, _, _, g, hg, hrange⟩ := exists_bijective_iff_bijective b
  exact hg.2 <| Module.Invertible.bijective_of_surjective <|
    LinearMap.range_eq_top.1 (hrange.trans hb)

end LinearMap

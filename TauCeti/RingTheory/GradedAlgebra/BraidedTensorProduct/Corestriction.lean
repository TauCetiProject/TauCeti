/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.GradedAlgebra.BraidedTensorProduct.Normality

import TauCeti.Algebra.Algebra.Hom.Translation

/-!
# Corestriction of braided coactions and split homomorphisms of braided bialgebras

Let `ρ : H → H ⊗_χ C` be a graded algebra homomorphism, for instance a braided coaction or, for
`C = H`, a braided coproduct. A graded algebra homomorphism `π : C → B` gives the homomorphism
`(id ⊗ π) ρ : H → H ⊗_χ B`, the corestriction of `ρ` along `π`. If `ρ` is coassociative and counital
and `π` commutes with the coproducts and the counits, then the corestriction is coassociative and
counital.

For a homomorphism `π : H → B` of braided bialgebras and the coproduct `Δ` of `H`, let `K` be the
algebra of coinvariants of the coaction `(id ⊗ π) Δ`, and let `γ : B → H` be a homomorphism of
comodule algebras. If the base is a commutative ring, `B` is flat and there is an additive height
`G → ℕ` such that every piece of `B` of height zero consists of scalars, then `x ⊗ b ↦ x * γ b` is a
bijection `K ⊗ B → H`.

Let `K₊` be the set of elements of `K` which `π` sends to zero, and let `H` be a ring. Whenever
`K ⊗ B → H` is surjective and `π γ` is injective, the kernel of `π` is `K₊ H`. If `B` is generated
by primitive elements, then `π γ` is bijective, so `π` is surjective. If moreover `K ⊗ B → H` is
surjective, these elements are homogeneous and the values of `χ` at their degrees are units, then
the kernel of `π` is `H K₊` too. In this sense `K → H → B` is an exact sequence with `K` normal in
`H`.

## Main definitions

* `GradedAlgHom.corestrict`: the homomorphism `(id ⊗ π) ρ`.

## Main results

* `GradedAlgHom.corestrict_coassoc` and `GradedAlgHom.augmentRight_comp_corestrict`: the
  corestriction of a coaction is a coaction.
* `GradedAlgHom.coinvariantsMul_corestrict_bijective`: the bijection `K ⊗ B → H`.
* `GradedAlgHom.surjective_of_corestrict_comp_eq`: the surjectivity of `π`.
* `GradedAlgHom.bijective_comp_of_corestrict_comp_eq`: the bijectivity of `π γ`.
* `GradedAlgHom.coinvariants_corestrict_inf_ker_mul_top` and
  `GradedAlgHom.top_mul_coinvariants_corestrict_inf_ker`: `K₊ H = ker π = H K₊`.

## References

* S. D. Lentner, *A Frobenius homomorphism for Lusztig's quantum groups for arbitrary roots of
  unity*, Commun. Contemp. Math. 18 (2016), arXiv:1406.0865, §6, for the sequence of
  quantum groups to which this applies.
-/

public section

open TauCeti TauCeti.BraidedTensorProduct
open scoped TensorProduct

noncomputable section

namespace GradedAlgHom

section Corestrict

variable {R G H C B : Type*} [CommSemiring R] [AddCommMonoid G] [DecidableEq G]
  [Semiring H] [Algebra R H] [Semiring C] [Algebra R C] [Semiring B] [Algebra R B]
  {ℋ : G → Submodule R H} [GradedAlgebra ℋ] {𝒞 : G → Submodule R C} [GradedAlgebra 𝒞]
  {ℬ : G → Submodule R B} [GradedAlgebra ℬ] {χ : AddChar G (AddChar G R)}
  (ρ : ℋ →ₐᵍ[R] grading ℋ 𝒞 χ) (π : 𝒞 →ₐᵍ[R] ℬ)

/-- The corestriction `(id ⊗ π) ρ : H → H ⊗_χ B` of a graded algebra homomorphism
`ρ : H → H ⊗_χ C`, for instance a braided coaction, along a graded algebra homomorphism
`π : C → B`. -/
def corestrict : ℋ →ₐᵍ[R] grading ℋ ℬ χ :=
  (mapGraded χ (.id R ℋ) π).comp ρ

theorem corestrict_def : ρ.corestrict π = (mapGraded χ (.id R ℋ) π).comp ρ := (rfl)

@[simp]
theorem corestrict_apply (x : H) : ρ.corestrict π x = mapGraded χ (.id R ℋ) π (ρ x) := by
  rw [corestrict_def, comp_apply]

@[simp]
theorem corestrict_id : ρ.corestrict (.id R 𝒞) = ρ := by
  rw [corestrict_def, mapGraded_id, id_comp]

theorem corestrict_corestrict {D : Type*} [Semiring D] [Algebra R D] {𝒟 : G → Submodule R D}
    [GradedAlgebra 𝒟] (σ : ℬ →ₐᵍ[R] 𝒟) :
    (ρ.corestrict π).corestrict σ = ρ.corestrict (σ.comp π) := by
  rw [corestrict_def, corestrict_def, corestrict_def, ← comp_assoc, ← mapGraded_comp, id_comp]

variable {ρ π}

/-- If `ρ` is coassociative with respect to `Δ` and `π` commutes with `Δ` and `Δ'`, then the
corestriction of `ρ` along `π` is coassociative with respect to `Δ'`. -/
theorem corestrict_coassoc {Δ : 𝒞 →ₐᵍ[R] grading 𝒞 𝒞 χ} {Δ' : ℬ →ₐᵍ[R] grading ℬ ℬ χ}
    (hρ : ((assocGraded ℋ 𝒞 𝒞 χ).comp (mapGraded χ ρ (.id R 𝒞))).comp ρ =
      (mapGraded χ (.id R ℋ) Δ).comp ρ)
    (hπ : (mapGraded χ π π).comp Δ = Δ'.comp π) :
    ((assocGraded ℋ ℬ ℬ χ).comp (mapGraded χ (ρ.corestrict π) (.id R ℬ))).comp (ρ.corestrict π) =
      (mapGraded χ (.id R ℋ) Δ').comp (ρ.corestrict π) := by
  have h1 : (mapGraded χ (ρ.corestrict π) (.id R ℬ)).comp (mapGraded χ (.id R ℋ) π) =
      (mapGraded χ (mapGraded χ (.id R ℋ) π) π).comp (mapGraded χ ρ (.id R 𝒞)) := by
    rw [← mapGraded_comp, ← mapGraded_comp, corestrict_def, comp_id, comp_id, id_comp]
  have h2 : (mapGraded χ (.id R ℋ) (mapGraded χ π π)).comp (mapGraded χ (.id R ℋ) Δ) =
      (mapGraded χ (.id R ℋ) Δ').comp (mapGraded χ (.id R ℋ) π) := by
    rw [← mapGraded_comp, ← mapGraded_comp, hπ]
  calc ((assocGraded ℋ ℬ ℬ χ).comp (mapGraded χ (ρ.corestrict π) (.id R ℬ))).comp (ρ.corestrict π)
      = ((assocGraded ℋ ℬ ℬ χ).comp ((mapGraded χ (ρ.corestrict π) (.id R ℬ)).comp
          (mapGraded χ (.id R ℋ) π))).comp ρ := by simp only [corestrict_def, comp_assoc]
    _ = (((assocGraded ℋ ℬ ℬ χ).comp (mapGraded χ (mapGraded χ (.id R ℋ) π) π)).comp
          (mapGraded χ ρ (.id R 𝒞))).comp ρ := by simp only [h1, comp_assoc]
    _ = (mapGraded χ (.id R ℋ) (mapGraded χ π π)).comp
          (((assocGraded ℋ 𝒞 𝒞 χ).comp (mapGraded χ ρ (.id R 𝒞))).comp ρ) := by
      simp only [assocGraded_comp_mapGraded, comp_assoc]
    _ = ((mapGraded χ (.id R ℋ) (mapGraded χ π π)).comp (mapGraded χ (.id R ℋ) Δ)).comp ρ := by
      rw [hρ, comp_assoc]
    _ = (mapGraded χ (.id R ℋ) Δ').comp (ρ.corestrict π) := by
      rw [h2, corestrict_def, comp_assoc]

/-- Applying an augmentation of the first factor to the corestriction of `ρ` along `π` is `π` after
applying it to `ρ`. -/
theorem augmentLeft_corestrict {ε : H →ₐ[R] R} (hε : ∀ ⦃g a⦄, g ≠ 0 → a ∈ ℋ g → ε a = 0) (x : H) :
    augmentLeft ℋ ℬ χ ε hε (ρ.corestrict π x) = π (augmentLeft ℋ 𝒞 χ ε hε (ρ x)) := by
  rw [corestrict_apply]
  exact augmentLeft_mapGraded χ hε hε (AlgHom.comp_id ε) π (ρ x)

/-- If `ρ` is counital for `ε` and `ε' π = ε`, then the corestriction of `ρ` along `π` is counital
for `ε'`. -/
theorem augmentRight_comp_corestrict {ε : C →ₐ[R] R}
    (hε : ∀ ⦃g c⦄, g ≠ 0 → c ∈ 𝒞 g → ε c = 0) {ε' : B →ₐ[R] R}
    (hε' : ∀ ⦃g b⦄, g ≠ 0 → b ∈ ℬ g → ε' b = 0) (hπε : ε'.comp π.toAlgHom = ε)
    (hρ : (augmentRight ℋ 𝒞 χ ε hε).comp ρ.toAlgHom = AlgHom.id R H) :
    (augmentRight ℋ ℬ χ ε' hε').comp (ρ.corestrict π).toAlgHom = AlgHom.id R H := by
  rw [← hρ]
  refine AlgHom.ext fun x ↦ ?_
  rw [AlgHom.comp_apply, AlgHom.comp_apply, coe_toAlgHom, coe_toAlgHom, corestrict_apply,
    augmentRight_mapGraded χ hε hε' (.id R ℋ) hπε, id_apply]

end Corestrict

section Bialgebra

variable {R G H B : Type*} [AddCommMonoid G] [DecidableEq G]

/-- Let `Δ : H → H ⊗_χ H` be a graded algebra homomorphism with left counit `ε`, and let
`π : H → B` be a graded algebra homomorphism. Then `π x = ε x` for every coinvariant `x` of
`(id ⊗ π) Δ`. -/
theorem map_eq_algebraMap_of_mem_coinvariants_corestrict [CommSemiring R] [Semiring H] [Algebra R H]
    [Semiring B] [Algebra R B] {ℋ : G → Submodule R H} [GradedAlgebra ℋ] {ℬ : G → Submodule R B}
    [GradedAlgebra ℬ] {χ : AddChar G (AddChar G R)} {Δ : ℋ →ₐᵍ[R] grading ℋ ℋ χ} {π : ℋ →ₐᵍ[R] ℬ}
    {ε : H →ₐ[R] R} (hε : ∀ ⦃g a⦄, g ≠ 0 → a ∈ ℋ g → ε a = 0)
    (hΔ : (augmentLeft ℋ ℋ χ ε hε).comp Δ.toAlgHom = AlgHom.id R H) {x : H}
    (hx : x ∈ (Δ.corestrict π).coinvariants) : π x = algebraMap R B (ε x) := by
  have h : augmentLeft ℋ ℋ χ ε hε (Δ x) = x := by
    simpa only [AlgHom.comp_apply, coe_toAlgHom, AlgHom.id_apply] using DFunLike.congr_fun hΔ x
  have h' := augmentLeft_corestrict (ρ := Δ) (π := π) hε x
  rw [h, (Δ.corestrict π).mem_coinvariants_iff.mp hx, augmentLeft_tmul] at h'
  rw [← h', Algebra.algebraMap_eq_smul_one]

/-- Let `ρ : H → H ⊗_χ C` be a graded algebra homomorphism over a commutative ring, coassociative
with respect to `Δ : C → C ⊗_χ C` and with right counit `ε : C → R`, let `Δ' : B → B ⊗_χ B` be a
graded algebra homomorphism with left counit `ε' : B → R`, and let `π : C → B` be a graded algebra
homomorphism with `(π ⊗ π) Δ = Δ' π` and `ε' π = ε`. The counits vanish on every piece of nonzero
degree. Let `γ : B → H` be a graded algebra homomorphism with `(id ⊗ π) ρ γ = (γ ⊗ id) Δ'`. Suppose
that `B` is flat, and that `ht` is an additive function from the degrees to `ℕ` such that every
piece of `B` of height zero consists of scalars. Then `x ⊗ b ↦ x * γ b` is a bijection from the
tensor product of the coinvariants of `(id ⊗ π) ρ` with `B` onto `H`. -/
theorem coinvariantsMul_corestrict_bijective {C : Type*} [CommRing R] [Semiring H] [Algebra R H]
    [Semiring C] [Algebra R C] [Semiring B] [Algebra R B] [Module.Flat R B]
    {ℋ : G → Submodule R H} [GradedAlgebra ℋ] {𝒞 : G → Submodule R C} [GradedAlgebra 𝒞]
    {ℬ : G → Submodule R B} [GradedAlgebra ℬ] {χ : AddChar G (AddChar G R)}
    {ρ : ℋ →ₐᵍ[R] grading ℋ 𝒞 χ} {Δ : 𝒞 →ₐᵍ[R] grading 𝒞 𝒞 χ} {Δ' : ℬ →ₐᵍ[R] grading ℬ ℬ χ}
    {π : 𝒞 →ₐᵍ[R] ℬ} {γ : ℬ →ₐᵍ[R] ℋ}
    {ε : C →ₐ[R] R} (hε : ∀ ⦃g c⦄, g ≠ 0 → c ∈ 𝒞 g → ε c = 0)
    {ε' : B →ₐ[R] R} (hε' : ∀ ⦃g b⦄, g ≠ 0 → b ∈ ℬ g → ε' b = 0)
    (hρ : ((assocGraded ℋ 𝒞 𝒞 χ).comp (mapGraded χ ρ (.id R 𝒞))).comp ρ =
      (mapGraded χ (.id R ℋ) Δ).comp ρ)
    (hρε : (augmentRight ℋ 𝒞 χ ε hε).comp ρ.toAlgHom = AlgHom.id R H)
    (hΔ' : (augmentLeft ℬ ℬ χ ε' hε').comp Δ'.toAlgHom = AlgHom.id R B)
    (hπ : (mapGraded χ π π).comp Δ = Δ'.comp π) (hπε : ε'.comp π.toAlgHom = ε)
    (hγ : (ρ.corestrict π).comp γ = (mapGraded χ γ (.id R ℬ)).comp Δ')
    (ht : G →+ ℕ) (hconn : ∀ g, ht g = 0 → ∀ b ∈ ℬ g, b ∈ (1 : Submodule R B)) :
    Function.Bijective ((ρ.corestrict π).coinvariantsMul γ) :=
  coinvariantsMul_bijective _ γ ht hε' hΔ' hconn hγ (corestrict_coassoc hρ hπ)
    (augmentRight_comp_corestrict hε hε' hπε hρε)

variable [CommSemiring R] [Ring H] [Algebra R H] [Semiring B] [Algebra R B]
  {ℋ : G → Submodule R H} [GradedAlgebra ℋ] {ℬ : G → Submodule R B} [GradedAlgebra ℬ]
  {χ : AddChar G (AddChar G R)} {Δ : ℋ →ₐᵍ[R] grading ℋ ℋ χ} {π : ℋ →ₐᵍ[R] ℬ} {γ : ℬ →ₐᵍ[R] ℋ}
  {ε : H →ₐ[R] R} (hε : ∀ ⦃g a⦄, g ≠ 0 → a ∈ ℋ g → ε a = 0)
  (hΔ : (augmentLeft ℋ ℋ χ ε hε).comp Δ.toAlgHom = AlgHom.id R H)
  (hsurj : Function.Surjective ((Δ.corestrict π).coinvariantsMul γ))

include hΔ hsurj in
/-- **Exactness.** Let `Δ : H → H ⊗_χ H` be a graded algebra homomorphism with a left counit `ε`
that vanishes on every piece of nonzero degree, let `π : H → B` and `γ : B → H` be graded algebra
homomorphisms with `π γ` injective, and let `K` be the algebra of coinvariants of `(id ⊗ π) Δ`. If
`K ⊗ B → H`, `x ⊗ b ↦ x * γ b`, is surjective, then `ker π = K₊ H`, where `K₊` is the set of
elements of `K` which `π` sends to zero. -/
theorem coinvariants_corestrict_inf_ker_mul_top (hinj : Function.Injective (π.comp γ)) :
    (Subalgebra.toSubmodule (Δ.corestrict π).coinvariants ⊓ π.toAlgHom.toLinearMap.ker) * ⊤ =
      π.toAlgHom.toLinearMap.ker :=
  coinvariants_inf_ker_mul_top _ γ π hsurj
    (fun x hx ↦ ⟨ε x, map_eq_algebraMap_of_mem_coinvariants_corestrict hε hΔ hx⟩) hinj

variable {Δ' : ℬ →ₐᵍ[R] grading ℬ ℬ χ}
  (hγ : (Δ.corestrict π).comp γ = (mapGraded χ γ (.id R ℬ)).comp Δ') {I : Type*} {e : I → B}
  (hgen : Algebra.adjoin R (Set.range e) = ⊤)
  (hprim : ∀ i, Δ' (e i) = tmul ℬ ℬ χ (e i) 1 + tmul ℬ ℬ χ 1 (e i))

include hγ hprim in
private theorem corestrict_apply_map_generator (i : I) :
    Δ.corestrict π (γ (e i)) = tmul ℋ ℬ χ (γ (e i)) 1 + tmul ℋ ℬ χ 1 (e i) := by
  rw [← comp_apply, hγ, comp_apply, hprim, map_add, mapGraded_tmul, mapGraded_tmul, map_one,
    id_apply, map_one]

include hε hγ hgen hprim in
/-- Let `Δ : H → H ⊗_χ H`, `π : H → B` and `γ : B → H` be graded algebra homomorphisms with
`(id ⊗ π) Δ γ = (γ ⊗ id) Δ'`, and suppose that `H` has an algebra homomorphism `ε` to the base that
vanishes on every piece of nonzero degree. If `B` is generated as an algebra by elements `e i` with
`Δ' (e i) = e i ⊗ 1 + 1 ⊗ e i`, then `π` is surjective. Here `ε` need not be a counit for `Δ`. -/
theorem surjective_of_corestrict_comp_eq : Function.Surjective π := by
  rw [← coe_toAlgHom, ← AlgHom.range_eq_top, eq_top_iff, ← hgen, Algebra.adjoin_le_iff]
  rintro _ ⟨i, rfl⟩
  have h := augmentLeft_corestrict (ρ := Δ) (π := π) hε (γ (e i))
  rw [corestrict_apply_map_generator hγ hprim, map_add, augmentLeft_tmul, augmentLeft_tmul,
    map_one, one_smul, ← map_one π, ← map_smul] at h
  -- `h` writes `π (r • 1) + e i` as a value of `π`, and `H` is a ring.
  refine (AlgHom.mem_range _).mpr
    ⟨-(ε (γ (e i)) • 1) + augmentLeft ℋ ℋ χ ε hε (Δ (γ (e i))), ?_⟩
  rw [coe_toAlgHom, map_add, ← h, ← add_assoc, ← map_add, neg_add_cancel, map_zero, zero_add]

include hΔ hγ hgen hprim in
/-- Let `Δ : H → H ⊗_χ H` be a graded algebra homomorphism with a left counit that vanishes on every
piece of nonzero degree, and let `π : H → B` and `γ : B → H` be graded algebra homomorphisms with
`(id ⊗ π) Δ γ = (γ ⊗ id) Δ'`. If `B` is generated as an algebra by elements `e i` with
`Δ' (e i) = e i ⊗ 1 + 1 ⊗ e i`, then `π γ` is bijective. -/
theorem bijective_comp_of_corestrict_comp_eq : Function.Bijective (π.comp γ) := by
  have h (i : I) : (π.comp γ).toAlgHom (e i) = e i + algebraMap R B (ε (γ (e i))) := by
    have hx : augmentLeft ℋ ℋ χ ε hε (Δ (γ (e i))) = γ (e i) := by
      simpa only [AlgHom.comp_apply, coe_toAlgHom, AlgHom.id_apply] using
        DFunLike.congr_fun hΔ (γ (e i))
    have h' := augmentLeft_corestrict (ρ := Δ) (π := π) hε (γ (e i))
    rw [hx, corestrict_apply_map_generator hγ hprim, map_add, augmentLeft_tmul, augmentLeft_tmul,
      map_one, one_smul] at h'
    rw [coe_toAlgHom, comp_apply, ← h', Algebra.algebraMap_eq_smul_one, add_comm]
  -- `B` is a ring, since it receives a homomorphism from the ring `H`.
  let : Module H B := Module.compHom B π.toAlgHom.toRingHom
  let : Ring B :=
    { (inferInstance : Semiring B), Module.addCommMonoidToAddCommGroup H with }
  simpa only [coe_toAlgHom] using AlgHom.bijective_of_forall_eq_add_algebraMap hgen h

include hΔ hsurj hγ hgen hprim in
/-- **Normality.** In the situation of `GradedAlgHom.coinvariants_corestrict_inf_ker_mul_top`, let
`Δ' : B → B ⊗_χ B` be a graded algebra homomorphism with `(id ⊗ π) Δ γ = (γ ⊗ id) Δ'`. Suppose that
`B` is generated as an algebra by elements `e i`, homogeneous of degree `deg i`, with
`Δ' (e i) = e i ⊗ 1 + 1 ⊗ e i`, and that `χ (deg i) g` is a unit for all `i` and `g`. Then
`ker π = H K₊`, where `K₊` is the set of coinvariants of `(id ⊗ π) Δ` which `π` sends to zero. The
injectivity of `π γ` need not be assumed, by `GradedAlgHom.bijective_comp_of_corestrict_comp_eq`. -/
theorem top_mul_coinvariants_corestrict_inf_ker {deg : I → G} (he : ∀ i, e i ∈ ℬ (deg i))
    (hχ : ∀ i g, IsUnit (χ (deg i) g)) :
    ⊤ * (Subalgebra.toSubmodule (Δ.corestrict π).coinvariants ⊓ π.toAlgHom.toLinearMap.ker) =
      π.toAlgHom.toLinearMap.ker :=
  top_mul_coinvariants_inf_ker _ γ π hsurj
    (fun x hx ↦ ⟨ε x, map_eq_algebraMap_of_mem_coinvariants_corestrict hε hΔ hx⟩)
    (bijective_comp_of_corestrict_comp_eq hε hΔ hγ hgen hprim).injective he hgen
    (corestrict_apply_map_generator hγ hprim) hχ

end Bialgebra

end GradedAlgHom

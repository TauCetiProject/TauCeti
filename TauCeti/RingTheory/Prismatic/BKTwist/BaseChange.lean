/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import TauCeti.RingTheory.Prismatic.BKTwist.Generator
public import TauCeti.RingTheory.Prismatic.Hom
import TauCeti.RingTheory.Ideal.Cotangent.Span

/-!
# Functoriality and base change of the Breuil–Kisin twist of a transversal prism

Let `f : (A, I) → (B, J)` be a map of prisms, and write `I_r = I · φ(I) A ⋯ φ^(r - 1)(I) A` and
similarly `J_r`. By rigidity `J = I B`, so `J_r = I_r B`, and `f` induces maps
`f_* : I_r / I_r ^ 2 → J_r / J_r ^ 2`, semilinear over `f`. When both prisms are transversal,
these maps commute with the divided transition maps `c_r`, as `J_r / J_r ^ 2` has no `p`-torsion.
So they assemble into a map of Breuil–Kisin twists `A{1} → B{1}`
(`TauCeti.Prism.IsTransversal.twistMap`), the unique map compatible with the projections
`π_r` (compare Bhatt and Lurie, Construction 2.2.11 and Remark 2.2.13). It is functorial in
`f`.

Its linearization is the base change map `B ⊗_A A{1} → B{1}`, `b ⊗ x ↦ b f_*(x)`
(`TauCeti.Prism.IsTransversal.twistBaseChange`). If `(A, I)` is orientable it is an isomorphism:
a basis `e` of `A{1}`, whose projections generate every `I_r / I_r ^ 2`, is carried to an element
whose projections generate every `J_r / J_r ^ 2`, hence to a basis of `B{1}`.

## Main definitions

* `TauCeti.Prism.Hom.mapCotangent`: the map `I_r / I_r ^ 2 → J_r / J_r ^ 2` induced by a map of
  prisms.
* `TauCeti.Prism.IsTransversal.twistMap`: the map `A{1} → B{1}` induced by a map of transversal
  prisms.
* `TauCeti.Prism.IsTransversal.twistBaseChange`: the base change map `B ⊗_A A{1} → B{1}`.
* `TauCeti.Prism.IsTransversal.twistBaseChangeEquiv`: the isomorphism `B ⊗_A A{1} ≃ B{1}` for an
  orientable source.

## Main results

* `TauCeti.Prism.Hom.map_Ir`: a map of prisms has `I_r B = J_r`.
* `TauCeti.Prism.IsTransversal.cotangentTransition_mapCotangent`: the maps `f_*` commute with the
  divided transition maps.
* `TauCeti.Prism.IsTransversal.twistProj_twistMap`, `TauCeti.Prism.IsTransversal.twistMap_unique`:
  `π_r ∘ f_* = f_* ∘ π_r`, and this characterizes the map of twists.
* `TauCeti.Prism.IsTransversal.twistMap_id`, `TauCeti.Prism.IsTransversal.twistMap_comp`:
  functoriality.
* `TauCeti.Prism.IsTransversal.span_twistProj_twistMap`: the image of a basis of `A{1}` has
  projections generating every `J_r / J_r ^ 2`.
* `TauCeti.Prism.IsTransversal.twistBaseChange_bijective`: for orientable `(A, I)`, the base
  change map `B ⊗_A A{1} → B{1}` is bijective.

## References

* B. Bhatt and J. Lurie, *Absolute prismatic cohomology*, arXiv:2201.06120, Construction 2.2.11,
  Proposition 2.2.12 and Remark 2.2.13.
-/

public section

universe u v w

namespace TauCeti.Prism

open Ideal DeltaRing Prismatic.BKTwist Submodule TensorProduct

variable {p : ℕ} [Fact p.Prime] {A : Type u} {B : Type v} {C : Type w} [CommRing A] [CommRing B]
  [CommRing C] [DeltaRing p A] [DeltaRing p B] [DeltaRing p C] {P : Prism p A} {Q : Prism p B}
  {R : Prism p C}

namespace Hom

/-- A map of prisms `(A, I) → (B, J)` carries `I_r` to `J_r`: `I_r B = J_r`, as `I B = J` by
rigidity and `f` commutes with the Frobenius lifts. -/
@[simp]
theorem map_Ir (f : Hom P Q) (r : ℕ) :
    (Ir (frobenius p A) P.ideal r).map f.toRingHom = Ir (frobenius p B) Q.ideal r := by
  rw [← Ir_map _ _ f.comp_frobenius, f.map_ideal_eq]

/-- A map of prisms `f : (A, I) → (B, J)` has `f(I_r) ⊆ J_r`. -/
theorem Ir_le_comap (f : Hom P Q) (r : ℕ) :
    Ir (frobenius p A) P.ideal r ≤ (Ir (frobenius p B) Q.ideal r).comap f.toRingHom :=
  map_le_iff_le_comap.mp (f.map_Ir r).le

/-- The map `f_* : I_r / I_r ^ 2 → J_r / J_r ^ 2` induced by a map of prisms
`f : (A, I) → (B, J)`, semilinear over `f`. -/
noncomputable def mapCotangent (f : Hom P Q) (r : ℕ) :
    (Ir (frobenius p A) P.ideal r).Cotangent →ₛₗ[f.toRingHom]
      (Ir (frobenius p B) Q.ideal r).Cotangent where
  toFun := Ideal.mapCotangent _ _ f.toRingHom.toIntAlgHom (f.Ir_le_comap r)
  map_add' := map_add _
  map_smul' := Ideal.mapCotangent_smul _ _

/-- The map `f_*` is `Ideal.mapCotangent` for the underlying ring homomorphism of `f`. -/
theorem mapCotangent_apply (f : Hom P Q) (r : ℕ) (y : (Ir (frobenius p A) P.ideal r).Cotangent) :
    f.mapCotangent r y = Ideal.mapCotangent _ _ f.toRingHom.toIntAlgHom (f.Ir_le_comap r) y :=
  (rfl)

@[simp]
theorem mapCotangent_toCotangent (f : Hom P Q) (r : ℕ) (x : Ir (frobenius p A) P.ideal r) :
    f.mapCotangent r (toCotangent _ x) = toCotangent _ ⟨f x, f.Ir_le_comap r x.property⟩ :=
  (rfl)

/-- The identity of a prism induces the identity of `I_r / I_r ^ 2`. -/
@[simp]
theorem mapCotangent_id (r : ℕ) (y : (Ir (frobenius p A) P.ideal r).Cotangent) :
    (Hom.id P).mapCotangent r y = y := by
  obtain ⟨y, rfl⟩ := toCotangent_surjective _ y
  rw [mapCotangent_toCotangent]
  congr 1
  ext
  simp

/-- The map of conormal modules induced by a composite of maps of prisms is the composite of the
induced maps. -/
@[simp]
theorem mapCotangent_comp (g : Hom Q R) (f : Hom P Q) (r : ℕ)
    (y : (Ir (frobenius p A) P.ideal r).Cotangent) :
    (g.comp f).mapCotangent r y = g.mapCotangent r (f.mapCotangent r y) := by
  obtain ⟨y, rfl⟩ := toCotangent_surjective _ y
  simp only [mapCotangent_toCotangent]
  congr 1
  ext
  simp

end Hom

namespace IsTransversal

variable (hP : P.IsTransversal) (hQ : Q.IsTransversal) (hR : R.IsTransversal)

/-- For a map of transversal prisms `f`, the maps `f_* : I_r / I_r ^ 2 → J_r / J_r ^ 2` commute
with the divided transition maps: `c_r ∘ f_* = f_* ∘ c_r`. -/
theorem cotangentTransition_mapCotangent (f : Hom P Q) (r : ℕ)
    (y : (Ir (frobenius p A) P.ideal (r + 1)).Cotangent) :
    hQ.cotangentTransition r (f.mapCotangent (r + 1) y) =
      f.mapCotangent r (hP.cotangentTransition r y) := by
  -- Both sides are divided by `p`, which is regular on `J_r / J_r ^ 2`.
  refine ((hQ.eq_cotangentTransition_iff r).mpr ?_).symm
  rw [← map_natCast f.toRingHom, ← LinearMap.map_smulₛₗ, natCast_smul_cotangentTransition]
  obtain ⟨y, rfl⟩ := toCotangent_surjective _ y
  simp only [Hom.mapCotangent_toCotangent]
  -- Both sides are the class of `f y`, by `Ideal.mapCotangent_toCotangent` (which holds by `rfl`)
  -- for the inclusions. It cannot be rewritten with, as the inclusions are given by
  -- `TauCeti.Prismatic.BKTwist.Ir_succ_le`, which is not literally of the form `I ≤ J.comap id`.
  rfl

/-- The map of Breuil–Kisin twists `f_* : A{1} → B{1}` induced by a map of transversal prisms
`f : (A, I) → (B, J)`, semilinear over `f`: the limit of the maps
`I_r / I_r ^ 2 → J_r / J_r ^ 2` (compare Bhatt and Lurie, Remark 2.2.13). -/
noncomputable def twistMap (f : Hom P Q) : hP.twist →ₛₗ[f.toRingHom] hQ.twist where
  toFun x := hQ.twistMk (fun r ↦ f.mapCotangent r (hP.twistProj r x)) fun r ↦ by
    rw [hP.cotangentTransition_mapCotangent hQ, cotangentTransition_twistProj]
  map_add' x y := hQ.twist_ext fun r ↦ by simp
  map_smul' a x := hQ.twist_ext fun r ↦ by simp

/-- The map of Breuil–Kisin twists is compatible with the projections: `π_r ∘ f_* = f_* ∘ π_r`. -/
@[simp]
theorem twistProj_twistMap (f : Hom P Q) (r : ℕ) (x : hP.twist) :
    hQ.twistProj r (hP.twistMap hQ f x) = f.mapCotangent r (hP.twistProj r x) :=
  hQ.twistProj_twistMk _ _ r

/-- The map of Breuil–Kisin twists is the only map `A{1} → B{1}`, semilinear over `f`, compatible
with the projections. -/
theorem twistMap_unique (f : Hom P Q) {g : hP.twist →ₛₗ[f.toRingHom] hQ.twist}
    (hg : ∀ r x, hQ.twistProj r (g x) = f.mapCotangent r (hP.twistProj r x)) :
    g = hP.twistMap hQ f :=
  LinearMap.ext fun x ↦ hQ.twist_ext fun r ↦ by rw [hg, twistProj_twistMap]

/-- The identity of a transversal prism induces the identity of its Breuil–Kisin twist. -/
@[simp]
theorem twistMap_id (x : hP.twist) : hP.twistMap hP (Hom.id P) x = x :=
  hP.twist_ext fun r ↦ by simp

/-- The map of Breuil–Kisin twists induced by a composite of maps of transversal prisms is the
composite of the induced maps. -/
@[simp]
theorem twistMap_comp (g : Hom Q R) (f : Hom P Q) (x : hP.twist) :
    hP.twistMap hR (g.comp f) x = hQ.twistMap hR g (hP.twistMap hQ f x) :=
  hR.twist_ext fun r ↦ by simp

/-- If the projections of `e ∈ A{1}` generate every `I_r / I_r ^ 2`, then those of its image in
`B{1}` generate every `J_r / J_r ^ 2`, since `J_r = I_r B`. So a map of transversal prisms carries a
basis of `A{1}`, as in `TauCeti.Prism.IsTransversal.twistEquivOfSpan`, to a basis of `B{1}`. -/
theorem span_twistProj_twistMap (f : Hom P Q) {e : hP.twist}
    (he : ∀ r, span A {hP.twistProj r e} = ⊤) (r : ℕ) :
    span B {hQ.twistProj r (hP.twistMap hQ f e)} = ⊤ := by
  have hJ : (Ir (frobenius p A) P.ideal r).map f.toRingHom.toIntAlgHom =
      Ir (frobenius p B) Q.ideal r := by
    rw [← f.map_Ir r]
    simp only [Ideal.map, RingHom.coe_coe, RingHom.toIntAlgHom_coe]
  rw [twistProj_twistMap, Hom.mapCotangent_apply]
  exact span_singleton_mapCotangent_eq_top _ (f.Ir_le_comap r) hJ (he r)

section BaseChange

variable [Algebra A B] (f : Hom P Q) (hf : f.toRingHom = algebraMap A B)

/-- The **base change map** `B ⊗_A A{1} → B{1}`, `b ⊗ x ↦ b f_*(x)`, of the Breuil–Kisin twist
along a map of transversal prisms `f : (A, I) → (B, J)` whose underlying ring homomorphism is the
algebra map. It is an isomorphism when `(A, I)` is orientable
(`TauCeti.Prism.IsTransversal.twistBaseChange_bijective`). -/
noncomputable def twistBaseChange : B ⊗[A] hP.twist →ₗ[B] hQ.twist :=
  hQ.twistLift
    (fun r ↦ LinearMap.liftBaseChange B
      { toFun x := f.mapCotangent r (hP.twistProj r x)
        map_add' x y := by rw [map_add, map_add]
        map_smul' a x := by
          rw [map_smul, LinearMap.map_smulₛₗ, RingHom.congr_fun hf a, algebraMap_smul,
            RingHom.id_apply] })
    fun r ↦ AlgebraTensorModule.ext fun b x ↦ by
      simp [hP.cotangentTransition_mapCotangent hQ]

@[simp]
theorem twistBaseChange_tmul (b : B) (x : hP.twist) :
    hP.twistBaseChange hQ f hf (b ⊗ₜ x) = b • hP.twistMap hQ f x :=
  hQ.twist_ext fun r ↦ by simp [twistBaseChange]

/-- **Base change of the Breuil–Kisin twist.** For a map of transversal prisms
`(A, I) → (B, J)` with `(A, I)` orientable, the base change map `B ⊗_A A{1} → B{1}` is
bijective. -/
theorem twistBaseChange_bijective (hO : P.IsOrientable) :
    Function.Bijective (hP.twistBaseChange hQ f hf) := by
  obtain ⟨e, he⟩ := hP.exists_span_twistProj_eq_top_iff.mpr hO
  have he' := hP.span_twistProj_twistMap hQ f he
  -- In the bases `e` of `A{1}` and `f_*(e)` of `B{1}`, the map is `B ⊗_A A ≃ B`.
  let E := (((hP.twistEquivOfSpan e he).symm.baseChange A B _ _).trans
    (AlgebraTensorModule.rid A B B)).trans (hQ.twistEquivOfSpan _ he')
  have h : hP.twistBaseChange hQ f hf = E.toLinearMap := by
    -- `B{1}` carries no `A`-module instance, which `AlgebraTensorModule.ext` requires of the
    -- codomain, so induct on `z` instead.
    refine LinearMap.ext fun z ↦ ?_
    induction z using TensorProduct.inductionOn with
    | add y z hy hz => rw [map_add, map_add, hy, hz]
    | tmul b x => ?_
    obtain ⟨c, rfl⟩ : ∃ c, c • e = x := ⟨_, hP.twistEquivOfSpan_symm_smul e he x⟩
    simp only [E, LinearEquiv.trans_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.baseChange_tmul,
      map_smul, twistEquivOfSpan_symm_self, AlgebraTensorModule.rid_tmul, twistEquivOfSpan_apply,
      twistBaseChange_tmul, LinearMap.map_smulₛₗ, RingHom.congr_fun hf c]
    rw [smul_eq_mul, mul_one, Algebra.smul_def, mul_comm, mul_smul]
  rw [h]
  exact E.bijective

/-- The isomorphism `B ⊗_A A{1} ≃ B{1}` of the Breuil–Kisin twists along a map of transversal
prisms `(A, I) → (B, J)` with `(A, I)` orientable, given by the base change map. -/
noncomputable def twistBaseChangeEquiv (hO : P.IsOrientable) : B ⊗[A] hP.twist ≃ₗ[B] hQ.twist :=
  LinearEquiv.ofBijective _ (hP.twistBaseChange_bijective hQ f hf hO)

@[simp]
theorem twistBaseChangeEquiv_apply (hO : P.IsOrientable) (x : B ⊗[A] hP.twist) :
    hP.twistBaseChangeEquiv hQ f hf hO x = hP.twistBaseChange hQ f hf x :=
  (rfl)

/-- The inverse of the base change isomorphism cancels the base change map on the left. -/
@[simp]
theorem twistBaseChangeEquiv_symm_twistBaseChange (hO : P.IsOrientable) (x : B ⊗[A] hP.twist) :
    (hP.twistBaseChangeEquiv hQ f hf hO).symm (hP.twistBaseChange hQ f hf x) = x := by
  rw [← hP.twistBaseChangeEquiv_apply hQ f hf hO, LinearEquiv.symm_apply_apply]

/-- The inverse of the base change isomorphism cancels the base change map on the right. -/
@[simp]
theorem twistBaseChange_twistBaseChangeEquiv_symm (hO : P.IsOrientable) (y : hQ.twist) :
    hP.twistBaseChange hQ f hf ((hP.twistBaseChangeEquiv hQ f hf hO).symm y) = y := by
  rw [← hP.twistBaseChangeEquiv_apply hQ f hf hO, LinearEquiv.apply_symm_apply]

/-- The inverse of the base change isomorphism `B ⊗_A A{1} ≃ B{1}` sends `f_*(x)` to `1 ⊗ x`. -/
@[simp]
theorem twistBaseChangeEquiv_symm_twistMap (hO : P.IsOrientable) (x : hP.twist) :
    (hP.twistBaseChangeEquiv hQ f hf hO).symm (hP.twistMap hQ f x) = 1 ⊗ₜ x := by
  rw [LinearEquiv.symm_apply_eq, twistBaseChangeEquiv_apply, twistBaseChange_tmul, one_smul]

end BaseChange

end IsTransversal

end TauCeti.Prism

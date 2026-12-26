/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Extension.Cotangent.Basic
public import TauCeti.RingTheory.Extension.SquareZero.BaerSum
public import TauCeti.RingTheory.Extension.SquareZero.Pushout
public import TauCeti.RingTheory.Extension.SquareZero.QuotientSq

/-!
# Square-zero extensions of a quotient ring and the conormal module

Let `A → B` be a surjective map of commutative rings with kernel `I`, and let `M` be a `B`-module.
A square-zero extension `E` of `B` by `M` over `A` is classified by a `B`-linear map
`I/I² → M`, its conormal map: the image in `E` of `r ∈ I` lies in the kernel of `E → B`, so it is
the image of a unique `m ∈ M`, and the conormal map sends `r mod I²` to `m`. This gives a group
isomorphism `Exal_A(B, M) ≃ Hom_B(I/I², M)`, under which the Baer sum becomes the sum of linear
maps and pushout along `M → N` becomes composition. The extension with a given conormal map
`φ : I/I² → M` is the pushout along `φ` of the extension `A/I² → B` of `B` by `I/I²`
(`Algebra.Extension.toSquareZeroExtension`).

Here `I/I²` is the conormal module `(Algebra.Extension.ofSurjective (Algebra.ofId A B) h).Cotangent`
of the presentation `A → B` of `B` by itself, for `h` the surjectivity of `A → B`. It is also the
cohomology in degree `-1` of the cotangent complex `L_(B/A)`, which vanishes in degree zero, and
this file supplies the extension side of the classification of square-zero extensions by
morphisms `L_(B/A) ⟶ M[1]`.

## Main definitions

* `TauCeti.SquareZeroExtension.conormalMap`: the conormal map `I/I² → M` of a square-zero extension
  of `B` by `M`, for `A → B` surjective.
* `TauCeti.SquareZeroExtension.ofConormalMap`: the square-zero extension with conormal map `φ`.
* `TauCeti.Exal.conormalEquiv`: the isomorphism `Exal_A(B, M) ≃+ Hom_B(I/I², M)`.

## Main results

* `TauCeti.SquareZeroExtension.conormalMap_mk_eq_iff`: the conormal map sends the class of `r ∈ I`
  to the unique `m` whose image in `E` is the image of `r`.
* `TauCeti.SquareZeroExtension.conormalMap_eq_zero_iff`: an extension has zero conormal map if and
  only if it splits.
* `TauCeti.SquareZeroExtension.conormalMap_eq_comp_of_algHom`: the conormal map is natural for
  algebra maps between extensions restricting to a linear map on the kernels.
* `TauCeti.SquareZeroExtension.conormalMap_baerSum`,
  `TauCeti.SquareZeroExtension.conormalMap_pushout`: the conormal map is additive in the Baer sum
  and natural in `M`.
* `TauCeti.Exal.conormalEquiv_map`: the isomorphism `Exal_A(B, M) ≃+ Hom_B(I/I², M)` is natural in
  `M`.

## References

* The Stacks Project, Deformation Theory, Section 91.2
  ([Tag 08S3](https://stacks.math.columbia.edu/tag/08S3)): square-zero extensions and
  `Exal_A(B, M)`.
* L. Illusie, *Complexe cotangent et déformations I*, Lecture Notes in Math. 239, Springer, 1971,
  Chapitre III, §1.2: extensions of algebras and their classification.
-/

public section

universe w w' u v t t'

open CategoryTheory

namespace TauCeti

namespace SquareZeroExtension

open Algebra

section ConormalMap

variable {A : Type u} {B : Type v} {M : Type t} {N : Type t'} [CommRing A] [CommRing B]
  [Algebra A B] [AddCommGroup M] [Module B M] [AddCommGroup N] [Module B N]
  (h : Function.Surjective (Algebra.ofId A B)) (E : SquareZeroExtension.{w} A B M)

/-- The conormal map of a square-zero extension `E` of `B` by `M`, for `A → B` surjective with
kernel `I`: the `B`-linear map `I/I² → M` sending the class of `r ∈ I` to the unique `m ∈ M` whose
image in `E` is the image of `r` (`TauCeti.SquareZeroExtension.conormalMap_mk_eq_iff`). It
classifies the extension (`TauCeti.Exal.conormalEquiv`). -/
noncomputable def conormalMap :
    (Extension.ofSurjective (Algebra.ofId A B) h).Cotangent →ₗ[B] M :=
  -- `A` acts on `M` through `B`, making the inclusion `M → E` an `A`-linear map.
  letI : Module A M := Module.compHom M (algebraMap A B)
  haveI : IsScalarTower A B M := .of_algebraMap_smul fun _ _ ↦ rfl
  let ιₗ : M →ₗ[A] E.Ring := { E.ι with map_smul' := E.ι_algebraMap_smul }
  -- The map `I → M` sending `r` to the unique `m` with `E.ι m = r`; it kills `I²`.
  let g : (Extension.ofSurjective (Algebra.ofId A B) h).ker →ₗ[A] M :=
    LinearMap.codRestrictOfInjective ((Algebra.linearMap A E.Ring).comp (Submodule.subtype _)) ιₗ
      E.ι_injective fun r ↦ E.exists_ι_eq_algebraMap r.property
  -- Its descent to `I/I²` is linear over `A`, the ring of the presentation `A → B`, hence over `B`.
  let f : (Extension.ofSurjective (Algebra.ofId A B) h).Cotangent →ₗ[A] M :=
    Ideal.Cotangent.lift g (fun x y ↦ E.ι_injective <| by
      rw [map_zero, ← E.algebraMap_eq_zero_of_mem_ker_sq (r := (x * y).val)
        (by rw [pow_two]; exact Ideal.mul_mem_mul x.property y.property)]
      exact LinearMap.codRestrictOfInjective_comp_apply _ ιₗ _ _ (x * y)) ∘ₗ
      (Extension.ofSurjective (Algebra.ofId A B) h).cotangentEquivCotangentKer.toLinearMap
  LinearMap.extendScalarsOfSurjective (R := A) (S := B) h f

/-- The image in `E` of the value of the conormal map on the class of `r ∈ I` is the image of
`r`. -/
@[simp]
theorem ι_conormalMap_mk {r : A} (hr : r ∈ RingHom.ker (algebraMap A B)) :
    E.ι (E.conormalMap h (Extension.Cotangent.mk ⟨r, hr⟩)) = algebraMap A E.Ring r := by
  dsimp only [conormalMap]
  -- `LinearMap.extendScalarsOfSurjective`, `Extension.cotangentEquivCotangentKer` and
  -- `Ideal.Cotangent.lift` do not change the underlying function on the class of `r`
  -- (`LinearMap.extendScalarsOfSurjective_apply`, `Extension.Cotangent.val_mk` and
  -- `Ideal.Cotangent.lift_toCotangent`, all proved by `rfl`), so this is the defining property of
  -- `LinearMap.codRestrictOfInjective`. These lemmas cannot be used by `rw` here: the ring of the
  -- presentation `A → B` is `A` only after unfolding `Algebra.Extension.ofSurjective`.
  let : Module A M := Module.compHom M (algebraMap A B)
  exact LinearMap.codRestrictOfInjective_comp_apply (R := A)
    ((Algebra.linearMap A E.Ring).comp (Submodule.subtype _))
    { E.ι with map_smul' := E.ι_algebraMap_smul } E.ι_injective _ ⟨r, hr⟩

/-- **The conormal class formula.** The conormal map sends the class of `r ∈ I` to the unique `m`
whose image in `E` is the image of `r`. -/
theorem conormalMap_mk_eq_iff {r : A} (hr : r ∈ RingHom.ker (algebraMap A B)) {m : M} :
    E.conormalMap h (Extension.Cotangent.mk ⟨r, hr⟩) = m ↔ E.ι m = algebraMap A E.Ring r :=
  ⟨fun hm ↦ hm ▸ E.ι_conormalMap_mk h hr,
    fun hm ↦ E.ι_injective (by rw [ι_conormalMap_mk, hm])⟩

variable {E} in
/-- **Naturality of the conormal map.** If an `A`-algebra map `φ` from a square-zero extension `E`
of `B` by `M` to one `F` by `N` restricts to `g : M → N` on the kernels, then the conormal map of
`F` is that of `E` followed by `g`. -/
theorem conormalMap_eq_comp_of_algHom {F : SquareZeroExtension.{w'} A B N} (g : M →ₗ[B] N)
    (φ : E.Ring →ₐ[A] F.Ring) (hφ : ∀ m, φ (E.ι m) = F.ι (g m)) :
    F.conormalMap h = g ∘ₗ E.conormalMap h :=
  Extension.Cotangent.hom_ext <| by
    rintro ⟨r : A, hr : r ∈ RingHom.ker (algebraMap A B)⟩
    rw [conormalMap_mk_eq_iff, LinearMap.comp_apply, ← hφ, ι_conormalMap_mk, AlgHom.commutes]

variable {E} in
/-- Isomorphic extensions have the same conormal map. -/
theorem conormalMap_eq_of_hom {F : SquareZeroExtension.{w} A B M} (f : E ⟶ F) :
    E.conormalMap h = F.conormalMap h := by
  rw [conormalMap_eq_comp_of_algHom h LinearMap.id f.toAlgHom fun m ↦ by simp, LinearMap.id_comp]

/-- **Additivity.** The conormal map of the Baer sum of two extensions is the sum of their conormal
maps. -/
@[simp]
theorem conormalMap_baerSum (F : SquareZeroExtension.{w} A B M) :
    (baerSum E F).conormalMap h = E.conormalMap h + F.conormalMap h :=
  Extension.Cotangent.hom_ext <| by
    rintro ⟨r : A, hr : r ∈ RingHom.ker (algebraMap A B)⟩
    rw [conormalMap_mk_eq_iff, LinearMap.add_apply, ← baerSumMk_ι_ι, ← (baerSumMk E F).commutes r]
    congr 1
    ext <;> simp

/-- **Naturality in the module.** The conormal map of the pushout of `E` along `g : M → N` is the
conormal map of `E` followed by `g`. -/
@[simp]
theorem conormalMap_pushout (g : M →ₗ[B] N) :
    (E.pushout g).conormalMap h = g ∘ₗ E.conormalMap h :=
  conormalMap_eq_comp_of_algHom h g (E.toPushout g) (E.toPushout_ι g)

/-- For `A → B` surjective, a square-zero extension of `B` by `M` splits if and only if its
conormal map vanishes. -/
theorem conormalMap_eq_zero_iff : E.conormalMap h = 0 ↔ Nonempty E.Splitting := by
  refine ⟨fun h0 ↦ ?_, fun ⟨s⟩ ↦ Extension.Cotangent.hom_ext ?_⟩
  · -- If the conormal map vanishes, `A → E` kills `I`, so it descends to an `A`-algebra map
    -- `B → E`. As `A → B` is surjective, this map is a section of the projection.
    have hker : RingHom.ker (Algebra.ofId A B).toRingHom ≤
        RingHom.ker (Algebra.ofId A E.Ring).toRingHom := fun r hr ↦ by
      rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Algebra.ofId_apply,
        ← E.ι_conormalMap_mk h hr, h0, LinearMap.zero_apply, map_zero]
    refine ⟨⟨AlgHom.liftOfSurjective (Algebra.ofId A B) h (Algebra.ofId A E.Ring) hker,
      fun b ↦ ?_⟩⟩
    obtain ⟨a, rfl⟩ := h b
    rw [AlgHom.liftOfSurjective_apply, Algebra.ofId_apply, AlgHom.commutes, Algebra.ofId_apply]
  · rintro ⟨r : A, hr : r ∈ RingHom.ker (algebraMap A B)⟩
    rw [LinearMap.zero_apply, conormalMap_mk_eq_iff, map_zero, ← s.toAlgHom.commutes,
      RingHom.mem_ker.1 hr, map_zero]

/-- The conormal map of the extension `A/I² → B` of `B` by `I/I²` is the identity. -/
@[simp]
theorem conormalMap_toSquareZeroExtension :
    (Extension.ofSurjective (Algebra.ofId A B) h).toSquareZeroExtension.conormalMap h =
      LinearMap.id :=
  Extension.Cotangent.hom_ext <| by
    rintro ⟨r : A, hr : r ∈ RingHom.ker (algebraMap A B)⟩
    rw [conormalMap_mk_eq_iff, LinearMap.id_apply, Extension.toSquareZeroExtension_ι_mk]
    -- The ring of the presentation `A → B` is `A` itself, and the algebra map from `A` to `A/I²`
    -- is the quotient map by definition.
    rfl

end ConormalMap

section Classification

variable {A B : Type u} {M : Type t} [CommRing A] [CommRing B] [Algebra A B] [AddCommGroup M]
  [Module B M] (h : Function.Surjective (Algebra.ofId A B))

/-- The square-zero extension of `B` by `M` with conormal map `φ : I/I² → M`
(`TauCeti.SquareZeroExtension.conormalMap_ofConormalMap`): the pushout along `φ` of the extension
`A/I² → B` of `B` by `I/I²`. -/
noncomputable def ofConormalMap
    (φ : (Extension.ofSurjective (Algebra.ofId A B) h).Cotangent →ₗ[B] M) :
    SquareZeroExtension.{max u t} A B M :=
  (Extension.ofSurjective (Algebra.ofId A B) h).toSquareZeroExtension.pushout φ

@[simp]
theorem conormalMap_ofConormalMap
    (φ : (Extension.ofSurjective (Algebra.ofId A B) h).Cotangent →ₗ[B] M) :
    (ofConormalMap h φ).conormalMap h = φ := by
  rw [ofConormalMap, conormalMap_pushout, conormalMap_toSquareZeroExtension, LinearMap.comp_id]

/-- An extension and the extension built from its conormal map have the same class. -/
@[simp]
theorem extensionClass_ofConormalMap_conormalMap (E : SquareZeroExtension.{max u t} A B M) :
    (ofConormalMap h (E.conormalMap h)).extensionClass = E.extensionClass := by
  -- The map `A → E` kills `I²`, so it factors through `A/I²`; the factorization induces a
  -- morphism of extensions out of the pushout.
  refine extensionClass_eq_extensionClass_iff.2 ⟨pushoutDesc E (Ideal.Quotient.liftₐ _
    (Algebra.ofId A E.Ring) fun _ hr ↦ E.algebraMap_eq_zero_of_mem_ker_sq hr) (fun x ↦ ?_)
    fun m ↦ ?_⟩
  · obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [Extension.toSquareZeroExtension_π_mk]
    -- The ring of the presentation `A → B` is `A` itself, with `B` an algebra over it through
    -- `A → B`. So `liftₐ` sends the class of `x` to the image of `x` in `E` by definition, which
    -- `Ideal.Quotient.liftₐ_apply` cannot see through this identification.
    exact E.π.commutes x
  · obtain ⟨⟨r : A, hr : r ∈ RingHom.ker (algebraMap A B)⟩, rfl⟩ :=
      Extension.Cotangent.mk_surjective m
    rw [Extension.toSquareZeroExtension_ι_mk, ι_conormalMap_mk]
    -- As above, `liftₐ` sends the class of `r` to the image of `r` in `E` by definition.
    rfl

end Classification

end SquareZeroExtension

namespace Exal

open Algebra SquareZeroExtension

variable {A B : Type u} {M : Type t} [CommRing A] [CommRing B] [Algebra A B] [AddCommGroup M]
  [Module B M] (h : Function.Surjective (Algebra.ofId A B))

/-- **The classification of square-zero extensions of a quotient.** For `A → B` surjective with
kernel `I`, the conormal map identifies `Exal_A(B, M)` with `Hom_B(I/I², M)`, sending the Baer sum
to the sum of linear maps. The class of an extension `E` goes to its conormal map, sending
`r mod I²` to the unique `m` whose image in `E` is the image of `r`
(`TauCeti.SquareZeroExtension.conormalMap_mk_eq_iff`), and the inverse sends `φ` to the class of
the pushout of `A/I² → B` along `φ`. -/
noncomputable def conormalEquiv :
    Exal A B M ≃+ ((Extension.ofSurjective (Algebra.ofId A B) h).Cotangent →ₗ[B] M) where
  toFun := Exal.lift (fun E ↦ E.conormalMap h) fun _ _ ⟨f⟩ ↦ conormalMap_eq_of_hom h f
  invFun φ := (ofConormalMap h φ).extensionClass
  left_inv x := by
    obtain ⟨E, rfl⟩ := extensionClass_surjective x
    rw [lift_extensionClass]
    exact extensionClass_ofConormalMap_conormalMap h E
  right_inv φ := by
    rw [lift_extensionClass, conormalMap_ofConormalMap]
  map_add' x y := by
    obtain ⟨E, rfl⟩ := extensionClass_surjective x
    obtain ⟨F, rfl⟩ := extensionClass_surjective y
    rw [← extensionClass_baerSum, lift_extensionClass, lift_extensionClass, lift_extensionClass,
      conormalMap_baerSum]

@[simp]
theorem conormalEquiv_extensionClass (E : SquareZeroExtension.{max u t} A B M) :
    conormalEquiv h E.extensionClass = E.conormalMap h :=
  lift_extensionClass _ _ E

@[simp]
theorem conormalEquiv_symm_apply
    (φ : (Extension.ofSurjective (Algebra.ofId A B) h).Cotangent →ₗ[B] M) :
    (conormalEquiv h).symm φ = (ofConormalMap h φ).extensionClass :=
  (rfl)

/-- **Naturality in the module.** Under `conormalEquiv`, the map `Exal_A(B, M) → Exal_A(B, N)`
induced by `g : M → N` is composition with `g`. -/
@[simp]
theorem conormalEquiv_map {N : Type t} [AddCommGroup N] [Module B N] (g : M →ₗ[B] N)
    (x : Exal A B M) : conormalEquiv h (Exal.map g x) = g ∘ₗ conormalEquiv h x := by
  obtain ⟨E, rfl⟩ := extensionClass_surjective x
  rw [map_extensionClass, conormalEquiv_extensionClass, conormalEquiv_extensionClass,
    conormalMap_pushout]

end Exal

end TauCeti

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Extension.Basic
public import TauCeti.RingTheory.Extension.SquareZero.BaerSum
public import TauCeti.RingTheory.Extension.SquareZero.Pushout

/-!
# Square-zero extensions of a quotient ring and the conormal module

Let `A → B` be a surjective map of commutative rings with kernel `I`, and let `M` be a `B`-module.
A square-zero extension `E` of `B` by `M` over `A` is classified by a `B`-linear map
`I/I² → M`, its conormal map: the image in `E` of `r ∈ I` lies in the kernel of `E → B`, so it is
the image of a unique `m ∈ M`, and the conormal map sends `r mod I²` to `m`. This gives a group
isomorphism `Exal_A(B, M) ≃ Hom_B(I/I², M)`, under which the Baer sum becomes the sum of linear
maps and pushout along `M → N` becomes composition. The extension with a given conormal map
`φ : I/I² → M` is the pushout along `φ` of the extension `A/I² → B` of `B` by `I/I²`.

Here `I/I²` is the conormal module `(Algebra.Extension.ofSurjective (Algebra.ofId A B) h).Cotangent`
of the presentation `A → B` of `B` by itself, for `h` the surjectivity of `A → B`. It is also the
cohomology in degree `-1` of the cotangent complex `L_(B/A)`, which vanishes in degree zero, and
this file supplies the extension side of the classification of square-zero extensions by
morphisms `L_(B/A) ⟶ M[1]`.

## Main definitions

* `Algebra.Extension.toSquareZeroExtension`: for an extension `0 → I → P → S → 0`, the
  infinitesimal extension `0 → I/I² → P/I² → S → 0` as a square-zero extension of `S` by `I/I²`.
* `TauCeti.SquareZeroExtension.conormalMap`: the conormal map `I/I² → M` of a square-zero extension
  of `B` by `M`, for `A → B` surjective.
* `TauCeti.SquareZeroExtension.ofConormalMap`: the square-zero extension with conormal map `φ`.
* `TauCeti.Exal.conormalEquiv`: the isomorphism `Exal_A(B, M) ≃+ Hom_B(I/I², M)`.

## Main results

* `TauCeti.SquareZeroExtension.conormalMap_mk_eq_iff`: the conormal map sends the class of `r ∈ I`
  to the unique `m` whose image in `E` is the image of `r`.
* `TauCeti.SquareZeroExtension.conormalMap_eq_zero_iff`: an extension has zero conormal map if and
  only if it splits.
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

universe w u v t t'

open CategoryTheory

namespace Algebra.Extension

variable {A : Type u} {B : Type v} [CommRing A] [CommRing B] [Algebra A B]

/-- For an extension `0 → I → P → S → 0` of `S` over `A`, the infinitesimal extension
`0 → I/I² → P/I² → S → 0` (Mathlib's `Algebra.Extension.infinitesimal`) as a square-zero extension
of `S` by the conormal module `I/I²`. -/
-- The body is exposed so that the ring of the extension is known to be `P/I²`.
@[expose] noncomputable def toSquareZeroExtension (P : Extension.{w} A B) :
    TauCeti.SquareZeroExtension.{w} A B P.Cotangent where
  Ring := P.infinitesimal.Ring
  π := IsScalarTower.toAlgHom A P.infinitesimal.Ring B
  π_surjective := P.infinitesimal.algebraMap_surjective
  ι := (P.ker.cotangentToQuotientSquare ∘ₗ P.cotangentEquivCotangentKer.toLinearMap).toAddMonoidHom
  ι_injective := P.ker.cotangentToQuotientSquare_injective.comp
    P.cotangentEquivCotangentKer.injective
  exact z := by
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective z
    refine ⟨fun hz ↦ ⟨Cotangent.mk ⟨z, hz⟩, rfl⟩, ?_⟩
    rintro ⟨y, hy⟩
    obtain ⟨y, rfl⟩ := Cotangent.mk_surjective y
    rw [← hy]
    exact RingHom.mem_ker.1 y.property
  mul_ι z y := by
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨y, rfl⟩ := Cotangent.mk_surjective y
    -- The projection sends the class of `z` to `algebraMap P.Ring B z` by definition.
    have hz : IsScalarTower.toAlgHom A P.infinitesimal.Ring B (Ideal.Quotient.mk _ z) =
        algebraMap P.Ring B z := rfl
    rw [hz, algebraMap_smul, ← map_smul]
    exact (map_mul (Ideal.Quotient.mk (P.ker ^ 2)) z y).symm

variable (P : Extension.{w} A B)

/-- The projection of `toSquareZeroExtension` sends the class of `z ∈ P` to its image in `S`. -/
@[simp]
theorem toSquareZeroExtension_π_mk (z : P.Ring) :
    P.toSquareZeroExtension.π (Ideal.Quotient.mk (P.ker ^ 2) z) = algebraMap P.Ring B z :=
  (rfl)

/-- The kernel inclusion of `toSquareZeroExtension` sends the class of `z ∈ I` to the class of `z`
in `P/I²`. -/
@[simp]
theorem toSquareZeroExtension_ι_mk (z : P.ker) :
    P.toSquareZeroExtension.ι (Cotangent.mk z) = Ideal.Quotient.mk (P.ker ^ 2) (z : P.Ring) :=
  (rfl)

end Algebra.Extension

namespace TauCeti

namespace SquareZeroExtension

open Algebra

section Kernel

variable {A : Type u} {B : Type v} {M : Type t} [CommRing A] [CommRing B] [Algebra A B]
  [AddCommGroup M] [Module B M] (E : SquareZeroExtension.{w} A B M)

/-- The image in a square-zero extension `E` of an element of the kernel of `A → B` is the image
of an element of `M`. -/
theorem exists_ι_eq_algebraMap {r : A} (hr : r ∈ RingHom.ker (algebraMap A B)) :
    ∃ m, E.ι m = algebraMap A E.Ring r :=
  (E.exact _).1 (by rwa [AlgHom.commutes, ← RingHom.mem_ker])

/-- The image in a square-zero extension of an element of the square of the kernel of `A → B`
vanishes. -/
theorem algebraMap_eq_zero_of_mem_ker_sq {r : A} (hr : r ∈ RingHom.ker (algebraMap A B) ^ 2) :
    algebraMap A E.Ring r = 0 := by
  have hle : (RingHom.ker (algebraMap A B)).map (algebraMap A E.Ring) ≤
      RingHom.ker (E.π : E.Ring →+* B) :=
    Ideal.map_le_iff_le_comap.2 fun r hr ↦ by simpa [RingHom.mem_ker] using hr
  have := Ideal.pow_right_mono hle 2
  rw [← Ideal.map_pow, E.sq_ker_π] at this
  exact (Ideal.mem_bot).1 (this (Ideal.mem_map_of_mem _ hr))

end Kernel

section ConormalMap

variable {A : Type u} {B : Type v} {M : Type t} {N : Type t'} [CommRing A] [CommRing B]
  [Algebra A B] [AddCommGroup M] [Module B M] [AddCommGroup N] [Module B N]
  (h : Function.Surjective (Algebra.ofId A B))

/-- Every element of `I/I²` is the class of an element of the kernel `I` of `A → B`. -/
private theorem exists_mk_eq (z : (Extension.ofSurjective (Algebra.ofId A B) h).Cotangent) :
    ∃ r : A, ∃ hr : r ∈ RingHom.ker (algebraMap A B), Extension.Cotangent.mk ⟨r, hr⟩ = z :=
  let ⟨r, hr⟩ := Extension.Cotangent.mk_surjective z
  ⟨r.val, r.property, hr⟩

/-- Two linear maps out of `I/I²` agree when they agree on the classes of elements of `I`. -/
private theorem cotangent_hom_ext
    {f g : (Extension.ofSurjective (Algebra.ofId A B) h).Cotangent →ₗ[B] M}
    (H : ∀ (r : A) (hr : r ∈ RingHom.ker (algebraMap A B)),
      f (Extension.Cotangent.mk ⟨r, hr⟩) = g (Extension.Cotangent.mk ⟨r, hr⟩)) : f = g :=
  LinearMap.ext fun z ↦ by
    obtain ⟨r, hr, rfl⟩ := exists_mk_eq h z
    exact H r hr

variable (E : SquareZeroExtension.{w} A B M)

/-- The value of the conormal map on an element of `I/I²`, before linearity is established. -/
private noncomputable def conormalFun
    (z : (Extension.ofSurjective (Algebra.ofId A B) h).Cotangent) : M :=
  (E.exists_ι_eq_algebraMap (exists_mk_eq h z).choose_spec.choose).choose

private theorem ι_conormalFun_mk {r : A} (hr : r ∈ RingHom.ker (algebraMap A B)) :
    E.ι (E.conormalFun h (Extension.Cotangent.mk ⟨r, hr⟩)) = algebraMap A E.Ring r := by
  have hc := (exists_mk_eq h (Extension.Cotangent.mk ⟨r, hr⟩)).choose_spec.choose_spec
  rw [Extension.Cotangent.mk_eq_mk_iff_sub_mem] at hc
  refine (E.exists_ι_eq_algebraMap
    (exists_mk_eq h (Extension.Cotangent.mk ⟨r, hr⟩)).choose_spec.choose).choose_spec.trans ?_
  rw [← sub_eq_zero, ← map_sub]
  exact E.algebraMap_eq_zero_of_mem_ker_sq hc

private theorem conormalFun_mk_eq {r : A} (hr : r ∈ RingHom.ker (algebraMap A B)) {m : M}
    (hm : E.ι m = algebraMap A E.Ring r) : E.conormalFun h (Extension.Cotangent.mk ⟨r, hr⟩) = m :=
  E.ι_injective (by rw [ι_conormalFun_mk, hm])

private theorem conormalFun_add (z w : (Extension.ofSurjective (Algebra.ofId A B) h).Cotangent) :
    E.conormalFun h (z + w) = E.conormalFun h z + E.conormalFun h w := by
  obtain ⟨r, hr, rfl⟩ := exists_mk_eq h z
  obtain ⟨s, hs, rfl⟩ := exists_mk_eq h w
  rw [← map_add]
  exact E.conormalFun_mk_eq h (add_mem hr hs)
    (by rw [map_add, ι_conormalFun_mk, ι_conormalFun_mk, map_add])

private theorem conormalFun_smul (b : B)
    (z : (Extension.ofSurjective (Algebra.ofId A B) h).Cotangent) :
    E.conormalFun h (b • z) = b • E.conormalFun h z := by
  obtain ⟨a, rfl⟩ := h b
  obtain ⟨r, hr, rfl⟩ := exists_mk_eq h z
  have hmk : Algebra.ofId A B a • Extension.Cotangent.mk (P := Extension.ofSurjective _ h)
      ⟨r, hr⟩ = Extension.Cotangent.mk ⟨a * r, Ideal.mul_mem_left _ a hr⟩ := by
    rw [Algebra.ofId_apply, algebraMap_smul]
    ext
    rw [Extension.Cotangent.val_smul'', Extension.Cotangent.val_mk, Extension.Cotangent.val_mk,
      ← map_smul]
    rfl
  rw [hmk]
  refine E.conormalFun_mk_eq h _ ?_
  rw [Algebra.ofId_apply, E.ι_algebraMap_smul, ι_conormalFun_mk, map_mul, Algebra.smul_def]

/-- The conormal map of a square-zero extension `E` of `B` by `M`, for `A → B` surjective with
kernel `I`: the `B`-linear map `I/I² → M` sending the class of `r ∈ I` to the unique `m ∈ M` whose
image in `E` is the image of `r` (`TauCeti.SquareZeroExtension.conormalMap_mk_eq_iff`). It
classifies the extension (`TauCeti.Exal.conormalEquiv`). -/
noncomputable def conormalMap :
    (Extension.ofSurjective (Algebra.ofId A B) h).Cotangent →ₗ[B] M where
  toFun := E.conormalFun h
  map_add' := E.conormalFun_add h
  map_smul' := E.conormalFun_smul h

/-- **The conormal class formula.** The conormal map sends the class of `r ∈ I` to the unique `m`
whose image in `E` is the image of `r`. -/
theorem conormalMap_mk_eq_iff {r : A} (hr : r ∈ RingHom.ker (algebraMap A B)) {m : M} :
    E.conormalMap h (Extension.Cotangent.mk ⟨r, hr⟩) = m ↔ E.ι m = algebraMap A E.Ring r :=
  ⟨fun hm ↦ hm ▸ E.ι_conormalFun_mk h hr, E.conormalFun_mk_eq h hr⟩

@[simp]
theorem ι_conormalMap_mk {r : A} (hr : r ∈ RingHom.ker (algebraMap A B)) :
    E.ι (E.conormalMap h (Extension.Cotangent.mk ⟨r, hr⟩)) = algebraMap A E.Ring r :=
  (E.conormalMap_mk_eq_iff h hr).1 rfl

variable {E} in
/-- Isomorphic extensions have the same conormal map. -/
theorem conormalMap_eq_of_hom {F : SquareZeroExtension.{w} A B M} (f : E ⟶ F) :
    E.conormalMap h = F.conormalMap h :=
  cotangent_hom_ext h fun r hr ↦ ((F.conormalMap_mk_eq_iff h hr).2 <| by
    rw [← f.toAlgHom_ι, ι_conormalMap_mk, AlgHom.commutes]).symm

/-- **Additivity.** The conormal map of the Baer sum of two extensions is the sum of their conormal
maps. -/
theorem conormalMap_baerSum (F : SquareZeroExtension.{w} A B M) :
    (baerSum E F).conormalMap h = E.conormalMap h + F.conormalMap h :=
  cotangent_hom_ext h fun r hr ↦ ((baerSum E F).conormalMap_mk_eq_iff h hr).2 <| by
    rw [LinearMap.add_apply, ← baerSumMk_ι_ι, ← (baerSumMk E F).commutes r]
    congr 1
    ext <;> simp

/-- **Naturality in the module.** The conormal map of the pushout of `E` along `g : M → N` is the
conormal map of `E` followed by `g`. -/
theorem conormalMap_pushout (g : M →ₗ[B] N) :
    (E.pushout g).conormalMap h = g ∘ₗ E.conormalMap h :=
  cotangent_hom_ext h fun r hr ↦ ((E.pushout g).conormalMap_mk_eq_iff h hr).2 <| by
    rw [LinearMap.comp_apply, ← toPushout_ι, ι_conormalMap_mk, AlgHom.commutes]

/-- An extension of `B` by `M` splits if and only if its conormal map vanishes: a splitting is an
`A`-algebra map `B → E`, that is, a map out of `A` killing `I`. -/
theorem conormalMap_eq_zero_iff : E.conormalMap h = 0 ↔ Nonempty E.Splitting := by
  refine ⟨fun h0 ↦ ?_, fun ⟨s⟩ ↦ cotangent_hom_ext h fun r hr ↦ ?_⟩
  · have hker (r : A) (hr : r ∈ RingHom.ker (Algebra.ofId A B : A →+* B)) :
        Algebra.ofId A E.Ring r = 0 := by
      rw [Algebra.ofId_apply, ← E.ι_conormalMap_mk h hr, h0, LinearMap.zero_apply, map_zero]
    refine ⟨⟨(Ideal.Quotient.liftₐ _ (Algebra.ofId A E.Ring) hker).comp
      (Ideal.quotientKerAlgEquivOfSurjective h).symm.toAlgHom, fun b ↦ ?_⟩⟩
    obtain ⟨a, rfl⟩ := h b
    simp
  · rw [LinearMap.zero_apply, conormalMap_mk_eq_iff, map_zero, ← s.toAlgHom.commutes,
      RingHom.mem_ker.1 hr, map_zero]

/-- The conormal map of the extension `A/I² → B` of `B` by `I/I²` is the identity. -/
@[simp]
theorem conormalMap_toSquareZeroExtension :
    (Extension.ofSurjective (Algebra.ofId A B) h).toSquareZeroExtension.conormalMap h =
      LinearMap.id :=
  cotangent_hom_ext h fun _ hr ↦ (conormalMap_mk_eq_iff h _ hr).2 rfl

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

/-- Every square-zero extension `E` of `B` by `M` receives a morphism from the extension built from
its conormal map, induced by the map `A/I² → E` through which `A → E` factors. -/
noncomputable def ofConormalMapHom (E : SquareZeroExtension.{max u t} A B M) :
    ofConormalMap h (E.conormalMap h) ⟶ E :=
  pushoutDesc E (Ideal.Quotient.liftₐ _ (Algebra.ofId A E.Ring)
      fun _ hr ↦ E.algebraMap_eq_zero_of_mem_ker_sq hr)
    (fun x ↦ by
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
      exact (E.π.commutes x).trans rfl)
    fun m ↦ by
      obtain ⟨r, hr, rfl⟩ := exists_mk_eq h m
      exact (E.ι_conormalMap_mk h hr).symm

/-- An extension and the extension built from its conormal map have the same class. -/
theorem extensionClass_ofConormalMap_conormalMap (E : SquareZeroExtension.{max u t} A B M) :
    (ofConormalMap h (E.conormalMap h)).extensionClass = E.extensionClass :=
  extensionClass_eq_extensionClass_iff.2 ⟨ofConormalMapHom h E⟩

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
theorem conormalEquiv_map {N : Type t} [AddCommGroup N] [Module B N] (g : M →ₗ[B] N)
    (x : Exal A B M) : conormalEquiv h (Exal.map g x) = g ∘ₗ conormalEquiv h x := by
  obtain ⟨E, rfl⟩ := extensionClass_surjective x
  rw [map_extensionClass, conormalEquiv_extensionClass, conormalEquiv_extensionClass,
    conormalMap_pushout]

end Exal

end TauCeti

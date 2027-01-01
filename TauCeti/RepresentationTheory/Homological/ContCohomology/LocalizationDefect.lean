/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Homological.ContCohomology.Sha
public import TauCeti.RepresentationTheory.Homological.ContCohomology.InnerConjugation
import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Map
import TauCeti.RepresentationTheory.Homological.ContCohomology.Additive

/-!
# Localization defects of Galois modules

Let `K` be a field, `f v` a family of field extensions of `K` indexed by `v : V` and `A` a
topological representation of the absolute Galois group `G_K`. Each `f v` gives a localization map
`Hⁿ(G_K, A) → Hⁿ(G_{f v}, A)`, restriction along Mathlib's `Field.absoluteGaloisGroup.map`, and
together they form the map to the product

```text
loc : Hⁿ(G_K, A) → ∏_v Hⁿ(G_{f v}, A).
```

Its kernel is Mathlib's Tate–Shafarevich group `ContinuousCohomology.tateShafarevich f A n`. This
file defines its cokernel, the **localization defect**

```text
defect(A) = coker( Hⁿ(G_K, A) → ∏_v Hⁿ(G_{f v}, A) ),
```

which measures the failure of a family of local classes to come from a single global class. For a
number field `K`, a finite set `S` of places and the completions `K_v` at `v ∈ S`, the defect in
degree one is the group `coker(H¹(K, A) → ∏_{v ∈ S} H¹(K_v, A))` whose Pontryagin dual global
duality identifies with `Sha¹_S(K, A^D) / Sha¹(K, A^D)`; it is the obstruction to prescribing the
local behaviour of a global class at the places of `S`.

The defect is functorial in the coefficients and, for subsets `S ⊆ T` of the index set, the
restriction of local families from `T` to `S` induces a surjection of defects. As for the
Tate–Shafarevich group, the defect does not depend on the embeddings of algebraic closures chosen
by `Field.absoluteGaloisGroup.map`: any family of conjugate decomposition maps gives an isomorphic
cokernel, because inner automorphisms act trivially on cohomology.

## Main definitions

* `TauCeti.ContinuousCohomology.LocalCohomologyPi`: the product `∏_v Hⁿ(G_{f v}, A)`.
* `TauCeti.ContinuousCohomology.localizationPi`: the localization map to this product.
* `TauCeti.ContinuousCohomology.localizationDefect`: its cokernel, with the projection
  `TauCeti.ContinuousCohomology.localizationDefect.mk` and the universal property
  `TauCeti.ContinuousCohomology.localizationDefect.lift`.
* `TauCeti.ContinuousCohomology.localizationDefectMap`: the map of defects induced by a morphism
  of representations.
* `TauCeti.ContinuousCohomology.localizationDefectRestrict`: the map of defects induced by
  restricting local families to a smaller set of indices.
* `TauCeti.ContinuousCohomology.localizationDefectEquivOfConj`: the isomorphism between the defect
  and the cokernel of the localization along conjugate decomposition maps.

## Main results

* `TauCeti.ContinuousCohomology.ker_localizationPi`: the kernel of the localization map is the
  Tate–Shafarevich group.
* `TauCeti.ContinuousCohomology.localizationDefect.mk_eq_zero_iff`: a family of local classes has
  zero defect exactly when it is the localization of a global class.
* `TauCeti.ContinuousCohomology.subsingleton_localizationDefect_iff`: the defect vanishes exactly
  when the localization map is surjective; it vanishes for the empty family
  (`TauCeti.ContinuousCohomology.subsingleton_localizationDefect_of_isEmpty`) and for the zero
  module (`TauCeti.ContinuousCohomology.subsingleton_localizationDefect_of_subsingleton`).
* `TauCeti.ContinuousCohomology.localizationDefectMap_id`,
  `TauCeti.ContinuousCohomology.localizationDefectMap_comp`,
  `TauCeti.ContinuousCohomology.localizationDefectMap_add`,
  `TauCeti.ContinuousCohomology.localizationDefectMap_zero`: functoriality and additivity.
* `TauCeti.ContinuousCohomology.localizationDefectRestrict_surjective`: restriction of defects to a
  smaller set of indices is surjective.
* `TauCeti.ContinuousCohomology.nonempty_localizationDefect_addEquiv_of_intertwining`: the defect
  can be computed with any embeddings of algebraic closures.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Chapter VIII, §6.
* C. Demarche, G. Lucchini Arteche, D. Neftin, *The Grunwald problem and approximation properties
  for homogeneous spaces*, Ann. Inst. Fourier **67** (2017), §2.6, Proposition 2.5.
* A. Schmidt, K. Wingberg, *Safarevic's theorem on solvable groups as Galois groups*,
  arXiv:math/9809211v1, Definitions 8 and 9 and Lemma 10.
-/

public section

noncomputable section

open CategoryTheory

namespace TauCeti.ContinuousCohomology

open _root_.ContinuousCohomology

universe u v

variable {K : Type u} {V : Type v} [Field K] (f : V → Type u) [∀ v, Field (f v)]
  [∀ v, Algebra K (f v)] (A B C : TopRep ℤ (Field.absoluteGaloisGroup K)) (n : ℕ)

/-- The product `∏_v Hⁿ(G_{f v}, A)` of the local cohomology groups, where `A` is a representation
of `G_{f v}` by restriction along the decomposition map `Field.absoluteGaloisGroup.map`. -/
abbrev LocalCohomologyPi : Type _ :=
  ∀ v, continuousCohomology n (TopRep.res
    (Field.absoluteGaloisGroup.map (algebraMap K (f v)) :
      Field.absoluteGaloisGroup (f v) →* Field.absoluteGaloisGroup K) A)

/-- **The localization map** `Hⁿ(G_K, A) → ∏_v Hⁿ(G_{f v}, A)`, whose coordinates are the
restrictions along the decomposition maps. -/
def localizationPi : continuousCohomology n A →+ LocalCohomologyPi f A n :=
  AddMonoidHom.pi fun v ↦
    (resMap (Field.absoluteGaloisGroup.map (algebraMap K (f v))) (𝟙 _) n).hom.toAddMonoidHom

@[simp]
theorem localizationPi_apply (x : continuousCohomology n A) (v : V) :
    localizationPi f A n x v =
      (resMap (Field.absoluteGaloisGroup.map (algebraMap K (f v))) (𝟙 _) n).hom x :=
  (rfl)

/-- **The kernel of the localization map is the Tate–Shafarevich group.** -/
theorem ker_localizationPi : (localizationPi f A n).ker = tateShafarevich f A n :=
  (tateShafarevich_eq_ker_pi f A n).symm

/-- **The localization defect** `coker(Hⁿ(G_K, A) → ∏_v Hⁿ(G_{f v}, A))`: families of local
classes modulo the localizations of global classes. -/
def localizationDefect : Type _ :=
  LocalCohomologyPi f A n ⧸ (localizationPi f A n).range

instance : AddCommGroup (localizationDefect f A n) :=
  inferInstanceAs (AddCommGroup (LocalCohomologyPi f A n ⧸ (localizationPi f A n).range))

namespace localizationDefect

/-- The class in the localization defect of a family of local classes. -/
def mk : LocalCohomologyPi f A n →+ localizationDefect f A n :=
  QuotientAddGroup.mk' (localizationPi f A n).range

variable {f A n}

theorem mk_surjective : Function.Surjective (mk f A n) :=
  QuotientAddGroup.mk'_surjective _

/-- **A family of local classes has zero defect exactly when it comes from a global class.** -/
theorem mk_eq_zero_iff {y : LocalCohomologyPi f A n} :
    mk f A n y = 0 ↔ ∃ x, localizationPi f A n x = y :=
  QuotientAddGroup.eq_zero_iff y

/-- Two families of local classes have the same defect exactly when they differ by the
localization of a global class. -/
theorem mk_eq_mk_iff {y z : LocalCohomologyPi f A n} :
    mk f A n y = mk f A n z ↔ ∃ x, localizationPi f A n x = y - z := by
  rw [← sub_eq_zero, ← map_sub, mk_eq_zero_iff]

@[simp]
theorem mk_localizationPi (x : continuousCohomology n A) :
    mk f A n (localizationPi f A n x) = 0 :=
  mk_eq_zero_iff.2 ⟨x, rfl⟩

/-- The kernel of the projection to the defect is the image of the localization map, so that
`0 → Sha → Hⁿ(G_K, A) → ∏_v Hⁿ(G_{f v}, A) → defect → 0` is exact. -/
theorem ker_mk : (mk f A n).ker = (localizationPi f A n).range :=
  QuotientAddGroup.ker_mk' _

/-- Two homomorphisms out of the defect agree if they agree on classes of families. -/
@[ext]
theorem hom_ext {M : Type*} [AddMonoid M] {g h : localizationDefect f A n →+ M}
    (hgh : g.comp (mk f A n) = h.comp (mk f A n)) : g = h :=
  QuotientAddGroup.addMonoidHom_ext _ hgh

/-- **The universal property of the defect**: a homomorphism out of the product of the local
groups that kills the localizations of global classes factors through the defect. -/
def lift {M : Type*} [AddMonoid M] (g : LocalCohomologyPi f A n →+ M)
    (hg : ∀ x, g (localizationPi f A n x) = 0) : localizationDefect f A n →+ M :=
  QuotientAddGroup.lift _ g (by rintro _ ⟨x, rfl⟩; exact hg x)

@[simp]
theorem lift_mk {M : Type*} [AddMonoid M] (g : LocalCohomologyPi f A n →+ M)
    (hg : ∀ x, g (localizationPi f A n x) = 0) (y : LocalCohomologyPi f A n) :
    lift g hg (mk f A n y) = g y :=
  (rfl)

end localizationDefect

open localizationDefect

variable {f A n}

/-- **The defect vanishes exactly when every family of local classes is the localization of a
global class.** -/
theorem subsingleton_localizationDefect_iff :
    Subsingleton (localizationDefect f A n) ↔ Function.Surjective (localizationPi f A n) := by
  refine ⟨fun _ y ↦ mk_eq_zero_iff.1 (Subsingleton.elim _ _), fun h ↦ ⟨fun a b ↦ ?_⟩⟩
  obtain ⟨y, rfl⟩ := mk_surjective a
  obtain ⟨z, rfl⟩ := mk_surjective b
  exact mk_eq_mk_iff.2 (h (y - z))

variable (f A n)

/-- The defect of the empty family vanishes. For the family of completions at the places of a set
`S`, this is the case `S = ∅`. -/
theorem subsingleton_localizationDefect_of_isEmpty [IsEmpty V] :
    Subsingleton (localizationDefect f A n) :=
  subsingleton_localizationDefect_iff.2 fun _ ↦ ⟨0, Subsingleton.elim _ _⟩

/-- The defect of the zero module vanishes. -/
theorem subsingleton_localizationDefect_of_subsingleton [Subsingleton A] :
    Subsingleton (localizationDefect f A n) := by
  have (v : V) : Subsingleton (continuousCohomology n (TopRep.res
      (Field.absoluteGaloisGroup.map (algebraMap K (f v)) :
        Field.absoluteGaloisGroup (f v) →* Field.absoluteGaloisGroup K) A)) :=
    have : Subsingleton (TopRep.res (Field.absoluteGaloisGroup.map (algebraMap K (f v)) :
        Field.absoluteGaloisGroup (f v) →* Field.absoluteGaloisGroup K) A) := ‹Subsingleton A›
    subsingleton_continuousCohomology_of_subsingleton _ n
  exact subsingleton_localizationDefect_iff.2 fun _ ↦ ⟨0, Subsingleton.elim _ _⟩

/-! ### Functoriality in the coefficients -/

variable {A B C}

/-- The map `∏_v Hⁿ(G_{f v}, A) → ∏_v Hⁿ(G_{f v}, B)` induced coordinatewise by a morphism of
representations `A ⟶ B`. -/
def localCohomologyPiMap (φ : A ⟶ B) : LocalCohomologyPi f A n →+ LocalCohomologyPi f B n :=
  AddMonoidHom.pi fun v ↦
    ((continuousCohomologyFunctor ℤ _ n).map ((TopRep.resFunctor _).map φ)).hom.toAddMonoidHom.comp
      (Pi.evalAddMonoidHom _ v)

@[simp]
theorem localCohomologyPiMap_apply (φ : A ⟶ B) (y : LocalCohomologyPi f A n) (v : V) :
    localCohomologyPiMap f n φ y v =
      ((continuousCohomologyFunctor ℤ _ n).map ((TopRep.resFunctor
        (Field.absoluteGaloisGroup.map (algebraMap K (f v)) :
          Field.absoluteGaloisGroup (f v) →* Field.absoluteGaloisGroup K)).map φ)).hom (y v) :=
  (rfl)

variable (A) in
@[simp]
theorem localCohomologyPiMap_id : localCohomologyPiMap f n (𝟙 A) = .id _ := by
  ext y v
  rw [localCohomologyPiMap_apply, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
  exact ConcreteCategory.id_apply _

@[simp]
theorem localCohomologyPiMap_comp (φ : A ⟶ B) (ψ : B ⟶ C) :
    localCohomologyPiMap f n (φ ≫ ψ) =
      (localCohomologyPiMap f n ψ).comp (localCohomologyPiMap f n φ) := by
  ext y v
  rw [localCohomologyPiMap_apply, AddMonoidHom.comp_apply, localCohomologyPiMap_apply,
    localCohomologyPiMap_apply, CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp,
    TopModuleCat.hom_comp, ContinuousLinearMap.comp_apply]

@[simp]
theorem localCohomologyPiMap_add (φ ψ : A ⟶ B) :
    localCohomologyPiMap f n (φ + ψ) = localCohomologyPiMap f n φ + localCohomologyPiMap f n ψ := by
  ext y v
  rw [localCohomologyPiMap_apply, _root_.add_apply, Pi.add_apply, localCohomologyPiMap_apply,
    localCohomologyPiMap_apply, Functor.map_add, Functor.map_add, TopModuleCat.hom_add,
    _root_.add_apply]

@[simp]
theorem localCohomologyPiMap_zero : localCohomologyPiMap f n (0 : A ⟶ B) = 0 := by
  ext y v
  rw [localCohomologyPiMap_apply, Functor.map_zero, Functor.map_zero, TopModuleCat.hom_zero_apply,
    _root_.zero_apply, Pi.zero_apply]

/-- **Localization is natural in the coefficients.** -/
theorem localizationPi_comp_coeffMap (φ : A ⟶ B) :
    (localizationPi f B n).comp ((continuousCohomologyFunctor ℤ _ n).map φ).hom.toAddMonoidHom =
      (localCohomologyPiMap f n φ).comp (localizationPi f A n) := by
  ext x v
  have h := congr(($(map_comp_coeffMap (Field.absoluteGaloisGroup.map (algebraMap K (f v)))
    (𝟙 _) (𝟙 _) φ ((TopRep.resFunctor _).map φ)
    ((Category.comp_id _).trans (Category.id_comp _).symm) n)).hom x)
  rw [TopModuleCat.hom_comp, TopModuleCat.hom_comp, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply] at h
  exact h.symm

/-- **The map of localization defects** induced by a morphism of representations. -/
def localizationDefectMap (φ : A ⟶ B) : localizationDefect f A n →+ localizationDefect f B n :=
  QuotientAddGroup.map _ _ (localCohomologyPiMap f n φ) <| by
    rintro _ ⟨x, rfl⟩
    exact ⟨((continuousCohomologyFunctor ℤ _ n).map φ).hom x,
      congr($(localizationPi_comp_coeffMap f n φ) x)⟩

@[simp]
theorem localizationDefectMap_mk (φ : A ⟶ B) (y : LocalCohomologyPi f A n) :
    localizationDefectMap f n φ (mk f A n y) = mk f B n (localCohomologyPiMap f n φ y) :=
  (rfl)

variable (A) in
@[simp]
theorem localizationDefectMap_id : localizationDefectMap f n (𝟙 A) = .id _ := by
  ext y
  simp

/-- The map of localization defects is functorial in the representation. -/
@[simp]
theorem localizationDefectMap_comp (φ : A ⟶ B) (ψ : B ⟶ C) :
    localizationDefectMap f n (φ ≫ ψ) =
      (localizationDefectMap f n ψ).comp (localizationDefectMap f n φ) := by
  ext y
  simp

/-- The map of localization defects is additive in the morphism of representations. -/
@[simp]
theorem localizationDefectMap_add (φ ψ : A ⟶ B) :
    localizationDefectMap f n (φ + ψ) =
      localizationDefectMap f n φ + localizationDefectMap f n ψ := by
  ext y
  simp

/-- The zero morphism of representations induces the zero map of localization defects. -/
@[simp]
theorem localizationDefectMap_zero : localizationDefectMap f n (0 : A ⟶ B) = 0 := by
  ext y
  simp

/-! ### Restriction to a smaller set of indices -/

variable (A) {S T U : Set V}

/-- Restriction of a family of local classes indexed by `T` to the indices in `S ⊆ T`. -/
def localCohomologyPiRestrict (h : S ⊆ T) :
    LocalCohomologyPi (fun v : T ↦ f v) A n →+ LocalCohomologyPi (fun v : S ↦ f v) A n :=
  AddMonoidHom.pi fun v ↦ Pi.evalAddMonoidHom _ (Set.inclusion h v)

@[simp]
theorem localCohomologyPiRestrict_apply (h : S ⊆ T) (y : LocalCohomologyPi (fun v : T ↦ f v) A n)
    (v : S) : localCohomologyPiRestrict f A n h y v = y (Set.inclusion h v) :=
  (rfl)

/-- Restriction of families of local classes is surjective. -/
theorem localCohomologyPiRestrict_surjective (h : S ⊆ T) :
    Function.Surjective (localCohomologyPiRestrict f A n h) := by
  classical
  intro y
  refine ⟨fun v ↦ if hv : (v : V) ∈ S then y ⟨v, hv⟩ else 0, funext fun v ↦ ?_⟩
  simp [v.property]

/-- Localizing at the indices of `S` is localizing at the indices of `T ⊇ S` and then restricting
to `S`. -/
theorem localCohomologyPiRestrict_comp_localizationPi (h : S ⊆ T) :
    (localCohomologyPiRestrict f A n h).comp (localizationPi (fun v : T ↦ f v) A n) =
      localizationPi (fun v : S ↦ f v) A n :=
  (rfl)

/-- **Restriction of localization defects** from the indices in `T` to those in `S ⊆ T`. -/
def localizationDefectRestrict (h : S ⊆ T) :
    localizationDefect (fun v : T ↦ f v) A n →+ localizationDefect (fun v : S ↦ f v) A n :=
  QuotientAddGroup.map _ _ (localCohomologyPiRestrict f A n h) <| by
    rintro _ ⟨x, rfl⟩
    exact ⟨x, rfl⟩

@[simp]
theorem localizationDefectRestrict_mk (h : S ⊆ T) (y : LocalCohomologyPi (fun v : T ↦ f v) A n) :
    localizationDefectRestrict f A n h (mk _ A n y) =
      mk _ A n (localCohomologyPiRestrict f A n h y) :=
  (rfl)

/-- **Restriction of localization defects is surjective**: a smaller set of local conditions is
no harder to satisfy. -/
theorem localizationDefectRestrict_surjective (h : S ⊆ T) :
    Function.Surjective (localizationDefectRestrict f A n h) := by
  intro d
  obtain ⟨y, rfl⟩ := mk_surjective d
  obtain ⟨z, rfl⟩ := localCohomologyPiRestrict_surjective f A n h y
  exact ⟨mk _ A n z, rfl⟩

@[simp]
theorem localizationDefectRestrict_refl :
    localizationDefectRestrict f A n (subset_refl T) = .id _ := by
  ext y
  rfl

@[simp]
theorem localizationDefectRestrict_comp (hST : S ⊆ T) (hTU : T ⊆ U) :
    (localizationDefectRestrict f A n hST).comp (localizationDefectRestrict f A n hTU) =
      localizationDefectRestrict f A n (hST.trans hTU) := by
  ext y
  rfl

variable {A} in
/-- Restriction of localization defects commutes with the maps induced by morphisms of
representations. -/
theorem localizationDefectRestrict_comp_localizationDefectMap (h : S ⊆ T) (φ : A ⟶ B) :
    (localizationDefectRestrict f B n h).comp (localizationDefectMap _ n φ) =
      (localizationDefectMap _ n φ).comp (localizationDefectRestrict f A n h) := by
  ext y
  rfl

/-! ### Independence of the embeddings of algebraic closures -/

variable {f A}

/-- The coordinatewise action of the `a v` on coefficients, between the local groups along the
decomposition maps and those along homomorphisms `φ v` of which they are the conjugates by `a v`. -/
private def localCohomologyPiConjEquiv
    (φ : ∀ v, Field.absoluteGaloisGroup (f v) →ₜ* Field.absoluteGaloisGroup K)
    (a : V → Field.absoluteGaloisGroup K)
    (ha : ∀ v g, Field.absoluteGaloisGroup.map (algebraMap K (f v)) g = (a v)⁻¹ * φ v g * a v) :
    LocalCohomologyPi f A n ≃+ ∀ v, continuousCohomology n
      (TopRep.res (φ v : Field.absoluteGaloisGroup (f v) →* Field.absoluteGaloisGroup K) A) :=
  AddEquiv.piCongrRight fun v ↦ ((continuousCohomologyFunctor ℤ _ n).mapIso
    (resConjIso A (a v) (ha v))).toContinuousLinearEquiv.toLinearEquiv.toAddEquiv

private theorem localCohomologyPiConjEquiv_apply
    (φ : ∀ v, Field.absoluteGaloisGroup (f v) →ₜ* Field.absoluteGaloisGroup K)
    (a : V → Field.absoluteGaloisGroup K)
    (ha : ∀ v g, Field.absoluteGaloisGroup.map (algebraMap K (f v)) g = (a v)⁻¹ * φ v g * a v)
    (y : LocalCohomologyPi f A n) (v : V) :
    localCohomologyPiConjEquiv n φ a ha y v =
      ((continuousCohomologyFunctor ℤ _ n).map (resConjHom A (a v) (ha v))).hom (y v) := by
  simp [localCohomologyPiConjEquiv, Iso.toContinuousLinearEquiv]

private theorem localCohomologyPiConjEquiv_comp_localizationPi
    (φ : ∀ v, Field.absoluteGaloisGroup (f v) →ₜ* Field.absoluteGaloisGroup K)
    (a : V → Field.absoluteGaloisGroup K)
    (ha : ∀ v g, Field.absoluteGaloisGroup.map (algebraMap K (f v)) g = (a v)⁻¹ * φ v g * a v) :
    ((localCohomologyPiConjEquiv n φ a ha : LocalCohomologyPi f A n ≃+ _) : _ →+ _).comp
        (localizationPi f A n) =
      AddMonoidHom.pi fun v ↦ (resMap (φ v) (𝟙 _) n).hom.toAddMonoidHom :=
  AddMonoidHom.ext fun x ↦ funext fun v ↦ by
    rw [AddMonoidHom.comp_apply, AddMonoidHom.coe_ofClass, localCohomologyPiConjEquiv_apply,
      localizationPi_apply, AddMonoidHom.pi_apply]
    exact congr(($(map_comp_coeffMap_resConjHom A (a v) (φ v) _ (ha v) n)).hom x)

/-- **The localization defect along conjugate decomposition maps.** If each decomposition map
`G_{f v} → G_K` is the conjugate by `a v` of a homomorphism `φ v`, then the action of the `a v` on
the coefficients identifies the defect with the cokernel of the localization map along the `φ v`. -/
def localizationDefectEquivOfConj
    (φ : ∀ v, Field.absoluteGaloisGroup (f v) →ₜ* Field.absoluteGaloisGroup K)
    (a : V → Field.absoluteGaloisGroup K)
    (ha : ∀ v g, Field.absoluteGaloisGroup.map (algebraMap K (f v)) g = (a v)⁻¹ * φ v g * a v) :
    localizationDefect f A n ≃+
      (∀ v, continuousCohomology n
        (TopRep.res (φ v : Field.absoluteGaloisGroup (f v) →* Field.absoluteGaloisGroup K) A)) ⧸
        (AddMonoidHom.pi fun v ↦ (resMap (φ v) (𝟙 _) n).hom.toAddMonoidHom).range :=
  QuotientAddGroup.congr _ _ (localCohomologyPiConjEquiv n φ a ha) <| by
    rw [AddMonoidHom.map_range, localCohomologyPiConjEquiv_comp_localizationPi]

@[simp]
theorem localizationDefectEquivOfConj_mk
    (φ : ∀ v, Field.absoluteGaloisGroup (f v) →ₜ* Field.absoluteGaloisGroup K)
    (a : V → Field.absoluteGaloisGroup K)
    (ha : ∀ v g, Field.absoluteGaloisGroup.map (algebraMap K (f v)) g = (a v)⁻¹ * φ v g * a v)
    (y : LocalCohomologyPi f A n) :
    localizationDefectEquivOfConj n φ a ha (mk f A n y) =
      QuotientAddGroup.mk fun v ↦
        ((continuousCohomologyFunctor ℤ _ n).map (resConjHom A (a v) (ha v))).hom (y v) :=
  (QuotientAddGroup.congr_mk _ _ _ _ y).trans
    (congrArg _ (funext fun v ↦ localCohomologyPiConjEquiv_apply n φ a ha y v))

/-- **The localization defect does not depend on the embeddings of algebraic closures.** For each
`v` let `ι v : Kᵃˡᵍ → (f v)ᵃˡᵍ` be any embedding over `K`, and let `φ v : G_{f v} → G_K` be
restriction along `ι v`. Then the cokernel of the localization map along the `φ v` is isomorphic
to the localization defect. -/
theorem nonempty_localizationDefect_addEquiv_of_intertwining
    (ι : ∀ v, AlgebraicClosure K →+* AlgebraicClosure (f v))
    (hι : ∀ v c, ι v (algebraMap K (AlgebraicClosure K) c) =
      algebraMap (f v) (AlgebraicClosure (f v)) (algebraMap K (f v) c))
    (φ : ∀ v, Field.absoluteGaloisGroup (f v) →ₜ* Field.absoluteGaloisGroup K)
    (hφ : ∀ v (g : Field.absoluteGaloisGroup (f v)) (x : AlgebraicClosure K),
      ι v (DFunLike.coe (F := Gal(AlgebraicClosure K/K)) (φ v g) x) =
        DFunLike.coe (F := Gal(AlgebraicClosure (f v)/f v)) g (ι v x)) :
    Nonempty (localizationDefect f A n ≃+
      (∀ v, continuousCohomology n
        (TopRep.res (φ v : Field.absoluteGaloisGroup (f v) →* Field.absoluteGaloisGroup K) A)) ⧸
        (AddMonoidHom.pi fun v ↦ (resMap (φ v) (𝟙 _) n).hom.toAddMonoidHom).range) := by
  choose a ha using fun v ↦
    exists_absoluteGaloisGroup_map_eq_conj (algebraMap K (f v)) (ι v) (hι v) (φ v) (hφ v)
  exact ⟨localizationDefectEquivOfConj n φ a ha⟩

end TauCeti.ContinuousCohomology

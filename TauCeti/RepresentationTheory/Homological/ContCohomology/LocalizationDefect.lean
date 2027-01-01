/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Homological.ContCohomology.Sha
public import TauCeti.RepresentationTheory.Homological.ContCohomology.InnerConjugation
import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Map
import TauCeti.Logic.Function.Extend
import TauCeti.RepresentationTheory.Homological.ContCohomology.Additive

/-!
# Localization defects of Galois modules

Let `G` be a topological group, `A` a topological representation of `G` and `φ v : H v →ₜ* G` a
family of continuous homomorphisms indexed by `v : V`. Restriction along each `φ v` gives a map
`Hⁿ(G, A) → Hⁿ(H v, A)`, and together they form the **localization map**

```text
loc : Hⁿ(G, A) → ∏_v Hⁿ(H v, A).
```

This file defines its cokernel, the **localization defect**

```text
defect(A) = coker( Hⁿ(G, A) → ∏_v Hⁿ(H v, A) ),
```

which measures the failure of a family of local classes to come from a single global class.

The main case is that of a field `K`, a family `f v` of field extensions of `K`, and the
decomposition maps `Field.absoluteGaloisGroup.map (algebraMap K (f v)) : G_{f v} → G_K`. Then
the kernel of `loc` is Mathlib's Tate–Shafarevich group
`ContinuousCohomology.tateShafarevich f A n`.
For a number field `K`, a finite discrete `G_K`-module `A`, a finite set `S` of places and the
completions `K_v` at `v ∈ S`, the defect in degree one is the group
`coker(H¹(K, A) → ∏_{v ∈ S} H¹(K_v, A))`. Global duality identifies its Pontryagin dual with
`Sha¹_S(K, A^D) / Sha¹(K, A^D)`, where `A^D = Hom(A, μ_∞)` is the Cartier dual and `Sha¹_S` is the
group of classes in `H¹(K, A^D)` that vanish at every place outside `S`. The defect is the
obstruction to prescribing the local behaviour of a global class at the places of `S`. Other
sources, such as the Galois group `G_S` of the maximal extension unramified outside `S`, are
covered by the general family `φ`.

The defect is functorial in the coefficients, and reindexing a family along a map `e : W → V`
induces a map of defects, which is surjective when `e` is injective. The defect only depends on
the conjugacy classes of the `φ v`, because inner automorphisms act trivially on cohomology. In
particular it does not depend on the embeddings of algebraic closures chosen by
`Field.absoluteGaloisGroup.map`.

## Main definitions

* `TauCeti.ContinuousCohomology.LocalCohomologyPi`: the product `∏_v Hⁿ(H v, A)`.
* `TauCeti.ContinuousCohomology.localizationPi`: the localization map to this product.
* `TauCeti.ContinuousCohomology.localizationDefect`: its cokernel, with the projection
  `TauCeti.ContinuousCohomology.localizationDefect.mk` and the universal property
  `TauCeti.ContinuousCohomology.localizationDefect.lift`.
* `TauCeti.ContinuousCohomology.localizationDefectMap`: the map of defects induced by a morphism
  of representations.
* `TauCeti.ContinuousCohomology.localizationDefectRestrict`: the map of defects induced by
  reindexing local families along a map of index types.
* `TauCeti.ContinuousCohomology.localizationDefectEquivOfConj`: the isomorphism between the
  defects of two conjugate families of homomorphisms.

## Main results

* `TauCeti.ContinuousCohomology.ker_localizationPi`: for the decomposition maps of a family of
  field extensions, the kernel of the localization map is the Tate–Shafarevich group.
* `TauCeti.ContinuousCohomology.localizationDefect.mk_eq_zero_iff`: a family of local classes has
  zero defect exactly when it is the localization of a global class.
* `TauCeti.ContinuousCohomology.subsingleton_localizationDefect_iff`: the defect vanishes exactly
  when the localization map is surjective; it vanishes for the empty family
  (`TauCeti.ContinuousCohomology.subsingleton_localizationDefect_of_isEmpty`) and for the zero
  module (`TauCeti.ContinuousCohomology.subsingleton_localizationDefect_of_subsingleton`).
* `TauCeti.ContinuousCohomology.localizationDefectMap_id`,
  `TauCeti.ContinuousCohomology.localizationDefectMap_comp`,
  `TauCeti.ContinuousCohomology.localizationDefectMap_add`,
  `TauCeti.ContinuousCohomology.localizationDefectMap_zero`,
  `TauCeti.ContinuousCohomology.localizationDefectMap_zsmul`: functoriality and additivity.
* `TauCeti.ContinuousCohomology.localizationDefectRestrict_surjective`: reindexing defects along an
  injective map, for instance restricting to a smaller set of places, is surjective.
* `TauCeti.ContinuousCohomology.nonempty_localizationDefect_addEquiv_of_intertwining`: the defect
  of a family of field extensions can be computed with any embeddings of algebraic closures.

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

universe u v w

section General

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {V : Type v}
  {H : V → Type u} [∀ v, Group (H v)] [∀ v, TopologicalSpace (H v)]
  [∀ v, IsTopologicalGroup (H v)] (φ : ∀ v, H v →ₜ* G) (A B C : TopRep ℤ G) (n : ℕ)

/-- The product `∏_v Hⁿ(H v, A)` of the local cohomology groups, where `A` is a representation of
`H v` by restriction along `φ v`. -/
abbrev LocalCohomologyPi : Type _ :=
  ∀ v, continuousCohomology n (TopRep.res (φ v : H v →* G) A)

/-- **The localization map** `Hⁿ(G, A) → ∏_v Hⁿ(H v, A)`, whose coordinates are the
restrictions along the `φ v`. -/
def localizationPi : continuousCohomology n A →+ LocalCohomologyPi φ A n :=
  AddMonoidHom.pi fun v ↦ (resMap (φ v) (𝟙 _) n).hom.toAddMonoidHom

@[simp]
theorem localizationPi_apply (x : continuousCohomology n A) (v : V) :
    localizationPi φ A n x v = (resMap (φ v) (𝟙 _) n).hom x :=
  (rfl)

/-- **The localization defect** `coker(Hⁿ(G, A) → ∏_v Hⁿ(H v, A))`: families of local classes
modulo the localizations of global classes. -/
def localizationDefect : Type _ :=
  LocalCohomologyPi φ A n ⧸ (localizationPi φ A n).range

instance : AddCommGroup (localizationDefect φ A n) :=
  inferInstanceAs (AddCommGroup (LocalCohomologyPi φ A n ⧸ (localizationPi φ A n).range))

namespace localizationDefect

/-- The class in the localization defect of a family of local classes. -/
def mk : LocalCohomologyPi φ A n →+ localizationDefect φ A n :=
  QuotientAddGroup.mk' (localizationPi φ A n).range

variable {φ A n}

theorem mk_surjective : Function.Surjective (mk φ A n) :=
  QuotientAddGroup.mk'_surjective _

/-- **A family of local classes has zero defect exactly when it comes from a global class.** -/
theorem mk_eq_zero_iff {y : LocalCohomologyPi φ A n} :
    mk φ A n y = 0 ↔ ∃ x, localizationPi φ A n x = y :=
  QuotientAddGroup.eq_zero_iff y

/-- Two families of local classes have the same defect exactly when they differ by the
localization of a global class. -/
theorem mk_eq_mk_iff {y z : LocalCohomologyPi φ A n} :
    mk φ A n y = mk φ A n z ↔ ∃ x, localizationPi φ A n x = y - z := by
  rw [← sub_eq_zero, ← map_sub, mk_eq_zero_iff]

@[simp]
theorem mk_localizationPi (x : continuousCohomology n A) :
    mk φ A n (localizationPi φ A n x) = 0 :=
  mk_eq_zero_iff.2 ⟨x, rfl⟩

/-- The kernel of the projection to the defect is the image of the localization map, so that
`Hⁿ(G, A) → ∏_v Hⁿ(H v, A) → defect → 0` is exact. -/
@[simp]
theorem ker_mk : (mk φ A n).ker = (localizationPi φ A n).range :=
  QuotientAddGroup.ker_mk' _

/-- Two homomorphisms out of the defect agree if they agree on classes of families. -/
@[ext]
theorem hom_ext {M : Type*} [AddMonoid M] {g h : localizationDefect φ A n →+ M}
    (hgh : g.comp (mk φ A n) = h.comp (mk φ A n)) : g = h :=
  QuotientAddGroup.addMonoidHom_ext _ hgh

/-- **The universal property of the defect**: a homomorphism out of the product of the local
groups that kills the localizations of global classes factors through the defect. -/
def lift {M : Type*} [AddMonoid M] (g : LocalCohomologyPi φ A n →+ M)
    (hg : ∀ x, g (localizationPi φ A n x) = 0) : localizationDefect φ A n →+ M :=
  QuotientAddGroup.lift _ g (by rintro _ ⟨x, rfl⟩; exact hg x)

@[simp]
theorem lift_mk {M : Type*} [AddMonoid M] (g : LocalCohomologyPi φ A n →+ M)
    (hg : ∀ x, g (localizationPi φ A n x) = 0) (y : LocalCohomologyPi φ A n) :
    lift g hg (mk φ A n y) = g y :=
  (rfl)

end localizationDefect

open localizationDefect

variable {φ A n}

/-- **The defect vanishes exactly when every family of local classes is the localization of a
global class.** -/
theorem subsingleton_localizationDefect_iff :
    Subsingleton (localizationDefect φ A n) ↔ Function.Surjective (localizationPi φ A n) := by
  refine ⟨fun _ y ↦ mk_eq_zero_iff.1 (Subsingleton.elim _ _), fun h ↦ ⟨fun a b ↦ ?_⟩⟩
  obtain ⟨y, rfl⟩ := mk_surjective a
  obtain ⟨z, rfl⟩ := mk_surjective b
  exact mk_eq_mk_iff.2 (h (y - z))

variable (φ A n)

/-- The defect of the empty family vanishes. For the family of completions at the places of a set
`S`, this is the case `S = ∅`. -/
theorem subsingleton_localizationDefect_of_isEmpty [IsEmpty V] :
    Subsingleton (localizationDefect φ A n) :=
  subsingleton_localizationDefect_iff.2 fun _ ↦ ⟨0, Subsingleton.elim _ _⟩

/-- The defect of the zero module vanishes. -/
theorem subsingleton_localizationDefect_of_subsingleton [Subsingleton A] :
    Subsingleton (localizationDefect φ A n) := by
  have (v : V) : Subsingleton (continuousCohomology n (TopRep.res (φ v : H v →* G) A)) :=
    have : Subsingleton (TopRep.res (φ v : H v →* G) A) := ‹Subsingleton A›
    subsingleton_continuousCohomology_of_subsingleton _ n
  exact subsingleton_localizationDefect_iff.2 fun _ ↦ ⟨0, Subsingleton.elim _ _⟩

/-! ### Functoriality in the coefficients -/

variable {A B C}

section PiMap

omit [IsTopologicalGroup G]

/-- The map `∏_v Hⁿ(H v, A) → ∏_v Hⁿ(H v, B)` induced coordinatewise by a morphism of
representations `A ⟶ B`. -/
def localCohomologyPiMap (a : A ⟶ B) : LocalCohomologyPi φ A n →+ LocalCohomologyPi φ B n :=
  AddMonoidHom.piMap fun v ↦
    ((continuousCohomologyFunctor ℤ _ n).map ((TopRep.resFunctor (φ v : H v →* G)).map a)).hom
      |>.toAddMonoidHom

@[simp]
theorem localCohomologyPiMap_apply (a : A ⟶ B) (y : LocalCohomologyPi φ A n) (v : V) :
    localCohomologyPiMap φ n a y v =
      ((continuousCohomologyFunctor ℤ _ n).map
        ((TopRep.resFunctor (φ v : H v →* G)).map a)).hom (y v) :=
  (rfl)

variable (A) in
@[simp]
theorem localCohomologyPiMap_id : localCohomologyPiMap φ n (𝟙 A) = .id _ := by
  ext y v
  rw [localCohomologyPiMap_apply, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
  exact ConcreteCategory.id_apply _

@[simp]
theorem localCohomologyPiMap_comp (a : A ⟶ B) (b : B ⟶ C) :
    localCohomologyPiMap φ n (a ≫ b) =
      (localCohomologyPiMap φ n b).comp (localCohomologyPiMap φ n a) := by
  ext y v
  rw [localCohomologyPiMap_apply, AddMonoidHom.comp_apply, localCohomologyPiMap_apply,
    localCohomologyPiMap_apply, CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp,
    TopModuleCat.hom_comp, ContinuousLinearMap.comp_apply]

@[simp]
theorem localCohomologyPiMap_add (a b : A ⟶ B) :
    localCohomologyPiMap φ n (a + b) = localCohomologyPiMap φ n a + localCohomologyPiMap φ n b := by
  ext y v
  rw [localCohomologyPiMap_apply, _root_.add_apply, Pi.add_apply, localCohomologyPiMap_apply,
    localCohomologyPiMap_apply, Functor.map_add, Functor.map_add, TopModuleCat.hom_add,
    _root_.add_apply]

@[simp]
theorem localCohomologyPiMap_zero : localCohomologyPiMap φ n (0 : A ⟶ B) = 0 := by
  ext y v
  rw [localCohomologyPiMap_apply, Functor.map_zero, Functor.map_zero, TopModuleCat.hom_zero_apply,
    _root_.zero_apply, Pi.zero_apply]

/-- An integer multiple of a morphism of representations induces the same multiple of its map of
products of local groups. -/
@[simp]
theorem localCohomologyPiMap_zsmul (k : ℤ) (a : A ⟶ B) :
    localCohomologyPiMap φ n (k • a) = k • localCohomologyPiMap φ n a :=
  map_zsmul (AddMonoidHom.mk' (localCohomologyPiMap φ n (A := A) (B := B))
    (localCohomologyPiMap_add φ n)) k a

end PiMap

/-- **Localization is natural in the coefficients**: this is the naturality of Mathlib's
restriction transformation `ContinuousCohomology.resNatTrans`. -/
theorem localizationPi_comp_coeffMap (a : A ⟶ B) :
    (localizationPi φ B n).comp ((continuousCohomologyFunctor ℤ _ n).map a).hom.toAddMonoidHom =
      (localCohomologyPiMap φ n a).comp (localizationPi φ A n) := by
  ext x v
  have h := congr(($((resNatTrans ℤ (φ v) n).naturality a)).hom x)
  rw [resNatTrans_app_eq_resMap, resNatTrans_app_eq_resMap, Functor.comp_map,
    TopModuleCat.hom_comp, TopModuleCat.hom_comp, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply] at h
  rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, localizationPi_apply,
    localCohomologyPiMap_apply, localizationPi_apply]
  exact h

/-- **The map of localization defects** induced by a morphism of representations. -/
def localizationDefectMap (a : A ⟶ B) : localizationDefect φ A n →+ localizationDefect φ B n :=
  QuotientAddGroup.map _ _ (localCohomologyPiMap φ n a) <| by
    rintro _ ⟨x, rfl⟩
    exact ⟨((continuousCohomologyFunctor ℤ _ n).map a).hom x,
      congr($(localizationPi_comp_coeffMap φ n a) x)⟩

@[simp]
theorem localizationDefectMap_mk (a : A ⟶ B) (y : LocalCohomologyPi φ A n) :
    localizationDefectMap φ n a (mk φ A n y) = mk φ B n (localCohomologyPiMap φ n a y) :=
  (rfl)

variable (A) in
@[simp]
theorem localizationDefectMap_id : localizationDefectMap φ n (𝟙 A) = .id _ := by
  ext y
  simp

/-- The map of localization defects is functorial in the representation. -/
@[simp]
theorem localizationDefectMap_comp (a : A ⟶ B) (b : B ⟶ C) :
    localizationDefectMap φ n (a ≫ b) =
      (localizationDefectMap φ n b).comp (localizationDefectMap φ n a) := by
  ext y
  simp

/-- The map of localization defects is additive in the morphism of representations. -/
@[simp]
theorem localizationDefectMap_add (a b : A ⟶ B) :
    localizationDefectMap φ n (a + b) =
      localizationDefectMap φ n a + localizationDefectMap φ n b := by
  ext y
  simp

/-- The zero morphism of representations induces the zero map of localization defects. -/
@[simp]
theorem localizationDefectMap_zero : localizationDefectMap φ n (0 : A ⟶ B) = 0 := by
  ext y
  simp

/-- An integer multiple of a morphism of representations induces the same multiple of its map of
localization defects. -/
@[simp]
theorem localizationDefectMap_zsmul (k : ℤ) (a : A ⟶ B) :
    localizationDefectMap φ n (k • a) = k • localizationDefectMap φ n a :=
  map_zsmul (AddMonoidHom.mk' (localizationDefectMap φ n (A := A) (B := B))
    (localizationDefectMap_add φ n)) k a

/-! ### Reindexing the family -/

variable (A) {W X : Type*}

section PiRestrict

omit [IsTopologicalGroup G]

/-- Reindexing a family of local classes along `e : W → V`. For the inclusion of a subset `S` of
the index set, this restricts a family of local classes to the indices in `S`. -/
def localCohomologyPiRestrict (e : W → V) :
    LocalCohomologyPi φ A n →+ LocalCohomologyPi (fun w ↦ φ (e w)) A n :=
  AddMonoidHom.pi fun w ↦ Pi.evalAddMonoidHom _ (e w)

@[simp]
theorem localCohomologyPiRestrict_apply (e : W → V) (y : LocalCohomologyPi φ A n) (w : W) :
    localCohomologyPiRestrict φ A n e y w = y (e w) :=
  (rfl)

/-- Reindexing families of local classes along an injective map is surjective. -/
theorem localCohomologyPiRestrict_surjective {e : W → V} (he : Function.Injective e) :
    Function.Surjective (localCohomologyPiRestrict φ A n e) :=
  he.surjective_pi_comp_right 0

@[simp]
theorem localCohomologyPiRestrict_id : localCohomologyPiRestrict φ A n id = .id _ := by
  ext y v
  rw [localCohomologyPiRestrict_apply, AddMonoidHom.id_apply]
  -- `id v` unfolds to `v`
  rfl

@[simp]
theorem localCohomologyPiRestrict_comp (e : W → V) (e' : X → W) :
    (localCohomologyPiRestrict (fun w ↦ φ (e w)) A n e').comp (localCohomologyPiRestrict φ A n e) =
      localCohomologyPiRestrict φ A n (e ∘ e') := by
  ext y x
  rw [AddMonoidHom.comp_apply, localCohomologyPiRestrict_apply, localCohomologyPiRestrict_apply,
    localCohomologyPiRestrict_apply]
  -- `(e ∘ e') x` unfolds to `e (e' x)`
  rfl

variable {A} in
/-- Reindexing families of local classes commutes with the maps induced by morphisms of
representations. -/
theorem localCohomologyPiRestrict_comp_localCohomologyPiMap (e : W → V) (a : A ⟶ B) :
    (localCohomologyPiRestrict φ B n e).comp (localCohomologyPiMap φ n a) =
      (localCohomologyPiMap _ n a).comp (localCohomologyPiRestrict φ A n e) := by
  ext y w
  rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, localCohomologyPiRestrict_apply,
    localCohomologyPiMap_apply, localCohomologyPiMap_apply, localCohomologyPiRestrict_apply]

end PiRestrict

/-- Localizing along the reindexed family is localizing along the original family and then
reindexing. -/
theorem localCohomologyPiRestrict_comp_localizationPi (e : W → V) :
    (localCohomologyPiRestrict φ A n e).comp (localizationPi φ A n) =
      localizationPi (fun w ↦ φ (e w)) A n := by
  ext x w
  rw [AddMonoidHom.comp_apply, localCohomologyPiRestrict_apply, localizationPi_apply,
    localizationPi_apply]

/-- **Reindexing of localization defects** along `e : W → V`. For the inclusion of a subset `S` of
the index set, this restricts the local conditions to the indices in `S`. -/
def localizationDefectRestrict (e : W → V) :
    localizationDefect φ A n →+ localizationDefect (fun w ↦ φ (e w)) A n :=
  QuotientAddGroup.map _ _ (localCohomologyPiRestrict φ A n e) <| by
    rintro _ ⟨x, rfl⟩
    exact ⟨x, congr($(localCohomologyPiRestrict_comp_localizationPi φ A n e) x).symm⟩

@[simp]
theorem localizationDefectRestrict_mk (e : W → V) (y : LocalCohomologyPi φ A n) :
    localizationDefectRestrict φ A n e (mk φ A n y) =
      mk _ A n (localCohomologyPiRestrict φ A n e y) :=
  (rfl)

/-- **Reindexing localization defects along an injective map is surjective**: in particular, a
smaller set of local conditions is no harder to satisfy. -/
theorem localizationDefectRestrict_surjective {e : W → V} (he : Function.Injective e) :
    Function.Surjective (localizationDefectRestrict φ A n e) := by
  intro d
  obtain ⟨y, rfl⟩ := mk_surjective d
  obtain ⟨z, rfl⟩ := localCohomologyPiRestrict_surjective φ A n he y
  exact ⟨mk φ A n z, localizationDefectRestrict_mk φ A n e z⟩

@[simp]
theorem localizationDefectRestrict_id : localizationDefectRestrict φ A n id = .id _ := by
  ext y
  simp only [AddMonoidHom.comp_apply, localizationDefectRestrict_mk, localCohomologyPiRestrict_id,
    AddMonoidHom.id_apply]
  -- the families `fun w ↦ φ (id w)` and `φ` agree by definition
  rfl

@[simp]
theorem localizationDefectRestrict_comp (e : W → V) (e' : X → W) :
    (localizationDefectRestrict (fun w ↦ φ (e w)) A n e').comp
        (localizationDefectRestrict φ A n e) =
      localizationDefectRestrict φ A n (e ∘ e') := by
  ext y
  simp only [AddMonoidHom.comp_apply, localizationDefectRestrict_mk]
  rw [← localCohomologyPiRestrict_comp, AddMonoidHom.comp_apply]
  -- the families `fun x ↦ φ (e (e' x))` and `fun x ↦ φ ((e ∘ e') x)` agree by definition
  rfl

variable {A} in
/-- Reindexing localization defects commutes with the maps induced by morphisms of
representations. -/
theorem localizationDefectRestrict_comp_localizationDefectMap (e : W → V) (a : A ⟶ B) :
    (localizationDefectRestrict φ B n e).comp (localizationDefectMap φ n a) =
      (localizationDefectMap _ n a).comp (localizationDefectRestrict φ A n e) := by
  ext y
  simp only [AddMonoidHom.comp_apply, localizationDefectMap_mk, localizationDefectRestrict_mk]
  exact congrArg (mk _ B n) congr($(localCohomologyPiRestrict_comp_localCohomologyPiMap φ n e a) y)

/-! ### Conjugate families -/

variable [LocallyCompactSpace G] {φ A}

/-- The coordinatewise action of the `a v` on coefficients, between the local groups along the
`φ v` and those along homomorphisms `ψ v` of which the `φ v` are the conjugates by `a v`. -/
private def localCohomologyPiConjEquiv (ψ : ∀ v, H v →ₜ* G) (a : V → G)
    (ha : ∀ v x, φ v x = (a v)⁻¹ * ψ v x * a v) :
    LocalCohomologyPi φ A n ≃+ LocalCohomologyPi ψ A n :=
  AddEquiv.piCongrRight fun v ↦ ((continuousCohomologyFunctor ℤ _ n).mapIso
    (resConjIso A (a v) (ha v))).toContinuousLinearEquiv.toLinearEquiv.toAddEquiv

omit [IsTopologicalGroup G] [LocallyCompactSpace G] in
private theorem localCohomologyPiConjEquiv_apply (ψ : ∀ v, H v →ₜ* G) (a : V → G)
    (ha : ∀ v x, φ v x = (a v)⁻¹ * ψ v x * a v) (y : LocalCohomologyPi φ A n) (v : V) :
    localCohomologyPiConjEquiv n ψ a ha y v =
      ((continuousCohomologyFunctor ℤ _ n).map (resConjHom A (a v) (ha v))).hom (y v) := by
  simp [localCohomologyPiConjEquiv, Iso.toContinuousLinearEquiv]

private theorem localCohomologyPiConjEquiv_comp_localizationPi (ψ : ∀ v, H v →ₜ* G) (a : V → G)
    (ha : ∀ v x, φ v x = (a v)⁻¹ * ψ v x * a v) :
    ((localCohomologyPiConjEquiv n ψ a ha : LocalCohomologyPi φ A n ≃+ _) : _ →+ _).comp
        (localizationPi φ A n) =
      localizationPi ψ A n :=
  AddMonoidHom.ext fun x ↦ funext fun v ↦ by
    rw [AddMonoidHom.comp_apply, AddMonoidHom.coe_ofClass, localCohomologyPiConjEquiv_apply,
      localizationPi_apply, localizationPi_apply,
      ← map_comp_coeffMap_resConjHom A (a v) (ψ v) (φ v) (ha v) n, TopModuleCat.hom_comp,
      ContinuousLinearMap.comp_apply]

/-- **The localization defects of conjugate families agree.** If each `φ v` is the conjugate by
`a v` of `ψ v`, then the action of the `a v` on the coefficients identifies the defects along the
`φ v` and along the `ψ v`. -/
def localizationDefectEquivOfConj (ψ : ∀ v, H v →ₜ* G) (a : V → G)
    (ha : ∀ v x, φ v x = (a v)⁻¹ * ψ v x * a v) :
    localizationDefect φ A n ≃+ localizationDefect ψ A n :=
  QuotientAddGroup.congr _ _ (localCohomologyPiConjEquiv n ψ a ha) <| by
    rw [AddMonoidHom.map_range, localCohomologyPiConjEquiv_comp_localizationPi]

@[simp]
theorem localizationDefectEquivOfConj_mk (ψ : ∀ v, H v →ₜ* G) (a : V → G)
    (ha : ∀ v x, φ v x = (a v)⁻¹ * ψ v x * a v) (y : LocalCohomologyPi φ A n) :
    localizationDefectEquivOfConj n ψ a ha (mk φ A n y) =
      mk ψ A n fun v ↦
        ((continuousCohomologyFunctor ℤ _ n).map (resConjHom A (a v) (ha v))).hom (y v) :=
  (QuotientAddGroup.congr_mk _ _ _ _ y).trans
    (congrArg _ (funext fun v ↦ localCohomologyPiConjEquiv_apply n ψ a ha y v))

end General

/-! ### Families of field extensions -/

section Field

variable {K : Type u} {V : Type v} [Field K] (f : V → Type u) [∀ v, Field (f v)]
  [∀ v, Algebra K (f v)] (A : TopRep ℤ (Field.absoluteGaloisGroup K)) (n : ℕ)

/-- **The kernel of the localization map along the decomposition maps of a family of field
extensions is the Tate–Shafarevich group.** -/
@[simp]
theorem ker_localizationPi :
    (localizationPi (fun v ↦ Field.absoluteGaloisGroup.map (algebraMap K (f v))) A n).ker =
      tateShafarevich f A n :=
  (tateShafarevich_eq_ker_pi f A n).symm

variable {f A}

/-- **The localization defect does not depend on the embeddings of algebraic closures.** For each
`v` let `ι v : Kᵃˡᵍ → (f v)ᵃˡᵍ` be any embedding over `K`, and let `ψ v : G_{f v} → G_K` be
restriction along `ι v`. Then the defect along the `ψ v` is isomorphic to the defect along the
decomposition maps `Field.absoluteGaloisGroup.map`. -/
theorem nonempty_localizationDefect_addEquiv_of_intertwining
    (ι : ∀ v, AlgebraicClosure K →+* AlgebraicClosure (f v))
    (hι : ∀ v c, ι v (algebraMap K (AlgebraicClosure K) c) =
      algebraMap (f v) (AlgebraicClosure (f v)) (algebraMap K (f v) c))
    (ψ : ∀ v, Field.absoluteGaloisGroup (f v) →ₜ* Field.absoluteGaloisGroup K)
    (hψ : ∀ v (g : Field.absoluteGaloisGroup (f v)) (x : AlgebraicClosure K),
      ι v (DFunLike.coe (F := Gal(AlgebraicClosure K/K)) (ψ v g) x) =
        DFunLike.coe (F := Gal(AlgebraicClosure (f v)/f v)) g (ι v x)) :
    Nonempty (localizationDefect (fun v ↦ Field.absoluteGaloisGroup.map (algebraMap K (f v))) A n ≃+
      localizationDefect ψ A n) := by
  choose a ha using fun v ↦
    exists_absoluteGaloisGroup_map_eq_conj (algebraMap K (f v)) (ι v) (hι v) (ψ v) (hψ v)
  exact ⟨localizationDefectEquivOfConj n ψ a ha⟩

end Field

end TauCeti.ContinuousCohomology

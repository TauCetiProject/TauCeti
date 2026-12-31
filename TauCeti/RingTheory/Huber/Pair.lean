/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Perfect
public import TauCeti.RingTheory.Huber.Basic
public import TauCeti.Topology.Algebra.Ring.Subring

import TauCeti.RingTheory.Huber.RingOfDefinition
import TauCeti.RingTheory.IntegralClosure.IntegrallyClosed
import TauCeti.RingTheory.IntegralClosure.Quotient

/-!
# Huber pairs

A *ring of integral elements* of a Huber ring `A` is an open subring `A⁺` which is integrally
closed in `A` and consists of power-bounded elements, and a *Huber pair* `(A, A⁺)` is a Huber
ring together with such a subring. Huber pairs are the affine objects of the theory: the adic
spectrum `Spa(A, A⁺)` is built from one.

A Huber ring has many rings of integral elements, so `A⁺` is carried as explicit data rather
than selected by a typeclass.

## Main definitions

* `TauCeti.Huber.IsRingOfIntegralElements`: `A⁺` is open, integrally closed in `A` in the
  sense of Mathlib's `IsIntegrallyClosedIn`, and contained in `A°`.
* `TauCeti.Huber.Pair`: a Huber pair, that is, a choice of `A⁺`.
* `TauCeti.Huber.Pair.Hom`: a continuous ring homomorphism carrying `A⁺` into `B⁺`, a
  `RingHomClass` through `TauCeti.Huber.Pair.Hom.toRingHom`.

## Main results

* `TauCeti.Huber.IsRingOfIntegralElements.mem_of_isTopologicallyNilpotent`: `A°° ⊆ A⁺` for
  every ring of integral elements.
* `TauCeti.Huber.IsRingOfIntegralElements.mem_iff_of_isTopologicallyNilpotent_sub`: elements
  congruent modulo a topologically nilpotent element lie in the same rings of integral elements.
* `TauCeti.Huber.IsRingOfIntegralElements.mem_of_pow_mem`: `A⁺` contains every element some
  positive power of which lies in `A⁺`.
* `TauCeti.Huber.IsRingOfIntegralElements.exists_isPseudoUniformizer`: in a Tate ring, `A⁺`
  contains a pseudouniformiser.
* `TauCeti.Huber.IsRingOfIntegralElements.isLocalization`: a Tate ring is the localisation of
  `A⁺` at the elements of `A⁺` which are units of the ambient ring.
* `TauCeti.Huber.IsRingOfIntegralElements.map`: an isomorphism of topological rings carries a
  ring of integral elements onto a ring of integral elements.
* `TauCeti.Huber.IsRingOfIntegralElements.comap_subtype`: `A⁺ ∩ S` is a ring of integral
  elements of every subring `S`.
* `TauCeti.Huber.isRingOfIntegralElements_powerBoundedSubring`, `TauCeti.Huber.Pair.powerBounded`:
  `A⁺ = A°` is a ring of integral elements, the largest one.
* `TauCeti.Huber.Pair.instPerfectRingPlus`: the plus ring of a Huber pair on a perfect ring is
  perfect.
* `TauCeti.Huber.Pair.discrete`, `TauCeti.Huber.Pair.Hom.ofDiscrete`: a discrete ring is a Huber
  pair with `A⁺ = A`, and any ring homomorphism between discrete rings is a morphism of discrete
  Huber pairs.
* `TauCeti.Huber.Pair.Hom.id`, `TauCeti.Huber.Pair.Hom.comp`: morphisms of Huber pairs compose,
  associatively and unitally (`TauCeti.Huber.Pair.Hom.comp_assoc`,
  `TauCeti.Huber.Pair.Hom.id_comp`, `TauCeti.Huber.Pair.Hom.comp_id`).
* `TauCeti.Huber.Pair.isRingOfIntegralElements_integralClosure`: the integral closure of an open
  subring contained in the power-bounded subring is a ring of integral elements.
* `TauCeti.Huber.plusClosure`, `TauCeti.Huber.isRingOfIntegralElements_plusClosure` and
  `TauCeti.Huber.plusClosure_le`: the smallest ring of integral elements containing a set of
  power-bounded elements, the integral closure of the subring it generates together with `A°°`.
* `TauCeti.Huber.map_plusClosure_le`: a continuous ring homomorphism `f` carries `plusClosure X`
  into `plusClosure (f '' X)`.
* `TauCeti.Huber.Pair.Hom.plusClosure_image_union_le`: for a morphism `f : (A, A⁺) → (B, B⁺)`
  and `E ⊆ B⁺`, `plusClosure (f(A⁺) ∪ E) ⊆ B⁺`.
* `TauCeti.Huber.Pair.quotient`: the quotient Huber pair, whose plus ring is the integral closure
  of the image of the original plus ring.
* `TauCeti.Huber.Pair.Hom.quotientLift`: the universal factorisation of a morphism annihilating
  the quotient ideal. For the kernel this map is injective
  (`TauCeti.Huber.Pair.Hom.quotientLift_ker_injective`).
* `TauCeti.Huber.Pair.Hom.isOpen_map_quotientLift`: the factorisation carries open ideals to
  ideals generating open ideals when the original morphism does.
* `TauCeti.Huber.Pair.comap_quotient_plus`: if `J ⊆ A⁺`, the plus ring of `(A ⧸ J, (A ⧸ J)⁺)`
  pulls back to `A⁺`, which holds for every ideal of square zero
  (`TauCeti.Huber.Pair.coe_subset_plus_of_sq_eq_bot`). So a continuous ring map lifting a morphism
  into the quotient pair is a morphism of Huber pairs (`TauCeti.Huber.Pair.Hom.liftQuotient`).

## Provenance

The selection of results follows AINTLIB's `AffinoidRings.lean`; its proofs were not used. That
AINTLIB file was also consulted for the quotient-pair construction and its universal property. Its
quotient uses the same integral closure of the image plus ring; this file bundles the construction
with the current Tau Ceti Huber-pair API.

## References

* [Wedhorn, *Adic Spaces*][wedhorn_adic], Definition 7.14, Remark 7.15, and Definition 7.22.
* [AINTLIB](https://github.com/CBirkbeck/AINTLIB), branch `dev/adic-spaces`,
  `projects/AdicSpaces/Adic spaces/AffinoidRings.lean`.
-/

public section

open Filter Topology

namespace TauCeti.Huber

variable {A : Type*} [CommRing A] [TopologicalSpace A]

/-- A subring `A⁺` of a nonarchimedean ring is a *ring of integral elements* if it is open,
integrally closed in `A`, and contained in the power-bounded subring `A°`. -/
structure IsRingOfIntegralElements [NonarchimedeanRing A] (Aplus : Subring A) : Prop where
  /-- `A⁺` is open in `A`. -/
  isOpen : IsOpen (Aplus : Set A)
  /-- `A⁺` is integrally closed in `A`. -/
  isIntegrallyClosedIn : IsIntegrallyClosedIn Aplus A
  /-- Every element of `A⁺` is power-bounded. -/
  le_powerBoundedSubring : Aplus ≤ powerBoundedSubring A

/-- Every element of a ring of integral elements is power-bounded: the field
`IsRingOfIntegralElements.le_powerBoundedSubring` read elementwise. -/
theorem IsRingOfIntegralElements.isPowerBounded_of_mem [NonarchimedeanRing A] {Aplus : Subring A}
    (h : IsRingOfIntegralElements Aplus) ⦃a : A⦄ (ha : a ∈ Aplus) : IsPowerBounded a :=
  mem_powerBoundedSubring.mp (h.le_powerBoundedSubring ha)

/-- Wedhorn: an open integrally closed subring contains every topologically nilpotent element.

Neither power-boundedness nor a nonarchimedean topology plays any part, so this is stated for an
arbitrary open subring integrally closed in `A`, not just for a ring of integral elements. -/
theorem mem_of_isTopologicallyNilpotent_of_isIntegrallyClosedIn {Aplus : Subring A}
    (hopen : IsOpen (Aplus : Set A)) [IsIntegrallyClosedIn Aplus A] {a : A}
    (ha : IsTopologicallyNilpotent a) : a ∈ Aplus := by
  obtain ⟨n, hmem, hn⟩ :=
    ((ha.eventually_mem (hopen.mem_nhds Aplus.zero_mem)).and (eventually_gt_atTop 0)).exists
  have hpow : IsIntegral Aplus (a ^ n) :=
    isIntegral_algebraMap (R := Aplus) (x := (⟨a ^ n, hmem⟩ : Aplus))
  obtain ⟨y, hy⟩ := IsIntegrallyClosedIn.exists_algebraMap_eq_of_isIntegral_pow hn hpow
  exact hy ▸ y.property

/-- `A°° ⊆ A⁺` for every ring of integral elements. -/
theorem IsRingOfIntegralElements.mem_of_isTopologicallyNilpotent [NonarchimedeanRing A]
    {Aplus : Subring A} (h : IsRingOfIntegralElements Aplus) {a : A}
    (ha : IsTopologicallyNilpotent a) : a ∈ Aplus :=
  have := h.isIntegrallyClosedIn
  mem_of_isTopologicallyNilpotent_of_isIntegrallyClosedIn h.isOpen ha

/-- If `b - a` is topologically nilpotent, then `a` and `b` lie in the same rings of integral
elements. -/
theorem IsRingOfIntegralElements.mem_iff_of_isTopologicallyNilpotent_sub [NonarchimedeanRing A]
    {Aplus : Subring A} (h : IsRingOfIntegralElements Aplus) {a b : A}
    (hd : IsTopologicallyNilpotent (b - a)) : a ∈ Aplus ↔ b ∈ Aplus :=
  ⟨fun ha ↦ by simpa using add_mem ha (h.mem_of_isTopologicallyNilpotent hd),
    fun hb ↦ by simpa using sub_mem hb (h.mem_of_isTopologicallyNilpotent hd)⟩

/-- A ring of integral elements `A⁺` contains every element some positive power of which lies in
`A⁺`. -/
theorem IsRingOfIntegralElements.mem_of_pow_mem [NonarchimedeanRing A] {Aplus : Subring A}
    (h : IsRingOfIntegralElements Aplus) {a : A} {n : ℕ} (hn : 0 < n) (ha : a ^ n ∈ Aplus) :
    a ∈ Aplus :=
  have := h.isIntegrallyClosedIn
  Subring.mem_of_pow_mem_of_isIntegrallyClosedIn hn ha

/-- A ring of integral elements of a Tate ring contains a pseudouniformiser of the ambient ring. -/
theorem IsRingOfIntegralElements.exists_isPseudoUniformizer [IsTopologicalRing A]
    [IsTateRing A] {Aplus : Subring A} (h : IsRingOfIntegralElements Aplus) :
    ∃ ϖ : Aplus, IsPseudoUniformizer (ϖ : A) :=
  have ⟨ϖ, hϖ⟩ := IsTateRing.exists_isPseudoUniformizer (A := A)
  ⟨⟨ϖ, h.mem_of_isTopologicallyNilpotent hϖ.isTopologicallyNilpotent⟩, hϖ⟩

/-- A Tate ring `A` is the localisation of a ring of integral elements `A⁺` at the elements of
`A⁺` which are units of `A`. -/
theorem IsRingOfIntegralElements.isLocalization [IsTopologicalRing A] [IsTateRing A]
    {Aplus : Subring A} (h : IsRingOfIntegralElements Aplus) :
    IsLocalization ((IsUnit.submonoid A).comap Aplus.subtype) A :=
  have hϖ := h.exists_isPseudoUniformizer.choose_spec
  Aplus.isLocalization_of_isOpen h.isOpen _ hϖ.isTopologicallyNilpotent hϖ.isUnit

/-- An isomorphism of topological rings carries a ring of integral elements onto a ring of
integral elements. -/
theorem IsRingOfIntegralElements.map {B : Type*} [CommRing B] [TopologicalSpace B]
    [NonarchimedeanRing A] [NonarchimedeanRing B] {Aplus : Subring A}
    (h : IsRingOfIntegralElements Aplus) (e : A ≃+* B) (he : Continuous e)
    (he' : Continuous e.symm) : IsRingOfIntegralElements (Aplus.map (e : A →+* B)) where
  isOpen := by
    rw [Subring.map_equiv_eq_comap_symm, Subring.coe_comap]
    exact h.isOpen.preimage he'
  isIntegrallyClosedIn := by
    refine Subring.isIntegrallyClosedIn_iff.mpr fun x hx ↦ ?_
    -- `e.symm x` is integral over `A⁺`, through the restriction of `e.symm` to the plus rings
    have hx' : IsIntegral Aplus (e.symm x) := hx.map_of_comp_eq
      ((e.symm : B →+* A).restrict _ Aplus fun _ hy ↦ Subring.mem_map_equiv.mp hy)
      (e.symm : B →+* A) (RingHom.ext fun _ ↦ rfl)
    exact ⟨e.symm x, Subring.isIntegrallyClosedIn_iff.mp h.isIntegrallyClosedIn hx',
      e.apply_symm_apply x⟩
  le_powerBoundedSubring := by
    rw [← map_powerBoundedSubring e he he']
    exact (Subring.gc_map_comap _).monotone_l h.le_powerBoundedSubring

/-- **A ring of integral elements restricts to every subring.** If `A⁺` is a ring of integral
elements of `A`, then `A⁺ ∩ S` is a ring of integral elements of any subring `S` with the subspace
topology: it is open by continuity of the inclusion, integrally closed in `S` because `A⁺` is
integrally closed in `A`, and power-bounded in `S` because power-boundedness descends to a
subspace. -/
theorem IsRingOfIntegralElements.comap_subtype [NonarchimedeanRing A] {Aplus : Subring A}
    (h : IsRingOfIntegralElements Aplus) (S : Subring A) [NonarchimedeanRing S] :
    IsRingOfIntegralElements (Aplus.comap S.subtype) where
  isOpen := h.isOpen.preimage continuous_subtypeVal
  isIntegrallyClosedIn := by
    have := h.isIntegrallyClosedIn
    infer_instance
  le_powerBoundedSubring x hx := by
    refine mem_powerBoundedSubring.mpr <| isPowerBounded_iff.mpr <|
      (S.isBounded_preimage_subtype (isPowerBounded_iff.mp (h.isPowerBounded_of_mem hx))).subset ?_
    rintro _ ⟨n, rfl⟩
    exact ⟨n, (SubmonoidClass.coe_pow x n).symm⟩

variable (A) [IsTopologicalRing A] in
/-- A *Huber pair* `(A, A⁺)`: a Huber ring together with a ring of integral elements. Only the
noncanonical subring `A⁺` is stored; the Huber structure on `A` is a parameter. -/
structure Pair [IsHuberRing A] where
  /-- The ring of integral elements `A⁺`. -/
  plus : Subring A
  /-- `A⁺` really is a ring of integral elements. -/
  isRingOfIntegralElements : IsRingOfIntegralElements plus

namespace Pair

section

variable [IsTopologicalRing A]

/-- Two Huber pairs on the same Huber ring agree as soon as their rings of integral elements
do: `A⁺` is the only data a Huber pair carries. -/
@[ext]
theorem ext [IsHuberRing A] {S T : Pair A} (h : S.plus = T.plus) : S = T := by
  cases S; cases T; congr

variable {B : Type*} [CommRing B] [TopologicalSpace B] [IsTopologicalRing B]

/-- A morphism of Huber pairs is a continuous ring homomorphism carrying `A⁺` into `B⁺`. -/
structure Hom [IsHuberRing A] [IsHuberRing B] (S : Pair A) (T : Pair B) where
  /-- The underlying ring homomorphism. -/
  toRingHom : A →+* B
  /-- The underlying ring homomorphism is continuous. -/
  continuous_toRingHom : Continuous toRingHom
  /-- The underlying ring homomorphism carries `A⁺` into `B⁺`. -/
  map_mem_plus : ∀ a ∈ S.plus, toRingHom a ∈ T.plus

variable {C : Type*} [CommRing C] [TopologicalSpace C] [IsTopologicalRing C]
variable [IsHuberRing A] [IsHuberRing B] [IsHuberRing C]

/-- Inclusion of the rings of integral elements gives a morphism with identity ring map. -/
def Hom.ofLE {S T : Pair A} (h : S.plus ≤ T.plus) : Hom S T where
  toRingHom := RingHom.id A
  continuous_toRingHom := continuous_id
  map_mem_plus _ ha := h ha

/-- The underlying ring map of the morphism induced by inclusion is the identity. -/
@[simp]
theorem Hom.toRingHom_ofLE {S T : Pair A} (h : S.plus ≤ T.plus) :
    (Hom.ofLE h).toRingHom = RingHom.id A := (rfl)

/-- The identity morphism of a Huber pair. -/
def Hom.id (S : Pair A) : Hom S S where
  toRingHom := RingHom.id A
  continuous_toRingHom := continuous_id
  map_mem_plus _ ha := ha

/-- Morphisms of Huber pairs compose. -/
def Hom.comp {S : Pair A} {T : Pair B} {U : Pair C} (g : Hom T U) (f : Hom S T) :
    Hom S U where
  toRingHom := g.toRingHom.comp f.toRingHom
  continuous_toRingHom := g.continuous_toRingHom.comp f.continuous_toRingHom
  map_mem_plus _ ha := g.map_mem_plus _ (f.map_mem_plus _ ha)

@[simp]
theorem Hom.toRingHom_id (S : Pair A) : (Hom.id S).toRingHom = RingHom.id A := (rfl)

@[simp]
theorem Hom.toRingHom_comp {S : Pair A} {T : Pair B} {U : Pair C} (g : Hom T U) (f : Hom S T) :
    (g.comp f).toRingHom = g.toRingHom.comp f.toRingHom := (rfl)

@[ext]
theorem Hom.ext {S : Pair A} {T : Pair B} {f g : Hom S T}
    (h : f.toRingHom = g.toRingHom) : f = g := by
  cases f; cases g; congr

/-- The inclusion from a ring of integral elements to itself is the identity. -/
@[simp]
theorem Hom.ofLE_refl {S : Pair A} (h : S.plus ≤ S.plus) : Hom.ofLE h = Hom.id S := by
  ext
  simp

/-- Successive inclusions of rings of integral elements compose by transitivity. -/
@[simp]
theorem Hom.ofLE_comp_ofLE {S T U : Pair A} (h : S.plus ≤ T.plus) (h' : T.plus ≤ U.plus) :
    (Hom.ofLE h').comp (Hom.ofLE h) = Hom.ofLE (h.trans h') := by
  ext
  simp

/-- Composition of morphisms of Huber pairs is associative. -/
theorem Hom.comp_assoc {D : Type*} [CommRing D] [TopologicalSpace D] [IsTopologicalRing D]
    [IsHuberRing D] {S : Pair A} {T : Pair B} {U : Pair C} {V : Pair D}
    (h : Hom U V) (g : Hom T U) (f : Hom S T) : (h.comp g).comp f = h.comp (g.comp f) := by
  ext; simp

/-- The identity morphism is a left unit for composition of morphisms of Huber pairs. -/
@[simp]
theorem Hom.id_comp {S : Pair A} {T : Pair B} (f : Hom S T) : (Hom.id T).comp f = f := by
  ext; simp

/-- The identity morphism is a right unit for composition of morphisms of Huber pairs. -/
@[simp]
theorem Hom.comp_id {S : Pair A} {T : Pair B} (f : Hom S T) : f.comp (Hom.id S) = f := by
  ext; simp

/-- A morphism of Huber pairs is a function `A → B`, through its ring homomorphism. -/
instance Hom.instFunLike {S : Pair A} {T : Pair B} : FunLike (Hom S T) A B where
  coe f := f.toRingHom
  coe_injective _ _ h := Hom.ext (RingHom.coe_inj h)

instance Hom.instRingHomClass {S : Pair A} {T : Pair B} : RingHomClass (Hom S T) A B where
  map_mul f := f.toRingHom.map_mul
  map_one f := f.toRingHom.map_one
  map_add f := f.toRingHom.map_add
  map_zero f := f.toRingHom.map_zero

/-- The function underlying a morphism of Huber pairs is that of its ring homomorphism.

Not `@[simp]`: the Huber library states its API through `toRingHom`, and rewriting `f.toRingHom a`
to `f a` would take those terms out of reach of that API. -/
theorem Hom.coe_toRingHom {S : Pair A} {T : Pair B} (f : Hom S T) : ⇑f.toRingHom = ⇑f := (rfl)

/-- The identity morphism of a Huber pair is the identity function. -/
@[simp]
theorem Hom.coe_id (S : Pair A) : ⇑(Hom.id S) = _root_.id := by
  rw [← Hom.coe_toRingHom, Hom.toRingHom_id, RingHom.coe_id]

/-- A composite of morphisms of Huber pairs is the composite of functions. -/
@[simp]
theorem Hom.coe_comp {S : Pair A} {T : Pair B} {U : Pair C} (g : Hom T U) (f : Hom S T) :
    ⇑(g.comp f) = g ∘ f := by
  rw [← Hom.coe_toRingHom, Hom.toRingHom_comp, RingHom.coe_comp, Hom.coe_toRingHom,
    Hom.coe_toRingHom]

/-- Postcomposition with an injective morphism of Huber pairs preserves and reflects equality. -/
theorem Hom.cancel_left {S : Pair A} {T : Pair B} {U : Pair C}
    {g : Hom T U} {f₁ f₂ : Hom S T} (hg : Function.Injective g) :
    g.comp f₁ = g.comp f₂ ↔ f₁ = f₂ := by
  refine ⟨fun h ↦ Hom.ext ?_, congrArg g.comp⟩
  rw [← Hom.coe_toRingHom] at hg
  apply (RingHom.cancel_left hg).mp
  rw [← Hom.toRingHom_comp, ← Hom.toRingHom_comp, h]

/-- An element integral over the image of the source plus ring lies in the target plus ring,
which is integrally closed and contains that image. -/
theorem Hom.mem_plus_of_isIntegral {S : Pair A} {T : Pair B} (f : Hom S T) {b : B}
    (hb : IsIntegral (S.plus.map f.toRingHom) b) : b ∈ T.plus := by
  let := T.isRingOfIntegralElements.isIntegrallyClosedIn
  refine Subring.integralClosure_subring_le_iff.mpr ?_ ((mem_integralClosure_iff _ _).mpr hb)
  rintro _ ⟨a, ha, rfl⟩
  exact f.map_mem_plus a ha

/-- If `f : (A, A⁺) → (B, B⁺)` is a morphism of Huber pairs and `ψ ∘ g = f` for ring maps
`g : A → R` and `ψ : R → B`, then `ψ` sends the elements of `R` that are integral over `g(A⁺)` into
`B⁺`, because `B⁺` is integrally closed in `B`. No topology on `R` is needed. -/
theorem Hom.map_mem_plus_of_isIntegral {S : Pair A} {T : Pair B} (f : Hom S T) {R : Type*}
    [CommRing R] {g : A →+* R} (ψ : R →+* B) (hψ : ψ.comp g = f.toRingHom) {r : R}
    (hr : IsIntegral (S.plus.map g) r) : ψ r ∈ T.plus := by
  refine f.mem_plus_of_isIntegral (hr.map_of_comp_eq (ψ.restrict _ _ ?_) ψ rfl)
  rintro _ ⟨a, ha, rfl⟩
  exact ⟨a, ha, (RingHom.congr_fun hψ a).symm⟩

/-- Integrality over plus-ring images is transitive: if every element of `T⁺` is integral over
the image of `S⁺`, then an element integral over the image of `T⁺` is integral over the image of
`S⁺` under the composite, because the integral closure of the latter image contains the former. -/
theorem Hom.isIntegral_plus_map_comp {S : Pair A} {T : Pair B} {U : Pair C}
    {f : Hom S T} {g : Hom T U}
    (hf : ∀ b ∈ T.plus, IsIntegral (S.plus.map f.toRingHom) b) {c : C}
    (hc : IsIntegral (T.plus.map g.toRingHom) c) :
    IsIntegral (S.plus.map (g.comp f).toRingHom) c := by
  let R := S.plus.map (g.comp f).toRingHom
  have hmap : T.plus.map g.toRingHom ≤ (integralClosure R C).toSubring := by
    rintro _ ⟨b, hb, rfl⟩
    have hR : (S.plus.map f.toRingHom).map g.toRingHom = R := by
      simp only [R, toRingHom_comp, Subring.map_map]
    let φ : S.plus.map f.toRingHom →+* R :=
      g.toRingHom.restrict _ R fun b hb ↦ hR ▸ Subring.mem_map.mpr ⟨b, hb, rfl⟩
    exact (hf b hb).map_of_comp_eq φ g.toRingHom (by ext; rfl)
  exact Subring.integralClosure_subring_le_iff.mpr hmap hc

variable (A) in
/-- A discrete ring is a Huber pair with `A⁺ = A`: every element is power-bounded, the whole
ring is open, and `⊤` is trivially integrally closed. This is the witness that the definitions
above are satisfiable. -/
def discrete [DiscreteTopology A] : Pair A where
  plus := ⊤
  isRingOfIntegralElements :=
    { isOpen := by simp
      isIntegrallyClosedIn := Subring.isIntegrallyClosedIn_iff.mpr fun _ _ ↦ trivial
      le_powerBoundedSubring := by simp }

/-- The ring of integral elements of the discrete Huber pair is the whole ring. -/
@[simp]
theorem discrete_plus [DiscreteTopology A] : (discrete A).plus = ⊤ := (rfl)

end

section DiscreteHom

variable [DiscreteTopology A]
  {B : Type*} [CommRing B] [TopologicalSpace B] [DiscreteTopology B]
  {C : Type*} [CommRing C] [TopologicalSpace C] [DiscreteTopology C]

/-- Package any ring homomorphism between discrete commutative rings as a morphism of discrete
Huber pairs `Pair.discrete A → Pair.discrete B`. -/
def Hom.ofDiscrete (φ : A →+* B) : Hom (discrete A) (discrete B) where
  toRingHom := φ
  continuous_toRingHom := continuous_of_discreteTopology
  map_mem_plus _ _ := Subring.mem_top _

/-- The underlying ring homomorphism of `Pair.Hom.ofDiscrete φ` is `φ`. -/
@[simp]
theorem Hom.toRingHom_ofDiscrete (φ : A →+* B) : (Hom.ofDiscrete φ).toRingHom = φ := (rfl)

/-- Any morphism `Pair.discrete A → Pair.discrete B` (both plus subrings equal to the whole ring)
equals `Pair.Hom.ofDiscrete` applied to its underlying ring homomorphism. -/
@[simp]
theorem Hom.ofDiscrete_toRingHom (f : Hom (discrete A) (discrete B)) :
    Hom.ofDiscrete f.toRingHom = f := by
  ext; simp

end DiscreteHom

section

variable [IsTopologicalRing A] [IsHuberRing A]

variable (A) in
/-- In a Huber ring, `A°` is a ring of integral elements: it is open
(`TauCeti.Huber.isOpen_powerBoundedSubring`) and integrally closed in `A`
(`TauCeti.Huber.isPowerBounded_of_isIntegral`, Wedhorn Proposition 5.30(4)). Since every ring of
integral elements is contained in `A°`, it is the largest one. -/
theorem _root_.TauCeti.Huber.isRingOfIntegralElements_powerBoundedSubring :
    IsRingOfIntegralElements (powerBoundedSubring A) where
  isOpen := isOpen_powerBoundedSubring A
  isIntegrallyClosedIn := inferInstance
  le_powerBoundedSubring := le_rfl

variable (A) in
/-- The Huber pair with `A⁺ = A°`, a ring of integral elements by
`TauCeti.Huber.isRingOfIntegralElements_powerBoundedSubring`. Since every ring of integral
elements is contained in `A°`, this is the largest one. -/
def powerBounded : Pair A where
  plus := powerBoundedSubring A
  isRingOfIntegralElements := isRingOfIntegralElements_powerBoundedSubring A

/-- The ring of integral elements of the largest Huber pair is `A°`. -/
@[simp]
theorem powerBounded_plus : (powerBounded A).plus = powerBoundedSubring A := (rfl)

/-- The plus ring of a Huber pair on a perfect ring is perfect. -/
instance instPerfectRingPlus (P : Pair A) (p : ℕ) [PerfectRing A p] : PerfectRing P.plus p :=
  have := P.isRingOfIntegralElements.isIntegrallyClosedIn
  inferInstance

end

/-- The integral closure of an open subring contained in `powerBoundedSubring` is a ring of
integral elements. -/
theorem isRingOfIntegralElements_integralClosure [NonarchimedeanRing A] {R : Subring A}
    (hopen : IsOpen (R : Set A)) (hpb : R ≤ powerBoundedSubring A) :
    IsRingOfIntegralElements (integralClosure R A).toSubring where
  -- `R` is open, and it sits inside its own integral closure via `algebraMap`, so the closure
  -- contains an open additive subgroup.
  isOpen := isOpen_integralClosure_toSubring hopen
  isIntegrallyClosedIn := inferInstance
  le_powerBoundedSubring := Subring.integralClosure_subring_le_iff.mpr hpb

section Quotient

variable [IsTopologicalRing A] [IsHuberRing A]
  {B : Type*} [CommRing B] [TopologicalSpace B] [IsTopologicalRing B] [IsHuberRing B]

/-- The quotient of a Huber pair by `J` (Wedhorn Definition 7.22). Its plus ring is the
integral closure of the image of the original plus ring in the quotient. -/
noncomputable def quotient (S : Pair A) (J : Ideal A) : Pair (A ⧸ J) where
  plus := (integralClosure (S.plus.map (Ideal.Quotient.mk J)) (A ⧸ J)).toSubring
  isRingOfIntegralElements := by
    let q : A →+* A ⧸ J := Ideal.Quotient.mk J
    let R : Subring (A ⧸ J) := S.plus.map q
    have hR_open : IsOpen (R : Set (A ⧸ J)) := by
      rw [Subring.coe_map]
      exact QuotientRing.isOpenMap_coe J _ S.isRingOfIntegralElements.isOpen
    have hR_power : R ≤ powerBoundedSubring (A ⧸ J) := by
      rintro x hx
      obtain ⟨a, ha, rfl⟩ := Subring.mem_map.mp hx
      exact mem_powerBoundedSubring.mpr <|
        (S.isRingOfIntegralElements.isPowerBounded_of_mem ha).quotientMk J
    exact isRingOfIntegralElements_integralClosure hR_open hR_power

/-- The plus ring of the quotient pair is the integral closure of the image plus ring. -/
@[simp]
theorem quotient_plus (S : Pair A) (J : Ideal A) :
    (S.quotient J).plus =
      (integralClosure (S.plus.map (Ideal.Quotient.mk J)) (A ⧸ J)).toSubring := (rfl)

/-- The canonical morphism from a Huber pair to its quotient by `J`. -/
noncomputable def quotientHom (S : Pair A) (J : Ideal A) : Hom S (S.quotient J) where
  toRingHom := Ideal.Quotient.mk J
  continuous_toRingHom := continuous_quotient_mk'
  map_mem_plus a ha :=
    algebraMap_mem (integralClosure (S.plus.map (Ideal.Quotient.mk J)) (A ⧸ J))
      ⟨Ideal.Quotient.mk J a, Subring.mem_map.mpr ⟨a, ha, rfl⟩⟩

/-- The underlying map of the canonical quotient-pair morphism is the quotient map. -/
@[simp]
theorem Hom.toRingHom_quotientHom (S : Pair A) (J : Ideal A) :
    (quotientHom S J).toRingHom = Ideal.Quotient.mk J := (rfl)

/-- The image in `A ⧸ J` of a ring of definition contained in `A⁺` is contained in the plus ring
of the quotient Huber pair, so the quotient pair of definition is compatible with the quotient
Huber pair. -/
theorem _root_.TauCeti.Huber.PairOfDefinition.quotient_ringOfDefinition_le_quotient_plus
    (P : PairOfDefinition A) {S : Pair A} (hP : P.ringOfDefinition ≤ S.plus) (J : Ideal A) :
    (P.quotient J).ringOfDefinition ≤ (S.quotient J).plus := by
  rw [PairOfDefinition.quotient_ringOfDefinition]
  rintro _ ⟨a, ha, rfl⟩
  exact (quotientHom S J).map_mem_plus a (hP ha)

/-- A morphism of Huber pairs annihilating `J` factors through the quotient pair. -/
noncomputable def Hom.quotientLift {S : Pair A} {T : Pair B} (J : Ideal A) (f : Hom S T)
    (hJ : J ≤ RingHom.ker f.toRingHom) : Hom (S.quotient J) T where
  toRingHom := Ideal.Quotient.lift J f.toRingHom fun a ha ↦ RingHom.mem_ker.mp (hJ ha)
  continuous_toRingHom := continuous_coinduced_dom.mpr f.continuous_toRingHom
  map_mem_plus x hx := by
    rw [quotient_plus, Subalgebra.mem_toSubring, mem_integralClosure_iff] at hx
    exact f.map_mem_plus_of_isIntegral _ (Ideal.Quotient.lift_comp_mk J f.toRingHom _) hx

/-- The underlying ring homomorphism of the quotient factorisation is `Ideal.Quotient.lift`. -/
@[simp]
theorem Hom.toRingHom_quotientLift {S : Pair A} {T : Pair B} (J : Ideal A) (f : Hom S T)
    (hJ : J ≤ RingHom.ker f.toRingHom) :
    (f.quotientLift J hJ).toRingHom =
      Ideal.Quotient.lift J f.toRingHom (fun _a ha ↦ RingHom.mem_ker.mp (hJ ha)) := (rfl)

/-- The factorisation through the quotient pair recovers the original morphism. -/
@[simp]
theorem Hom.quotientLift_comp_quotientHom {S : Pair A} {T : Pair B} (J : Ideal A)
    (f : Hom S T) (hJ : J ≤ RingHom.ker f.toRingHom) :
    (f.quotientLift J hJ).comp (quotientHom S J) = f := by
  apply Hom.ext
  rw [Hom.toRingHom_comp, Hom.toRingHom_quotientLift, Hom.toRingHom_quotientHom]
  exact Ideal.Quotient.lift_comp_mk J f.toRingHom _

/-- The factorisation of a morphism through the quotient by its kernel is injective. -/
theorem Hom.quotientLift_ker_injective {S : Pair A} {T : Pair B} (f : Hom S T) :
    Function.Injective (f.quotientLift (RingHom.ker f.toRingHom) le_rfl) := by
  rw [← Hom.coe_toRingHom, Hom.toRingHom_quotientLift]
  exact RingHom.lift_injective_of_ker_le_ideal _ _ le_rfl

/-- The factorisation through a quotient Huber pair is unique. -/
theorem Hom.quotientLift_unique {S : Pair A} {T : Pair B} (J : Ideal A) (f : Hom S T)
    (hJ : J ≤ RingHom.ker f.toRingHom) (g : Hom (S.quotient J) T)
    (hg : g.comp (quotientHom S J) = f) : g = f.quotientLift J hJ := by
  apply Hom.ext
  apply Ideal.Quotient.ringHom_ext
  calc
    g.toRingHom.comp (Ideal.Quotient.mk J) = f.toRingHom := congr_arg Hom.toRingHom hg
    _ = (f.quotientLift J hJ).toRingHom.comp (Ideal.Quotient.mk J) :=
      (by
        rw [Hom.toRingHom_quotientLift]
        exact (Ideal.Quotient.lift_comp_mk J f.toRingHom _).symm)

/-- If a morphism of Huber pairs annihilating `J` carries open ideals to ideals generating open
ideals, then so does its factorisation through the quotient pair. -/
theorem Hom.isOpen_map_quotientLift {S : Pair A} {T : Pair B} (J : Ideal A) (f : Hom S T)
    (hJ : J ≤ RingHom.ker f.toRingHom)
    (hopen : ∀ ⦃I : Ideal A⦄, IsOpen (I : Set A) → IsOpen (I.map f.toRingHom : Set B))
    {I : Ideal (A ⧸ J)} (hI : IsOpen (I : Set (A ⧸ J))) :
    IsOpen (I.map (f.quotientLift J hJ).toRingHom : Set B) := by
  rw [← Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective I, Ideal.map_map,
    ← Hom.toRingHom_quotientHom S J, ← Hom.toRingHom_comp, Hom.quotientLift_comp_quotientHom]
  exact hopen (hI.preimage (quotientHom S J).continuous_toRingHom)


/-- If `J ⊆ A⁺`, an element of `A` lies in `A⁺` exactly when its image lies in the plus ring of the
quotient pair `(A ⧸ J, (A ⧸ J)⁺)`. This applies to every ideal of square zero
(`Pair.coe_subset_plus_of_sq_eq_bot`). -/
theorem comap_quotient_plus (S : Pair A) {J : Ideal A} (hJ : (J : Set A) ⊆ S.plus) :
    (S.quotient J).plus.comap (Ideal.Quotient.mk J) = S.plus := by
  ext x
  refine ⟨fun hx ↦ ?_, fun hx ↦ by simpa using (quotientHom S J).map_mem_plus x hx⟩
  rcases subsingleton_or_nontrivial (A ⧸ J) with hA | hA
  · -- `J = ⊤`, so `A⁺ = A`
    exact hJ (Ideal.Quotient.subsingleton_iff.mp hA ▸ Submodule.mem_top)
  rw [Subring.mem_comap, quotient_plus, Subalgebra.mem_toSubring, mem_integralClosure_iff] at hx
  have := S.isRingOfIntegralElements.isIntegrallyClosedIn
  refine Subring.isIntegrallyClosedIn_iff.mp this ?_
  -- a monic `q` over `A⁺` sends `x` into `J ⊆ A⁺`, so `q(x)`, hence `x`, is integral over `A⁺`
  obtain ⟨q, hqm, hqJ⟩ :=
    (isIntegral_quotient_iff x J).1 (isIntegral_of_isIntegral_map S.plus x J hx)
  have hq0 : q.natDegree ≠ 0 := by
    intro h0
    rw [Polynomial.eq_one_of_monic_natDegree_zero hqm h0, map_one] at hqJ
    exact one_ne_zero (α := A ⧸ J) (by simpa using Ideal.Quotient.eq_zero_iff_mem.mpr hqJ)
  exact .of_aeval_monic hqm hq0 (isIntegral_algebraMap (x := (⟨_, hJ hqJ⟩ : S.plus)))

/-- An ideal of square zero consists of nilpotent elements, so it lies in every ring of integral
elements. -/
theorem coe_subset_plus_of_sq_eq_bot (S : Pair A) {J : Ideal A} (hJ : J ^ 2 = ⊥) :
    (J : Set A) ⊆ S.plus := fun x hx ↦ by
  have hx2 : x ^ 2 = 0 := by
    rw [← Ideal.mem_bot, ← hJ]
    exact Ideal.pow_mem_pow hx 2
  exact S.isRingOfIntegralElements.mem_of_pow_mem two_pos (hx2 ▸ S.plus.zero_mem)

/-- A continuous ring map `g : B → A` lifting a morphism `b : (B, B⁺) → (A ⧸ J, (A ⧸ J)⁺)` along an
ideal `J ⊆ A⁺` is a morphism of Huber pairs `(B, B⁺) → (A, A⁺)`: by `Pair.comap_quotient_plus`, it
carries `B⁺` into `A⁺`. -/
def Hom.liftQuotient {S : Pair A} {T : Pair B} {J : Ideal A} (b : Hom T (S.quotient J))
    (hJ : (J : Set A) ⊆ S.plus) (g : B →+* A) (hg : Continuous g)
    (hgb : (Ideal.Quotient.mk J).comp g = b.toRingHom) : Hom T S where
  toRingHom := g
  continuous_toRingHom := hg
  map_mem_plus t ht := by
    rw [← comap_quotient_plus S hJ, Subring.mem_comap, ← RingHom.comp_apply, hgb]
    exact b.map_mem_plus t ht

/-- The ring map underlying `Pair.Hom.liftQuotient` is the given lift. -/
@[simp]
theorem Hom.toRingHom_liftQuotient {S : Pair A} {T : Pair B} {J : Ideal A}
    (b : Hom T (S.quotient J)) (hJ : (J : Set A) ⊆ S.plus) (g : B →+* A) (hg : Continuous g)
    (hgb : (Ideal.Quotient.mk J).comp g = b.toRingHom) :
    (b.liftQuotient hJ g hg hgb).toRingHom = g := (rfl)

/-- The lift `Pair.Hom.liftQuotient` recovers the morphism into the quotient pair. -/
@[simp]
theorem Hom.quotientHom_comp_liftQuotient {S : Pair A} {T : Pair B} {J : Ideal A}
    (b : Hom T (S.quotient J)) (hJ : (J : Set A) ⊆ S.plus) (g : B →+* A) (hg : Continuous g)
    (hgb : (Ideal.Quotient.mk J).comp g = b.toRingHom) :
    (quotientHom S J).comp (b.liftQuotient hJ g hg hgb) = b :=
  Hom.ext (by simpa using hgb)

section QuotientMaps

variable {C : Type*} [CommRing C] [TopologicalSpace C] [IsTopologicalRing C] [IsHuberRing C]
  {S : Pair A} {T : Pair B} {U : Pair C} {I : Ideal A} {J : Ideal B} {K : Ideal C}

/-- A quotient with discrete topology and full plus ring is the discrete pair.
For an ideal of definition this reduction models the complement of the analytic locus. -/
theorem quotient_eq_discrete [DiscreteTopology (A ⧸ I)] (hS : S.plus = ⊤) :
    S.quotient I = discrete (A ⧸ I) := by
  apply Pair.ext
  rw [discrete_plus, eq_top_iff]
  intro x _
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [← Hom.toRingHom_quotientHom]
  exact (S.quotientHom I).map_mem_plus a (by rw [hS]; exact Subring.mem_top _)

/-- The map of quotient pairs induced by a morphism carrying `I` into `J`. -/
noncomputable def Hom.mapQuotient (f : Hom S T) (h : I ≤ J.comap f.toRingHom) :
    Hom (S.quotient I) (T.quotient J) :=
  ((T.quotientHom J).comp f).quotientLift I fun a ha => by
    rw [RingHom.mem_ker, Hom.toRingHom_comp, RingHom.comp_apply, Hom.toRingHom_quotientHom]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (h ha)

/-- The underlying ring map is the canonical map of quotients. -/
@[simp]
theorem Hom.toRingHom_mapQuotient (f : Hom S T) (h : I ≤ J.comap f.toRingHom) :
    (f.mapQuotient h).toRingHom = Ideal.quotientMap J f.toRingHom h := (rfl)

/-- The induced map commutes with the quotient maps. -/
@[simp]
theorem Hom.mapQuotient_comp_quotientHom (f : Hom S T) (h : I ≤ J.comap f.toRingHom) :
    (f.mapQuotient h).comp (S.quotientHom I) = (T.quotientHom J).comp f :=
  Hom.quotientLift_comp_quotientHom I ((T.quotientHom J).comp f) _

/-- The identity induces the identity on the quotient pair. -/
@[simp]
theorem Hom.mapQuotient_id :
    (Hom.id S).mapQuotient (I := I) (J := I) (by simp) = Hom.id (S.quotient I) :=
  Hom.ext (Ideal.Quotient.ringHom_ext (RingHom.ext fun _ ↦ by
    simp only [Hom.toRingHom_mapQuotient, Hom.toRingHom_id, RingHom.comp_apply,
      Ideal.quotientMap_mk, RingHom.id_apply]))

/-- Passing to quotient pairs preserves composition. -/
theorem Hom.mapQuotient_comp_mapQuotient (f : Hom S T) (g : Hom T U)
    (hf : I ≤ J.comap f.toRingHom) (hg : J ≤ K.comap g.toRingHom) :
    (g.mapQuotient hg).comp (f.mapQuotient hf) =
      (g.comp f).mapQuotient (J := K) (fun _ ha => by
        rw [Ideal.mem_comap, Hom.toRingHom_comp, RingHom.comp_apply]
        exact hg (hf ha)) :=
  Hom.ext (Ideal.Quotient.ringHom_ext (RingHom.ext fun _ ↦ by
    simp only [Hom.toRingHom_mapQuotient, Hom.toRingHom_comp, RingHom.comp_apply,
      Ideal.quotientMap_mk]))

end QuotientMaps

end Quotient

end Pair

section PlusClosure

/-- **The smallest ring of integral elements containing `X`** (Wedhorn, Remark 7.15(2)): the
integral closure in `A` of the subring generated by `X` and the topologically nilpotent elements.
For `X ⊆ A°` in a Huber ring it is a ring of integral elements
(`TauCeti.Huber.isRingOfIntegralElements_plusClosure`), and it lies in every ring of integral
elements containing `X` (`TauCeti.Huber.plusClosure_le`). For `X = ∅` it is the smallest ring of
integral elements of `A`. -/
noncomputable def plusClosure (X : Set A) : Subring A :=
  (integralClosure (Subring.closure (X ∪ {a | IsTopologicallyNilpotent a})) A).toSubring

/-- The defining equation of `plusClosure`, whose body is not exposed. -/
theorem plusClosure_def (X : Set A) :
    plusClosure X =
      (integralClosure (Subring.closure (X ∪ {a | IsTopologicallyNilpotent a})) A).toSubring :=
  (rfl)

private theorem closure_le_plusClosure (X : Set A) :
    Subring.closure (X ∪ {a | IsTopologicallyNilpotent a}) ≤ plusClosure X := fun a ha ↦
  (integralClosure (Subring.closure (X ∪ {a | IsTopologicallyNilpotent a})) A).algebraMap_mem
    ⟨a, ha⟩

/-- `X ⊆ plusClosure X`. -/
theorem subset_plusClosure (X : Set A) : X ⊆ plusClosure X := fun _ ha ↦
  closure_le_plusClosure X (Subring.subset_closure (Or.inl ha))

/-- `A°° ⊆ plusClosure X`. -/
theorem mem_plusClosure_of_isTopologicallyNilpotent (X : Set A) {a : A}
    (ha : IsTopologicallyNilpotent a) : a ∈ plusClosure X :=
  closure_le_plusClosure X (Subring.subset_closure (Or.inr ha))

/-- **`plusClosure X` lies in every open subring integrally closed in `A` containing `X`**, in
particular in every ring of integral elements containing `X`: such a subring contains `A°°`. -/
theorem plusClosure_le {X : Set A} {S : Subring A} (hopen : IsOpen (S : Set A))
    [IsIntegrallyClosedIn S A] (hX : X ⊆ S) : plusClosure X ≤ S :=
  Subring.integralClosure_subring_le_iff.mpr <| Subring.closure_le.mpr <|
    Set.union_subset hX fun _ ha ↦ mem_of_isTopologicallyNilpotent_of_isIntegrallyClosedIn hopen ha

/-- **For `X ⊆ A°` in a Huber ring, `plusClosure X` is a ring of integral elements** (Wedhorn,
Remark 7.15(2)): the subring generated by `X` and `A°°` is open, since `A°°` is, and consists of
power-bounded elements, so its integral closure is a ring of integral elements. -/
theorem isRingOfIntegralElements_plusClosure [IsTopologicalRing A] [IsHuberRing A] {X : Set A}
    (hX : X ⊆ powerBoundedSubring A) : IsRingOfIntegralElements (plusClosure X) := by
  refine Pair.isRingOfIntegralElements_integralClosure
    ((Subring.closure _).toAddSubgroup.isOpen_of_mem_nhds (g := 0) ?_)
    (Subring.closure_le.mpr (Set.union_subset hX
      fun _ ha ↦ mem_powerBoundedSubring.mpr (IsPowerBounded.of_isTopologicallyNilpotent ha)))
  exact Filter.mem_of_superset
    (isOpen_setOf_isTopologicallyNilpotent.mem_nhds IsTopologicallyNilpotent.zero)
    fun _ ha ↦ Subring.subset_closure (Or.inr ha)

/-- **A continuous ring homomorphism carries `plusClosure X` into `plusClosure (f '' X)`**: it
carries topologically nilpotent elements to topologically nilpotent elements, and elements
integral over a subring to elements integral over its image. -/
theorem map_plusClosure_le {B : Type*} [CommRing B] [TopologicalSpace B] {f : A →+* B}
    (hf : Continuous f) (X : Set A) : (plusClosure X).map f ≤ plusClosure (f '' X) := by
  set R := Subring.closure (X ∪ {a | IsTopologicallyNilpotent a})
  set R' := Subring.closure (f '' X ∪ {b | IsTopologicallyNilpotent b})
  -- `f` carries the generators of `R` into `R'`
  have hR : R ≤ R'.comap f := Subring.closure_le.mpr <| Set.union_subset
    (fun x hx ↦ Subring.subset_closure (Or.inl ⟨x, hx, rfl⟩))
    fun _ hx ↦ Subring.subset_closure (Or.inr (hx.map hf))
  intro _ hb
  obtain ⟨a, ha, rfl⟩ := Subring.mem_map.mp hb
  rw [plusClosure_def, Subalgebra.mem_toSubring, mem_integralClosure_iff] at ha ⊢
  exact ha.map_of_comp_eq (f.restrict R R' hR) f (RingHom.ext fun _ ↦ rfl)

/-- `plusClosure (f(A⁺) ∪ E) ⊆ B⁺` for every `E ⊆ B⁺`: `B⁺` is a ring of integral elements
containing `f(A⁺)`. -/
theorem Pair.Hom.plusClosure_image_union_le [IsTopologicalRing A] [IsHuberRing A] {B : Type*}
    [CommRing B] [TopologicalSpace B] [IsTopologicalRing B] [IsHuberRing B] {S : Pair A}
    {U : Pair B} (f : Hom S U) {E : Set B} (hE : E ⊆ U.plus) :
    plusClosure (f.toRingHom '' S.plus ∪ E) ≤ U.plus := by
  have := U.isRingOfIntegralElements.isIntegrallyClosedIn
  exact plusClosure_le U.isRingOfIntegralElements.isOpen <|
    Set.union_subset (Set.image_subset_iff.mpr f.map_mem_plus) hE

end PlusClosure

end TauCeti.Huber

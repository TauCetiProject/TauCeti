/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Comma.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
public import Mathlib.CategoryTheory.ObjectProperty.FiniteProducts
public import TauCeti.Algebra.Category.DeltaRingCat.Basic
public import TauCeti.Algebra.Module.Torsion.BoundedPow
public import TauCeti.RingTheory.DeltaRing.Free
public import TauCeti.RingTheory.DeltaRing.PadicInt
public import TauCeti.RingTheory.DeltaRing.Pi
import Mathlib.Algebra.Category.Ring.Constructions
import Mathlib.CategoryTheory.ConcreteCategory.EpiMono
import Mathlib.CategoryTheory.Limits.Comma
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products

/-!
# `δ`-pairs

A *`δ`-pair* is a `δ`-ring `A` together with a map of commutative rings `A → R`. A map of `δ`-pairs
`(A, R) → (B, S)` is a commutative square whose first entry `A → B` is a `δ`-map. The `δ`-pairs
form the comma category of the forgetful functor from `δ`-rings to commutative rings, and this is
how `TauCeti.DeltaPairCat` is defined.

A `δ`-pair `(A, R)` is *bounded* if both `A` and `R` have bounded `p^∞`-torsion. Bounded `δ`-pairs
are closed under finite products and under base change along a flat `δ`-map `A → A'`. They are not
closed under infinite products: each `(ℤ_p, ℤ/pⁿ)` is bounded, and their product over all `n` is
not.

A `δ`-pair is *finitely presented free* if it is isomorphic to `(A, A[T])` with `A` the free
`δ`-ring on a finite set `S`, and `T` a finite set of polynomial variables. Maps out of this pair
are a function on `S` and a function on `T`, for arbitrary `S` and `T`.

## Main definitions

* `TauCeti.DeltaPairCat p`: the category of `δ`-pairs.
* `TauCeti.DeltaPairCat.of`, `TauCeti.DeltaPairCat.ofHom`: the `δ`-pair of a ring map, and
  the map of `δ`-pairs of a commutative square.
* `TauCeti.DeltaPairCat.piFan`: the product of a family of `δ`-pairs, formed entrywise.
* `TauCeti.DeltaPairCat.isBounded`: the bounded `δ`-pairs, as a property of objects.
* `TauCeti.DeltaPairCat.free`, `TauCeti.DeltaPairCat.isFinitelyPresentedFree`: free `δ`-pairs, and
  the finitely presented ones among them.

## Main results

* `TauCeti.DeltaPairCat.isLimitPiFan`: `piFan` is a product, so `δ`-pairs have all products.
* `TauCeti.DeltaPairCat.isPushout_baseChange`: `(A', A' ⊗[A] R)` is the pushout of `(A, R)` along
  `(A, A) → (A', A')`.
* `TauCeti.DeltaPairCat.isBounded_piFan_pt_iff`: a finite product is bounded exactly when every
  factor is.
* `TauCeti.DeltaPairCat.isBounded_baseChange`: flat base change preserves bounded pairs.
* `TauCeti.DeltaPairCat.not_isBounded_piFan_toZModPow`: the product of the `(ℤ_p, ℤ/pⁿ)` is not
  bounded.
* `TauCeti.DeltaPairCat.freeHomEquiv`: the universal property of free `δ`-pairs.

## References

* B. Antieau, A. Krause, T. Nikolaus, *Prismatic cohomology relative to `δ`-rings*,
  [arXiv:2310.12770](https://arxiv.org/abs/2310.12770), Definition 2.1.
-/

public section

open CategoryTheory Limits
open scoped TensorProduct

universe w u

namespace TauCeti

open DeltaRing

/-- The category of *`δ`-pairs*: a `δ`-ring `A`, a commutative ring `R` and a ring map `A → R`. A
morphism is a commutative square whose first entry is a `δ`-map. -/
abbrev DeltaPairCat (p : ℕ) : Type (u + 1) :=
  Comma (forget₂ (DeltaRingCat.{u} p) CommRingCat.{u}) (𝟭 CommRingCat.{u})

namespace DeltaPairCat

variable {p : ℕ}

variable (p) in
/-- The `δ`-pair `(A, R)` of a ring map `φ : A → R` out of a `δ`-ring. -/
abbrev of {A R : Type u} [CommRing A] [DeltaRing p A] [CommRing R] (φ : A →+* R) :
    DeltaPairCat.{u} p where
  left := .of A
  right := .of R
  hom := CommRingCat.ofHom φ

/-- The ring map `A → R` of a `δ`-pair `(A, R)`. -/
abbrev structureMap (X : DeltaPairCat.{u} p) : X.left →+* X.right :=
  X.hom.hom

section OfHom

variable {A B R S : Type u} [CommRing A] [DeltaRing p A] [CommRing B] [DeltaRing p B]
  [CommRing R] [CommRing S] {φ : A →+* R} {ψ : B →+* S}

/-- The map of `δ`-pairs `(A, R) → (B, S)` given by a `δ`-map `f : A → B` and a ring map
`g : R → S` that commute with the structure maps. -/
abbrev ofHom (f : A →+* B) (hf : IsDeltaMap p f) (g : R →+* S) (h : g.comp φ = ψ.comp f) :
    of p φ ⟶ of p ψ where
  left := DeltaRingCat.ofHom f hf
  right := CommRingCat.ofHom g
  w := CommRingCat.hom_ext h.symm

/-- The identity ring maps give the identity map of a `δ`-pair. -/
@[simp]
theorem ofHom_id : ofHom (φ := φ) (RingHom.id A) (isDeltaMap_id p A) (RingHom.id R) rfl =
    𝟙 (of p φ) :=
  rfl

/-- `ofHom` takes composites of commutative squares to composites of maps of `δ`-pairs. This is not
a `simp` lemma, because the left-hand side does not determine `ψ`. -/
theorem ofHom_comp {C T : Type u} [CommRing C] [DeltaRing p C] [CommRing T] {χ : C →+* T}
    {f : A →+* B} (hf : IsDeltaMap p f) {g : R →+* S} (h : g.comp φ = ψ.comp f)
    {f' : B →+* C} (hf' : IsDeltaMap p f') {g' : S →+* T} (h' : g'.comp ψ = χ.comp f') :
    ofHom (φ := φ) (ψ := χ) (f'.comp f) (hf'.comp hf) (g'.comp g)
        (by rw [RingHom.comp_assoc, h, ← RingHom.comp_assoc, h', RingHom.comp_assoc]) =
      ofHom f hf g h ≫ ofHom f' hf' g' h' :=
  rfl

end OfHom

variable {X Y : DeltaPairCat.{u} p}

/-- Maps of `δ`-pairs are equal if their two underlying ring maps are. -/
@[ext]
theorem hom_ext {f g : X ⟶ Y} (hl : DeltaRingCat.Hom.hom f.left = DeltaRingCat.Hom.hom g.left)
    (hr : f.right.hom = g.right.hom) : f = g :=
  Comma.hom_ext _ _ (DeltaRingCat.hom_ext hl) (CommRingCat.hom_ext hr)

/-- The square of ring maps underlying a map of `δ`-pairs commutes. -/
theorem structureMap_comp (f : X ⟶ Y) :
    f.right.hom.comp X.structureMap = Y.structureMap.comp (DeltaRingCat.Hom.hom f.left) := by
  simpa only [CommRingCat.hom_comp, DeltaRingCat.forget₂_commRingCat_map, Functor.id_map,
    CommRingCat.hom_ofHom] using congr(CommRingCat.Hom.hom $(f.w)).symm

section Pi

variable {ι : Type w} (X : ι → DeltaPairCat.{max w u} p)

/-- The product of a family of `δ`-pairs, with both entries formed as products of rings and with
the componentwise `δ`-structure on the first. -/
abbrev piFan : Fan X :=
  Fan.mk
    { left := .of (∀ i, (X i).left)
      right := .of (∀ i, (X i).right)
      hom := CommRingCat.ofHom
        (RingHom.pi fun i ↦ (X i).structureMap.comp (Pi.evalRingHom _ i)) } fun i ↦
    { left := DeltaRingCat.ofHom (Pi.evalRingHom _ i) (isDeltaMap_evalRingHom i)
      right := CommRingCat.ofHom (Pi.evalRingHom _ i)
      w := rfl }

/-- `piFan X` is a product of the family `X` in the category of `δ`-pairs. -/
def isLimitPiFan : IsLimit (piFan X) :=
  -- both entries are limits: a tuple of ring maps is determined by its components
  Comma.fstSndJointlyReflectLimit
    ((isLimitMapConeFanMkEquiv _ _ _).symm <| Fan.IsLimit.mk _
      (fun s ↦ DeltaRingCat.ofHom (RingHom.pi fun i ↦ DeltaRingCat.Hom.hom (s.proj i))
        (.pi fun _ ↦ DeltaRingCat.Hom.isDeltaMap _))
      (fun _ _ ↦ DeltaRingCat.hom_ext (RingHom.ext fun _ ↦ rfl))
      fun _ _ hm ↦ DeltaRingCat.hom_ext <| RingHom.ext fun x ↦ funext fun i ↦
        congr(DeltaRingCat.Hom.hom $(hm i) x))
    ((isLimitMapConeFanMkEquiv _ _ _).symm <| Fan.IsLimit.mk _
      (fun s ↦ CommRingCat.ofHom (RingHom.pi fun i ↦ (s.proj i).hom))
      (fun _ _ ↦ CommRingCat.hom_ext (RingHom.ext fun _ ↦ rfl))
      fun _ _ hm ↦ CommRingCat.hom_ext <| RingHom.ext fun x ↦ funext fun i ↦
        congr($(hm i).hom x))

instance : HasProducts.{w} (DeltaPairCat.{max w u} p) :=
  hasProducts_of_limit_fans piFan isLimitPiFan

instance : HasFiniteProducts (DeltaPairCat.{u} p) :=
  hasFiniteProducts_of_hasProducts.{u} _

end Pi

section BaseChange

variable (A R A' : Type u) [CommRing A] [DeltaRing p A] [CommRing R] [Algebra A R] [CommRing A']
  [DeltaRing p A'] [Algebra A A']

/-- **Base change of `δ`-pairs is a pushout**: for a `δ`-map `A → A'`, the `δ`-pair
`(A', A' ⊗[A] R)` is the pushout of `(A, R)` and `(A', A')` over `(A, A)`. -/
theorem isPushout_baseChange (h : IsDeltaMap p (algebraMap A A')) :
    IsPushout
      (ofHom (φ := RingHom.id A) (ψ := algebraMap A R) (RingHom.id A) (isDeltaMap_id p A)
        (algebraMap A R) rfl)
      (ofHom (φ := RingHom.id A) (ψ := RingHom.id A') (algebraMap A A') h (algebraMap A A') rfl)
      (ofHom (φ := algebraMap A R) (ψ := algebraMap A' (A' ⊗[A] R)) (algebraMap A A') h
        Algebra.TensorProduct.includeRight.toRingHom (by ext; simp))
      (ofHom (φ := RingHom.id A') (ψ := algebraMap A' (A' ⊗[A] R)) (RingHom.id A')
        (isDeltaMap_id p A') Algebra.TensorProduct.includeLeftRingHom rfl) := by
  -- the square of `δ`-rings, and its image in commutative rings, have identities as two sides
  have H₁ := IsPushout.of_id_fst (f := DeltaRingCat.ofHom (algebraMap A A') h)
  have := (H₁.preservesColimit_span_iff (F := forget₂ (DeltaRingCat p) CommRingCat)).mpr
    (by simpa only [CategoryTheory.Functor.map_id] using IsPushout.of_id_fst)
  refine .of_isColimit' ⟨by apply hom_ext <;> ext <;> simp⟩ ?_
  apply +allowSynthFailures Comma.fstSndJointlyReflectColimit
  -- the first entry of `ofHom f _ g _` is `DeltaRingCat.ofHom f _` by definition, and
  -- `DeltaRingCat.ofHom (RingHom.id _) _` is `𝟙 _` by definition (`DeltaRingCat.ofHom_id`)
  · refine preservesColimit_of_iso_diagram
      (K₁ := span (𝟙 _) (DeltaRingCat.ofHom (algebraMap A A') h)) _ (Iso.symm ?_)
    exact diagramIsoSpan _
  · exact (isColimitMapCoconePushoutCoconeEquiv _ _).symm H₁.isColimit
  · exact (isColimitMapCoconePushoutCoconeEquiv _ _).symm
      (CommRingCat.isPushout_tensorProduct A A' R).flip.isColimit

end BaseChange

section Bounded

variable (p) in
/-- A `δ`-pair `(A, R)` is *bounded* if `A` and `R` have bounded `p^∞`-torsion: some power of `p`
kills every element of `A` or `R` killed by a power of `p`. -/
def isBounded : ObjectProperty (DeltaPairCat.{u} p) := fun X ↦
  Module.HasBoundedPowTorsion X.left p ∧ Module.HasBoundedPowTorsion X.right p

/-- Boundedness of a `δ`-pair `(A, R)`, with `p` acting as an element of `A` and of `R`. -/
theorem isBounded_iff : isBounded p X ↔
    Module.HasBoundedPowTorsion X.left (p : X.left) ∧
      Module.HasBoundedPowTorsion X.right (p : X.right) := by
  simp only [Module.hasBoundedPowTorsion_natCast_iff, isBounded]

instance : (isBounded.{u} p).IsClosedUnderIsomorphisms where
  of_iso {X Y} e h := by
    refine ⟨h.1.of_injective (DeltaRingCat.Hom.hom e.inv.left).toAddMonoidHom.toNatLinearMap ?_,
      h.2.of_injective e.inv.right.hom.toAddMonoidHom.toNatLinearMap ?_⟩
    · exact (ConcreteCategory.bijective_of_isIso e.inv.left).injective
    · exact (ConcreteCategory.bijective_of_isIso e.inv.right).injective

/-- A finite product of `δ`-pairs is bounded exactly when every factor is. -/
theorem isBounded_piFan_pt_iff {ι : Type w} [Finite ι] {X : ι → DeltaPairCat.{max w u} p} :
    isBounded p (piFan X).pt ↔ ∀ i, isBounded p (X i) := by
  simp only [isBounded, forall_and]
  -- the entries of `(piFan X).pt` are product rings, on which `ℕ` acts componentwise by definition
  exact and_congr Module.hasBoundedPowTorsion_pi_iff Module.hasBoundedPowTorsion_pi_iff

instance : (isBounded.{u} p).IsClosedUnderFiniteProducts :=
  .of_isClosedUnderLimitsOfShape.{u} fun _ _ ↦
    { limitsOfShape_le := fun _ ⟨h⟩ ↦
        (isBounded p).prop_of_iso
          (h.isLimit.conePointsIsoOfNatIso (isLimitPiFan fun j ↦ h.diag.obj ⟨j⟩)
            (Discrete.natIso fun _ ↦ Iso.refl _)).symm
          (isBounded_piFan_pt_iff.mpr fun j ↦ h.prop_diag_obj ⟨j⟩) }

/-- **Flat base change preserves bounded `δ`-pairs**: if `(A, R)` is bounded and `A → A'` is flat,
then `(A', A' ⊗[A] R)` is bounded. In particular `A'` has bounded `p^∞`-torsion. -/
theorem isBounded_baseChange {A R : Type u} [CommRing A] [DeltaRing p A] [CommRing R] [Algebra A R]
    (h : isBounded p (of p (algebraMap A R))) (A' : Type u) [CommRing A'] [DeltaRing p A']
    [Algebra A A'] [Module.Flat A A'] :
    isBounded p (of p (algebraMap A' (A' ⊗[A] R))) := by
  have hA : Module.HasBoundedPowTorsion A (p : A) :=
    Module.hasBoundedPowTorsion_natCast_iff.mpr h.1
  have hR : Module.HasBoundedPowTorsion R (p : A) :=
    Module.hasBoundedPowTorsion_natCast_iff.mpr h.2
  exact ⟨Module.hasBoundedPowTorsion_natCast_iff.mp hA.of_flat,
    Module.hasBoundedPowTorsion_natCast_iff.mp
      ((TensorProduct.comm A R A').hasBoundedPowTorsion_iff.mp hR.tensorProduct)⟩

variable [hp : Fact p.Prime]

/-- `(ℤ_p, R)` is bounded exactly when `R` has bounded `p^∞`-torsion. -/
theorem isBounded_of_padicInt_iff {R : Type} [CommRing R] (φ : ℤ_[p] →+* R) :
    isBounded p (of p φ) ↔ Module.HasBoundedPowTorsion R p :=
  and_iff_right (Module.hasBoundedPowTorsion_natCast_iff.mp (.of_isNoetherian (p : ℤ_[p])))

/-- The `δ`-pairs `(ℤ_p, ℤ/pⁿ)` are bounded. -/
theorem isBounded_of_toZModPow (n : ℕ) : isBounded p (of p (PadicInt.toZModPow (p := p) n)) :=
  (isBounded_of_padicInt_iff _).mpr <| .of_forall_pow_smul_eq_zero (n := n) fun x ↦ by
    rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]

/-- **Bounded `δ`-pairs are not closed under infinite products**: the product of the bounded
`δ`-pairs `(ℤ_p, ℤ/pⁿ)` over all `n` is not bounded. -/
theorem not_isBounded_piFan_toZModPow :
    ¬ isBounded p (piFan fun n : ℕ ↦ of p (PadicInt.toZModPow (p := p) n)).pt :=
  -- the second entry of the product is `∏ n, ℤ/pⁿ`, on which `ℕ` acts componentwise by definition
  fun h ↦ Module.not_hasBoundedPowTorsion_pi_zmod hp.out.one_lt h.2

end Bounded

section Free

variable [Fact p.Prime]

variable (p) in
/-- The free `δ`-pair on sets `S` and `T`: the free `δ`-ring `A` on `S`, with the polynomial ring
`A[T]`. -/
noncomputable abbrev free (S T : Type u) : DeltaPairCat.{u} p :=
  of p (MvPolynomial.C : FreeDeltaRing p S →+* MvPolynomial T (FreeDeltaRing p S))

/-- **The universal property of free `δ`-pairs**: a map from the free `δ`-pair on `S` and `T` to
`(A, R)` is a function `S → A` and a function `T → R`, the values on the generators. -/
noncomputable def freeHomEquiv (S T : Type u) (X : DeltaPairCat.{u} p) :
    (free p S T ⟶ X) ≃ (S → X.left) × (T → X.right) where
  toFun f := (fun s ↦ DeltaRingCat.Hom.hom f.left (.X s 0), fun t ↦ f.right.hom (.X t))
  invFun q :=
    { left := DeltaRingCat.ofHom (FreeDeltaRing.lift p S X.left q.1).val
        (FreeDeltaRing.lift p S X.left q.1).property
      right := CommRingCat.ofHom (MvPolynomial.eval₂Hom
        (X.structureMap.comp (FreeDeltaRing.lift p S X.left q.1).val) q.2)
      w := by ext x; simp }
  left_inv f := by
    have hl : (FreeDeltaRing.lift p S X.left
        fun s ↦ DeltaRingCat.Hom.hom f.left (.X s 0)).val = DeltaRingCat.Hom.hom f.left :=
      FreeDeltaRing.isDeltaMap_ext (Subtype.property _) (DeltaRingCat.Hom.isDeltaMap f.left)
        fun s ↦ FreeDeltaRing.lift_apply_X _ s 0
    refine hom_ext hl (MvPolynomial.ringHom_ext (fun x ↦ ?_) fun t ↦ ?_)
    · rw [CommRingCat.hom_ofHom, MvPolynomial.eval₂Hom_C, hl]
      exact (DFunLike.congr_fun (structureMap_comp f) x).symm
    · exact MvPolynomial.eval₂Hom_X' _ _ t
  right_inv q :=
    Prod.ext (funext fun s ↦ FreeDeltaRing.lift_apply_X q.1 s 0)
      (funext fun t ↦ MvPolynomial.eval₂Hom_X' _ _ t)

/-- A map out of a free `δ`-pair corresponds to its values on the generators. -/
@[simp]
theorem freeHomEquiv_apply {S T : Type u} (f : free p S T ⟶ X) :
    freeHomEquiv S T X f =
      (fun s ↦ DeltaRingCat.Hom.hom f.left (.X s 0), fun t ↦ f.right.hom (.X t)) :=
  (rfl)

/-- The first entry of the map of `δ`-pairs attached to `(a, r)` is the `δ`-map attached to `a`. -/
@[simp]
theorem hom_freeHomEquiv_symm_left {S T : Type u} (q : (S → X.left) × (T → X.right)) :
    DeltaRingCat.Hom.hom ((freeHomEquiv S T X).symm q).left =
      (FreeDeltaRing.lift p S X.left q.1).val :=
  (rfl)

/-- The second entry of the map of `δ`-pairs attached to `(a, r)` evaluates polynomials at `r`. -/
@[simp]
theorem hom_freeHomEquiv_symm_right {S T : Type u} (q : (S → X.left) × (T → X.right)) :
    ((freeHomEquiv S T X).symm q).right.hom =
      MvPolynomial.eval₂Hom (X.structureMap.comp (FreeDeltaRing.lift p S X.left q.1).val) q.2 :=
  (rfl)

/-- `freeHomEquiv` is natural in the target. -/
theorem freeHomEquiv_comp {S T : Type u} (f : free p S T ⟶ X) (g : X ⟶ Y) :
    freeHomEquiv S T Y (f ≫ g) =
      Prod.map (DeltaRingCat.Hom.hom g.left ∘ ·) (g.right.hom ∘ ·) (freeHomEquiv S T X f) :=
  -- both sides evaluate the composite ring maps at the generators
  (rfl)

/-- Free `δ`-pairs are bounded. -/
theorem isBounded_free (S T : Type u) : isBounded p (free p S T) := by
  -- `p` is a nonzerodivisor on the free `δ`-ring, over which the polynomial ring is flat
  have h : Module.HasBoundedPowTorsion (FreeDeltaRing p S) (p : FreeDeltaRing p S) :=
    .of_isSMulRegular (isRegular_iff_ne_zero.mpr (NeZero.ne _)).left.isSMulRegular
  refine isBounded_iff.mpr ⟨h, ?_⟩
  rw [← map_natCast (algebraMap (FreeDeltaRing p S) (MvPolynomial T (FreeDeltaRing p S)))]
  exact Module.hasBoundedPowTorsion_algebraMap_iff.mpr h.of_flat

variable (p) in
/-- A `δ`-pair is *finitely presented free* if it is isomorphic to the free `δ`-pair on finite sets
`S` and `T`: a polynomial algebra in finitely many variables over the free `δ`-ring on finitely
many generators. -/
def isFinitelyPresentedFree : ObjectProperty (DeltaPairCat.{u} p) := fun X ↦
  ∃ (S T : Type u) (_ : Finite S) (_ : Finite T), Nonempty (X ≅ free p S T)

/-- The defining condition of `TauCeti.DeltaPairCat.isFinitelyPresentedFree`. -/
theorem isFinitelyPresentedFree_iff : isFinitelyPresentedFree p X ↔
    ∃ (S T : Type u) (_ : Finite S) (_ : Finite T), Nonempty (X ≅ free p S T) :=
  Iff.rfl

/-- The free `δ`-pair on finite sets is finitely presented free. -/
theorem isFinitelyPresentedFree_free (S T : Type u) [Finite S] [Finite T] :
    isFinitelyPresentedFree p (free p S T) :=
  ⟨S, T, ‹_›, ‹_›, ⟨Iso.refl _⟩⟩

instance : (isFinitelyPresentedFree.{u} p).IsClosedUnderIsomorphisms where
  of_iso := fun e ⟨S, T, hS, hT, ⟨e'⟩⟩ ↦ ⟨S, T, hS, hT, ⟨e.symm ≪≫ e'⟩⟩

/-- Finitely presented free `δ`-pairs are bounded. -/
theorem isFinitelyPresentedFree_le_isBounded :
    isFinitelyPresentedFree.{u} p ≤ isBounded p :=
  fun _ ⟨S, T, _, _, ⟨e⟩⟩ ↦ (isBounded p).prop_of_iso e.symm (isBounded_free S T)

end Free

end DeltaPairCat

end TauCeti

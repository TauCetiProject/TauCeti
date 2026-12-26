/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.IsTensorProduct.Pushout
public import TauCeti.LinearAlgebra.TensorProduct.Basic

import Mathlib.RingTheory.Finiteness.Projective
import Mathlib.RingTheory.Flat.Basic
import TauCeti.LinearAlgebra.Dual.FiniteProjective
import TauCeti.RingTheory.Extension.Generators
import TauCeti.RingTheory.Extension.Presentation.Basic

/-!
# Weil restriction along a finite projective algebra

Let `A` be a commutative ring, `B` an `A`-algebra that is finitely generated and projective as an
`A`-module, so that `Spec B → Spec A` is finite locally free, and `C` an arbitrary `B`-algebra.
The Weil restriction of `C` along `B` is the functor on `A`-algebras sending `T` to
the set `C →ₐ[B] B ⊗[A] T` of `B`-algebra homomorphisms; geometrically, it sends `Spec T` to the
set of `Spec B`-morphisms `Spec (B ⊗[A] T) → Spec C`. This file constructs an `A`-algebra
representing this functor, together with its universal point, makes it functorial in
`C`, shows that it carries surjections to surjections (closed immersions to closed immersions), and
shows that its formation commutes with an arbitrary base change `A → A'`. When `C` is finitely
presented over `B`, the representing algebra is finitely presented over `A`; the analogous
finite type statement also holds.

## Main definitions

* `TauCeti.Algebra.WeilRestriction A B C`: an `A`-algebra representing `T ↦ (C →ₐ[B] B ⊗[A] T)`.
* `TauCeti.Algebra.WeilRestriction.universalPoint A B C`: the universal point
  `C →ₐ[B] B ⊗[A] WeilRestriction A B C`.
* `TauCeti.Algebra.WeilRestriction.homEquiv A B C T`: the bijection
  `(WeilRestriction A B C →ₐ[A] T) ≃ (C →ₐ[B] B ⊗[A] T)`, given by composing the universal point
  with `B ⊗[A] -`.
* `TauCeti.Algebra.WeilRestriction.map A B φ`: the homomorphism of Weil restrictions induced by a
  `B`-algebra homomorphism `φ : C →ₐ[B] D`.
* `TauCeti.Algebra.WeilRestriction.mapAlgEquiv A B e`: the isomorphism of Weil restrictions induced
  by an isomorphism `e : C ≃ₐ[B] D` of `B`-algebras.
* `TauCeti.Algebra.WeilRestriction.baseChangeAlgEquiv A B C A' B' C'`: for `B' = B ⊗[A] A'` and
  `C' = C ⊗[B] B'` (expressed through `Algebra.IsPushout`), the `A'`-algebra isomorphism
  `A' ⊗[A] WeilRestriction A B C ≃ₐ[A'] WeilRestriction A' B' C'`.
* `TauCeti.Algebra.WeilRestriction.tensorHomEquiv A B D T`: for an `A`-algebra
  `D`, the Weil restriction of `B ⊗[A] D` represents `T ↦ (D →ₐ[A] T ⊗[A] B)`, the functor of
  morphisms from `Spec B` to `Spec D` over `Spec A`.

## Main results

* `TauCeti.Algebra.WeilRestriction.homEquiv_comp`: `homEquiv` is natural in the `A`-algebra `T`.
* `TauCeti.Algebra.WeilRestriction.hom_ext`: homomorphisms out of the Weil restriction are
  determined by their effect on the universal point.
* `TauCeti.Algebra.WeilRestriction.instFiniteType`: the Weil restriction is of finite type over
  `A` when `C` is of finite type over `B`.
* `TauCeti.Algebra.WeilRestriction.instFinitePresentation`: the Weil restriction is of finite
  presentation over `A` when `C` is finitely presented over `B`.
* `TauCeti.Algebra.WeilRestriction.range_le_iff_range_homEquiv_le`: a homomorphism out of the Weil
  restriction takes values in a subalgebra `S` if and only if the point it classifies takes values
  in `B ⊗[A] S`.
* `TauCeti.Algebra.WeilRestriction.homEquiv_comp_map`: `homEquiv` is natural in the `B`-algebra `C`.
* `TauCeti.Algebra.WeilRestriction.universalCoefficient`: coefficients of the universal point,
  extracted by arbitrary linear functionals; `adjoin_range_universalCoefficient` says they
  generate the representing algebra, without choosing a basis, and
  `Module.Basis.sum_tmul_universalCoefficient` recovers the universal point from its coefficients
  against a basis of `B`.
* `TauCeti.Algebra.WeilRestriction.map_surjective`: the Weil restriction preserves surjections, that
  is, closed immersions.
* `TauCeti.Algebra.WeilRestriction.homEquiv_comp_baseChangeAlgEquiv`: `baseChangeAlgEquiv` is
  compatible with the universal properties: for `g : WeilRestriction A' B' C' →ₐ[A'] T`, the point
  of `C` classified by `g ∘ baseChangeAlgEquiv` restricted to `WeilRestriction A B C` is the
  restriction to `C` of the point of `C'` classified by `g`.
* `TauCeti.Algebra.WeilRestriction.tensorHomEquiv_comp`: `tensorHomEquiv` is natural in `T`.

## References

* S. Bosch, W. Lütkebohmert, M. Raynaud, *Néron Models*, §7.6.
* B. Conrad, *Weil and Grothendieck approaches to adelic points*, Exercise 2.4.
* F. Bruhat, J. Tits, *Groupes réductifs sur un corps local II*, Publ. Math. IHÉS 60 (1984), §1.5.
* [The Stacks Project, Section 05Y8](https://stacks.math.columbia.edu/tag/05Y8) (restriction of
  scalars), and [Lemma 05YC](https://stacks.math.columbia.edu/tag/05YC) (base change).
-/

public noncomputable section

open Algebra TensorProduct MvPolynomial

namespace TauCeti.Algebra

namespace WeilRestriction

section Coordinates

-- A finite family `b` of generators of the `A`-module `B` with coordinate functionals `φ`, in the
-- sense that `x = ∑ j, φ j x • b j` for every `x : B`. It exists when `B` is finite projective.
private structure Coords (A B : Type*) [CommSemiring A] [AddCommMonoid B] [Module A B] where
  n : ℕ
  b : Fin n → B
  φ : Fin n → Module.Dual A B
  sum_smul (x : B) : ∑ j, φ j x • b j = x

variable (A B : Type*) [CommSemiring A] [AddCommMonoid B] [Module A B]

private theorem nonempty_coords [Module.Finite A B] [Module.Projective A B] :
    Nonempty (Coords A B) := by
  obtain ⟨n, b, φ, h⟩ := exists_sum_dual_smul_eq (R := A) (M := B)
  exact ⟨⟨n, b, φ, h⟩⟩

-- The chosen coordinate system on a finite projective module.
private def coords [Module.Finite A B] [Module.Projective A B] : Coords A B :=
  (nonempty_coords A B).some

variable {A B} (T : Type*) [AddCommMonoid T] [Module A T]

-- The `j`-th coordinate `B ⊗[A] T → T`, sending `x ⊗ t` to `φ j x • t`.
private def Coords.coord (K : Coords A B) (j : Fin K.n) : B ⊗[A] T →ₗ[A] T :=
  LinearMap.tensorComponent (K.φ j) ∘ₗ (TensorProduct.comm A B T).toLinearMap

variable {T}

private lemma Coords.coord_tmul (K : Coords A B) (j : Fin K.n) (x : B) (t : T) :
    K.coord T j (x ⊗ₜ t) = K.φ j x • t := by
  simp [coord, LinearMap.tensorComponent_tmul]

private lemma Coords.coord_eq_tensorComponent (K : Coords A B) (j : Fin K.n)
    (z : B ⊗[A] T) :
    K.coord T j z = LinearMap.tensorComponent (K.φ j) (TensorProduct.comm A B T z) :=
  rfl

private lemma Coords.sum_tmul_coord (K : Coords A B) (z : B ⊗[A] T) :
    ∑ j, K.b j ⊗ₜ K.coord T j z = z := by
  simp_rw [K.coord_eq_tensorComponent]
  apply (TensorProduct.comm A B T).injective
  simpa using LinearMap.sum_tensorComponent_tmul K.b K.φ K.sum_smul
    (TensorProduct.comm A B T z)

-- The family `i ↦ ∑ j, b j ⊗ X (i, j)` in `B ⊗[A] A[X]`, where `A[X]` is the polynomial ring in
-- the variables `X (i, j)`. For a commutative `A`-algebra `T`, every family `ι → B ⊗[A] T` is its
-- image under `B ⊗[A] g` for some `g : A[X] →ₐ[A] T`.
private def pt {ι : Type*} (K : Coords A B) (i : ι) : B ⊗[A] MvPolynomial (ι × Fin K.n) A :=
  ∑ j, K.b j ⊗ₜ X (i, j)

-- The coordinates of a family of elements of `B ⊗[A] T`.
private def coordsOf {ι : Type*} (K : Coords A B) (z : ι → B ⊗[A] T) : ι × Fin K.n → T :=
  fun ij ↦ K.coord T ij.2 (z ij.1)

end Coordinates

section Points

variable {A B : Type*} [CommSemiring A] [CommSemiring B] [Algebra A B]

private lemma Coords.coord_lTensor {T T' : Type*} [Semiring T] [Algebra A T]
    [Semiring T'] [Algebra A T'] (K : Coords A B)
    (g : T →ₐ[A] T') (j : Fin K.n) (z : B ⊗[A] T) :
    K.coord T' j (Algebra.TensorProduct.lTensor (S := B) B g z) = g (K.coord T j z) := by
  induction z <;> simp [coord_tmul, *]

variable {ι : Type*} {T : Type*} [CommSemiring T] [Algebra A T]

private lemma lTensor_aeval_coordsOf_pt (K : Coords A B) (z : ι → B ⊗[A] T) (i : ι) :
    Algebra.TensorProduct.lTensor (S := B) B (aeval (coordsOf K z)) (pt K i) = z i := by
  simp [pt, coordsOf, K.sum_tmul_coord]

end Points

section Construction

variable {A B C : Type*} [CommRing A] [CommRing B] [CommRing C] [Algebra A B] [Algebra B C]
  {ι σ : Type*} {T : Type*} [CommRing T] [Algebra A T]

-- The defining relations of the representing algebra. For `(i, k)`: the `k`-th coordinate of
-- `pt K i` is `X (i, k)`, i.e. the vector `X (i, ·)` is fixed by the idempotent
-- `Tⁿ → B ⊗[A] T → Tⁿ`, where `T` is the polynomial ring. For `(r, k)`: the `k`-th coordinate of
-- the relation `r` of `P` evaluated at `pt K` vanishes.
private def relation (P : Presentation B C ι σ) (K : Coords A B) :
    (ι × Fin K.n) ⊕ (σ × Fin K.n) → MvPolynomial (ι × Fin K.n) A
  | .inl (i, k) => X (i, k) - K.coord _ k (pt K i)
  | .inr (r, k) => K.coord _ k (aeval (pt K) (P.relation r))

-- The `A`-algebra representing `T ↦ (C →ₐ[B] B ⊗[A] T)` attached to the presentation `P` and the
-- coordinates `K`: polynomials in the coordinates of the generators of `P`, modulo `relation P K`.
private abbrev RepresentingAlgebra (P : Presentation B C ι σ) (K : Coords A B) :=
  MvPolynomial (ι × Fin K.n) A ⧸ Ideal.span (Set.range (relation P K))

private lemma aeval_coordsOf_relation (P : Presentation B C ι σ) (K : Coords A B)
    (h : C →ₐ[B] B ⊗[A] T) (q : (ι × Fin K.n) ⊕ (σ × Fin K.n)) :
    aeval (coordsOf K (h ∘ P.val)) (relation P K q) = 0 := by
  rcases q with ⟨i, k⟩ | ⟨r, k⟩
  · simp [relation, ← Coords.coord_lTensor, lTensor_aeval_coordsOf_pt, coordsOf]
  · rw [relation, ← Coords.coord_lTensor, comp_aeval_apply]
    simp [lTensor_aeval_coordsOf_pt, ← comp_aeval_apply]

-- The universal point of `RepresentingAlgebra P K`: it sends `P.val i` to the image of `pt K i`.
private def universalPointOfPresentation (P : Presentation B C ι σ) (K : Coords A B) :
    C →ₐ[B] B ⊗[A] RepresentingAlgebra P K :=
  P.lift
    (fun i ↦ Algebra.TensorProduct.lTensor (S := B) B (Ideal.Quotient.mkₐ A _) (pt K i)) fun r ↦ by
      -- expanded in the coordinates `K`, the `k`-th coordinate of the relation evaluated at
      -- `pt K` is `relation P K (.inr (r, k))`, which vanishes in the quotient
      rw [← comp_aeval_apply, ← K.sum_tmul_coord (Algebra.TensorProduct.lTensor _ _ _)]
      simp [Coords.coord_lTensor, ← relation.eq_2]

variable (T) in
-- The universal property of `RepresentingAlgebra P K`.
private def homEquivOfPresentation (P : Presentation B C ι σ) (K : Coords A B) :
    (RepresentingAlgebra P K →ₐ[A] T) ≃ (C →ₐ[B] B ⊗[A] T) where
  toFun g := (Algebra.TensorProduct.lTensor B g).comp (universalPointOfPresentation P K)
  invFun h := Ideal.Quotient.liftₐ _ (aeval (coordsOf K (h ∘ P.val))) fun _ ha ↦
    RingHom.mem_ker.1 (Ideal.span_le.2 (Set.range_subset_iff.2 (aeval_coordsOf_relation P K h)) ha)
  left_inv g := Ideal.Quotient.algHom_ext _ <| MvPolynomial.algHom_ext fun ⟨i, j⟩ ↦ by
    -- the relation `.inl (i, j)` identifies `X (i, j)` with the `j`-th coordinate of `pt K i`
    have hrel : Ideal.Quotient.mkₐ A (Ideal.span (Set.range (relation P K))) (X (i, j)) =
        Ideal.Quotient.mkₐ A _ (K.coord _ j (pt K i)) :=
      Ideal.Quotient.eq.2 (Ideal.subset_span ⟨.inl (i, j), rfl⟩)
    rw [Ideal.Quotient.liftₐ_comp, aeval_X, AlgHom.comp_apply, hrel, ← Coords.coord_lTensor]
    simp [coordsOf, universalPointOfPresentation, Presentation.lift_val, Coords.coord_lTensor]
  right_inv h := P.algHom_ext fun i ↦ by
    rw [AlgHom.comp_apply, universalPointOfPresentation, Presentation.lift_val,
      ← AlgHom.comp_apply, ← Algebra.TensorProduct.map_id_comp, Ideal.Quotient.liftₐ_comp]
    exact lTensor_aeval_coordsOf_pt K _ i

private lemma homEquivOfPresentation_apply (P : Presentation B C ι σ) (K : Coords A B)
    (g : RepresentingAlgebra P K →ₐ[A] T) :
    homEquivOfPresentation T P K g =
      (Algebra.TensorProduct.lTensor B g).comp (universalPointOfPresentation P K) := (rfl)

private lemma homEquivOfPresentation_comp (P : Presentation B C ι σ) (K : Coords A B)
    {T' : Type*} [CommRing T'] [Algebra A T']
    (g : RepresentingAlgebra P K →ₐ[A] T) (h : T →ₐ[A] T') :
    homEquivOfPresentation T' P K (h.comp g) =
      (Algebra.TensorProduct.lTensor B h).comp (homEquivOfPresentation T P K g) := by
  simp [homEquivOfPresentation_apply, Algebra.TensorProduct.map_id_comp, AlgHom.comp_assoc]

end Construction

end WeilRestriction

variable (A B C : Type*) [CommRing A] [CommRing B] [CommRing C] [Algebra A B] [Algebra B C]
  [Module.Finite A B] [Module.Projective A B]

/-- The **Weil restriction** of a `B`-algebra `C` along a finite projective
`A`-algebra `B`: an `A`-algebra representing the functor sending an `A`-algebra `T` to the set
`C →ₐ[B] B ⊗[A] T`, see `WeilRestriction.homEquiv`. -/
def WeilRestriction : Type _ :=
  WeilRestriction.RepresentingAlgebra (Generators.self B C).kerPresentation
    (WeilRestriction.coords A B)
deriving CommRing, Algebra A

namespace WeilRestriction

/-- The universal point of the Weil restriction, corresponding to the identity of
`WeilRestriction A B C` under `WeilRestriction.homEquiv`: for every `A`-algebra `T`, each
`B`-algebra homomorphism `C →ₐ[B] B ⊗[A] T` is its composite with `B ⊗[A] g` for a unique
`g : WeilRestriction A B C →ₐ[A] T`. -/
def universalPoint : C →ₐ[B] B ⊗[A] WeilRestriction A B C :=
  universalPointOfPresentation (Generators.self B C).kerPresentation (coords A B)

variable (T : Type*) [CommRing T] [Algebra A T]

/-- The universal property of the Weil restriction: the bijection between `A`-algebra homomorphisms
`g : WeilRestriction A B C →ₐ[A] T` and `B`-algebra homomorphisms `C →ₐ[B] B ⊗[A] T` that sends `g`
to the composite `C → B ⊗[A] WeilRestriction A B C → B ⊗[A] T` of the universal point with
`B ⊗[A] g`. It is natural in `T`, see `WeilRestriction.homEquiv_comp`. -/
def homEquiv : (WeilRestriction A B C →ₐ[A] T) ≃ (C →ₐ[B] B ⊗[A] T) :=
  homEquivOfPresentation T (Generators.self B C).kerPresentation (coords A B)

variable {A B C T}

/-- `WeilRestriction.homEquiv` sends `g` to the composite of the universal point with
`B ⊗[A] g`. -/
@[simp]
theorem homEquiv_apply (g : WeilRestriction A B C →ₐ[A] T) :
    homEquiv A B C T g = (Algebra.TensorProduct.lTensor B g).comp (universalPoint A B C) := (rfl)

/-- Naturality of `WeilRestriction.homEquiv` in the `A`-algebra `T`: post-composing with
`h : T →ₐ[A] T'` corresponds to post-composing with `B ⊗[A] h`. -/
theorem homEquiv_comp {T' : Type*} [CommRing T'] [Algebra A T'] (g : WeilRestriction A B C →ₐ[A] T)
    (h : T →ₐ[A] T') : homEquiv A B C T' (h.comp g) =
      (Algebra.TensorProduct.lTensor B h).comp (homEquiv A B C T g) := by
  simp [Algebra.TensorProduct.map_id_comp, AlgHom.comp_assoc]

/-- Two `A`-algebra homomorphisms out of the Weil restriction are equal if they agree on the
universal point, that is, if they classify the same point `C →ₐ[B] B ⊗[A] T` under
`WeilRestriction.homEquiv`. See note [partially-applied ext lemmas]. -/
@[ext]
theorem hom_ext {g₁ g₂ : WeilRestriction A B C →ₐ[A] T}
    (h : (Algebra.TensorProduct.lTensor B g₁).comp (universalPoint A B C) =
      (Algebra.TensorProduct.lTensor B g₂).comp (universalPoint A B C)) : g₁ = g₂ :=
  (homEquiv A B C T).injective <| by simpa using h

-- Any presentation and any finite dual generating family give the same representing algebra.
private def presentationAlgEquiv {ι σ : Type*} (P : Presentation B C ι σ) (K : Coords A B) :
    RepresentingAlgebra P K ≃ₐ[A] WeilRestriction A B C :=
  let f := (homEquiv A B C (RepresentingAlgebra P K)).symm
    (universalPointOfPresentation P K)
  let g := (homEquivOfPresentation (WeilRestriction A B C) P K).symm
    (universalPoint A B C)
  have hf : homEquiv A B C (RepresentingAlgebra P K) f = universalPointOfPresentation P K :=
    Equiv.apply_symm_apply _ _
  have hg : homEquivOfPresentation (WeilRestriction A B C) P K g =
      universalPoint A B C := Equiv.apply_symm_apply _ _
  AlgEquiv.ofAlgHom g f
    (by
      apply (homEquiv A B C (WeilRestriction A B C)).injective
      rw [homEquiv_comp, hf]
      simpa only [homEquivOfPresentation_apply, homEquiv_apply, Algebra.TensorProduct.map_id,
        AlgHom.comp_id, AlgHom.id_comp] using hg)
    (by
      apply (homEquivOfPresentation (RepresentingAlgebra P K) P K).injective
      rw [homEquivOfPresentation_comp, hg]
      simpa only [homEquiv_apply, homEquivOfPresentation_apply, Algebra.TensorProduct.map_id,
        AlgHom.id_comp] using hf)

/-- The Weil restriction of a finitely presented algebra along a finite projective algebra is of
finite presentation over `A`. -/
instance instFinitePresentation [FinitePresentation B C] :
    FinitePresentation A (WeilRestriction A B C) := by
  let P := Presentation.ofFinitePresentation B C
  let K := coords A B
  let : FinitePresentation A (RepresentingAlgebra P K) :=
    FinitePresentation.quotient <| Submodule.fg_span <| Set.finite_range _
  exact FinitePresentation.equiv (presentationAlgEquiv P K)

/-- An `A`-algebra homomorphism `g` out of the Weil restriction takes values in a subalgebra `S`
of `T` if and only if the point `homEquiv A B C T g : C →ₐ[B] B ⊗[A] T` it classifies takes values
in the image of `B ⊗[A] S`. Geometrically, a morphism `Spec T → Res_{B/A} (Spec C)` factors through
`Spec T → Spec S` exactly when the corresponding morphism `Spec (B ⊗[A] T) → Spec C` factors
through `Spec (B ⊗[A] T) → Spec (B ⊗[A] S)`. -/
theorem range_le_iff_range_homEquiv_le {g : WeilRestriction A B C →ₐ[A] T} {S : Subalgebra A T} :
    g.range ≤ S ↔
      (homEquiv A B C T g).range ≤ (Algebra.TensorProduct.lTensor (S := B) B S.val).range := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [← AlgHom.val_comp_codRestrict g S fun x ↦ h ⟨x, rfl⟩, homEquiv_comp]
    exact AlgHom.range_comp_le_range _ _
  · -- `B ⊗[A] S → B ⊗[A] T` is injective since `B` is flat over `A`, so the point classified by
    -- `g` lifts to a point `v` with values in `B ⊗[A] S`, and `g` factors through the
    -- homomorphism into `S` classifying `v`
    have hinj : Function.Injective (Algebra.TensorProduct.lTensor (S := B) B S.val) :=
      Module.Flat.lTensor_preserves_injective_linearMap _ Subtype.val_injective
    let v : C →ₐ[B] B ⊗[A] S := (AlgEquiv.ofInjective _ hinj).symm.toAlgHom.comp
      ((homEquiv A B C T g).codRestrict _ fun c ↦ h ⟨c, rfl⟩)
    have hv : (Algebra.TensorProduct.lTensor (S := B) B S.val).comp v = homEquiv A B C T g := by
      ext c
      exact congr_arg Subtype.val ((AlgEquiv.ofInjective _ hinj).apply_symm_apply _)
    have hg : S.val.comp ((homEquiv A B C S).symm v) = g :=
      (homEquiv A B C T).injective <| by rw [homEquiv_comp, Equiv.apply_symm_apply, hv]
    rw [← hg, AlgHom.range_comp]
    exact Subalgebra.map_le.2 fun x _ ↦ x.property

section Map

variable {D E : Type*} [CommRing D] [CommRing E] [Algebra B D] [Algebra B E]

variable (A B) in
/-- The functoriality of the Weil restriction: a `B`-algebra homomorphism `φ : C →ₐ[B] D` induces
the `A`-algebra homomorphism `WeilRestriction A B C →ₐ[A] WeilRestriction A B D` classifying the
point of `C` obtained by composing `φ` with the universal point of `D`, see
`WeilRestriction.homEquiv_map`. On points it is precomposition with `φ`, see
`WeilRestriction.homEquiv_comp_map`. -/
def map (φ : C →ₐ[B] D) : WeilRestriction A B C →ₐ[A] WeilRestriction A B D :=
  (homEquiv A B C _).symm ((universalPoint A B D).comp φ)

/-- `WeilRestriction.map φ` classifies the composite of `φ` with the universal point. -/
theorem homEquiv_map (φ : C →ₐ[B] D) :
    homEquiv A B C _ (map A B φ) = (universalPoint A B D).comp φ :=
  Equiv.apply_symm_apply _ _

/-- `WeilRestriction.map φ` carries the universal point of `C` to the universal point of `D`,
along `φ`. -/
@[simp]
theorem lTensor_map_universalPoint (φ : C →ₐ[B] D) (c : C) :
    Algebra.TensorProduct.lTensor (S := B) B (map A B φ) (universalPoint A B C c) =
      universalPoint A B D (φ c) :=
  congr($(homEquiv_map φ) c)

/-- Naturality of `WeilRestriction.homEquiv` in the `B`-algebra `C`: precomposing with
`WeilRestriction.map φ` corresponds to precomposing with `φ`. -/
theorem homEquiv_comp_map (φ : C →ₐ[B] D) (g : WeilRestriction A B D →ₐ[A] T) :
    homEquiv A B C T (g.comp (map A B φ)) = (homEquiv A B D T g).comp φ := by
  rw [homEquiv_comp, homEquiv_map, homEquiv_apply, AlgHom.comp_assoc]

/-- The identity of `C` induces the identity of the Weil restriction. -/
@[simp]
theorem map_id : map A B (AlgHom.id B C) = AlgHom.id A (WeilRestriction A B C) := by
  ext c
  simp

/-- The functoriality of the Weil restriction respects composition. -/
theorem map_comp (ψ : D →ₐ[B] E) (φ : C →ₐ[B] D) :
    map A B (ψ.comp φ) = (map A B ψ).comp (map A B φ) := by
  ext c
  simp [Algebra.TensorProduct.map_id_comp]

variable (A B) in
/-- The isomorphism of Weil restrictions induced by an isomorphism of `B`-algebras, given by
`WeilRestriction.map` in both directions. -/
def mapAlgEquiv (e : C ≃ₐ[B] D) : WeilRestriction A B C ≃ₐ[A] WeilRestriction A B D :=
  .ofAlgHom (map A B e.toAlgHom) (map A B e.symm.toAlgHom)
    (by rw [← map_comp, AlgEquiv.comp_symm, map_id])
    (by rw [← map_comp, AlgEquiv.symm_comp, map_id])

/-- The homomorphism underlying `WeilRestriction.mapAlgEquiv e` is `WeilRestriction.map e`. -/
@[simp]
theorem mapAlgEquiv_toAlgHom (e : C ≃ₐ[B] D) :
    (mapAlgEquiv A B e).toAlgHom = map A B e.toAlgHom :=
  AlgEquiv.toAlgHom_ofAlgHom ..

/-- `WeilRestriction.mapAlgEquiv e` agrees pointwise with `WeilRestriction.map e`. -/
@[simp]
theorem mapAlgEquiv_apply (e : C ≃ₐ[B] D) (x : WeilRestriction A B C) :
    mapAlgEquiv A B e x = map A B e.toAlgHom x :=
  congr($(mapAlgEquiv_toAlgHom e) x)

/-- The inverse of `WeilRestriction.mapAlgEquiv e` is induced by the inverse of `e`. -/
@[simp]
theorem mapAlgEquiv_symm (e : C ≃ₐ[B] D) : (mapAlgEquiv A B e).symm = mapAlgEquiv A B e.symm :=
  AlgEquiv.ofAlgHom_symm ..

/-- **The Weil restriction preserves closed immersions.** If `φ : C →ₐ[B] D` is surjective, so
that `Spec D → Spec C` is a closed immersion, then so is `Res_{B/A} (Spec D) → Res_{B/A} (Spec C)`:
`WeilRestriction.map φ` is surjective. -/
theorem map_surjective {φ : C →ₐ[B] D} (hφ : Function.Surjective φ) :
    Function.Surjective (map A B φ) := by
  -- the identity of `WeilRestriction A B D` takes values in the range `S` of `map φ`, because the
  -- universal point of `D` takes values in `B ⊗[A] S`: its value at `φ c` is the image of the
  -- universal point of `C` at `c` under `B ⊗[A] map φ`
  have h := (range_le_iff_range_homEquiv_le (g := map A B φ)).1 le_rfl
  rw [homEquiv_map] at h
  rw [← AlgHom.range_eq_top, _root_.eq_top_iff, ← Algebra.range_id,
    range_le_iff_range_homEquiv_le]
  rintro _ ⟨d, rfl⟩
  obtain ⟨c, rfl⟩ := hφ d
  simpa using h ⟨c, rfl⟩

end Map

/-- The Weil restriction of a finite type algebra along a finite projective algebra is of
finite type over `A`. -/
instance instFiniteType [FiniteType B C] : FiniteType A (WeilRestriction A B C) := by
  obtain ⟨n, f, hf⟩ := (FiniteType.iff_quotient_mvPolynomial'').mp
    (inferInstance : FiniteType B C)
  exact FiniteType.of_surjective (map A B f) (map_surjective hf)

section BaseChange

variable (A B C) (A' B' C' : Type*) [CommRing A'] [CommRing B'] [CommRing C'] [Algebra A A']
  [Algebra A' B'] [Algebra A B'] [Algebra B B'] [IsScalarTower A A' B'] [IsScalarTower A B B']
  [IsPushout A B A' B'] [Algebra B' C'] [Algebra B C'] [Algebra C C'] [IsScalarTower B B' C']
  [IsScalarTower B C C'] [IsPushout B C B' C']

-- The base change of the universal point. Writing `W = WeilRestriction A B C`, this is the point of
-- the Weil restriction of `C'` along `B'` with values in `A' ⊗[A] W` that extends, along `C → C'`,
-- the point of `C` classified by `W → A' ⊗[A] W`, moved along
-- `B ⊗[A] (A' ⊗[A] W) ≃ B' ⊗[A'] (A' ⊗[A] W)`.
private def baseChangePoint : C' →ₐ[B'] B' ⊗[A'] (A' ⊗[A] WeilRestriction A B C) :=
  IsPushout.lift B' <| (IsPushout.cancelBaseChangeAlg A B A' B' _).symm.toAlgHom.comp <|
    homEquiv A B C _ Algebra.TensorProduct.includeRight

variable {A B C A' B' C'} [Algebra A' T] [IsScalarTower A A' T]

-- On `C`, composing `baseChangePoint` with `B' ⊗[A'] g` gives the point of `C` classified by the
-- restriction of `g` to `WeilRestriction A B C`, moved to `B' ⊗[A'] T` by `cancelBaseChangeAlg`.
private lemma lTensor_baseChangePoint_algebraMap (g : A' ⊗[A] WeilRestriction A B C →ₐ[A'] T)
    (c : C) : Algebra.TensorProduct.lTensor (S := B') B' g
        (baseChangePoint A B C A' B' C' (algebraMap C C' c)) =
      (IsPushout.cancelBaseChangeAlg A B A' B' T).symm
        (homEquiv A B C T ((g.restrictScalars A).comp Algebra.TensorProduct.includeRight) c) := by
  simp [baseChangePoint, ← IsPushout.cancelBaseChangeAlg_symm_lTensor,
    Algebra.TensorProduct.map_id_comp]

-- `A'`-algebra homomorphisms out of `A' ⊗[A] WeilRestriction A B C` are determined by their effect
-- on the base change of the universal point.
private lemma baseChange_hom_ext {g₁ g₂ : A' ⊗[A] WeilRestriction A B C →ₐ[A'] T}
    (h : (Algebra.TensorProduct.lTensor B' g₁).comp (baseChangePoint A B C A' B' C') =
      (Algebra.TensorProduct.lTensor B' g₂).comp (baseChangePoint A B C A' B' C')) : g₁ = g₂ := by
  -- `ext` applies `Algebra.TensorProduct.ext_ring` and `hom_ext`, reducing to the elements of `C`
  ext c
  simpa [lTensor_baseChangePoint_algebraMap] using congr($h (algebraMap C C' c))

variable (A B C) in
-- The `A'`-algebra homomorphism `A' ⊗[A] WeilRestriction A B C → T` classifying a `T`-point `h` of
-- the Weil restriction of `C'` along `B'` with respect to the base change of the universal point:
-- restrict `h` to `C`, transport it along `B' ⊗[A'] T ≃ B ⊗[A] T`, classify the result by
-- `homEquiv`, and extend scalars from `A` to `A'`.
private def baseChangeLift (h : C' →ₐ[B'] B' ⊗[A'] T) :
    A' ⊗[A] WeilRestriction A B C →ₐ[A'] T :=
  Algebra.TensorProduct.liftEquivRight A A' _ T <| (homEquiv A B C T).symm <|
    (IsPushout.cancelBaseChangeAlg A B A' B' T).toAlgHom.comp <|
      (h.restrictScalars B).comp (IsScalarTower.toAlgHom B C C')

private lemma lTensor_baseChangeLift_comp_baseChangePoint (h : C' →ₐ[B'] B' ⊗[A'] T) :
    (Algebra.TensorProduct.lTensor B' (baseChangeLift A B C h)).comp
      (baseChangePoint A B C A' B' C') = h := by
  refine IsPushout.algHom_ext' (R := B) (S := C) <| AlgHom.ext fun c ↦ ?_
  simp [lTensor_baseChangePoint_algebraMap, baseChangeLift]

variable (A B C A' B' C')

/-- **The Weil restriction commutes with base change.** If `B' = B ⊗[A] A'` and
`C' = C ⊗[B] B'`, as expressed by `Algebra.IsPushout A B A' B'` and `Algebra.IsPushout B C B' C'`,
this is an isomorphism of `A'`-algebras from `A' ⊗[A] WeilRestriction A B C` to the Weil
restriction of `C'` along `B'`. It is compatible with the universal properties, see
`WeilRestriction.homEquiv_comp_baseChangeAlgEquiv`. The finite projective hypotheses on `B'` follow
from its pushout, and are filled in by default with `Module.Finite.of_isPushout` and
`Module.Projective.of_isPushout`. -/
def baseChangeAlgEquiv (hfin : Module.Finite A' B' := .of_isPushout A B A' B')
    (hproj : Module.Projective A' B' := .of_isPushout A B A' B') :
    A' ⊗[A] WeilRestriction A B C ≃ₐ[A'] WeilRestriction A' B' C' :=
  -- `baseChangeLift` takes a target `T` with `[Algebra A T] [IsScalarTower A A' T]`: make the Weil
  -- restriction of `C'` along `B'` an `A`-algebra through `A → A'`
  let _ : Algebra A (WeilRestriction A' B' C') := Algebra.compHom _ (algebraMap A A')
  have _ : IsScalarTower A A' (WeilRestriction A' B' C') := .of_algebraMap_eq' rfl
  AlgEquiv.ofAlgHom (baseChangeLift A B C (universalPoint A' B' C'))
    ((homEquiv A' B' C' _).symm (baseChangePoint A B C A' B' C'))
    -- the composite on `WeilRestriction A' B' C'` fixes the universal point
    (hom_ext <| by
      simp [Algebra.TensorProduct.map_id_comp, AlgHom.comp_assoc, ← homEquiv_apply,
        lTensor_baseChangeLift_comp_baseChangePoint])
    -- the composite on `A' ⊗[A] WeilRestriction A B C` fixes `baseChangePoint`
    (baseChange_hom_ext (B' := B') (C' := C') <| by
      simp [Algebra.TensorProduct.map_id_comp, AlgHom.comp_assoc, ← homEquiv_apply,
        lTensor_baseChangeLift_comp_baseChangePoint])

variable {A B C A' B' C'} {hfin : Module.Finite A' B'} {hproj : Module.Projective A' B'}

-- `baseChangeAlgEquiv` carries `baseChangePoint`, the base change of the universal point, to the
-- universal point of `WeilRestriction A' B' C'`.
private lemma lTensor_baseChangeAlgEquiv_comp_baseChangePoint :
    (Algebra.TensorProduct.lTensor B' (baseChangeAlgEquiv A B C A' B' C').toAlgHom).comp
      (baseChangePoint A B C A' B' C') = universalPoint A' B' C' := by
  simp [baseChangeAlgEquiv, AlgEquiv.toAlgHom_ofAlgHom, lTensor_baseChangeLift_comp_baseChangePoint]

/-- Compatibility of `WeilRestriction.baseChangeAlgEquiv` with the universal properties.
For `g : WeilRestriction A' B' C' →ₐ[A'] T`, let `g₀ : WeilRestriction A B C →ₐ[A] T` be the
composite of `Algebra.TensorProduct.includeRight`, `baseChangeAlgEquiv` and `g`. Then the point
`homEquiv A B C T g₀ : C →ₐ[B] B ⊗[A] T` is the composite of `algebraMap C C'`, the point
`homEquiv A' B' C' T g : C' →ₐ[B'] B' ⊗[A'] T` and the isomorphism
`Algebra.IsPushout.cancelBaseChangeAlg A B A' B' T : B' ⊗[A'] T ≃ₐ[B] B ⊗[A] T`. Here `T` is an
`A'`-algebra with a compatible `A`-algebra structure. -/
theorem homEquiv_comp_baseChangeAlgEquiv (g : WeilRestriction A' B' C' →ₐ[A'] T) :
    homEquiv A B C T (((g.comp (baseChangeAlgEquiv A B C A' B' C').toAlgHom).restrictScalars A).comp
        Algebra.TensorProduct.includeRight) =
      (IsPushout.cancelBaseChangeAlg A B A' B' T).toAlgHom.comp
        (((homEquiv A' B' C' T g).restrictScalars B).comp (IsScalarTower.toAlgHom B C C')) := by
  ext c
  refine (IsPushout.cancelBaseChangeAlg A B A' B' T).symm_apply_eq.1 ?_
  -- the universal point of `C'` is the image of `baseChangePoint` under `baseChangeAlgEquiv`
  rw [← lTensor_baseChangePoint_algebraMap (C' := C'), homEquiv_apply,
    ← lTensor_baseChangeAlgEquiv_comp_baseChangePoint (A := A) (B := B) (C := C)]
  simp [Algebra.TensorProduct.map_id_comp]

end BaseChange

section TensorHom

variable (A B D : Type*) [CommRing A] [CommRing B] [CommRing D] [Algebra A B] [Algebra A D]
  [Module.Finite A B] [Module.Projective A B]
  (T : Type*) [CommRing T] [Algebra A T]

/-- The Weil restriction along `B` of the scalar extension `B ⊗[A] D` represents the functor
sending an `A`-algebra `T` to the set `D →ₐ[A] T ⊗[A] B`. Geometrically, `Spec` of it is the
scheme of morphisms from `Spec B` to `Spec D` over `Spec A`: its `T`-points are the morphisms
`Spec (T ⊗[A] B) → Spec D` over `Spec A`. It is natural in `T`, see
`WeilRestriction.tensorHomEquiv_comp`. -/
def tensorHomEquiv : (WeilRestriction A B (B ⊗[A] D) →ₐ[A] T) ≃ (D →ₐ[A] T ⊗[A] B) :=
  (homEquiv A B (B ⊗[A] D) T).trans <| (AlgHom.liftEquiv A B D (B ⊗[A] T)).symm.trans <|
    AlgEquiv.arrowCongr AlgEquiv.refl (Algebra.TensorProduct.comm A B T)

variable {A B D T}

/-- `WeilRestriction.tensorHomEquiv` sends `g` to the point `D → T ⊗[A] B` obtained by evaluating
the point `homEquiv A B (B ⊗[A] D) T g` of `B ⊗[A] D` on `1 ⊗ d`. -/
theorem tensorHomEquiv_apply (g : WeilRestriction A B (B ⊗[A] D) →ₐ[A] T) (d : D) :
    tensorHomEquiv A B D T g d =
      Algebra.TensorProduct.comm A B T (homEquiv A B (B ⊗[A] D) T g (1 ⊗ₜ d)) := (rfl)

/-- Naturality of `WeilRestriction.tensorHomEquiv` in the `A`-algebra `T`: post-composing with
`k : T →ₐ[A] T'` corresponds to post-composing with `k ⊗ B`. -/
theorem tensorHomEquiv_comp {T' : Type*} [CommRing T'] [Algebra A T']
    (g : WeilRestriction A B (B ⊗[A] D) →ₐ[A] T) (k : T →ₐ[A] T') :
    tensorHomEquiv A B D T' (k.comp g) =
      (Algebra.TensorProduct.map k (AlgHom.id A B)).comp (tensorHomEquiv A B D T g) := by
  ext d
  simp only [tensorHomEquiv_apply, homEquiv_comp, AlgHom.comp_apply]
  exact Algebra.TensorProduct.comm_comp_map_apply (AlgHom.id A B) k _

end TensorHom

section UniversalCoefficients

variable {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]
  [Algebra A B] [Algebra B C] [Module.Finite A B] [Module.Projective A B]

/-- The coefficient of the universal point at `c`, extracted by the linear functional `φ`
on the coefficient algebra `B`. -/
def universalCoefficient (φ : Module.Dual A B) (c : C) : WeilRestriction A B C :=
  LinearMap.tensorComponent φ
    (TensorProduct.comm A B (WeilRestriction A B C) (universalPoint A B C c))

/-- A universal coefficient is contraction of the universal point against its functional. -/
theorem universalCoefficient_def (φ : Module.Dual A B) (c : C) :
    universalCoefficient φ c = LinearMap.tensorComponent φ
      (TensorProduct.comm A B (WeilRestriction A B C) (universalPoint A B C c)) := (rfl)

/-- The zero functional extracts the zero coefficient. -/
@[simp]
theorem universalCoefficient_zero_left (c : C) :
    universalCoefficient (0 : Module.Dual A B) c = 0 := by
  simp [universalCoefficient_def]

/-- Universal coefficients are additive in the functional. -/
@[simp]
theorem universalCoefficient_add_left (φ ψ : Module.Dual A B) (c : C) :
    universalCoefficient (φ + ψ) c = universalCoefficient φ c + universalCoefficient ψ c := by
  simp [universalCoefficient_def]

/-- Universal coefficients respect scalar multiplication of the functional. -/
@[simp]
theorem universalCoefficient_smul_left (a : A) (φ : Module.Dual A B) (c : C) :
    universalCoefficient (a • φ) c = a • universalCoefficient φ c := by
  simp [universalCoefficient_def]

/-- Every coefficient of zero is zero. -/
@[simp]
theorem universalCoefficient_zero_right (φ : Module.Dual A B) :
    universalCoefficient (C := C) φ 0 = 0 := by
  simp [universalCoefficient_def]

/-- Universal coefficients are additive in the element of the source algebra. -/
@[simp]
theorem universalCoefficient_add_right (φ : Module.Dual A B) (c d : C) :
    universalCoefficient φ (c + d) = universalCoefficient φ c + universalCoefficient φ d := by
  simp [universalCoefficient_def]

/-- Scaling the source by a scalar from `A` scales its universal coefficients. The scalar is
mapped through `B`, so no choice of an `A`-algebra structure on `C` is required. -/
@[simp]
theorem universalCoefficient_smul_right (a : A) (φ : Module.Dual A B) (c : C) :
    universalCoefficient φ (algebraMap A B a • c) = a • universalCoefficient φ c := by
  simp [universalCoefficient_def, IsScalarTower.algebraMap_smul B]

/-- Evaluating a universal coefficient is the same as extracting the corresponding coefficient
of the classified point. -/
theorem map_universalCoefficient {T : Type*} [CommRing T] [Algebra A T]
    (g : WeilRestriction A B C →ₐ[A] T) (φ : Module.Dual A B) (c : C) :
    g (universalCoefficient φ c) = LinearMap.tensorComponent φ
      (TensorProduct.comm A B T (homEquiv A B C T g c)) := by
  simp only [universalCoefficient_def, homEquiv_apply, AlgHom.comp_apply]
  -- The algebra tensor map is `B`-linear, whereas contraction uses `A`-linear tensor maps.
  -- Pure tensors avoid identifying these differently bundled maps by definitional equality.
  induction universalPoint A B C c using TensorProduct.inductionOn with
  | tmul b w => simp
  | add z w hz hw => simp only [map_add, hz, hw]

/-- The coefficients of the universal point generate the Weil restriction as an `A`-algebra.
All linear functionals may be used, so no basis or projective splitting is part of the statement. -/
theorem adjoin_range_universalCoefficient :
    Algebra.adjoin A (Set.range fun p : Module.Dual A B × C ↦
      universalCoefficient p.1 p.2) = ⊤ := by
  let S := Algebra.adjoin A (Set.range fun p : Module.Dual A B × C ↦
    universalCoefficient p.1 p.2)
  suffices (AlgHom.id A (WeilRestriction A B C)).range ≤ S by simpa using this
  apply (range_le_iff_range_homEquiv_le).2
  rintro _ ⟨c, rfl⟩
  let K := coords A B
  have hc (i : Fin K.n) : universalCoefficient (K.φ i) c ∈ S :=
    Algebra.subset_adjoin ⟨(K.φ i, c), rfl⟩
  refine ⟨∑ i, K.b i ⊗ₜ[A] (⟨universalCoefficient (K.φ i) c, hc i⟩ : S), ?_⟩
  simpa [homEquiv_apply, universalCoefficient_def, ← K.coord_eq_tensorComponent] using
    K.sum_tmul_coord (universalPoint A B C c)

end UniversalCoefficients

end WeilRestriction

end TauCeti.Algebra

namespace Module.Basis

open TauCeti.Algebra.WeilRestriction

variable {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]
  [Algebra A B] [Algebra B C] [Module.Finite A B] [Module.Projective A B]

/-- The universal point is recovered from its coefficients against a basis `b` of `B`: its value
at `c` is `∑ᵢ bᵢ ⊗ cᵢ`, where `cᵢ` is the universal coefficient of `c` extracted by the `i`-th
coordinate functional of `b`. -/
theorem sum_tmul_universalCoefficient {ι : Type*} [Fintype ι] (b : Module.Basis ι A B) (c : C) :
    ∑ i, b i ⊗ₜ[A] universalCoefficient (b.coord i) c = universalPoint A B C c := by
  -- contracting the second factor of the commuted point against the dual basis recovers it
  have h := LinearMap.sum_tensorComponent_tmul (M := TauCeti.Algebra.WeilRestriction A B C) b
    b.coord (fun x ↦ by simp) (TensorProduct.comm A B _ (universalPoint A B C c))
  apply_fun TensorProduct.comm A _ B at h
  simpa [universalCoefficient_def] using h

end Module.Basis

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Node.Conductor
public import Mathlib.Algebra.Category.Ring.Constructions
public import Mathlib.RingTheory.RingHom.Flat
import TauCeti.Algebra.Algebra.Hom
import TauCeti.RingTheory.Flat.Ideal
import TauCeti.RingTheory.RingHom.Quotient

/-!
# The two branches of a split node

For an algebra over the split node, a property of its structure map which is stable under base
change passes to its branches, over the affine line, and to their intersection, over the base. For
instance, for an algebra étale over the node, the branches are étale over the affine line and their
intersection is étale over the base.

The inverse image of the origin under the branch inclusion is the spectrum of `R × R`.
Algebraically, `branchValues` is the pushout of `branchMap` along `origin`. The proof uses
the existing conductor calculation, so it retains the full scheme structure over arbitrary
commutative rings, including nonreduced bases.

The branch algebra is the normalization when the base is an integrally closed domain, as
proved in `TauCeti.RingTheory.Node.Normalization`; no such assertion is made for arbitrary bases.

## Main declarations

* `TauCeti.NodeAlgebra.isPushout_branchValues`: the inverse image of the origin in the two branches.
* `RingHom.IsStableUnderBaseChange.aeval_quotient_span_coord` and
  `RingHom.IsStableUnderBaseChange.algebraMap_quotient_span_coord_sup`: the branches of an algebra
  over the node, and their intersection, inherit every property of its structure map which is stable
  under base change.
* `TauCeti.NodeAlgebra.span_algebraMap_coord_inf_span_algebraMap_coord`: in a flat, possibly
  noncommutative algebra over the node, the left ideals of the two branches intersect in zero;
  `RingHom.Flat.span_map_coord_inf_span_map_coord` is the form for flat ring homomorphisms.

## References

* The Stacks Project, Section 53.19, *Nodal curves*, Tag 0C46.
-/

public section

noncomputable section

open Polynomial CategoryTheory Limits

namespace TauCeti.NodeAlgebra

variable (R : Type*) [CommRing R]

/-- The origin of the split node, viewed as an `R`-valued point. -/
def origin : NodeAlgebra R 0 →ₐ[R] R := lift 0 0 0 (by simp)

/-- Both branch coordinates vanish at the split origin. -/
@[simp]
theorem origin_coord (i : Fin 2) : origin R (coord (0 : R) i) = 0 := by
  fin_cases i <;> simp [origin]

/-- Restriction to both branch origins repeats the value at the node origin. -/
theorem branchValues_comp_branchMap :
    (branchValues R).comp (branchMap R) =
      (Algebra.ofId R (R × R)).comp (origin R) := by
  ext <;> simp

/-- The split origin has precisely the Jacobian ideal as its defining ideal. -/
theorem ker_origin : RingHom.ker (origin R).toRingHom = jacobianIdeal (0 : R) := by
  rw [← comap_branchConductor_eq_jacobianIdeal, branchConductor_eq_ker_branchValues]
  ext z
  have hz := AlgHom.congr_fun (branchValues_comp_branchMap R) z
  simp only [AlgHom.comp_apply, Algebra.ofId_apply] at hz
  simp [Ideal.mem_comap, RingHom.mem_ker, hz]

variable [IsDomain R] in
/-- The ideal of the origin of the split node over a domain is prime. -/
instance isPrime_ker_origin : (RingHom.ker (origin R).toRingHom).IsPrime :=
  RingHom.ker_isPrime _

variable (k : Type*) [Field k] in
/-- The ideal of the origin of the split node over a field is maximal. -/
instance isMaximal_ker_origin : (RingHom.ker (origin k).toRingHom).IsMaximal :=
  AlgHom.ker_isMaximal (origin k)

/-- Pulling the branch algebra back to the origin gives the two independent branch values. -/
theorem isPushout_branchValues :
    IsPushout (CommRingCat.ofHom (branchMap R).toRingHom)
      (CommRingCat.ofHom (origin R).toRingHom)
      (CommRingCat.ofHom (branchValues R).toRingHom)
      (CommRingCat.ofHom (algebraMap R (R × R))) := by
  have comm : CommRingCat.ofHom (branchMap R).toRingHom ≫
        CommRingCat.ofHom (branchValues R).toRingHom =
      CommRingCat.ofHom (origin R).toRingHom ≫
        CommRingCat.ofHom (algebraMap R (R × R)) := by
    exact congrArg (fun f : NodeAlgebra R 0 →ₐ[R] R × R ↦
      CommRingCat.ofHom f.toRingHom) (branchValues_comp_branchMap R)
  let desc (s : PushoutCocone (CommRingCat.ofHom (branchMap R).toRingHom)
      (CommRingCat.ofHom (origin R).toRingHom)) : CommRingCat.of (R × R) ⟶ s.pt :=
    CommRingCat.ofHom ((branchValues R).toRingHom.liftOfSurjective
      (branchValues_surjective R) ⟨s.inl.hom, by
        -- Specify the projection here: rewriting the AlgHom coercion would also change
        -- the dependent carrier of the pushout cocone.
        rw [show RingHom.ker (branchValues R).toRingHom = branchConductor R from
          (branchConductor_eq_ker_branchValues R).symm, ← map_jacobianIdeal_eq_branchConductor,
          Ideal.map_le_iff_le_comap]
        intro z hz
        have hzero : origin R z = 0 := RingHom.mem_ker.mp ((ker_origin R).symm ▸ hz)
        exact RingHom.mem_ker.mpr
          ((ConcreteCategory.congr_hom s.condition z).trans (by simp [hzero]))⟩)
  have fac (s) : CommRingCat.ofHom (branchValues R).toRingHom ≫ desc s = s.inl := by
    ext p
    exact RingHom.liftOfSurjective_comp_apply _ _ _ p
  refine ⟨⟨comm⟩, ⟨PushoutCocone.IsColimit.mk comm desc fac ?_ ?_⟩⟩
  · intro s
    ext r
    have h := ConcreteCategory.congr_hom (fac s) (branchMap R (algebraMap R _ r))
    have hs := ConcreteCategory.congr_hom s.condition (algebraMap R _ r)
    simpa using h.trans hs
  · intro s m hm _
    ext r
    obtain ⟨p, rfl⟩ := branchValues_surjective R r
    exact (ConcreteCategory.congr_hom hm p).trans
      (ConcreteCategory.congr_hom (fac s) p).symm

/-- In a flat, possibly noncommutative algebra over the split node, the left ideals generated by the
images of the two coordinates intersect in zero. -/
theorem span_algebraMap_coord_inf_span_algebraMap_coord {B : Type*} [Ring B]
    [Algebra (NodeAlgebra R 0) B] [Module.Flat (NodeAlgebra R 0) B] (i : Fin 2) :
    Ideal.span {algebraMap (NodeAlgebra R 0) B (coord 0 i)} ⊓
      Ideal.span {algebraMap (NodeAlgebra R 0) B (coord 0 (1 - i))} = ⊥ := by
  have h := Module.Flat.span_algebraMap_inf_span_algebraMap (A := B) (d := 0)
    ((span_coord_inf_span_coord R i).trans Ideal.span_singleton_zero.symm)
  rwa [map_zero, Ideal.span_singleton_zero] at h

end TauCeti.NodeAlgebra

/-! ### The branches of an algebra over the node -/

namespace RingHom

open TauCeti TauCeti.NodeAlgebra

/-- Let `ψ` be a flat homomorphism from the split node to a commutative ring. The ideals generated
by the images of the two coordinates intersect in zero. -/
theorem Flat.span_map_coord_inf_span_map_coord {R B : Type*} [CommRing R] [CommRing B]
    {ψ : NodeAlgebra R 0 →+* B} (hψ : ψ.Flat) (i : Fin 2) :
    Ideal.span {ψ (coord 0 i)} ⊓ Ideal.span {ψ (coord 0 (1 - i))} = ⊥ := by
  algebraize [ψ]
  have h := span_algebraMap_coord_inf_span_algebraMap_coord R (B := B) i
  rwa [algebraMap_toAlgebra] at h

universe u

variable {R B : Type u} [CommRing R] [CommRing B] [Algebra R B] {ψ : NodeAlgebra R 0 →ₐ[R] B}
  {P : ∀ {A B : Type u} [CommRing A] [CommRing B], (A →+* B) → Prop}

/-- Let `P` be a property of ring homomorphisms stable under base change, and let the structure map
of an algebra `B` over the split node `R[u, v] ⧸ (uv)` satisfy `P`. Then so do the maps
`R[X] → B ⧸ (u)`, `X ↦ v`, and `R[X] → B ⧸ (v)`, `X ↦ u`. -/
theorem IsStableUnderBaseChange.aeval_quotient_span_coord (hP : IsStableUnderBaseChange P)
    (hψ : P ψ.toRingHom) (i : Fin 2) :
    P (aeval (Ideal.Quotient.mk (Ideal.span {ψ (coord 0 i)}) (ψ (coord 0 (1 - i)))) :
      R[X] →ₐ[R] B ⧸ Ideal.span {ψ (coord 0 i)}).toRingHom := by
  refine hP.of_comp_eq hψ (φ := (branchRestriction R i : NodeAlgebra R 0 →+* R[X])) ?_ ?_ ?_
  · simpa only [coe_coe] using branchRestriction_surjective R i
  · rw [ker_branchRestriction, Ideal.map_span, Set.image_singleton, AlgHom.toRingHom_eq_coe,
      coe_coe]
  · have h := aeval_comp_branchRestriction (i := i)
      (φ := (Ideal.Quotient.mkₐ R (Ideal.span {ψ (coord 0 i)})).comp ψ) (by simp)
    ext x
    simpa only [comp_apply, AlgHom.toRingHom_eq_coe, coe_coe, AlgHom.comp_apply,
      Ideal.Quotient.mkₐ_eq_mk] using AlgHom.congr_fun h x

/-- Let `P` be a property of ring homomorphisms stable under base change, and let the structure map
of an algebra `B` over the split node `R[u, v] ⧸ (uv)` satisfy `P`. Then so does
`R → B ⧸ (u, v)`. -/
theorem IsStableUnderBaseChange.algebraMap_quotient_span_coord_sup
    (hP : IsStableUnderBaseChange P) (hψ : P ψ.toRingHom) (i : Fin 2) :
    P (algebraMap R (B ⧸ Ideal.span {ψ (coord 0 i)} ⊔ Ideal.span {ψ (coord 0 (1 - i))})) := by
  have hI : Ideal.span {ψ (coord 0 i)} ⊔ Ideal.span {ψ (coord 0 (1 - i))} =
      (ker (origin R).toRingHom).map ψ.toRingHom := by
    rw [ker_origin, jacobianIdeal_def, Ideal.map_span, Set.image_pair, Ideal.span_insert,
      AlgHom.toRingHom_eq_coe, coe_coe]
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    exacts [by rw [sub_zero], by rw [sub_self, sup_comm]]
  refine hP.of_comp_eq hψ (φ := (origin R).toRingHom) ?_ hI ?_
  · simpa only [AlgHom.toRingHom_eq_coe, coe_coe] using (origin R).augmentation_surjective
  have h (j : Fin 2) : (Algebra.ofId R _).comp (origin R) (coord 0 j) = (Ideal.Quotient.mkₐ R
      (Ideal.span {ψ (coord 0 i)} ⊔ Ideal.span {ψ (coord 0 (1 - i))})).comp ψ (coord 0 j) := by
    rw [AlgHom.comp_apply, origin_coord, map_zero, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk,
      eq_comm, Ideal.Quotient.eq_zero_iff_mem, hI, ker_origin]
    simpa only [AlgHom.toRingHom_eq_coe, coe_coe] using
      Ideal.mem_map_of_mem ψ.toRingHom (coord_mem_jacobianIdeal 0 j)
  ext x
  simpa only [comp_apply, AlgHom.toRingHom_eq_coe, coe_coe, AlgHom.comp_apply, Algebra.ofId_apply,
    Ideal.Quotient.mkₐ_eq_mk] using AlgHom.congr_fun (hom_ext 0 (h 0) (h 1)) x

end RingHom

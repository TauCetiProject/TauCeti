/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Idempotents.Corner.Local
public import TauCeti.RingTheory.Idempotents.Primitive.Decomposition
public import TauCeti.RingTheory.Jacobson.Semiperfect
public import TauCeti.RingTheory.Idempotents.Projective
public import TauCeti.Algebra.Module.Projective.Local
public import TauCeti.RingTheory.Idempotents.Conjugate
public import TauCeti.Algebra.Group.Idempotent

import TauCeti.RingTheory.Idempotents.Lifting.Jacobson
import TauCeti.RingTheory.Idempotents.Product

/-!
# Semiperfect rings and local idempotents

A ring `A` is semiperfect when its radical quotient `A ⧸ J(A)` is semisimple and idempotents lift
modulo `J(A)` (`TauCeti.IsSemiperfectRing`). This file proves Lam's characterization (23.6): `A` is
semiperfect exactly when `1` is a sum of pairwise orthogonal idempotents whose corners `eᵢAeᵢ` are
local rings; equivalently, `A` is a finite direct sum of left ideals `Aeᵢ` with local endomorphism
rings.

**Only if.** The proof lifts idempotents one at a time, as the definition of semiperfectness
allows, and does not need to lift a whole orthogonal family.

* Write `1 = ē₁ + ⋯ + ēₙ` in `A ⧸ J(A)` with orthogonal primitive idempotents, and lift each `ēᵢ`
  to an idempotent `eᵢ`. The corner `eᵢAeᵢ` is local
  (`IsIdempotentElem.isLocalRing_corner_of_isPrimitiveIdempotent_mk`).
* The lifts need not be orthogonal, but the sum map `⨁ Aeᵢ ⟶ A` is an isomorphism. It is onto, as
  its image contains `∑ eᵢ`, which is `1` modulo the radical and so a unit. Its kernel `K` is a
  finitely generated direct summand, as `A` is projective, and every element of `K` has components
  in the radical, so `K = J(A) K` and `K = 0` by Nakayama's lemma
  (`Submodule.FG.eq_bot_of_le_jacobson_smul`).
* The idempotents of the decomposition `A = ⨁ Aeᵢ` are orthogonal, and generate the same left
  ideals, so their images modulo the radical are again primitive and their corners local.

**If.** Each `Aeᵢ` is projective with local endomorphism ring, so it has a unique maximal
submodule, its radical `J(A) eᵢ` (`Module.Projective.isCoatom_jacobson_of_isLocalRing_end`), and
the left ideal of `ēᵢ` in `A ⧸ J(A)` is simple. Hence `A ⧸ J(A)` is semisimple. An idempotent `x`
of `A ⧸ J(A)` is conjugate by a unit to a partial sum of the `ēᵢ`
(`CompleteOrthogonalIdempotents.exists_units_mul_mul_eq_sum`), and that unit lifts to a unit of `A`
(`TauCeti.Ring.isLocalHom_mk_jacobson`), which conjugates the corresponding partial sum of the `eᵢ`
to an idempotent lifting `x`. The same argument shows that every idempotent of `A` itself is
conjugate to a partial sum of the `eᵢ`, since idempotents congruent modulo the radical are
conjugate.

**Examples.** In a local ring, `1` alone is such a decomposition. In a finite product of
semiperfect rings, the decompositions of the factors, extended by zero, together decompose `1`
(`CompleteOrthogonalIdempotents.sigma_single`), and the corners stay local
(`IsIdempotentElem.isLocalRing_corner_pi_single`); so the product is semiperfect.

## Main results

* `TauCeti.IsSemiperfectRing.exists_completeOrthogonalIdempotents_isLocalRing_corner`: **in a
  semiperfect ring, `1` is a sum of orthogonal idempotents with local corners.**
* `IsIdempotentElem.isSimpleModule_span_singleton_mk_jacobson`: a local idempotent generates a
  simple left ideal modulo the radical.
* `CompleteOrthogonalIdempotents.isSemisimpleRing_quotient_jacobson`: if `1` is a sum of
  orthogonal idempotents with local corners, the radical quotient is semisimple.
* `TauCeti.IsSemiperfectRing.of_isLocalRing_corner`: **such a ring is semiperfect.**
* `TauCeti.IsSemiperfectRing.of_linearEquiv_pi`: so is a ring that is a finite product of modules
  with local endomorphism rings, as a left module over itself.
* `CompleteOrthogonalIdempotents.exists_units_mul_mul_eq_sum_of_isLocalRing_corner`: if `1` is a sum
  of orthogonal idempotents with local corners, every idempotent is conjugate to a partial sum.
* `TauCeti.isSemiperfectRing_iff_exists_completeOrthogonalIdempotents_isLocalRing_corner`: Lam's
  characterization.
* `TauCeti.IsSemiperfectRing.of_isLocalRing`: a local ring is semiperfect.
* `TauCeti.IsSemiperfectRing.pi`: a finite product of semiperfect rings is semiperfect.

## References

* T. Y. Lam, *A First Course in Noncommutative Rings*, 2nd ed., GTM 131, Springer (2001),
  (21.18) and Theorem (23.6). The proof of the "only if" direction here replaces the lifting of
  orthogonal families by Nakayama's lemma.
-/

public section

namespace TauCeti

open scoped DirectSum

universe u

variable {A : Type u} [Ring A]

/-- **In a semiperfect ring, `1` is a sum of orthogonal idempotents with local corners.**
Primitive idempotents of the semisimple radical quotient are lifted one at a time; the lifts need
not be orthogonal, but the left ideals they generate decompose the ring by Nakayama's lemma, and
the idempotents of that decomposition are orthogonal with local corners. -/
theorem IsSemiperfectRing.exists_completeOrthogonalIdempotents_isLocalRing_corner
    [IsSemiperfectRing A] :
    ∃ (n : ℕ) (f : Fin n → A) (hf : CompleteOrthogonalIdempotents f),
      ∀ i, IsLocalRing (hf.idem i).Corner := by
  classical
  let π := Ideal.Quotient.mk (Ring.jacobson A)
  -- Primitive idempotents of the radical quotient, lifted one at a time.
  obtain ⟨n, ē, hē, hprim⟩ :=
    exists_completeOrthogonalIdempotents_isPrimitiveIdempotent (A := A ⧸ Ring.jacobson A)
  choose e he hπe using fun i ↦ IsSemiperfectRing.exists_isIdempotentElem_eq (ē i) (hē.idem i)
  let L : Fin n → Ideal A := fun i ↦ Ideal.span {e i}
  let F := DirectSum.coeLinearMap L
  -- `F` is onto: its image contains `∑ eᵢ`, a unit since it is `1` modulo the radical.
  have hsurj : Function.Surjective F := by
    rw [← LinearMap.range_eq_top, DirectSum.range_coeLinearMap]
    have hmem : ∑ i, e i ∈ ⨆ i, L i :=
      Submodule.sum_mem _ fun i _ ↦ Submodule.mem_iSup_of_mem i (Ideal.mem_span_singleton_self _)
    have hunit : IsUnit (∑ i, e i) :=
      isUnit_of_map_unit π _ (by simp [π, map_sum, hπe, hē.complete])
    exact Ideal.eq_top_of_isUnit_mem _ hmem hunit
  -- The components of an element of the kernel lie in the radical.
  have hcomp (x : ⨁ i, L i) (hx : F x = 0) (j : Fin n) : ((x j : L j) : A) ∈ Ring.jacobson A := by
    have hx' : ∑ i, ((x i : L i) : A) = 0 := by
      rw [← hx]
      conv_rhs => rw [← DirectSum.sum_univ_of x]
      simp [F, map_sum]
    have hfix (i : Fin n) : π (x i : A) = π (x i : A) * ē i := by
      obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp (x i).property
      rw [← ha, map_mul]
      simp only [π, hπe, mul_assoc, (hē.idem i).eq]
    have h := congrArg (fun y ↦ π y * ē j) hx'
    simp only [map_sum, Finset.sum_mul, map_zero, zero_mul] at h
    rw [Finset.sum_eq_single j (fun i _ hij ↦ by rw [hfix i, mul_assoc, hē.ortho hij, mul_zero])
      (by simp), ← hfix j] at h
    exact Ideal.Quotient.eq_zero_iff_mem.mp h
  -- Nakayama: the kernel `K` of `F` is a finitely generated direct summand with `K = J K`.
  obtain ⟨s, hs⟩ := Module.projective_lifting_property F LinearMap.id hsurj
  let p := LinearMap.id - s ∘ₗ F
  have hFp (y : ⨁ i, L i) : F (p y) = 0 := by
    simp [p, ← LinearMap.comp_apply F s, hs]
  have hpK {x : ⨁ i, L i} (hx : F x = 0) : p x = x := by simp [p, hx]
  have hK : LinearMap.ker F = LinearMap.range p :=
    le_antisymm (fun x hx ↦ ⟨x, hpK hx⟩) (by rintro _ ⟨y, rfl⟩; exact hFp y)
  have hker : LinearMap.ker F = ⊥ := by
    have : ∀ i, Module.Finite A (L i) := fun i ↦
      Module.Finite.iff_fg.mpr (Submodule.fg_span_singleton (e i))
    have : Module.Finite A (⨁ i, L i) :=
      Module.Finite.equiv (DirectSum.linearEquivFunOnFintype A (Fin n) fun i ↦ L i).symm
    refine Submodule.FG.eq_bot_of_le_jacobson_smul ?_ fun x hx ↦ ?_
    · rw [hK, LinearMap.range_eq_map]
      exact (Module.Finite.fg_top).map p
    · have hxJ : x ∈ Ring.jacobson A • (⊤ : Submodule A (⨁ i, L i)) := by
        rw [← DirectSum.sum_univ_of x]
        refine Submodule.sum_mem _ fun i _ ↦ ?_
        obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp (x i).property
        have hxi : DirectSum.of (fun i ↦ L i) i (x i) =
            ((x i : L i) : A) • DirectSum.lof A (Fin n) (fun i ↦ L i) i
              ⟨e i, Ideal.mem_span_singleton_self _⟩ := by
          rw [← map_smul, DirectSum.lof_eq_of]
          congr 1
          exact Subtype.ext (by simp [← ha, mul_assoc, (he i).eq])
        rw [hxi]
        exact Submodule.smul_mem_smul (hcomp x hx i) Submodule.mem_top
      rw [← hpK hx, hK, LinearMap.range_eq_map, ← Submodule.map_smul'']
      exact Submodule.mem_map_of_mem hxJ
  have hint : DirectSum.IsInternal L := ⟨LinearMap.ker_eq_bot.mp hker, hsurj⟩
  -- The idempotents of the decomposition `A = ⨁ Aeᵢ`.
  let := hint.chooseDecomposition
  have hf := DirectSum.completeOrthogonalIdempotents_idempotent L
  refine ⟨n, DirectSum.idempotent L, hf, fun i ↦ ?_⟩
  -- Its image modulo the radical generates `(A ⧸ J) ēᵢ`, so it is primitive.
  have hspan : (Ideal.span {π (DirectSum.idempotent L i)} : Ideal (A ⧸ Ring.jacobson A)) =
      Ideal.span {ē i} := by
    have hmap (x : A) : Ideal.map π (Ideal.span {x}) = Ideal.span {π x} := by
      rw [Ideal.map_span, Set.image_singleton]
    rw [← hmap, DirectSum.span_singleton_idempotent, hmap]
    exact congrArg (fun y ↦ Ideal.span {y}) (hπe i)
  refine (hf.idem i).isLocalRing_corner_of_isPrimitiveIdempotent_mk
    ((isPrimitiveIdempotent_iff_isIndecomposableModule ((hf.idem i).map π)).2 ?_)
  rw [hspan]
  exact (hprim i).isIndecomposableModule

section Converse

/-- **A local idempotent is simple modulo the radical**: if the corner `eAe` is local, the left
ideal of `ē` in `A ⧸ J(A)` is simple. The left ideal `Ae` is projective with local endomorphism
ring, so its radical is its unique maximal submodule
(`Module.Projective.isCoatom_jacobson_of_isLocalRing_end`); that radical is `Ae ∩ J(A)`, the
kernel of `Ae ⟶ A ⧸ J(A)`. -/
theorem _root_.IsIdempotentElem.isSimpleModule_span_singleton_mk_jacobson {e : A}
    (he : IsIdempotentElem e) [IsLocalRing he.Corner] :
    IsSimpleModule (A ⧸ Ring.jacobson A)
      (Ideal.span {Ideal.Quotient.mk (Ring.jacobson A) e} : Ideal (A ⧸ Ring.jacobson A)) := by
  set J := Ring.jacobson A
  set L : Ideal A := Ideal.span {e}
  have := he.isLocalRing_end_of_isLocalRing_corner
  have := he.projective_span_singleton
  have : Module.Finite A L := Module.Finite.iff_fg.mpr (Submodule.fg_span_singleton _)
  have hne : e ≠ 0 := fun h ↦ one_ne_zero (α := he.Corner) (Subtype.ext (by simp [h]))
  have : Nontrivial L :=
    ⟨⟨spanSingletonGenerator e, 0, fun h ↦ hne (by simpa using congrArg Subtype.val h)⟩⟩
  -- The kernel of `Ae ⟶ A ⧸ J` is the radical of `Ae`, a maximal submodule.
  have hker : LinearMap.ker (J.mkQ ∘ₗ L.subtype) = Module.jacobson A L := by
    rw [LinearMap.ker_comp, Submodule.ker_mkQ]
    refine le_antisymm (fun x hx ↦ ?_) ?_
    · have : x = (x : A) • spanSingletonGenerator e := (smul_spanSingletonGenerator he x).symm
      rw [this]
      exact Ring.jacobson_smul_top_le A L
        (Submodule.smul_mem_smul (Submodule.mem_comap.mp hx) Submodule.mem_top)
    · exact Submodule.map_le_iff_le_comap.mp (Module.map_jacobson_le L.subtype)
  have : IsSimpleModule A (L ⧸ LinearMap.ker (J.mkQ ∘ₗ L.subtype)) :=
    isSimpleModule_iff_isCoatom.mpr (hker ▸ Module.Projective.isCoatom_jacobson_of_isLocalRing_end)
  have hrange : LinearMap.range (J.mkQ ∘ₗ L.subtype) = Submodule.map J.mkQ L := by
    rw [LinearMap.range_comp, Submodule.range_subtype]
  have hM : IsSimpleModule A (Submodule.map J.mkQ L) :=
    IsSimpleModule.congr ((J.mkQ ∘ₗ L.subtype).quotKerEquivRange.trans
      (LinearEquiv.ofEq _ _ hrange)).symm
  -- The image of `Ae` is the left ideal of `ē`, and its `A`-submodules are its left ideals.
  have hsmul (a : A) (z : A ⧸ J) : a • z = Ideal.Quotient.mk J a * z := by
    induction z using Submodule.Quotient.induction_on
    rfl
  have hmem (z : A ⧸ J) :
      z ∈ Submodule.map J.mkQ L ↔ z ∈ (Ideal.span {Ideal.Quotient.mk J e} : Ideal (A ⧸ J)) := by
    rw [← Set.image_singleton, ← Ideal.map_span,
      Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective, Submodule.mem_map]
    rfl
  have : RingHomSurjective (Ideal.Quotient.mk J) := ⟨Ideal.Quotient.mk_surjective⟩
  let l : Submodule.map J.mkQ L →ₛₗ[Ideal.Quotient.mk J]
      (Ideal.span {Ideal.Quotient.mk J e} : Ideal (A ⧸ J)) :=
    { toFun z := ⟨z, (hmem z).1 z.property⟩
      map_add' _ _ := rfl
      map_smul' a z := Subtype.ext (hsmul a z) }
  have hl : Function.Bijective l :=
    ⟨fun z z' h ↦ by
      have := congrArg Subtype.val h
      exact Subtype.ext this,
      fun z ↦ ⟨⟨z, (hmem z).2 z.property⟩, rfl⟩⟩
  exact (LinearMap.isSimpleModule_iff_of_bijective l hl).1 hM

variable {ι : Type*} [Fintype ι] {e : ι → A}

/-- **The radical quotient is semisimple** when `1` is a sum of orthogonal idempotents with local
corners: it is the sum of the simple left ideals of the images `ēᵢ`
(`IsIdempotentElem.isSimpleModule_span_singleton_mk_jacobson`). -/
theorem _root_.CompleteOrthogonalIdempotents.isSemisimpleRing_quotient_jacobson
    (he : CompleteOrthogonalIdempotents e) (hloc : ∀ i, IsLocalRing (he.idem i).Corner) :
    IsSemisimpleRing (A ⧸ Ring.jacobson A) := by
  have hē := he.map (Ideal.Quotient.mk (Ring.jacobson A))
  have hsimple (i : ι) : IsSimpleModule (A ⧸ Ring.jacobson A)
      (Ideal.span {Ideal.Quotient.mk (Ring.jacobson A) (e i)} : Ideal (A ⧸ Ring.jacobson A)) :=
    have := hloc i
    (he.idem i).isSimpleModule_span_singleton_mk_jacobson
  refine isSemisimpleModule_of_isSemisimpleModule_submodule'
    (p := fun i ↦ (Ideal.span {Ideal.Quotient.mk (Ring.jacobson A) (e i)} : Ideal _))
    (fun i ↦ inferInstance) ?_
  -- The left ideals of the `ēᵢ` add up to the left ideal of `∑ ēᵢ = 1`.
  have hsum := hē.toOrthogonalIdempotents.span_singleton_sum_eq_sup Finset.univ
  simp only [Function.comp_apply] at hsum
  rw [← Finset.sup_univ_eq_iSup, ← hsum]
  simpa using congrArg (fun y ↦ (Ideal.span {y} : Ideal _)) hē.complete

/-- If `1` is a sum of orthogonal idempotents `eᵢ` with local corners, an idempotent `x` of the
radical quotient is the image of a conjugate of a partial sum of the `eᵢ`. Indeed `x` is conjugate
to a partial sum `∑ i ∈ t, ēᵢ` (`CompleteOrthogonalIdempotents.exists_units_mul_mul_eq_sum`), and
units lift modulo the radical (`TauCeti.Ring.isLocalHom_mk_jacobson`). -/
private theorem exists_units_mk_mul_mul_eq (he : CompleteOrthogonalIdempotents e)
    (hloc : ∀ i, IsLocalRing (he.idem i).Corner) {x : A ⧸ Ring.jacobson A}
    (hx : IsIdempotentElem x) :
    ∃ (t : Finset ι) (v : Aˣ), Ideal.Quotient.mk _ ((↑v⁻¹ : A) * (∑ i ∈ t, e i) * v) = x := by
  have hsimple (i : ι) := have := hloc i; (he.idem i).isSimpleModule_span_singleton_mk_jacobson
  obtain ⟨t, v, rfl⟩ :=
    (he.map (Ideal.Quotient.mk (Ring.jacobson A))).exists_units_mul_mul_eq_sum hsimple hx
  obtain ⟨w, rfl⟩ := IsLocalRing.surjective_units_map_of_local_ringHom
    (Ideal.Quotient.mk (Ring.jacobson A)) Ideal.Quotient.mk_surjective inferInstance v
  exact ⟨t, w, by simp⟩

/-- **A ring in which `1` is a sum of orthogonal idempotents with local corners is
semiperfect** (Lam (23.6), the "if" direction). The radical quotient is semisimple
(`CompleteOrthogonalIdempotents.isSemisimpleRing_quotient_jacobson`), and an idempotent of it lifts
to a conjugate of a partial sum of the given idempotents. -/
theorem IsSemiperfectRing.of_isLocalRing_corner (he : CompleteOrthogonalIdempotents e)
    (hloc : ∀ i, IsLocalRing (he.idem i).Corner) : IsSemiperfectRing A where
  isSemisimpleRing := he.isSemisimpleRing_quotient_jacobson hloc
  exists_isIdempotentElem_eq _ hx :=
    let ⟨_, w, hw⟩ := exists_units_mk_mul_mul_eq he hloc hx
    ⟨_, .mul_mul_of_mul_eq_one he.toOrthogonalIdempotents.isIdempotentElem_sum w.mul_inv, hw⟩

/-- **Idempotents are conjugate to partial sums of local idempotents**: if `1` is a sum of
orthogonal idempotents `eᵢ` with local corners, then every idempotent is conjugate to a partial sum
`∑ i ∈ t, eᵢ`. This holds modulo the radical, and idempotents that are congruent modulo the radical
are conjugate. -/
theorem _root_.CompleteOrthogonalIdempotents.exists_units_mul_mul_eq_sum_of_isLocalRing_corner
    (he : CompleteOrthogonalIdempotents e) (hloc : ∀ i, IsLocalRing (he.idem i).Corner) {x : A}
    (hx : IsIdempotentElem x) :
    ∃ (t : Finset ι) (v : Aˣ), (↑v⁻¹ : A) * (∑ i ∈ t, e i) * v = x := by
  obtain ⟨t, w, hw⟩ := exists_units_mk_mul_mul_eq he hloc (hx.map (Ideal.Quotient.mk _))
  have hs := he.toOrthogonalIdempotents.isIdempotentElem_sum (s := t)
  obtain ⟨u, -, -, hu⟩ := (IsIdempotentElem.mul_mul_of_mul_eq_one hs w.mul_inv)
    |>.exists_units_mul_mul_eq_of_map_eq_of_ker_le_jacobson Ideal.mk_ker.le hx hw
  exact ⟨t, w * u, by simpa [mul_assoc] using hu⟩

end Converse

/-- **A decomposition of the ring into modules with local endomorphism rings makes it
semiperfect.** If `A` is, as a left module over itself, isomorphic to a finite product of modules
with local endomorphism rings, then `A` is semiperfect. -/
theorem IsSemiperfectRing.of_linearEquiv_pi {n : ℕ} {P : Fin n → Type*}
    [∀ i, AddCommGroup (P i)] [∀ i, Module A (P i)] [∀ i, IsLocalRing (Module.End A (P i))]
    (φ : A ≃ₗ[A] ∀ i, P i) : IsSemiperfectRing A := by
  classical
  let e : Fin n → A := fun i ↦ φ.symm (Pi.single i (φ 1 i))
  -- Right multiplication by `eᵢ` is the projection onto the `i`-th factor.
  have hφ (x : A) (i : Fin n) : φ x i = x • φ 1 i := by
    simpa using congrFun (φ.map_smul x 1) i
  have hmul (x : A) (i : Fin n) : x * e i = φ.symm (Pi.single i (φ x i)) := by
    rw [hφ x i, ← smul_eq_mul, ← map_smul, Pi.single_smul]
  have hφe (i : Fin n) : φ (e i) = Pi.single i (φ 1 i) := φ.apply_symm_apply _
  have he : CompleteOrthogonalIdempotents e := by
    refine ⟨⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩, ?_⟩
    · rw [IsIdempotentElem, hmul, hφe, Pi.single_eq_same]
    · beta_reduce
      rw [hmul, hφe, Pi.single_eq_of_ne' hij, Pi.single_zero, map_zero]
    · rw [← map_sum, Finset.univ_sum_single, φ.symm_apply_apply]
  refine IsSemiperfectRing.of_isLocalRing_corner he fun i ↦ ?_
  -- The left ideal `Aeᵢ` is the `i`-th factor.
  let ψ : P i →ₗ[A] A := φ.symm.toLinearMap ∘ₗ LinearMap.single A P i
  have hψ : Function.Injective ψ := fun a b hab ↦ Pi.single_injective i (φ.symm.injective hab)
  have hrange : LinearMap.range ψ = (Ideal.span {e i} : Ideal A) := by
    ext x
    rw [LinearMap.mem_range, Ideal.mem_span_singleton']
    constructor
    · rintro ⟨y, rfl⟩
      refine ⟨ψ y, ?_⟩
      simp only [hmul, ψ, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, φ.apply_symm_apply,
        LinearMap.coe_single, Pi.single_eq_same]
    · rintro ⟨a, rfl⟩
      exact ⟨φ a i, by rw [hmul]; rfl⟩
  let iso : P i ≃ₗ[A] (Ideal.span {e i} : Ideal A) :=
    (LinearEquiv.ofInjective ψ hψ).trans (LinearEquiv.ofEq _ _ hrange)
  have : IsLocalRing (Module.End A (Ideal.span {e i} : Ideal A)) := iso.conjRingEquiv.isLocalRing
  exact (he.idem i).isLocalRing_corner_of_isLocalRing_end

/-- **Lam (23.6)**: a ring is semiperfect exactly when `1` is a sum of orthogonal idempotents with
local corners, that is, when the ring is a finite direct sum of left ideals with local
endomorphism rings. -/
theorem isSemiperfectRing_iff_exists_completeOrthogonalIdempotents_isLocalRing_corner :
    IsSemiperfectRing A ↔ ∃ (n : ℕ) (f : Fin n → A) (hf : CompleteOrthogonalIdempotents f),
      ∀ i, IsLocalRing (hf.idem i).Corner :=
  ⟨fun _ ↦ IsSemiperfectRing.exists_completeOrthogonalIdempotents_isLocalRing_corner,
    fun ⟨_, _, hf, hloc⟩ ↦ IsSemiperfectRing.of_isLocalRing_corner hf hloc⟩

/-- **A local ring is semiperfect.** -/
instance IsSemiperfectRing.of_isLocalRing [IsLocalRing A] : IsSemiperfectRing A :=
  have he : CompleteOrthogonalIdempotents fun _ : Unit ↦ (1 : A) :=
    CompleteOrthogonalIdempotents.unique_iff.2 rfl
  .of_isLocalRing_corner he fun _ ↦
    -- The corner of `1` is a nontrivial quotient of `A`, through the compression `x ↦ 1 * x * 1`.
    have := IsIdempotentElem.Corner.nontrivial (he.idem ()) one_ne_zero
    have hc : IsMulCentral (1 : A) := Set.mem_center_iff.1 (Set.one_mem_center)
    .of_surjective' ((he.idem ()).compressAlgHom ℤ hc).toRingHom
      ((he.idem ()).compressAlgHom_surjective ℤ hc)

/-- **A finite product of semiperfect rings is semiperfect.** -/
instance IsSemiperfectRing.pi {ι : Type*} [Finite ι] (L : ι → Type*) [∀ i, Ring (L i)]
    [∀ i, IsSemiperfectRing (L i)] : IsSemiperfectRing (∀ i, L i) := by
  classical
  have := Fintype.ofFinite ι
  choose n f hf hloc using fun i ↦
    IsSemiperfectRing.exists_completeOrthogonalIdempotents_isLocalRing_corner (A := L i)
  have hg := CompleteOrthogonalIdempotents.sigma_single hf
  exact .of_isLocalRing_corner hg fun k ↦
    have := hloc k.1 k.2
    ((hf k.1).idem k.2).isLocalRing_corner_pi_single (hg.idem k)

end TauCeti

/-- Semiperfectness is preserved by ring equivalences. -/
theorem RingEquiv.isSemiperfectRing {A B : Type*} [Ring A] [Ring B]
    (e : A ≃+* B) [TauCeti.IsSemiperfectRing A] : TauCeti.IsSemiperfectRing B := by
  obtain ⟨n, f, hf, hloc⟩ :=
    TauCeti.IsSemiperfectRing.exists_completeOrthogonalIdempotents_isLocalRing_corner (A := A)
  refine TauCeti.IsSemiperfectRing.of_isLocalRing_corner (hf.map e) fun i ↦ ?_
  have := hloc i
  exact ((hf.idem i).cornerEquiv ((hf.idem i).map e) e rfl).isLocalRing

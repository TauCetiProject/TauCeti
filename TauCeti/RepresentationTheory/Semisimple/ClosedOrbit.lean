/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Nullstellensatz
public import TauCeti.RepresentationTheory.BrauerNesbitt
public import TauCeti.RingTheory.Semisimple.Criteria
import TauCeti.RepresentationTheory.AsAlgebraHom
import TauCeti.RingTheory.MvPolynomial.ZariskiClosure

/-!
# Closed conjugation orbits of matrix representations

Let `ρ` be a representation of a monoid `G` on a finite-dimensional vector space `V` with basis `b`.
The matrix entries of the operators `ρ g` form a point of the affine space with coordinates
`(g, i, j)`, and `GL(V)` acts on these points by simultaneous conjugation. This file proves that
over an infinite field the orbit of `ρ` is Zariski closed exactly when `ρ` is semisimple.

The closure is `zeroLocus k (vanishingIdeal k _)`, the common zeros of all polynomials in the matrix
entries that vanish on the orbit. Each polynomial involves finitely many elements of `G`, so no
finiteness of `G` is needed.

## Main results

* `Representation.conjugationOrbit`: the orbit, with
  `Representation.familyCoordinates_mem_conjugationOrbit_iff`: a representation lies in the orbit
  of `ρ` exactly when it is equivalent to `ρ`.
* `Representation.exists_of_mem_zeroLocus_vanishingIdeal_conjugationOrbit`: a point of the orbit
  closure is a representation that satisfies every linear relation between the operators `ρ g` and
  has the same characteristic polynomials.
* `Representation.familyCoordinates_sub_mul_add_mul_mem_zeroLocus_vanishingIdeal_conjugationOrbit`:
  if `p` is a projection onto an invariant subspace, then the block diagonal part of `ρ` with
  respect to `p` lies in the orbit closure.
* `Representation.zeroLocus_vanishingIdeal_conjugationOrbit_eq_iff`: the orbit is closed if and only
  if `ρ` is semisimple.

## References

* M. Artin, *On Azumaya algebras and finite dimensional representations of rings*,
  J. Algebra 11 (1969), 532–563, §12, for representations of an algebra.
* R. W. Richardson, *Conjugacy classes of n-tuples in Lie algebras and algebraic groups*,
  Duke Math. J. 57 (1988), 1–35, Theorem 3.6, for tuples in a reductive group.
* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  arXiv:2102.13459 (2021), Proposition VIII.3.2, for semisimple parameters.
-/

public section

noncomputable section

open MvPolynomial
open scoped MonoidAlgebra

namespace Module.Basis

variable {k G V ι : Type*} [CommSemiring k] [AddCommMonoid V] [Module k V] [Fintype ι]
  [DecidableEq ι] (b : Basis ι k V)

/-- The matrix entries of a family of endomorphisms, as a point of affine space. -/
def familyCoordinates (φ : G → Module.End k V) : G × ι × ι → k :=
  fun p ↦ LinearMap.toMatrix b b (φ p.1) p.2.1 p.2.2

/-- The coordinate `(g, i, j)` is the matrix entry `(i, j)` of `φ g`. -/
@[simp]
theorem familyCoordinates_apply (φ : G → Module.End k V) (g : G) (i j : ι) :
    b.familyCoordinates φ (g, i, j) = LinearMap.toMatrix b b (φ g) i j :=
  (rfl)

/-- Every point of the affine space of matrix entries comes from exactly one family of
endomorphisms. -/
theorem familyCoordinates_bijective :
    Function.Bijective (b.familyCoordinates (G := G)) := by
  refine ⟨fun φ ψ h ↦ funext fun g ↦ (LinearMap.toMatrix b b).injective ?_, fun x ↦
    ⟨fun g ↦ Matrix.toLin b b (.of fun i j ↦ x (g, i, j)), ?_⟩⟩
  · ext i j
    exact congrFun h (g, i, j)
  · ext ⟨g, i, j⟩
    simp [familyCoordinates_apply]

end Module.Basis

namespace Representation

open TauCeti

section Orbit

variable {k G V ι : Type*} [CommSemiring k] [Monoid G] [AddCommMonoid V] [Module k V] [Fintype ι]
  [DecidableEq ι] (b : Module.Basis ι k V) (ρ σ : Representation k G V)

/-- The orbit of a representation under conjugation by `GL(V)`, in matrix coordinates. -/
def conjugationOrbit : Set (G × ι × ι → k) :=
  Set.range fun e : V ≃ₗ[k] V ↦ b.familyCoordinates fun g ↦ e.conjAlgEquiv k (ρ g)

variable {ρ σ} in
/-- Membership in the conjugation orbit, unfolded. -/
theorem mem_conjugationOrbit {x : G × ι × ι → k} :
    x ∈ ρ.conjugationOrbit b ↔
      ∃ e : V ≃ₗ[k] V, b.familyCoordinates (fun g ↦ e.conjAlgEquiv k (ρ g)) = x :=
  Iff.rfl

/-- A representation is in its own conjugation orbit. -/
@[simp]
theorem familyCoordinates_mem_conjugationOrbit :
    b.familyCoordinates ρ ∈ ρ.conjugationOrbit b :=
  ⟨.refl k V, congrArg b.familyCoordinates <| funext fun g ↦ LinearMap.ext fun v ↦ by
    simp [LinearEquiv.conjAlgEquiv_apply]⟩

variable {ρ σ}

/-- A representation on `V` lies in the conjugation orbit of `ρ` exactly when it is equivalent
to `ρ`. -/
@[simp]
theorem familyCoordinates_mem_conjugationOrbit_iff :
    b.familyCoordinates σ ∈ ρ.conjugationOrbit b ↔ Nonempty (ρ.Equiv σ) := by
  refine ⟨fun ⟨e, he⟩ ↦ ⟨.mk e fun g ↦ ?_⟩, fun ⟨e⟩ ↦ ⟨e.toLinearEquiv, ?_⟩⟩
  · rw [← congrFun (b.familyCoordinates_bijective.injective he) g]
    ext v
    simp
  · refine congrArg _ (funext fun g ↦ LinearMap.ext fun v ↦ ?_)
    obtain ⟨w, rfl⟩ := e.toLinearEquiv.surjective v
    simp only [LinearEquiv.conjAlgEquiv_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.symm_apply_apply]
    exact LinearMap.congr_fun (e.isIntertwining' g) w

end Orbit

variable {k G V ι : Type*} [Field k] [Monoid G] [AddCommGroup V] [Module k V] [Fintype ι]
  [DecidableEq ι] (b : Module.Basis ι k V) {ρ σ : Representation k G V}

/-- The matrix whose entries are the coordinate functions that belong to `g`. -/
private def genericMatrix (k ι : Type*) [CommRing k] {G : Type*} (g : G) :
    Matrix ι ι (MvPolynomial (G × ι × ι) k) :=
  .of fun i j ↦ X (g, i, j)

omit [Monoid G] in
private theorem mapMatrix_genericMatrix (φ : G → Module.End k V) (g : G) :
    (aeval (b.familyCoordinates φ)).mapMatrix (genericMatrix k ι g) =
      LinearMap.toMatrix b b (φ g) := by
  ext i j
  simp [genericMatrix, Module.Basis.familyCoordinates_apply]

private theorem mapMatrix_sum (σ : Representation k G V) (a : k[G]) :
    (aeval (b.familyCoordinates σ)).mapMatrix
      (∑ g ∈ a.coeff.support, a.coeff g • genericMatrix k ι g) =
      LinearMap.toMatrix b b (σ.asAlgebraHom a) := by
  rw [asAlgebraHom_def, MonoidAlgebra.lift_apply, Finsupp.sum, map_sum, map_sum]
  simp only [map_smul, mapMatrix_genericMatrix]

/-- A point of the closure of the conjugation orbit of `ρ` is a representation. Every element of the
monoid algebra that acts by zero through `ρ` acts by zero through it, and it has the same
characteristic polynomials as `ρ`. -/
theorem exists_of_mem_zeroLocus_vanishingIdeal_conjugationOrbit [FiniteDimensional k V]
    {x : G × ι × ι → k}
    (hx : x ∈ zeroLocus k (vanishingIdeal k (ρ.conjugationOrbit b))) :
    ∃ σ : Representation k G V, b.familyCoordinates σ = x ∧
      (∀ a : k[G], ρ.asAlgebraHom a = 0 → σ.asAlgebraHom a = 0) ∧
      ∀ g, (ρ g).charpoly = (σ g).charpoly := by
  obtain ⟨y, rfl⟩ := b.familyCoordinates_bijective.surjective x
  let c (e : V ≃ₗ[k] V) : Representation k G V := (e.conjAlgEquiv k : _ →* _).comp ρ
  have key (P : Matrix ι ι (MvPolynomial (G × ι × ι) k))
      (hP : ∀ e, (aeval (b.familyCoordinates (c e))).mapMatrix P = 0) :
      (aeval (b.familyCoordinates y)).mapMatrix P = 0 := by
    ext i j
    refine hx (P i j) ?_
    rintro _ ⟨e, rfl⟩
    exact congrFun₂ (hP e) i j
  have key' (P Q : Matrix ι ι (MvPolynomial (G × ι × ι) k))
      (hPQ : ∀ e, (aeval (b.familyCoordinates (c e))).mapMatrix P =
        (aeval (b.familyCoordinates (c e))).mapMatrix Q) :
      (aeval (b.familyCoordinates y)).mapMatrix P =
        (aeval (b.familyCoordinates y)).mapMatrix Q := by
    have h := key (P - Q) fun e ↦ by rw [map_sub, hPQ e, sub_self]
    rwa [map_sub, sub_eq_zero] at h
  have hone : y 1 = 1 := by
    have h := key' (genericMatrix k ι 1) 1 fun e ↦ by
      rw [mapMatrix_genericMatrix, map_one (c e), LinearMap.toMatrix_one, map_one]
    rw [mapMatrix_genericMatrix, map_one (AlgHom.mapMatrix _), ← LinearMap.toMatrix_one b] at h
    exact (LinearMap.toMatrix b b).injective h
  have hmul (g g' : G) : y (g * g') = y g * y g' := by
    have h := key' (genericMatrix k ι (g * g')) (genericMatrix k ι g * genericMatrix k ι g')
      fun e ↦ by simp only [map_mul, mapMatrix_genericMatrix, LinearMap.toMatrix_mul]
    simp only [map_mul, mapMatrix_genericMatrix, ← LinearMap.toMatrix_mul] at h
    exact (LinearMap.toMatrix b b).injective h
  let σ : Representation k G V := ⟨⟨y, hone⟩, hmul⟩
  refine ⟨σ, rfl, fun a ha ↦ ?_, fun g ↦ ?_⟩
  · have h := key (∑ g ∈ a.coeff.support, a.coeff g • genericMatrix k ι g) fun e ↦ by
      let E : ρ.Equiv (c e) := .mk e fun g ↦ LinearMap.ext fun v ↦ by simp [c]
      rw [mapMatrix_sum, ← E.conjAlgEquiv_asAlgebraHom, ha, map_zero, map_zero]
    exact (LinearMap.toMatrix b b).injective
      ((mapMatrix_sum b σ a).symm.trans (h.trans (map_zero _).symm))
  · ext m
    have hchar (τ : G → Module.End k V) : aeval (b.familyCoordinates τ)
        ((genericMatrix k ι g).charpoly.coeff m) = (τ g).charpoly.coeff m := by
      rw [← LinearMap.charpoly_toMatrix (τ g) b, ← mapMatrix_genericMatrix b τ g]
      exact (Polynomial.coeff_map _ _).symm.trans
        (congrArg (fun q : Polynomial k ↦ q.coeff m) (Matrix.charpoly_map _ _).symm)
    have h := hx ((genericMatrix k ι g).charpoly.coeff m - C ((ρ g).charpoly.coeff m)) (by
      rintro _ ⟨e, rfl⟩
      rw [map_sub, hchar, aeval_C, sub_eq_zero]
      exact congrArg (fun q : Polynomial k ↦ q.coeff m) (LinearEquiv.charpoly_conj e (ρ g)))
    rw [map_sub, hchar, aeval_C, sub_eq_zero] at h
    exact h.symm

/-- Let `p` be a projection onto an invariant subspace. The block diagonal part
`g ↦ ρ g - p * ρ g + ρ g * p` of `ρ` lies in the closure of the conjugation orbit. -/
theorem familyCoordinates_sub_mul_add_mul_mem_zeroLocus_vanishingIdeal_conjugationOrbit
    [Infinite k] {p : Module.End k V} (hp : p * p = p) (h : ∀ g, p * ρ g * p = ρ g * p) :
    (b.familyCoordinates fun g ↦ ρ g - p * ρ g + ρ g * p) ∈
      zeroLocus k (vanishingIdeal k (ρ.conjugationOrbit b)) := by
  let D (g : G) : Module.End k V := p * ρ g - ρ g * p
  -- The point is the value at `t = 0` of a line whose value at `t ≠ 0` is the conjugate of `ρ` by
  -- the scaling `d t` of the range of `p` by `t`.
  refine mem_zeroLocus_vanishingIdeal_of_forall_add_smul_mem (v := b.familyCoordinates D)
    fun t ht ↦ ?_
  let d (r : k) : Module.End k V := 1 + (r - 1) • p
  have hd (r s : k) (hrs : r * s = 1) : d r * d s = 1 := by
    have : d r * d s = 1 + (r * s - 1) • p := by
      simp only [d, add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, hp]
      module
    rw [this, hrs, sub_self, zero_smul, add_zero]
  let e : V ≃ₗ[k] V := .ofLinearMap (d t) (d t⁻¹) (hd _ _ (mul_inv_cancel₀ ht))
    (hd _ _ (inv_mul_cancel₀ ht))
  have he (g : G) : e.conjAlgEquiv k (ρ g) = d t * ρ g * d t⁻¹ :=
    LinearMap.ext fun v ↦ by simp [e, LinearEquiv.conjAlgEquiv_apply]
  have hdg (g : G) : d t * ρ g = (ρ g - p * ρ g + ρ g * p + t • D g) * d t := by
    simp only [d, D, add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, sub_mul,
      h, mul_assoc, hp, sub_self, smul_zero, add_zero]
    module
  have hconj (g : G) : e.conjAlgEquiv k (ρ g) = ρ g - p * ρ g + ρ g * p + t • D g := by
    rw [he, hdg, mul_assoc, hd _ _ (mul_inv_cancel₀ ht), mul_one]
  refine ⟨e, funext fun ⟨g, i, j⟩ ↦ ?_⟩
  simp only [Module.Basis.familyCoordinates_apply, hconj, map_add, map_smul, Pi.add_apply,
    Pi.smul_apply, Matrix.add_apply, Matrix.smul_apply]

omit [AddCommGroup V] [Module k V] [Fintype ι] [DecidableEq ι] in
/-- If the block diagonal part of the action on `M` is conjugate to the action itself, then `M` is
isomorphic to the direct sum of the submodule and its quotient. -/
private theorem nonempty_linearEquiv_prod_quotient {M : Type*} [AddCommGroup M] [Module k M]
    [Module k[G] M] [IsScalarTower k k[G] M] (U : Submodule k[G] M) {p : M →ₗ[k] M}
    (mem : ∀ v, p v ∈ U) (fix : ∀ v ∈ U, p v = v) (e : M ≃ₗ[k] M)
    (he : ∀ (g : G) (v : M), e (MonoidAlgebra.single g (1 : k) • v) =
      MonoidAlgebra.single g (1 : k) • e v - p (MonoidAlgebra.single g (1 : k) • e v) +
        MonoidAlgebra.single g (1 : k) • p (e v)) : Nonempty (M ≃ₗ[k[G]] U × (M ⧸ U)) := by
  let L : M →ₗ[k] U × (M ⧸ U) :=
    ((p.codRestrict (U.restrictScalars k) mem).prod (U.mkQ.restrictScalars k)) ∘ₗ e.toLinearMap
  -- By definition of `L`.
  have hL₁ (v : M) : ((L v).1 : M) = p (e v) := rfl
  have hL₂ (v : M) : (L v).2 = U.mkQ (e v) := rfl
  have hL (g : G) (v : M) :
      L (MonoidAlgebra.single g (1 : k) • v) = MonoidAlgebra.single g (1 : k) • L v := by
    refine Prod.ext (Subtype.ext ?_) ?_
    · simp [hL₁, he, fix _ (mem _), fix _ (U.smul_mem _ (mem _))]
    · have h : e (MonoidAlgebra.single g (1 : k) • v) -
          MonoidAlgebra.single g (1 : k) • e v ∈ U := by
        rw [he]
        convert U.sub_mem (U.smul_mem (MonoidAlgebra.single g (1 : k)) (mem (e v)))
          (mem (MonoidAlgebra.single g (1 : k) • e v)) using 1
        abel
      rw [Prod.smul_snd, hL₂, hL₂, ← map_smul, Submodule.mkQ_apply, Submodule.mkQ_apply]
      exact (Submodule.Quotient.eq U).2 h
  refine ⟨.ofBijective (MonoidAlgebra.equivariantOfLinearOfComm L hL)
    ⟨(injective_iff_map_eq_zero _).mpr fun v hv ↦ ?_, fun ⟨u, q⟩ ↦ ?_⟩⟩
  · rw [MonoidAlgebra.equivariantOfLinearOfComm_apply] at hv
    have h1 : p (e v) = 0 := by rw [← hL₁, hv, Prod.fst_zero, Submodule.coe_zero]
    have h2 : e v ∈ U := by
      rw [← Submodule.Quotient.mk_eq_zero U, ← Submodule.mkQ_apply, ← hL₂, hv, Prod.snd_zero]
    exact e.map_eq_zero_iff.mp ((fix _ h2).symm.trans h1)
  · obtain ⟨w, rfl⟩ := U.mkQ_surjective q
    refine ⟨e.symm (u + (w - p w)), ?_⟩
    rw [MonoidAlgebra.equivariantOfLinearOfComm_apply]
    refine Prod.ext (Subtype.ext ?_) ?_
    · simp [hL₁, fix _ (mem _), fix _ u.property]
    · rw [hL₂, e.apply_symm_apply, Submodule.mkQ_apply, Submodule.mkQ_apply]
      refine (Submodule.Quotient.eq U).2 ?_
      convert U.sub_mem u.property (mem w) using 1
      abel

/-- Over an infinite field, a representation with closed conjugation orbit is semisimple. -/
theorem isSemisimpleRepresentation_of_zeroLocus_vanishingIdeal_eq [Infinite k]
    (hρ : zeroLocus k (vanishingIdeal k (ρ.conjugationOrbit b)) = ρ.conjugationOrbit b) :
    ρ.IsSemisimpleRepresentation := by
  rw [isSemisimpleRepresentation_iff_isSemisimpleModule_asModule]
  have : FiniteDimensional k V := .of_basis b
  refine .of_forall_nonempty_linearEquiv_prod_quotient k fun U ↦ ?_
  -- `E` carries the action of `k[G]` on `ρ.asModule` to the operators `ρ g` on `V`.
  let E : ρ.asModule ≃ₗ[k] V := ρ.asModuleEquiv
  have hs (g : G) (w : ρ.asModule) : E (MonoidAlgebra.single g (1 : k) • w) = ρ g (E w) := by
    rw [ρ.asModuleEquiv_map_smul, ρ.asAlgebraHom_single_one]
  let U' : Submodule k V := (U.restrictScalars k).map E.toLinearMap
  have hU (g : G) {v : V} (hv : v ∈ U') : ρ g v ∈ U' := by
    obtain ⟨w, hw, rfl⟩ := hv
    exact ⟨_, U.smul_mem (MonoidAlgebra.single g 1) hw, hs g w⟩
  obtain ⟨W, hW⟩ := U'.exists_isCompl
  let p : Module.End k V := U'.projection W hW
  have mem (v : V) : p v ∈ U' := Submodule.projection_apply_mem hW v
  have fix {v : V} (hv : v ∈ U') : p v = v := Submodule.projection_apply_of_mem_left hW hv
  have hp : p * p = p := LinearMap.ext fun v ↦ fix (mem v)
  have hpρ (g : G) : p * ρ g * p = ρ g * p := LinearMap.ext fun v ↦ fix (hU g (mem v))
  obtain ⟨e, he⟩ : _ ∈ ρ.conjugationOrbit b :=
    hρ ▸
      familyCoordinates_sub_mul_add_mul_mem_zeroLocus_vanishingIdeal_conjugationOrbit b
        hp hpρ
  have he (g : G) (v : V) : e (ρ g v) = ρ g (e v) - p (ρ g (e v)) + ρ g (p (e v)) := by
    simpa using
      LinearMap.congr_fun (congrFun (b.familyCoordinates_bijective.injective he) g) (e v)
  refine nonempty_linearEquiv_prod_quotient U (p := E.symm.toLinearMap ∘ₗ p ∘ₗ E.toLinearMap)
    (fun v ↦ ?_) (fun v hv ↦ E.injective ?_) (E.trans (e.trans E.symm)) fun g v ↦ E.injective ?_
  · obtain ⟨w, hw, h⟩ := mem (E v)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, ← h, E.symm_apply_apply]
    exact hw
  · simpa using fix (Submodule.mem_map_of_mem hv)
  · simp only [hs, map_add, map_sub, LinearEquiv.trans_apply, LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap, E.apply_symm_apply]
    exact he g (E v)

/-- The conjugation orbit of a semisimple representation is closed, over any field. -/
theorem zeroLocus_vanishingIdeal_conjugationOrbit_eq [ρ.IsSemisimpleRepresentation] :
    zeroLocus k (vanishingIdeal k (ρ.conjugationOrbit b)) = ρ.conjugationOrbit b := by
  refine (zeroLocus_vanishingIdeal_le _).antisymm' fun x hx ↦ ?_
  have : FiniteDimensional k V := .of_basis b
  obtain ⟨σ, rfl, hker, hchar⟩ := exists_of_mem_zeroLocus_vanishingIdeal_conjugationOrbit b hx
  have hs := ρ.isSemisimpleRepresentation_iff_isSemisimpleModule_asModule.mp ‹_›
  have : Module.Finite (Module.End k[G] ρ.asModule) ρ.asModule :=
    .of_restrictScalars_finite k _ _
  have : σ.IsSemisimpleRepresentation := by
    rw [isSemisimpleRepresentation_iff_isSemisimpleModule_asModule]
    exact .of_annihilator_le (M := ρ.asModule) fun a ha ↦
      σ.mem_annihilator_asModule_iff.mpr (hker a (ρ.mem_annihilator_asModule_iff.mp ha))
  exact (familyCoordinates_mem_conjugationOrbit_iff b).mpr
    (nonempty_equiv_of_charpoly_eq_of_isSemisimpleRepresentation ρ σ hchar)

/-- **Closed orbits are the semisimple representations.** Over an infinite field, the conjugation
orbit of a finite-dimensional representation is Zariski closed exactly when the representation is
semisimple. -/
theorem zeroLocus_vanishingIdeal_conjugationOrbit_eq_iff [Infinite k] :
    zeroLocus k (vanishingIdeal k (ρ.conjugationOrbit b)) = ρ.conjugationOrbit b ↔
      ρ.IsSemisimpleRepresentation :=
  ⟨isSemisimpleRepresentation_of_zeroLocus_vanishingIdeal_eq b,
    fun _ ↦ zeroLocus_vanishingIdeal_conjugationOrbit_eq b⟩

end Representation

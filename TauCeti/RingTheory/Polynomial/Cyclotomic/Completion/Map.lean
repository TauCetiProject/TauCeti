/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.Topology

import TauCeti.RingTheory.AdjoinRoot.Basic

/-!
# Coefficient and root-order functoriality of the cyclotomic completion

Habiro's cyclotomic completion `CycloCompletion R S` is functorial in two directions:

1. **Order restriction** (`TauCeti.CycloCompletion.restrict`): for `T ⊆ S`,
   `cycloIndex R T ≤ cycloIndex R S`, giving a continuous `R`-algebra homomorphism
   `CycloCompletion R S →ₐ[R] CycloCompletion R T` that forgets quotient coordinates outside
   `cycloIndex R T`.
2. **Coefficient change** (`TauCeti.CycloCompletion.map`, `TauCeti.CycloCompletion.mapAlgHom`):
   for a ring homomorphism `φ : R →+* R'`, polynomial base change carries `cycloIndex R S` onto
   `cycloIndex R' S`, so `(fromPoly R' S).comp (Polynomial.mapRingHom φ)` is `S`-cyclotomically
   continuous and extends uniquely to a continuous ring homomorphism
   `CycloCompletion R S →+* CycloCompletion R' S` (an `A`-algebra homomorphism when `φ` is an
   `A`-algebra map).

Order restriction and coefficient change commute (`CycloCompletion.restrict_map`). At any finite
index `f : cycloIndex R S`, scalar extension along `R → R'` on the completed quotient modulo `f`
recovers the completed quotient of `CycloCompletion R' S` modulo `f.map (algebraMap R R')` via
ordinary tensor product (`CycloCompletion.tensorQuotientSpanAlgEquiv`).

Following Habiro (Lemma 3.1), `CycloCompletion.map φ S` preserves both injectivity and
surjectivity:

* when `φ` is injective, monic division remainders commute with `Polynomial.map φ`, giving
  injectivity at every finite quotient and hence on `CycloCompletion R S`
  (`CycloCompletion.map_injective`);
* when `φ` is surjective, inductively lifting successive residual quotients along the countable
  cofinal chain `cycloChain R S` constructs a preimage in `CycloCompletion R S`
  (`CycloCompletion.map_surjective`).

When the kernel of `φ` is finitely generated, it generates the kernel of `map φ S`
(`CycloCompletion.ker_map`). The polynomial approximants along `cycloChain R S` of an element of
the kernel have coefficients in the kernel of `φ` (`CycloCompletion.map_approxPoly`), and so do the
quotients of their successive differences by the chain. Their coefficients with respect to a finite
generating family of the kernel of `φ` assemble into elements of `CycloCompletion R S`. So for a
surjective `φ` with finitely generated kernel, `map φ S` identifies the quotient of
`CycloCompletion R S` by the kernel of `φ` with `CycloCompletion R' S`
(`CycloCompletion.quotientEquivOfSurjective`), for instance `ℤ[q]^S ⧸ (2)` with `𝔽_2[q]^S`.

## Main definitions

* `TauCeti.CycloCompletion.restrict`: root-order restriction
  `CycloCompletion R S →ₐ[R] CycloCompletion R T` for `T ⊆ S`.
* `TauCeti.CycloCompletion.map`, `TauCeti.CycloCompletion.mapAlgHom`: coefficient functoriality
  along `φ : R →+* R'` (respectively `φ : R →ₐ[A] R'`).
* `TauCeti.CycloCompletion.tensorQuotientSpanAlgEquiv`: finite-level base-change isomorphism
  `R' ⊗[R] (CycloCompletion R S ⧸ (f)) ≃ₐ[R'] CycloCompletion R' S ⧸ (f.map (algebraMap R R'))`.
* `TauCeti.CycloCompletion.quotientEquivOfSurjective`: for a surjective `φ : R →+* R'` with finitely
  generated kernel, the identification of the quotient of `CycloCompletion R S` by the kernel of
  `φ` with `CycloCompletion R' S`.

## Main results

* `TauCeti.CycloCompletion.continuous_restrict`, `TauCeti.CycloCompletion.continuous_map`:
  continuity of `restrict` and `map`.
* `TauCeti.CycloCompletion.proj_mk_restrict`: the residue modulo an index `f` of `T` of the
  restriction of `x` is the residue of `x` modulo `f`.
* `TauCeti.CycloCompletion.universalValues_apply_eq_proj_restrict`,
  `TauCeti.CycloCompletion.universalValues_restrict`: the universal value at an order `n` is the
  residue modulo `Φ_n` of the restriction to `{n}`, and taking universal values commutes with
  restriction.
* `TauCeti.CycloCompletion.map_algHom_map_algebraMap`: `A`-algebra maps between coefficient rings
  preserve the images of `A[q]^S`; in particular `A`-algebra automorphisms fix them.
* `TauCeti.CycloCompletion.restrict_map`: commuting square between `restrict` and `map`.
* `TauCeti.CycloCompletion.map_injective`: `map φ S` is injective when `φ` is injective.
* `TauCeti.CycloCompletion.map_surjective`: `map φ S` is surjective when `φ` is surjective.
* `TauCeti.CycloCompletion.mem_range_map_iff`: an element lies in the image of `map φ S` exactly
  when all its residues along the cofinal chain are images of polynomials over the source.
* `TauCeti.CycloCompletion.algebraMap_mul_mem_range_map`: if all multiples of `a` lie in the image
  of `φ`, then all multiples of `a` in the target of `map φ S` lie in its image.
* `TauCeti.CycloCompletion.map_approxPoly`: coefficient change commutes with the polynomial
  approximants along `cycloChain R S`.
* `TauCeti.CycloCompletion.map_ker_le_ker_map`, `TauCeti.CycloCompletion.ker_map`: the kernel of
  `φ` generates an ideal contained in the kernel of `map φ S`, and when it is finitely generated it
  generates that kernel.

## References

* K. Habiro, *Cyclotomic completions of polynomial rings*, Publ. Res. Inst. Math. Sci. **40**
  (2004), 1127–1146, §3.1 (Lemma 3.1), §5 (proof of Theorem 5.2) and §7.3, p. 1144.
-/

public section

open Filter Polynomial TensorProduct
open scoped Topology

namespace TauCeti

namespace CycloCompletion

open PolyFamilyLimit

section Restrict

variable {R : Type*} [CommRing R]

/-- Root-order restriction `CycloCompletion R S →ₐ[R] CycloCompletion R T` for `T ⊆ S`, forgetting
quotient coordinates outside `cycloIndex R T`. -/
noncomputable def restrict (R : Type*) [CommRing R] {S T : Set ℕ} (hTS : T ⊆ S) :
    CycloCompletion R S →ₐ[R] CycloCompletion R T :=
  liftCompatAlgHom (g := fun f : cycloIndex R T ↦ (f : R[X]))
    (fun f ↦ proj (g := fun f : cycloIndex R S ↦ (f : R[X]))
      (Submonoid.inclusion (cycloIndex_mono hTS) f))
    (fun f f' h ↦ algHomOfDvd_comp_proj (g := fun f : cycloIndex R S ↦ (f : R[X]))
      (i := Submonoid.inclusion (cycloIndex_mono hTS) f)
      (j := Submonoid.inclusion (cycloIndex_mono hTS) f') h)

@[simp]
theorem proj_restrict {S T : Set ℕ} (hTS : T ⊆ S) (f : cycloIndex R T)
    (x : CycloCompletion R S) :
    proj f (restrict R hTS x) = proj (Submonoid.inclusion (cycloIndex_mono hTS) f) x :=
  proj_liftCompatAlgHom _ f x

/-- The coordinate equation of restriction for an index given by a polynomial `f` of `T`: the
residue modulo `f` of the restriction of `x` is the residue of `x` modulo `f`, as an index of
`S`. -/
theorem proj_mk_restrict {S T : Set ℕ} (hTS : T ⊆ S) {f : R[X]} (hf : f ∈ cycloIndex R T)
    (x : CycloCompletion R S) :
    proj ⟨f, hf⟩ (restrict R hTS x) = proj ⟨f, cycloIndex_mono hTS hf⟩ x :=
  -- `Submonoid.inclusion` keeps the polynomial `f` and transports its membership proof, so the
  -- index of `proj_restrict` is `⟨f, cycloIndex_mono hTS hf⟩` by definition.
  proj_restrict hTS ⟨f, hf⟩ x

@[simp]
theorem restrict_fromPoly {S T : Set ℕ} (hTS : T ⊆ S) (p : R[X]) :
    restrict R hTS (fromPoly R S p) = fromPoly R T p := by
  ext f
  rw [proj_restrict, proj_fromPoly, proj_fromPoly]
  rfl

@[simp]
theorem restrict_comp_fromPoly {S T : Set ℕ} (hTS : T ⊆ S) :
    (restrict R hTS).comp (fromPoly R S) = fromPoly R T :=
  AlgHom.ext (restrict_fromPoly hTS)

@[simp]
theorem restrict_rfl (R : Type*) [CommRing R] (S : Set ℕ) :
    restrict R (Set.Subset.rfl : S ⊆ S) = AlgHom.id R (CycloCompletion R S) := by
  refine AlgHom.ext fun x ↦ ext fun f ↦ ?_
  rw [proj_restrict, AlgHom.id_apply]
  rfl

theorem restrict_rfl_apply {S : Set ℕ} (x : CycloCompletion R S) :
    restrict R (Set.Subset.rfl : S ⊆ S) x = x := by
  rw [restrict_rfl, AlgHom.id_apply]

theorem restrict_comp {S T U : Set ℕ} (hUT : U ⊆ T) (hTS : T ⊆ S) :
    (restrict R hUT).comp (restrict R hTS) = restrict R (hUT.trans hTS) := by
  refine AlgHom.ext fun x ↦ ext fun f ↦ ?_
  rw [AlgHom.comp_apply, proj_restrict, proj_restrict, proj_restrict]
  rfl

@[simp]
theorem restrict_restrict {S T U : Set ℕ} (hUT : U ⊆ T) (hTS : T ⊆ S)
    (x : CycloCompletion R S) :
    restrict R hUT (restrict R hTS x) = restrict R (hUT.trans hTS) x :=
  AlgHom.congr_fun (restrict_comp hUT hTS) x

/-- The universal value of `x` at an order `n ∈ T` is the residue modulo `Φ_n` of the restriction
of `x` to `{n}`. -/
theorem universalValues_apply_eq_proj_restrict {S T : Set ℕ} (hTS : T ⊆ S)
    (x : CycloCompletion R S) (n : T) :
    universalValues R hTS x n =
      proj (⟨cyclotomic n R, cyclotomic_mem_cycloIndex rfl⟩ : cycloIndex R {(n : ℕ)})
        (restrict R (Set.singleton_subset_iff.2 (hTS n.property)) x) := by
  rw [universalValues_apply, proj_mk_restrict]

/-- The universal values at `U ⊆ T` of the restriction to `T` are the universal values at `U`. -/
@[simp]
theorem universalValues_restrict {S T U : Set ℕ} (hUT : U ⊆ T) (hTS : T ⊆ S)
    (x : CycloCompletion R S) :
    universalValues R hUT (restrict R hTS x) = universalValues R (hUT.trans hTS) x := by
  funext n
  rw [universalValues_apply, universalValues_apply, proj_mk_restrict]

/-- Root-order restriction `restrict R hTS` is continuous. -/
@[fun_prop, continuity]
theorem continuous_restrict {S T : Set ℕ} (hTS : T ⊆ S) : Continuous (restrict R hTS) := by
  rw [continuous_iff]
  intro f
  have hcomp : (proj f ∘ restrict R hTS) =
      (proj (Submonoid.inclusion (cycloIndex_mono hTS) f) :
        CycloCompletion R S → AdjoinRoot (f : R[X])) :=
    funext (proj_restrict hTS f)
  rw [hcomp]
  exact isLocallyConstant_proj (Submonoid.inclusion (cycloIndex_mono hTS) f)

end Restrict

section Map

variable {R R' R'' : Type*} [CommRing R] [CommRing R'] [CommRing R'']

/-- Composing `Polynomial.mapRingHom φ` with `fromPoly R' S` yields an `S`-cyclotomically
continuous ring homomorphism `R[X] →+* CycloCompletion R' S`. -/
theorem isCycloContinuous_fromPoly_comp_mapRingHom (φ : R →+* R') (S : Set ℕ) :
    IsCycloContinuous S
      ((fromPoly R' S : R'[X] →+* CycloCompletion R' S).comp (Polynomial.mapRingHom φ)) :=
  (isCycloContinuous_fromPoly R' S).comp_mapRingHom φ

/-- The continuous ring homomorphism `CycloCompletion R S →+* CycloCompletion R' S` induced by a
ring homomorphism `φ : R →+* R'`. -/
noncomputable def map (φ : R →+* R') (S : Set ℕ) :
    CycloCompletion R S →+* CycloCompletion R' S :=
  lift S (isCycloContinuous_fromPoly_comp_mapRingHom φ S)

@[simp]
theorem map_fromPoly (φ : R →+* R') (S : Set ℕ) (p : R[X]) :
    map φ S (fromPoly R S p) = fromPoly R' S (p.map φ) :=
  lift_fromPoly (isCycloContinuous_fromPoly_comp_mapRingHom φ S) p

@[simp]
theorem map_comp_fromPoly (φ : R →+* R') (S : Set ℕ) :
    (map φ S).comp (fromPoly R S : R[X] →+* CycloCompletion R S) =
      (fromPoly R' S : R'[X] →+* CycloCompletion R' S).comp (Polynomial.mapRingHom φ) :=
  lift_comp_fromPoly (isCycloContinuous_fromPoly_comp_mapRingHom φ S)

theorem map_fromPoly_X (φ : R →+* R') (S : Set ℕ) :
    map φ S (fromPoly R S X) = fromPoly R' S X := by
  rw [map_fromPoly, Polynomial.map_X]

theorem map_fromPoly_C (φ : R →+* R') (S : Set ℕ) (r : R) :
    map φ S (fromPoly R S (C r)) = fromPoly R' S (C (φ r)) := by
  rw [map_fromPoly, Polynomial.map_C]

@[simp]
theorem map_algebraMap (φ : R →+* R') (S : Set ℕ) (r : R) :
    map φ S (algebraMap R (CycloCompletion R S) r) =
      algebraMap R' (CycloCompletion R' S) (φ r) := by
  rw [← fromPoly_C, map_fromPoly_C, fromPoly_C]

/-- The coefficient-change homomorphism `map φ S` is continuous. -/
@[fun_prop, continuity]
theorem continuous_map (φ : R →+* R') (S : Set ℕ) : Continuous (map φ S) :=
  continuous_lift (isCycloContinuous_fromPoly_comp_mapRingHom φ S)

/-- Compatibility of `CycloCompletion.map` with quotient projections: whenever `f' ∣ f.map φ`, the
`f'`-projection of `map φ S x` is the image of `proj f x` under `AdjoinRoot.map`. -/
theorem proj_map (φ : R →+* R') {S : Set ℕ} {f : cycloIndex R S} {f' : cycloIndex R' S}
    (h : (f' : R'[X]) ∣ (f : R[X]).map φ) (x : CycloCompletion R S) :
    proj f' (map φ S x) = AdjoinRoot.map φ (f : R[X]) (f' : R'[X]) h (proj f x) := by
  let _ : TopologicalSpace (AdjoinRoot (f' : R'[X])) := ⊥
  have : DiscreteTopology (AdjoinRoot (f' : R'[X])) := discreteTopology_bot _
  let lhs : CycloCompletion R S →+* AdjoinRoot (f' : R'[X]) :=
    ((proj f' : CycloCompletion R' S →ₐ[R'] _) : CycloCompletion R' S →+* _).comp (map φ S)
  let rhs : CycloCompletion R S →+* AdjoinRoot (f' : R'[X]) :=
    (AdjoinRoot.map φ (f : R[X]) (f' : R'[X]) h).comp
      ((proj f : CycloCompletion R S →ₐ[R] _) : CycloCompletion R S →+* _)
  have hlhs : Continuous lhs := (continuous_proj f').comp (continuous_map φ S)
  have hrhs : Continuous rhs :=
    ((isLocallyConstant_proj f).comp (AdjoinRoot.map φ (f : R[X]) (f' : R'[X]) h)).continuous
  have heq : lhs = rhs := by
    refine ringHom_ext_of_continuous hlhs hrhs (RingHom.ext fun p ↦ ?_)
    simp [lhs, rhs]
  exact RingHom.congr_fun heq x

/-- Coefficient change commutes with the polynomial approximants along the cofinal chain: the
approximant of `map φ S x` modulo `cycloChain R' S N` is the image under `Polynomial.map φ` of the
approximant of `x` modulo `cycloChain R S N`. -/
@[simp]
theorem map_approxPoly (φ : R →+* R') {S : Set ℕ} (x : CycloCompletion R S) (N : ℕ) :
    (approxPoly x N).map φ = approxPoly (map φ S x) N := by
  have hc : ((cycloChainIndex R' S N : cycloIndex R' S) : R'[X]) ∣
      ((cycloChainIndex R S N : cycloIndex R S) : R[X]).map φ := by
    rw [coe_cycloChainIndex, coe_cycloChainIndex, map_cycloChain]
  have hm := cycloIndex.monic (cycloChainIndex R S N)
  have hm' := cycloIndex.monic (cycloChainIndex R' S N)
  rw [coe_cycloChainIndex] at hm hm'
  -- Both sides are reduced modulo `cycloChain R' S N` and have the same residue.
  rw [← approxPoly_modByMonic (map φ S x), ← approxPoly_modByMonic x, map_modByMonic φ hm,
    map_cycloChain]
  refine modByMonic_eq_of_dvd_sub hm' ?_
  rw [← coe_cycloChainIndex, ← AdjoinRoot.mk_eq_zero, map_sub, mk_approxPoly, proj_map φ hc,
    ← mk_approxPoly x N, AdjoinRoot.map_mk, sub_self]

@[simp]
theorem map_id (R : Type*) [CommRing R] (S : Set ℕ) :
    map (RingHom.id R) S = RingHom.id (CycloCompletion R S) := by
  refine ringHom_ext_of_continuous (continuous_map _ _) continuous_id (RingHom.ext fun p ↦ ?_)
  simp

theorem map_id_apply {S : Set ℕ} (x : CycloCompletion R S) :
    map (RingHom.id R) S x = x := by
  rw [map_id, RingHom.id_apply]

theorem map_comp (ψ : R' →+* R'') (φ : R →+* R') (S : Set ℕ) :
    (map ψ S).comp (map φ S) = map (ψ.comp φ) S := by
  refine ringHom_ext_of_continuous ((continuous_map ψ S).comp (continuous_map φ S))
    (continuous_map (ψ.comp φ) S) (RingHom.ext fun p ↦ ?_)
  simp [Polynomial.map_map]

@[simp]
theorem map_map (ψ : R' →+* R'') (φ : R →+* R') {S : Set ℕ} (x : CycloCompletion R S) :
    map ψ S (map φ S x) = map (ψ.comp φ) S x :=
  RingHom.congr_fun (map_comp ψ φ S) x

/-- An `A`-algebra map `g : R →ₐ[A] R'` carries the image of `x ∈ A[q]^S` in `R[q]^S` to its image
in `R'[q]^S`. In particular an `A`-algebra automorphism of `R` fixes the image of `A[q]^S`. -/
theorem map_algHom_map_algebraMap {A : Type*} [CommRing A] [Algebra A R] [Algebra A R']
    (g : R →ₐ[A] R') {S : Set ℕ} (x : CycloCompletion A S) :
    map (g : R →+* R') S (map (algebraMap A R) S x) = map (algebraMap A R') S x := by
  rw [map_map, AlgHom.comp_algebraMap]

/-- Root-order restriction and coefficient functoriality commute as ring homomorphisms. -/
theorem restrict_comp_map (φ : R →+* R') {S T : Set ℕ} (hTS : T ⊆ S) :
    (restrict R' hTS : CycloCompletion R' S →+* CycloCompletion R' T).comp (map φ S) =
      (map φ T).comp (restrict R hTS : CycloCompletion R S →+* CycloCompletion R T) := by
  refine ringHom_ext_of_continuous ((continuous_restrict hTS).comp (continuous_map φ S))
    ((continuous_map φ T).comp (continuous_restrict hTS)) (RingHom.ext fun p ↦ ?_)
  simp

/-- Root-order restriction and coefficient functoriality commute on elements. -/
@[simp]
theorem restrict_map (φ : R →+* R') {S T : Set ℕ} (hTS : T ⊆ S) (x : CycloCompletion R S) :
    restrict R' hTS (map φ S x) = map φ T (restrict R hTS x) :=
  RingHom.congr_fun (restrict_comp_map φ hTS) x

/-- `A`-algebra homomorphism version of `CycloCompletion.map` for an `A`-algebra homomorphism
`φ : R →ₐ[A] R'` over a common base commutative semiring `A`. -/
noncomputable def mapAlgHom {A : Type*} [CommSemiring A] [Algebra A R] [Algebra A R']
    (φ : R →ₐ[A] R') (S : Set ℕ) :
    CycloCompletion R S →ₐ[A] CycloCompletion R' S :=
  liftAlgHom S (ψ := ((fromPoly R' S).restrictScalars A).comp (Polynomial.mapAlgHom φ))
    (isCycloContinuous_fromPoly_comp_mapRingHom (φ : R →+* R') S)

@[simp]
theorem coe_mapAlgHom {A : Type*} [CommSemiring A] [Algebra A R] [Algebra A R']
    (φ : R →ₐ[A] R') (S : Set ℕ) :
    ⇑(mapAlgHom φ S) = ⇑(map (φ : R →+* R') S) :=
  coe_liftAlgHom _

@[simp]
theorem toRingHom_mapAlgHom {A : Type*} [CommSemiring A] [Algebra A R] [Algebra A R']
    (φ : R →ₐ[A] R') (S : Set ℕ) :
    (mapAlgHom φ S : CycloCompletion R S →+* CycloCompletion R' S) = map (φ : R →+* R') S :=
  toRingHom_liftAlgHom _

@[simp]
theorem mapAlgHom_comp_fromPoly {A : Type*} [CommSemiring A] [Algebra A R] [Algebra A R']
    (φ : R →ₐ[A] R') (S : Set ℕ) :
    (mapAlgHom φ S).comp ((fromPoly R S).restrictScalars A) =
      ((fromPoly R' S).restrictScalars A).comp (Polynomial.mapAlgHom φ) :=
  liftAlgHom_comp_restrictScalars_fromPoly _

@[simp]
theorem mapAlgHom_id (A R : Type*) [CommSemiring A] [CommRing R] [Algebra A R] (S : Set ℕ) :
    mapAlgHom (AlgHom.id A R) S = AlgHom.id A (CycloCompletion R S) := by
  ext x
  simp

theorem mapAlgHom_comp {A : Type*} [CommSemiring A] [Algebra A R] [Algebra A R'] [Algebra A R'']
    (ψ : R' →ₐ[A] R'') (φ : R →ₐ[A] R') (S : Set ℕ) :
    (mapAlgHom ψ S).comp (mapAlgHom φ S) = mapAlgHom (ψ.comp φ) S :=
  AlgHom.ext fun x ↦ by
    simp only [AlgHom.comp_apply, coe_mapAlgHom, map_map]
    rfl

@[fun_prop, continuity]
theorem continuous_mapAlgHom {A : Type*} [CommSemiring A] [Algebra A R] [Algebra A R']
    (φ : R →ₐ[A] R') (S : Set ℕ) :
    Continuous (mapAlgHom φ S) :=
  continuous_liftAlgHom _

/-- Commuting square between `restrict` and `mapAlgHom` in the category of `A`-algebras. -/
theorem restrict_comp_mapAlgHom {A : Type*} [CommSemiring A] [Algebra A R] [Algebra A R']
    (φ : R →ₐ[A] R') {S T : Set ℕ} (hTS : T ⊆ S) :
    ((restrict R' hTS).restrictScalars A).comp (mapAlgHom φ S) =
      (mapAlgHom φ T).comp ((restrict R hTS).restrictScalars A) := by
  ext x
  simp

end Map

section FiniteQuotientBaseChange

variable {R : Type*} [CommRing R] {S : Set ℕ}

/-- At any finite index `f : cycloIndex R S`, base change of the completed quotient
`CycloCompletion R S ⧸ Ideal.span {fromPoly R S f}` along `R → R'` is canonically isomorphic as an
`R'`-algebra to `CycloCompletion R' S ⧸ Ideal.span {fromPoly R' S (f.map (algebraMap R R'))}`. -/
noncomputable def tensorQuotientSpanAlgEquiv (R' : Type*) [CommRing R'] [Algebra R R']
    (f : cycloIndex R S) :
    R' ⊗[R] (CycloCompletion R S ⧸ Ideal.span {fromPoly R S (f : R[X])}) ≃ₐ[R']
      CycloCompletion R' S ⧸
        Ideal.span {fromPoly R' S ((f : R[X]).map (algebraMap R R'))} :=
  let f' : cycloIndex R' S := ⟨(f : R[X]).map (algebraMap R R'),
    map_mem_cycloIndex (algebraMap R R') f.property⟩
  (Algebra.TensorProduct.congr AlgEquiv.refl (quotientSpanAlgEquiv f)).trans <|
    (AdjoinRoot.algebraTensorAlgEquiv R' (f : R[X])).trans (quotientSpanAlgEquiv f').symm

theorem tensorQuotientSpanAlgEquiv_one_tmul_mk (R' : Type*) [CommRing R'] [Algebra R R']
    (f : cycloIndex R S) (x : CycloCompletion R S) :
    tensorQuotientSpanAlgEquiv R' f (1 ⊗ₜ Ideal.Quotient.mk _ x) =
      Ideal.Quotient.mk _ (map (algebraMap R R') S x) := by
  let f' : cycloIndex R' S := ⟨(f : R[X]).map (algebraMap R R'),
    map_mem_cycloIndex (algebraMap R R') f.property⟩
  apply (quotientSpanAlgEquiv f').injective
  obtain ⟨p, hp⟩ := AdjoinRoot.mk_surjective (proj f x)
  have h1 : tensorQuotientSpanAlgEquiv R' f (1 ⊗ₜ Ideal.Quotient.mk _ x) =
      (quotientSpanAlgEquiv f').symm
        (AdjoinRoot.algebraTensorAlgEquiv R' (f : R[X]) (1 ⊗ₜ proj f x)) := by
    simp [tensorQuotientSpanAlgEquiv, f']
  rw [h1, AlgEquiv.apply_symm_apply, quotientSpanAlgEquiv_mk,
    proj_map (algebraMap R R') (f := f) (f' := f') dvd_rfl x, ← hp,
    AdjoinRoot.algebraTensorAlgEquiv_one_tmul_mk, AdjoinRoot.map_mk]

@[simp]
theorem tensorQuotientSpanAlgEquiv_tmul_mk (R' : Type*) [CommRing R'] [Algebra R R']
    (f : cycloIndex R S) (r' : R') (x : CycloCompletion R S) :
    tensorQuotientSpanAlgEquiv R' f (r' ⊗ₜ Ideal.Quotient.mk _ x) =
      r' • Ideal.Quotient.mk _ (map (algebraMap R R') S x) := by
  have htmul : (r' ⊗ₜ Ideal.Quotient.mk _ x :
      R' ⊗[R] (CycloCompletion R S ⧸ Ideal.span {fromPoly R S (f : R[X])})) =
      r' • (1 ⊗ₜ Ideal.Quotient.mk _ x) := by
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  rw [htmul]
  exact ((tensorQuotientSpanAlgEquiv R' f).map_smul' r' _).trans
    (congrArg (r' • ·) (tensorQuotientSpanAlgEquiv_one_tmul_mk R' f x))

@[simp]
theorem tensorQuotientSpanAlgEquiv_symm_mk_map (R' : Type*) [CommRing R'] [Algebra R R']
    (f : cycloIndex R S) (x : CycloCompletion R S) :
    (tensorQuotientSpanAlgEquiv R' f).symm
        (Ideal.Quotient.mk _ (map (algebraMap R R') S x)) =
      1 ⊗ₜ Ideal.Quotient.mk _ x :=
  (tensorQuotientSpanAlgEquiv R' f).symm_apply_eq.mpr
    (tensorQuotientSpanAlgEquiv_one_tmul_mk R' f x).symm

@[simp]
theorem tensorQuotientSpanAlgEquiv_symm_mk_fromPoly_X (R' : Type*) [CommRing R'] [Algebra R R']
    (f : cycloIndex R S) :
    (tensorQuotientSpanAlgEquiv R' f).symm
        (Ideal.Quotient.mk _ (fromPoly R' S X)) =
      1 ⊗ₜ Ideal.Quotient.mk _ (fromPoly R S X) := by
  rw [← map_fromPoly_X (algebraMap R R') S, tensorQuotientSpanAlgEquiv_symm_mk_map]

end FiniteQuotientBaseChange

section InjectiveAndSurjective

variable {R R' : Type*} [CommRing R] [CommRing R']

/-- **Coefficient injectivity (Habiro, Lemma 3.1).** If `φ : R →+* R'` is injective, then
`CycloCompletion.map φ S : CycloCompletion R S →+* CycloCompletion R' S` is injective. -/
theorem map_injective {φ : R →+* R'} (hφ : Function.Injective φ) (S : Set ℕ) :
    Function.Injective (map φ S) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  ext f
  rw [map_zero]
  let f' : cycloIndex R' S := ⟨(f : R[X]).map φ, map_mem_cycloIndex φ f.property⟩
  obtain ⟨r, hr⟩ := AdjoinRoot.mk_surjective (proj f x)
  have hproj := proj_map φ (f := f) (f' := f') dvd_rfl x
  rw [hx, map_zero, ← hr, AdjoinRoot.map_mk] at hproj
  have hdvd : (f : R[X]) ∣ r :=
    (Polynomial.map_dvd_map φ hφ (cycloIndex.monic f)).mp
      (AdjoinRoot.mk_eq_zero.mp hproj.symm)
  rw [← hr, AdjoinRoot.mk_eq_zero.mpr hdvd]

/-- An element `y` of `CycloCompletion R' S` lies in the image of `map φ S` if its residues along
the cofinal chain are the images of a chain-compatible sequence of polynomials over `R`. By
`mem_range_map_iff`, which is deduced from this, the compatibility is not needed. -/
private theorem exists_map_eq_of_forall_mk_map_eq_proj {φ : R →+* R'} {S : Set ℕ}
    {y : CycloCompletion R' S} {p : ℕ → R[X]} (hp : ∀ N, cycloChain R S N ∣ p (N + 1) - p N)
    (hy : ∀ N, AdjoinRoot.mk ((cycloChainIndex R' S N : cycloIndex R' S) : R'[X]) ((p N).map φ) =
      proj (cycloChainIndex R' S N) y) :
    ∃ x, map φ S x = y := by
  obtain ⟨x, hx⟩ := exists_proj_cycloChainIndex_eq_mk hp
  refine ⟨x, ext_of_cycloChain fun N ↦ ?_⟩
  have hchain : ((cycloChainIndex R' S N : cycloIndex R' S) : R'[X]) ∣
      ((cycloChainIndex R S N : cycloIndex R S) : R[X]).map φ := by
    rw [coe_cycloChainIndex, coe_cycloChainIndex, map_cycloChain]
  rw [proj_map φ hchain x, hx N, AdjoinRoot.map_mk, hy N]

/-- **Coefficient surjectivity (Habiro, Lemma 3.1).** If `φ : R →+* R'` is surjective, then
`CycloCompletion.map φ S : CycloCompletion R S →+* CycloCompletion R' S` is surjective. -/
theorem map_surjective {φ : R →+* R'} (hφ : Function.Surjective φ) (S : Set ℕ) :
    Function.Surjective (map φ S) := by
  intro y
  -- Lift the successive polynomial quotients `(approxPoly y (N + 1) - approxPoly y N) / cycloChain`
  -- along `φ` and assemble their partial sums into a `cycloChain`-compatible sequence in `R[X]`.
  choose q' hq' using fun N : ℕ ↦ dvd_approxPoly_sub_of_le (Nat.le_succ N) y
  choose q hq using fun N : ℕ ↦ Polynomial.map_surjective φ hφ (q' N)
  let p : ℕ → R[X] := Nat.rec 0 fun N pN ↦ pN + cycloChain R S N * q N
  have hp_map : ∀ N : ℕ, (p N).map φ = approxPoly y N := by
    intro N
    induction N with
    | zero => simp [p]
    | succ N ih =>
      calc
        (p (N + 1)).map φ = (p N).map φ + (cycloChain R S N).map φ * (q N).map φ := by
          simp [p]
        _ = approxPoly y N + cycloChain R' S N * q' N := by
          rw [ih, map_cycloChain, hq N]
        _ = approxPoly y (N + 1) := by rw [← hq' N, add_sub_cancel]
  have hp_step : ∀ N : ℕ, cycloChain R S N ∣ p (N + 1) - p N := fun N ↦
    ⟨q N, by dsimp only [p]; ring⟩
  exact exists_map_eq_of_forall_mk_map_eq_proj hp_step fun N ↦ by rw [hp_map N, mk_approxPoly]

/-- An element `y` of `CycloCompletion R' S` lies in the image of `map φ S` exactly when its residue
modulo every member of the cofinal chain is the image of a polynomial over `R`. -/
theorem mem_range_map_iff {φ : R →+* R'} {S : Set ℕ} {y : CycloCompletion R' S} :
    y ∈ (map φ S).range ↔ ∀ N, ∃ p : R[X],
      AdjoinRoot.mk ((cycloChainIndex R' S N : cycloIndex R' S) : R'[X]) (p.map φ) =
        proj (cycloChainIndex R' S N) y := by
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨x, rfl⟩ N
    exact ⟨approxPoly x N, by rw [map_approxPoly, mk_approxPoly]⟩
  -- Over the image `φ.range`, whose inclusion is injective, the polynomials are compatible. An
  -- element over `φ.range` lifts to `R`.
  choose p hp using h
  have hφ : φ.range.subtype.comp φ.rangeRestrict = φ := RingHom.ext fun _ ↦ by simp
  have hmap (N : ℕ) : ((p N).map φ.rangeRestrict).map φ.range.subtype = (p N).map φ := by
    rw [Polynomial.map_map, hφ]
  have hcompat (N : ℕ) : cycloChain φ.range S N ∣
      (p (N + 1)).map φ.rangeRestrict - (p N).map φ.rangeRestrict := by
    have hmonic := cycloIndex.monic (cycloChainIndex φ.range S N)
    rw [coe_cycloChainIndex] at hmonic
    rw [← map_dvd_map _ φ.range.subtype_injective hmonic, map_cycloChain, Polynomial.map_sub, hmap,
      hmap, ← coe_cycloChainIndex]
    refine dvd_sub_of_mk_eq_proj ?_ (hp _) (hp _)
    simpa using cycloChain_dvd_cycloChain S (Nat.le_succ N)
  obtain ⟨z, rfl⟩ := exists_map_eq_of_forall_mk_map_eq_proj (φ := φ.range.subtype) (y := y)
    hcompat fun N ↦ by rw [hmap, hp]
  obtain ⟨x, rfl⟩ := map_surjective φ.rangeRestrict_surjective S z
  exact ⟨x, by rw [map_map, hφ]⟩

/-- If all multiples of `a : R'` lie in the image of `φ : R →+* R'`, then all multiples of `a` in
`CycloCompletion R' S` lie in the image of `map φ S`. -/
theorem algebraMap_mul_mem_range_map {φ : R →+* R'} {a : R'} (ha : ∀ c, a * c ∈ φ.range)
    {S : Set ℕ} (y : CycloCompletion R' S) :
    algebraMap R' (CycloCompletion R' S) a * y ∈ (map φ S).range := by
  -- The multiples by `a` of the polynomial approximants of `y` have coefficients in the image.
  refine mem_range_map_iff.2 fun N ↦ ?_
  obtain ⟨p, hp⟩ : ∃ p : R[X], p.map φ = C a * approxPoly y N :=
    (mem_lifts _).1 <| (lifts_iff_coeff_lifts _).2 fun n ↦ by simpa [coeff_C_mul] using ha _
  exact ⟨p, by rw [hp, map_mul, map_mul, mk_approxPoly, AlgHom.commutes, AdjoinRoot.algebraMap_eq,
    AdjoinRoot.mk_C]⟩

end InjectiveAndSurjective

section Kernel

variable {R R' : Type*} [CommRing R] [CommRing R']

/-- The ideal of `CycloCompletion R S` generated by the kernel of `φ : R →+* R'` lies in the kernel
of `map φ S`. -/
theorem map_ker_le_ker_map (φ : R →+* R') (S : Set ℕ) :
    (RingHom.ker φ).map (algebraMap R (CycloCompletion R S)) ≤ RingHom.ker (map φ S) :=
  Ideal.map_le_iff_le_comap.2 fun r hr ↦ by
    rw [Ideal.mem_comap, RingHom.mem_ker, map_algebraMap, RingHom.mem_ker.1 hr, map_zero]

/-- **Kernel of coefficient change.** If the kernel of `φ : R →+* R'` is finitely generated, the
kernel of `map φ S : CycloCompletion R S →+* CycloCompletion R' S` is the ideal generated by the
kernel of `φ`. -/
theorem ker_map {φ : R →+* R'} (hφ : (RingHom.ker φ).FG) (S : Set ℕ) :
    RingHom.ker (map φ S) = (RingHom.ker φ).map (algebraMap R (CycloCompletion R S)) := by
  refine le_antisymm (fun x hx ↦ ?_) (map_ker_le_ker_map φ S)
  obtain ⟨k, g, hg⟩ := Submodule.fg_iff_exists_fin_generating_family.1 hφ
  rw [Ideal.submodule_span_eq] at hg
  -- The approximants of `x` have coefficients in the kernel of `φ`, and so do the quotients `d N`
  -- of their successive differences by the chain.
  have ha (N : ℕ) : (approxPoly x N).map φ = 0 := by
    rw [map_approxPoly, RingHom.mem_ker.1 hx, approxPoly_zero_left]
  have hd (N : ℕ) : ∃ d : R[X], d.map φ = 0 ∧
      approxPoly x (N + 1) - approxPoly x N = cycloChain R S N * d := by
    obtain ⟨d, hd⟩ := dvd_approxPoly_sub_of_le N.le_succ x
    refine ⟨d, ?_, hd⟩
    have hm := cycloIndex.monic (cycloChainIndex R' S N)
    rw [coe_cycloChainIndex] at hm
    have h := congrArg (Polynomial.map φ) hd
    rw [Polynomial.map_sub, ha, ha, sub_zero, Polynomial.map_mul, map_cycloChain] at h
    exact hm.mul_right_eq_zero_iff.1 h.symm
  choose d hd0 hd using hd
  have hmem (N : ℕ) : d N ∈ Ideal.span (Set.range fun i ↦ C (g i)) := by
    rw [Set.range_comp' C g, ← Ideal.map_span, hg, ← Polynomial.ker_mapRingHom, RingHom.mem_ker]
    exact hd0 N
  choose b hb using fun N ↦ Ideal.mem_span_range_iff_exists_fun.1 (hmem N)
  -- So `x = ∑ i, g i * y i`, where `y i` sums the coefficients `b N i` of `g i` in the `d N`.
  have hy (i : Fin k) : ∃ y : CycloCompletion R S, ∀ N, proj (cycloChainIndex R S N) y =
      AdjoinRoot.mk _ (∑ M ∈ Finset.range N, cycloChain R S M * b M i) :=
    exists_proj_cycloChainIndex_eq_mk fun N ↦
      ⟨b N i, by rw [Finset.sum_range_succ, add_sub_cancel_left]⟩
  choose y hy using hy
  have hx' : x = ∑ i, algebraMap R _ (g i) * y i := by
    refine ext_of_cycloChain fun N ↦ ?_
    have key : approxPoly x N =
        ∑ i, C (g i) * ∑ M ∈ Finset.range N, cycloChain R S M * b M i := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm, ← sub_zero (approxPoly x N), ← approxPoly_zero x,
        ← Finset.sum_range_sub]
      refine Finset.sum_congr rfl fun M _ ↦ ?_
      rw [hd M, ← hb M, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [← mk_approxPoly x N, key, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_mul, map_mul, hy, ← fromPoly_C, proj_fromPoly]
  rw [hx']
  exact Ideal.sum_mem _ fun i _ ↦ Ideal.mul_mem_right _ _
    (Ideal.mem_map_of_mem _ (hg ▸ Ideal.subset_span ⟨i, rfl⟩))

/-- **Reduction of coefficients.** For a surjective `φ : R →+* R'` with finitely generated kernel,
coefficient change identifies the quotient of `CycloCompletion R S` by the ideal generated by the
kernel of `φ` with `CycloCompletion R' S`. -/
noncomputable def quotientEquivOfSurjective {φ : R →+* R'} (hφ : Function.Surjective φ)
    (hker : (RingHom.ker φ).FG) (S : Set ℕ) :
    CycloCompletion R S ⧸ (RingHom.ker φ).map (algebraMap R (CycloCompletion R S)) ≃+*
      CycloCompletion R' S :=
  (Ideal.quotEquivOfEq (ker_map hker S).symm).trans
    (RingHom.quotientKerEquivOfSurjective (map_surjective hφ S))

/-- The identification of `CycloCompletion R S ⧸ (ker φ)` with `CycloCompletion R' S` is induced
by coefficient change. -/
@[simp]
theorem quotientEquivOfSurjective_mk {φ : R →+* R'} (hφ : Function.Surjective φ)
    (hker : (RingHom.ker φ).FG) (S : Set ℕ) (x : CycloCompletion R S) :
    quotientEquivOfSurjective hφ hker S (Ideal.Quotient.mk _ x) = map φ S x := by
  simp [quotientEquivOfSurjective]

/-- The inverse identification sends the coefficient change of `x` to the class of `x`. -/
@[simp]
theorem quotientEquivOfSurjective_symm_map {φ : R →+* R'} (hφ : Function.Surjective φ)
    (hker : (RingHom.ker φ).FG) (S : Set ℕ) (x : CycloCompletion R S) :
    (quotientEquivOfSurjective hφ hker S).symm (map φ S x) = Ideal.Quotient.mk _ x := by
  rw [RingEquiv.symm_apply_eq, quotientEquivOfSurjective_mk]

end Kernel

end CycloCompletion

end TauCeti

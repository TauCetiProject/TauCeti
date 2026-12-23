/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.ExteriorPower.Basic
public import TauCeti.RingTheory.Kaehler.DeRham.InverseCartier

/-!
# Naturality of the inverse Cartier operator

For an `R`-algebra homomorphism `f : S →ₐ[R] T` between commutative `R`-algebras, the induced
de Rham morphism `KaehlerDeRham.map f : ⋀_S Ω[S⁄R] →ₐ[R] ⋀_T Ω[T⁄R]` commutes with the exterior
derivatives and therefore induces an `R`-algebra homomorphism on de Rham cohomology,
`KaehlerDeRham.cohomologyMap f`.

In prime characteristic `p`, this cohomology map intertwines the inverse Cartier operators:

`cohomologyMap f (inverseCartier p R S ω) = inverseCartier p R T (KaehlerDeRham.map f ω)`

(`TauCeti.KaehlerDeRham.cohomologyMap_inverseCartier`), and `KaehlerDeRham.map f` carries
logarithmic `n`-forms of `S` into logarithmic `n`-forms of `T`
(`TauCeti.KaehlerDeRham.map_mem_logarithmicForms`).

## Main definitions

* `TauCeti.KaehlerDeRham.cohomologyMap`: the `R`-algebra homomorphism on de Rham cohomology
  induced by an `R`-algebra homomorphism `f : S →ₐ[R] T`.

## Main results

* `TauCeti.KaehlerDeRham.cohomologyMap_mk`: `cohomologyMap f [z] = [map f z]`.
* `TauCeti.KaehlerDeRham.cohomologyMap_id`, `TauCeti.KaehlerDeRham.cohomologyMap_comp`:
  functoriality of `cohomologyMap`.
* `TauCeti.KaehlerDeRham.cohomologyMap_inverseCartier`: naturality of the inverse Cartier
  operator.
* `TauCeti.KaehlerDeRham.map_mem_logarithmicForms`: `KaehlerDeRham.map f` preserves logarithmic
  `n`-forms.

## References

* N. M. Katz, *Nilpotent connections and the monodromy theorem*, Publ. Math. IHÉS **39** (1970),
  §7.2.
* N. M. Katz, *Algebraic solutions of differential equations (`p`-curvature and the Hodge
  filtration)*, Invent. Math. **18** (1972), Theorem 2.1.1.
-/

public section

open KaehlerDifferential

namespace TauCeti.KaehlerDeRham

section CohomologyMap

variable {R S T U : Type*} [CommRing R] [CommRing S] [Algebra R S]
  [CommRing T] [Algebra R T] [CommRing U] [Algebra R U]

/-- `KaehlerDeRham.map f` sends cycles of `⋀_S Ω[S⁄R]` to cycles of `⋀_T Ω[T⁄R]`. -/
theorem map_mem_cycles (f : S →ₐ[R] T) {x : ExteriorAlgebra S Ω[S⁄R]}
    (hx : x ∈ (isDGAlgebra R S).cycles) :
    map f x ∈ (isDGAlgebra R T).cycles := by
  rw [IsDGAlgebra.mem_cycles] at hx ⊢
  rw [(map f).map_d, hx, map_zero]

/-- `KaehlerDeRham.map f` preserves exterior powers `⋀^n Ω`. -/
theorem map_mem_exteriorPower (f : S →ₐ[R] T) {n : ℕ} {x : ExteriorAlgebra S Ω[S⁄R]}
    (hx : x ∈ ⋀[S]^n Ω[S⁄R]) : map f x ∈ ⋀[T]^n Ω[T⁄R] := by
  induction hx using Submodule.pow_induction_on_left' with
  | algebraMap s =>
    rw [map_algebraMap]
    change algebraMap T (ExteriorAlgebra T Ω[T⁄R]) (f s) ∈
      (LinearMap.range (ExteriorAlgebra.ι T)) ^ 0
    rw [pow_zero]
    exact Submodule.algebraMap_mem _
  | add x y _ _ _ hx hy => simpa only [map_add] using add_mem hx hy
  | mem_mul m hm i x _ hx =>
    obtain ⟨ω, rfl⟩ := hm
    rw [map_mul, map_ι]
    change ExteriorAlgebra.ι T (KaehlerDifferential.mapSemilinear f ω) * map f x ∈
      (LinearMap.range (ExteriorAlgebra.ι T)) ^ (i + 1)
    rw [pow_succ']
    exact Submodule.mul_mem_mul (LinearMap.mem_range_self _ _) hx

/-- The restriction of `KaehlerDeRham.map f` to the subalgebra of cycles. -/
private noncomputable def cyclesMap (f : S →ₐ[R] T) :
    (isDGAlgebra R S).cycles →ₐ[R] (isDGAlgebra R T).cycles :=
  ((map f).toAlgHom.comp (isDGAlgebra R S).cycles.val).codRestrict
    (isDGAlgebra R T).cycles fun z ↦ map_mem_cycles f z.property

/-- The `R`-algebra homomorphism on de Rham cohomology induced by an `R`-algebra map
`f : S →ₐ[R] T`. -/
noncomputable def cohomologyMap (f : S →ₐ[R] T) :
    (isDGAlgebra R S).Cohomology →ₐ[R] (isDGAlgebra R T).Cohomology :=
  Ideal.Quotient.liftₐ (isDGAlgebra R S).boundaries.asIdeal
    ((Ideal.Quotient.mkₐ R (isDGAlgebra R T).boundaries.asIdeal).comp (cyclesMap f))
    (fun z hz ↦ by
      rw [TwoSidedIdeal.mem_asIdeal, IsDGAlgebra.mem_boundaries] at hz
      obtain ⟨y, hy⟩ := hz
      change Ideal.Quotient.mk (isDGAlgebra R T).boundaries.asIdeal
        ⟨map f z, map_mem_cycles f z.property⟩ = 0
      rw [IsDGAlgebra.quotientMk_eq_zero_iff, IsDGAlgebra.mem_boundaries]
      exact ⟨map f y, by rw [(map f).map_d, hy]⟩)

/-- `cohomologyMap f` acts on a cycle class `[z]` by `[map f z]`. -/
@[simp]
theorem cohomologyMap_mk (f : S →ₐ[R] T) (z : (isDGAlgebra R S).cycles) :
    cohomologyMap f (Ideal.Quotient.mk (isDGAlgebra R S).boundaries.asIdeal z) =
      Ideal.Quotient.mk (isDGAlgebra R T).boundaries.asIdeal
        ⟨map f z, map_mem_cycles f z.property⟩ := by
  rfl

/-- `cohomologyMap` preserves identities. -/
@[simp]
theorem cohomologyMap_id :
    cohomologyMap (AlgHom.id R S) = AlgHom.id R (isDGAlgebra R S).Cohomology := by
  ext c
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective c
  simp only [cohomologyMap_mk, AlgHom.id_apply]
  exact congrArg _ (Subtype.ext (by simp))

/-- `cohomologyMap` preserves composition. -/
theorem cohomologyMap_comp (g : T →ₐ[R] U) (f : S →ₐ[R] T) :
    cohomologyMap (g.comp f) = (cohomologyMap g).comp (cohomologyMap f) := by
  ext c
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective c
  simp only [cohomologyMap_mk, AlgHom.comp_apply]
  exact congrArg _ (Subtype.ext (by simp [map_comp]))

end CohomologyMap

section Naturality

variable (p : ℕ) [hp : Fact p.Prime] {R S T : Type*} [CommRing R] [CommRing S] [Algebra R S]
  [CommRing T] [Algebra R T] [CharP S p] [CharP T p]

/-- **Naturality of the inverse Cartier operator.** For every `R`-algebra homomorphism
`f : S →ₐ[R] T`, the induced cohomology map intertwines the inverse Cartier operators. -/
theorem cohomologyMap_comp_inverseCartier (f : S →ₐ[R] T) :
    (cohomologyMap f).toRingHom.comp (inverseCartier p R S) =
      (inverseCartier p R T).comp (map f).toAlgHom.toRingHom := by
  refine ringHom_ext (fun a ↦ ?_) (fun b ↦ ?_)
  · change cohomologyMap f (inverseCartier p R S (algebraMap S _ a)) =
      inverseCartier p R T (map f (algebraMap S _ a))
    rw [inverseCartier_algebraMap, cohomologyMap_mk]
    conv_rhs => rw [map_algebraMap, inverseCartier_algebraMap]
    refine congrArg _ (Subtype.ext ?_)
    change map f (algebraMap S _ (a ^ p)) = algebraMap T _ (f a ^ p)
    rw [map_algebraMap, map_pow]
  · change cohomologyMap f (inverseCartier p R S (ExteriorAlgebra.ι S (D R S b))) =
      inverseCartier p R T (map f (ExteriorAlgebra.ι S (D R S b)))
    rw [inverseCartier_ι_D, cohomologyMap_mk]
    conv_rhs => rw [map_ι, KaehlerDifferential.mapSemilinear_D, inverseCartier_ι_D]
    refine congrArg _ (Subtype.ext ?_)
    change map f (b ^ (p - 1) • ExteriorAlgebra.ι S (D R S b)) =
      f b ^ (p - 1) • ExteriorAlgebra.ι T (D R T (f b))
    rw [map_smul, map_pow, map_ι, KaehlerDifferential.mapSemilinear_D]

/-- Pointwise naturality of the inverse Cartier operator. -/
@[simp]
theorem cohomologyMap_inverseCartier (f : S →ₐ[R] T) (ω : ExteriorAlgebra S Ω[S⁄R]) :
    cohomologyMap f (inverseCartier p R S ω) = inverseCartier p R T (map f ω) :=
  RingHom.congr_fun (cohomologyMap_comp_inverseCartier p f) ω

/-- `KaehlerDeRham.map f` carries logarithmic `n`-forms of `S` into logarithmic `n`-forms of `T`. -/
theorem map_mem_logarithmicForms (f : S →ₐ[R] T) {n : ℕ} {ω : ExteriorAlgebra S Ω[S⁄R]}
    (hω : ω ∈ logarithmicForms p R S n) :
    map f ω ∈ logarithmicForms p R T n := by
  rw [mem_logarithmicForms_iff] at hω ⊢
  obtain ⟨hdeg, hcyc, hfix⟩ := hω
  refine ⟨map_mem_exteriorPower f hdeg, map_mem_cycles f hcyc, ?_⟩
  rw [← cohomologyMap_mk f ⟨ω, hcyc⟩, hfix, cohomologyMap_inverseCartier]

end Naturality

end TauCeti.KaehlerDeRham

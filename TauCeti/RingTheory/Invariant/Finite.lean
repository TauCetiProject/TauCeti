/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Invariant.Defs
public import Mathlib.RingTheory.Noetherian.Defs
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Localization.Integer
import Mathlib.RingTheory.Trace.Basic
import TauCeti.RingTheory.Invariant.Basic
import TauCeti.RingTheory.Localization.FiniteDimensional

/-!
# Finiteness and Noetherianity over a ring of invariants

Let a finite group `G` act on a commutative ring `A`, and let `R` be a commutative ring with a map
to `A` whose image contains the invariants of `G`. We show that `A` is a finite `R`-module in two
cases: if `A` is a domain and `R` is Noetherian, and if `A` is Noetherian and has an element of
trace `1`, for example because the order of `G` is invertible in `A`. In the second case `A` is even
a Noetherian `R`-module, and if `R → A` is injective, then `R` is Noetherian.

## The case of a domain over a Noetherian ring

Let `L` be the fraction field of `A` and `K` the fixed field of `G` in `L`, so that `L / K` is a
finite Galois extension. It has a basis `b i` in `A`, and the traces `Tr (a * b i)` of elements
`a : A` are invariants in `A`, hence come from `R`. So the coordinates of `a` in the dual basis for
the trace form come from `R`. Multiplication by a common denominator of the dual basis therefore
embeds `A` in a finitely generated `R`-module.

## The case of a Noetherian ring with an element of trace `1`

Let `y : A` be such that `∑ g, g • y = 1`. Here `A` need not be a domain, and `R` is not assumed to
be Noetherian. For an `R`-submodule `N` of `A`, let `L N` be the `A`-submodule of `G → A`
spanned by the functions `g ↦ g⁻¹ • n` with `n ∈ N`. The map `f ↦ ∑ g, g • (y * f g)` recovers `N`
from `L N`, so an ascending chain of submodules `N` is stationary because the chain of the `L N` is.

## Main results

* `TauCeti.Algebra.IsInvariant.moduleFinite`: `A` is a finite `R`-module, for a domain `A` and a
  Noetherian ring `R`.
* `TauCeti.Algebra.IsInvariant.isNoetherian_of_sum_smul_eq_one` and
  `TauCeti.Algebra.IsInvariant.isNoetherian_of_isUnit_card`: `A` is a Noetherian `R`-module, for a
  Noetherian ring `A` with an element of trace `1`, or in which the order of `G` is invertible.
* `TauCeti.Algebra.IsInvariant.isNoetherianRing_of_sum_smul_eq_one` and
  `TauCeti.Algebra.IsInvariant.isNoetherianRing_of_isUnit_card`: in the same cases, if `R → A` is
  injective, then `R` is Noetherian.

## References

* S. Montgomery, *Fixed rings of finite automorphism groups of associative rings*, Lecture Notes in
  Mathematics 818, 1980, for finiteness over fixed rings by means of the skew group ring of `G`
  over `A`. The module `G → A` above plays the role of the skew group ring.
-/

public section

open scoped nonZeroDivisors

namespace TauCeti.Algebra.IsInvariant

/-- The trace of an element of `A` over the fixed field of `G` in `L = Frac A` comes from `R`. -/
private theorem exists_algebraMap_eq_trace {R A G : Type*} [CommRing R]
    [CommRing A] [Algebra R A] [Group G] [Finite G] [MulSemiringAction G A]
    [Algebra.IsInvariant R A G] (L : Type*) [Field L] [Algebra A L] [IsFractionRing A L]
    [MulSemiringAction G L] [SMulDistribClass G A L] (a : A) :
    ∃ r : R, algebraMap A L (algebraMap R A r) =
      Algebra.trace (FixedPoints.subfield G L) L (algebraMap A L a) := by
  let K := FixedPoints.subfield G L
  choose g hg using FixedPoints.toAlgAut_surjective G L
  have ht : algebraMap A L (∑ σ : Gal(L/K), g σ • a) = Algebra.trace K L (algebraMap A L a) := by
    refine Eq.trans ?_ (trace_eq_sum_automorphisms (K := K) (algebraMap A L a)).symm
    rw [map_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [algebraMap.smul', ← DFunLike.congr_fun (hg σ), MulSemiringAction.toAlgAut_apply,
      MulSemiringAction.toAlgEquiv_apply]
  obtain ⟨r, hr⟩ := Algebra.IsInvariant.isInvariant (A := R) (G := G)
    (∑ σ : Gal(L/K), g σ • a) fun h ↦ IsFractionRing.injective A L <| by
      rw [algebraMap.smul', ht]
      rw [← Subfield.subtype_apply, ← FixedPoints.coe_algebraMap]
      exact smul_algebraMap h _
  exact ⟨r, by rw [hr, ht]⟩

/-- **Finiteness over a Noetherian ring of invariants.** Let a finite group `G` act on a domain `A`,
and let `A` be an algebra over a Noetherian ring `R` whose image contains every invariant of `G`.
Then `A` is a finite `R`-module. Neither faithfulness of the action, nor its compatibility with
`R`, nor integral closedness of `R` is assumed. -/
theorem moduleFinite (R A G : Type*) [CommRing R] [IsNoetherianRing R]
    [CommRing A] [IsDomain A] [Algebra R A] [Group G] [Finite G] [MulSemiringAction G A]
    [Algebra.IsInvariant R A G] : Module.Finite R A := by
  classical
  let L := FractionRing A
  let := IsFractionRing.mulSemiringAction G A L
  let K := FixedPoints.subfield G L
  have hspan := (span_range_algebraMap_eq_top (B := A) (L := L) K).ge
  let b := Module.Basis.ofSpan hspan
  have hb : Set.range b ⊆ Set.range (algebraMap A L) := Module.Basis.ofSpan_subset hspan
  choose c hc using fun i ↦ hb (Set.mem_range_self i)
  have := FiniteDimensional.fintypeBasisIndex b
  obtain ⟨s, hs⟩ := IsLocalization.exist_integer_multiples_of_finite A⁰ b.traceDual
  choose d hd using hs
  have := isNoetherian_span_of_finite R (Set.finite_range d)
  refine .of_injective (LinearMap.codRestrict (Submodule.span R (Set.range d))
    (LinearMap.mulLeft R (s : A)) fun a ↦ ?_) ?_
  · choose r hr using fun i ↦ exists_algebraMap_eq_trace (R := R) (G := G) L (a * c i)
    have hcoord i : (b.traceDual.repr (algebraMap A L a) i : L) =
        algebraMap A L (algebraMap R A (r i)) := by
      rw [Module.Basis.traceDual_repr_apply, Algebra.traceForm_apply, ← hc, ← map_mul, hr]
    have hsum : (s : A) * a = ∑ i, r i • d i := IsFractionRing.injective A L <| by
      rw [map_mul, ← b.traceDual.sum_repr (algebraMap A L a), Finset.mul_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Algebra.smul_def (r i), map_mul, hd, Subfield.smul_def, hcoord, smul_eq_mul,
        Algebra.smul_def (s : A), mul_left_comm]
    rw [LinearMap.mulLeft_apply, hsum]
    exact sum_mem fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · refine (LinearMap.injective_codRestrict_iff _).2 fun x y h ↦
      mul_left_cancel₀ (nonZeroDivisors.ne_zero s.property) ?_
    simpa only [LinearMap.mulLeft_apply] using h

/-- **Finiteness over the invariants of a tame action.** Let a finite group `G` act on a Noetherian
ring `A`, and let `A` be an algebra over a ring `R` whose image contains every invariant of `G`. If
some element of `A` has trace `1`, then `A` is a Noetherian `R`-module; in particular it is finite
over `R`. -/
theorem isNoetherian_of_sum_smul_eq_one (R A G : Type*) [CommRing R] [CommRing A]
    [IsNoetherianRing A] [Algebra R A] [Group G] [Fintype G] [MulSemiringAction G A]
    [Algebra.IsInvariant R A G] {y : A} (hy : ∑ g : G, g • y = 1) : IsNoetherian R A := by
  -- `L N` is the `A`-span of the functions `g ↦ g⁻¹ • n` on `G`, for `n ∈ N`.
  let L (N : Submodule R A) : Submodule A (G → A) :=
    Submodule.span A ((fun n g ↦ g⁻¹ • n) '' (N : Set A))
  -- The twisted trace `T` maps `g ↦ g⁻¹ • m` to `m`, and it maps `L N` into `N`.
  let T (f : G → A) : A := ∑ g : G, g • (y * f g)
  have hT (m : A) : T (fun g ↦ g⁻¹ • m) = m := by
    simp [T, smul_mul', ← Finset.sum_mul, hy]
  have hL (N : Submodule R A) (f) (hf : f ∈ L N) : ∀ a : A, T (a • f) ∈ N := by
    induction hf using Submodule.span_induction with
    | zero => simp [T]
    | add f f' _ _ hf hf' =>
      intro a
      simpa [T, mul_add, Finset.sum_add_distrib] using add_mem (hf a) (hf' a)
    | smul b f _ hf => exact fun a ↦ smul_smul a b f ▸ hf (a * b)
    | mem f hf =>
      obtain ⟨n, hn, rfl⟩ := hf
      intro a
      obtain ⟨r, hr⟩ := Algebra.IsInvariant.isInvariant (A := R) (G := G)
        _ (_root_.TauCeti.smul_sum_smul (G := G) · (y * a))
      have : T (a • fun g ↦ g⁻¹ • n) = r • n := by
        rw [Algebra.smul_def r, hr, Finset.sum_mul]
        simp [T, smul_mul', mul_assoc]
      exact this ▸ N.smul_mem r hn
  have hle {N N' : Submodule R A} (h : L N ≤ L N') : N ≤ N' := fun m hm ↦ by
    simpa [hT] using hL N' _ (h (Submodule.subset_span ⟨m, hm, rfl⟩)) 1
  have hmono : StrictMono L := Monotone.strictMono_of_injective
    (fun N N' h ↦ Submodule.span_mono (Set.image_mono h))
    fun N N' h ↦ le_antisymm (hle h.le) (hle h.ge)
  exact isNoetherian_iff.mpr hmono.wellFoundedGT

/-- Let a finite group `G` act on a Noetherian ring `A` in which some element has trace `1`. Then
the ring of invariants is Noetherian, and so is every subring `R` of `A` which contains it. -/
theorem isNoetherianRing_of_sum_smul_eq_one (R A G : Type*) [CommRing R] [CommRing A]
    [IsNoetherianRing A] [Algebra R A] [FaithfulSMul R A] [Group G] [Fintype G]
    [MulSemiringAction G A] [Algebra.IsInvariant R A G] {y : A} (hy : ∑ g : G, g • y = 1) :
    IsNoetherianRing R :=
  have := isNoetherian_of_sum_smul_eq_one R A G hy
  isNoetherian_of_injective (Algebra.linearMap R A) (FaithfulSMul.algebraMap_injective R A)

/-- Let a finite group `G` act on a Noetherian ring `A` in which the order of `G` is invertible, and
let `A` be an algebra over a ring `R` whose image contains every invariant of `G`. Then `A` is a
Noetherian `R`-module. Finiteness of `G` is not a separate hypothesis: if `G` is infinite, then
`Nat.card G = 0` is a unit only in the zero ring. -/
theorem isNoetherian_of_isUnit_card (R A G : Type*) [CommRing R] [CommRing A] [IsNoetherianRing A]
    [Algebra R A] [Group G] [MulSemiringAction G A] [Algebra.IsInvariant R A G]
    (hG : IsUnit (Nat.card G : A)) : IsNoetherian R A := by
  cases finite_or_infinite G
  swap
  · have : Subsingleton A := subsingleton_of_zero_eq_one (by simpa using hG)
    infer_instance
  cases nonempty_fintype G
  obtain ⟨y, hy⟩ := MulSemiringAction.exists_sum_smul_eq_one_of_isUnit_card
    (A := FixedPoints.subring A G) (B := A) (G := G)
    (isUnit_coe_fixedPoints_subring_iff.mp (by simpa using hG))
  exact isNoetherian_of_sum_smul_eq_one R A G hy

/-- Let a finite group `G` act on a Noetherian ring `A` in which the order of `G` is invertible.
Then the ring of invariants is Noetherian, and so is every subring `R` of `A` which contains it. -/
theorem isNoetherianRing_of_isUnit_card (R A G : Type*) [CommRing R] [CommRing A]
    [IsNoetherianRing A] [Algebra R A] [FaithfulSMul R A] [Group G]
    [MulSemiringAction G A] [Algebra.IsInvariant R A G] (hG : IsUnit (Nat.card G : A)) :
    IsNoetherianRing R :=
  have := isNoetherian_of_isUnit_card R A G hG
  isNoetherian_of_injective (Algebra.linearMap R A) (FaithfulSMul.algebraMap_injective R A)

end TauCeti.Algebra.IsInvariant

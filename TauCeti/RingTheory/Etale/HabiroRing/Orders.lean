/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Setoid.Partition
public import Mathlib.RingTheory.Idempotents
public import TauCeti.RingTheory.Etale.HabiroRing
import TauCeti.RingTheory.AdicCompletion.Basic

/-!
# The arithmetic Habiro ring on a set of orders

Let `R` be a formally étale `ℤ`-algebra. An element of the arithmetic Habiro ring
`TauCeti.arithmeticHabiroRing R` is a family of power series `f_m ∈ A_m(R)⟦x⟧`, one for every
positive order `m`, glued along the edges `m → p * m` for the primes `p`. For a set `S` of orders,
`TauCeti.arithmeticHabiroRingOn R S` is the ring of families indexed by `S`, glued along the edges
with both ends in `S`. For example, for `S` the orders coprime to an integer `γ` this is the Habiro
ring away from `γ`.

Forgetting the components outside `S` is a ring homomorphism
`TauCeti.arithmeticHabiroRing.restrictOrders S`. A family on `S` cannot be extended by zero in
general. This is possible if no edge that imposes a condition leaves `S`. Edges for a prime
invertible in `R` impose no condition, so the requirement is `TauCeti.IsGluingClosed R S`: for every
prime `p` that is not invertible in `R`, the orders `m` and `p * m` are both in `S` or both outside
`S`. Then the indicator family of `S` is an idempotent of the arithmetic Habiro ring, and a
partition of the orders into such sets decomposes the arithmetic Habiro ring as a product.

## Main definitions

* `TauCeti.arithmeticHabiroRingOn R S`: the ring of families on `S` glued along the edges in `S`.
* `TauCeti.arithmeticHabiroRing.restrictOrders S`, `TauCeti.arithmeticHabiroRingOn.restrict h`:
  restriction to a set of orders, and to a smaller set of orders.
* `TauCeti.IsGluingClosed R S`: no edge at a prime that is not invertible in `R` leaves or enters
  `S`.
* `TauCeti.arithmeticHabiroRing.extendByZero hS`: extension by zero from a gluing-closed set.
* `TauCeti.arithmeticHabiroRing.orderIndicator hS`: the indicator family of a gluing-closed set.
* `TauCeti.arithmeticHabiroRing.piEquivOfPartition hS hcl`: the decomposition of the arithmetic
  Habiro ring as a product, for a partition of the orders into gluing-closed sets.

## Main results

* `TauCeti.mem_arithmeticHabiroRingOn_iff`: membership is the system of gluing equations in `S`.
* `TauCeti.mem_arithmeticHabiroRingOn_iff_forall_prime_not_isUnit`: primes invertible in `R` can be
  left out.
* `TauCeti.arithmeticHabiroRing.orderIndicator_mul`: multiplication by the indicator of `S` is
  restriction to `S` followed by extension by zero.
* `TauCeti.arithmeticHabiroRing.orthogonalIdempotents_orderIndicator`: the indicators of the parts
  of a partition into gluing-closed sets are orthogonal idempotents.

## References

* S. Garoufalidis, P. Scholze, C. Wheeler and D. Zagier, *The Habiro ring of a number field*,
  arXiv:2412.04241v2 (2025), Definition 1.1 and Remark 1.2, pp. 6–7.
-/

public section

open Polynomial Ideal

namespace TauCeti

open DeltaRing

section On

variable (R : Type*) [CommRing R] [Algebra.FormallyEtale ℤ R] (S : Set ℕ+)

/-- The **arithmetic Habiro ring on a set `S` of orders**: the families `(f_m)` in
`∏_{m ∈ S} A_m(R)⟦x⟧` which satisfy the gluing equations of `arithmeticHabiroRing R` for all edges
`m → n = p * m` with `m` and `n` in `S`. See `mem_arithmeticHabiroRingOn_iff`. -/
noncomputable def arithmeticHabiroRingOn :
    Subring (∀ m : S, PowerSeries (AdjoinRoot (cyclotomic ((m : ℕ+) : ℕ) R))) :=
  ⨅ (p : ℕ) (_ : Fact p.Prime) (m : S) (n : S) (h : ((n : ℕ+) : ℕ) = p * (m : ℕ+)),
    RingHom.eqLocus
      (((cyclotomicReexpand (AdicCompletion (span {(p : R)}) R) p h).toRingHom.comp
        (PowerSeries.map (AdjoinRoot.map (algebraMap R _) _ _
          (map_cyclotomic ((m : ℕ+) : ℕ) _).symm.dvd))).comp (Pi.evalRingHom _ m))
      (((PowerSeries.map (AdjoinRoot.map (isFrobeniusLift_id_int.completedEtaleFrobenius R) _ _
          (map_cyclotomic ((n : ℕ+) : ℕ) _).symm.dvd)).comp
        (PowerSeries.map (AdjoinRoot.map (algebraMap R (AdicCompletion (span {(p : R)}) R)) _ _
          (map_cyclotomic ((n : ℕ+) : ℕ) _).symm.dvd))).comp (Pi.evalRingHom _ n))

variable {R S}

/-- **The gluing equations on `S`.** A family on `S` belongs to `arithmeticHabiroRingOn R S` exactly
when for every prime `p` and every edge `m → n = p * m` between orders in `S` the re-expansion of
its component of order `m` is the Frobenius twist of its component of order `n`, over the `p`-adic
completion of `R`. -/
theorem mem_arithmeticHabiroRingOn_iff
    {f : ∀ m : S, PowerSeries (AdjoinRoot (cyclotomic ((m : ℕ+) : ℕ) R))} :
    f ∈ arithmeticHabiroRingOn R S ↔
      ∀ (p : ℕ) [Fact p.Prime] ⦃m n : S⦄ (h : ((n : ℕ+) : ℕ) = p * (m : ℕ+)),
        cyclotomicReexpand (AdicCompletion (span {(p : R)}) R) p h
            (PowerSeries.map (AdjoinRoot.map (algebraMap R _) _ _
              (map_cyclotomic ((m : ℕ+) : ℕ) _).symm.dvd) (f m)) =
          PowerSeries.map (AdjoinRoot.map (isFrobeniusLift_id_int.completedEtaleFrobenius R) _ _
              (map_cyclotomic ((n : ℕ+) : ℕ) _).symm.dvd)
            (PowerSeries.map (AdjoinRoot.map (algebraMap R (AdicCompletion (span {(p : R)}) R)) _ _
              (map_cyclotomic ((n : ℕ+) : ℕ) _).symm.dvd) (f n)) := by
  simp only [arithmeticHabiroRingOn, Subring.mem_iInf, RingHom.mem_eqLocus, RingHom.comp_apply,
    AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Pi.evalRingHom_apply]

/-- A prime `p` that is invertible in `R` imposes no gluing condition on a family on `S`, as the
`p`-adic completion of `R` is then zero. -/
theorem mem_arithmeticHabiroRingOn_iff_forall_prime_not_isUnit
    {f : ∀ m : S, PowerSeries (AdjoinRoot (cyclotomic ((m : ℕ+) : ℕ) R))} :
    f ∈ arithmeticHabiroRingOn R S ↔
      ∀ (p : ℕ) [Fact p.Prime] ⦃m n : S⦄ (h : ((n : ℕ+) : ℕ) = p * (m : ℕ+)), ¬IsUnit (p : R) →
        cyclotomicReexpand (AdicCompletion (span {(p : R)}) R) p h
            (PowerSeries.map (AdjoinRoot.map (algebraMap R _) _ _
              (map_cyclotomic ((m : ℕ+) : ℕ) _).symm.dvd) (f m)) =
          PowerSeries.map (AdjoinRoot.map (isFrobeniusLift_id_int.completedEtaleFrobenius R) _ _
              (map_cyclotomic ((n : ℕ+) : ℕ) _).symm.dvd)
            (PowerSeries.map (AdjoinRoot.map (algebraMap R (AdicCompletion (span {(p : R)}) R)) _ _
              (map_cyclotomic ((n : ℕ+) : ℕ) _).symm.dvd) (f n)) := by
  refine mem_arithmeticHabiroRingOn_iff.trans
    ⟨fun hf p _ m n h _ ↦ hf p h, fun hf p _ m n h ↦ ?_⟩
  by_cases hu : IsUnit (p : R)
  · have := subsingleton_powerSeries_adjoinRoot_cyclotomic_adicCompletion hu (n : ℕ+)
    exact Subsingleton.elim _ _
  · exact hf p h hu

end On

variable {R : Type*} [CommRing R] [Algebra.FormallyEtale ℤ R] {S T : Set ℕ+}

namespace arithmeticHabiroRingOn

/-- The **component of order `m ∈ S`** of an element of the arithmetic Habiro ring on `S`, its
Taylor expansion at `ζ_m`. -/
noncomputable def taylor (m : S) :
    arithmeticHabiroRingOn R S →+* PowerSeries (AdjoinRoot (cyclotomic ((m : ℕ+) : ℕ) R)) :=
  (Pi.evalRingHom _ m).comp (arithmeticHabiroRingOn R S).subtype

@[simp]
theorem taylor_apply (m : S) (f : arithmeticHabiroRingOn R S) : taylor m f = f.val m :=
  (rfl)

/-- An element of the arithmetic Habiro ring on `S` is determined by its components. -/
@[ext]
theorem ext {f g : arithmeticHabiroRingOn R S} (h : ∀ m, taylor m f = taylor m g) : f = g :=
  Subtype.ext (funext fun m ↦ by simpa using h m)

/-- **Restriction to a smaller set of orders** `S ⊆ T`. It forgets the components outside `S`, and
with them the gluing equations of the edges that leave or enter `S`. -/
noncomputable def restrict (h : S ⊆ T) :
    arithmeticHabiroRingOn R T →+* arithmeticHabiroRingOn R S :=
  (RingHom.pi fun m : S ↦ (Pi.evalRingHom _ (Set.inclusion h m)).comp
    (arithmeticHabiroRingOn R T).subtype).codRestrict _ fun f ↦
      mem_arithmeticHabiroRingOn_iff.mpr fun p _ m n hmn ↦
        mem_arithmeticHabiroRingOn_iff.mp f.prop p (m := Set.inclusion h m)
          (n := Set.inclusion h n) hmn

@[simp]
theorem restrict_apply (h : S ⊆ T) (f : arithmeticHabiroRingOn R T) (m : S) :
    (restrict h f).val m = f.val (Set.inclusion h m) :=
  (rfl)

end arithmeticHabiroRingOn

/-- A set `S` of orders is **gluing-closed** for `R` if for every prime `p` that is not invertible
in `R`, an order `m` belongs to `S` exactly when `p * m` does. So no edge that imposes a gluing
condition over `R` leaves or enters `S`. -/
def IsGluingClosed (R : Type*) [CommRing R] (S : Set ℕ+) : Prop :=
  ∀ ⦃p : ℕ⦄, p.Prime → ¬IsUnit (p : R) → ∀ ⦃m n : ℕ+⦄, (n : ℕ) = p * m → (n ∈ S ↔ m ∈ S)

theorem isGluingClosed_iff {R : Type*} [CommRing R] {S : Set ℕ+} :
    IsGluingClosed R S ↔ ∀ ⦃p : ℕ⦄, p.Prime → ¬IsUnit (p : R) → ∀ ⦃m n : ℕ+⦄,
      (n : ℕ) = p * m → (n ∈ S ↔ m ∈ S) :=
  Iff.rfl

namespace arithmeticHabiroRing

variable (R S) in
/-- **Restriction to a set `S` of orders**: it forgets the components outside `S`. -/
noncomputable def restrictOrders : arithmeticHabiroRing R →+* arithmeticHabiroRingOn R S :=
  (RingHom.pi fun m : S ↦ (Pi.evalRingHom _ (m : ℕ+)).comp
    (arithmeticHabiroRing R).subtype).codRestrict _ fun f ↦
      mem_arithmeticHabiroRingOn_iff.mpr fun p _ m n hmn ↦ by
        simpa only [TaylorProduct.map_apply, RingHom.pi_apply, RingHom.comp_apply,
          Pi.evalRingHom_apply, Subring.subtype_apply] using
            mem_arithmeticHabiroRing_iff.mp f.prop p hmn

@[simp]
theorem restrictOrders_apply (f : arithmeticHabiroRing R) (m : S) :
    (restrictOrders R S f).val m = f.val m :=
  (rfl)

@[simp]
theorem restrict_restrictOrders (h : S ⊆ T) (f : arithmeticHabiroRing R) :
    arithmeticHabiroRingOn.restrict h (restrictOrders R T f) = restrictOrders R S f :=
  (rfl)

/-- **Gluing along a partition.** Let the sets `s i` form a partition of the orders into
gluing-closed sets. A family is in the arithmetic Habiro ring if its restriction to each `s i` is
in the arithmetic Habiro ring on `s i`. -/
theorem _root_.TauCeti.mem_arithmeticHabiroRing_of_partition {ι : Type*} {s : ι → Set ℕ+}
    (hs : IndexedPartition s) (hcl : ∀ i, IsGluingClosed R (s i)) {f : TaylorProduct R}
    (hf : ∀ i, (fun m : s i ↦ f m) ∈ arithmeticHabiroRingOn R (s i)) :
    f ∈ arithmeticHabiroRing R := by
  rw [mem_arithmeticHabiroRing_iff_forall_prime_not_isUnit]
  intro p hp m n h hu
  have hn := (hcl (hs.index m) hp.out hu h).mpr (hs.mem_index m)
  simpa only [TaylorProduct.map_apply] using
    mem_arithmeticHabiroRingOn_iff.mp (hf (hs.index m)) p (m := ⟨m, hs.mem_index m⟩)
      (n := ⟨n, hn⟩) h

/-- **Decomposition along a partition.** For a partition of the orders into gluing-closed sets
`s i`, restriction to the `s i` identifies the arithmetic Habiro ring with the product of the
arithmetic Habiro rings on the `s i`. -/
noncomputable def piEquivOfPartition {ι : Type*} {s : ι → Set ℕ+} (hs : IndexedPartition s)
    (hcl : ∀ i, IsGluingClosed R (s i)) :
    arithmeticHabiroRing R ≃+* ∀ i, arithmeticHabiroRingOn R (s i) :=
  { RingHom.pi fun i ↦ restrictOrders R (s i) with
    invFun := fun f ↦ ⟨fun m ↦ (f (hs.index m)).val ⟨m, hs.mem_index m⟩,
      mem_arithmeticHabiroRing_of_partition hs hcl fun i ↦ by
        convert (f i).prop with m
        obtain ⟨m, hm⟩ := m
        obtain rfl := hs.mem_iff_index_eq.mp hm
        rfl⟩
    left_inv := fun f ↦ rfl
    right_inv := fun f ↦ by
      funext i
      ext m : 1
      obtain ⟨m, hm⟩ := m
      obtain rfl := hs.mem_iff_index_eq.mp hm
      rfl }

@[simp]
theorem piEquivOfPartition_apply {ι : Type*} {s : ι → Set ℕ+} (hs : IndexedPartition s)
    (hcl : ∀ i, IsGluingClosed R (s i)) (f : arithmeticHabiroRing R) (i : ι) :
    piEquivOfPartition hs hcl f i = restrictOrders R (s i) f :=
  (rfl)

@[simp]
theorem piEquivOfPartition_symm_apply {ι : Type*} {s : ι → Set ℕ+} (hs : IndexedPartition s)
    (hcl : ∀ i, IsGluingClosed R (s i)) (f : ∀ i, arithmeticHabiroRingOn R (s i)) (m : ℕ+) :
    ((piEquivOfPartition hs hcl).symm f).val m = (f (hs.index m)).val ⟨m, hs.mem_index m⟩ :=
  (rfl)

section ExtendByZero

open Classical in
/-- **Extension by zero.** A family on a gluing-closed set `S` of orders, extended by zero to all
orders, satisfies all gluing equations. The extension preserves sums and products, and it sends `1`
to the indicator family `orderIndicator hS` of `S`. -/
noncomputable def extendByZero (hS : IsGluingClosed R S) :
    arithmeticHabiroRingOn R S →ₙ+* arithmeticHabiroRing R where
  toFun f := ⟨fun m ↦ if h : m ∈ S then f.val ⟨m, h⟩ else 0, by
    rw [mem_arithmeticHabiroRing_iff_forall_prime_not_isUnit]
    intro p hp m n h hu
    simp only [TaylorProduct.map_apply]
    by_cases hm : m ∈ S
    · have hn := (hS hp.out hu h).mpr hm
      rw [dite_eq_left hm, dite_eq_left hn]
      exact mem_arithmeticHabiroRingOn_iff.mp f.prop p (m := ⟨m, hm⟩) (n := ⟨n, hn⟩) h
    · rw [dite_eq_right hm, dite_eq_right (mt (hS hp.out hu h).mp hm)]
      simp only [map_zero]⟩
  map_mul' f g := Subtype.ext <| funext fun m ↦ by
    by_cases h : m ∈ S <;> simp [h]
  map_zero' := Subtype.ext <| funext fun m ↦ by
    by_cases h : m ∈ S <;> simp [h]
  map_add' f g := Subtype.ext <| funext fun m ↦ by
    by_cases h : m ∈ S <;> simp [h]

@[simp]
theorem extendByZero_apply_of_mem (hS : IsGluingClosed R S) (f : arithmeticHabiroRingOn R S)
    {m : ℕ+} (hm : m ∈ S) : (extendByZero hS f).val m = f.val ⟨m, hm⟩ :=
  dite_eq_left hm

@[simp]
theorem extendByZero_apply_of_notMem (hS : IsGluingClosed R S) (f : arithmeticHabiroRingOn R S)
    {m : ℕ+} (hm : m ∉ S) : (extendByZero hS f).val m = 0 :=
  dite_eq_right hm

/-- Extension by zero is a section of restriction. -/
@[simp]
theorem restrictOrders_extendByZero (hS : IsGluingClosed R S) (f : arithmeticHabiroRingOn R S) :
    restrictOrders R S (extendByZero hS f) = f :=
  arithmeticHabiroRingOn.ext fun m ↦ by simp

/-- The restriction to a gluing-closed set of orders is surjective: a family on such a set extends
to all orders. -/
theorem restrictOrders_surjective (hS : IsGluingClosed R S) :
    Function.Surjective (restrictOrders R S) :=
  fun f ↦ ⟨extendByZero hS f, restrictOrders_extendByZero hS f⟩

/-- The **indicator family** of a gluing-closed set `S` of orders: the element of the arithmetic
Habiro ring with component `1` in the orders in `S` and `0` in the others. -/
noncomputable def orderIndicator (hS : IsGluingClosed R S) : arithmeticHabiroRing R :=
  extendByZero hS 1

@[simp]
theorem extendByZero_one (hS : IsGluingClosed R S) : extendByZero hS 1 = orderIndicator hS :=
  (rfl)

@[simp]
theorem orderIndicator_apply_of_mem (hS : IsGluingClosed R S) {m : ℕ+} (hm : m ∈ S) :
    (orderIndicator hS).val m = 1 :=
  extendByZero_apply_of_mem hS 1 hm

@[simp]
theorem orderIndicator_apply_of_notMem (hS : IsGluingClosed R S) {m : ℕ+} (hm : m ∉ S) :
    (orderIndicator hS).val m = 0 :=
  extendByZero_apply_of_notMem hS 1 hm

/-- The indicator family of `S` restricts to `1` on `S`. -/
@[simp]
theorem restrictOrders_orderIndicator (hS : IsGluingClosed R S) :
    restrictOrders R S (orderIndicator hS) = 1 :=
  restrictOrders_extendByZero hS 1

/-- Multiplication by the indicator family of `S` keeps the components in `S` and replaces the
others by zero. -/
theorem orderIndicator_mul (hS : IsGluingClosed R S) (f : arithmeticHabiroRing R) :
    orderIndicator hS * f = extendByZero hS (restrictOrders R S f) := by
  refine Subtype.ext (funext fun m ↦ ?_)
  rw [Subring.coe_mul, Pi.mul_apply]
  by_cases hm : m ∈ S
  · rw [orderIndicator_apply_of_mem hS hm, extendByZero_apply_of_mem hS _ hm, one_mul,
      restrictOrders_apply]
  · rw [orderIndicator_apply_of_notMem hS hm, extendByZero_apply_of_notMem hS _ hm, zero_mul]

theorem isIdempotentElem_orderIndicator (hS : IsGluingClosed R S) :
    IsIdempotentElem (orderIndicator hS) := by
  rw [IsIdempotentElem, orderIndicator, ← map_mul, one_mul]

/-- The indicator families of disjoint gluing-closed sets are orthogonal. -/
theorem orderIndicator_mul_orderIndicator_of_disjoint (hS : IsGluingClosed R S)
    (hT : IsGluingClosed R T) (h : Disjoint S T) : orderIndicator hS * orderIndicator hT = 0 := by
  refine Subtype.ext (funext fun m ↦ ?_)
  rw [Subring.coe_mul, Pi.mul_apply, Subring.coe_zero, Pi.zero_apply]
  by_cases hm : m ∈ S
  · rw [orderIndicator_apply_of_notMem hT (h.notMem_of_mem_left hm), mul_zero]
  · rw [orderIndicator_apply_of_notMem hS hm, zero_mul]

/-- The indicator families of pairwise disjoint gluing-closed sets, such as the parts of a
partition, are orthogonal idempotents. -/
theorem orthogonalIdempotents_orderIndicator {ι : Type*} {s : ι → Set ℕ+}
    (hs : Pairwise fun i j ↦ Disjoint (s i) (s j)) (hcl : ∀ i, IsGluingClosed R (s i)) :
    OrthogonalIdempotents fun i ↦ orderIndicator (hcl i) where
  idem i := isIdempotentElem_orderIndicator (hcl i)
  ortho i j hij := orderIndicator_mul_orderIndicator_of_disjoint (hcl i) (hcl j) (hs hij)

/-- Over a nonzero ring, the indicator family of `S` vanishes only if `S` is empty. -/
theorem orderIndicator_eq_zero_iff [Nontrivial R] (hS : IsGluingClosed R S) :
    orderIndicator hS = 0 ↔ S = ∅ := by
  refine ⟨fun h ↦ Set.eq_empty_of_forall_notMem fun m hm ↦ ?_, fun h ↦ ?_⟩
  · have := (AdjoinRoot.nontrivial_iff_of_monic (cyclotomic.monic (m : ℕ) R)).2
      (degree_cyclotomic_pos _ R m.pos)
    exact one_ne_zero ((orderIndicator_apply_of_mem hS hm).symm.trans congr(($h).val m))
  · exact Subtype.ext <| funext fun m ↦ orderIndicator_apply_of_notMem hS (by simp [h])

/-- Over a nonzero ring, the indicator family of `S` is `1` only if `S` contains all orders. -/
theorem orderIndicator_eq_one_iff [Nontrivial R] (hS : IsGluingClosed R S) :
    orderIndicator hS = 1 ↔ S = Set.univ := by
  refine ⟨fun h ↦ Set.eq_univ_of_forall fun m ↦ ?_, fun h ↦ ?_⟩
  · by_contra hm
    have := (AdjoinRoot.nontrivial_iff_of_monic (cyclotomic.monic (m : ℕ) R)).2
      (degree_cyclotomic_pos _ R m.pos)
    exact zero_ne_one ((orderIndicator_apply_of_notMem hS hm).symm.trans congr(($h).val m))
  · exact Subtype.ext <| funext fun m ↦ orderIndicator_apply_of_mem hS (by simp [h])

end ExtendByZero

end arithmeticHabiroRing

end TauCeti

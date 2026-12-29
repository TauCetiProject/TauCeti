/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Ring.Aut
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.FieldTheory.Perfect
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import TauCeti.Algebra.Group.Hom.TwistedNorm.Basic
public import TauCeti.Algebra.Algebra.Equiv
public import TauCeti.Algebra.Algebra.Subalgebra.Equalizer
public import TauCeti.RepresentationTheory.Cyclic.Affine
public import TauCeti.RingTheory.TensorProduct.Twist
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import TauCeti.Algebra.BigOperators.Finset.Periodic
import TauCeti.Data.ZMod.FinEquiv
import TauCeti.Data.ZMod.Periodic
import TauCeti.Data.ZMod.Pow

/-!
# The Tate diagonal of a ring with an automorphism of prime period, and Tate characters

Let `σ` be a ring automorphism of a commutative ring `A` and `p` a natural number. The cyclic
transfer and cyclic norm of `a : A` are
`Tr a = a + σ a + ⋯ + σ^(p-1) a` and `Nm a = a * σ a * ⋯ * σ^(p-1) a`.
When `σ ^ p = 1` both take values in the fixed subring `A^σ`, here Mathlib's equalizer
`(σ : A →+* A).eqLocus (RingHom.id A)`, and the transfer values form an ideal of `A^σ`, the
transfer ideal.

The norm is multiplicative but not additive. The main result is that, for `p` prime, its
additive defect `Nm (a + b) - Nm a - Nm b` is a transfer. Expanding the product gives one term
for each function `ZMod p → Bool` recording which factors come from `a`. The two constant
functions give `Nm a` and `Nm b`. Rotation by `ZMod p` acts freely on the other functions, as
`p` is prime, and the terms over each orbit sum to a transfer. Hence `a ↦ [Nm a]` is a unital ring
homomorphism `A → A^σ / Tr(A)`, the Tate diagonal, and it is the unique ring homomorphism with
these values. No characteristic hypothesis on `A` is needed: `p` lies in the transfer ideal,
since `p * b = Tr b` for every fixed `b`, so the quotient is an `𝔽_p`-algebra, possibly zero.

If `A` is an algebra over a commutative semiring `R` and `σ` is an `R`-algebra automorphism, the
fixed subring is the equalizer `AlgHom.equalizer σ (AlgHom.id R A)`, so the quotient
`A^σ / Tr(A)` is an `R`-algebra. The Tate diagonal then satisfies the Frobenius scalar law
`Δ (r • a) = r ^ p • Δ a`, so it is in general not `R`-linear; it is semilinear for the `p`-th
power map of `R` when that map is a ring endomorphism. An `R`-algebra homomorphism `f` with
`f ∘ σ = τ ∘ f` induces an `R`-algebra homomorphism of the quotients commuting with the Tate
diagonals (`AlgHom.tateQuotientMap`).

Now let `σ` be a `k`-algebra automorphism of a `k`-algebra `A`. When the `p`-th power map of `k`
is a ring endomorphism `φ`, for instance when `k` has characteristic `p`, the Tate diagonal is
`φ`-semilinear, so by the universal property `TauCeti.AlgebraTwist.lift` it induces a
`k`-algebra homomorphism `A^(φ) → A^σ / Tr(A)` out of the twist `A^(φ) = k ⊗_{k,φ} A`. Given
moreover a form, an `R`-algebra `A₀` with `A = k ⊗[R] A₀` and an `R`-algebra endomorphism `ψ` of
`k` which is the `p`-th power map (such as `FiniteField.frobeniusAlgHom (ZMod p) k`), the twist
is identified with `A`, and the Tate diagonal is linearized to the unique `k`-algebra
homomorphism `L : A → A^σ / Tr(A)` with `L ∘ (ψ ⊗ id) = Δ`. It sends `λ ⊗ a` to `λ • Δ (1 ⊗ a)`,
and for invertible `ψ`, as for a perfect `k`, it is `Δ ∘ (ψ⁻¹ ⊗ id)`: inverse Frobenius is
applied on the source. The automorphism `σ` need not come from `A₀`. For trivial `σ` on `k[x]`
with the form `𝔽_p[x]`, the linearized Tate diagonal fixes the scalars and sends `x` to the
class of `x ^ p`; it is not the identity.

For trivial `σ` the Tate diagonal is `a ↦ a ^ p` modulo `p`. For complex conjugation on `ℤ[i]`
and `p = 2` the fixed subring is `ℤ`, the transfer ideal is `2ℤ`, and the Tate diagonal sends
`a + b i` to `a² + b² ≡ a + b mod 2`.

The Tate diagonal controls characters. Let `κ` be a perfect ring of characteristic `p`, and `S`
a subring of `A^σ` containing every norm and transfer. A ring homomorphism `χ : S →+* κ` killing
transfers extends to `A` by `a ↦ (χ (Nm a))^(1/p)`. If `κ` is a domain this is the only
extension: any extension kills transfers, so its `p` translates by powers of `σ` sum to zero, and
Dedekind's linear independence of characters forces it to be invariant under `σ`. For `S = A^σ`
this gives a bijection between the `σ`-invariant characters of `A` and the characters of
`A^σ / Tr(A)`, inverse to restriction.

## Main definitions

* `RingEquiv.cyclicTransfer σ p`: the additive map `a ↦ ∑ i < p, σ^i a`, the cyclic norm
  `AddEquiv.cyclicNormHom` of the underlying additive automorphism.
* `RingEquiv.cyclicNorm σ p`: the multiplicative map `a ↦ ∏ i < p, σ^i a`, the twisted norm
  `MonoidHom.twistedNorm` of `σ` bundled as a monoid homomorphism.
* `RingEquiv.transferIdeal σ p`: the ideal of the fixed subring generated by transfers.
* `RingEquiv.tateDiagonal σ hσ`: for `p` prime and `σ ^ p = 1`, the ring homomorphism
  `A → A^σ / Tr(A)` sending `a` to the class of `Nm a`.
* `RingHom.tateQuotientMap`: the map of invariants modulo transfers induced by an equivariant
  ring homomorphism.
* `RingEquiv.tateCharacterExtension σ hσ hNorm hTransfer χ hχ`: the ring homomorphism
  `a ↦ (χ (Nm a))^(1/p)` extending a transfer-killing character `χ` to `A`, with its
  `R`-algebra form `RingEquiv.tateCharacterAlgExtension` for an `R`-linear character.
* `RingEquiv.tateQuotientRingHomEquiv σ hσ`: the bijection between `σ`-invariant ring
  homomorphisms `A →+* κ` and ring homomorphisms `A^σ / Tr(A) →+* κ`.
* `AlgEquiv.twistTateDiagonal`: for a `k`-algebra automorphism `σ`, the `k`-algebra homomorphism
  `A^(φ) →ₐ[k] A^σ / Tr(A)` induced by the Tate diagonal on the twist along the `p`-th power
  map `φ`.
* `AlgEquiv.tateDiagonal σ hσ`: for an `R`-algebra automorphism `σ` with `σ ^ p = 1`, the Tate
  diagonal `A →+* A^σ / Tr(A)` into the `R`-algebra `A^σ / Tr(A)`, with the transfer ideal
  `AlgEquiv.transferIdeal σ p`.
* `AlgEquiv.linearizedTateDiagonal`: the linearization of the Tate diagonal along a form `A₀`.

## Main results

* `RingEquiv.exists_cyclicNorm_add_eq`: for `p` prime and `σ ^ p = 1`,
  `Nm (a + b) = Nm a + Nm b + Tr c` for some `c`.
* `RingEquiv.mem_ker_cyclicRep_applyAsHom_sub_iff`, `RingEquiv.mem_range_cyclicRep_norm_iff`:
  in the cyclic representation `AddEquiv.cyclicRep` of `σ`, the fixed points of the generator
  are the fixed subring, and the norms are the transfers.
* `RingEquiv.mem_transferIdeal_iff`: the transfer ideal is exactly the set of transfers.
* `RingEquiv.existsUnique_ringHom_mk_cyclicNorm`: the Tate diagonal is the unique ring
  homomorphism `A → A^σ / Tr(A)` sending `a` to the class of `Nm a`.
* `RingHom.tateQuotientMap_tateDiagonal`: equivariant ring homomorphisms commute with the Tate
  diagonal.
* `AlgEquiv.tateDiagonal_smul`: for an `R`-algebra automorphism `σ`, the Frobenius scalar law
  `Δ (r • a) = r ^ p • Δ a`.
* `AlgEquiv.eq_linearizedTateDiagonal_iff`: the linearized Tate diagonal is the unique `k`-algebra
  homomorphism `L` with `L ∘ (ψ ⊗ id) = Δ`; for invertible `ψ` it is `Δ ∘ (ψ⁻¹ ⊗ id)`
  (`AlgEquiv.linearizedTateDiagonal_apply_of_algEquiv`).
* `AlgEquiv.linearizedTateDiagonal_tmul_of_apply_eq`: on a `σ`-fixed element `1 ⊗ a` of the form,
  the linearized Tate diagonal is the `p`-th power.
* `RingHom.map_apply_eq_of_map_cyclicTransfer_eq_zero`: for `p` prime and `σ ^ p = 1`, a ring
  homomorphism to a domain killing every transfer is invariant under `σ`.
* `RingEquiv.existsUnique_ringHom_apply_coe_eq`: a transfer-killing character of `S` with
  values in a perfect domain of characteristic `p` extends uniquely to `A`.

## References

* T. Feng, *Smith theory and cyclic base change functoriality*, Forum Math. Pi **12** (2024),
  e1, Definition 5.14, Lemma 5.15, display (5.20) and Construction 5.17.
* D. Treumann and A. Venkatesh, *Functoriality, Smith theory, and the Brauer homomorphism*,
  Ann. of Math. (2016), §2.1 and §3.4, display (3.4.1).
-/

public section

open Finset

namespace RingEquiv

variable {A : Type*} [CommRing A] (σ : A ≃+* A) (p : ℕ)

/-- The cyclic transfer `a ↦ a + σ a + ⋯ + σ^(p-1) a` over exactly `p` iterates of `σ`: the
additive cyclic norm `AddEquiv.cyclicNormHom` of `σ` viewed as an additive automorphism. Its
values are fixed by `σ` when `σ ^ p = 1` (`RingEquiv.apply_cyclicTransfer`). -/
def cyclicTransfer : A →+ A :=
  σ.toAddEquiv.cyclicNormHom p

theorem cyclicTransfer_apply (a : A) : σ.cyclicTransfer p a = ∑ i ∈ range p, (σ ^ i) a := by
  simp [cyclicTransfer, AddEquiv.partialNorm_def, RingAut.coe_pow]

/-- The `i`-th power of `σ` viewed as a ring endomorphism agrees with its `i`-th power as a
ring automorphism. -/
private theorem toRingHom_pow_apply (i : ℕ) (a : A) : ((σ : A →+* A) ^ i) a = (σ ^ i) a := by
  simp [RingHom.coe_pow, RingAut.coe_pow]

/-- The cyclic norm `a ↦ a * σ a * ⋯ * σ^(p-1) a` over exactly `p` iterates of `σ`: the twisted
norm `MonoidHom.twistedNorm` of `σ`, which is multiplicative as `A` is commutative. Its values
are fixed by `σ` when `σ ^ p = 1` (`RingEquiv.apply_cyclicNorm`). -/
def cyclicNorm : A →* A where
  toFun := MonoidHom.twistedNorm ((σ : A →+* A) : A →* A) p
  map_one' := by simp
  map_mul' a b := by simp [MonoidHom.twistedNorm_ringHom_eq_prod_pow, prod_mul_distrib]

theorem cyclicNorm_eq_twistedNorm (a : A) :
    σ.cyclicNorm p a = MonoidHom.twistedNorm ((σ : A →+* A) : A →* A) p a :=
  (rfl)

theorem cyclicNorm_apply (a : A) : σ.cyclicNorm p a = ∏ i ∈ range p, (σ ^ i) a := by
  simp [cyclicNorm_eq_twistedNorm, MonoidHom.twistedNorm_ringHom_eq_prod_pow, toRingHom_pow_apply]

variable {σ p}

/-- On a fixed element `b`, the transfer is `p * b`. -/
theorem cyclicTransfer_of_apply_eq {b : A} (hb : σ b = b) : σ.cyclicTransfer p b = p * b := by
  simp [cyclicTransfer_apply, RingAut.coe_pow, Function.iterate_fixed hb]

/-- The transfer of `1` is `p`. -/
@[simp]
theorem cyclicTransfer_one : σ.cyclicTransfer p 1 = p := by
  simpa using cyclicTransfer_of_apply_eq (σ := σ) (p := p) (map_one σ)

/-- On a fixed element `b`, the norm is `b ^ p`. -/
theorem cyclicNorm_of_apply_eq {b : A} (hb : σ b = b) : σ.cyclicNorm p b = b ^ p := by
  simp [cyclicNorm_apply, RingAut.coe_pow, Function.iterate_fixed hb]

/-- For `p ≠ 0` the norm of `0` is `0`; for `p = 0` it is the empty product `1`. -/
@[simp]
theorem cyclicNorm_zero [NeZero p] : σ.cyclicNorm p 0 = 0 := by
  rw [cyclicNorm_apply]
  exact prod_eq_zero (mem_range.2 (Nat.pos_of_neZero p)) (map_zero _)

/-- The transfer is linear over fixed elements: `Tr (b * a) = b * Tr a` when `σ b = b`. -/
theorem cyclicTransfer_mul_of_apply_eq {b : A} (hb : σ b = b) (a : A) :
    σ.cyclicTransfer p (b * a) = b * σ.cyclicTransfer p a := by
  simp [cyclicTransfer_apply, mul_sum, RingAut.coe_pow, Function.iterate_fixed hb]

/-- The norm is `p`-semilinear over fixed elements: `Nm (b * a) = b ^ p * Nm a` when
`σ b = b`. -/
theorem cyclicNorm_mul_of_apply_eq {b : A} (hb : σ b = b) (a : A) :
    σ.cyclicNorm p (b * a) = b ^ p * σ.cyclicNorm p a := by
  rw [map_mul, cyclicNorm_of_apply_eq hb]

/-- If `σ ^ p = 1`, the underlying additive automorphism of `σ` has `p`-th iterate the identity,
so it defines a cyclic representation of `C_p` (`AddEquiv.cyclicRep`). -/
theorem iterate_toAddEquiv_eq_id (hσ : σ ^ p = 1) : (⇑(σ : A ≃+ A))^[p] = id := by
  simpa [← RingAut.coe_pow] using congrArg DFunLike.coe hσ

/-- If `σ ^ p = 1`, every transfer is fixed by `σ`. -/
theorem apply_cyclicTransfer (hσ : σ ^ p = 1) (a : A) :
    σ (σ.cyclicTransfer p a) = σ.cyclicTransfer p a := by
  have h := DFunLike.congr_fun
    (σ.toAddEquiv.oneSubPow_comp_cyclicNormHom (iterate_toAddEquiv_eq_id hσ)) a
  symm
  simpa [cyclicTransfer, AddEquiv.oneSubPow_apply, sub_eq_zero] using h

/-- If `σ ^ p = 1`, every norm is fixed by `σ`. -/
theorem apply_cyclicNorm (hσ : σ ^ p = 1) (a : A) :
    σ (σ.cyclicNorm p a) = σ.cyclicNorm p a := by
  have hσ' : (σ : A →+* A) ^ p = 1 :=
    RingHom.ext fun x ↦ by simp [toRingHom_pow_apply, hσ]
  have h := Finset.isFixedPt_prod_range_pow_apply hσ' a
  simp only [toRingHom_pow_apply] at h
  rw [cyclicNorm_apply]
  exact h

theorem cyclicTransfer_mem_eqLocus (hσ : σ ^ p = 1) (a : A) :
    σ.cyclicTransfer p a ∈ (σ : A →+* A).eqLocus (RingHom.id A) :=
  RingHom.mem_eqLocus.2 (apply_cyclicTransfer hσ a)

theorem cyclicNorm_mem_eqLocus (hσ : σ ^ p = 1) (a : A) :
    σ.cyclicNorm p a ∈ (σ : A →+* A).eqLocus (RingHom.id A) :=
  RingHom.mem_eqLocus.2 (apply_cyclicNorm hσ a)

section CyclicRep

open CategoryTheory Rep

variable [NeZero p]

/-- The fixed points of the generator of `C_p` in the cyclic representation of `σ` are the fixed
subring of `σ`. -/
theorem mem_ker_cyclicRep_applyAsHom_sub_iff (hσ : σ ^ p = 1) (a : A) :
    a ∈ LinearMap.ker (applyAsHom ((σ : A ≃+ A).cyclicRep (iterate_toAddEquiv_eq_id hσ))
      (.ofAdd 1) - 𝟙 _).hom.toLinearMap ↔ a ∈ (σ : A →+* A).eqLocus (RingHom.id A) := by
  rw [AddEquiv.mem_ker_cyclicRep_applyAsHom_sub_iff, RingHom.mem_eqLocus]
  simp

/-- The image of the norm of the cyclic representation of `σ` consists of the cyclic transfers. -/
theorem mem_range_cyclicRep_norm_iff (hσ : σ ^ p = 1) (a : A) :
    a ∈ LinearMap.range
        ((σ : A ≃+ A).cyclicRep (iterate_toAddEquiv_eq_id hσ)).norm.asHom.hom.toLinearMap ↔
      ∃ b, σ.cyclicTransfer p b = a := by
  rw [AddEquiv.mem_range_cyclicRep_norm_iff]
  simp [cyclicTransfer_apply, RingAut.coe_pow]

end CyclicRep

/-! ### Additivity of the norm modulo transfers -/

section NormAdd

variable (σ) in
/-- The term of the expansion of `Nm (a + b)` indexed by `x : ZMod p → Bool`: its `i`-th factor
is `σ^i a` when `x i` holds and `σ^i b` otherwise. -/
private def normTerm [NeZero p] (a b : A) (x : ZMod p → Bool) : A :=
  ∏ i, (σ ^ i.val) (bif x i then a else b)

/-- Rotating the index function by `c` applies `σ^c` to the term. -/
private theorem normTerm_rotate [NeZero p] (hσ : σ ^ p = 1) (a b : A) (c : ZMod p)
    (x : ZMod p → Bool) :
    normTerm σ a b (fun i ↦ x (i - c)) = (σ ^ c.val) (normTerm σ a b x) := by
  rw [normTerm, normTerm, map_prod]
  refine (Fintype.prod_equiv (Equiv.addRight c) _ _ fun i ↦ ?_).symm
  simp only [Equiv.coe_addRight, add_sub_cancel_right, TauCeti.pow_val_add hσ,
    pow_mul_comm σ i.val, RingAut.mul_apply]

/-- The nonconstant functions `ZMod p → Bool`. -/
private abbrev nonconst (p : ℕ) [NeZero p] : Finset (ZMod p → Bool) :=
  (univ.erase fun _ ↦ true).erase fun _ ↦ false

/-- The rotation orbit of `x`. -/
private def orbit [NeZero p] (x : ZMod p → Bool) : Finset (ZMod p → Bool) :=
  univ.image fun c i ↦ x (i - c)

/-- A nonconstant function takes two different values. -/
private theorem exists_apply_ne [NeZero p] {x : ZMod p → Bool} (hx : x ∈ nonconst p) :
    ∃ k l, x k ≠ x l := by
  by_contra! h
  simp only [mem_erase, mem_univ, and_true] at hx
  cases h0 : x 0
  · exact hx.1 (funext fun i ↦ (h i 0).trans h0)
  · exact hx.2 (funext fun i ↦ (h i 0).trans h0)

/-- The fibre of `orbit` through a nonconstant function is its orbit. -/
private theorem filter_orbit_eq [Fact p.Prime] {x₀ : ZMod p → Bool} (hx₀ : x₀ ∈ nonconst p) :
    {x ∈ nonconst p | orbit x = orbit x₀} = orbit x₀ := by
  refine Finset.ext fun x ↦ ?_
  rw [mem_filter]
  simp only [orbit, mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨-, hx⟩
    have : x ∈ orbit x := mem_image.2 ⟨0, mem_univ _, by simp⟩
    simpa [orbit, hx] using this
  · rintro ⟨c, rfl⟩
    refine ⟨?_, ?_⟩
    · simp only [mem_erase, mem_univ, and_true] at hx₀ ⊢
      refine ⟨fun h ↦ hx₀.1 (funext fun i ↦ ?_), fun h ↦ hx₀.2 (funext fun i ↦ ?_)⟩ <;>
        simpa using congrFun h (i + c)
    · ext y
      simp only [mem_image, mem_univ, true_and]
      constructor
      · rintro ⟨d, rfl⟩
        exact ⟨d + c, funext fun i ↦ by rw [sub_sub]⟩
      · rintro ⟨d, rfl⟩
        exact ⟨d - c, funext fun i ↦ by rw [sub_sub, sub_add_cancel]⟩

/-- The terms indexed by nonconstant functions sum to a transfer. -/
private theorem sum_nonconst_mem_mrange [Fact p.Prime] (hσ : σ ^ p = 1) (a b : A) :
    ∑ x ∈ nonconst p, normTerm σ a b x ∈ AddMonoidHom.mrange (σ.cyclicTransfer p) := by
  rw [← sum_fiberwise_of_maps_to (g := orbit) (t := (nonconst p).image orbit)
    fun x hx ↦ mem_image_of_mem _ hx]
  refine AddSubmonoid.sum_mem _ fun o ho ↦ ?_
  obtain ⟨x₀, hx₀, rfl⟩ := mem_image.1 ho
  obtain ⟨k, l, hkl⟩ := exists_apply_ne hx₀
  rw [filter_orbit_eq hx₀, orbit, sum_image fun c _ d _ h ↦ ZMod.injective_comp_sub hkl h]
  simp_rw [normTerm_rotate hσ]
  exact ⟨normTerm σ a b x₀, by rw [cyclicTransfer_apply, ← ZMod.sum_val_eq_sum_range]⟩

/-- For `p` prime and `σ ^ p = 1`, the additive defect of the cyclic norm is a transfer:
`Nm (a + b) = Nm a + Nm b + Tr c` for some `c`. -/
theorem exists_cyclicNorm_add_eq [Fact p.Prime] (hσ : σ ^ p = 1) (a b : A) :
    ∃ c, σ.cyclicNorm p (a + b) =
      σ.cyclicNorm p a + σ.cyclicNorm p b + σ.cyclicTransfer p c := by
  have hexp : σ.cyclicNorm p (a + b) = ∑ x : ZMod p → Bool, normTerm σ a b x := by
    rw [cyclicNorm_apply, ← ZMod.prod_val_eq_prod_range]
    simp only [normTerm]
    rw [← Fintype.prod_sum fun (i : ZMod p) (β : Bool) ↦ (σ ^ i.val) (bif β then a else b)]
    simp
  have hne : (fun _ ↦ false : ZMod p → Bool) ∈ univ.erase fun _ ↦ true :=
    mem_erase.2 ⟨fun h ↦ by simpa using congrFun h 0, mem_univ _⟩
  obtain ⟨c, hc⟩ := sum_nonconst_mem_mrange hσ a b
  refine ⟨c, ?_⟩
  rw [hexp, ← add_sum_erase _ _ (mem_univ fun _ ↦ true), ← add_sum_erase _ _ hne, hc,
    add_assoc]
  simp [normTerm, cyclicNorm_apply, ← ZMod.prod_val_eq_prod_range]

end NormAdd

/-! ### The transfer ideal -/

variable (σ p) in
/-- The transfer ideal: the ideal of the fixed subring generated by the transfers. It consists
exactly of the transfers (`RingEquiv.mem_transferIdeal_iff`). -/
def transferIdeal : Ideal ((σ : A →+* A).eqLocus (RingHom.id A)) :=
  Ideal.span {b | ∃ a, (b : A) = σ.cyclicTransfer p a}

/-- The elements of the transfer ideal are exactly the transfers lying in the fixed subring. -/
theorem mem_transferIdeal_iff {b : (σ : A →+* A).eqLocus (RingHom.id A)} :
    b ∈ σ.transferIdeal p ↔ ∃ a, σ.cyclicTransfer p a = b := by
  refine ⟨fun hb ↦ ?_, fun ⟨a, ha⟩ ↦ Ideal.subset_span ⟨a, ha.symm⟩⟩
  induction hb using Submodule.span_induction with
  | mem x hx => exact hx.imp fun _ h ↦ h.symm
  | zero => exact ⟨0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    exact ⟨a + b, by simp [ha, hb]⟩
  | smul r x _ hx =>
    obtain ⟨a, ha⟩ := hx
    exact ⟨r * a, by simp [cyclicTransfer_mul_of_apply_eq (RingHom.mem_eqLocus.1 r.property), ha]⟩

/-- The transfer ideal contains `p = Tr 1`, so the quotient by it has characteristic dividing
`p`. -/
theorem natCast_mem_transferIdeal : (p : (σ : A →+* A).eqLocus (RingHom.id A)) ∈
    σ.transferIdeal p :=
  mem_transferIdeal_iff.2 ⟨1, by simp⟩

/-! ### The Tate diagonal -/

variable (σ) in
/-- The Tate diagonal: for `p` prime and `σ ^ p = 1`, the ring homomorphism from `A` to the
fixed subring modulo transfers sending `a` to the class of `Nm a`. -/
def tateDiagonal [Fact p.Prime] (hσ : σ ^ p = 1) :
    A →+* (σ : A →+* A).eqLocus (RingHom.id A) ⧸ σ.transferIdeal p where
  toFun a := Ideal.Quotient.mk _ ⟨σ.cyclicNorm p a, cyclicNorm_mem_eqLocus hσ a⟩
  map_one' := by
    rw [← map_one (Ideal.Quotient.mk _)]
    exact congrArg _ (Subtype.ext (by simp))
  map_mul' a b := by
    rw [← map_mul]
    exact congrArg _ (Subtype.ext (by simp))
  map_zero' := by
    rw [← map_zero (Ideal.Quotient.mk _)]
    exact congrArg _ (Subtype.ext (by simp))
  map_add' a b := by
    rw [← map_add, Ideal.Quotient.eq]
    obtain ⟨c, hc⟩ := exists_cyclicNorm_add_eq hσ a b
    exact mem_transferIdeal_iff.2 ⟨c, by simp [hc]⟩

theorem tateDiagonal_apply [Fact p.Prime] (hσ : σ ^ p = 1) (a : A) :
    σ.tateDiagonal hσ a = Ideal.Quotient.mk _ ⟨σ.cyclicNorm p a, cyclicNorm_mem_eqLocus hσ a⟩ :=
  (rfl)

/-- On a fixed element `b`, the Tate diagonal is the `p`-th power of the class of `b`. -/
theorem tateDiagonal_of_apply_eq [Fact p.Prime] (hσ : σ ^ p = 1) {b : A} (hb : σ b = b) :
    σ.tateDiagonal hσ b = Ideal.Quotient.mk _ ⟨b, RingHom.mem_eqLocus.2 hb⟩ ^ p := by
  rw [tateDiagonal_apply, ← map_pow]
  congr 1
  exact Subtype.ext <| by rw [SubmonoidClass.coe_pow]; exact cyclicNorm_of_apply_eq hb

/-- The Tate diagonal is the unique ring homomorphism from `A` to the fixed subring modulo
transfers sending `a` to the class of `Nm a`. -/
theorem existsUnique_ringHom_mk_cyclicNorm [Fact p.Prime] (hσ : σ ^ p = 1) :
    ∃! δ : A →+* (σ : A →+* A).eqLocus (RingHom.id A) ⧸ σ.transferIdeal p,
      ∀ a, δ a = Ideal.Quotient.mk _ ⟨σ.cyclicNorm p a, cyclicNorm_mem_eqLocus hσ a⟩ :=
  ⟨σ.tateDiagonal hσ, tateDiagonal_apply hσ, fun _ h ↦ RingHom.ext fun a ↦ h a⟩

end RingEquiv

/-! ### Functoriality -/

namespace RingHom

variable {A B : Type*} [CommRing A] [CommRing B] {σ : A ≃+* A} {τ : B ≃+* B} {p : ℕ}
  (f : A →+* B) (hf : ∀ a, f (σ a) = τ (f a))

include hf

/-- An equivariant ring homomorphism commutes with the transfers. -/
theorem map_cyclicTransfer (a : A) : f (σ.cyclicTransfer p a) = τ.cyclicTransfer p (f a) := by
  simp only [RingEquiv.cyclicTransfer_apply, map_sum, RingAut.coe_pow,
    (Function.Semiconj.iterate_right hf _).eq]

/-- An equivariant ring homomorphism commutes with the norms. -/
theorem map_cyclicNorm (a : A) : f (σ.cyclicNorm p a) = τ.cyclicNorm p (f a) := by
  rw [RingEquiv.cyclicNorm_eq_twistedNorm, RingEquiv.cyclicNorm_eq_twistedNorm]
  exact MonoidHom.map_twistedNorm (f : A →* B) hf p a

/-- An equivariant ring homomorphism maps fixed elements to fixed elements. -/
theorem map_mem_eqLocus {b : A} (hb : b ∈ (σ : A →+* A).eqLocus (RingHom.id A)) :
    f b ∈ (τ : B →+* B).eqLocus (RingHom.id B) := by
  simpa [← hf] using congrArg f (RingHom.mem_eqLocus.1 hb)

/-- An equivariant ring homomorphism maps the transfer ideal into the transfer ideal. -/
theorem transferIdeal_le_comap :
    σ.transferIdeal p ≤ (τ.transferIdeal p).comap
      (f.restrict _ _ fun _ ↦ f.map_mem_eqLocus hf) := by
  intro b hb
  obtain ⟨a, ha⟩ := RingEquiv.mem_transferIdeal_iff.1 hb
  exact RingEquiv.mem_transferIdeal_iff.2 ⟨f a, by simp [← ha, f.map_cyclicTransfer hf]⟩

/-- A ring homomorphism `f` with `f ∘ σ = τ ∘ f` induces a ring homomorphism between the fixed
subrings modulo transfers. -/
def tateQuotientMap :
    (σ : A →+* A).eqLocus (RingHom.id A) ⧸ σ.transferIdeal p →+*
      (τ : B →+* B).eqLocus (RingHom.id B) ⧸ τ.transferIdeal p :=
  Ideal.quotientMap _ _ (f.transferIdeal_le_comap hf)

@[simp]
theorem tateQuotientMap_mk (b : (σ : A →+* A).eqLocus (RingHom.id A)) :
    f.tateQuotientMap hf (Ideal.Quotient.mk (σ.transferIdeal p) b) =
      Ideal.Quotient.mk _ ⟨f b, f.map_mem_eqLocus hf b.property⟩ :=
  Ideal.quotientMap_mk

/-- Equivariant ring homomorphisms commute with the Tate diagonal. -/
theorem tateQuotientMap_tateDiagonal [Fact p.Prime] (hσ : σ ^ p = 1) (hτ : τ ^ p = 1) (a : A) :
    f.tateQuotientMap hf (σ.tateDiagonal hσ a) = τ.tateDiagonal hτ (f a) := by
  rw [RingEquiv.tateDiagonal_apply, tateQuotientMap_mk, RingEquiv.tateDiagonal_apply]
  congr 2
  exact f.map_cyclicNorm hf a

end RingHom

/-! ### Characters killing transfers -/

namespace RingHom

variable {A B : Type*} [CommRing A] [CommRing B] {σ : A ≃+* A} {p : ℕ} {ψ : A →+* B}

/-- A ring homomorphism invariant under `σ` sends a transfer to `p` times its value. -/
theorem map_cyclicTransfer_of_map_apply_eq (hψ : ∀ a, ψ (σ a) = ψ a) (a : A) :
    ψ (σ.cyclicTransfer p a) = p * ψ a := by
  rw [ψ.map_cyclicTransfer (τ := RingEquiv.refl B) hψ, RingEquiv.cyclicTransfer_of_apply_eq rfl]

/-- A ring homomorphism invariant under `σ` sends a norm to the `p`-th power of its value. -/
theorem map_cyclicNorm_of_map_apply_eq (hψ : ∀ a, ψ (σ a) = ψ a) (a : A) :
    ψ (σ.cyclicNorm p a) = ψ a ^ p := by
  rw [ψ.map_cyclicNorm (τ := RingEquiv.refl B) hψ, RingEquiv.cyclicNorm_of_apply_eq rfl]

/-- For `p` prime and `σ ^ p = 1`, a ring homomorphism to a domain that kills every transfer is
invariant under `σ`. Otherwise the characters `ψ ∘ σ ^ i` for `i < p` would be pairwise
distinct, since a single coincidence among them makes them all equal as `p` is prime, and their
sum `ψ ∘ Tr = 0` would contradict Dedekind's linear independence of characters. -/
theorem map_apply_eq_of_map_cyclicTransfer_eq_zero [IsDomain B] [Fact p.Prime]
    (hσ : σ ^ p = 1) (hψ : ∀ a, ψ (σ.cyclicTransfer p a) = 0) (a : A) : ψ (σ a) = ψ a := by
  -- The characters `ψ ∘ σ ^ c` for `c : ZMod p`, which sum to `ψ ∘ Tr = 0`.
  let u : ZMod p → A →* B := fun c ↦ (ψ.comp ((σ ^ c.val : A ≃+* A) : A →+* A) : A →* B)
  have hu : Function.Semiconj u (· + 1) fun φ ↦ φ.comp (σ : A →* A) := fun c ↦ by
    ext x
    simp [u, TauCeti.pow_val_add hσ, TauCeti.pow_val_one hσ, RingAut.mul_apply]
  by_cases hinj : Function.Injective u
  · have hsum : ∑ c, (1 : B) • (u c : A → B) = 0 := funext fun x ↦ by
      rw [Pi.zero_apply, ← hψ x, RingEquiv.cyclicTransfer_apply, map_sum,
        ← ZMod.sum_val_eq_sum_range fun i ↦ ψ ((σ ^ i) x)]
      simp [u]
    exact absurd (Fintype.linearIndependent_iff.1
      ((linearIndependent_monoidHom A B).comp u hinj) _ hsum 0) one_ne_zero
  · obtain ⟨k, l, hkl, hne⟩ : ∃ k l, u k = u l ∧ k ≠ l := by
      simpa [Function.Injective] using hinj
    have := Function.Semiconj.apply_eq_apply_of_collision_zmod_add_one hu hne hkl 1 0
    simpa [u, TauCeti.pow_val_one hσ] using DFunLike.congr_fun this a

end RingHom

namespace RingEquiv

variable {A κ : Type*} [CommRing A] [CommRing κ] {σ : A ≃+* A} {p : ℕ}

/-- The Tate diagonal is invariant under `σ`: the norm of `σ a` is the norm of `a`. -/
@[simp]
theorem tateDiagonal_apply_self [Fact p.Prime] (hσ : σ ^ p = 1) (a : A) :
    σ.tateDiagonal hσ (σ a) = σ.tateDiagonal hσ a := by
  rw [tateDiagonal_apply, tateDiagonal_apply]
  congr 2
  have h := (σ : A →+* A).map_cyclicNorm (σ := σ) (τ := σ) (p := p) (fun _ ↦ rfl) a
  rw [RingHom.coe_coe] at h
  rw [← h, apply_cyclicNorm hσ]

/-- The Tate diagonal is invariant under `σ`, as an equation of ring homomorphisms. -/
@[simp]
theorem tateDiagonal_comp_self [Fact p.Prime] (hσ : σ ^ p = 1) :
    (σ.tateDiagonal hσ).comp (σ : A →+* A) = σ.tateDiagonal hσ :=
  RingHom.ext (tateDiagonal_apply_self hσ)

/-! ### Extension of a Tate character -/

section Extension

variable [Fact p.Prime] [CharP κ p] [PerfectRing κ p] {S : Subring A}

variable (σ) in
/-- The extension of a Tate character: for `p` prime and `σ ^ p = 1`, a subring `S` of `A`
containing every norm and transfer, and a ring homomorphism `χ : S →+* κ` to a perfect ring of
characteristic `p` killing transfers, the ring homomorphism `A →+* κ` sending `a` to the `p`-th
root of `χ (Nm a)`. It is additive as the additive defect of the norm is a transfer. When `S` is
fixed by `σ` it extends `χ` (`RingEquiv.tateCharacterExtension_apply_coe`), and when `κ` is
moreover a domain it is the only extension (`RingEquiv.eq_tateCharacterExtension`). -/
noncomputable def tateCharacterExtension (hσ : σ ^ p = 1) (hNorm : ∀ a, σ.cyclicNorm p a ∈ S)
    (hTransfer : ∀ a, σ.cyclicTransfer p a ∈ S) (χ : S →+* κ)
    (hχ : ∀ a, χ ⟨σ.cyclicTransfer p a, hTransfer a⟩ = 0) : A →+* κ where
  toFun a := (frobeniusEquiv κ p).symm (χ ⟨σ.cyclicNorm p a, hNorm a⟩)
  map_one' := by
    have : (⟨σ.cyclicNorm p 1, hNorm 1⟩ : S) = 1 := Subtype.ext (map_one _)
    rw [this, map_one, map_one]
  map_mul' a b := by
    have : (⟨σ.cyclicNorm p (a * b), hNorm _⟩ : S) =
        ⟨σ.cyclicNorm p a, hNorm a⟩ * ⟨σ.cyclicNorm p b, hNorm b⟩ := Subtype.ext (map_mul _ a b)
    rw [this, map_mul, map_mul]
  map_zero' := by
    have : (⟨σ.cyclicNorm p 0, hNorm 0⟩ : S) = 0 := Subtype.ext cyclicNorm_zero
    rw [this, map_zero, map_zero]
  map_add' a b := by
    obtain ⟨c, hc⟩ := exists_cyclicNorm_add_eq hσ a b
    have : (⟨σ.cyclicNorm p (a + b), hNorm _⟩ : S) =
        ⟨σ.cyclicNorm p a, hNorm a⟩ + ⟨σ.cyclicNorm p b, hNorm b⟩ +
          ⟨σ.cyclicTransfer p c, hTransfer c⟩ := Subtype.ext hc
    simp only [this, map_add, hχ, add_zero]

variable {hσ : σ ^ p = 1} {hNorm : ∀ a, σ.cyclicNorm p a ∈ S}
  {hTransfer : ∀ a, σ.cyclicTransfer p a ∈ S} {χ : S →+* κ}
  {hχ : ∀ a, χ ⟨σ.cyclicTransfer p a, hTransfer a⟩ = 0}

theorem tateCharacterExtension_apply (a : A) :
    σ.tateCharacterExtension hσ hNorm hTransfer χ hχ a =
      (frobeniusEquiv κ p).symm (χ ⟨σ.cyclicNorm p a, hNorm a⟩) :=
  (rfl)

/-- The `p`-th power of the extension of a Tate character at `a` is the character at `Nm a`. -/
theorem tateCharacterExtension_apply_pow (a : A) :
    σ.tateCharacterExtension hσ hNorm hTransfer χ hχ a ^ p = χ ⟨σ.cyclicNorm p a, hNorm a⟩ := by
  rw [tateCharacterExtension_apply, ← frobenius_def, frobenius_apply_frobeniusEquiv_symm]

/-- If `S` is fixed by `σ`, the extension of a Tate character on `S` extends it. -/
@[simp]
theorem tateCharacterExtension_apply_coe (hS : S ≤ (σ : A →+* A).eqLocus (RingHom.id A))
    (s : S) : σ.tateCharacterExtension hσ hNorm hTransfer χ hχ s = χ s := by
  have : (⟨σ.cyclicNorm p s, hNorm s⟩ : S) = s ^ p :=
    Subtype.ext (cyclicNorm_of_apply_eq (RingHom.mem_eqLocus.1 (hS s.property)))
  rw [tateCharacterExtension_apply, this, map_pow, ← frobenius_def,
    frobeniusEquiv_symm_apply_frobenius]

/-- Over a domain, every ring homomorphism `A →+* κ` restricting to a Tate character on `S` is
its extension. Such a homomorphism kills transfers, hence is invariant under `σ`
(`RingHom.map_apply_eq_of_map_cyclicTransfer_eq_zero`), so its `p`-th powers are its values at
norms. -/
theorem eq_tateCharacterExtension [IsDomain κ] {ψ : A →+* κ} (hψ : ∀ s : S, ψ s = χ s) :
    ψ = σ.tateCharacterExtension hσ hNorm hTransfer χ hχ := by
  have hinv := ψ.map_apply_eq_of_map_cyclicTransfer_eq_zero hσ fun a ↦ by
    rw [← hχ a]; exact hψ ⟨_, hTransfer a⟩
  refine RingHom.ext fun a ↦ frobenius_inj κ p ?_
  rw [frobenius_def, frobenius_def, tateCharacterExtension_apply_pow, ← hψ,
    RingHom.map_cyclicNorm_of_map_apply_eq hinv]

/-- **Unique extension of a Tate character.** Let `p` be prime, `σ ^ p = 1`, and `S` a subring
of the fixed subring of `A` containing every norm and transfer. A ring homomorphism from `S` to a
perfect domain of characteristic `p` killing transfers extends uniquely to a ring homomorphism
`A →+* κ`. -/
theorem existsUnique_ringHom_apply_coe_eq [IsDomain κ] (hσ : σ ^ p = 1)
    (hS : S ≤ (σ : A →+* A).eqLocus (RingHom.id A)) (hNorm : ∀ a, σ.cyclicNorm p a ∈ S)
    (hTransfer : ∀ a, σ.cyclicTransfer p a ∈ S) (χ : S →+* κ)
    (hχ : ∀ a, χ ⟨σ.cyclicTransfer p a, hTransfer a⟩ = 0) :
    ∃! ψ : A →+* κ, ∀ s : S, ψ s = χ s :=
  ⟨σ.tateCharacterExtension hσ hNorm hTransfer χ hχ, tateCharacterExtension_apply_coe hS,
    fun _ ↦ eq_tateCharacterExtension⟩

variable (σ) in
/-- The extension of a Tate character is linear over a ring `R` when `S` is an `R`-subalgebra and
the character is `R`-linear: the scalars of `A` lie in `S`, where the extension agrees with the
character. -/
noncomputable def tateCharacterAlgExtension {R : Type*} [CommRing R] [Algebra R A] [Algebra R κ]
    (hσ : σ ^ p = 1) {S : Subalgebra R A}
    (hS : S.toSubring ≤ (σ : A →+* A).eqLocus (RingHom.id A))
    (hNorm : ∀ a, σ.cyclicNorm p a ∈ S) (hTransfer : ∀ a, σ.cyclicTransfer p a ∈ S)
    (χ : S →ₐ[R] κ) (hχ : ∀ a, χ ⟨σ.cyclicTransfer p a, hTransfer a⟩ = 0) : A →ₐ[R] κ where
  __ := σ.tateCharacterExtension (S := S.toSubring) hσ hNorm hTransfer χ.toRingHom hχ
  commutes' r :=
    (tateCharacterExtension_apply_coe (S := S.toSubring) hS (algebraMap R S r)).trans
      (χ.commutes r)

@[simp]
theorem tateCharacterAlgExtension_toRingHom {R : Type*} [CommRing R] [Algebra R A] [Algebra R κ]
    {S : Subalgebra R A} {hS : S.toSubring ≤ (σ : A →+* A).eqLocus (RingHom.id A)}
    {hNorm : ∀ a, σ.cyclicNorm p a ∈ S} {hTransfer : ∀ a, σ.cyclicTransfer p a ∈ S}
    {χ : S →ₐ[R] κ} {hχ : ∀ a, χ ⟨σ.cyclicTransfer p a, hTransfer a⟩ = 0} :
    (σ.tateCharacterAlgExtension hσ hS hNorm hTransfer χ hχ : A →+* κ) =
      σ.tateCharacterExtension (S := S.toSubring) hσ hNorm hTransfer χ.toRingHom hχ :=
  (rfl)

theorem tateCharacterAlgExtension_apply {R : Type*} [CommRing R] [Algebra R A] [Algebra R κ]
    {S : Subalgebra R A} {hS : S.toSubring ≤ (σ : A →+* A).eqLocus (RingHom.id A)}
    {hNorm : ∀ a, σ.cyclicNorm p a ∈ S} {hTransfer : ∀ a, σ.cyclicTransfer p a ∈ S}
    {χ : S →ₐ[R] κ} {hχ : ∀ a, χ ⟨σ.cyclicTransfer p a, hTransfer a⟩ = 0} (a : A) :
    σ.tateCharacterAlgExtension hσ hS hNorm hTransfer χ hχ a =
      (frobeniusEquiv κ p).symm (χ ⟨σ.cyclicNorm p a, hNorm a⟩) :=
  (rfl)

/-- The `R`-algebra extension of a Tate character on `S` extends it. -/
@[simp]
theorem tateCharacterAlgExtension_apply_coe {R : Type*} [CommRing R] [Algebra R A]
    [Algebra R κ] {S : Subalgebra R A} {hS : S.toSubring ≤ (σ : A →+* A).eqLocus (RingHom.id A)}
    {hNorm : ∀ a, σ.cyclicNorm p a ∈ S} {hTransfer : ∀ a, σ.cyclicTransfer p a ∈ S}
    {χ : S →ₐ[R] κ} {hχ : ∀ a, χ ⟨σ.cyclicTransfer p a, hTransfer a⟩ = 0} (s : S) :
    σ.tateCharacterAlgExtension hσ hS hNorm hTransfer χ hχ s = χ s :=
  tateCharacterExtension_apply_coe (S := S.toSubring) (hσ := hσ) (hTransfer := hTransfer)
    (hχ := hχ) hS s

end Extension

/-! ### Invariant characters and characters of the Tate quotient -/

section Invariant

variable [Fact p.Prime] [CharP κ p] [PerfectRing κ p]

variable (σ) in
/-- For `p` prime and `σ ^ p = 1`, restriction to the fixed subring is a bijection from the ring
homomorphisms `A →+* κ` invariant under `σ` to the ring homomorphisms from the fixed subring
modulo transfers to `κ`, a perfect ring of characteristic `p`. The inverse sends `χ` to the
`p`-th root of `χ` composed with the Tate diagonal. -/
noncomputable def tateQuotientRingHomEquiv (hσ : σ ^ p = 1) :
    {ψ : A →+* κ // ∀ a, ψ (σ a) = ψ a} ≃
      ((σ : A →+* A).eqLocus (RingHom.id A) ⧸ σ.transferIdeal p →+* κ) where
  toFun ψ := Ideal.Quotient.lift _ ((ψ : A →+* κ).comp (Subring.subtype _)) fun b hb ↦ by
    obtain ⟨a, ha⟩ := mem_transferIdeal_iff.1 hb
    simp [← ha, RingHom.map_cyclicTransfer_of_map_apply_eq ψ.property]
  invFun χ := ⟨((frobeniusEquiv κ p).symm : κ →+* κ).comp (χ.comp (σ.tateDiagonal hσ)),
    fun a ↦ by simp⟩
  left_inv ψ := Subtype.ext <| RingHom.ext fun a ↦ by
    simp [tateDiagonal_apply, RingHom.map_cyclicNorm_of_map_apply_eq ψ.property, ← frobenius_def]
  right_inv χ := Ideal.Quotient.ringHom_ext <| RingHom.ext fun b ↦ by
    simp [tateDiagonal_of_apply_eq hσ (RingHom.mem_eqLocus.1 b.property), ← frobenius_def]

@[simp]
theorem tateQuotientRingHomEquiv_apply_mk (hσ : σ ^ p = 1)
    (ψ : {ψ : A →+* κ // ∀ a, ψ (σ a) = ψ a}) (b : (σ : A →+* A).eqLocus (RingHom.id A)) :
    σ.tateQuotientRingHomEquiv hσ ψ (Ideal.Quotient.mk _ b) = (ψ : A →+* κ) b :=
  Ideal.Quotient.lift_mk _ _ _

@[simp]
theorem tateQuotientRingHomEquiv_symm_apply (hσ : σ ^ p = 1)
    (χ : (σ : A →+* A).eqLocus (RingHom.id A) ⧸ σ.transferIdeal p →+* κ) (a : A) :
    ((σ.tateQuotientRingHomEquiv hσ).symm χ : A →+* κ) a =
      (frobeniusEquiv κ p).symm (χ (σ.tateDiagonal hσ a)) :=
  (rfl)

end Invariant

end RingEquiv

namespace AlgEquiv

/-! ### Algebras over a ring of scalars

For an `R`-algebra automorphism `σ`, the transfer ideal `AlgEquiv.transferIdeal` and the Tate
diagonal `AlgEquiv.tateDiagonal` are those of the underlying ring automorphism, stated with the
fixed subring `(σ : A →+* A).eqLocus (RingHom.id A)`. This is the `R`-algebra
`AlgEquiv.instAlgebraEqLocus` and the simp normal form of the spelling
`((σ : A ≃+* A) : A →+* A).eqLocus (RingHom.id A)` used for ring automorphisms
(`AlgEquiv.toRingEquiv_toRingHom`), so the lemmas below can be `simp` lemmas. -/

section Scalars

variable {R A : Type*} [CommSemiring R] [CommRing A] [Algebra R A] (σ : A ≃ₐ[R] A) (p : ℕ)

/-- The transfer ideal `RingEquiv.transferIdeal` of the ring automorphism underlying an
`R`-algebra automorphism `σ`, as an ideal of the `R`-algebra `A^σ`. Its body is exposed so that
the quotients by it and by `RingEquiv.transferIdeal` agree as types
(`AlgEquiv.tateDiagonal_def`). -/
@[expose] def transferIdeal : Ideal ((σ : A →+* A).eqLocus (RingHom.id A)) :=
  (σ : A ≃+* A).transferIdeal p

/-- The transfer ideal of `σ` is that of its underlying ring automorphism, so the ring-level API
of `RingEquiv.transferIdeal` applies to it. -/
theorem transferIdeal_def : σ.transferIdeal p = (σ : A ≃+* A).transferIdeal p :=
  (rfl)

variable {σ p} in
/-- The elements of the transfer ideal are exactly the transfers lying in the fixed subring. -/
theorem mem_transferIdeal_iff {b : (σ : A →+* A).eqLocus (RingHom.id A)} :
    b ∈ σ.transferIdeal p ↔ ∃ a, (σ : A ≃+* A).cyclicTransfer p a = b :=
  RingEquiv.mem_transferIdeal_iff

variable {σ p} in
/-- The transfer ideal contains `p = Tr 1`, so the quotient by it has characteristic dividing
`p`. -/
theorem natCast_mem_transferIdeal :
    (p : (σ : A →+* A).eqLocus (RingHom.id A)) ∈ σ.transferIdeal p :=
  RingEquiv.natCast_mem_transferIdeal

variable {p} [Fact p.Prime]

/-- The Tate diagonal `A →+* A^σ / Tr(A)` of an `R`-algebra automorphism `σ` with `σ ^ p = 1`:
`RingEquiv.tateDiagonal` of the underlying ring automorphism, whose codomain is an `R`-algebra.
-/
def tateDiagonal (hσ : σ ^ p = 1) :
    A →+* (σ : A →+* A).eqLocus (RingHom.id A) ⧸ σ.transferIdeal p :=
  (σ : A ≃+* A).tateDiagonal (toRingEquiv_pow_eq_one hσ)

/-- The Tate diagonal of `σ` is that of its underlying ring automorphism, so the ring-level API
of `RingEquiv.tateDiagonal` applies to it. -/
theorem tateDiagonal_def (hσ : σ ^ p = 1) :
    σ.tateDiagonal hσ = (σ : A ≃+* A).tateDiagonal (toRingEquiv_pow_eq_one hσ) :=
  (rfl)

variable {σ}

/-- The Tate diagonal sends `a` to the class of its norm `Nm a`. -/
theorem tateDiagonal_apply (hσ : σ ^ p = 1) (a : A) :
    σ.tateDiagonal hσ a = Ideal.Quotient.mk (σ.transferIdeal p)
      ⟨(σ : A ≃+* A).cyclicNorm p a,
        RingEquiv.cyclicNorm_mem_eqLocus (toRingEquiv_pow_eq_one hσ) a⟩ :=
  RingEquiv.tateDiagonal_apply (toRingEquiv_pow_eq_one hσ) a

/-- On a fixed element `b`, the Tate diagonal is the `p`-th power of the class of `b`. -/
theorem tateDiagonal_of_apply_eq (hσ : σ ^ p = 1) {b : A} (hb : σ b = b) :
    σ.tateDiagonal hσ b =
      Ideal.Quotient.mk (σ.transferIdeal p) ⟨b, RingHom.mem_eqLocus.2 hb⟩ ^ p :=
  RingEquiv.tateDiagonal_of_apply_eq (toRingEquiv_pow_eq_one hσ) hb

/-- The Tate diagonal is invariant under `σ`: the norm of `σ a` is the norm of `a`. -/
@[simp]
theorem tateDiagonal_apply_self (hσ : σ ^ p = 1) (a : A) :
    σ.tateDiagonal hσ (σ a) = σ.tateDiagonal hσ a :=
  RingEquiv.tateDiagonal_apply_self (toRingEquiv_pow_eq_one hσ) a

/-- The Tate diagonal of an `R`-algebra automorphism sends the scalar `r` to the scalar `r ^ p`. -/
@[simp]
theorem tateDiagonal_algebraMap (hσ : σ ^ p = 1) (r : R) :
    σ.tateDiagonal hσ (algebraMap R A r) =
      algebraMap R ((σ : A →+* A).eqLocus (RingHom.id A) ⧸ σ.transferIdeal p) r ^ p := by
  rw [tateDiagonal_of_apply_eq hσ (σ.commutes r), ← Ideal.Quotient.mk_algebraMap]
  exact congrArg (· ^ p) (congrArg _ (Subtype.ext (coe_algebraMap_eqLocus σ r).symm))

/-- **The Frobenius scalar law.** The Tate diagonal of an `R`-algebra automorphism satisfies
`Δ (r • a) = r ^ p • Δ a`. -/
@[simp]
theorem tateDiagonal_smul (hσ : σ ^ p = 1) (r : R) (a : A) :
    σ.tateDiagonal hσ (r • a) = r ^ p • σ.tateDiagonal hσ a := by
  rw [Algebra.smul_def, map_mul, tateDiagonal_algebraMap, ← map_pow, ← Algebra.smul_def]

end Scalars

end AlgEquiv

namespace AlgHom

variable {R A B : Type*} [CommSemiring R] [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
  {σ : A ≃ₐ[R] A} {τ : B ≃ₐ[R] B} {p : ℕ} (f : A →ₐ[R] B) (hf : ∀ a, f (σ a) = τ (f a))

/-- An `R`-algebra homomorphism `f` with `f ∘ σ = τ ∘ f` induces an `R`-algebra homomorphism
between the fixed subrings modulo transfers: `RingHom.tateQuotientMap` of the underlying ring
homomorphism. -/
def tateQuotientMap :
    (σ : A →+* A).eqLocus (RingHom.id A) ⧸ σ.transferIdeal p →ₐ[R]
      (τ : B →+* B).eqLocus (RingHom.id B) ⧸ τ.transferIdeal p where
  __ := (f : A →+* B).tateQuotientMap (σ := (σ : A ≃+* A)) (τ := (τ : B ≃+* B)) hf
  commutes' r := by
    rw [← Ideal.Quotient.mk_algebraMap, ← Ideal.Quotient.mk_algebraMap]
    exact ((f : A →+* B).tateQuotientMap_mk (σ := (σ : A ≃+* A)) (τ := (τ : B ≃+* B)) hf _).trans
      (congrArg _ (Subtype.ext ((congrArg f (AlgEquiv.coe_algebraMap_eqLocus σ r)).trans
        ((f.commutes r).trans (AlgEquiv.coe_algebraMap_eqLocus τ r).symm))))

/-- The induced map is `RingHom.tateQuotientMap` of the underlying ring homomorphism, so the
ring-level API applies to it. -/
theorem toRingHom_tateQuotientMap :
    (f.tateQuotientMap (p := p) hf : (σ : A →+* A).eqLocus (RingHom.id A) ⧸ σ.transferIdeal p →+*
      (τ : B →+* B).eqLocus (RingHom.id B) ⧸ τ.transferIdeal p) =
      (f : A →+* B).tateQuotientMap (σ := (σ : A ≃+* A)) (τ := (τ : B ≃+* B)) (p := p) hf :=
  (rfl)

/-- The induced map sends the class of a fixed element `b` to the class of `f b`. -/
@[simp]
theorem tateQuotientMap_mk (b : (σ : A →+* A).eqLocus (RingHom.id A)) :
    f.tateQuotientMap hf (Ideal.Quotient.mk (σ.transferIdeal p) b) =
      Ideal.Quotient.mk _ ⟨f b,
        (f : A →+* B).map_mem_eqLocus (σ := (σ : A ≃+* A)) (τ := (τ : B ≃+* B)) hf b.property⟩ :=
  (f : A →+* B).tateQuotientMap_mk (σ := (σ : A ≃+* A)) (τ := (τ : B ≃+* B)) hf b

/-- Equivariant `R`-algebra homomorphisms commute with the Tate diagonal. -/
theorem tateQuotientMap_tateDiagonal [Fact p.Prime] (hσ : σ ^ p = 1) (hτ : τ ^ p = 1) (a : A) :
    f.tateQuotientMap hf (σ.tateDiagonal hσ a) = τ.tateDiagonal hτ (f a) :=
  (f : A →+* B).tateQuotientMap_tateDiagonal (σ := (σ : A ≃+* A)) (τ := (τ : B ≃+* B)) hf _ _ a

end AlgHom

namespace AlgEquiv

/-! ### The Tate diagonal on the Frobenius twist, and its linearization along a form -/

open TensorProduct TauCeti

variable {k : Type*} {p : ℕ} [Fact p.Prime]

section Twist

variable [CommSemiring k] {A : Type*} [CommRing A] [Algebra k A] (σ : A ≃ₐ[k] A)
  (hσ : σ ^ p = 1) {φ : k →+* k} (hφ : ∀ μ, φ μ = μ ^ p)

/-- The Tate diagonal of the twist: for a ring endomorphism `φ` of `k` which is the `p`-th power
map, the `k`-algebra homomorphism `A^(φ) →ₐ[k] A^σ / Tr(A)` sending `λ ⊗ a` to `λ • [Nm a]`. It is
induced by the Tate diagonal, which is `φ`-semilinear by the Frobenius scalar law
`AlgEquiv.tateDiagonal_smul`. -/
noncomputable def twistTateDiagonal :
    AlgebraTwist φ A →ₐ[k] (σ : A →+* A).eqLocus (RingHom.id A) ⧸ σ.transferIdeal p :=
  AlgebraTwist.lift φ A (σ.tateDiagonal hσ) fun μ ↦ by
    rw [tateDiagonal_algebraMap, hφ, map_pow]

/-- The Tate diagonal of the twist restricts to the Tate diagonal along the tautological map
`A → A^(φ)`. -/
@[simp]
theorem twistTateDiagonal_mk (a : A) :
    σ.twistTateDiagonal hσ hφ (AlgebraTwist.mk φ A a) = σ.tateDiagonal hσ a :=
  AlgebraTwist.lift_mk φ A _ _ a

/-- The Tate diagonal of the twist is the only `k`-algebra homomorphism out of the twist
restricting to the Tate diagonal along the tautological map. -/
theorem eq_twistTateDiagonal_iff
    (L : AlgebraTwist φ A →ₐ[k]
      (σ : A →+* A).eqLocus (RingHom.id A) ⧸ σ.transferIdeal p) :
    L = σ.twistTateDiagonal hσ hφ ↔ ∀ a, L (AlgebraTwist.mk φ A a) = σ.tateDiagonal hσ a :=
  ⟨fun h a ↦ h ▸ twistTateDiagonal_mk σ hσ hφ a, fun h ↦ AlgebraTwist.algHom_ext φ A fun a ↦ by
    rw [h, twistTateDiagonal_mk]⟩

end Twist

section Form

variable [CommRing k] {R A₀ : Type*} [CommSemiring R] [Algebra R k] [CommSemiring A₀]
  [Algebra R A₀] (σ : k ⊗[R] A₀ ≃ₐ[k] k ⊗[R] A₀) (hσ : σ ^ p = 1)
  {ψ : k →ₐ[R] k} (hψ : ∀ μ, ψ μ = μ ^ p)

include hψ

/-- The **linearized Tate diagonal** along the form `A₀`: for an `R`-algebra endomorphism `ψ` of
`k` which is the `p`-th power map, the unique `k`-algebra homomorphism
`L : k ⊗[R] A₀ →ₐ[k] T⁰(k ⊗[R] A₀)` with `L ∘ (ψ ⊗ id) = Δ`
(`AlgEquiv.eq_linearizedTateDiagonal_iff`). It sends `λ ⊗ a` to `λ • Δ (1 ⊗ a)`; for invertible
`ψ` it is `Δ ∘ (ψ⁻¹ ⊗ id)` (`AlgEquiv.linearizedTateDiagonal_apply_of_algEquiv`). -/
noncomputable def linearizedTateDiagonal :
    k ⊗[R] A₀ →ₐ[k] (σ : k ⊗[R] A₀ →+* k ⊗[R] A₀).eqLocus (RingHom.id (k ⊗[R] A₀)) ⧸
      σ.transferIdeal p :=
  AlgebraTwist.linearize (σ.tateDiagonal hσ) fun μ ↦ by
    rw [tateDiagonal_algebraMap, AlgHom.coe_toRingHom, hψ, map_pow]

/-- The linearized Tate diagonal sends `λ ⊗ a` to `λ • Δ (1 ⊗ a)`. -/
@[simp]
theorem linearizedTateDiagonal_tmul (μ : k) (a : A₀) :
    σ.linearizedTateDiagonal hσ hψ (μ ⊗ₜ a) = μ • σ.tateDiagonal hσ (1 ⊗ₜ a) :=
  AlgebraTwist.linearize_tmul _ _ μ a

/-- On an element `1 ⊗ a` of the form fixed by `σ`, the linearized Tate diagonal is the `p`-th
power: it sends `λ ⊗ a` to `λ • [1 ⊗ a] ^ p`. -/
theorem linearizedTateDiagonal_tmul_of_apply_eq {a : A₀} (ha : σ (1 ⊗ₜ a) = 1 ⊗ₜ a) (μ : k) :
    σ.linearizedTateDiagonal hσ hψ (μ ⊗ₜ a) =
      μ • Ideal.Quotient.mk _ ⟨1 ⊗ₜ a, RingHom.mem_eqLocus.2 ha⟩ ^ p := by
  rw [linearizedTateDiagonal_tmul, tateDiagonal_of_apply_eq hσ ha]

/-- The linearized Tate diagonal recovers the Tate diagonal after `ψ ⊗ id`. -/
@[simp]
theorem linearizedTateDiagonal_map (x : k ⊗[R] A₀) :
    σ.linearizedTateDiagonal hσ hψ (Algebra.TensorProduct.map ψ (AlgHom.id R A₀) x) =
      σ.tateDiagonal hσ x :=
  AlgebraTwist.linearize_map _ _ x

/-- The linearized Tate diagonal is the only `k`-algebra homomorphism recovering the Tate
diagonal after `ψ ⊗ id`. -/
theorem eq_linearizedTateDiagonal_iff
    (L : k ⊗[R] A₀ →ₐ[k] (σ : k ⊗[R] A₀ →+* k ⊗[R] A₀).eqLocus (RingHom.id (k ⊗[R] A₀)) ⧸
      σ.transferIdeal p) :
    L = σ.linearizedTateDiagonal hσ hψ ↔
      ∀ x, L (Algebra.TensorProduct.map ψ (AlgHom.id R A₀) x) = σ.tateDiagonal hσ x :=
  AlgebraTwist.eq_linearize_iff _ _ L

/-- The linearized Tate diagonal is the Tate diagonal of the twist, transported along the
identification `AlgebraTwist.formEquiv` of the twist of `k ⊗[R] A₀` with `k ⊗[R] A₀`. -/
theorem linearizedTateDiagonal_eq_twistTateDiagonal_comp :
    σ.linearizedTateDiagonal hσ hψ =
      (σ.twistTateDiagonal hσ (φ := (ψ : k →+* k)) hψ).comp
        (AlgebraTwist.formEquiv ψ A₀).symm.toAlgHom :=
  ((eq_linearizedTateDiagonal_iff σ hσ hψ _).2 fun x ↦ by
    rw [AlgHom.comp_apply, AlgEquiv.toAlgHom_apply,
      ← AlgebraTwist.formEquiv_mk, AlgEquiv.symm_apply_apply]
    exact twistTateDiagonal_mk σ hσ hψ x).symm

omit hψ in
/-- For an invertible `ψ`, the linearized Tate diagonal is `Δ ∘ (ψ⁻¹ ⊗ id)`: the inverse of the
Frobenius is applied on the source. -/
theorem linearizedTateDiagonal_apply_of_algEquiv {e : k ≃ₐ[R] k} (he : ∀ μ, e μ = μ ^ p)
    (x : k ⊗[R] A₀) :
    σ.linearizedTateDiagonal hσ (ψ := (e : k →ₐ[R] k)) he x =
      σ.tateDiagonal hσ (Algebra.TensorProduct.map (e.symm : k →ₐ[R] k) (AlgHom.id R A₀) x) :=
  AlgebraTwist.linearize_apply_of_algEquiv _ x

end Form

end AlgEquiv

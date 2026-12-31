/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Finiteness.Nilpotent
public import TauCeti.RepresentationTheory.PeriodRing.ChangeOfRing
import TauCeti.LinearAlgebra.End.TensorProduct

/-!
# Operators on period invariants induced by operators on the period ring

Let `B` be an `F`-algebra with an action of `G`, `E` a ring of `G`-invariant scalars of `B` and
`N : B → B` an `F`-linear map commuting with `G` and with the scalars `E`. For an
`F`-representation `ρ` of `G` on `V`, `N ⊗ id` commutes with the diagonal action on `B ⊗[F] V`, so
it restricts to an `E`-linear endomorphism of the period invariants `D_B(V) = (B ⊗[F] V)^G`.

This is how the monodromy operator of `D_pdR`, induced by the derivation `ν` of `B_pdR`, is
obtained, and likewise the monodromy of `D_st` from that of `B_st`. Two general
facts control such an operator:

* if `N` is locally nilpotent and `D_B(V)` is finitely generated over `E`, the induced operator is
  nilpotent;
* if `F` is a field and `φ : B' →ₐ[F] B` is an injective `G`-equivariant `F`-algebra homomorphism
  identifying `B'` with the kernel of `N` and compatible with the scalars `E` (that is,
  `φ (algebraMap E B' e) = algebraMap E B e`), the kernel of the induced operator is the image of
  `D_{B'}(V)` in `D_B(V)`.

## Main definitions

* `Representation.periodInvariantsRTensor`: the endomorphism of `D_B(V)` induced by `N`.

For an `F`-algebra endomorphism `φ` of `B` fixing `E` pointwise (`φ (algebraMap E B e) =
algebraMap E B e`) and an endomorphism `f` of `V` such that `φ ⊗ f` preserves `D_B(V)`, the
restriction of `φ ⊗ f` is `Representation.periodInvariantsEnd`; the operators here are only linear,
such as derivations of `B`, and preserve `D_B(V)` because they commute with `G`.

## Main results

* `Representation.coe_periodInvariantsRTensor_pow_apply`: its iterates are induced by the iterates
  of `N`.
* `Representation.isNilpotent_periodInvariantsRTensor`: it is nilpotent when `N` is locally
  nilpotent and `D_B(V)` is finitely generated.
* `Representation.ker_periodInvariantsRTensor`: its kernel is the image of `D_{B'}(V)` when `B'` is
  the kernel of `N`.

## References

* J.-M. Fontaine, *Arithmétique des représentations galoisiennes p-adiques*, Astérisque 295
  (2004), 1–115, §4.3.
-/

public section

open TensorProduct

namespace Representation

section CommSemiring

variable {F G B V : Type*} [CommSemiring F] [CommSemiring B] [Algebra F B] [AddCommMonoid V]
  [Module F V] [Monoid G] [MulSemiringAction G B] [SMulCommClass G F B]
  (ρ : Representation F G V)
  {E : Type*} [CommSemiring E] [Algebra E B] [SMulCommClass G E B]
  (N : B →ₗ[F] B) (hN : ∀ (g : G) (b : B), N (g • b) = g • N b)
  (hNE : ∀ (e : E) (b : B), N (e • b) = e • N b)

/-- **The operator on period invariants induced by an operator on the period ring.** For an
`F`-linear map `N : B → B` commuting with `G` and with the scalars `E`, the `E`-linear endomorphism
of `D_B(V) = (B ⊗[F] V)^G` given by `N ⊗ id`. -/
def periodInvariantsRTensor : Module.End E (ρ.periodInvariants B E) where
  toFun x := ⟨N.rTensor V x,
    rTensor_mem_periodInvariants ρ N (fun g b ↦ (hN g b).symm) E E x.prop⟩
  map_add' x y := Subtype.ext (map_add _ _ _)
  map_smul' e x := Subtype.ext <| by
    simp only [Submodule.coe_smul_of_tower, RingHom.id_apply]
    induction (x : B ⊗[F] V) using TensorProduct.inductionOn with
    | tmul b v => rw [smul_tmul', LinearMap.rTensor_tmul, LinearMap.rTensor_tmul, hNE, smul_tmul']
    | add y z hy hz => rw [smul_add, map_add, map_add, hy, hz, smul_add]

/-- The operator induced by `N` on `D_B(V)` is `N ⊗ id`. -/
@[simp]
theorem coe_periodInvariantsRTensor_apply (x : ρ.periodInvariants B E) :
    (ρ.periodInvariantsRTensor N hN hNE x : B ⊗[F] V) = N.rTensor V x :=
  (rfl)

/-- The iterates of the operator induced by `N` are the iterates of `N ⊗ id`. -/
@[simp]
theorem coe_periodInvariantsRTensor_pow_apply (n : ℕ) (x : ρ.periodInvariants B E) :
    ((ρ.periodInvariantsRTensor N hN hNE ^ n) x : B ⊗[F] V) = (N.rTensor V ^ n) x := by
  rw [pow_apply_eq_iterate, pow_apply_eq_iterate]
  exact Function.Semiconj.iterate_right (f := Subtype.val)
    (coe_periodInvariantsRTensor_apply ρ N hN hNE) n x

/-- **The induced operator is nilpotent** when `N` is locally nilpotent and the period invariants
are finitely generated over `E`. -/
theorem isNilpotent_periodInvariantsRTensor [Module.Finite E (ρ.periodInvariants B E)]
    (hnil : ∀ b : B, ∃ n : ℕ, (N ^ n) b = 0) :
    IsNilpotent (ρ.periodInvariantsRTensor N hN hNE) := by
  refine Module.End.isNilpotent_iff_of_finite.mpr fun x ↦ ?_
  obtain ⟨n, hn⟩ := Module.End.exists_pow_apply_eq_zero_of_tmul (D := N.rTensor V)
    (fun b v ↦ (hnil b).imp fun n hn ↦ by rw [LinearMap.rTensor_pow, LinearMap.rTensor_tmul, hn,
      zero_tmul]) (x : B ⊗[F] V)
  exact ⟨n, Subtype.ext <| by rw [coe_periodInvariantsRTensor_pow_apply, hn, Submodule.coe_zero]⟩

end CommSemiring

section Field

variable {F G B V : Type*} [Field F] [CommRing B] [Algebra F B] [AddCommGroup V] [Module F V]
  [Monoid G] [MulSemiringAction G B] [SMulCommClass G F B]
  (ρ : Representation F G V)
  {E : Type*} [CommSemiring E] [Algebra E B] [SMulCommClass G E B]
  (N : B →ₗ[F] B) (hN : ∀ (g : G) (b : B), N (g • b) = g • N b)
  (hNE : ∀ (e : E) (b : B), N (e • b) = e • N b)

/-- **The kernel of the induced operator.** Let `F` be a field and `φ : B' →ₐ[F] B` an injective
`G`-equivariant `F`-algebra homomorphism whose image is the kernel of `N`, compatible with the
scalars `E` (`φ (algebraMap E B' e) = algebraMap E B e`). Then the kernel of the operator induced
by `N` on `D_B(V)` is the image of `D_{B'}(V)`. -/
theorem ker_periodInvariantsRTensor {B' : Type*} [CommRing B'] [Algebra F B']
    [MulSemiringAction G B'] [SMulCommClass G F B'] [Algebra E B'] [SMulCommClass G E B']
    (φ : B' →ₐ[F] B) (hφ : ∀ (g : G) (b : B'), g • φ b = φ (g • b))
    (hφE : ∀ e : E, φ (algebraMap E B' e) = algebraMap E B e) (hφinj : Function.Injective φ)
    (hexact : Function.Exact φ N) :
    LinearMap.ker (ρ.periodInvariantsRTensor N hN hNE) =
      LinearMap.range (periodInvariantsMap ρ φ hφ (RingHom.id E) hφE) := by
  have hexV : Function.Exact (φ.toLinearMap.rTensor V) (N.rTensor V) :=
    Module.Flat.rTensor_exact V (f := φ.toLinearMap) (g := N) hexact
  ext x
  rw [LinearMap.mem_ker, LinearMap.mem_range]
  constructor
  · intro hx
    obtain ⟨y, hy⟩ := (hexV x.val).mp (by
      rw [← coe_periodInvariantsRTensor_apply ρ N hN hNE, hx, Submodule.coe_zero])
    have hyinv : y ∈ ρ.periodInvariants B' E := by
      simp_rw [mem_periodInvariants_iff, periodAction_apply]
      refine (invariant_iff_rTensor_invariant ρ φ.toLinearMap hφinj (fun g b ↦ (hφ g b).symm) y).mpr
        fun g ↦ ?_
      rw [← periodAction_apply, hy, ρ.mem_periodInvariants_iff.mp x.prop g]
    exact ⟨⟨y, hyinv⟩, Subtype.ext <| by rw [coe_periodInvariantsMap, hy]⟩
  · rintro ⟨y, rfl⟩
    refine Subtype.ext <| (hexV _).mpr ⟨y.val, ?_⟩
    rw [coe_periodInvariantsMap]

end Field

end Representation

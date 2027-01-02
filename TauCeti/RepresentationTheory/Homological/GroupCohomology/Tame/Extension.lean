/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.GroupCohomology.Tame.DerivedDuality
public import TauCeti.RepresentationTheory.Invariants.InvertibleOrder
import TauCeti.RepresentationTheory.Homological.GroupCohomology.Corestriction

/-!
# The cohomology of an extension of the tame group

Let `P` be a normal subgroup of a group `W` such that `W ⧸ P` is the tame group, with the generators
`F` and `τ` and the relation `F * τ * F⁻¹ = τ ^ q`. The main example is a discretization of the Weil
group of a local field modulo an open subgroup of the wild inertia. There `P` is the finite image of
the wild inertia.

Let `A` be a representation of `W` over a commutative ring `k`. If `Hⁱ(P, A) = 0` for all `i > 0`,
inflation is an isomorphism `RΓ(W ⧸ P, A^P) ≅ RΓ(W, A)`. Thus for perfectness and Tor amplitude it
suffices to impose the module hypotheses on `A^P`.

If the order of `P` is invertible in `k`, this vanishing holds and `A^P` is a direct summand of
`A`. In this case the derived cohomology `RΓ(W, A)`

* is perfect if `A` is finite projective,
* has Tor amplitude in `[0, 2]` if `A` is flat,
* satisfies the analogue `RΓ(W, A)^∨ ≅ RΓ(W, A^∨(χ))[2]` of local Tate duality if `A` is finite
  projective and `W ⧸ P` has a character `χ` with values in `kˣ` such that `χ F = q` and `χ τ = 1`.

The dimension formulas over a field `k` do not require the order of `P` to be invertible. If `A^P`
is finite-dimensional and `H¹(P, A) = 0`, the tame complex of `A^P` computes the dimension of
`H¹(W, A)`. If also `H²(P, A) = 0`, the alternating sum of the dimensions in degrees zero to two
vanishes.

## Main results

The hypotheses on `P`, `k` and `A` are those above.

* `TauCeti.TameCohomology.isPerfect_derivedCochains_of_quotient`: `RΓ(W, A)` is perfect.
* `TauCeti.TameCohomology.torAmplitude_derivedCochains_of_quotient`: it has Tor amplitude in
  `[0, 2]`.
* `TauCeti.TameCohomology.isZero_groupCohomology_add_three_of_quotient`: `Hⁿ(W, A) = 0` for `n ≥ 3`.
  This needs only `Hⁱ(P, A) = 0` for `0 < i ≤ n`, which holds if multiplication by the order of `P`
  is bijective on `A` (`isZero_groupCohomology_add_three_of_quotient_of_bijective_nsmul`).
* `TauCeti.TameCohomology.derivedDualityIsoOfQuotient`,
  `TauCeti.TameCohomology.derivedDualityIsoOfQuotient_hom_naturality`: the natural isomorphism
  `RΓ(W, A)^∨ ≅ RΓ(W, A^∨(χ))[2]`.
* `TauCeti.TameCohomology.finrank_H0_add_finrank_H2_of_quotient`: the Euler relation in degrees
  zero to two.
* `TauCeti.TameCohomology.finrank_H1_of_quotient`: the dimension of `H¹(W, A)`.
* `TauCeti.TameCohomology.finrank_H1_eq_finrank_invariants_of_quotient`: it is the dimension of the
  invariants if `q` is not an eigenvalue of `F` on `A^P`.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*, proof of
  Theorem VIII.1.3 and Proposition VIII.2.2.
-/

public section

noncomputable section

universe u w

open CategoryTheory TauCeti.GraphOfGroups Module Opposite groupCohomology

namespace TauCeti.TameCohomology

section CommRing

open DerivedDeRham DerivedCategory TauCeti.groupCohomology

variable {k W : Type u} [CommRing k] [Group W] {q : ℕ} {P : Subgroup W} [P.Normal]
  (e : PresentedGroup {baumslagSolitarRelator (q : ℤ) 1} ≃* W ⧸ P)

include e in
/-- **The cohomology of an extension of the tame group is zero in a degree `n + 3`** if
`Hⁱ(P, A) = 0` for `0 < i ≤ n + 3`, where `P` is the kernel and `A` the coefficients. -/
theorem isZero_groupCohomology_add_three_of_quotient (A : Rep.{u} k W) (n : ℕ)
    (hA : ∀ i ≤ n + 2, Limits.IsZero (groupCohomology (Rep.res P.subtype A) (i + 1))) :
    Limits.IsZero (groupCohomology A (n + 3)) :=
  have := isIso_HInfRes_f A (n + 2) hA
  (isZero_groupCohomology_add_three e (A.quotientToInvariants P) n).of_iso
    (asIso (HInfRes A P (n + 3)).f).symm

include e in
/-- **The cohomology of an extension of the tame group is zero in degrees at least three**, if
multiplication by the order of the kernel `P` is bijective on the coefficients `A`, for instance if
this order is invertible in `k`. -/
theorem isZero_groupCohomology_add_three_of_quotient_of_bijective_nsmul (A : Rep.{u} k W)
    (hA : Function.Bijective fun a : A ↦ Nat.card P • a) (n : ℕ) :
    Limits.IsZero (groupCohomology A (n + 3)) :=
  isZero_groupCohomology_add_three_of_quotient e A n fun i _ ↦
    have := subsingleton_of_bijective_nsmul (Rep.res P.subtype A) hA i
    ModuleCat.isZero_of_subsingleton _

section Acyclic

variable (A : Rep.{u} k W) [HasDerivedCategory.{w} (ModuleCat.{u} k)]
  (hA : ∀ i, Limits.IsZero (groupCohomology (Rep.res P.subtype A) (i + 1)))

include e hA

/-- **The derived cohomology of an extension of the tame group is perfect** if `Hⁱ(P, A) = 0` for
all `i > 0` and the invariants `A^P` are finite projective over `k`. -/
theorem isPerfect_derivedCochains_of_quotient
    [Module.Finite k (A.quotientToInvariants P)] [Module.Projective k (A.quotientToInvariants P)] :
    IsPerfect k ((derivedCochainsFunctor k W).obj A) :=
  have := isIso_derivedInflation_app.{u, w} A hA
  (isPerfect_derivedCochains e (A.quotientToInvariants P)).of_iso
    (asIso ((derivedInflation k P).app A))

/-- **The derived cohomology of an extension of the tame group has Tor amplitude in `[0, 2]`** if
`Hⁱ(P, A) = 0` for all `i > 0` and the invariants `A^P` are flat over `k`. -/
theorem torAmplitude_derivedCochains_of_quotient [Module.Flat k (A.quotientToInvariants P)] :
    torAmplitude (ModuleCat.{u} k) 0 2 ((derivedCochainsFunctor k W).obj A) :=
  have := isIso_derivedInflation_app.{u, w} A hA
  (torAmplitude _ 0 2).prop_of_iso (asIso ((derivedInflation k P).app A))
    (torAmplitude_derivedCochains e (A.quotientToInvariants P))

end Acyclic

variable (hP : IsUnit (Nat.card P : k)) (A : Rep.{u} k W) [HasDerivedCategory.{w} (ModuleCat.{u} k)]

variable {χ : W ⧸ P →* kˣ} (hF : (χ (e (.of true)) : k) = q) (hτ : χ (e (.of false)) = 1)

/-- **Tate duality for an extension of the tame group.** Let `A` be a representation of `W` on a
finite projective module over a commutative ring `k` in which the order of `P` is invertible, and
let `χ` be the character of `W ⧸ P` with `χ F = q` and `χ τ = 1`. Then the dual of `RΓ(W, A)` is
`RΓ(W, A^∨(χ))[2]`. -/
def derivedDualityIsoOfQuotient [Module.Finite k A] [Module.Projective k A] :
    (derivedDual k ((singleFunctor (ModuleCat k) 0).obj (ModuleCat.of k k))).obj
        (op ((derivedCochainsFunctor k W).obj A)) ≅
      ((derivedCochainsFunctor k W).obj
        (Rep.twistedDual (χ.comp (QuotientGroup.mk' P)) A))⟦(2 : ℤ)⟧ :=
  have := Representation.finite_invariants_of_isUnit hP (A.ρ.comp P.subtype)
  have := Representation.projective_invariants_of_isUnit hP (A.ρ.comp P.subtype)
  (derivedDual k ((singleFunctor (ModuleCat k) 0).obj (ModuleCat.of k k))).mapIso
      ((derivedInflationIso hP).app A).op ≪≫
    derivedDualityIso e (A.quotientToInvariants P) hF hτ ≪≫
    (shiftFunctor _ (2 : ℤ)).mapIso
      ((derivedCochainsFunctor k (W ⧸ P)).mapIso
          (Rep.quotientToInvariantsTwistedDualIso P hP χ A).symm ≪≫
        (derivedInflationIso hP).app (Rep.twistedDual (χ.comp (QuotientGroup.mk' P)) A))

/-- The duality isomorphism for the extension is the one for the tame group and the representation
`A^P`, under the inflation isomorphisms and the identification of the invariants of `A^∨(χ)` with
`(A^P)^∨(χ)`. -/
theorem derivedDualityIsoOfQuotient_hom [Module.Finite k A] [Module.Projective k A] :
    letI : Module.Finite k (A.quotientToInvariants P) :=
      Representation.finite_invariants_of_isUnit hP (A.ρ.comp P.subtype)
    letI : Module.Projective k (A.quotientToInvariants P) :=
      Representation.projective_invariants_of_isUnit hP (A.ρ.comp P.subtype)
    (derivedDualityIsoOfQuotient e hP A hF hτ).hom =
      (derivedDual k ((singleFunctor (ModuleCat k) 0).obj (ModuleCat.of k k))).map
          ((derivedInflation k P).app A).op ≫
        (derivedDualityIso e (A.quotientToInvariants P) hF hτ).hom ≫
          ((derivedCochainsFunctor k (W ⧸ P)).map
              (Rep.quotientToInvariantsTwistedDualIso P hP χ A).inv ≫
            (derivedInflation k P).app
              (Rep.twistedDual (χ.comp (QuotientGroup.mk' P)) A))⟦(2 : ℤ)⟧' := by
  simp only [derivedDualityIsoOfQuotient, Iso.trans_hom, Functor.mapIso_hom, Iso.op_hom,
    Iso.app_hom, Iso.symm_hom, derivedInflationIso_hom]

variable {A} {B : Rep.{u} k W} (φ : A ⟶ B)

/-- **Tate duality for an extension of the tame group is natural** in the representation. -/
@[reassoc]
theorem derivedDualityIsoOfQuotient_hom_naturality [Module.Finite k A] [Module.Projective k A]
    [Module.Finite k B] [Module.Projective k B] :
    (derivedDual k ((singleFunctor (ModuleCat k) 0).obj (ModuleCat.of k k))).map
        ((derivedCochainsFunctor k W).map φ).op ≫
        (derivedDualityIsoOfQuotient e hP A hF hτ).hom =
      (derivedDualityIsoOfQuotient e hP B hF hτ).hom ≫
        ((derivedCochainsFunctor k W).map
          (Rep.twistedDualMap (χ.comp (QuotientGroup.mk' P)) φ))⟦(2 : ℤ)⟧' := by
  have := Representation.finite_invariants_of_isUnit hP (A.ρ.comp P.subtype)
  have := Representation.projective_invariants_of_isUnit hP (A.ρ.comp P.subtype)
  have := Representation.finite_invariants_of_isUnit hP (B.ρ.comp P.subtype)
  have := Representation.projective_invariants_of_isUnit hP (B.ρ.comp P.subtype)
  let φP : A.quotientToInvariants P ⟶ B.quotientToInvariants P :=
    (Rep.quotientToInvariantsFunctor k P).map φ
  -- The squares for the isomorphisms in the definition of the duality isomorphism.
  have s₁ := (CommSq.mk ((derivedInflation k P).naturality φ)).flip.op.map
    (derivedDual k ((singleFunctor (ModuleCat k) 0).obj (ModuleCat.of k k)))
  have s₂ := CommSq.mk (derivedDualityIso_hom_naturality e φP hF hτ).symm
  have s₃ := (CommSq.horiz_inv (f := Rep.quotientToInvariantsTwistedDualIso P hP χ B)
    (i := Rep.quotientToInvariantsTwistedDualIso P hP χ A) (CommSq.mk
      (Rep.quotientToInvariantsTwistedDualIso_hom_naturality P hP χ φ).symm)).map
        (derivedCochainsFunctor k (W ⧸ P))
  have s₄ := CommSq.mk ((derivedInflation k P).naturality
    (Rep.twistedDualMap (χ.comp (QuotientGroup.mk' P)) φ)).symm
  rw [derivedDualityIsoOfQuotient_hom, derivedDualityIsoOfQuotient_hom]
  -- The goal is the outer square of the composite of the squares.
  exact (s₁.horiz_comp (s₂.horiz_comp ((s₃.horiz_comp s₄).map (shiftFunctor _ (2 : ℤ))))).w.symm

end CommRing

section Field

open TauCeti.groupCohomology

variable {k W : Type u} [Field k] [Group W] {q : ℕ} (P : Subgroup W) [P.Normal]
  (e : PresentedGroup {baumslagSolitarRelator (q : ℤ) 1} ≃* W ⧸ P) (A : Rep.{u} k W)
  [FiniteDimensional k (A.quotientToInvariants P)]

include e in
/-- **The Euler relation in degrees zero to two for an extension of the tame group.** It holds over
a field when `A^P` is finite-dimensional and `H¹(P, A) = H²(P, A) = 0`. -/
theorem finrank_H0_add_finrank_H2_of_quotient
    (hA : ∀ i ≤ 1, Limits.IsZero (groupCohomology (Rep.res P.subtype A) (i + 1))) :
    finrank k (H0 A) + finrank k (H2 A) = finrank k (H1 A) := by
  -- `infNatTrans k P 0` goes from `H0 (A.quotientToInvariants P)` to `H0 A` by definition.
  have h₀ : finrank k (H0 (A.quotientToInvariants P)) = finrank k (H0 A) :=
    (asIso ((infNatTrans k P 0).app A)).toLinearEquiv.finrank_eq
  have h := finrank_groupCohomology_succ_quotientToInvariants (S := P) A
  rw [← h₀, ← h 0 (fun i hi ↦ hA i (hi.trans zero_le_one)), ← h 1 hA]
  exact finrank_H0_add_finrank_H2 e (A.quotientToInvariants P)

/-- **The dimension of `H¹` of an extension of the tame group.** If `A^P` is finite-dimensional
over a field and `H¹(P, A) = 0`, it is the sum of the dimension of the `W`-invariants and the
dimension of the cokernel of the second differential of the tame complex of `A^P`. -/
theorem finrank_H1_of_quotient (hA : Limits.IsZero (H1 (Rep.res P.subtype A))) :
    finrank k (H1 A) = finrank k A.ρ.invariants +
      finrank k (A.quotientToInvariants P ⧸ LinearMap.range
        (d₁ q ((A.quotientToInvariants P).ρ (e (.of true)))
          ((A.quotientToInvariants P).ρ (e (.of false))))) := by
  rw [← finrank_groupCohomology_succ_quotientToInvariants (S := P) A 0
      (fun i hi ↦ Nat.eq_zero_of_le_zero hi ▸ hA), finrank_H1 e,
    ← (A.ρ.quotientToInvariantsInvariantsEquiv P).finrank_eq]

/-- Suppose `A^P` is finite-dimensional over a field and `H¹(P, A) = 0`. If `q` is not an
eigenvalue of the Frobenius generator on `A^P`, then `H¹(W, A)` has the dimension of the
`W`-invariants. -/
theorem finrank_H1_eq_finrank_invariants_of_quotient
    (hA : Limits.IsZero (H1 (Rep.res P.subtype A)))
    (h : ¬End.HasEigenvalue ((A.quotientToInvariants P).ρ (e (.of true))) (q : k)) :
    finrank k (H1 A) = finrank k A.ρ.invariants := by
  rw [← finrank_groupCohomology_succ_quotientToInvariants (S := P) A 0
      (fun i hi ↦ Nat.eq_zero_of_le_zero hi ▸ hA), finrank_H1_eq_finrank_invariants e _ h,
    ← (A.ρ.quotientToInvariantsInvariantsEquiv P).finrank_eq]

end Field

end TauCeti.TameCohomology

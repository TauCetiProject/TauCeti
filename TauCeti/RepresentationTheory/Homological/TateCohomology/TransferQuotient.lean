/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Cyclic.Automorphism
public import TauCeti.RepresentationTheory.Homological.TateCohomology.Periodic
public import TauCeti.RingTheory.Invariant.TateDiagonal

/-!
# Even-degree Tate cohomology of a ring automorphism of finite period

Throughout, `Hⁿ(G, M)` denotes the Tate cohomology `tateCohomology M n` in an integer degree `n`.

Let `σ` be a ring automorphism of a commutative ring `A` with `σ ^ p = 1`, `p > 0`. Then
`C_p = Multiplicative (ZMod p)` acts on the additive group of `A` with generator acting by `σ`:
this is the integral representation `(σ : A ≃+ A).cyclicRep`. The fixed points of the generator
form the fixed subring `A^σ`, and the norm is the cyclic transfer
`Tr a = a + σ a + ⋯ + σ^(p-1) a`. So, by the periodicity of the Tate cohomology of a cyclic
group, in every even degree `n` the Tate cohomology `Hⁿ(C_p, A)` is, as an abelian group, the
quotient `A^σ / Tr(A)` of the fixed subring by the transfer ideal `RingEquiv.transferIdeal σ p`
(`RingEquiv.tateCohomologyEvenLinearEquiv`). The equivalence sends the class of a fixed element
`b` to the coset of `b` (`RingEquiv.tateCohomologyEvenLinearEquiv_tateCohomologyπEven`). In
degree zero, `A^σ / Tr(A)` is the quotient `Mᴳ / N_G M` of invariants by norms through which
`TauCeti.TateCohomology.H0IsoNormQuotient` describes `H⁰(G, M)`, for this representation `M`.

For `p` prime the quotient `A^σ / Tr(A)` is the target of the Tate diagonal
`RingEquiv.tateDiagonal`, the ring homomorphism `a ↦ [Nm a]`; under the equivalence, the Tate
diagonal of `a` is the Tate class of the norm `Nm a`
(`RingEquiv.tateCohomologyEvenLinearEquiv_symm_tateDiagonal`). The comparison is additive only:
it does not say that a multiplicative structure on Tate cohomology induces the Tate diagonal.

## Main definitions

* `RingEquiv.tateCohomologyEvenLinearEquiv σ hσ n hn`: for even `n`, the `ℤ`-linear equivalence
  between `Hⁿ(C_p, A)` and the fixed subring of `σ` modulo the transfer ideal.

## Main results

* `RingEquiv.mem_ker_cyclicRep_applyAsHom_sub_iff`, `RingEquiv.mem_range_cyclicRep_norm_iff`:
  the fixed points of the generator are the fixed subring, and the norms are the transfers.
* `RingEquiv.tateCohomologyEvenLinearEquiv_tateCohomologyπEven`,
  `RingEquiv.tateCohomologyEvenLinearEquiv_symm_mk`: the equivalence matches the Tate class of a
  fixed element with its coset.
* `RingEquiv.tateCohomologyEvenLinearEquiv_symm_tateDiagonal`: the Tate diagonal of `a`
  corresponds to the Tate class of `Nm a`.

## References

* T. Feng, *Smith theory and cyclic base change functoriality*, Forum Math. Pi **12** (2024),
  e1, Definition 5.14.
-/

public noncomputable section

open CategoryTheory Rep Rep.FiniteCyclicGroup
open Multiplicative (mem_zpowers_ofAdd_one)

namespace RingEquiv

-- `tateCohomology` takes representations whose coefficient ring, group and module share a
-- universe, here that of `ℤ`.
variable {A : Type} [CommRing A] {p : ℕ} [NeZero p] {σ : A ≃+* A}

omit [NeZero p] in
/-- If `σ ^ p = 1`, the underlying additive automorphism of `σ` has `p`-th iterate the identity,
so it defines a cyclic representation of `C_p`. -/
theorem iterate_toAddEquiv_eq_id (hσ : σ ^ p = 1) : (⇑(σ : A ≃+ A))^[p] = id := by
  simpa [← RingAut.coe_pow] using congrArg DFunLike.coe hσ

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

/-- The map sending a fixed point of the generator in the cyclic representation of `σ`, that is a
fixed element of `σ`, to its coset modulo the transfer ideal. -/
private def fixedMkQ (hσ : σ ^ p = 1) :
    LinearMap.ker (applyAsHom ((σ : A ≃+ A).cyclicRep (iterate_toAddEquiv_eq_id hσ))
      (.ofAdd 1) - 𝟙 _).hom.toLinearMap →ₗ[ℤ]
      (σ : A →+* A).eqLocus (RingHom.id A) ⧸ σ.transferIdeal p :=
  AddMonoidHom.toIntLinearMap <| (Ideal.Quotient.mk _).toAddMonoidHom.comp
    { toFun x := ⟨x, (mem_ker_cyclicRep_applyAsHom_sub_iff hσ x).1 x.property⟩
      map_zero' := rfl
      map_add' _ _ := rfl }

private theorem fixedMkQ_apply (hσ : σ ^ p = 1)
    (x : LinearMap.ker (applyAsHom ((σ : A ≃+ A).cyclicRep (iterate_toAddEquiv_eq_id hσ))
      (.ofAdd 1) - 𝟙 _).hom.toLinearMap) :
    fixedMkQ hσ x =
      Ideal.Quotient.mk _ ⟨x, (mem_ker_cyclicRep_applyAsHom_sub_iff hσ x).1 x.property⟩ :=
  (rfl)

private theorem fixedMkQ_surjective (hσ : σ ^ p = 1) : Function.Surjective (fixedMkQ hσ) :=
  Ideal.Quotient.mk_surjective.forall.2 fun b ↦
    ⟨⟨b, (mem_ker_cyclicRep_applyAsHom_sub_iff hσ b).2 b.property⟩, fixedMkQ_apply hσ _⟩

/-- A fixed element represents the zero class in an even Tate degree exactly when its coset
modulo transfers vanishes, since both say that it is a transfer. -/
private theorem ker_tateCohomologyπEven_eq_ker_fixedMkQ (hσ : σ ^ p = 1) (n : ℤ) (hn : Even n) :
    LinearMap.ker (tateCohomologyπEven ((σ : A ≃+ A).cyclicRep (iterate_toAddEquiv_eq_id hσ))
      (.ofAdd 1) mem_zpowers_ofAdd_one n hn).hom = LinearMap.ker (fixedMkQ hσ) := by
  ext x
  rw [LinearMap.mem_ker, LinearMap.mem_ker, tateCohomologyπEven_eq_zero_iff,
    mem_range_cyclicRep_norm_iff hσ, fixedMkQ_apply, Ideal.Quotient.eq_zero_iff_mem,
    mem_transferIdeal_iff]

variable (σ) in
/-- **Even-degree Tate cohomology of a ring automorphism.** If `σ ^ p = 1`, then for every even
integer `n` the Tate cohomology `Hⁿ(C_p, A)` of the cyclic representation of `σ` on the additive
group of `A` is the fixed subring of `σ` modulo the transfer ideal. It sends the class of a fixed
element to its coset (`RingEquiv.tateCohomologyEvenLinearEquiv_tateCohomologyπEven`). -/
def tateCohomologyEvenLinearEquiv (hσ : σ ^ p = 1) (n : ℤ) (hn : Even n) :
    tateCohomology ((σ : A ≃+ A).cyclicRep (iterate_toAddEquiv_eq_id hσ)) n ≃ₗ[ℤ]
      (σ : A →+* A).eqLocus (RingHom.id A) ⧸ σ.transferIdeal p :=
  (LinearMap.quotKerEquivOfSurjective _ (tateCohomologyπEven_surjective _ _ _ n hn)).symm ≪≫ₗ
    Submodule.quotEquivOfEq _ _ (ker_tateCohomologyπEven_eq_ker_fixedMkQ hσ n hn) ≪≫ₗ
    LinearMap.quotKerEquivOfSurjective _ (fixedMkQ_surjective hσ)

/-- The equivalence `RingEquiv.tateCohomologyEvenLinearEquiv` sends the Tate class of a fixed
element `b` to the coset of `b`. -/
@[simp]
theorem tateCohomologyEvenLinearEquiv_tateCohomologyπEven (hσ : σ ^ p = 1) (n : ℤ) (hn : Even n)
    (b : LinearMap.ker (applyAsHom ((σ : A ≃+ A).cyclicRep (iterate_toAddEquiv_eq_id hσ))
      (.ofAdd 1) - 𝟙 _).hom.toLinearMap) :
    (dsimp% only σ.tateCohomologyEvenLinearEquiv hσ n hn
        (tateCohomologyπEven ((σ : A ≃+ A).cyclicRep (iterate_toAddEquiv_eq_id hσ)) (.ofAdd 1)
          mem_zpowers_ofAdd_one n hn b)) =
      Ideal.Quotient.mk _ ⟨b, (mem_ker_cyclicRep_applyAsHom_sub_iff hσ b).1 b.property⟩ := by
  rw [tateCohomologyEvenLinearEquiv, LinearEquiv.trans_apply, LinearEquiv.trans_apply,
    LinearMap.quotKerEquivOfSurjective_symm_apply, Submodule.quotEquivOfEq_mk,
    LinearMap.quotKerEquivOfSurjective_apply_mk, fixedMkQ_apply]

/-- The inverse of `RingEquiv.tateCohomologyEvenLinearEquiv` sends the coset of a fixed element
`b` to the Tate class of `b`. -/
@[simp]
theorem tateCohomologyEvenLinearEquiv_symm_mk (hσ : σ ^ p = 1) (n : ℤ) (hn : Even n)
    (b : (σ : A →+* A).eqLocus (RingHom.id A)) :
    (σ.tateCohomologyEvenLinearEquiv hσ n hn).symm (Ideal.Quotient.mk _ b) =
      tateCohomologyπEven ((σ : A ≃+ A).cyclicRep (iterate_toAddEquiv_eq_id hσ)) (.ofAdd 1)
        mem_zpowers_ofAdd_one n hn
        ⟨b, (mem_ker_cyclicRep_applyAsHom_sub_iff hσ b).2 b.property⟩ := by
  rw [LinearEquiv.symm_apply_eq, tateCohomologyEvenLinearEquiv_tateCohomologyπEven]

/-- For `p` prime, the Tate diagonal `a ↦ [Nm a]` corresponds, under
`RingEquiv.tateCohomologyEvenLinearEquiv`, to the Tate class of the norm `Nm a`. -/
theorem tateCohomologyEvenLinearEquiv_symm_tateDiagonal [Fact p.Prime] (hσ : σ ^ p = 1) (n : ℤ)
    (hn : Even n) (a : A) :
    (σ.tateCohomologyEvenLinearEquiv hσ n hn).symm (σ.tateDiagonal hσ a) =
      tateCohomologyπEven ((σ : A ≃+ A).cyclicRep (iterate_toAddEquiv_eq_id hσ)) (.ofAdd 1)
        mem_zpowers_ofAdd_one n hn
        ⟨σ.cyclicNorm p a,
          (mem_ker_cyclicRep_applyAsHom_sub_iff hσ _).2 (cyclicNorm_mem_eqLocus hσ a)⟩ := by
  rw [tateDiagonal_apply, tateCohomologyEvenLinearEquiv_symm_mk]

end RingEquiv

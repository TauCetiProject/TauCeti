/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Coset.Basic
public import TauCeti.RepresentationTheory.FreeOfBasis

/-!
# The regular representation restricted along an injective homomorphism

Let `p : M →* N` be an injective homomorphism of groups. Restricting the left regular
representation of `N` on `k[N]` along `p` gives a representation of `M` that is free, with one
generator for each coset of the image of `p`: the group `N` is the disjoint union of the cosets
`p(M) n`, on each of which `M` acts simply transitively by left multiplication through `p`.
So `(leftRegular k N).comp p` is equivalent to the free representation of `M` on `N ⧸ p.range`
(`Representation.freeEquivLeftRegularComp`), the generator of the coset `q` corresponding to the
monomial at the inverse `q.out⁻¹` of its chosen representative, which lies in the right coset
`p(M) q.out⁻¹` (`Representation.freeEquivLeftRegularComp_single`). This is the
representation-theoretic form of `TauCeti.MonoidAlgebra.basisCosets`.

## Main definitions

* `Representation.freeEquivLeftRegularComp`: the regular representation of `N` restricted along an
  injective `p : M →* N` is the free representation of `M` on the cosets of `p.range`.
-/

public section

noncomputable section

open MonoidAlgebra

namespace Representation

variable (k : Type*) {M N : Type*} [CommSemiring k] [Group M] [Group N]

/-- The bijection `(q, m) ↦ p m * q.out⁻¹` from `Σ _ : N ⧸ p.range, M` onto `N`, obtained by
inverting the decomposition of `N` into left cosets of `p.range`. -/
private def cosetSigmaEquiv (p : M →* N) (hp : Function.Injective p) :
    (Σ _ : N ⧸ p.range, M) ≃ N :=
  (_root_.Equiv.sigmaEquivProd _ _).trans <|
    (_root_.Equiv.prodCongr (_root_.Equiv.refl _)
      ((_root_.Equiv.inv M).trans (MonoidHom.ofInjective hp).toEquiv)).trans
        (Subgroup.groupEquivQuotientProdSubgroup.symm.trans (_root_.Equiv.inv N))

private theorem cosetSigmaEquiv_apply (p : M →* N) (hp : Function.Injective p)
    (q : N ⧸ p.range) (m : M) : cosetSigmaEquiv p hp ⟨q, m⟩ = p m * q.out⁻¹ := by
  simp [cosetSigmaEquiv, Subgroup.groupEquivQuotientProdSubgroup_symm_apply,
    MonoidHom.ofInjective_apply]

/-- **The regular representation restricted along an injective homomorphism is free on the
cosets.** For an injective `p : M →* N`, the left regular representation of `N` restricted to `M`
along `p` is the free representation of `M` on `N ⧸ p.range`. The generator `single q (single m r)`
corresponds to the monomial `single (p m * q.out⁻¹) r`
(`Representation.freeEquivLeftRegularComp_single`). -/
def freeEquivLeftRegularComp (p : M →* N) (hp : Function.Injective p) :
    (free k M (N ⧸ p.range)).Equiv ((leftRegular k N).comp p) :=
  freeEquivOfBasis ((leftRegular k N).comp p) (MonoidAlgebra.basis N k) (cosetSigmaEquiv p hp)
    fun g h q ↦ by simp [cosetSigmaEquiv_apply, mul_assoc]

/-- The generator `single q (single m r)` of the free representation on the cosets corresponds to
the monomial `single (p m * q.out⁻¹) r`. -/
@[simp]
theorem freeEquivLeftRegularComp_single (p : M →* N) (hp : Function.Injective p)
    (q : N ⧸ p.range) (m : M) (r : k) :
    freeEquivLeftRegularComp k p hp (Finsupp.single q (single m r)) = single (p m * q.out⁻¹) r := by
  rw [freeEquivLeftRegularComp, freeEquivOfBasis_single, cosetSigmaEquiv_apply, basis_apply,
    smul_single, smul_eq_mul, mul_one]

end Representation

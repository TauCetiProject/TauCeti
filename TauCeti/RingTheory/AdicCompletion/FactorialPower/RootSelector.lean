/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.End.GenEigenspaceProjection
public import TauCeti.RingTheory.AdicCompletion.FactorialPower
import TauCeti.LinearAlgebra.End.CompositionRange

/-!
# Root selectors and joint root selectors

Let `R` be a commutative ring with an ideal `I`, and let `S` be an `R`-algebra which is
`I`-adically complete with finite quotients `S ⧸ I ^ k • S`; the typical case is a finite algebra
over a complete noetherian local ring `O` with finite residue field, such as a Hecke algebra. For
`t : S` and `c : R` the **root selector**

  `e(t, c) = 1 - lim_n (t - c) ^ n !`

is the complement of the factorial idempotent (`Ideal.factorialIdempotent`) of `t - c`. It cuts out
the summand of `S` on which `t - c` is topologically nilpotent, that is, on which `c` is the
residual eigenvalue of `t`.

For two commuting elements `t` and `u` and scalars `c`, `d`, the **joint root selector** is the
product `e(t, c) * e(u, d)`. It cuts out the summand on which both `t - c` and `u - d` are
topologically nilpotent. In the ordinary theory of Siegel modular forms of weight `(a, 2)`,
`t` and `u` are the `p`-operators `T_{p,1}` and `Q_{p,2}`, and `c = α + β`, `d = α * β` for the
ordinary roots `α`, `β`. The joint selector is the product of the two complements, not the
complement of the factorial idempotent of the product `(t - c) * (u - d)`: the latter cuts out the
summand on which *at least one* of the two differences is topologically nilpotent.

## Main definitions

* `Ideal.rootSelector I t c`: the root selector `1 - lim_n (t - c) ^ n !`.
* `Ideal.jointRootSelector I t c u d`: the joint root selector `e(t, c) * e(u, d)`.

## Main results

* `Ideal.isIdempotentElem_rootSelector`, `Ideal.isIdempotentElem_jointRootSelector`: the
  selectors are idempotent, the joint one when `t` and `u` commute.
* `Commute.rootSelector_right`, `Commute.jointRootSelector_right`: the selectors commute with
  everything that commutes with `t` and `u`.
* `Ideal.one_sub_jointRootSelector`: the complement of the joint selector is the sum of the
  factorial idempotent of `t - c` (where `t - c` is invertible) and the summand on which `t - c` is
  topologically nilpotent but `u - d` is invertible.
* `AlgHom.map_rootSelector`, `AlgHom.map_jointRootSelector`: the selectors are natural for
  algebra homomorphisms, for instance for reduction of coefficients modulo `ϖ ^ m`.
* `Ideal.Quotient.mk_rootSelector`, `Ideal.Quotient.mk_jointRootSelector`: for commutative `S`,
  modulo a prime ideal `𝔪` over `I` the joint selector is `1` when both `t ≡ c` and `u ≡ d`
  modulo `𝔪`, and `0` otherwise.
* `Ideal.range_lsmul_rootSelector`, `Ideal.range_lsmul_jointRootSelector`: **finite-level
  selected images.** On a module `M` killed by a power of `I`, for instance a module over
  `O ⧸ ϖ ^ m` or a vector space over the residue field, the image of the root selector is the
  generalized eigenspace `maxGenEigenspace t c`, and the image of the joint root selector is
  the intersection of the generalized eigenspaces `maxGenEigenspace t c` and
  `maxGenEigenspace u d`. Membership allows separate exponents for the two operators.
* `Ideal.lsmul_rootSelector_eq_maxGenEigenspaceProjection`: on a finite module killed by a power
  of `I`, the root selector acts as `Module.End.maxGenEigenspaceProjection`, the projection onto
  the maximal generalized eigenspace, so the finite-level API of
  `TauCeti.LinearAlgebra.End.GenEigenspaceProjection` (joint projections, kernels, naturality)
  applies to the selectors and, through `map_mul`, to the joint selector.

## References

* F. Calegari, D. Geraghty, *Minimal modularity lifting for nonregular symplectic
  representations*, Duke Math. J. 169 (2020), §6.3, p. 841 and §6.4, p. 845.
* H. Hida, *Iwasawa modules attached to congruences of cusp forms*, Ann. Sci. École Norm. Sup.
  19 (1986), §1.
-/

public section

open Filter Module
open scoped Nat

namespace Ideal

variable {R S : Type*} [CommRing R] [Ring S] [Algebra R S] (I : Ideal R)

/-- The **root selector** `e(t, c) = 1 - lim_n (t - c) ^ n !`: the complement of the factorial
idempotent of `t - c`. It cuts out the summand on which `t - c` is topologically nilpotent. -/
noncomputable def rootSelector (t : S) (c : R) : S :=
  1 - I.factorialIdempotent (t - algebraMap R S c)

theorem rootSelector_def (t : S) (c : R) :
    I.rootSelector t c = 1 - I.factorialIdempotent (t - algebraMap R S c) := by
  rw [rootSelector]

/-- The **joint root selector** `e(t, c) * e(u, d)`: the product of the root selectors of `t` at
`c` and of `u` at `d`. When `t` and `u` commute it cuts out the summand on which both `t - c` and
`u - d` are topologically nilpotent. -/
noncomputable def jointRootSelector (t : S) (c : R) (u : S) (d : R) : S :=
  I.rootSelector t c * I.rootSelector u d

theorem jointRootSelector_def (t : S) (c : R) (u : S) (d : R) :
    I.jointRootSelector t c u d = I.rootSelector t c * I.rootSelector u d := by
  rw [jointRootSelector]

variable {I}

/-- The root selector of `t` at `c` is `1` when `t - c` is nilpotent. -/
theorem rootSelector_eq_one_of_isNilpotent [IsHausdorff I S] {t : S} {c : R}
    (h : IsNilpotent (t - algebraMap R S c)) : I.rootSelector t c = 1 := by
  rw [rootSelector_def, factorialIdempotent_eq_zero_of_isNilpotent h, sub_zero]

/-- The root selector of a scalar `c` at `c` is `1`. -/
@[simp]
theorem rootSelector_algebraMap_self [IsHausdorff I S] (c : R) :
    I.rootSelector (algebraMap R S c) c = 1 := by
  rw [rootSelector_def, sub_self, factorialIdempotent_zero, sub_zero]

/-- **Naturality of the root selector.** An algebra homomorphism out of an `I`-adically
precomplete algebra with finite quotients `S ⧸ I ^ k • S`, into an `I`-adically separated
algebra, carries the root selector of `t` at `c` to that of its image. -/
@[simp]
theorem _root_.AlgHom.map_rootSelector {S' : Type*} [Ring S'] [Algebra R S']
    [∀ k, Finite (S ⧸ (I ^ k • ⊤ : Submodule R S))] [IsPrecomplete I S] [IsHausdorff I S']
    (f : S →ₐ[R] S') (t : S) (c : R) : f (I.rootSelector t c) = I.rootSelector (f t) c := by
  rw [rootSelector_def, rootSelector_def, map_sub, map_one, f.map_factorialIdempotent, map_sub,
    f.commutes]

/-- **Naturality of the joint root selector** for algebra homomorphisms. -/
@[simp]
theorem _root_.AlgHom.map_jointRootSelector {S' : Type*} [Ring S'] [Algebra R S']
    [∀ k, Finite (S ⧸ (I ^ k • ⊤ : Submodule R S))] [IsPrecomplete I S] [IsHausdorff I S']
    (f : S →ₐ[R] S') (t : S) (c : R) (u : S) (d : R) :
    f (I.jointRootSelector t c u d) = I.jointRootSelector (f t) c (f u) d := by
  rw [jointRootSelector_def, jointRootSelector_def, map_mul, f.map_rootSelector,
    f.map_rootSelector]

/-- **The complement of the joint root selector** is the sum of the factorial idempotent of
`t - c`, which cuts out the summand on which `t - c` is invertible, and the product of the root
selector of `t` at `c` with the factorial idempotent of `u - d`, which cuts out the summand on
which `t - c` is topologically nilpotent and `u - d` is invertible. When `t` and `u` commute and
`S` is complete these are orthogonal idempotents; neither `t - c` nor `u - d` need be invertible
on the whole complement. -/
theorem one_sub_jointRootSelector (t : S) (c : R) (u : S) (d : R) :
    1 - I.jointRootSelector t c u d =
      I.factorialIdempotent (t - algebraMap R S c) +
        I.rootSelector t c * I.factorialIdempotent (u - algebraMap R S d) := by
  rw [jointRootSelector_def, rootSelector_def, rootSelector_def]
  noncomm_ring

section Complete

variable [∀ k, Finite (S ⧸ (I ^ k • ⊤ : Submodule R S))] [IsAdicComplete I S]

/-- The root selector is idempotent. -/
theorem isIdempotentElem_rootSelector (t : S) (c : R) : IsIdempotentElem (I.rootSelector t c) :=
  (isIdempotentElem_factorialIdempotent _).one_sub

/-- The root selector of `t` commutes with every element commuting with `t`. -/
theorem _root_.Commute.rootSelector_right {s t : S} (h : Commute s t) (c : R) :
    Commute s (I.rootSelector t c) :=
  (Commute.one_right s).sub_right
    (h.sub_right (Algebra.commutes c s).symm).factorialIdempotent_right

/-- The root selector of `t` commutes with `t`. -/
theorem commute_rootSelector (t : S) (c : R) : Commute t (I.rootSelector t c) :=
  (Commute.refl t).rootSelector_right c

/-- The root selector of `t` at `c` is `0` when `t - c` is a unit. -/
theorem rootSelector_eq_zero_of_isUnit {t : S} {c : R} (h : IsUnit (t - algebraMap R S c)) :
    I.rootSelector t c = 0 := by
  rw [rootSelector_def, factorialIdempotent_eq_one_of_isUnit h, sub_self]

/-- Root selectors of commuting elements commute. -/
theorem commute_rootSelector_rootSelector {t u : S} (h : Commute t u) (c d : R) :
    Commute (I.rootSelector t c) (I.rootSelector u d) :=
  ((h.rootSelector_right d).symm.rootSelector_right c).symm

/-- The joint root selector of commuting elements is idempotent. -/
theorem isIdempotentElem_jointRootSelector {t u : S} (h : Commute t u) (c d : R) :
    IsIdempotentElem (I.jointRootSelector t c u d) :=
  (isIdempotentElem_rootSelector t c).mul_of_commute (commute_rootSelector_rootSelector h c d)
    (isIdempotentElem_rootSelector u d)

/-- The joint root selector of commuting elements does not depend on their order. -/
theorem jointRootSelector_comm {t u : S} (h : Commute t u) (c d : R) :
    I.jointRootSelector t c u d = I.jointRootSelector u d t c :=
  (commute_rootSelector_rootSelector h c d).eq

/-- The joint root selector of `t` and `u` commutes with every element commuting with both. -/
theorem _root_.Commute.jointRootSelector_right {s t u : S} (ht : Commute s t) (hu : Commute s u)
    (c d : R) : Commute s (I.jointRootSelector t c u d) :=
  (ht.rootSelector_right c).mul_right (hu.rootSelector_right d)

end Complete

/-- **The root selector modulo a prime ideal.** Let `S` be commutative, `I`-adically precomplete
with finite quotients `S ⧸ I ^ k • S`, and let `𝔪` be a prime ideal of `S` containing the
extension of `I`. Modulo `𝔪`, the root selector of `t` at `c` is `1` if `t ≡ c` modulo `𝔪`, and
`0` otherwise. -/
theorem Quotient.mk_rootSelector {S : Type*} [CommRing S] [Algebra R S]
    [∀ k, Finite (S ⧸ (I ^ k • ⊤ : Submodule R S))] [IsPrecomplete I S] (𝔪 : Ideal S)
    [𝔪.IsPrime] (hI : I.map (algebraMap R S) ≤ 𝔪) (t : S) (c : R)
    [Decidable (t - algebraMap R S c ∈ 𝔪)] :
    Quotient.mk 𝔪 (I.rootSelector t c) = if t - algebraMap R S c ∈ 𝔪 then 1 else 0 := by
  rw [rootSelector_def, map_sub, map_one, Quotient.mk_factorialIdempotent 𝔪 hI]
  split_ifs <;> simp

/-- **The joint root selector modulo a prime ideal.** Modulo a prime ideal `𝔪` over `I`, the joint
root selector is `1` if `t ≡ c` and `u ≡ d` modulo `𝔪`, and `0` otherwise: on every residual
factor outside the selected one, at least one of `t - c` and `u - d` is invertible. -/
theorem Quotient.mk_jointRootSelector {S : Type*} [CommRing S] [Algebra R S]
    [∀ k, Finite (S ⧸ (I ^ k • ⊤ : Submodule R S))] [IsPrecomplete I S] (𝔪 : Ideal S)
    [𝔪.IsPrime] (hI : I.map (algebraMap R S) ≤ 𝔪) (t : S) (c : R) (u : S) (d : R)
    [Decidable (t - algebraMap R S c ∈ 𝔪)] [Decidable (u - algebraMap R S d ∈ 𝔪)] :
    Quotient.mk 𝔪 (I.jointRootSelector t c u d) =
      if t - algebraMap R S c ∈ 𝔪 ∧ u - algebraMap R S d ∈ 𝔪 then 1 else 0 := by
  rw [jointRootSelector_def, map_mul, Quotient.mk_rootSelector 𝔪 hI,
    Quotient.mk_rootSelector 𝔪 hI, ite_zero_mul_ite_zero, mul_one]

section Module

variable {M : Type*} [AddCommGroup M] [Module R M] [Module S M] [IsScalarTower R S M]
  [∀ k, Finite (S ⧸ (I ^ k • ⊤ : Submodule R S))]

/-- The root selector of `t` at `c` acts on a module killed by `I ^ k` as the identity exactly on
the generalized eigenspace of `t` for `c`. -/
theorem rootSelector_smul_eq_self_iff [IsPrecomplete I S] {k : ℕ}
    (hM : IsTorsionBySet R M (I ^ k : Ideal R)) {t : S} {c : R} {m : M} :
    I.rootSelector t c • m = m ↔ m ∈ (Algebra.lsmul R R M t).maxGenEigenspace c := by
  have hpow (n : ℕ) : ((Algebra.lsmul R R M t - c • (1 : Module.End R M)) ^ n) m =
      (t - algebraMap R S c) ^ n • m := by
    rw [← Algebra.algebraMap_eq_smul_one, ← (Algebra.lsmul R R M : S →ₐ[R] _).commutes,
      ← map_sub, ← map_pow, Algebra.lsmul_apply]
  rw [rootSelector_def, sub_smul, one_smul, sub_eq_self, factorialIdempotent_smul_eq_zero_iff hM,
    Module.End.mem_maxGenEigenspace]
  simp only [hpow]

/-- **The image of the root selector at finite level.** On a module killed by `I ^ k`, the image
of the root selector of `t` at `c` is the generalized eigenspace of `t` for `c`. -/
theorem range_lsmul_rootSelector [IsAdicComplete I S] {k : ℕ}
    (hM : IsTorsionBySet R M (I ^ k : Ideal R)) (t : S) (c : R) :
    LinearMap.range (Algebra.lsmul R R M (I.rootSelector t c)) =
      (Algebra.lsmul R R M t).maxGenEigenspace c := by
  ext m
  rw [LinearMap.IsIdempotentElem.mem_range_iff
    ((isIdempotentElem_rootSelector t c).map (Algebra.lsmul R R M)),
    Algebra.lsmul_apply, rootSelector_smul_eq_self_iff hM]

/-- **The selected image at finite level.** On a module killed by `I ^ k`, for instance a module
over `O ⧸ ϖ ^ m` or a vector space over the residue field, the image of the joint root selector of
commuting `t` and `u` at `c` and `d` is the intersection of the generalized eigenspace of `t`
for `c` and that of `u` for `d`. -/
theorem range_lsmul_jointRootSelector [IsAdicComplete I S] {k : ℕ}
    (hM : IsTorsionBySet R M (I ^ k : Ideal R)) {t u : S} (h : Commute t u) (c d : R) :
    LinearMap.range (Algebra.lsmul R R M (I.jointRootSelector t c u d)) =
      (Algebra.lsmul R R M t).maxGenEigenspace c ⊓ (Algebra.lsmul R R M u).maxGenEigenspace d := by
  rw [jointRootSelector_def, map_mul, Module.End.range_mul_eq_inf_of_isCompl_ker_range _
      ((commute_rootSelector_rootSelector h c d).map _)
      (LinearMap.IsIdempotentElem.isCompl
        ((isIdempotentElem_rootSelector t c).map (Algebra.lsmul R R M))).symm,
    range_lsmul_rootSelector hM, range_lsmul_rootSelector hM]

/-- The joint root selector of commuting elements acts on a module killed by `I ^ k` as the
identity exactly on the intersection of the generalized eigenspace of `t` for `c` and that of `u`
for `d`. -/
theorem jointRootSelector_smul_eq_self_iff [IsAdicComplete I S] {k : ℕ}
    (hM : IsTorsionBySet R M (I ^ k : Ideal R)) {t u : S} (h : Commute t u) {c d : R} {m : M} :
    I.jointRootSelector t c u d • m = m ↔
      m ∈ (Algebra.lsmul R R M t).maxGenEigenspace c ⊓
        (Algebra.lsmul R R M u).maxGenEigenspace d := by
  rw [← range_lsmul_jointRootSelector hM h, LinearMap.IsIdempotentElem.mem_range_iff
    ((isIdempotentElem_jointRootSelector h c d).map (Algebra.lsmul R R M)), Algebra.lsmul_apply]

/-- **The root selector is the projection onto the generalized eigenspace.** On a finite module
killed by `I ^ k`, the root selector of `t` at `c` acts as
`Module.End.maxGenEigenspaceProjection`, the projection onto the maximal generalized eigenspace of
`t` for `c`. -/
theorem lsmul_rootSelector_eq_maxGenEigenspaceProjection [IsAdicComplete I S] [Finite M] {k : ℕ}
    (hM : IsTorsionBySet R M (I ^ k : Ideal R)) (t : S) (c : R) :
    Algebra.lsmul R R M (I.rootSelector t c) =
      (Algebra.lsmul R R M t).maxGenEigenspaceProjection c := by
  have hp := (isIdempotentElem_rootSelector (I := I) t c).map (Algebra.lsmul R R M)
  have hr : LinearMap.range (Algebra.lsmul R R M (I.rootSelector t c)) =
      LinearMap.range ((Algebra.lsmul R R M t).maxGenEigenspaceProjection c) := by
    rw [range_lsmul_rootSelector hM, Module.End.range_maxGenEigenspaceProjection]
  calc Algebra.lsmul R R M (I.rootSelector t c)
      = (Algebra.lsmul R R M t).maxGenEigenspaceProjection c *
          Algebra.lsmul R R M (I.rootSelector t c) :=
        ((LinearMap.IsIdempotentElem.comp_eq_right_iff
          Module.End.isIdempotentElem_maxGenEigenspaceProjection _).mpr hr.le).symm
    _ = Algebra.lsmul R R M (I.rootSelector t c) *
          (Algebra.lsmul R R M t).maxGenEigenspaceProjection c :=
        (((commute_rootSelector t c).map _).maxGenEigenspaceProjection_left c).eq
    _ = (Algebra.lsmul R R M t).maxGenEigenspaceProjection c :=
        (LinearMap.IsIdempotentElem.comp_eq_right_iff hp _).mpr hr.ge

end Module

end Ideal

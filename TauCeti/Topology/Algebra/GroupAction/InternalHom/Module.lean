/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Hom
public import Mathlib.RingTheory.Length
public import Mathlib.RingTheory.LocalRing.Defs
public import TauCeti.GroupTheory.GroupAction.FixedPoints
public import TauCeti.Topology.Algebra.GroupAction.InternalHom.Basic

import Mathlib.Algebra.Module.TransferInstance
import TauCeti.Algebra.Module.ZMod.Dual
import TauCeti.RingTheory.Length
import TauCeti.Topology.Algebra.GroupAction.InternalHom.FixedPoints

/-!
# Domain scalar action and dual-invariant length bound for `InternalHom`

Let `R` be a commutative semiring, `M` an `R`-module, and `N` an additive commutative monoid.
Restricting Mathlib's `AddMonoidHom.instDomMulActModule` along the canonical ring homomorphism
`R →+* Rᵈᵐᵃ` (coming from `RingEquiv.toOpposite R`) and transferring through `AddEquiv.module`
along `TauCeti.InternalHom.toAddMonoidHomAddEquiv` equips `TauCeti.InternalHom G M N` with an
`R`-module structure `TauCeti.InternalHom.domainModule` satisfying `(r • φ) m = φ (r • m)`,
commuting with the conjugation action of `G` whenever `G` commutes with `R` on `M`
(`TauCeti.InternalHom.domainSMulCommClass`). This induces the `R`-module structure
`TauCeti.InternalHom.fixedPointsDomainModule` on
`FixedPoints.addSubgroup G (InternalHom G M N)`.

These module structures are exposed as named definitions rather than instances (not even scoped
instances) because at `R = ℕ` and `R = ℤ` the domain action `(r • φ) m = φ (r • m)` is only
propositionally, not definitionally, equal to the `nsmul`/`zsmul` carried by the transported
`AddCommMonoid`/`AddCommGroup` on `InternalHom`. Keeping them out of typeclass search prevents a
non-defeq `Module ℕ`/`Module ℤ` diamond in any file that states or uses results about them.

Combining `TauCeti.InternalHom.natCard_fixedPoints_le_natCard_ker` with
`TauCeti.length_le_of_natCard_le` yields the length bound over any commutative local ring `O`
acting `G`-equivariantly on a finite module `M`: if `N ≃+ ZMod n` and `γ ∈ G` fixes `N`, then

```text
length_O (Hom(M, N))^G ≤ length_O ker(γ - 1 : M →ₗ[O] M).
```

## Main definitions

* `TauCeti.InternalHom.domainModule`: the `R`-module structure on `InternalHom G M N` given by
  `(r • φ) m = φ (r • m)`.
* `TauCeti.InternalHom.fixedPointsDomainModule`: the induced `R`-module structure on
  `FixedPoints.addSubgroup G (InternalHom G M N)`.

## Main results

* `TauCeti.InternalHom.domainSMulCommClass`: the conjugation action of `G` commutes with the domain
  action of `R`.
* `TauCeti.InternalHom.toAddMonoidHom_smul_domain_apply`: `(r • φ) m = φ (r • m)` under
  `domainModule`.
* `TauCeti.InternalHom.domainModule_smul_of`:
  `r • of G f = of G (f.comp (DistribSMul.toAddMonoidHom M r))` under `domainModule`.
* `TauCeti.InternalHom.toAddMonoidHom_smul_fixedPoints_domain_apply`:
  `(r • φ).val.toAddMonoidHom m = φ.val.toAddMonoidHom (r • m)` under `fixedPointsDomainModule`.
* `TauCeti.InternalHom.length_fixedPoints_le_length_ker`:
  `length_O (Hom(M, N))^G ≤ length_O ker(γ - 1 : M →ₗ[O] M)` over any commutative local ring `O`.
-/

public section

noncomputable section

namespace TauCeti.InternalHom

section DomainModule

variable (R : Type*) [CommSemiring R]
  (G : Type*) (M : Type*) [AddCommMonoid M] [Module R M] (N : Type*) [AddCommMonoid N]

/-- **`InternalHom G M N` is an `R`-module** via precomposition on the domain `M` when `R` is a
commutative semiring, transferred from `AddMonoidHom.instDomMulActModule` along
`toAddMonoidHomAddEquiv`. Exposed as a named `def` rather than an instance to avoid a non-defeq
diamond with `Module ℕ`/`Module ℤ`. -/
@[instance_reducible]
def domainModule : Module R (InternalHom G M N) :=
  letI f : R →+* Rᵈᵐᵃ := (RingEquiv.toOpposite R).toRingHom
  letI : Module R (M →+ N) := Module.compHom (M →+ N) f
  fast_instance% AddEquiv.module R (toAddMonoidHomAddEquiv G M N)

variable {R G M N}

/-- Definitional unfolding of scalar multiplication under `domainModule`: this holds by `rfl`
because `domainModule` is `fast_instance% AddEquiv.module R (toAddMonoidHomAddEquiv G M N)` applied
to `Module.compHom (M →+ N) ((RingEquiv.toOpposite R).toRingHom : R →+* Rᵈᵐᵃ)`. -/
private theorem domainModule_smul_def (r : R) (φ : InternalHom G M N) :
    letI := domainModule R G M N
    r • φ = (toAddMonoidHomAddEquiv G M N).symm
      (DomMulAct.mk r • toAddMonoidHomAddEquiv G M N φ) :=
  rfl

/-- Under `domainModule`, a scalar `r : R` acts on `InternalHom G M N` by
`(r • φ) m = φ (r • m)`. -/
@[simp]
theorem toAddMonoidHom_smul_domain_apply (r : R) (φ : InternalHom G M N) (m : M) :
    letI := domainModule R G M N
    (r • φ).toAddMonoidHom m = φ.toAddMonoidHom (r • m) := by
  let := domainModule R G M N
  rw [domainModule_smul_def, ← toAddMonoidHomAddEquiv_apply, AddEquiv.apply_symm_apply,
    toAddMonoidHomAddEquiv_apply]
  exact DomMulAct.mk_smul_addMonoidHom_apply r φ.toAddMonoidHom m

/-- Under `domainModule`, a scalar `r : R` acts on `of G f` by precomposition with `r • ·` on the
domain `M`. -/
@[simp]
theorem domainModule_smul_of (r : R) (f : M →+ N) :
    letI := domainModule R G M N
    r • of G f = of G (f.comp (DistribSMul.toAddMonoidHom M r)) := by
  let := domainModule R G M N
  ext m
  exact toAddMonoidHom_smul_domain_apply r (of G f) m

/-- The conjugation action of `G` on `InternalHom G M N` commutes with the domain `R`-action
`domainModule` whenever `G` commutes with `R` on `M`. -/
theorem domainSMulCommClass [Group G] [DistribMulAction G M]
    [DistribMulAction G N] [SMulCommClass G R M] :
    letI := domainModule R G M N
    SMulCommClass G R (InternalHom G M N) := by
  let := domainModule R G M N
  exact ⟨fun g r φ ↦ InternalHom.ext (AddMonoidHom.ext fun m ↦ by
    simp [homAction_apply, smul_comm g⁻¹ r m])⟩

variable (R G M)

/-- The `R`-module structure on `FixedPoints.addSubgroup G (InternalHom G M N)` induced by the
domain `R`-action `domainModule` on `InternalHom G M N`. Exposed as a named `def` rather than an
instance to avoid a non-defeq diamond with `Module ℕ`/`Module ℤ`. -/
@[instance_reducible]
def fixedPointsDomainModule [Group G] [DistribMulAction G M] [SMulCommClass G R M]
    {N : Type*} [AddCommGroup N] [DistribMulAction G N] :
    Module R (FixedPoints.addSubgroup G (InternalHom G M N)) :=
  letI := domainModule R G M N
  letI := domainSMulCommClass (R := R) (G := G) (M := M) (N := N)
  TauCeti.moduleFixedPointsAddSubgroup

variable {R G M}

/-- Under `fixedPointsDomainModule`, a scalar `r : R` acts on an invariant homomorphism `φ` by
`(r • φ) m = φ (r • m)`. -/
theorem toAddMonoidHom_smul_fixedPoints_domain_apply [Group G] [DistribMulAction G M]
    [SMulCommClass G R M] {N : Type*} [AddCommGroup N] [DistribMulAction G N] (r : R)
    (φ : FixedPoints.addSubgroup G (InternalHom G M N)) (m : M) :
    letI := fixedPointsDomainModule R G M (N := N)
    (r • φ).val.toAddMonoidHom m = φ.val.toAddMonoidHom (r • m) := by
  let := domainModule R G M N
  let := domainSMulCommClass (R := R) (G := G) (M := M) (N := N)
  let := fixedPointsDomainModule R G M (N := N)
  have h : (r • φ).val = r • φ.val :=
    coe_smul_fixedPoints_addSubgroup_of_smulCommClass r φ
  rw [h]
  exact toAddMonoidHom_smul_domain_apply r φ.val m

end DomainModule

/-- **Length bound for invariants of the dual of a finite module over a local ring.** If `M` is a
finite `O`-module over a commutative local ring `O` with an `O`-linear action of `G`, `N` is a
cyclic `G`-module (`e : N ≃+ ZMod n`), and `γ ∈ G` fixes `N`, then
`length_O (Hom(M, N))^G ≤ length_O ker(γ - 1 : M →ₗ[O] M)`. -/
theorem length_fixedPoints_le_length_ker
    {O G M N : Type*} [CommRing O] [IsLocalRing O]
    [Group G] [AddCommGroup M] [Finite M] [Module O M] [DistribMulAction G M]
    [SMulCommClass G O M] [AddCommGroup N] [DistribMulAction G N] {n : ℕ}
    (e : N ≃+ ZMod n) {γ : G} (hγ : ∀ y : N, γ • y = y) :
    letI := fixedPointsDomainModule O G M (N := N)
    Module.length O (FixedPoints.addSubgroup G (InternalHom G M N)) ≤
      Module.length O (LinearMap.ker (DistribSMul.toLinearMap O M γ - LinearMap.id)) := by
  let := fixedPointsDomainModule O G M (N := N)
  have : Finite (InternalHom G M N) :=
    .of_equiv _ ((toAddMonoidHomEquiv G M N).trans e.addMonoidHomCongrRight.toEquiv).symm
  refine TauCeti.length_le_of_natCard_le ?_
  have hker : Nat.card (DistribSMul.toAddMonoidHom M γ - AddMonoidHom.id M).ker =
      Nat.card (LinearMap.ker (DistribSMul.toLinearMap O M γ - LinearMap.id)) :=
    Nat.card_congr (Equiv.subtypeEquivRight fun m ↦ by simp)
  rw [← hker]
  exact natCard_fixedPoints_le_natCard_ker e hγ

end TauCeti.InternalHom

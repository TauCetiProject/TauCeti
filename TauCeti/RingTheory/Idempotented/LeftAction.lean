/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Idempotented.Basic

/-!
# Extending a nondegenerate module to a ring that acts on the algebra

Let `H` be an idempotented algebra over a commutative semiring `A`, and let `U` be a semiring that
acts on `H` from the left such that `(u x) y = u (x y)`. An example is a ring `U` that contains `H`
as a left ideal. Then `U` acts on every nondegenerate `H`-module `M`, by `u m = (u e) m` for any
`e ∈ H` with `e m = m`. This is the only action with `u (x m) = (u x) m` for `x ∈ H`.

The construction generalizes the argument of `CentroidHom.moduleEnd`, the action of the bimodule
endomorphisms of `H` on `M`, to left multipliers: the value `(u e) m` does not depend on `e`, since
two elements of `H` have a common local unit, and `x ↦ u x` commutes with right multiplications.
Bimodule endomorphisms also commute with left multiplications, so they act by `H`-linear maps.

As in `TauCeti.IsNondegenerate`, an `H`-module is a module over the unitization `A ⊕ H`.

## Main definitions

* `TauCeti.IsNondegenerate.moduleOfLeftAction U hM`: the action of `U` on `M`.
* `TauCeti.IsNondegenerate.leftActionAlgHom U hM`: the same action as a homomorphism of algebras
  `U → End_A(M)`.

## Main results

* `TauCeti.IsNondegenerate.moduleOfLeftAction_smul`: `u m = (u e) m` if `e m = m`.
* `TauCeti.IsNondegenerate.moduleOfLeftAction_smul_inr_smul`: `u (x m) = (u x) m`.
* `TauCeti.IsNondegenerate.moduleOfLeftAction_eq`: uniqueness of the action.
* `TauCeti.IsNondegenerate.map_moduleOfLeftAction_smul`: maps that commute with the
  action of `H` commute with the action of `U`.
-/

public section

namespace TauCeti.IsNondegenerate

variable {A H M : Type*} [CommSemiring A] [NonUnitalSemiring H] [Module A H] [IsScalarTower A H H]
  [SMulCommClass A H H] [IsIdempotented H] [AddCommMonoid M] [Module (Unitization A H) M]
  (U : Type*) [Semiring U] [Module U H] [IsScalarTower U H H]

/-- An element of `H` that fixes `m`. -/
private noncomputable def localUnit (hM : IsNondegenerate A H M) (m : M) : H :=
  (isNondegenerate_iff.1 hM m).choose

private theorem localUnit_smul (hM : IsNondegenerate A H M) (m : M) :
    (hM.localUnit m : Unitization A H) • m = m :=
  (isNondegenerate_iff.1 hM m).choose_spec.2

variable {U} in
/-- `(u e) m` is the same for all `e ∈ H` that fix `m`. -/
private theorem inr_smul_smul_eq (u : U) {m : M} {e e' : H} (he : (e : Unitization A H) • m = m)
    (he' : (e' : Unitization A H) • m = m) :
    ((u • e : H) : Unitization A H) • m = ((u • e' : H) : Unitization A H) • m :=
  inr_map_smul_eq_of_smul_eq (fun x => u • x) (fun x y => (smul_mul_assoc u x y).symm) he he'

variable {U} in
/-- `u e ∈ H` applied to `m`, for an element `e ∈ H` that fixes `m`. -/
private noncomputable def leftAct (hM : IsNondegenerate A H M) (u : U) (m : M) : M :=
  ((u • hM.localUnit m : H) : Unitization A H) • m

variable {U} in
private theorem leftAct_eq (hM : IsNondegenerate A H M) (u : U) {m : M} {e : H}
    (he : (e : Unitization A H) • m = m) :
    hM.leftAct u m = ((u • e : H) : Unitization A H) • m :=
  inr_smul_smul_eq u (hM.localUnit_smul m) he

variable {U} in
private theorem leftAct_inr_smul (hM : IsNondegenerate A H M) (u : U) (x : H) (m : M) :
    hM.leftAct u ((x : Unitization A H) • m) = ((u • x : H) : Unitization A H) • m := by
  obtain ⟨f, -, hf⟩ := IsIdempotented.exists_isIdempotentElem {x}
  have h := (hf x (Finset.mem_singleton_self x)).1
  rw [hM.leftAct_eq u (e := f) (by rw [smul_smul, ← Unitization.inr_mul, h]), smul_smul,
    ← Unitization.inr_mul, smul_mul_assoc, h]

/-- The action of `U` on a nondegenerate `H`-module `M`, for a semiring `U` that acts on `H` from
the left such that `(u x) y = u (x y)`. An element `u` acts on `m` as `u e ∈ H`, for any `e ∈ H`
that fixes `m` (`TauCeti.IsNondegenerate.moduleOfLeftAction_smul`). -/
@[implicit_reducible]
noncomputable def moduleOfLeftAction (hM : IsNondegenerate A H M) : Module U M where
  -- `u • m` is by definition `hM.leftAct u m`; each `change` below states a field in this form
  smul := hM.leftAct
  one_smul m := by
    change hM.leftAct (1 : U) m = m
    rw [hM.leftAct_eq 1 (hM.localUnit_smul m), _root_.one_smul, localUnit_smul]
  mul_smul u w m := by
    change hM.leftAct (u * w) m = hM.leftAct u (hM.leftAct w m)
    rw [hM.leftAct_eq w (hM.localUnit_smul m), leftAct_inr_smul,
      hM.leftAct_eq (u * w) (hM.localUnit_smul m), mul_smul]
  smul_zero u := by
    change hM.leftAct u 0 = 0
    rw [leftAct, smul_zero]
  zero_smul m := by
    change hM.leftAct (0 : U) m = 0
    rw [leftAct, zero_smul, Unitization.inr_zero, zero_smul]
  add_smul u w m := by
    change hM.leftAct (u + w) m = hM.leftAct u m + hM.leftAct w m
    rw [leftAct, leftAct, leftAct, add_smul, Unitization.inr_add, add_smul]
  smul_add u m n := by
    classical
    change hM.leftAct u (m + n) = hM.leftAct u m + hM.leftAct u n
    obtain ⟨f, -, hf⟩ := hM.exists_isIdempotentElem_forall_smul_eq {m, n}
    have hm := hf m (by simp)
    have hn := hf n (by simp)
    rw [hM.leftAct_eq u hm, hM.leftAct_eq u hn, hM.leftAct_eq u (by rw [smul_add, hm, hn]),
      smul_add]

variable {U}

/-- `u` acts on `m` as `u e ∈ H`, for any `e ∈ H` that fixes `m`. -/
theorem moduleOfLeftAction_smul (hM : IsNondegenerate A H M) (u : U) {e : H} {m : M}
    (he : (e : Unitization A H) • m = m) :
    letI := hM.moduleOfLeftAction U
    u • m = ((u • e : H) : Unitization A H) • m :=
  -- `u • m` is by definition `hM.leftAct u m`
  hM.leftAct_eq u he

/-- `u (x m) = (u x) m` for `x ∈ H`. -/
theorem moduleOfLeftAction_smul_inr_smul (hM : IsNondegenerate A H M) (u : U) (x : H) (m : M) :
    letI := hM.moduleOfLeftAction U
    u • (x : Unitization A H) • m = ((u • x : H) : Unitization A H) • m :=
  -- `u • m` is by definition `hM.leftAct u m`
  hM.leftAct_inr_smul u x m

/-- An action of `U` on a nondegenerate `H`-module with `u (x m) = (u x) m` for `x ∈ H` is the one
of `TauCeti.IsNondegenerate.moduleOfLeftAction`. -/
theorem moduleOfLeftAction_eq (hM : IsNondegenerate A H M) (inst : Module U M)
    (h : ∀ (u : U) (x : H) (m : M),
      u • (x : Unitization A H) • m = ((u • x : H) : Unitization A H) • m) :
    hM.moduleOfLeftAction U = inst := by
  refine Module.ext' _ _ fun u m => ?_
  rw [hM.moduleOfLeftAction_smul u (hM.localUnit_smul m), ← h, localUnit_smul]

/-- `(a u) m = a (u m)` for `a ∈ A`, if `A` acts on `U` such that `(a u) x = a (u x)` for
`x ∈ H`. -/
theorem isScalarTower_moduleOfLeftAction (hM : IsNondegenerate A H M) [SMul A U]
    [IsScalarTower A U H] [SMul A M] [IsScalarTower A (Unitization A H) M] :
    letI := hM.moduleOfLeftAction U
    IsScalarTower A U M := by
  let _ := hM.moduleOfLeftAction U
  refine ⟨fun a u m => ?_⟩
  rw [hM.moduleOfLeftAction_smul _ (hM.localUnit_smul m),
    hM.moduleOfLeftAction_smul _ (hM.localUnit_smul m), smul_assoc, Unitization.inr_smul,
    smul_assoc]

/-- A map between nondegenerate modules that commutes with the action of `H` commutes with the
action of `U`. The map need not be additive. -/
theorem map_moduleOfLeftAction_smul {N : Type*} [AddCommMonoid N] [Module (Unitization A H) N]
    (hM : IsNondegenerate A H M) (hN : IsNondegenerate A H N) (f : M → N)
    (hf : ∀ (x : H) (m : M), f ((x : Unitization A H) • m) = (x : Unitization A H) • f m)
    (u : U) (m : M) :
    letI := hM.moduleOfLeftAction U
    letI := hN.moduleOfLeftAction U
    f (u • m) = u • f m := by
  rw [hM.moduleOfLeftAction_smul u (hM.localUnit_smul m), hf,
    hN.moduleOfLeftAction_smul u (e := hM.localUnit m) (by rw [← hf, localUnit_smul])]

section AlgHom

variable [Module A M] [IsScalarTower A (Unitization A H) M] (U) [Algebra A U] [IsScalarTower A U H]

/-- The action of an `A`-algebra `U` on a nondegenerate `H`-module `M`, as a homomorphism of
algebras `U → End_A(M)`. It is the action of `TauCeti.IsNondegenerate.moduleOfLeftAction`. -/
noncomputable def leftActionAlgHom (hM : IsNondegenerate A H M) : U →ₐ[A] Module.End A M :=
  letI := hM.moduleOfLeftAction U
  haveI := hM.isScalarTower_moduleOfLeftAction (U := U)
  Algebra.lsmul A A M

variable {U}

/-- `leftActionAlgHom` is the scalar multiplication of `moduleOfLeftAction`. -/
theorem leftActionAlgHom_apply (hM : IsNondegenerate A H M) (u : U) (m : M) :
    letI := hM.moduleOfLeftAction U
    hM.leftActionAlgHom U u m = u • m :=
  (rfl)

/-- `u` acts on `m` as `u e ∈ H`, for any `e ∈ H` that fixes `m`. -/
theorem leftActionAlgHom_apply_of_smul_eq (hM : IsNondegenerate A H M) (u : U) {e : H} {m : M}
    (he : (e : Unitization A H) • m = m) :
    hM.leftActionAlgHom U u m = ((u • e : H) : Unitization A H) • m := by
  rw [leftActionAlgHom_apply, hM.moduleOfLeftAction_smul u he]

/-- `u (x m) = (u x) m` for `x ∈ H`. -/
@[simp]
theorem leftActionAlgHom_apply_inr_smul (hM : IsNondegenerate A H M) (u : U) (x : H) (m : M) :
    hM.leftActionAlgHom U u ((x : Unitization A H) • m) = ((u • x : H) : Unitization A H) • m := by
  rw [leftActionAlgHom_apply, moduleOfLeftAction_smul_inr_smul]

/-- A map between nondegenerate modules that commutes with the action of `H` commutes with the
action of `U`. The map need not be additive. -/
theorem map_leftActionAlgHom {N : Type*} [AddCommMonoid N] [Module (Unitization A H) N]
    [Module A N] [IsScalarTower A (Unitization A H) N] (hM : IsNondegenerate A H M)
    (hN : IsNondegenerate A H N) (f : M → N)
    (hf : ∀ (x : H) (m : M), f ((x : Unitization A H) • m) = (x : Unitization A H) • f m)
    (u : U) (m : M) : f (hM.leftActionAlgHom U u m) = hN.leftActionAlgHom U u (f m) := by
  rw [leftActionAlgHom_apply, leftActionAlgHom_apply, hM.map_moduleOfLeftAction_smul hN f hf]

end AlgHom

end TauCeti.IsNondegenerate

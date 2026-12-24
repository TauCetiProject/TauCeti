/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Perfection
public import TauCeti.RingTheory.WittVector.AdicLift

import TauCeti.LinearAlgebra.Basis.ExtendedIdeal
import TauCeti.LinearAlgebra.Basis.Semilinear
import TauCeti.RingTheory.Ideal.Maps

/-!
# The reduction modulo `p` of an algebra over the Witt vectors

Let `k` be a perfect ring of characteristic `p`, and let `R` be a commutative algebra over `W(k)`.
Since `W(k) / p = k`, the reduction `R / p` is an algebra over `k`. If `R` has a basis over `W(k)`,
the classes of its elements form a basis of `R / p` over `k`.

## Main definitions

* `WittVector.residueAlgebra`: the `k`-algebra structure on `R / p` for a `W(k)`-algebra `R`.
* `WittVector.residueBasis`: the reduction modulo `p` of a basis over `W(k)`, as a basis over `k`.
-/

public section

noncomputable section

open Module

namespace WittVector

variable {p : ℕ} [Fact p.Prime] (R : Type*) [CommRing R]
variable (k : Type*) [CommRing k] [CharP k p] [PerfectRing k p]

/-- For a perfect ring `k` of characteristic `p` and a `W(k)`-algebra `R`, the reduction `R / p` is
an algebra over `k = W(k) / p`. This is a definition and not an instance, because `R / p` may
already carry a `k`-algebra structure. -/
@[implicit_reducible]
def residueAlgebra [Algebra (WittVector p k) R] : Algebra k (ModP R p) :=
  (TauCeti.WittVector.residueHom (Ideal.mem_span_singleton_self (p : R))
    (algebraMap (WittVector p k) R)).toAlgebra

variable {k} [Algebra (WittVector p k) R]

attribute [local instance] residueAlgebra

/-- The structure map of `WittVector.residueAlgebra` sends the zeroth coordinate of `z : W(k)` to
the class of the image of `z` in `R`. -/
theorem algebraMap_residueAlgebra_coeff_zero (z : WittVector p k) :
    algebraMap k (ModP R p) (z.coeff 0) =
      Ideal.Quotient.mk _ (algebraMap (WittVector p k) R z) :=
  RingHom.congr_fun (TauCeti.WittVector.residueHom_comp_constantCoeff
    (Ideal.mem_span_singleton_self (p : R)) (algebraMap (WittVector p k) R)) z

variable {R}

/-- The class in `R / p` of `z • a`, for `z : W(k)`, is the multiple of the class of `a` by the
zeroth coordinate of `z`. -/
theorem mk_smul_eq_coeff_zero_smul (z : WittVector p k) (a : R) :
    (Ideal.Quotient.mk _ (z • a) : ModP R p) = z.coeff 0 • Ideal.Quotient.mk _ a := by
  rw [Algebra.smul_def, Algebra.smul_def, map_mul, algebraMap_residueAlgebra_coeff_zero]

variable {ι : Type*}

/-- **Reduction of a basis modulo `p`.** For a perfect ring `k` of characteristic `p`, the classes
of a basis of `R` over `W(k)` form a basis of `R / p` over `k = W(k) / p`. -/
def residueBasis (b : Basis ι (WittVector p k) R) : Basis ι k (ModP R p) :=
  haveI := RingHomInvPair.of_ringEquiv (quotientPEquiv (p := p) (k := k))
  haveI := RingHomInvPair.of_ringEquiv_symm (quotientPEquiv (p := p) (k := k))
  have hJ : (Ideal.span {(p : WittVector p k)}).map (algebraMap (WittVector p k) R) =
      Ideal.span {(p : R)} := Ideal.map_span_natCast _ p
  (b.quotient (Ideal.span {(p : WittVector p k)})).mapₛₗ
    (σ := (quotientPEquiv (p := p) (k := k) : _ →+* k))
    { (Ideal.quotEquivOfEq hJ).toAddEquiv with
      map_smul' := fun z a ↦ by
        obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective z
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
        have hz : quotientPEquiv (Ideal.Quotient.mk _ z) = z.coeff 0 := quotientPEquiv_mk z
        rw [Ideal.Quotient.mk_smul_mk_quotient_map_quotient, ← Algebra.smul_def]
        simp [Ideal.quotEquivOfEq_mk, mk_smul_eq_coeff_zero_smul, hz] }

@[simp]
theorem residueBasis_apply (b : Basis ι (WittVector p k) R) (i : ι) :
    residueBasis b i = Ideal.Quotient.mk _ (b i) := by
  simp [residueBasis, Ideal.quotEquivOfEq_mk]

end WittVector

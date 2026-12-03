/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Connection.Evaluation
public import TauCeti.RingTheory.Derivation.PPow

/-!
# The `p`-curvature of a module connection

For a Kähler-valued connection, `TauCeti.ModuleConnection.pCurvature` measures the
failure of `TauCeti.ModuleConnection.evalDerivation` to preserve `Derivation.pPow`.
The difference is linear over the algebra by `evalDerivation_pow_apply_smul`, which uses
`TauCeti.LieAlgebra.ad_pow_expChar_pow_apply`, and annihilates horizontal sections.

* N. M. Katz, *Nilpotent connections and the monodromy theorem*, (5.0.4)–(5.0.9).
  <https://www.numdam.org/item/PMIHES_1970__39__175_0/>
-/

public section

namespace TauCeti.ModuleConnection

variable {R A M : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [AddCommGroup M] [Module A M] [Module R M] [IsScalarTower R A M]
variable (c : ModuleConnection (KaehlerDifferential.D R A) M) (p : ℕ) [ExpChar A p]

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The `p`-fold covariant derivative along `D` satisfies the Leibniz rule along `D.pPow p`. -/
theorem evalDerivation_pow_apply_smul (D : Derivation R A A) (a : A) (m : M) :
    (c.evalDerivation D ^ p) (a • m) =
      a • (c.evalDerivation D ^ p) m + (D.pPow p) a • m := by
  rcases subsingleton_or_nontrivial M with hM | hM
  · exact Subsingleton.elim _ _
  rcases expChar_is_prime_or_one A p with hp | rfl
  · have : CharP A p := (expChar_prime_iff A hp).mp ‹ExpChar A p›
    have : CharP (Module.End R M) p := (CharP.charP_iff_prime_eq_zero hp).mpr (by
      simpa only [map_natCast, map_zero] using
        congrArg (Algebra.lsmul R R M) (CharP.cast_eq_zero A p))
    have : ExpChar (Module.End R M) p := .prime hp
    let N := c.evalDerivation D
    have hcomm (b : A) :
        ⁅N, b • (1 : Module.End R M)⁆ = D b • (1 : Module.End R M) := by
      ext x
      simp only [Ring.lie_def, mul_apply_eq_comp, LinearMap.sub_apply,
        LinearMap.smul_apply, one_apply_eq_self, N, c.evalDerivation_leibniz,
        add_sub_cancel_left]
    have hiter (n : ℕ) :
        (LieAlgebra.ad R _ N ^ n) (a • (1 : Module.End R M)) =
          ((D.toLinearMap ^ n) a) • (1 : Module.End R M) := by
      induction n with
      | zero => simp
      | succ n ih =>
        -- Apply the first-order commutator rule after the first `n` iterations.
        rw [pow_succ', mul_apply_eq_comp, ih, LieAlgebra.ad_apply, hcomm,
          pow_succ', mul_apply_eq_comp]
        rfl
    have hpcomm : ⁅N ^ p, a • (1 : Module.End R M)⁆ =
        (D.pPow p) a • (1 : Module.End R M) := by
      have had := hiter p
      rwa [← pow_one p, TauCeti.LieAlgebra.ad_pow_expChar_pow_apply, pow_one,
        ← Derivation.toLinearMap_pPow, Derivation.coeFn_coe] at had
    have hm : (c.evalDerivation D ^ p) (a • m) - a • (c.evalDerivation D ^ p) m =
        (D.pPow p) a • m := by
      simpa only [Ring.lie_def, mul_apply_eq_comp, LinearMap.sub_apply, LinearMap.smul_apply,
        one_apply_eq_self, N] using
        congrArg (fun f : Module.End R M ↦ f m) hpcomm
    exact (sub_eq_iff_eq_add.mp hm).trans (add_comm _ _)
  · simp

/-- The `p`-curvature along `D` is the difference of the `p`-fold covariant derivative
along `D` and the covariant derivative along `D.pPow p`, as an `A`-linear endomorphism. -/
noncomputable def pCurvature (D : Derivation R A A) : Module.End A M :=
  { toFun := fun m ↦ (c.evalDerivation D ^ p - c.evalDerivation (D.pPow p)) m
    map_add' := map_add _
    map_smul' := by
      intro a m
      simp only [LinearMap.sub_apply, RingHom.id_apply, c.evalDerivation_pow_apply_smul,
        c.evalDerivation_leibniz, smul_sub, add_sub_add_comm, sub_self, add_zero] }

/-- Evaluating the `p`-curvature gives the difference of the two covariant derivatives,
with the first one iterated `p` times. -/
@[simp]
theorem pCurvature_apply (D : Derivation R A A) (m : M) :
    c.pCurvature p D m = (c.evalDerivation D ^ p) m - c.evalDerivation (D.pPow p) m := by
  rfl

/-- The `p`-curvature of a connection annihilates every horizontal section. -/
theorem pCurvature_apply_eq_zero_of_apply_eq_zero (D : Derivation R A A) {m : M}
    (hm : c m = 0) : c.pCurvature p D m = 0 := by
  rw [pCurvature_apply, c.evalDerivation_apply_eq_zero_of_apply_eq_zero (D.pPow p) hm, sub_zero]
  exact Module.End.pow_map_zero_of_le (Nat.one_le_iff_ne_zero.mpr (expChar_ne_zero A p))
    (c.evalDerivation_apply_eq_zero_of_apply_eq_zero D hm)

end TauCeti.ModuleConnection

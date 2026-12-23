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
The difference is linear over the algebra by `evalDerivation_pow_leibniz`, which uses
`TauCeti.LieAlgebra.ad_pow_expChar_pow_apply`, and annihilates horizontal sections.
`pCurvature_restrictScalars` identifies this difference as an endomorphism over the base.

The `p`-curvature is `p`-linear in the derivation, `ψ(a • D) = a ^ p • ψ(D)`, for every
connection (`pCurvature_smul`): Hochschild's formula `Derivation.pPow_smul` for `(a • D).pPow p`
and Deligne's identity `Derivation.smul_pow_char_of_leibniz` for the `p`-th power of the
covariant derivative `a • ∇_D` contribute the same correction term, which cancels.

The `p`-curvature is functorial for horizontal maps: a horizontal linear map intertwines the
`p`-curvatures along every derivation (`IsHorizontal.pCurvature`). Since the `p`-curvature is
linear over the algebra and kills horizontal sections, it vanishes as soon as the horizontal
sections span the module, for instance when the module has a basis of horizontal sections
(`pCurvature_eq_zero_of_span_eq_top`). For a connection on the algebra itself, it vanishes as soon
as it kills a non-zero-divisor, for instance a horizontal unit `u` as for `d - du/u`
(`pCurvature_eq_zero_of_mem_nonZeroDivisors_of_apply_eq_zero`).

* N. M. Katz, *Nilpotent connections and the monodromy theorem*, (5.0.4)–(5.0.9) and
  Proposition 5.2.
  <https://www.numdam.org/item/PMIHES_1970__39__175_0/>
-/

public section

namespace TauCeti.ModuleConnection

variable {R A M : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [AddCommGroup M] [Module A M] [Module R M] [IsScalarTower R A M]
variable (c : ModuleConnection (KaehlerDifferential.D R A) M) (p : ℕ) [ExpChar A p]

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The `p`-fold covariant derivative along `D` satisfies the Leibniz rule along `D.pPow p`. -/
theorem evalDerivation_pow_leibniz (D : Derivation R A A) (a : A) (m : M) :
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
    have had : (LieAlgebra.ad R _ (c.evalDerivation D) ^ p) (a • (1 : Module.End R M)) =
        ⁅c.evalDerivation D ^ p, a • (1 : Module.End R M)⁆ := by
      simpa only [pow_one, Ring.lie_def] using TauCeti.LieAlgebra.ad_pow_expChar_pow_apply
        (R := R) p (c.evalDerivation D) (a • (1 : Module.End R M)) 1
    have hpcomm : ⁅c.evalDerivation D ^ p, a • (1 : Module.End R M)⁆ =
        (D.pPow p) a • (1 : Module.End R M) := by
      rw [← had, c.ad_evalDerivation_pow_apply_smul_one, ← Derivation.toLinearMap_pPow,
        Derivation.coeFn_coe]
    have hm : (c.evalDerivation D ^ p) (a • m) - a • (c.evalDerivation D ^ p) m =
        (D.pPow p) a • m := by
      simpa only [Ring.lie_def, mul_apply_eq_comp, LinearMap.sub_apply, LinearMap.smul_apply,
        one_apply_eq_self] using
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
      simp only [LinearMap.sub_apply, RingHom.id_apply, c.evalDerivation_pow_leibniz,
        c.evalDerivation_leibniz, smul_sub, add_sub_add_comm, sub_self, add_zero] }

/-- Over the base ring, the `p`-curvature is the difference of the iterated covariant
derivative and the covariant derivative along `D.pPow p`. -/
@[simp]
theorem pCurvature_restrictScalars (D : Derivation R A A) :
    (c.pCurvature p D).restrictScalars R =
      c.evalDerivation D ^ p - c.evalDerivation (D.pPow p) := by
  rfl

/-- Evaluating the `p`-curvature gives the difference of the two covariant derivatives,
with the first one iterated `p` times. -/
@[simp]
theorem pCurvature_apply (D : Derivation R A A) (m : M) :
    c.pCurvature p D m = (c.evalDerivation D ^ p) m - c.evalDerivation (D.pPow p) m := by
  rw [← LinearMap.restrictScalars_apply R, pCurvature_restrictScalars, LinearMap.sub_apply]

/-- In exponential characteristic `1`, the `p`-curvature vanishes: `D.pPow 1 = D`. -/
@[simp]
theorem pCurvature_one [ExpChar A 1] (D : Derivation R A A) : c.pCurvature 1 D = 0 := by
  ext m
  simp

/-- **Katz's `p`-linearity** (Katz, Proposition 5.2, (5.2.0)): the `p`-curvature along `a • D`
is `a ^ p` times the `p`-curvature along `D`. No flatness is needed. -/
@[simp]
theorem pCurvature_smul (a : A) (D : Derivation R A A) :
    c.pCurvature p (a • D) = a ^ p • c.pCurvature p D := by
  rcases expChar_is_prime_or_one A p with hp | rfl
  · have : Fact p.Prime := ⟨hp⟩
    have : CharP A p := (expChar_prime_iff A hp).mp ‹ExpChar A p›
    -- Hochschild's formula for `(a • D).pPow p` and Deligne's identity for
    -- `(a • ∇_D) ^ p` produce the same correction term `((a • D)^[p - 1] a) • ∇_D`.
    ext m
    simp [Derivation.pPow_smul, D.smul_pow_char_of_leibniz p (c.evalDerivation_leibniz D),
      smul_sub]
  · ext m
    simp

/-- The `p`-curvature of a connection annihilates every horizontal section. -/
theorem pCurvature_apply_eq_zero_of_apply_eq_zero (D : Derivation R A A) {m : M}
    (hm : c m = 0) : c.pCurvature p D m = 0 := by
  rw [pCurvature_apply, c.evalDerivation_apply_eq_zero_of_apply_eq_zero (D.pPow p) hm, sub_zero]
  exact Module.End.pow_map_zero_of_le (Nat.one_le_iff_ne_zero.mpr (expChar_ne_zero A p))
    (c.evalDerivation_apply_eq_zero_of_apply_eq_zero D hm)

/-- If the horizontal sections span the module over the algebra, for instance if they contain a
basis, the `p`-curvature vanishes along every derivation. -/
theorem pCurvature_eq_zero_of_span_eq_top (D : Derivation R A A)
    (h : Submodule.span A {m : M | c m = 0} = ⊤) : c.pCurvature p D = 0 :=
  LinearMap.ext_on h fun _ hm ↦ c.pCurvature_apply_eq_zero_of_apply_eq_zero p D hm

/-- A connection on `A` with a horizontal non-zero-divisor `u`, for instance a horizontal unit as
for `d - du/u`, has vanishing `p`-curvature. -/
theorem pCurvature_eq_zero_of_mem_nonZeroDivisors_of_apply_eq_zero
    (c : ModuleConnection (KaehlerDifferential.D R A) A) (p : ℕ) [ExpChar A p] {u : A}
    (hu : u ∈ nonZeroDivisors A) (hc : c u = 0) (D : Derivation R A A) :
    c.pCurvature p D = 0 := by
  -- By `A`-linearity `ψ(u) = u * ψ(1)`, and `ψ(u) = 0` since `u` is horizontal.
  have hlin : c.pCurvature p D u = u * c.pCurvature p D 1 := by
    simpa only [smul_eq_mul, mul_one] using (c.pCurvature p D).map_smul u 1
  have h : u * c.pCurvature p D 1 = 0 :=
    hlin ▸ c.pCurvature_apply_eq_zero_of_apply_eq_zero p D hc
  exact LinearMap.ext_ring ((mul_left_mem_nonZeroDivisors_eq_zero_iff hu).mp h)

variable {N : Type*} [AddCommGroup N] [Module A N] [Module R N] [IsScalarTower R A N]

variable {c} in
/-- A horizontal linear map intertwines the `p`-curvatures along each derivation. -/
theorem IsHorizontal.pCurvature {c' : ModuleConnection (KaehlerDifferential.D R A) N}
    {f : M →ₗ[A] N} (hf : c.IsHorizontal c' f) (D : Derivation R A A) (m : M) :
    c'.pCurvature p D (f m) = f (c.pCurvature p D m) := by
  have hpow : (c'.evalDerivation D ^ p).comp (f.restrictScalars R) =
      (f.restrictScalars R).comp (c.evalDerivation D ^ p) :=
    Module.End.commute_pow_left_of_commute (LinearMap.ext (hf.evalDerivation D)) p
  rw [pCurvature_apply, pCurvature_apply, map_sub, hf.evalDerivation]
  exact congrArg (· - _) (LinearMap.congr_fun hpow m)


/-- Along a surjective horizontal linear map `f : M →ₗ[A] N`, `c'.pCurvature p D` vanishes if and
only if `c.pCurvature p D` maps `M` into `LinearMap.ker f`. -/
theorem IsHorizontal.pCurvature_eq_zero_iff_of_surjective {N : Type*} [AddCommGroup N]
    [Module A N] [Module R N] [IsScalarTower R A N]
    {c : ModuleConnection (KaehlerDifferential.D R A) M}
    {c' : ModuleConnection (KaehlerDifferential.D R A) N} {f : M →ₗ[A] N}
    (hf : c.IsHorizontal c' f) (hs : Function.Surjective f)
    (p : ℕ) [ExpChar A p] (D : Derivation R A A) :
    c'.pCurvature p D = 0 ↔ ∀ m : M, c.pCurvature p D m ∈ LinearMap.ker f := by
  rw [LinearMap.ext_iff, hs.forall]
  simp only [LinearMap.zero_apply, LinearMap.mem_ker, hf.pCurvature p D]

end TauCeti.ModuleConnection

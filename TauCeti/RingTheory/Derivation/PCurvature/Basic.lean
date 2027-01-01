/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.LinearMap.TransferProduct
public import TauCeti.RingTheory.Connection.Evaluation
public import TauCeti.RingTheory.Derivation.LogDeriv
public import TauCeti.RingTheory.Derivation.PPow

/-!
# The `p`-curvature of a module connection

For a Kähler-valued connection, `TauCeti.ModuleConnection.pCurvature` measures the
failure of `TauCeti.ModuleConnection.evalDerivation` to preserve `Derivation.pPow`.
The difference is linear over the algebra by `evalDerivation_pow_leibniz`, an instance of
`Derivation.pow_expChar_apply_smul_of_leibniz`, and annihilates horizontal sections.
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
(`pCurvature_eq_zero_of_mem_nonZeroDivisors_of_apply_eq_zero`, specialized to
`pCurvature_rankOneConnection_neg_logDeriv`), and in particular for the canonical connection
`(A, d)` (`pCurvature_moduleConnection`).

For a horizontal subquotient, `IsHorizontal.pCurvature_eq_zero_iff_of_subquotient` tests
vanishing on the quotient by a shift condition on the ambient module. Products of `p`-curvatures
along lists of derivations are also intertwined by horizontal maps
(`IsHorizontal.prod_pCurvature`, `IsHorizontal.prod_pCurvature_eq_zero_iff_of_surjective`,
`IsHorizontal.prod_pCurvature_eq_zero_of_injective`).

* N. M. Katz, *Nilpotent connections and the monodromy theorem*, (5.0.4)–(5.0.9) and
  Proposition 5.2.
  <https://www.numdam.org/item/PMIHES_1970__39__175_0/>
-/

public section

namespace TauCeti.ModuleConnection

variable {R A M : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [AddCommGroup M] [Module A M] [Module R M] [IsScalarTower R A M]
variable (c : ModuleConnection (KaehlerDifferential.D R A) M) (p : ℕ) [ExpChar A p]

/-- The `p`-fold covariant derivative along `D` satisfies the Leibniz rule along `D.pPow p`. -/
theorem evalDerivation_pow_leibniz (D : Derivation R A A) (a : A) (m : M) :
    (c.evalDerivation D ^ p) (a • m) =
      a • (c.evalDerivation D ^ p) m + (D.pPow p) a • m :=
  D.pow_expChar_apply_smul_of_leibniz p (c.evalDerivation_leibniz D) a m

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

/-- The canonical connection `(A, d)` on the scalar module has vanishing `p`-curvature. -/
@[simp]
theorem pCurvature_moduleConnection (p : ℕ) [ExpChar A p] (D : Derivation R A A) :
    (KaehlerDifferential.D R A).moduleConnection.pCurvature p D = 0 :=
  pCurvature_eq_zero_of_mem_nonZeroDivisors_of_apply_eq_zero _ p (one_mem _) (by simp) D

/-- For a unit `u : Aˣ`, the logarithmic rank-one connection
`(KaehlerDifferential.D R A).rankOneConnection (-(KaehlerDifferential.D R A).logDeriv (.ofMul u))`
(with one-form `-du/u`) annihilates `u` and therefore has vanishing `p`-curvature along every
derivation `D` (the global logarithmic-form direction of Katz 1972, Corollary 7.1.3). -/
-- Not `@[simp]`: `Derivation.logDeriv_apply` simplifies the LHS first (fails `simpNF`).
theorem pCurvature_rankOneConnection_neg_logDeriv (p : ℕ) [ExpChar A p] (u : Aˣ)
    (D : Derivation R A A) :
    ((KaehlerDifferential.D R A).rankOneConnection
      (-(KaehlerDifferential.D R A).logDeriv (.ofMul u))).pCurvature p D = 0 := by
  refine pCurvature_eq_zero_of_mem_nonZeroDivisors_of_apply_eq_zero _ p
    u.isUnit.mem_nonZeroDivisors ?_ D
  rw [Derivation.rankOneConnection_apply, TensorProduct.tmul_neg, Derivation.logDeriv_apply,
    ← TensorProduct.smul_tmul, smul_eq_mul, Units.inv_mul, add_neg_cancel]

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

/-- For a horizontal map `i` and a horizontal surjection `q` out of the same module,
with `ker i ≤ ker q`, the `p`-curvature on the quotient vanishes exactly when the ambient
`p`-curvature carries the image of `i` into the image of the kernel of `q`. For consecutive
filtration steps this is the shift criterion of Katz, Corollary 5.5. -/
theorem IsHorizontal.pCurvature_eq_zero_iff_of_subquotient
    {N L : Type*} [AddCommGroup N] [Module A N] [Module R N] [IsScalarTower R A N]
    [AddCommGroup L] [Module A L] [Module R L] [IsScalarTower R A L]
    {c : ModuleConnection (KaehlerDifferential.D R A) M}
    {cN : ModuleConnection (KaehlerDifferential.D R A) N}
    {cL : ModuleConnection (KaehlerDifferential.D R A) L}
    {i : M →ₗ[A] N} {q : M →ₗ[A] L} (hi : c.IsHorizontal cN i) (hq : c.IsHorizontal cL q)
    (hker : LinearMap.ker i ≤ LinearMap.ker q) (hs : Function.Surjective q)
    (p : ℕ) [ExpChar A p] (D : Derivation R A A) :
    cL.pCurvature p D = 0 ↔
      (LinearMap.range i).map (cN.pCurvature p D) ≤ (LinearMap.ker q).map i := by
  rw [hq.pCurvature_eq_zero_iff_of_surjective hs, Submodule.map_le_iff_le_comap]
  constructor
  · rintro h _ ⟨m, rfl⟩
    exact ⟨_, h m, (hi.pCurvature p D m).symm⟩
  · intro h m
    rw [← Submodule.comap_map_eq_self hker, Submodule.mem_comap, ← hi.pCurvature p D m]
    exact h (LinearMap.mem_range_self i m)

/-- A horizontal linear map intertwines products of `p`-curvatures along any list of derivations. -/
theorem IsHorizontal.prod_pCurvature {N : Type*} [AddCommGroup N]
    [Module A N] [Module R N] [IsScalarTower R A N]
    {c : ModuleConnection (KaehlerDifferential.D R A) M}
    {c' : ModuleConnection (KaehlerDifferential.D R A) N} {f : M →ₗ[A] N}
    (hf : c.IsHorizontal c' f) (p : ℕ) [ExpChar A p] (L : List (Derivation R A A)) (m : M) :
    (L.map (c'.pCurvature p)).prod (f m) = f ((L.map (c.pCurvature p)).prod m) :=
  LinearMap.congr_fun
    (f.list_prod_comp_eq_comp_list_prod L (c.pCurvature p) (c'.pCurvature p)
      (fun D _ ↦ LinearMap.ext (hf.pCurvature p D)))
    m

/-- Along a surjective horizontal linear map `f : M →ₗ[A] N`, a product of `p`-curvatures on `N`
vanishes iff the corresponding product on `M` maps `M` into `LinearMap.ker f`. -/
theorem IsHorizontal.prod_pCurvature_eq_zero_iff_of_surjective {N : Type*} [AddCommGroup N]
    [Module A N] [Module R N] [IsScalarTower R A N]
    {c : ModuleConnection (KaehlerDifferential.D R A) M}
    {c' : ModuleConnection (KaehlerDifferential.D R A) N} {f : M →ₗ[A] N}
    (hf : c.IsHorizontal c' f) (hs : Function.Surjective f)
    (p : ℕ) [ExpChar A p] (L : List (Derivation R A A)) :
    (L.map (c'.pCurvature p)).prod = 0 ↔
      ∀ m : M, (L.map (c.pCurvature p)).prod m ∈ LinearMap.ker f := by
  rw [LinearMap.ext_iff, hs.forall]
  simp only [LinearMap.zero_apply, LinearMap.mem_ker, hf.prod_pCurvature p L]

/-- Along an injective horizontal linear map `f : M →ₗ[A] N`, vanishing of a product of
`p`-curvatures on `N` implies vanishing of the corresponding product on `M`. -/
theorem IsHorizontal.prod_pCurvature_eq_zero_of_injective {N : Type*} [AddCommGroup N]
    [Module A N] [Module R N] [IsScalarTower R A N]
    {c : ModuleConnection (KaehlerDifferential.D R A) M}
    {c' : ModuleConnection (KaehlerDifferential.D R A) N} {f : M →ₗ[A] N}
    (hf : c.IsHorizontal c' f) (hi : Function.Injective f)
    (p : ℕ) [ExpChar A p] (L : List (Derivation R A A))
    (h : (L.map (c'.pCurvature p)).prod = 0) :
    (L.map (c.pCurvature p)).prod = 0 := by
  have hcomp : (L.map (c'.pCurvature p)).prod.comp f = f.comp (L.map (c.pCurvature p)).prod :=
    LinearMap.ext (hf.prod_pCurvature p L)
  exact (LinearMap.cancel_left hi).1 (by
    rw [← hcomp, h, LinearMap.zero_comp, LinearMap.comp_zero])

end TauCeti.ModuleConnection

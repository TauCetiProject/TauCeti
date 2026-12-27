/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Isocrystal.PhiNGModule
import Mathlib.GroupTheory.GroupAction.FixedPoints
import TauCeti.Algebra.Group.Action.Pow

/-!
# Integer powers of the Frobenius of a `(φ, N, G)`-module

The Frobenius `φ` of a `(φ, N, G)`-module `D` over `(L, σ)` is bijective, so it has a power `φ ^ n`
for every integer `n`. In the additively written group `AddAut D` this power is the multiple
`n • M.frobeniusAddAut`. This file records how it interacts with the scalars, with the action of
`G`, with the monodromy `N` and with morphisms.

## Main definitions

* `TauCeti.PhiNGModule.frobeniusAddAut`: the Frobenius as an automorphism of the additive group.

## Main results

* `TauCeti.PhiNGModule.zsmul_frobeniusAddAut_apply_smul`: `φ ^ n` is semilinear for `σ ^ n`.
* `TauCeti.PhiNGModule.monodromy_zsmul_frobeniusAddAut_apply`: if `σ` fixes `c`, then
  `N φ ^ n = c ^ n φ ^ n N`.
* `TauCeti.PhiNGModule.map_zsmul_frobeniusAddAut_apply`: a map commuting with the Frobenii commutes
  with their powers.

## References

* J.-M. Fontaine, *Représentations l-adiques potentiellement semi-stables*, Astérisque 223 (1994),
  §2.3.
-/

public section

open Multiplicative

namespace TauCeti.PhiNGModule

variable {F L : Type*} [CommRing F] [Field L] [Algebra F L] {σ : L ≃ₐ[F] L} {c : L}
  {G : Type*} [Monoid G] [MulSemiringAction G L]
  {D : Type*} [AddCommGroup D] [Module L D] [DistribMulAction G D] [SMulDistribClass G L D]
  {D' : Type*} [AddCommGroup D'] [Module L D'] [DistribMulAction G D'] [SMulDistribClass G L D']

/-- The Frobenius as an automorphism of the additive group `D`. -/
noncomputable def frobeniusAddAut (M : PhiNGModule σ c G D) : AddAut D :=
  AddEquiv.ofBijective M.frobenius M.frobenius_bijective

@[simp]
theorem frobeniusAddAut_apply (M : PhiNGModule σ c G D) (x : D) :
    M.frobeniusAddAut x = M.frobenius x :=
  (rfl)

variable (M : PhiNGModule σ c G D)

/-- The action of `φ` as an element of the multiplicatively written automorphism group. -/
private theorem ofAdd_frobeniusAddAut_smul (x : D) :
    ofAdd M.frobeniusAddAut • x = M.frobenius x := by
  rw [ofAdd_smul, AddAut.vadd_def, frobeniusAddAut_apply]

/-- The action of `φ ^ n` in the multiplicatively written automorphism group. -/
private theorem ofAdd_frobeniusAddAut_zpow_smul (n : ℤ) (x : D) :
    ofAdd M.frobeniusAddAut ^ n • x = (n • M.frobeniusAddAut) x := by
  rw [← ofAdd_zsmul, ofAdd_smul, AddAut.vadd_def]

/-- The power `φ ^ n` is semilinear for `σ ^ n`. -/
theorem zsmul_frobeniusAddAut_apply_smul (n : ℤ) (a : L) (x : D) :
    (n • M.frobeniusAddAut) (a • x) = (σ ^ n) a • (n • M.frobeniusAddAut) x := by
  have h := zpow_smul_smul (a := σ) (b := ofAdd M.frobeniusAddAut) (fun (b : L) (y : D) ↦ by
    rw [ofAdd_frobeniusAddAut_smul, ofAdd_frobeniusAddAut_smul, map_smulₛₗ, RingHom.coe_coe,
      AlgEquiv.smul_def]) n a x
  simpa only [ofAdd_frobeniusAddAut_zpow_smul, AlgEquiv.smul_def] using h

/-- The powers of the Frobenius commute with the action of `G`. -/
theorem smul_zsmul_frobeniusAddAut_apply (g : G) (n : ℤ) (x : D) :
    g • (n • M.frobeniusAddAut) x = (n • M.frobeniusAddAut) (g • x) := by
  simpa only [ofAdd_frobeniusAddAut_zpow_smul] using
    apply_zpow_smul (a := ofAdd M.frobeniusAddAut) (b := ofAdd M.frobeniusAddAut)
      (f := fun y : D ↦ g • y)
      (fun y ↦ by simpa only [ofAdd_frobeniusAddAut_smul] using M.smul_frobenius g y) n x

/-- If `c = 0`, then the monodromy vanishes, since `N φ = c φ N` and `φ` is surjective. -/
theorem monodromy_eq_zero_of_eq_zero (hc : c = 0) : M.monodromy = 0 := by
  refine LinearMap.ext fun x ↦ ?_
  obtain ⟨y, rfl⟩ := M.frobenius_bijective.surjective x
  rw [M.monodromy_frobenius, LinearMap.zero_apply]
  exact (congrArg (· • M.frobenius (M.monodromy y)) hc).trans (zero_smul L _)

/-- If `σ` fixes `c`, then `N φ ^ n = c ^ n φ ^ n N`. -/
theorem monodromy_zsmul_frobeniusAddAut_apply (hc : σ c = c) (n : ℤ) (x : D) :
    M.monodromy ((n • M.frobeniusAddAut) x) =
      c ^ n • (n • M.frobeniusAddAut) (M.monodromy x) := by
  by_cases hc0 : c = 0
  · simp [M.monodromy_eq_zero_of_eq_zero hc0]
  have hfix (m : ℤ) : (σ ^ m) c = c := by
    simpa only [MulAction.mem_fixedBy, AlgEquiv.smul_def] using
      MulAction.mem_fixedBy_zpow (α := L) (g := σ)
        (MulAction.mem_fixedBy.2 hc : c ∈ MulAction.fixedBy L σ) m
  have h (x : D) : M.monodromy ((-M.frobeniusAddAut) x) =
      c⁻¹ • (-M.frobeniusAddAut) (M.monodromy x) := by
    refine M.frobeniusAddAut.injective ?_
    have h1 := M.monodromy_frobenius ((-M.frobeniusAddAut) x)
    rw [← frobeniusAddAut_apply, AddAut.apply_neg_self] at h1
    rw [frobeniusAddAut_apply, frobeniusAddAut_apply, map_smulₛₗ, ← frobeniusAddAut_apply M
      ((-M.frobeniusAddAut) _), AddAut.apply_neg_self, h1]
    simp [hc, hc0]
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [add_one_zsmul, AddAut.add_apply, AddAut.add_apply, ih, frobeniusAddAut_apply,
      M.monodromy_frobenius, zsmul_frobeniusAddAut_apply_smul, frobeniusAddAut_apply, smul_smul,
      zpow_add_one₀ hc0, hfix]
  | pred n ih =>
    rw [sub_one_zsmul, AddAut.add_apply, AddAut.add_apply, ih, h, zsmul_frobeniusAddAut_apply_smul,
      smul_smul, zpow_sub_one₀ hc0, map_inv₀, hfix]

/-- A map that commutes with the Frobenii commutes with their powers. -/
theorem map_zsmul_frobeniusAddAut_apply {M : PhiNGModule σ c G D} {M' : PhiNGModule σ c G D'}
    {f : D →ₗ[L] D'} (hf : ∀ x, f (M.frobenius x) = M'.frobenius (f x)) (n : ℤ) (x : D) :
    f ((n • M.frobeniusAddAut) x) = (n • M'.frobeniusAddAut) (f x) := by
  simpa only [ofAdd_frobeniusAddAut_zpow_smul] using
    apply_zpow_smul (a := ofAdd M.frobeniusAddAut) (b := ofAdd M'.frobeniusAddAut) (f := f)
      (fun y ↦ by simpa only [ofAdd_frobeniusAddAut_smul] using hf y) n x

end TauCeti.PhiNGModule

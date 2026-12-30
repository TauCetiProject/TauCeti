/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Coinvariants.CharTwist
public import TauCeti.RepresentationTheory.Homological.GroupCohomology.Tame.Resolution
import TauCeti.Algebra.Module.LinearMap.UnitSMul
import TauCeti.RepresentationTheory.Homological.GroupCohomology.InflationRestriction
import TauCeti.RepresentationTheory.Invariants.InvertibleOrder

/-!
# The second cohomology of the tame group and twisted coinvariants

Let `Γ` be the tame group `⟨F, τ | F * τ * F⁻¹ = τ ^ q⟩`, and let `χ : Γ → kˣ` be the character with
`χ F = q` and `χ τ = 1`. Let `ρ` be a representation of `Γ` on a finite `k`-module `V`. The
cohomology of `Γ` is that of a complex `V → V × V → V`. This file proves that the range of the
second differential is spanned by the vectors `γ • v - χ γ • v`. So `H²(Γ, V)` is the module of
coinvariants of `V ⊗ χ⁻¹`. This is the analogue of Tate duality in degree two for the abstract group
`Γ`: the dual of `H²(Γ, V)` is `H⁰(Γ, V^∨ ⊗ χ)`.

Now let `W` be an extension of `Γ` by a group `P` whose order is invertible in `k`, and let `V` be a
representation of `W`. Suppose that `a : k` annihilates the coinvariants of `V ⊗ χ⁻¹`. Then
`H²(W, N ⊗ V) = 0` for each `k`-module `N` with trivial action such that `a` is surjective on `N`.
The module `N` need not be finite or flat. This is the form in which obstruction groups occur in the
infinitesimal criterion for smoothness.

## Main results

* `TauCeti.TameCohomology.range_d₁_eq_coinvariantsKer`: the range of the second differential.
* `TauCeti.TameCohomology.subsingleton_H2_tprod_of_smul_mem_coinvariantsKer`: vanishing of
  `H²(W, N ⊗ V)`.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*, proof of
  Theorem VIII.1.3 and Proposition VIII.2.2.
-/

public section

noncomputable section

universe u

open CategoryTheory TauCeti.GraphOfGroups Module groupCohomology Representation
open scoped TensorProduct

namespace TauCeti.TameCohomology

variable {k : Type u} [CommRing k] {q : ℕ}

/-- **The second differential and twisted coinvariants.** Let `ρ` be a representation of the tame
group on a finite `k`-module `V`, and let `χ` be the character with `χ F = q` and `χ τ = 1`. The
range of the second differential of the complex that computes the cohomology of `V` is the kernel of
the projection from `V` to the coinvariants of `V ⊗ χ⁻¹`. -/
theorem range_d₁_eq_coinvariantsKer {Γ V : Type*} [Group Γ] [AddCommGroup V] [Module k V]
    [Module.Finite k V] (e : PresentedGroup {baumslagSolitarRelator (q : ℤ) 1} ≃* Γ)
    {χ : Γ →* kˣ} (hF : (χ (e (.of true)) : k) = q) (hτ : χ (e (.of false)) = 1)
    (ρ : Representation k Γ V) :
    LinearMap.range (d₁ q (ρ (e (.of true))) (ρ (e (.of false)))) =
      Coinvariants.ker (charTwist χ⁻¹ ρ) := by
  have hrel : ρ (e (.of true)) * ρ (e (.of false)) =
      ρ (e (.of false)) ^ q * ρ (e (.of true)) := by
    rw [← map_mul, of_true_mul_of_false e, map_mul, map_pow]
  rw [range_d₁ (ρ.apply_bijective _).surjective hrel,
    coinvariantsKer_eq_iSup_range _ (closure_pair_eq_top e), iSup_pair]
  congr 1
  · rw [← LinearMap.range_neg]
    congr 1
    ext v
    simp [hτ]
  · -- The operator `F - q` is `q` times the operator `q⁻¹ F - 1`.
    rw [← LinearMap.range_smul_of_isUnit (charTwist χ⁻¹ ρ (e (.of true)) - LinearMap.id)
      (χ (e (.of true))).isUnit]
    congr 1
    ext v
    simp [smul_sub, ← hF, smul_smul, ← Nat.cast_smul_eq_nsmul k, -Units.val_inv_eq_inv_val]

variable {W V : Type u} [Group W] {P : Subgroup W} [P.Normal]
  (e : PresentedGroup {baumslagSolitarRelator (q : ℤ) 1} ≃* W ⧸ P)

/-- **Vanishing of `H²` with coefficients.** Let `W` be an extension of the tame group by a subgroup
`P` whose order is invertible in `k`, and let `χ` be the character of `W ⧸ P` with `χ F = q` and
`χ τ = 1`. Let `ρ` be a representation of `W` on a finite `k`-module `V`, and suppose that `a : k`
annihilates the coinvariants of `V ⊗ χ⁻¹`. If multiplication by `a` is surjective on the `k`-module
`N`, then `H²(W, N ⊗ V) = 0`, where `W` acts trivially on `N`. -/
theorem subsingleton_H2_tprod_of_smul_mem_coinvariantsKer [AddCommGroup V] [Module k V]
    [Module.Finite k V] (hP : IsUnit (Nat.card P : k)) {χ : W ⧸ P →* kˣ}
    (hF : (χ (e (.of true)) : k) = q) (hτ : χ (e (.of false)) = 1) (ρ : Representation k W V)
    {a : k} (ha : ∀ v, a • v ∈ Coinvariants.ker (charTwist (χ.comp (QuotientGroup.mk' P))⁻¹ ρ))
    {N : Type u} [AddCommGroup N] [Module k N] (hN : Function.Surjective fun n : N ↦ a • n) :
    Subsingleton (H2 (Rep.of ((trivial k W N).tprod ρ))) := by
  cases finite_or_infinite P
  swap
  · have : Subsingleton k := subsingleton_of_zero_eq_one (by simpa using hP)
    exact Module.subsingleton k _
  let _ := Fintype.ofFinite P
  let _ : Invertible (Fintype.card P : k) := (Nat.card_eq_fintype_card (α := P) ▸ hP).invertible
  let B : Rep k W := Rep.of ((trivial k W N).tprod ρ)
  have := TauCeti.groupCohomology.isIso_HInfRes_f_of_isUnit_natCard (S := P) B hP 1
  refine (asIso (HInfRes B P 2).f).toLinearEquiv.symm.toEquiv.subsingleton_congr.2 <|
    (groupCohomologyIso₂ e (B.quotientToInvariants P)).toLinearEquiv.toEquiv.subsingleton_congr.2 <|
      Submodule.Quotient.subsingleton_iff.2 <| eq_top_iff.2 ?_
  let R := LinearMap.range (d₁ q ((B.quotientToInvariants P).ρ (e (.of true)))
    ((B.quotientToInvariants P).ρ (e (.of false))))
  have := finite_invariants_of_isUnit hP (ρ.comp P.subtype)
  -- The averages of the elements `a • v` are in the range of the differential of `V^P`.
  let π := (isProj_averageMap (ρ.comp P.subtype)).codRestrict
  have hπ (v : V) : a • π v ∈ LinearMap.range (d₁ q (ρ.quotientToInvariants P (e (.of true)))
      (ρ.quotientToInvariants P (e (.of false)))) := by
    rw [range_d₁_eq_coinvariantsKer e hF hτ, ← map_smul, ← Submodule.mem_comap]
    refine coinvariantsKer_charTwist_inv_le_iff.2 (fun g v ↦ ?_) (ha v)
    have h : π (ρ g v) = ρ.quotientToInvariants P g (π v) :=
      Subtype.ext (averageMap_comp_subtype_apply ρ P g v)
    rw [Submodule.mem_comap, map_sub, map_smul, h]
    exact apply_sub_smul_mem_coinvariantsKer_charTwist_inv (χ := χ) (g : W ⧸ P) (π v)
  -- So the averages of the elements `(a • n) ⊗ v` are in the range `R` for `N ⊗ V`.
  let πB := (isProj_averageMap (B.ρ.comp P.subtype)).codRestrict
  have h (x : N ⊗[k] V) : πB x ∈ R := by
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => exact map_add πB x y ▸ add_mem hx hy
    | tmul n v =>
      obtain ⟨n, rfl⟩ := hN n
      let t : ρ.IntertwiningMap ((trivial k W N).tprod ρ) :=
        ⟨TensorProduct.mk k N V n, fun g ↦ by ext; simp⟩
      let φ : Rep.of (ρ.quotientToInvariants P) ⟶ B.quotientToInvariants P :=
        (Rep.quotientToInvariantsFunctor k P).map (Rep.ofHom t)
      have hφ : πB ((a • n) ⊗ₜ v) = φ.hom (a • π v) := Subtype.ext <| by
        have ht : t (averageMap (ρ.comp P.subtype) (a • v)) =
            averageMap (B.ρ.comp P.subtype) (t (a • v)) := by
          simpa only [IntertwiningMap.coe_res] using (t.res P.subtype).map_averageMap (a • v)
        rw [TensorProduct.smul_tmul, ← map_smul π]
        exact ht.symm
      exact hφ ▸ range_d₁_le_comap (q := q) φ (e (.of true)) (e (.of false)) (hπ v)
  intro x _
  have hx : πB x = x := (isProj_averageMap (B.ρ.comp P.subtype)).codRestrict_apply_cod x
  exact hx ▸ h x

end TauCeti.TameCohomology

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.RepresentationTheory.LevelForms.Basic

/-!
# The unweighted class-sum model of level forms

Evaluation at double coset representatives realizes level forms as a product of stabilizer
invariants. Equip that product with its `ℓ²` inner product to obtain the unweighted class sum,
which is the usual class-sum pairing at levels with trivial stabilizers.
-/

public section

open MulOpposite
open scoped InnerProductSpace

namespace Representation

variable {G : Type*} [Group G] {J : Subgroup G} {R M : Type*}

/-- The `ℓ²` product of the stabilizer-invariant coefficient spaces at the representatives `c`.
For normed coefficients and finitely many classes it carries the class-sum norm. -/
abbrev levelFormsL2 [CommRing R] [AddCommGroup M] [Module R M]
    (ρ : Representation R Jᵐᵒᵖ M) (Γ : Subgroup G)
    (c : DoubleCoset.Quotient (Γ : Set G) J → G) :=
  WithLp 2 ((q : DoubleCoset.Quotient (Γ : Set G) J) →
    invariants (ρ.comp (MonoidHom.op ((TauCeti.mackeySubgroup (c q)⁻¹ Γ J).subgroupOf J).subtype)))

variable [CommRing R] [AddCommGroup M] [Module R M]
  (ρ : Representation R Jᵐᵒᵖ M) (Γ : Subgroup G)
  (c : DoubleCoset.Quotient (Γ : Set G) J → G)

/-- Evaluation at representatives identifies level forms with their `ℓ²` model. -/
noncomputable def levelFormsEquivL2 (hc : ∀ q, DoubleCoset.mk Γ J (c q) = q) :
    ρ.levelForms Γ ≃ₗ[R] ρ.levelFormsL2 Γ c :=
  (ρ.levelFormsEquivPi Γ c hc).trans (WithLp.linearEquiv 2 R _).symm

/-- Evaluation in the `ℓ²` model gives the original coefficient at the representative. -/
@[simp] theorem coe_levelFormsEquivL2_apply (hc : ∀ q, DoubleCoset.mk Γ J (c q) = q)
    (f : ρ.levelForms Γ) (q : DoubleCoset.Quotient (Γ : Set G) J) :
    ((ρ.levelFormsEquivL2 Γ c hc f).ofLp q : M) = (f : G → M) (c q) := by
  simp only [levelFormsEquivL2, LinearEquiv.trans_apply, WithLp.coe_symm_linearEquiv,
    WithLp.ofLp_toLp, coe_levelFormsEquivPi_apply]

/-- The form reconstructed from an `ℓ²` tuple `z` takes the value `ρ (op u) (z.ofLp q)`
at `γ * c q * u` for `γ ∈ Γ` and `u ∈ J`. -/
theorem levelFormsEquivL2_symm_apply (hc : ∀ q, DoubleCoset.mk Γ J (c q) = q)
    (z : ρ.levelFormsL2 Γ c) (q : DoubleCoset.Quotient (Γ : Set G) J)
    {γ : G} (hγ : γ ∈ Γ) (u : J) :
    ((ρ.levelFormsEquivL2 Γ c hc).symm z : G → M) (γ * c q * u) = ρ (op u) (z.ofLp q) := by
  simpa only [levelFormsEquivL2, LinearEquiv.symm_trans_apply, LinearEquiv.symm_symm,
    WithLp.coe_linearEquiv] using levelFormsEquivPi_symm_apply c hc z.ofLp q hγ u

/-- The form recovered from an `ℓ²` tuple takes the prescribed value at each representative. -/
@[simp] theorem levelFormsEquivL2_symm_apply_rep (hc : ∀ q, DoubleCoset.mk Γ J (c q) = q)
    (z : ρ.levelFormsL2 Γ c) (q : DoubleCoset.Quotient (Γ : Set G) J) :
    ((ρ.levelFormsEquivL2 Γ c hc).symm z : G → M) (c q) = (z.ofLp q : M) := by
  simpa using ρ.levelFormsEquivL2_symm_apply Γ c hc z q Γ.one_mem 1

/-- The inner product of evaluated forms is the unweighted sum over their classes. -/
@[simp] theorem inner_levelFormsEquivL2 {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [Fintype (DoubleCoset.Quotient (Γ : Set G) J)]
    (π : Representation 𝕜 Jᵐᵒᵖ E) (hc : ∀ q, DoubleCoset.mk Γ J (c q) = q)
    (f g : π.levelForms Γ) :
    ⟪π.levelFormsEquivL2 Γ c hc f, π.levelFormsEquivL2 Γ c hc g⟫_𝕜 =
      ∑ q, ⟪(f : G → E) (c q), (g : G → E) (c q)⟫_𝕜 := by
  simp only [PiLp.inner_apply, Submodule.coe_inner, coe_levelFormsEquivL2_apply]

end Representation
